import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1672699 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 4362543157) (lf 121510733439131) (lf 3244303)) (node (lf 84628054252200188107210760) (lf 69823350956063) (lf 122610245099727) (lf 3473751)) (node (lf 53330676293657) (lf 1477229061658427400) (lf 16980484301) (lf 139648178307096)) (node (lf 11879686315) (lf 14295916691) (lf 8255266875) (lf 11879686315))) (node (node (lf 1543675923) (lf 105016045559963) (lf 53332555767885) (lf 3178785)) (node (lf 837756402579759250) (lf 11806208975238779568176) (lf 12986944728738600452128) (lf 3457381)) (node (lf 11476983971) (lf 7315497035) (lf 140203773485231) (lf 1835104)) (node (lf 4228243495) (lf 121510599237829) (lf 14093884496544902529118) (lf 4228243495))) (node (node (lf 46732801122323) (lf 68723570860077) (lf 139103053766813) (lf 3473717)) (node (lf 12684894365) (lf 13624713411) (lf 15772442787) (lf 3424627)) (node (lf 1368103) (lf 6375989319) (lf 1007735) (lf 128655746220096)) (node (lf 12953460909) (lf 999917878962176150) (lf 17249067233) (lf 12953460909))) (node (node (lf 954862087519273109) (lf 106115557138605) (lf 69825498701855) (lf 3539273)) (node (lf 10805829783) (lf 116561924366530) (lf 1071986469458493610) (lf 3383707)) (node (lf 102816082649251) (lf 1513262256791076940) (lf 1040503) (lf 138553095848026)) (node (lf 29140480991253) (lf 14564384981) (lf 3195139) (lf 29140480991253)))) (node (node (node (lf 13020446866) (lf 12953526453) (lf 999920078253867162) (lf 3277077)) (node (lf 828750302635278484) (lf 106115691405471) (lf 140202699612319) (lf 3440987)) (node (lf 123708011454621) (lf 12175256455500821782594) (lf 8523735147) (lf 116560312827956)) (node (lf 11879686309) (lf 14698569923) (lf 14020088513050675347548) (lf 11879686309))) (node (node (lf 3422740499) (lf 105015911211163) (lf 68725987057693) (lf 3408169)) (node (lf 1946378261) (lf 106115691389105) (lf 123709890961617) (lf 3408231)) (node (lf 8338730055520019054755) (lf 14027432139) (lf 1958097) (lf 105565599039546)) (node (lf 12819243183) (lf 990910679573217428) (lf 115457101795695841518534718) (lf 12819243183))) (node (node (lf 46732801187861) (lf 68723839311901) (lf 139103053717709) (lf 3391803)) (node (lf 14832607389) (lf 14161633475) (lf 195720854929444) (lf 3252619)) (node (lf 1425575) (lf 14027448519) (lf 679987) (lf 119860995244116)) (node (lf 3557187619) (lf 1777753) (lf 141304358772929) (lf 3557187619))) (node (node (lf 1252047977422446610) (lf 139101174472861) (lf 69825364451359) (lf 3178833)) (node (lf 12819095707) (lf 581699) (lf 8389501035) (lf 3506559)) (node (lf 837765199746654370) (lf 1728595) (lf 2105529) (lf 139653010145376)) (node (lf 93091568007182266614972436) (lf 15101272277) (lf 3449251) (lf 93091568007182266614972436)))) (node (node (node (lf 1679517) (lf 1531963) (lf 1810525) (lf 3375385)) (node (lf 972878685320454292) (lf 140200551866543) (lf 9371954918370892693662) (lf 3375457)) (node (lf 1008911880453079196) (lf 120410282221763) (lf 8523735119) (lf 128654940913716)) (node (lf 15906218149) (lf 51132995624981) (lf 139104127525053) (lf 15906218149))) (node (node (lf 10403094675) (lf 846779546229620890) (lf 123709890978005) (lf 3309867)) (node (lf 6241394717) (lf 9445602264933595545776) (lf 123709622460577) (lf 3359083)) (node (lf 3557072931) (lf 14027432133) (lf 1941681) (lf 123157785346106)) (node (lf 16040452263) (lf 103367511432038939215151174) (lf 140754603065534) (lf 16040452263))) (node (node (lf 99516339626131) (lf 106115557187757) (lf 9298154428528259072156) (lf 3522881)) (node (lf 4228128799) (lf 5704818755) (lf 1925227) (lf 3375485)) (node (lf 1400875) (lf 14966972619) (lf 1728691) (lf 139652204838996)) (node (lf 11289668610479358230546) (lf 6510288983) (lf 17249050849) (lf 11289668610479358230546))) (node (node (lf 86871620378770) (lf 9298023808194401632412) (lf 123710025195727) (lf 3391829)) (node (lf 14966841503) (lf 5839052867) (lf 68726792478765) (lf 102264782405656)) (node (lf 1417261) (lf 5704933395) (lf 8523849851) (lf 1417261)) (node (lf 103916265447589) (lf 1008925627905638552) (lf 3383707) (lf 103916265447589)))) (node (node (node (lf 1433759) (lf 94905178124558541550665754) (lf 53332555816989) (lf 3522841)) (node (lf 10404368998033204142098) (lf 1144019871287689374) (lf 53332690051105) (lf 3514795)) (node (lf 3422871587) (lf 129207314768067) (lf 16040943791) (lf 1572928)) (node (lf 3288719399) (lf 102762974726248130400632852) (lf 139104060407996) (lf 3288719399))) (node (node (lf 7748434236364146507923) (lf 35738222026797) (lf 121510733455565) (lf 3227955)) (node (lf 10537361557) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3285391)) (node (lf 99517413499043) (lf 15906611405) (lf 1153052362329948336) (lf 116561118134336)) (node (lf 4362477613) (lf 103367511432038389123694614) (lf 17249067261) (lf 4362477613))) (node (node (lf 117110136348821) (lf 103916399665309) (lf 53332690034767) (lf 3408201)) (node (lf 6375596059) (lf 696389) (lf 130307900137643) (lf 3473789)) (node (lf 102816082665643) (lf 8781650092566125297862) (lf 8389566517) (lf 138552827412566)) (node (lf 12550824099) (lf 53332287332377) (lf 17248821441) (lf 12550824099))) (node (node (lf 48930482233365) (lf 35738356244527) (lf 140202833862871) (lf 3539285)) (node (lf 53330676293663) (lf 14362927298) (lf 15906726093) (lf 119856968712216)) (node (lf 7315267629) (lf 6107586627) (lf 8523833451) (lf 7315267629)) (node (lf 828761849185206420) (lf 122610379350227) (lf 3260685) (lf 828761849185206420))))) (node (node (node (node (lf 1335443) (lf 35737953542169) (lf 121510733373595) (lf 3260687)) (node (lf 84628054252200188107194376) (lf 69823216705583) (lf 140202699612375) (lf 3490135)) (node (lf 10625612834976808796184) (lf 1477229061658411016) (lf 16980484269) (lf 1474612)) (node (lf 11611234469) (lf 14698602707) (lf 8255135803) (lf 11611234469))) (node (node (lf 1812111379) (lf 103916399648923) (lf 68725987057749) (lf 3211553)) (node (lf 981871590655615122) (lf 11806208975238779568160) (lf 12986944728738332016672) (lf 3506533)) (node (lf 12013854883) (lf 5436448837) (lf 1144045712696787118) (lf 1917034)) (node (lf 7449468967) (lf 119311307415701) (lf 14093884496544902529086) (lf 7449468967))) (node (node (lf 29139004497941) (lf 68723570860061) (lf 139103322218709) (lf 3506485)) (node (lf 14832378013) (lf 15235326147) (lf 128658095751330) (lf 3473779)) (node (lf 319523) (lf 7449731143) (lf 974931) (lf 138551351017536)) (node (lf 105564995961004) (lf 972895731106496662) (lf 17249067201) (lf 105564995961004))) (node (node (lf 1237015) (lf 106115557138589) (lf 52232909938767) (lf 3162443)) (node (lf 12819112095) (lf 14228750533) (lf 1062978719843958954) (lf 3408255)) (node (lf 129204361715875) (lf 15101206735) (lf 8523800663) (lf 139652607492186)) (node (lf 93089501971846011145191444) (lf 119311441764505) (lf 3219847) (lf 93089501971846011145191444)))) (node (node (node (lf 204809) (lf 12416622745) (lf 999920078253801626) (lf 3162391)) (node (lf 972865490711134356) (lf 140200686117051) (lf 140202699579599) (lf 3490139)) (node (lf 123708011454617) (lf 12175328513094859710530) (lf 7449960527) (lf 117659824472116)) (node (lf 12685025453) (lf 14698569875) (lf 14020088513050675347516) (lf 12685025453))) (node (node (lf 5570224147) (lf 855787295844221098) (lf 68725718556749) (lf 3457321)) (node (lf 6241361947) (lf 106115691389089) (lf 123709890961569) (lf 3424615)) (node (lf 1351717) (lf 13758980293) (lf 1958065) (lf 116560715481146)) (node (lf 12819226795) (lf 972894631594852500) (lf 141304358756543) (lf 12819226795))) (node (node (lf 10182981046451145187346) (lf 68723570810925) (lf 139103053717661) (lf 3440955)) (node (lf 1302559) (lf 15235375299) (lf 196820501119046) (lf 3449251)) (node (lf 1333096278577676296) (lf 14966989007) (lf 13651140118578578735154) (lf 123159530176596)) (node (lf 3557187603) (lf 53332287348821) (lf 2105597) (lf 3557187603))) (node (node (lf 87421443301523) (lf 139100905971885) (lf 69825364418639) (lf 3211601)) (node (lf 14966579355) (lf 5839118407) (lf 7315742797) (lf 3539327)) (node (lf 1053937981860438178) (lf 5839167571) (lf 17248755897) (lf 138554169589866)) (node (lf 93091568025196665124454420) (lf 123709622493337) (lf 3482023) (lf 93091568025196665124454420)))) (node (node (node (lf 1679533) (lf 34638710399003) (lf 53332555817045) (lf 3408153)) (node (lf 1269787) (lf 140200551866527) (lf 9371950412022486253726) (lf 3408225)) (node (lf 2617548835) (lf 129207314784459) (lf 8523735087) (lf 138550545711156)) (node (lf 15906349229) (lf 46734814781461) (lf 140754468831452) (lf 15906349229))) (node (node (lf 12013707411) (lf 855786745484361882) (lf 123709890977997) (lf 3457325)) (node (lf 4093878293) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3391851)) (node (lf 3557138469) (lf 14832771277) (lf 2105553) (lf 128655343566906)) (node (lf 16040583343) (lf 103367511432038939215151126) (lf 140754602934462) (lf 16040583343))) (node (node (lf 117110136283283) (lf 106115557187741) (lf 9298167940976408625308) (lf 3547567)) (node (lf 6375612447) (lf 565315) (lf 13355992209000642732106) (lf 3391869)) (node (lf 58827831877675) (lf 16040714443) (lf 15168323762) (lf 119861129461846)) (node (lf 12550840499) (lf 53332287348761) (lf 17249050817) (lf 12550840499))) (node (node (lf 117657945956498) (lf 9298010295745849426076) (lf 140202833862875) (lf 3424597)) (node (lf 8191210140627843104918) (lf 5839118407) (lf 8389501005) (lf 105563317338136)) (node (lf 3288703019) (lf 6107619411) (lf 8389615723) (lf 3288703019)) (node (lf 103916265447573) (lf 1794139) (lf 3178765) (lf 103916265447573)))) (node (node (node (lf 1695903) (lf 94905178124558541550600218) (lf 68725718605909) (lf 3195163)) (node (lf 120409073885339) (lf 1144019871287591070) (lf 53332689952801) (lf 3375461)) (node (lf 3422904355) (lf 981897982156300482) (lf 17114718415) (lf 1736788)) (node (lf 7449485359) (lf 102762974708232082422267924) (lf 1153060608667254972) (lf 7449485359))) (node (node (lf 1220629) (lf 68723839311931) (lf 139103053766869) (lf 3375413)) (node (lf 12684861595) (lf 5570617411) (lf 9445746397715736690848) (lf 3482023)) (node (lf 11544076450) (lf 8707854109071898132676) (lf 974965) (lf 117660629778496)) (node (lf 1369129474381430828) (lf 122610110881991) (lf 17249067261) (lf 1369129474381430828))) (node (node (lf 810733705035423890) (lf 139100906021045) (lf 69825498701915) (lf 3424585)) (node (lf 4228112407) (lf 5704884293) (lf 129207851638955) (lf 3506557)) (node (lf 129204361732267) (lf 1712209) (lf 958549) (lf 139652339056726)) (node (lf 12550824083) (lf 5973385241) (lf 17248821441) (lf 12550824083))) (node (node (lf 84626873552489231146975240) (lf 35738356244511) (lf 123710025162911) (lf 3359063)) (node (lf 35736342732825) (lf 14362984647) (lf 15906726061) (lf 123155503644696)) (node (lf 4094009381) (lf 14430150867) (lf 8523833435) (lf 4094009381)) (node (lf 846776247694688404) (lf 122610379350219) (lf 3293453) (lf 846776247694688404))))) (node (node (node (node (lf 1597587) (lf 3825639449) (lf 122610245001371) (lf 3326223)) (node (lf 101715094462613) (lf 69823216705567) (lf 122610245099679) (lf 3359067)) (node (lf 123705863954585) (lf 1663051) (lf 1135037413930401964) (lf 102266661453876)) (node (lf 12684992683) (lf 14430134467) (lf 2072701) (lf 12684992683))) (node (node (lf 3422724115) (lf 105015911276715) (lf 53332555767837) (lf 3277089)) (node (lf 1286173) (lf 11806208975238511067168) (lf 123710025113761) (lf 3539301)) (node (lf 15235080355) (lf 7315529805) (lf 1958125) (lf 2064508)) (node (lf 7449600047) (lf 121510330671253) (lf 14093884496544902398014) (lf 7449600047))) (node (node (lf 46731190542357) (lf 68723839311925) (lf 139103322218701) (lf 3522869)) (node (lf 12684861589) (lf 13624729795) (lf 195720855257156) (lf 3506547)) (node (lf 385063) (lf 7449862223) (lf 974899) (lf 139650862661696)) (node (lf 1466419) (lf 999917878962077846) (lf 17249067233) (lf 1466419))) (node (node (lf 47830836387863) (lf 139101174472885) (lf 69825364451415) (lf 3244363)) (node (lf 14966595743) (lf 1630279) (lf 1071985919098699946) (lf 3441023)) (node (lf 129205167055019) (lf 15101206733) (lf 974935) (lf 128657893703776)) (node (lf 93091568025198314593337380) (lf 15101272279) (lf 3227907) (lf 93091568025198314593337380)))) (node (node (node (lf 147339658756124) (lf 12953526425) (lf 990912328639266970) (lf 3227927)) (node (lf 972878684850667668) (lf 140200686117039) (lf 140202699579551) (lf 3277149)) (node (lf 864779649745649816) (lf 12175328519692063703115) (lf 7449960495) (lf 119858847760436)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 14020088513050675216444) (lf 15906250925))) (node (node (lf 3422773267) (lf 855787295844221082) (lf 68725718556701) (lf 3522857)) (node (lf 2214830101) (lf 141300197744825) (lf 123709890896033) (lf 3457383)) (node (lf 3557072931) (lf 14832738507) (lf 2105581) (lf 117660227125306)) (node (lf 16040452267) (lf 990909030104334484) (lf 140203773386943) (lf 16040452267))) (node (node (lf 99516071190675) (lf 68723570810909) (lf 8265136760400524181660) (lf 3408193)) (node (lf 2214846491) (lf 8338874188302428700867) (lf 196820501119014) (lf 3187075)) (node (lf 1333096279248781320) (lf 16040730831) (lf 1859795) (lf 128657088397396)) (node (lf 3959840803) (lf 5973401685) (lf 17249050849) (lf 3959840803))) (node (node (lf 118208171548823) (lf 139100905971869) (lf 69825364418591) (lf 3342673)) (node (lf 12819095703) (lf 647239) (lf 7315742765) (lf 98966247473176)) (node (lf 1053944579064430763) (lf 6107603027) (lf 1777849) (lf 139653681234026)) (node (lf 93091568025198314593222676) (lf 14564368537) (lf 3514795) (lf 93091568025198314593222676)))) (node (node (node (lf 13691617436) (lf 33539064487963) (lf 53332555817037) (lf 3424537)) (node (lf 50031738724379) (lf 864796144299262110) (lf 1843297) (lf 3440993)) (node (lf 2885984291) (lf 120410416439491) (lf 17114718443) (lf 139650057355316)) (node (lf 8707709976289488486564) (lf 102762974726248130400632900) (lf 140754468831420) (lf 8707709976289488486564))) (node (node (lf 10403111059) (lf 1548349) (lf 139103322218715) (lf 3211569)) (node (lf 6241624093) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3441003)) (node (lf 368677) (lf 14832738501) (lf 2105521) (lf 138550948364346)) (node (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 1153061708313116862) (lf 8781505959783715651750))) (node (node (lf 117108525703317) (lf 139101174472891) (lf 1826911) (lf 3391811)) (node (lf 2080595991) (lf 5704818755) (lf 13355992209000642732074) (lf 3416479)) (node (lf 10994520702001000833058) (lf 14966972615) (lf 1024117) (lf 123159664394326)) (node (lf 12148170915) (lf 5973401625) (lf 2105569) (lf 12148170915))) (node (node (lf 117658348617879) (lf 9298023808193998979228) (lf 123710025195679) (lf 3473749)) (node (lf 1318945) (lf 118211393151171) (lf 8389500973) (lf 116558433779736)) (node (lf 7315234859) (lf 5839151171) (lf 8389615707) (lf 7315234859)) (node (lf 846777897163571364) (lf 104576584825608357357961290) (lf 3195149) (lf 846777897163571364)))) (node (node (node (lf 1695919) (lf 94905178115550791936065562) (lf 68725718605901) (lf 3244315)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 12986944728738600517712) (lf 3391845)) (node (lf 11476967587) (lf 1053955576194228418) (lf 17114718383) (lf 1753174)) (node (lf 3154468903) (lf 102762974726246480931749908) (lf 2089087) (lf 3154468903))) (node (node (lf 29138736029715) (lf 33539064504365) (lf 121510733455517) (lf 3391797)) (node (lf 14832345243) (lf 11880072519325024026691) (lf 9445746396616225063072) (lf 3359091)) (node (lf 12080947362) (lf 6376005711) (lf 958547) (lf 119859653066816)) (node (lf 11879702701) (lf 122609976533143) (lf 141304359002337) (lf 11879702701))) (node (node (lf 954848893111279762) (lf 139100906021037) (lf 69825498701911) (lf 3457353)) (node (lf 6375596055) (lf 13691822274) (lf 1071986469458690250) (lf 3539325)) (node (lf 102815948431523) (lf 6510223439) (lf 958517) (lf 123159932829786)) (node (lf 837768498751226002) (lf 6510288921) (lf 3162371) (lf 837768498751226002))) (node (node (lf 84628054144109948558278664) (lf 69823350956091) (lf 140202833862863) (lf 3408215)) (node (lf 53328528777241) (lf 1477229061658427460) (lf 139104127639757) (lf 128653061865496)) (node (lf 7315365933) (lf 14698586323) (lf 8523833403) (lf 7315365933)) (node (lf 846777897163456660) (lf 122610379350171) (lf 3162383) (lf 846777897163456660))))) (node (node (node (node (lf 1597603) (lf 4362543129) (lf 999920078253867210) (lf 3227925)) (node (lf 101715631349911) (lf 106115691405487) (lf 140202699612367) (lf 3391835)) (node (lf 123708011454623) (lf 58829979639883) (lf 1957999) (lf 105565196386356)) (node (lf 15906218155) (lf 14430134419) (lf 68726792364093) (lf 15906218155))) (node (node (lf 1812127763) (lf 105015911276699) (lf 68725987057741) (lf 3375401)) (node (lf 2214830107) (lf 106115691421881) (lf 141302345490593) (lf 3359079)) (node (lf 15235113123) (lf 7315628109) (lf 2105583) (lf 2080894)) (node (lf 11879702699) (lf 990910679573217476) (lf 14093884494345342271550) (lf 11879702699))) (node (node (lf 46732801155093) (lf 68723839311917) (lf 139103322218653) (lf 3359035)) (node (lf 14832345237) (lf 15235342531) (lf 195720855257124) (lf 3539315)) (node (lf 1368226) (lf 14027448523) (lf 1007699) (lf 117661971955796)) (node (lf 3959857203) (lf 999917328870719638) (lf 17249067201) (lf 3959857203))) (node (node (lf 1252017190694215698) (lf 139101174472877) (lf 69825364451407) (lf 3342667)) (node (lf 10671579287) (lf 5839052867) (lf 1941613) (lf 3473791)) (node (lf 129205167022243) (lf 123159329751244) (lf 2105561) (lf 138553498501216)) (node (lf 93091568025198314593337364) (lf 14564384921) (lf 3350935) (lf 93091568025198314593337364)))) (node (node (node (lf 1417373) (lf 105565532881048) (lf 999919527894007962) (lf 3277079)) (node (lf 972878685320454294) (lf 140200686117023) (lf 8265145767599913156766) (lf 3318163)) (node (lf 1008894837821505688) (lf 120410416455883) (lf 69826438324303) (lf 123157382692916)) (node (lf 12684992677) (lf 1744981) (lf 114852565098911132447113276) (lf 12684992677))) (node (node (lf 10134659219) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 4093911069) (lf 7121298999747529801888) (lf 141302345474209) (lf 3506535)) (node (lf 303139) (lf 15906480331) (lf 1941713) (lf 119859250413626)) (node (lf 12819226791) (lf 1761367) (lf 140754603065566) (lf 12819226791))) (node (node (lf 117108257235091) (lf 106115557187765) (lf 9298167940976811278492) (lf 3440961)) (node (lf 2214846487) (lf 1613893) (lf 196820500791334) (lf 3219847)) (node (lf 1333096279248764936) (lf 13893198023) (lf 1859763) (lf 138552693194836)) (node (lf 3959840787) (lf 48934106603545) (lf 17249050817) (lf 3959840787))) (node (node (lf 118208171532435) (lf 7084401006900703232156) (lf 123710025195735) (lf 3375445)) (node (lf 14966579351) (lf 712775) (lf 68726792478797) (lf 1245208)) (node (lf 1053944579064422562) (lf 5704933443) (lf 17181638840) (lf 139654889193596)) (node (lf 101716973740181) (lf 15101272217) (lf 3547567) (lf 101716973740181)))) (node (node (node (lf 148439304618014) (lf 94905178124558541550665770) (lf 68725987057755) (lf 3490073)) (node (lf 50031738707987) (lf 1144019871287689390) (lf 53332690051161) (lf 3490145)) (node (lf 2886000675) (lf 129207314800843) (lf 16040943823) (lf 1523770)) (node (lf 1433647) (lf 102762089264516544363790356) (lf 140754468700348) (lf 1433647))) (node (node (lf 12013756563) (lf 35738222026805) (lf 123709890977949) (lf 3309873)) (node (lf 10805813403) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3457387)) (node (lf 434213) (lf 15906480325) (lf 1712305) (lf 139650460008506)) (node (lf 4362477615) (lf 103367511432038939215052822) (lf 140203706269886) (lf 4362477615))) (node (node (lf 117110136316053) (lf 103916399665325) (lf 53332690034775) (lf 3375433)) (node (lf 4228112411) (lf 630853) (lf 13355992209000575352874) (lf 3441021)) (node (lf 10994736874783114616866) (lf 16040845519) (lf 8389566549) (lf 128657222615126)) (node (lf 12148170899) (lf 6510288981) (lf 2105537) (lf 12148170899))) (node (node (lf 117658348609682) (lf 1564735) (lf 123710025162959) (lf 3490133)) (node (lf 53328528793625) (lf 13826056386) (lf 16980484331) (lf 117657945423896)) (node (lf 3288703013) (lf 5839151123) (lf 8389615675) (lf 3288703013)) (node (lf 846777897163571348) (lf 104576584825608357357961242) (lf 3244301) (lf 846777897163571348)))) (node (node (node (lf 13825851550) (lf 105016045559987) (lf 68725718605853) (lf 3277083)) (node (lf 120409073868947) (lf 1581121) (lf 12986944728738600517664) (lf 3424613)) (node (lf 15235063971) (lf 5436448843) (lf 140203773485263) (lf 1785946)) (node (lf 7449468971) (lf 102762974726248130400518164) (lf 69826438225983) (lf 7449468971))) (node (node (lf 46730922074131) (lf 68723570860085) (lf 139103053766861) (lf 3424565)) (node (lf 10805813397) (lf 13356277955) (lf 15772442819) (lf 3391859)) (node (lf 12081004709) (lf 7449747535) (lf 958515) (lf 123158187999296)) (node (lf 12953460911) (lf 999917878962176198) (lf 2105599) (lf 12953460911))) (node (node (lf 954862087519248530) (lf 139100906021021) (lf 69825498701903) (lf 3490121)) (node (lf 10805829787) (lf 14228693186) (lf 1071986469458690218) (lf 3359103)) (node (lf 129205167038635) (lf 6510223437) (lf 7852433461) (lf 128657491050586)) (node (lf 1482805) (lf 123709622509781) (lf 3187075) (lf 1482805))) (node (node (lf 84628054252200188107210772) (lf 69823350956079) (lf 140202833862815) (lf 3424599)) (node (lf 53330676293661) (lf 1477229060987322376) (lf 139104127639725) (lf 138548666662936)) (node (lf 90673421238059478307651620) (lf 14295916739) (lf 8255266907) (lf 90673421238059478307651620)) (node (lf 1515577) (lf 121510733439179) (lf 3211535) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p1672699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1234076865f070a0bdc1e283c90f66038c3ec87a10e3616fc4498889003e12342d78805111a19c40a4855106d215342ad8525105203242268013070e05b444a8128912f156c2c88501089a031c0fd889582560b6443b46718822223232fc5bf091a16bc28380ed0f660f041e383c907ce0b94292859308221bbc38d855b05b2002c17f86590cbe1b5434c86710d5e0e542a184ca8d3b1a7417f4893911216fc24183830b6616bc402851d003e03a40768409081e0f1c21f88928d4322242df86a11106224628e82910b612226245879e910b1234245801e8d4316fc442882909ce165c20885250b5e16c4241847909161234409801f0aba0a344458889026e131c35086bb0cea224411b873d0e72223c39f48918e561cc4397888f87ae0db441a4885910a147428d85150b7e223c4488483070610fc2d9801f01d203b420783c711270b1418e4891911e03242df88850a3614744488013003e12342d980e301da1f643d9844c9123223c06488850a3a146c0ef826f1122123400f48918b7e146c28e85b3051e007a447c885111b149432848858b7e16c42d7848b091a221423c8333046a0a540d4853909ce1574444888b838e1c5a444c7c5110f080438c487b86f621ea3dac2d90f6a13143cb86c2866714bc1b383330b252216146801e9107007c3d0848d0b651f1609b87c510911fae07683c68593102420582c906391b3605d840c82971fac0a545fd8d9a17f23e2c7c503c92206160831c90ff132c3ff84c490fb03143f948398a9620e41d8487b87c20ea243cc1c703c921de1ca87cb099121962b2886490eb15cc274858890e715c441248718ae21622339c6cb0ce51a7e365869e8c2b1b2c30a486b90d61b9a437c5c30add21b62eb87e689b7136c207465b8d96196a435c6ad099521a62bc85a290cf136c1194037806e0282432c3b10996218e356868090c3141c2d1485f848a15642c6485d86f60efa42dc27d0b450e3600180070719180630080168d2f1a6434b482b800a027c415485590aa127a42cc2350b19215e2bb823f0b1918ae2bb862a90ab19ec348485383a608b2428c0570121213e24f858d0da61a4a426c4e70b29212e01d82cf075521262ae8847826e131a422c3e71011210e27384c490831b94355c6cb0d5520fe2ad813703ca20f63e287ba9077000c00284c2907319f436a86be8f2715941b582ef05b20ec43c98394906f082c048483585b20e52419c36b072920c608f8552905f0dac1cc482d886a165a415c31d081d20a62dd85948ca316ec2c945ef8bde1942413c5090995209622e85a08bd317a434f48238a121332410c2d709890b9e16982e705fd1e0e274858a8bc308d40fa44d78d9e1782190c783002d0c2626b84d506420c222f9c5f30019207e02383988bbf0b6426245dd8bbe177240ec2ef0761206e16c8819898a1f2c1ca47e187061f82331c6cd0cc5205e160832b05c120561be84088fbf174c40986770a021f7a409c5970b2a112c3f9467784d219da408c33505c1203e40585030a021e3c00a880d84d2165a405c5930b2a099c3c7c4410f1d14f606183390a79197635d865c9013082c2b748078dbe1b42402c5150f51200e36b858890031efc1d8467f8d9619fa33dc6e10cf51ffe353869a8ffb09b413587fc8fd30bbc265460b8c161b34310433d867a1fa23fec501002918160e9824f03e9179e00b85e70c091fee2a784de8fcb0e0c3f247f9857e0bda3fbc5610a221682316c5ef0c591fd63e687ba8fe7140429e47f18bd218fa3f7c5e90ce51fb622e85630b491fae30b86288fa716c43e985b28fd30cfc2d047e7841215ba31ec6d50c791f9623783c08d3b196430bc6d50d3914f62818014873f1a6430b43458b4a0d142d14397872e14f41cf461b802e02642ff86cf0c3518ae11d858c8bd717ac31547e38a9618ec37086bc8fc3120418b840e8fbf11242c946d38daa1b4a3eec6df0c751f6e1f0856e8fb30f942e0847909760f041e2838506920bda3bdc28b0ef50f7e1bd83df0faf11e41e047d586fa10c420446458bde19123e9c48d0fa3147400f467784ce00522f6c5ed0ced1f3e2e7856e8f9b0e6c3e5c6a10d7619d23e4c1e90cee1a6432147c78daa19c23e2c7970c811b7e37086de8f87153c0fa41ed882e16320f1c1e30a7e07b2323c2170be317c432347c18bda197a3dfc67f0d961b92231c56506e6118c17983b08f7b071c11f81e48d4f1b8435347bb8ab60b6426447b98b821ede1f7856e84c3098400a47b58afe0db42a547a5865a1e923d9c37b07c20f023d8c16709c91ebe27484d28f5b13a43bc84d30da21ac637086b08f5706cc00f47a98b7e16ba3bcc5590ef11e9e197818700291e9619785928f47154411184088f430a4c148801e8f3f146c3cec5bb0b5d1ab635d86ac8eef1ddc000479b80760e623ccc09f08111e5e2f586a08f271e4c33d4795890e007a3c9c5f10cdd1e461c5838900111e3e21f80148f1b097c27e478b84be097400a478983b600223c3c4df09ca064c19780148f0b0c4c00a47838bfe178e00685e30be917762ee80008f0312fc18c84e28eff012427fc001001a177436685f289fb13fc27e80148efb0c5c24384068ef7074c127822c8ef309142c54777802e178436785fe8eeb17fc00b45e98bd21b5a3b9c2c3058213721c3c385070e00223b8c0570755) (ReplayFast.packedGroup 6 0x2521c9c3930991195639288350fb61c7c46f85a504fa0a0c14281c704221c6c1b68413026e19541e483e70f92235c476c8e10d291f2610281528cab15bc0ff81530caa1bba0a9c0470f92054a41ac8350e3d23ae1b783710bb9238e1f388e28d671acc2b7484d841a1bba41ac6e50ce6212c0ff82050ade0f241f386f506da104c41a484b826e207e37285f510f208d4372869f109a131a0a9c3d9103d025e39087030e4e02540a980970fb7116c38f409791be1c9409b81c706f60f842b781ff10961b8c04b41538e4e02540e3837b02a6115409b83e1077e15bc17281ff10961aa4413415391be054c47581ff0fb523ae09b81c706f60f84425c6170c7a132442581e891d305140a1877691cf0d7c24e48e58e3e116c39046b38dde083438c4655841a2352312c3d1079a1d2a305c5ef0dd518261ae832088970bbc43240a783ce086435982a3014e008c06684198132012c303861c812f112c2d240958422025404b4239850a0a0c190409591a61c7438f80950e4a1c0c1b988df07a208e2134c4150ddd08e60e387690fba1cfc134876502ff05b40a9c6e31131025604a8720826b04d411c81b902a605fa04ac70311be02540e3837302da1b8c2d28726882b0fb44714095826e071c1b9838f11be17e4319816d10721a4431d86390caa1b8c36083b30e4e036c14185a10686005c2fe86090c4a10541fb849f012a182a20ac1c7083210542f9823d03d621e401082050095112e22588888c17084c081820510f1112e391826984d2112c22484fd0cee165204bc717012e1c7439084570e3d025e04b85830e3d025e04b83c90c161d2c3a487470e120f4c1b981c70dea15bc10685f90e7218ec36040978e361c7438f8721012e1c0a471c20d0add2386339883482ff13b40bf48df8afa160c3b142698b26165c13484fc8c171c741e58720812f0db40e3841311be19f434983b3093a127c06788e10402081404b83f70c061a2204bc0cf012a025c081860b00cd238609b836d038e180c319854b0d1217b432283f707ea20bc3608879012a0c7c023823d0206179431248df86da23760e3816c8843108446dc2db07291996000866491af1bec46b86f891b3188408148d786da104c24e849f067a005c3128103014e02b41fb83990ce61a223eec27d0d821f742d248d591aa2342360c2370d8123562be857b0e5d234e46988d50eba11943aa48d588b611743a948d38ed21d6c22b876291a3231438b415b82b61382467c3ab057e0f0a3c3c1670f0d233602c826303ed232e2748722821f039408746bb803a0d4427286bb02d123262bb85730e6501d607780749047158441148c78e2e1584462c8890b49230e26288c189d21db245fc0eb014122f627484c49177006424848b9898207542a948b78a4e14b426e48b58aee15c439b48ab86fe12fc2a9481b81de01da3dac1d50aa6047c0fa479383ee07f40ea813a8f07081c37746e18d921c0a36ac3ab018e0e9a367c5750aee1cba363c00303ae1b1a365c01101411b2609b87bc8d8f014c362c1f903ee063c09d46c386fa0c6418983fb05ba0e9a360c1c70d7b080409b81e4859b0c6416646bb89ba061c27246b9826a131a34cc55b0f691a2e2ad881a8d0f0f343c946858ae61e0a00bc6b9002d179635c85e483a31b240e840018d920002306c6c90c19181e36486068c5f1b3c31746038d96180a0b6c6d502d90af636a82bc8d071b5434346498daa19222fcc6e10bf1194e37086848c33194c30c46558d321a2a31cc6990d0505fe35d817e8a971b1c2a546338d8a152a301c6c10a9517e635e854a8bef1b0c2a542bd8caa0af20e8c63903a105fe319817e802f180c00b400d8bee00322f2c5f9001900062f280008f6313043d847c58aba1f1243bc55b10ed20ae1c5882a8f27156c3c9480f8ba6203a3d6c5730f591a3e2ac868e9153156445548738ac621ca3c1c5550f05215e2ac88568f7b15643de48818ae21de23d7c5730f5d048e2e781228c0b082430246b786562202359c10104060a8a29ec53d057118fe35d86b68bff07942fac6cb0c7d143e36a86b289e302dc15944ef8ae222ac28780170bfe1b3c2fa88a909e213bc00648b381d608b2458c03d00fd14f62ca853d0b2d22be27c84fb002917f62fe8016915b061c0b548ab885209342c648a98b161624126824b084e0032453c4610b491a3e021824d03cd17ee006868f0bf522962a8822c9147105c3a448a18da619f244fc5710b15135e26b80008ff71fec115412384aa1652090c123024208aa44ec575082e162244dc1830455226628485a0912f059c115489581be02dc0874107820e02740794787846608ac05d87869127168c444c27d0e3120a638e85630e4d20661be843b0b2e205414cc407032602ec3d28014852f0a6400c82968fb31b5c34a84290b1a02bc24f47d388da169235fc44b08920052222c445088e0052350c011002609ba338c3cb1065197e0fc81f5018a01722a1c73304761d020a4c8890b7e05243e9433386da19c20a4c5bf11121a840a4851d035216bc23c83330a72139c32f853b0a861c0c39087f304da165c40984110e360b64338c3d71031197e2df88890d42224c0a4851d035216bc23c83330a7213dc27387030e461c7c39087f304da165c40984110e36156c1b683d70f6a071444b416d8d7e152a0a4c889003e)) (q (ReplayFast.packedGroup 6 0xf40e484c7099213cc27a82d309fd1286466826088cf119c3fb449987860d543fc40ab838214e2013c0ab004d10be15f82dc873f0df421883a8854b1e5c2fb419f840e0292096c4290486163206ac6950fb2019c2f9402380461c0a066c20702020a92053c2c101330cac16e402380461c9a024c03b0759008e390839f047e15f40e38023014e033406a871b0846215c36885f10dbe08642d283450b4603640e386d10be2085c0cf82190dae17d400b87750c3e20641b88655013204b402444198fe2215a066c5d71111029e1cf823f0afa071c1c7842f014e116c230888909421264443861b019a1b5c36885f50be2079c20c821889430dec1be88d2893315f40e3820509de116c25140a7871e15f444480d5014e169224bc51105da21ac3fb442f8bae008a213c57d11890e7e39285cb00450e4e13e85a4814f029c38c43798afa224a15dc2bb080d029e2be8201014d0cf62608552864b002c17f42eb81d600e215dc0eb08190a0e05c803100b509be19385e282eb09042c58175042d09a61ae82eb0601008e0118702820713d435c40a584fa012a03fc5a505060a142c68589093a09bc1208325064101e61948366809708ec08082a280471c9c011807f00961c8410888b50205012e3908079040a08040ff8023042201fc45a826900961c7c20b849710ae1b6c34b86d10dbe0a0c14282770b0a0844052888884d3084445a813310ae1b5c38f871b038e0db430141338846228a03cc7210046084403f88b500f2040e06a871e80f301e432286dd10ae105c38f407984fa0a0c14281c7047e21e409981e7025a1c7c20b845b10ae1b5c36886db0ca61b7c34b826909de00f4081807909420cf43ba84d706f2180a134c8570db61a5c36886df0d6609bc24f85fd015a2362081c45b04de12743ba85e309ae0c7c1bc83f481ab105c22d8857100e169204ac1030bfa1882011c72700461c82013c42f0bca1a32011c39300fe02540e3823f042222d438d802303fe081402585a50dca1b8c2fa867f0c92086410b86d307e6071c11f8211116a215c454858b084e05d42b783c9073e00342f286070c3e009a025c45d073e15ba011c71b06fa0fcc0e3823f0c36033436b86d10bea17c436f81e70432169401184610132187430384a30095033630d81c7047e215c2c58411084e09a424c85a50dca1b8c30a85f50c92079c10c803b00460ea41e4800d0c46181c06a80cd0576012a24cc4990c37071c11f861a8577002c0404027804e012c04c81eb01aa04b41db83b30576000230dc8a90dae1b442fa85f10d9913be45487f10d1d128e22f8461038e08fc24c86d70da217d42f886df03ce086410b85a3007a186a24cc45f08c2071c11f88570b16109c13485e30eea12642d186e50dc617d43248623043112660e3823f033e085c251864a84d3071c3234067884e239a015c3b7076200ac03340958726084403f88b5012a09a438d4497879215ba134c20504d2222204ac095092e17d437044978dae1b9442b84970931025604a84a38bea1b221cfc3e107da1bda04ac3f30c961b5c37284ef0c860e7c2518857084e08fc2c588a907e6025424cc7f705060a1441a8774812b0a0c14281c708be117424c80170eea187c30785e302ea087404c80951161128e36b8857084e104411f858b1152192c13e8283050a207c251883590ae109c11f858b115213d42f1481f85060a140e3823f08aa117c3ba871b0bc605d410e8093102913be36b86e50c96215c21388a905060a140e3823f10f204cc311812d0bc617ec10e87750c62117c0ab84ef0b41009e1bb80270765188e0e3813303ce1794011861f0131128e37286950c461dd419e8103094520660e3880d8c061b5a323c13302ea191c31d4049809207aa020c37100820e621c9c21100fe22d41c9872090031ab42fb47db88d620043fb43938846215c11f86d70bea071c09b81eb0dae1a7c1c98602814b127c2d0849d01ea0cfc15982b70bfa062c3108273014a040a137c45f04dd01fe03f87028f931fcc2ca47a5808a020a350c45d0f4901fe390807f0e4919561b7837109ad0256013806880ff195404a807f0afa1c9a1a3c80d09fa202a03fc07f0e4d0a661b5875a84df0cf424e407f80fe0804407871880ff203c03f423d8d3e131a03fc07f026e071c11e845508ba167c13787db0c960a642cb82350432024c20483830e390a6622087f284df084428381c70b2a164c11a86a1088221e4137863b031617c410c80930a720d9c1a387c9081d08f609b823d0fb61b94462423d8422165411a88790c761b7c468407f847a1154230845f08ba04dc40f85a304ee0a0c44981c71016206431d8643073e202c03f82990f930da42fc407f882216443c7818d05620ad442680f507b2011c3e4807f002e0dc430780689033071c43c81e9046a011c2cb884d056206343c747db8d3e1f6a406c441101908f642585a0826708f409988788d670f2435947db89ce211a3d2c36b07651b360f380a904310c0e00583028cab025432a8724814f1bac2f786e30c921b942fa81c704fa08dc05346558caa1c6a30dc19f0c350a662cb85930532102220cc023083119561088096818b0d4435b40978876165c2c9819306fa206404b80c5002a1e942068031117d025e0c9837d08760eb419b82dd002a0b0436640958e061c8439380970caa) (ReplayFast.packedGroup 6 0x159438e498188461cfa4bfc40712fb0df416f495783a6137c27c88af121b095c4ab481985de0dac17e87c10c6509ce008801304e51f360ed823281ef0e2448640dd81ee127c06e80808a1b051428684cc8eff1eec02083970efe0e52135c26b0a0616523dec37d084a1adc20647ab90660e541b687528f4b073c2fc478590ba1c7236ac03b0121193e2a781f887c7015c1f1464d8a3a1f3219cc3ab0daa016a137c1a90a7106e61ab80f10f5505de0bb81b9029d098e07d87a484c30c640b44069804201a20f6c23b0096193436981ec830f0dac2b1883882d70ce42e7816b056a0ac4061820d002a061c117822b112a037c0ed8435014505ae19c818d002a02f43de822d034e076427b816a8337098c13041798812101c04d8784816309142b8864f0dae1b9440c82a31102217c0bc819b016209ba4bdc38b001125e61f0885c8bcb12f42f284b292ef16042bf872e8d73204c3fe85950d72164a4bac20911451f8e2cb87fd0b2514ce360855d0fc5058e0b1801e896f14cc25b425384a6094400a44478ba2111a0bdc2ef107105de0bd817692e70574115497186ae007a4b7c5170a32007a0f6c3f30d9e07b24b6c22b045a057c4b5c09b002925a627b84e08d7b10f421c80148c3f0dcc22b862087c70dec1f183aa8a77015c06080c30c3e15441d441e78a8a14ec35e403d8ab200f40f343bd89d2151a03ac3bd00e907f60c9819103f9259e052884b121d25962ab891c92c702f401a4961805e01c2459c0f11165052e0a584c886bb0bb41ae83008faf0f943eb495f87a218824aec43908191d8e4ae876f0aea1d8a4aec5710af61d820b4c4e309ba06b40b4495b89ba13842608347835605a2136c26d0b250bae2e7834681cf153c2a680ef05d500d6073803492b3106c4384957813608c24aac5090e21254e23e89518a3616ba037c06f0011253e0768038929b06040e1494b894a0424457853892931a54403890e928f0f941df494585b221fa0abc11b02ad0ee623685a501b60ee24a1c2ef0a1221fa4a0c471003d24fe487893d900e0e4a49dc2d912730bbc43f493786d620342c4493581da0a52499c00f08a500d601a80a0926304cc3a5841b0eb9196e32d82fc8eff0dbc098877e925f0584115492d902e103c20380bd066a114a495c48b1253147c2d749278a4216c20d8c1b1003d1f762ae87dc83d308140f4417f8ac205fa413c561104d1f762be87dc924b15943f441758aee05d20a9c55f02a505fe2bc817e918b0f3c46248bd8aaa22f2467c37f119d0ece2b183b2872715f41c941e38402078a277c55d09dd04b62bb812c84d30f4413446bb86ae1aea43ac55510e921a62848868903f155c40f44678af6119a020c55f00811b062ae86c091cf130447342c5869e0b12251c0350945095612a85968ce3108c338411d823a04ea491c25b0b31248601d81fc923f14542e3c5c7051616c2089c113098d247621188708d430f2c350491b8aaa13a434284c7046a04ac0fa42c5858a0bda48cc4f70b25245e1b984650c4109262ab8249122b10b42c648db8aae10ac46d491385de0dd432b49118712154a1d9c06508da0eca3ccc38b0f31243e2bb823b0b15243618c8406921703dc24f4909858e0bda483c09f0461241627484c692071ab437388729203212c15148ff85860b8247ec09f081923ee42085a291f3108c1eb854785b2155434584c50a8e1e5c36c858891ef0b0c16e46cd85861b3203bc091011e00bc03b48f580ae0ea2479c1d30e3223c611d871691df1dcc04c48698ac221a2473c16709c5095e12b825900290dd6353867b11ce0ec41db851106ea191e1bb864691cf1a9c265444b87aa112a46cc37b07c20e9a46bc33901920052223c25f088e11143f9825d0b29097e2cb859304be1fca136c4fd04da165a466c69f099120862aa84f31041040e2aa8102815f019c24e849f06ba02bc190448d803e1234321c28f0b65066e2d1834510c6066c3ba442586fa190c40a40ff81fe109424f47bd819202f411746cd866e0b7235fc57b08ca168235cc26b0d7d16f609d81fa89ff16f42c9412f898e1ae409784fe808f011c366441988321ef23e6c5bb0b611b362ae82d90f9a1b32462c2ef05b20c920f1c237038e1f12021c24d0086078a235c46b0fed22c616984c891470fa42e0856e91270a041904887884620ca350c5630d4121e6203886b86ae1372431c0d101a616922dbc5b70a4e16ca42dc5610045212e369864c8233046408981e4908f0b4427f483d882212ca41ac557083615d42c6481f86da106c1cc417782ee0a821a0c341099520760b284e490330914150477781c201da0f4c0470abe07a2366c1370f750a161be83ac816b07e415381fa816715f414288a6815b02cc15180b1015a20ba059c0b5016620ba361c4730b651ace0b284de8d2b15f442d468f8ae2217a346c47d0f3d19561f281118bb21f9a036c06d022107a609b883d03d1192e25c85670969191e267806511d1190e1a8840c8c47039408846218aca207230fc05703ed1416008800f0a09187643184ce8c370bc41798776833b08b40c2823282ab067408b8154847b155409b823c8c0f0df41cf843105061024361840c8bcb039408642a58ab60b641b682a5098913be0e486028497155412584f50b15128e07380708407091410185f50d3e15540f181e50086))) (q (q (ReplayFast.packedGroup 6 0x17bc45e819e84530b7c1f4839f04520df44ff46e18c8a1b8438b49ff814e263a4fec0230e2d27ee3b789f98e6e27e438a46b786fa263c3de86b7003610924fcc559004526ce0dc85bf0b6e1f462d88489090e1f42312c62513661d1a4d8c9b10eb127de38d84230e4127d60fd81f5041601724f9c551081a0aec01b46c38b821b0a49ec93d0c5527c645a858c8d2b18ac403869493df0bdc1e249ed916a16342d587370e0a1a3c39449eb8b1a16ac382885f0e51067e399876b0eca1d040cf86fc93d314dc15b49e787d623d24f2c76b0eae1d94443874c93c71694284829c93c30d5417b49df8e6a1cc4211872a90f321cc398429985321d42434c47510f2102a412c8250d2a1cd4434873090f3037c25c486b862e21e2094c163025106c618b886a8253137c0d8812893bb102420684870d6d13c605d84f0937f1d1c4af874a93631d5421187469353007c271c4dd035a138a420c9b90f7a21041d4494188ea25024d0c9b90f7a0ea42448424904b1d1439d873f133a20924c7c40710821032445c88b0e0523be3ab8765053a1fb2420c0eb0849204642085a88eef0244363877701191e563b6876f134217a443a4535814e0b7419a8406869b1cd413e8742853b1ccc13e874084a310ec408422988622042092c4c3024e007c092851d0b6214d40da421f8b1a21d42a141b9853a263c1c482c3037223bc35e83a5045223fc15f82c1000e0d343ca829b04a2087c113813d041207da10fc1b911de1af414e898f07120b0c11488ff05820afc1a68795053607040038005043e26c23cac1a90aa6089c10f434d852226a43ca87a9069a007a4d7c47106b1266e4d78978844f074c1134971835606a40ca422985860b041c484e313361dcc114840f01e225c23cac2910f2926de0af84e293530a44149801f090e146c1ac48ff81e223fa113c1d9027908960e98226843f089410f819490d321cc3964671886e00522d6c74d10d21d42170c3cd10650ab606380c903f50aae15582ad097504a60948008853b0b840dc89a907f62774078829d01e21e522d5c23f04761c1a170c1b911de10c42d582e101e219c4170848101e206e4477801f036610c44de85ab0d7a02ac14b426f836609ba170c2e103720cd447783a10b561af416e800702de0a5c0e085d70ade1f9c15389b685c306e4477837d003a1adc4c7800505c102ae2eb80aa8b5706e44778431135203c42d585ad090e26fa4ddc08b041d26a6477837d0372263c00282c105c1263e0dc833505b90b86170840e91ff006c07486b7081d23be0dc8817866a0b8a338c67109211e462e788e285c302f407480a0844f095c0fd41b985c226ec11380a703711df63cc8008837306e426e84e10a9a08a420642e1902e0b84113879113520a7417082270f2226a440b837d0efa007a40bc227036623bc4ee4791902e263c4ee801f0f22101c35d835711fe004c4ad49dd8366056c4ad49db908221a24e3c799138e101a4ecc01f06a223f61c588fc93a71d5c4e986fc93af275c3a7855f0e25275e2ac85570e1127561e383bf07ce128a4e9c2ef064927462b0876e939f21a43a049c1803a0a524d7c481003d089e4d789c105c21ef404f822700120b0c1be8552938f0b0400449c1935e26a41be89c1053a271c4e883e9139e0ea24e8c9a9053a0074248887b139f10943de49cd8046269e2aa89a6939704dc382494389d2250a4e4c02f0011182e3058392938f26bc00e837d138b1adc20349c38a121daa4e0c9af0f7a03a44dd84870b5a16ac23989bf937a09bc00f49bd86620d9a4ddc9af13730df40538406936f04f40ca49b586d621924d9c3d70ea926be4d7881705c21e44206809f044e26c600482c30aa526be17089af102e263c14e8817003e121c3c88406935f205c17080190f221b2e365840c935b26b42be85790e6526b639b85810ed9109601884249357232439a85810ed5268e3a8876f118223e43b449a191861dba365c2df05c60014365499186620b8a4bfc011002609c2170c2e112fe26a400f89a313420b844bf89a9003e0a443de82210b320df435b840708aa06a40d98277059e26ac4cb89909357001c4d5853906620b724d5c5690f692686170897f1352268400f49a981e203a440a49a78aba1c4a4d2c3e90921182e305819e920b155448249a19342268e260899a934300644bf800700061ef4050801105b9267e0b0812893330a4c00f43d987b226624cec8b50afa1cd24cdc1b30356137a4ccc9850edd265e2b08726932b176c29c49938aaa156c3a7498f81e203a42054671803a0a72212c0b901410b8600d8671003a0a74170837d0ce2006c0018487080e10941a980a101720df41d485670b5d262e396836b0e550b86338801d0036001c00182e1102e0044050829d090e102a338c97f084a08842cc837d000e09dc16782dd0656239c338840708aa1204414898b02561c9c4c28725131e1a7c2aa84c893170df420384811052115447384250442166413b898b0c0a264639283d90e4e26344c7c6e50b49263634f89889317007400d829a931315544c3c4c9117a04dc38849858ae215e43b542a9855a0aa429c497f800e0b7a338c48712fd15ce3b7875908ba1d9a1e9c3d30eb50f662b885730ed90f4e3b486710ea10f3e1ec83cf0dea0f4c3a543cf87960f3c37d43d98eaa1d1c1ec86f69307) (ReplayFast.packedGroup 6 0x17f2157c50910c909ce17488e884770c5400f4225802624ca0aec383081e027c0ae815900120bd410ec389003e0274207408b8ab61c6a029c08b102e014a0dcc8890e4d06162a88401033904f612b81d313e902863b687110d1e1d02049c363135d022e09e81b90b6e04f40298335085e25e416e8005014e10c421d86bd074a10f41d0837d082206e4167840f01260f640c280350142006c00c80df137a148c04580ab11dd061610e81850e4d087611281d303061e8a0c2c71d0e4a26341d186d708ba21d43b24093814e0df409e840f0126014c19a842f12f223dc16e843108761af41d2841103721dcc3c084e3136e141c28b852b02a206140c1801f01be05bc11d81fb04e6155410e42738d861dba10ec1c5047620a447988b513e21b4436f85f1104a087439b423b9052269c13989fb116a27ac4038824832b0704129819483bb15742ad87088363173c405416f856a15a4157413d80a60ff41fd83f9066a06e416782dd085e23dc1718005000e0e8421e83a50d7a10ec218816f027a12144cd88cf0aa6138c0d881dd10da01c4311883683630564392822f046a1a14391416f8b7e1f4209ec053066a0b8c218843b0d7a0e9421e83a105ba001c00283fd08aa06e4167883103621b2c0b7813d103621b4311808b069904f6414823b027a269c01181c1032a09cc11a82ba8d971154208819d03a6269c1d187948363014c19a82e3086210ec35e88f705ba0fec0dc87730f0206c445b85070a56057c0c2849101ca0ad439386c39052209437282c18d5608f6492871c813308f436b405380a60e241608099080d13c62ea8868896f0fb447a44b587d20cc2195c05d0d890b0e2408485003d08a634f84c4834f08ac0d382b0844f1d5c388874d0dfa067e1b583cd008d0266375805305820b0c04c8227096a0e24003800503720b3c114819f05c60044009897f13e604ec4fa832a833f06e40298005000e0e2416082c3013212d41138229059e067c1f683e10ace1f441a6c9ab11dd067e0dc8053000a001c1c482c10586026425a82270452115416789a1033d09ce39a89d1004508ee11d89ab0ac20d344c686e5112d067e11d89ab118e1c94372819f0aaa1a7c47a898684530b3c2eb84f105c600444f988bf13ba08a42b683c91346004c09d8011132611544cb872504e61b144fa865f007608d41f386c30d0a12dc3ab42bb8d0a1cca139c0111356115413982bb05660f9c087422993261f9c4cb872500461ccc39882290e5513c636588110ada13c44ee8726902326842b7876f0412265c4fc46cb8d9615b420684f189e222fa113c6eb044d1b2e2ce856f041222ea195c9930e361c944c387210f2e108c36c88750e450aee3128993131a1b942d089870d4617b428489e4844f014c160838905860aec1958099059e1b2c39342238446089c0ca46cb88aa28041d1c561130a0e8a25ac5d50b26014c16082c308ea11c400f84e3096a1b2a1a6c76b0eb20d3428488110fd11b2e160838908ea1b2c1f4884091370f343bec3db0ded1b0e3be874c896b014c23a8471003e0b040dc82c309c612d225bc36b073619bc33d8620896b0e2436183d908de20a422a82c3059e154c0e9872707470e8c3924331896e12d211dc7370ede0cc411d8744912f278c2d0486b85de0f344da4867826e1c223d1c25704551e26113822a8efb1d3c4a18746880b0dac310422989d223e2094c34b06ae14e2062c6ab0fd102661c482bb10d626a2029c97d00a6026420340538dd608a44be8129018a0aec029832b890e007c16fc5bf1121014e09483d90452014c4be832b046a0314206809b057623f422a82cf05ba269c16f8331002609d42eb8405090211c441484150e4a263436b858b09d2274c3ab44058bae105402d83a910f62692195c12912fa08a402981b90b3210144e3832b03b225ca202c0c511fa0aec202848700120764497801e880b1154167872507b2265c39383a3931a1b942d0818f8a121c8a094c97d04520e8c2028799080e10240bc87a3013a063c18b8009098204a2202c1b90452219c44b81b90452219c4be85350f12154a1d1c22903720e8c3be81b904520e8c44b84050f1208b244bc8fd0011219e4738405024914d62a7840510cd0e8e0ec8896824b076409243318eda1a143b7432b880e1024195896a824f188438e412582ce08ca029c2290372074c16f8053066a0e9435e825711360892029c2df06fa08a40e98053074615b405381f90aa623f408f800880a70b7c1be83a900a623d405382dd0a6a257409381250011049e24082f709460f0a092c2cf04520b7c491837d066223d40dc853508aa029c09288e703a620a43938a01024e08ac11a871d13a61a1439249d38eca1bf41ee89138dfa244c4e94a0183a6154a092c37d05760ea402981d3090e154c00488e702490cc616f83e9073e014c02c81b906fa279c11480a705ba14d415d833108e200240e9801f02c208ac12785d50bc927fe39084230e991a1645e85e90d0926ce04e84750815267e4cf801e84a3122400f422984520944375c5cb0b2508a611482df13661bac45dc9a7132e27f2418c01d11751bae05382dd00220cd44f9837d0dd6175c104856f074607e441886c48dd70cd400980a712fe1bac1d1856d0f2523be3938829033e209428488ee8dd70df44c783a8833f1c9437286eb0d3e)) (q (ReplayFast.packedGroup 6 0x8c395873113be1c144e580958436091c2b082d907ae068440b87bb10ee125c34986a90dc61a7c2a4849f0ee216943ec81e901a2025208bc383041222e406482c5081e101c05e8225115e04ec1308169001200c432740c9870622e449683c713aa0b3444b840913920c4c112845301921e4a054c56109961444190407f825a09042b082bb00fd00d639288b50e4e22d43ea80350aaa0df44d585610152045c39987570eca0f4422e8497002e273425b875708ba0f4417785610aaa1bf4489837505ae1a6c3688103099a04b43f685f30dca19fc35583b70ee201942fe41178faa22d401a80a90ac215542748509022e0a7441289490dca031439d429d8a1222d43ea80350152045c2848561139a08241d186a90fd21c7208bc5610e5a1fa435686e710f102a64d5897905ca1c8c2b0855509d21424413887f0d520b3c36988d90822162201ac7d5006a1c9445a89a30ac219a44c989ab07a60e0c2b081170e66150c3b2829d015100d639288b50faa264c1e9871b07060b6401a856113561c8c08bc2d909d2142445e89450d361a8c3cb82e505da0ba435386b10f821b641df88230f5e13544b283c907ce045c398831f0df500d61c18993116a26ac39b88c111861da4351879708460f5c2f686d9072e163c01d8235047e1c54104879303ee003c112803487a7264c4d585ad1052264c16c83d30dd61d5c3b2887d10e7117434346eb932613a4284822912721b5c4d8887087a70f4c3e588c28b5b20a43a587470e561d4445d845d10e6125c37186eb0b5919a64c9874f0e721cac3a68751117613a44a4460f85b2262218fc3030c1e0c7c33483609133001403847d5916a1f9406f84b591321c7206fc37d08621f541f484b501be0ea244cc99310521c9c0c788988fcb0f941c187e5119f0efc1628896918f1d6c28487568b5b0ebc41487e90d521ab430b86e70b4616b416c88c2917f255438a48bb8e9a14243a848b58b7e16cc18a83fd0b5e141c28e852500a622d43b98411003e0a3c4c1871d13561c9406286d7116f155410f48b58b7e16bc18a85071143260c38e899311331c6c39288cb1275225e2038963081d224e2118936911b0d4c18e483780220c72365c01b138117262e486428b7726e42dd442587161b2a06fc0df08490c8e2bb83228ee7205414280e9084916ee40a842505090fee0d5896907f6246217ac5bb106d0b6e45782f4815315dc211858d0dae1a7c16d86d10be219cc1eb82d90f7623e41ca839709ea15241b78219042e02a408a877290fb27fc3b548758e5a262c31048698036007428d82950b69120e44685ae862b0e0c241838907fa16dc28e801f090603b40748315081d20de28a85ae89b7153404f84db07f1206e26f854f04650e9600783a49017127c4054389890616ba166c3890599202e39f862b0e611e3627e84410f1a165a403c15f07f11f862be88dc8f7b0c64004405580aa0e7a3d2c09f0f2a1f84144877f850e007a0fec1fd0d791bce37886f30c561bfa03cc53900f2138201ac9f308120b1401a47738be6183e47587a50bb9166627c88068a5b165c29685988b371744416457983b208c21acc52f10161fca19dc1ab0459099e187826706750ad60df85191295099e2928358817710ec40989190b261fcc43e80bb0f7a0a120edc50304ce166a01ac035078d03f61298287056902be001805c80cf20ec0ed8552805715e444c401785de104435e8171002e1b9437186e90cfe1aac3698697124a0edc4f8849f0a26033c057401785de15c424b85a10b4a02cc28986eb002e19f4349860f00ce127c01580fd04711bae30b86d310421332125c70507261c1a0c1c25312d904c616c86170da61eec16d824b030604c42f9800d0cc623ac186816d0396000417482bc899b09043b9445f86ca1baa0d0c2d908be11841eb8247084623e40d084f50dae1a7c339877e834315c412581830be617f428988170d521b8c26681a10b45205e16c86170f8e1dfa15dc57108be118409687730be60aec2d1424189ea090444f481182562482130c007097e098226cc09b069a1364405c0c10971201e18988e68fcf09dc119432d83b60cb44a7801e874312fc18c82f5074208723e8c09b081d1e8e0e9890d00290ffe2a683ff136d1e561c1809f03b60cb43f08233090a059400f4787898207643c346cb83b60cb2318c5710dae02c413f86ca8bd317d4058421b820613d410d424789e60b6c10dc5e91239055e08185e9048d036630b8649020617ec2f186310eea036410d815704311dce09682388dd713e402986ea848f13d4123889e859b12fc1664771828a1c4628984cc8dd713e4189824d88660cea0c1c24d122904760c1811c8d97092444942db85b613cc26243a38d8615441d146c38c2e1b4c48d40b781be02dc08646b3826e24121d1c50f0da621d41d187ae8ce3142439942c9803611d4164466d86fa1dc21d2c37d00b20e9217fc5e70cda0bfa191c23f038e085a17fc2ff06020c8c1b040fb81f60c82311c37d0862279a26cc1790816154426c82308ad3188421ec36b0e351006450885e87fb121c4a8425d84ba1e3a1fcc1db120d0e9635e83ac86230e24204840701360c4400a43a388220c14203432d813e1e640ce822d081e1af41a680c9065a114a1d0c5190d650d362198670862b0b141e342f5862e145c26e42bb8a26) (ReplayFast.packedGroup 6 0x1cac39b801f02ea061c17581b10ce2139c06441878e56157c39681df048e0bbc1e6888b030d05d639b872b07e605d421a85cd0b26139c39584f70ce203220bac729032e157c39a824705de0f3415d818702d619f433f81c903961f1c37288db0b4a00ac14085e70eea199c26b830d05a20af208ac6e51116180a013c01701f211cc22a8027101e173421a859309ce071c41484f70aba26b438d81150eb61cec463827d05b216a411486e4804f005c07c872508ea11cc22a81df004e1c6c4eb882902ea01de085820d07de01da0bac23f038e05d40d086f682eb15dc0e3811586d60c9a013c1df13ae071c414849507e6009c101875b0e761d642be893d04fa08dc215842d07261b9437185f50c061b4c324837106de0e440ba821703d6003408a800084070dac0e38829040615dc193c6330c720aea013c1df13ae071c39c87510e9e08dc2be893d04fa24fc1c983270dc61b4c324802681f3005c07c83ea887b0a3449340f98bae03e441483fd087903e638b880f0e361c74390872506d603e2222c487087b122421dc01f08430a341fd43eb93060faa1fdc5bf0a3a16c21f5c7170e36157c0ef83eb0045080e2af87430eb2080c3b743eb802e1c6c0ef83eb0e7604c611b813087d711541f581c70e36157c24384890b7e1894210836b003e147432682ef07f620e42c0872288431d6400f836b0a3a0bbc16c82bb0b6220e433e81a9035626ac30b884300f10fae38b871b0e3a0dac07c87208113159404442f386fa0faa0f6c21103d905ae2b282f282af15540ab412382d6048a202c5610ee10bd61e582f484d7174413584450fc50dd62b2837487d721041d340d98aca03621e9c55711250cb604f832c812f14fc04b43c78aca24e21dcc00f09b1087e464821e85e70bcc3ed43a38ac2125a0d3c287034d05ae2c8816a8717156c4a243598aba2332112c5610449086e2b1821a8193156c06442b5894e0ad218fc55b08410656009819485eb155c44342ed83b2267a023c3db008d0ba62ab8958807b072c01e405587d60152015c56100550aee1e68404853b11fc2e4427193b21e62130c3d10c3d076e2e981da848f16744ce42418326235a07cc1c70abe108c2bb880d10ad022607c849b0111089613f85130b4d086e22e802a84331e0c38c40a58c56212c052420585b21a12013c175004e0862101c36b07261f8437141d5877a1d0202ec0310172017204bc1c50a921e6c0fb40898c360ec202fc72710e61c7200bc01700be0df404b843b0ace0ea440a83a70172014c27e86b680bf005c10185b900be10d4416835909fd017e0ea801704061e742dc85b30366052417a880f090610fc2208295126a038c074820500be02242b689ba811315bc04483f0840b00141c5888d081d080e00b82050b9a080a102c99703aa07a60ee89fc81bf077401180df0e56272c37882d903d2152443b42038b3610d41ac859283ab005c0b4c5cb04d61e3c3f141178ffa165a07bc2050ddd037e382885b0e29036640087e88193159449d40c58706102420382c513a902a6062871c80ff0824437403586fa10c41f483a6802f00d440287270e4a00d4402807f01be02a400b87170ac22734056871d0ac21bbc38c872108ba182a056c05704160fb43bb401780fe005c054c3e1022d005e38b85d7006a01fc06f8561100a273410484150e3a1b1c37783d50aaa0df42b0872108ba005c07b88150b76101c004889501d20c4c0ea84a1056501fe01a807f0fca264c402899d0ac2032405480ad0e5a1cac4c587290e0a272c17783cd05b2055c10088770fb623342158630815b158405685ab0baa201426882d902620dac1e6888b01b2180c40c83ef0dae0d6c41e89ec82631cec3858201038e20fa056c7090e721b04100827d0bd102a638b803500fe1f94402899d1326032438e85d5132620144ce871b087a04b41e682ef1112158437788c50cb2195c33087190c2e1f1c36f86a70cf617bc3c18157104202b41dc80a8825b0fbc40440c98fca117c2b084d107e60324396872b13160bbc1e687db025a1c1409886590cfa23141da86f100c6213408583ef011d04b6104819b016503263f2845f09a20324076871d01b31584177812d0e360dac3ed80d902d103b62ea820d02160fbc04784bb00ee03b44f441a1840a20fa06cc36b05b2158446286590cae185c3e386a70cf6208426288330fd21dc4310842d0b0e167c06c41698dda071c09b85f90d361eea064c5d50412066c06880c9025a1df43a3412d879a0f5437a40c981921c72068c10b07de023c03b80ed056503262b0843d0e3602ce16c80b3038a17e434d866f0f7620441cd40b385b207dc0fa803b02561fd203fc0c9016600d4402899d00fd02ce396872b0e62277c439407f8c4a1c8403f816913261c8431280d10cfa02ca068c9930e4204b412086250c2e2084068407f93261c8431286a90d5e1ab430b86d30d2e1b9c41089f700fd05a636b867f02d21c72059c6e3016626c40b4c45d0ad102ce096824110e213cc05940d181661b9433f80a908c215a438e40b38ac202cc054c5610ee202a417683208193264c2b08035100a034408b856d07ce032401189df0e521c144e586f113da080c36b40c9870622e406482c5081e101c05e8225115e09c409d87c302d1045e1c188cf078103464c98035100a26742b0829f022e)))) (q (q (q (ReplayFast.packedGroup 6 0x1044392801f0a2e1c6c16c860f0d4617b4170871c8143008c22389410baa20a4392872701e6039c0e1818d0a6e062c0c087fb045e1c6c0608411030a0b64274898d0dae0282079c09d01e6070c0c58181045d039e01180e706c6007a073c02312821754414853909ce041438d850501ce05b41178185018303041f784b2830b100c00f809305ca1c8c0bfc509071505b645687a7000e007c087c2f9012504161dc88ae81e7008c2238941084a175404e806707b21c9c38d8105041e01cc079856f096212ac2788539065e0b22082c023088e019c04e83ef020a0cc41a68185033a103c0e2830513261c8c284810f06d603620b4c7590e9e1c4c0cf86fe81bf1c7438d83cd01bd04960e18181031608aa08fc01b00ce148a087c7570e761c2c3d6875881bf1c74392871b0e321c0c05882ef05b2196a060c4b9016e043420480c1114903463cc816102b20c4400440758cfe01d205fc0bf057103162ec820d01a10256372811a80eb0aec3a64067804a02742128124804b006400d82028047009401185bf0629013614585b28047008c026880f04b9008e02682eb004a019c00b848509020e0c2eb88e30046082445c886d0776007c03a854f03ae002418c82cd09c60cdc171407584961b1428c81bf00120144457810f00f206ac15b4023932e264c4fd802302fe277c0f480de80cf025412e8095009a00941c1807500ce031407ac21d0011031624284810efe1e5203ac02507061e9410e807509f20e840044075804a0e0c03a80c4812b203c026407588a6026c3de840e809b013400b8455004a01d40b4899713261c9c39080f503d2025207ac3e70416091c46886e90d2e1b8c36986e50ce6264c39287210e36108c1eb880b05b203d436a8396812b1c6c12388d10dd21a5c37186d30e321c9439084230de604044054075809a068201cc38303a6154c10e8009013e0b6c2428075003e00e40f98089867608c2033c4bf06320b0c28c881c809b1c9c044816d012a0094026838303a6154c3928067023e115424084850236242403886e907861a5c1e481d10e72075439f411f804a0e0c03381d30aa604540ee84c3023e15b432f41dd85960b1c13a41d18e421c6c0f48423093e0404377416d804a01341c181d301120874125827109021214392871b0e42002400f88f912de059427383f904fa138204ac025009a0224105825d03a60e0c10e824b02d9013639387190e361c84044804d0e4a0f640e8404d809a077439287210e3615c421182d50e0e04dc04a42d58ae20746211870303a20b6409b83590dad01362e5804c857b1b4436f811a84eb0e0c4ea840e84e3074c12583831172154c16d800884bb1c6c39282558e42232c47c421d83b20cf2108c7ff1045075621181d483f321c427480a083d30f5c1ee86f4822b0e0c1df83c1058a04520e8c72510be1c0a0d0c99703d1064e213871682ff1d2c387855f10b61cc2091c9db104d046e0158722822b128c20740ff87060efc162840681cf064c13a404d8f1a0872020c11d0455009608a81eb0e361c84012880f03421c92014c28b0b86048c12a40258e3a1c6c08a81eb008205a44c9804d022a074c10883f30e4a0f64414836b0e420f2c014820b0846232c1e985890dae1b4434f86730dbe0bd418f882f05aa00940738701008a04ba073c21b0e4500a61ec83cb00521c9421185890dae1a7c339882f007607e409584c680530f2c014876509d21d9a014c1df00522304211887280530f64414836b0e861dbc2b9876b138605ac2d0817f09da13ac37286e30dd219fc28786970d420ec407f802905e200342f981d10cc6046c184404d822a010403581eb009901ae0e984c102ce0b444ab8517003e0274118859904ad0136020811503a6097415e82db1062045402081d302d2097415e8993009a0b6c22a827108221a1c38d404d85b6027c2a681d3009a22cc07880e7079e08d429a803b00d50b6e04f854d09b609f4207406b91fa104438d882f0ce61b5c39287270ae21632026c04d00d600e2168c51902ca255a15ec24b00110ad6403800884bb045412e804084fb0c4c12b425d83a6154c125897a812f155c04b425187f20022112c7a1003e12242d9421d8b2609742ca420386320872092c1250011010608a80410113172c12f843f08821e2c3e440418e061c9438e871b04061c9c41487210e3211741e5842306d615c442f86d70da21b6c339867f09de1b7c34b8041044a1274044849e849712fc4884237862e1f4416d42178632059c0044203822a07ae16f85bf07fa09442df82df133216ca0d8c01708e205a423982090bb211d400f84b5037e0ad415c845f0335061e0cd82b882eb1c5c38181690e3a005c23981750aee15f43b741758e36005c239882908aa06e439385a50dca19fc15d4117822e194208ac115004e05d40b487250e36061c39081a18846017a0c3c445002d05d600b87050e16159440789d7088a008a08ac717004e045438d416d8d8a013400440978f8e1b4c0b68859012d045600b845502ea20a40c381690e2a1c2c0ee857d04960dac08a41879052115439285570e321c9c4fb893c82eb05d40b4870282eb005c24484870b7e1c943908625084605d428a85b1052a06a40d5807909ce23e20bac3bd0e4503e62bb890f13021622013c01701f211cc414847108ea1154013872d1316) (ReplayFast.packedGroup 6 0x1382011c1eb004a201423985150b6209dc1fe80bb00460df401981ab035201e427384fb115e1af401b83a5074e0fb44d387190e4a012c487871680971b5c025869f10921bb201bc0a70d9a1392012c3fd062a00941128023004a00cc28380bb13560df4392801f091216cc47f87730822024c45b40338f5216c42448294804b01ac01181970176224428e83fb13561ea41c484550e4a00941f6880905e6269c208843906ce09bc27389eb0dae1b6c34f867f0d560b0434b809b0e390096011806b0176224428e838907f606a439287a908aa09dc4d5801906fa01cc2a9871900ea021c2738505006e0094019805b0aaa1bbc02588f30b15012e3c186dd0bde1c5c0258720810f0df429c805306ce0eb4194898e80eb02ec3928197012901ce05d8725032e20ec0398075010e0256208843906ce09bc27380950dae1b6c34f867f0d561a5c38e80930aaa026e4c184c505a60bbc3908723099e257c1e8850b02260ddc1db849f0002033c30040958aaa087a049c98301521b5a043c37d074e0eb44c7856d0596002418e897f0f6901d641d80bb0e4a26ac4d38075082210e41b3826f09ce27ac36b869f10921c0a03ac37d075a263c02d82cb106d01ce366805280d70df4218803508e62712012c37d13ba0a12011c0230b860ff421d40238b86122432140178046009423981eb002d019e10587b88083091438c402580460094237801708de0e0c1f283c1128e17542b780ff058a0d34207815d022a021c25d83630a5e14dc48482230aa5009e07184ba804b008c012802702ea06c438140258046009402081d30c0a093c10481f7018a0174030c11d046101060128023088e17540208289050e1c9400f89410e360d8c0308517020a01d2030c727031e019a020c023088e0094030801900ee05a438d80410a0e1464033c60f0d361a9c11e4041804a0184011801d003201dc223871b02d20bec0df85d500820f6403384e70e4e089c284806b00e605040a881b480d701ac108860e80d703243ab4067837e26541b2825301fa042425284ad002a034403340618046111c01280610a0e1c940358941023e007c1b183530a2e0f64292852b00a60934129816f02120054113806702a21c6c039c0e70d6a232c26a40678f120652030c023088e0094033806b128210940398107003e01d4273850502da0184129822b03b2002411d809305ca1c6c393882902fe089a030c0130866018203ac3630baa02ac029834d062212e417c810904ce0052035c0ed08ea01da033c45f0306153c2a88941046e019c00f406186220c3c08740258046111c2ea8025003202740e980610a3206b40d9822b046a095c1b284330182115403a4061804602740128197088e018413b81ab00d60f6404a83650a5e095c3d1817112e204ac392872710521c6c3dd869b0d461e5c36f85ed0db2169438e89cf068a0dac1e6846d0492236c19040958046111c012809d0baa01840d5806b132609bc273850501361154393871b05b208a404a409b8356074c04d83f9011227d40c8834d096612e41f780b68137095c1108241065e102a035c2d100d6117c25f825704a1018600e82fb0046026c11a825706ca018422a804100eb027c03a8751040a1db203ac71b05b21c7408d868500ea1b9204fc7590e9e1dbc4e1886a8137074c429822b0136027c08e89f4813b00940118447013a141c28c88a0813b009401184471326175441480a108aa03cc13b81af03561c9439385710b4a1b94371869f0da6027406f826e813b1c9c00e82fb09ce227c11a83f9013a183c38d409d88be0b8c04e40f381421154012801d05f6008c22380410e4a1c9c38d811b01ce1b92020c16508be03cc171881b013e0102079c4f9115e0b8c04d87cd008102860128023088e175441480f304ee1c9439380a101bf0d6c06f40a18e4e09dc414826f09ce041438d80e701421c62079c025003a0bec0118447132610940308537132201041ec87250e4e1c6c07386d701e610440fc40f381a206d40a38121046a232c2c540e78d3e183a030c0190baa03041a68159037a14e40da824100c1037e38c87030402037a050c6e50dae15c43bc88bf0b45027600c801d059a13ec004813f09820bb2030c121028d01063c382cd0011009601184470baa250401281d300c214a404e829b084a0304219843704ae010409e409d8a4a014c294801b023e0bec29180e300d6117c166864b04ae0024403834c80c3008c012894100c20d941b1852f003e095c0e9809d01e608c421b834d023a057c41589f480c3074c22385d500c2028414d8425024a030429c8433086e0d340c8813c8143074c2ea801b0142038c32584bb086610dc1a683ef0ada20ac09e81390655028604e81d3024a214c0ce82330a7209641a687a713650186035845f020a095c29c83a1056a070a012c023088e25042ea80a101ce14a4292829b0036038c291864b0976009421b834d07de01841ff821d065a0022073c0a10046111c4a085d50e4a0a6c04e80e3030a192c25d80e708220d341e483ef031a062c0c082310a9e137c38d83bd044d0616011844712821c9c050829b04ee1754414835b06ca14bc07984a90ade07fc06f40f3813a1e644d982c90812085c2a684de81cf008c2ea864b097614e420883c909ce151c38d40a18046111c4a089930baa0284294811f0182)) (q (ReplayFast.packedGroup 6 0xa4023c38f008d00a6014804b0f22083403b83ef01da03bc04740298052012c2e580870f22083403a85930822017a043c061071e033402340618096172c104806080eb140429886770a7900a602585cb01b2083401480618172021a014c04b005202ec2e5842100ea007c28d85b1071e1a340ad879f06a2044c07281490c4a033403040d9809600a405d85cb084201d400f851b0b620e3c346815b0f3e0d4408980e5069605244c180cd07e21f3c43681ff054e0aa4445852d09ce104407480f480eb05240258029071e033405d85cb02160a7429285150c4a021c0728061911604e2025c38f011603342e5804b0292046c030810f01b209ac03a80ab020d018608d804b02920e3c2e5844700c20fc408b411b8096052408d844700c201cc22a85b70f3e0a4c04f411b80960e3c045811b01b3052406680bb00e6222c4c184550f52201428380e501b2058208dc04b02920e3c04580cd0b96019c03a8625021e041e04f810b0a0e0b641ca871d0cde1a9c492404b809602ec38f404b823609ac38c811b00c202ec1c7810701561e0c02541078236018406680bb0b962114414871902da234c393838f0c4a041c08f416d8b9604b208fc75505de1a1c08f841104da1d92083c38f0116104c447866f0dbe19ec083887482371c6405d871f00e6265c06680bb0e061c9c472857b088e01b438b40cd8176046c066871a82b7004c007844d03b503361b480bb0fbe0334093813d87da172c422856f00e611543d9885d010a0ea41d58449085d03362e580bb019a1c7435c8004824f033438e411389ee256a039c07302921c0c4cb8113027a1c5a089c13701761c7c2e5844704be054c39084110e360db416c83d710ed01ce38e807302a6260c05d87190e061c5c38f83730b0601b204ec70d02261cba039c71b0b9601cc12f8411088e189405d809d01160b643d581270cdd01ce05d809d0116260c2e5888b00e61cac0b6872c80e702744c180730e92160c0ad4073813a222c045898302da01cc39d416d879a0bbc34388390822246407241678e2a1cdc3a288df00d90586396870b00da1cea0adc72b0e1201b439c40bb8b9602ec00b40478e061c6c02386ee82a7172c0b08812827b1c6438187dd0e4d012e38f86ef0e321c84209804a8273260c38187210e3a0bbc2ae80ff1071042e2d880f10b5d027e00f809f0a3a1ea202fc05f0e4103d63b2875d0d321d2a074c08b0bee1e5c263886701d20a9438640e9826e054c15286f881cb25dc39985830ebd023e085808e817f119438f40b984ca1fcc2818531017e1e4a028c0510011022623e808881470d5c04f408988fe007a02bc5290a4e12f407284b2807308fc3e2403180ae074c00e8165011208ac0d984a3006207ec0fb809b043a154c01c813b027e12fc1f0801302b6005c18d409b8a9a0e141c184df09ca0cbc18d4039803a074c10e8553078604ec09f84bf0072004c18d815a8063074c044803100ba0dec45580f480af074c04d81f503ee0474115823101d2015a04dc0a303a6026c08e816703f60e1c2a984bf00122724018822d0172007c48481388173006c14d848b125615ac1e0409b845608c404d80e90946007c245851f125615ac1e083c50a9a0d3c27240a383a618141278209023a07dc115813d04620a1c02bc01f006202e402e84a301460dec1f08057078505a612b81f307520cd41d541618f16172c224825e824f19ec093415d8abe1a7c33986030f7607841ce409b846208ac074829a80d719fc339809d0c4a01ac04d89be808b0ba43f7881e807f155c1b683db103e0e5446d8045007e211a0acc1670af105062e28952827f064409d413d851208aa09cc0f10fd504c620d87aa8257171423c85b4824b16840d285a48243007c23e8928823f1194157411b86da1c7a08bc20f0add044e360873c821f1b2c2d883570b6504361c283c0820f116c1c9409180160bfa046c1c90396000447487110c0101b60e3853280b31af40bc405786aa045201bc3e10416016402b8037011a02442e7806c818712cc25d80c302190416183850b09a503f62ba80fc81ff117422b80fd8e4e008c38f40f38b86037621e892b091902f64818924806f0dec1f68059006e0f8c47a8335089d02ce1f4839e80eb104401185bf022e02ca025c71f0ab60db408080df0096116c476849e80971cdc03a800b072a19d433c87c70bd6197430c85ef0d260c0c131809502ee0374025406183a6172c12f825b0b2a1fcc15680bd00c1039e14c80230139038e38c88f10e49037e0dc871681a3232c39240cf85b20e6a04ec09d0e3503361b9871e816f02dc4b040c986f21c5a002c3e1000a00ba062c41111b1001600280c187c20dec24c87b2800b0f841bd8005016f006c07787f912f100164b080710752001422482dc805f0dec1d58339005e00143d989e1078502ce49887610ece104c3a740ab83d20f6c37d40a98ab602ca053c555121d028615082a3036e03ea04fc48f0046124204dc09d01360e6204ec36d06d61d4a04dc93108261d8204ac1b704f20332049c37f0702002202cc05904160fb429d8090810f09942e7859480eb0b643a840238046005a039c1310e1501ae3a582bb0ea9016e0ec801f02c21e84115404b86be1822011c5bf004500de1f6837d11ea015c10581fd07da014c3364033814e1032012c0a7006e) (ReplayFast.packedGroup 6 0x623282ef026e15642b880f70dde002c1ea806500ee00a441c837500860b5c16981cb0d36189c0978001029d00d629c826f0385004600b8623006a0fa400882dc814703ac051409b8e3e026c39040d98dbe235439340c58ae203f205dc24f03a601340d3888481730fdc10985a4810b005c0424025804e16fc40285150b6209dc078832302a21384012835111b2027a056c20d0f6d029e009800f08a1022e0e685f8801300241d54085810a1682044c4050a2609fc47d4087802e1d8a042c0ad0e3d00f61bd81690061003611a8030800306642ae84f309ea00342fd86370376091401e81190001020646c887b010a030203dc101040e0202017c3e1027a00ba01fc37b07c225e41e180ef007d019617786410c7a1ab40b6806480ef1a742644075803a006424940678ac603643df83b280c70fa4088405b87ca0e144a383c308f6226201fc96111320b741d5402b84ae00c2013c03f0056170402d85b30366146c2948027003d016e01f851d011100fe2e0805b007d015e44c82f6807f170402b80050e4a1554011871f007e1c7403386ef07aa002c093811f0e2e12544c185af05de115441c83b110ca073c0e6867d0d02185c32e882105ce0c0426b833f0cd60d8202bc063004601d40028057017204ac4c1871f0e4a1c8c06880210d321c6a03ac7030b8200ac2b781ff00c6047c38b8023041e001403b807508f2201438c87251196078a03bc0230b82047c38f802b0ade0da41b683730e3a11e43eb83bf10d202143fc83ab0e3501d600287250d9e260c2ae807480c7170408f888a80b711e42d74057851a0a3c00f808900560d8c155886e807f01dc2c180bb0e2d00ae1f2871d07ca0fa404583c90046001401587c70e361c7c39282d9026100ae002859d01ce008c33e862108aa2014391808b0e3e1c6c392841b005500e620d803e80570b6427487ab0f961312010c17500ee232c3918021005600e402b8726807325d409c80391145015e377802b07d2002c2eb829f0aaa142402b871d027a15bc381802f03fe04dc35982cf0d361a940a586b10c5a19140a284d5029e1b240b98155037618bc31a40578a120f5404383c70d5e0b3c31c8035122e1c7a015c72100ae19f402d802b0e4d016e2eb80230e3e098438e83e102c604f42b780398e2e222c38181ff0071015e02d86ee80431c8c0ba86ef00ee232c38c802103fe015c39081010e42002c1ee805b0c261a4c040806300561c9c011871f082e03e424f80e50e3900ae37186a90056086c38e405b8e42155430b86d3018a13144108589113a1c7404782d308521c7c097802306ee1c9c284844a80af0fa42ea81ff0e321bbc2c2800b00b60dec02b80c50c261aa4371802b0e4e008c0b183df08f21c7c38b886901c6018c4bc8161014e0bdc34283ab0db2226416b803b0c7e04d4065807b020a03ea062c5550c2e1b4c2628589059e031202bc719028a06dc0a686290c4e015c35384050e4d016e00584950e321c744c181230e4e008c38f80570d52041a02bc5550b0a185c36984c50b12162c1678411046a038c1d381210126050402b805a82470f54177812304fe054a043c509124900860ba88cb0e321bbc3c180770e46002c38c855501321c0c043871d07c215bc2df85d50e4e265c390896707ba040438b81d30d86184c32c86a90dc60204041835d1046209c0b7802104e5021e04387210baa0fa42b7408787aa1c64391810101f21c7c0b8808682eb01dc46581750e3200dc04c870282eb175c20a41718a1202f20b7c281114d05b626781a30995059e480858c82c716fc030c2df00c2220a008c01106ca0cd42f2416192f20afc036415b80a600d20a9c2ef104e048c35786ad05021f04373846b012105262fa867f03ca1524310413d87c221b209cc5d705be022402641218b8a047e44880890b5d046e1e88373082e10041d84113800a1c9200ac5db03360acc158810903820052087c7f70a220d02085c46905021692083c50d00c903e620b80f588ae2154130406587aa0bbc1b985650cb219f41da846300ca0bfa076c67f0d560ec432383b681d311742b086d70dca22a423580d9024a0c82072c4550f65026604c877881b30a043e940d788c2242a050c207014102362a2808c81631564058406b811601aa014c5650051026e2ad809a81570e3c05540cd8aae03e2038c55b111d013e2b186be8013013c0044003800601c205fc0d70ee902ee2e080b905260a4409040b98b8216cc2d88521011102b6232871c806f02b41bd884504160f9c47a8037095e2142058c0b1048a17fa04ec4170a82091442f87f103cd026e20982d9066500ae015882708aa0b944bc408f8e4203fc38e408780461c9a03bc077004600141ec40778e4615fc38f40758dc2152a039c5d5022d01b617b83490036030a030c48b12a1017e42f871880970e1c0b1809a80530bbc30e8620800b00a4025800500be02b403984551306054c06680bb0e3a018449285070f3a02fc0b3406180960014014805f015a054c05d86a90c7a0274014804b000a017c056807308aa260c0a980cd0176172c232845702ce1c843d484430a4a164a014c00500521c6c2e5841480bf00141bd813c800b00142e586b9009700a438d4005805200140a9871a800b00a438d80cd017600144c1871f0e2e1c0c2c1806d0fbe1c62014c0cd00c2))) (q (q (ReplayFast.packedGroup 6 0x273438e871706f60874007871f00a600543c08008801f105c007400780060fb44048703082a001c38c40038e36000c089401586fa05940af82c300b1001e00381128027004c00185590e32091439385710e36077c39086ef02020f744278411082e0ea41d3871f050600ca009c719000f001c1f485d50ade0054013872703be01cc00b871f0026003c2088080801f09142b885590d1e04dc0074013800e00540ef83e900e6005c38f85d50ade07fc01387270ac209142b885590e3a049c0ab8099011204dc23283a309e6003c347841f0be617f400982810dca02c434f84ef039622c42ee401782b601544574015804e1c9c46588810dae1a7c42440138ac2042c23385fc801f08042b086d70da21a7c2fa86ab0dbe22c40f2810f02160232003c71b000700d402085d5025a001c2a6801507ca004c0078003003611ec4848946802715341e183c108ee2422007c041006a009c2ea801507ca265c00980070a9e15341c780170e3e04b42c280870e4e128c007801f003a0064484896111320efc0fd84c308aa08d441a86d10dbe03642d281650fcd007e1f285d500960d8c00f400f8baa0f9409684a3028e15bc2a78017004e07c408e813b0462003c0c480a7052e17942948363036a007e484801f00b601ba00ac03500821754096889b00260e3c00b871f004e1c9c2c2805109ce00ac026807106b6013c29c81c3001e029c2f24013800e0e3c0208035002e1c7c013872710da0f2400984c111960142009c007008221b41e4838f006a005c38f841b04121614013808706da195441480970dc617542a787270d8a00ec02284e700be004c36b813b0bc220d2003c38f008200d400b871f08360db42ea812d0b0a009c04387270aae001c104886d0caa0f24414805109ce232c02f86890dae1b9441a823500261e4c01d8031019e04ec33781f5038a17e2009c0130382005401f827710c22652018c05d046a1754013872702b202bc38b8109018e02e415c84550a6e192a003c007005700d41f28068800f001c01a8557008e0d6c1b28363003e032c02680430d3e177c02080350baa04b4465802b1196010c01a80410baa04b401c86d1006100e63398035004e265c1c780170e3e0db42c280870aae1c5c04584f500721bba018c041006a0e3c00b871f0baa04b42c28835046a00c40714043808200d40138997071e005c38f841b0baa04b42c280870e4e155c36b86e505d220d4021823502fa00c438b80df0192090c1a284f30a260c82026c041006a009c4cb838f002e1c7c2ea812d0b0a021c393889b00a2017c03586e50a260212023c007009e010401a80270baa0e3c00b871f08360db409687270096226c026805109ce011a027c041006a009c2ea8997071e005c0968585010e1c9c28385290096226c042805f0dc9012e025801b08f612ec070810d13dd012e00f84770185001e02080350baa0e3c00b871f083604b42c28027010e1c9c2ab8019000e141c4b780430da2265c36f85a1009e115438e83e50caa14a40614007871e010401a80170e3e17540138727000e082443681bf079200fc29c84e700a100fe2588365030d001e00c801d071e010401a80170e3e106c2ea812d0b0a009c04387270aae01c41f28007070e00fc22a894700ae0f0201fc035004e265c0208727007e28040c9403f871e005c38f841b06da01042c28035004e021c2ab86e30d060fdc50080950e2d001e00c801d000e000c17b83c3078a012c22a803e80e300d402085d5025a226c1c78017004e01d40cb80190e3e1c9c028806b00d20d6c061406b806a009c414838f002e1c7c20d8585010e1c9c2ab805f0dae1b9441a808502fa13cc16c87ab0cea197438c82fd0492042c1a1832080d300d4013804110520e3c00b871f0b0a021c1e4856d00be1b5c41a823506da02a202fc71f08360db42ab88e080a3106c1b6855705d2238436b404d91961a2a023c4df129a14e2020c0350082176405680a30e3e0db40234041806a1c0c2c2838f004e021c2ab8017132e1c7c1b6841b0082163436b82d902b900d605d802300e201a404780bb00be16fc011871f0aea1c842118557071e161440285150b6203c404f8351006a139c27d88af09f2013403d86bb01ca00ec0358802809b153c26084bf027e014405a80e50d9500d6402834b06a216fc28a85b109ba138409484c103020d1c026803480d302ec02f85bf075e058c42280ab04aa03cc4028515125622142d881a9035601e427382190e2e02ec011871f0aea1c8421185570b0a1c6437780e3019a04040f6884f0dae1b7413d84590c2a17bc034405f817e02ec011805f01e601c6465809a80bf02ec390842300461c7c2ba80710ce61b5c02f40bf8e3a023c39084230d0d02ee39087270b0a0e3c04384230aae028c38f836d08b6265c03883d70a8e19bc33987d9074613cc27a86df0ca6178c2d28125017e0fda051c38f002d025637186d30b1a1b9410a860280bf017c381403f857a010a017c03f005d01a6005809500d21834300404d8412170c013877b009a02ec05185c6804b080409b85770d92106404c863b082204cc27385f1004902de122845d07a20524074408391b202dc43d407b871a22e2034c101040e01ec0348082816f02dc060403f866a10bc01f40e583a61ec412b85bc80ef155439240658aba1c0a021c8cb0b11) (ReplayFast.packedGroup 4 0x6004800307d212540108561000e018c38186070e3e003c38e81270001003e0178082801b00242c285d500060fa42b781ff0042155406285610b3a001c377871900e6055c006837f097e280438b80df127a1a54071862b02ce144436b86dd01a61a7c2f7882101410036004800700060fa403985d500221c7c006845508ca01b43c2400d818a158438c80890012001c00183e900e617542b784950042155437783a3127a1c5c01e871d024e0bbc1ea806706ea195c04840098e42000c0108555018a15842ce80070dde0f74004871d07c2020c01784110e3208640528717001a115408a88e4801b001c37787190202000c041841106f60f842aa80c50026213c006870280130f74005855505de03fc05e83750746141c289869b0d22184432b810310420b9c19280ed059e1b943ec80d50fda08e42fe82770e2e035c43180db0f0e104403e80930091001e003800f0e0600242eb8718801f00dc00140098402077c003800307da019400281370e4a031404c84e709ea13cc06885bf0baa1c9c0048720800f044c06280070e42000c1f688090e06105438c8175001e1c9c0118025100a1c7c38b8455013a018438e82ef0235003e00183ed10121c0c20a8719018a026427984f509ce05d409b85590b0a001c390856f03fe1674004c561016e)) (q (ReplayFast.packedGroup 3 0x1c7c39080050e4a01dc062841700120f241f0871d1306023c09382ef04c200a400588390cfa1a040a180210c2e1a0c32e84d110420fd41fb82e704d20c2c01686648013001439280c500ee000439380270e42008c00180070dde00242e1807f0042037448f871d1306023c09383dd111605ea004c0010e4e008c38f80270e4200143928417018a01dc00180070dde1c6408083dd0b7e008407a81170ade201438e803d08aa038c42740018226000c003802100120fa42ea856f000201cc00680b3002207bc125400d800e1bbc0018001001a1044041871d07aa03142b087190112055c38f8127083a107c0b580670641) (ReplayFast.packedGroup 0 0x386ef000600043938023004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672699 : (runProg 6 (evenMask 217) (s1672699,get4 s1672699 0) p1672699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h56 h60 h64 h91 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u120 := (R (R (R Z4073 u27 27) u56 56) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s1672699 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u20 Z1386 20),Z2309,Z3385⟩,⟨Z552,Z1544,Z2419,Z3721⟩,⟨Z758,(R (R u36 Z1824 36) u52 52),(R u120 Z2793 120),Z4031⟩,⟨(R u70 Z1086 70),(R u121 Z2100 121),(R u57 Z3123 57),(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1457,Z2340,Z3469⟩,⟨(R Z627 u69 69),(R Z1609 u64 64),(R Z2459 u64 64),Z3780⟩,⟨(R u65 Z830 65),(R u6 Z1915 6),Z2847,(R (R Z4069 u27 27) u91 91)⟩,⟨(R u7 Z1127 7),Z2154,(R Z3232 u64 64),(R u7 Z1127 7)⟩⟩,⟨⟨Z431,Z1490,Z2365,Z3568⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),(R u121 Z2532 121),Z3837⟩,⟨Z898,(R u7 Z1976 7),(R u57 Z2919 57),Z4097⟩,⟨(R u120 Z1204 120),(R Z2219 u123 123),(R u124 Z3296 124),(R u120 Z1204 120)⟩⟩,⟨⟨(R Z473 u66 66),Z1518,Z2392,Z3660⟩,⟨(R u71 Z717 71),(R (R Z1744 u66 66) u114 114),(R Z2750 u125 125),Z3881⟩,⟨Z1041,(R (R Z2035 u8 8) u56 56),(R u57 (R u51 Z3010 51) 57),Z4138⟩,⟨Z1277,(R u124 Z2252 124),Z3319,Z1277⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u124 Z1414 124),(R Z2325 u125 125),Z3417⟩,⟨(R Z574 u68 68),Z1563,Z2424,Z3737⟩,⟨Z781,(R Z1874 u5 5),(R u51 Z2817 51),Z4052⟩,⟨(R u70 Z1095 70),(R u121 Z2107 121),(R Z3179 u64 64),(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z382 1),Z1468,Z2345,Z3509⟩,⟨(R u6 Z638 6),Z1618,Z2472,Z3786⟩,⟨Z840,(R u70 Z1935 70),(R u120 (R u116 Z2891 116) 120),Z4077⟩,⟨(R u71 Z1144 71),(R Z2166 u122 122),Z3237,(R u71 Z1144 71)⟩⟩,⟨⟨Z440,Z1497,Z2372,Z3591⟩,⟨(R u70 Z679 70),(R u65 Z1684 65),(R (R u50 (R Z2565 u49 49) 50) u52 52),Z3854⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),(R u71 Z1991 71),(R u57 Z2928 57),Z4114⟩,⟨(R u57 Z1225 57),Z2223,Z3300,(R u57 Z1225 57)⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z1523,Z2398,Z3689⟩,⟨(R u71 Z726 71),(R u51 (R u36 Z1749 36) 51),(R u50 Z2758 50),Z3885⟩,⟨(R Z1051 u69 69),Z2064,(R u124 (R u116 Z3096 116) 124),Z4146⟩,⟨Z1293,(R u124 Z2261 124),Z3333,Z1293⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1428,Z2329,Z3432⟩,⟨(R Z579 u68 68),Z1575,Z2433,Z3758⟩,⟨(R Z789 u72 72),Z1883,(R u51 Z2823 51),Z4058⟩,⟨(R u70 Z1102 70),Z2124,Z3204,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1479 u125 125),Z2356,Z3524⟩,⟨(R u6 Z648 6),Z1635,Z2479,Z3801⟩,⟨(R u50 Z854 50),(R u70 Z1944 70),(R u120 (R u116 Z2898 116) 120),Z4082⟩,⟨(R u71 Z1155 71),Z2191,(R (R Z3259 u123 123) u125 125),(R u71 Z1155 71)⟩⟩,⟨⟨Z453,Z1509,Z2380,Z3619⟩,⟨(R u7 Z694 7),(R u36 Z1695 36),Z2700,Z3873⟩,⟨Z1004,(R u71 Z1999 71),(R u121 Z2944 121),Z4122⟩,⟨(R Z1237 u27 27),(R u36 Z2228 36),(R u120 Z3304 120),(R Z1237 u27 27)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1531,Z2410,Z3708⟩,⟨(R u71 Z732 71),(R u51 Z1760 51),Z2762,Z4018⟩,⟨Z1057,(R u57 Z2074 57),(R u57 Z3106 57),Z1057⟩,⟨Z1306,(R Z2271 u100 100),Z3341,Z1306⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1451,Z2333,Z3439⟩,⟨(R Z602 u5 5),(R Z1583 u91 91),Z2439,Z3763⟩,⟨(R u1 Z806 1),Z1895,(R u120 Z2836 120),(R (R Z4064 u27 27) u91 91)⟩,⟨(R u7 Z1116 7),Z2140,(R (R Z3209 u122 122) u125 125),(R u7 Z1116 7)⟩⟩,⟨⟨Z417,Z1483,Z2360,Z3557⟩,⟨(R u70 Z664 70),Z1639,Z2485,Z3823⟩,⟨Z876,(R u70 Z1951 70),(R u120 Z2909 120),Z4091⟩,⟨(R u20 Z1174 20),Z2196,(R u124 Z3291 124),(R u20 Z1174 20)⟩⟩,⟨⟨Z466,Z1513,Z2384,Z3653⟩,⟨(R u7 Z701 7),(R u50 (R u36 Z1707 36) 50),Z2736,Z3877⟩,⟨Z1032,Z2005,(R u57 Z2953 57),Z4130⟩,⟨(R u121 Z1260 121),Z2236,(R u124 Z3309 124),(R u121 Z1260 121)⟩⟩,⟨⟨Z540,Z1536,Z2414,Z3715⟩,⟨Z749,(R (R (R Z1796 u67 67) u100 100) u115 115),(R u120 Z2782 120),Z4023⟩,⟨(R u6 Z1073 6),(R u57 Z2081 57),(R u57 Z3116 57),(R u6 Z1073 6)⟩,⟨(R Z1319 u122 122),Z2303,Z3376,(R Z1319 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1387,Z2311,Z3386⟩,⟨Z553,Z1549,Z2420,Z3722⟩,⟨(R Z760 u8 8),(R (R u36 Z1825 36) u52 52),(R u120 Z2794 120),(R (R Z4048 u27 27) u91 91)⟩,⟨(R u70 Z1089 70),(R u121 Z2102 121),(R u57 Z3124 57),(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1460,Z2341,Z3470⟩,⟨(R Z628 u69 69),(R Z1610 u64 64),(R Z2460 u64 64),Z3782⟩,⟨(R u65 Z832 65),(R u6 Z1918 6),(R Z2858 u115 115),(R (R Z4072 u27 27) u91 91)⟩,⟨(R u7 Z1129 7),Z2158,(R Z3233 u64 64),(R u7 Z1129 7)⟩⟩,⟨⟨Z433,Z1491,Z2367,Z3569⟩,⟨(R u70 Z674 70),(R u65 Z1676 65),(R (R Z2537 u114 114) u115 115),Z3839⟩,⟨(R u51 (R u20 Z902 20) 51),(R u7 Z1977 7),(R u57 Z2921 57),Z4100⟩,⟨(R (R Z1210 u72 72) u84 84),(R Z2220 u123 123),(R u124 Z3297 124),(R (R Z1210 u72 72) u84 84)⟩⟩,⟨⟨Z474,Z1519,Z2393,Z3661⟩,⟨(R u71 Z720 71),(R (R (R Z1745 u66 66) u100 100) u114 114),(R Z2751 u125 125),Z3882⟩,⟨Z1043,(R u120 Z2045 120),(R u57 Z3011 57),Z4139⟩,⟨Z1290,Z2253,Z3320,Z1290⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R u124 Z1417 124),(R Z2326 u125 125),Z3422⟩,⟨(R Z575 u68 68),Z1564,Z2425,Z3739⟩,⟨Z784,(R Z1875 u5 5),(R u51 Z2818 51),Z4053⟩,⟨(R u70 Z1097 70),(R u121 Z2109 121),(R Z3180 u64 64),(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1476 u125 125),Z2346,Z3512⟩,⟨(R u6 Z642 6),Z1619,Z2474,Z3787⟩,⟨Z845,(R u70 Z1938 70),(R u120 (R u116 Z2892 116) 120),Z4079⟩,⟨(R u71 Z1150 71),(R Z2167 u122 122),Z3247,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1499,Z2374,Z3593⟩,⟨Z686,(R u65 Z1685 65),(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3861⟩,⟨(R (R u20 Z975 20) u52 52),(R u71 Z1993 71),(R u57 (R Z2929 u49 49) 57),Z4115⟩,⟨(R u57 Z1226 57),Z2224,(R u124 (R u120 Z3301 120) 124),(R u57 Z1226 57)⟩⟩,⟨⟨Z501,Z1525,Z2399,Z3690⟩,⟨(R u71 Z727 71),(R u36 Z1751 36),(R u50 Z2759 50),Z3886⟩,⟨(R Z1053 u69 69),(R u57 Z2067 57),(R u124 Z3097 124),Z4160⟩,⟨Z1294,Z2262,Z3335,Z1294⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1431,Z2330,Z3433⟩,⟨Z580,Z1576,Z2434,Z3759⟩,⟨(R u1 Z795 1),Z1886,(R u51 Z2824 51),Z4061⟩,⟨(R u70 Z1103 70),Z2126,(R (R Z3205 u122 122) u125 125),(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1480 u125 125),Z2357,Z3531⟩,⟨(R u6 Z650 6),Z1636,Z2482,Z3803⟩,⟨(R u20 Z856 20),(R u70 Z1946 70),(R u120 (R u116 Z2902 116) 120),Z4085⟩,⟨(R u71 Z1156 71),Z2193,(R (R Z3260 u123 123) u125 125),(R u71 Z1156 71)⟩⟩,⟨⟨Z457,Z1510,Z2381,Z3620⟩,⟨(R u7 Z695 7),(R u50 (R u36 Z1696 36) 50),(R Z2721 u49 49),Z3874⟩,⟨Z1013,(R u71 Z2000 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4123⟩,⟨(R u121 Z1249 121),Z2230,(R u120 Z3305 120),(R u121 Z1249 121)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1532,Z2411,Z3710⟩,⟨Z735,(R u51 Z1763 51),(R u50 Z2770 50),Z4019⟩,⟨(R u6 Z1060 6),(R u57 Z2076 57),(R u57 Z3110 57),(R u6 Z1060 6)⟩,⟨Z1307,Z2276,Z3372,Z1307⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1452,Z2335,Z3443⟩,⟨Z616,(R Z1585 u91 91),Z2444,Z3775⟩,⟨(R u1 Z809 1),(R Z1900 u69 69),(R u120 Z2840 120),(R (R Z4066 u27 27) u91 91)⟩,⟨(R u7 Z1120 7),Z2141,(R Z3210 u122 122),(R u7 Z1120 7)⟩⟩,⟨⟨Z421,Z1485,Z2361,Z3563⟩,⟨(R u70 Z667 70),(R u1 Z1655 1),Z2486,Z3830⟩,⟨(R (R (R Z894 u66 66) u84 84) u114 114),Z1952,(R u57 Z2914 57),Z4092⟩,⟨(R (R Z1187 u8 8) u56 56),Z2201,(R u120 Z3292 120),(R (R Z1187 u8 8) u56 56)⟩⟩,⟨⟨(R Z468 u66 66),Z1514,Z2385,Z3654⟩,⟨(R u7 Z703 7),(R u50 Z1710 50),Z2745,Z3878⟩,⟨Z1034,Z2011,(R u57 (R u50 Z2954 50) 57),Z4131⟩,⟨(R u121 Z1261 121),(R u36 Z2238 36),(R u120 Z3310 120),(R u121 Z1261 121)⟩⟩,⟨⟨Z548,Z1537,Z2415,Z3716⟩,⟨Z751,(R (R (R Z1797 u67 67) u100 100) u115 115),(R u120 Z2783 120),Z4024⟩,⟨(R u6 Z1074 6),(R u121 Z2093 121),(R u57 Z3117 57),(R u6 Z1074 6)⟩,⟨(R Z1320 u122 122),Z2304,Z3378,(R Z1320 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u20 Z1389 20),Z2317,Z3390⟩,⟨Z556,Z1550,Z2421,Z3733⟩,⟨Z772,Z1852,(R Z2804 u114 114),Z4049⟩,⟨(R u70 Z1091 70),(R u121 Z2104 121),Z3158,(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z376 1),Z1465,Z2342,Z3472⟩,⟨Z633,(R Z1612 u64 64),Z2470,Z3783⟩,⟨(R u65 Z834 65),(R u6 Z1921 6),(R u120 (R u116 Z2886 116) 120),(R (R Z4075 u27 27) u91 91)⟩,⟨(R u7 Z1130 7),Z2161,(R Z3234 u64 64),(R u7 Z1130 7)⟩⟩,⟨⟨Z434,Z1494,Z2369,Z3570⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),(R (R u50 (R Z2562 u49 49) 50) u52 52),Z3840⟩,⟨(R u51 (R u20 Z905 20) 51),(R u7 Z1978 7),(R u57 Z2922 57),Z4101⟩,⟨Z1216,(R Z2221 u123 123),(R u120 Z3298 120),Z1216⟩⟩,⟨⟨Z481,Z1520,Z2394,Z3665⟩,⟨(R u71 Z721 71),Z1746,(R Z2752 u125 125),Z3883⟩,⟨Z1045,(R u120 Z2051 120),(R u57 (R u51 Z3013 51) 57),Z4142⟩,⟨Z1291,(R u124 Z2255 124),Z3321,Z1291⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u124 Z1420 124),(R Z2327 u125 125),Z3425⟩,⟨(R Z577 u68 68),Z1569,Z2427,Z3746⟩,⟨(R Z786 u72 72),(R Z1876 u5 5),(R u51 Z2819 51),Z4054⟩,⟨(R u70 Z1099 70),Z2112,(R Z3181 u64 64),(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z385 1),(R Z1477 u125 125),Z2348,Z3515⟩,⟨(R u6 Z644 6),Z1620,Z2476,Z3789⟩,⟨(R u20 Z847 20),(R u70 Z1940 70),(R u120 (R u116 Z2896 116) 120),Z4080⟩,⟨(R u71 Z1152 71),(R Z2168 u122 122),Z3257,(R u71 Z1152 71)⟩⟩,⟨⟨Z450,Z1500,Z2377,Z3615⟩,⟨(R u7 Z688 7),Z1687,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3866⟩,⟨(R (R u20 Z976 20) u52 52),(R u71 Z1994 71),(R u121 Z2942 121),Z4118⟩,⟨(R u57 Z1234 57),(R u36 Z2225 36),(R u124 Z3302 124),(R u57 Z1234 57)⟩⟩,⟨⟨Z507,Z1526,Z2401,Z3696⟩,⟨(R u71 Z729 71),(R u51 (R u36 Z1752 36) 51),(R u50 Z2760 50),Z4016⟩,⟨(R Z1054 u69 69),(R u57 Z2070 57),(R u124 (R u116 Z3098 116) 124),Z4161⟩,⟨Z1295,(R u124 Z2265 124),Z3337,Z1295⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1434,Z2331,Z3434⟩,⟨Z590,(R Z1581 u91 91),Z2435,Z3760⟩,⟨(R u1 Z798 1),Z1889,(R u120 Z2834 120),Z4062⟩,⟨Z1105,Z2138,(R (R Z3206 u122 122) u125 125),Z1105⟩⟩,⟨⟨(R u65 Z405 65),Z1481,Z2358,Z3546⟩,⟨(R u6 Z653 6),Z1637,Z2483,Z3805⟩,⟨(R u50 (R u20 Z858 20) 50),(R u70 Z1949 70),(R u120 (R u116 Z2903 116) 120),Z4088⟩,⟨Z1158,Z2194,(R Z3262 u123 123),Z1158⟩⟩,⟨⟨Z460,Z1511,Z2382,Z3623⟩,⟨(R u7 Z697 7),(R u50 Z1701 50),(R Z2722 u49 49),Z3875⟩,⟨(R Z1025 u5 5),(R u71 Z2002 71),(R u57 (R u50 Z2951 50) 57),Z4124⟩,⟨(R u121 Z1251 121),(R u36 Z2232 36),(R u124 (R u120 Z3307 120) 124),(R u121 Z1251 121)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1533,Z2412,Z3712⟩,⟨Z739,Z1783,(R u50 Z2771 50),Z4021⟩,⟨(R u6 Z1067 6),(R u57 Z2078 57),(R u57 Z3111 57),(R u6 Z1067 6)⟩,⟨(R Z1317 u122 122),Z2297,Z3373,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1453,Z2337,Z3445⟩,⟨Z622,(R Z1586 u91 91),(R Z2456 u64 64),Z3776⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),(R u120 Z2841 120),(R (R Z4067 u27 27) u91 91)⟩,⟨(R u7 Z1122 7),Z2142,Z3211,(R u7 Z1122 7)⟩⟩,⟨⟨Z424,Z1486,Z2362,Z3564⟩,⟨(R u70 Z668 70),(R Z1661 u49 49),Z2487,Z3833⟩,⟨(R (R (R Z895 u66 66) u84 84) u114 114),(R u7 Z1967 7),(R u57 Z2917 57),Z4093⟩,⟨(R u120 Z1193 120),Z2214,Z3293,(R u120 Z1193 120)⟩⟩,⟨⟨(R Z469 u66 66),Z1516,Z2388,Z3656⟩,⟨(R u7 Z704 7),(R (R (R Z1742 u66 66) u100 100) u114 114),(R Z2747 u125 125),Z3879⟩,⟨Z1035,(R u36 Z2016 36),(R u57 (R u50 Z2955 50) 57),Z4132⟩,⟨(R Z1263 u91 91),(R u36 Z2241 36),Z3317,(R Z1263 u91 91)⟩⟩,⟨⟨Z549,Z1538,Z2416,Z3718⟩,⟨Z752,(R (R u36 Z1820 36) u52 52),Z2787,Z4027⟩,⟨(R u6 Z1077 6),(R u121 Z2096 121),(R u57 Z3118 57),(R u6 Z1077 6)⟩,⟨(R Z1321 u122 122),Z2306,Z3382,(R Z1321 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u20 Z1392 20),(R Z2323 u125 125),Z3415⟩,⟨Z559,Z1562,Z2422,Z3735⟩,⟨Z775,Z1866,Z2806,Z4050⟩,⟨(R u70 Z1093 70),(R u121 Z2106 121),Z3178,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1466,Z2343,Z3508⟩,⟨(R u6 Z635 6),Z1614,Z2471,Z3784⟩,⟨(R u65 Z837 65),(R u6 Z1925 6),(R u120 (R u116 Z2890 116) 120),(R (R Z4076 u27 27) u91 91)⟩,⟨(R u71 Z1139 71),(R Z2164 u122 122),(R Z3236 u64 64),(R u71 Z1139 71)⟩⟩,⟨⟨Z437,Z1496,Z2371,Z3589⟩,⟨(R u70 Z677 70),(R u65 Z1682 65),(R (R u50 (R Z2563 u49 49) 50) u52 52),Z3841⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),(R u71 Z1988 71),(R u57 Z2924 57),Z4113⟩,⟨(R u57 Z1223 57),(R Z2222 u123 123),(R u120 Z3299 120),(R u57 Z1223 57)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z1522,Z2396,Z3670⟩,⟨(R u71 Z723 71),(R u36 Z1748 36),Z2753,Z3884⟩,⟨Z1048,(R (R Z2059 u72 72) u100 100),(R u124 (R u116 Z3095 116) 124),Z4145⟩,⟨Z1292,(R u124 Z2259 124),Z3328,Z1292⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1422 u84 84) u91 91),(R Z2328 u125 125),Z3427⟩,⟨(R Z578 u68 68),Z1570,Z2430,Z3756⟩,⟨(R Z787 u72 72),Z1880,Z2820,Z4055⟩,⟨(R u70 Z1100 70),Z2117,Z3183,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1478 u125 125),Z2351,Z3519⟩,⟨(R u6 Z647 6),Z1634,Z2477,Z3791⟩,⟨(R u50 (R u20 Z849 20) 50),(R u70 Z1941 70),(R u120 (R u116 Z2897 116) 120),Z4081⟩,⟨(R u71 Z1153 71),Z2170,(R (R Z3258 u123 123) u125 125),(R u71 Z1153 71)⟩⟩,⟨⟨Z451,Z1508,Z2379,Z3616⟩,⟨(R u7 Z691 7),Z1693,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3868⟩,⟨(R (R u20 Z977 20) u52 52),(R u71 Z1997 71),(R u121 Z2943 121),Z4121⟩,⟨(R u57 Z1235 57),Z2227,(R u124 Z3303 124),(R u57 Z1235 57)⟩⟩,⟨⟨Z513,Z1528,Z2409,Z3707⟩,⟨(R u71 Z730 71),(R u51 (R u36 Z1754 36) 51),Z2761,(R (R Z4017 u27 27) u91 91)⟩,⟨(R Z1056 u69 69),(R u57 Z2072 57),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4167⟩,⟨Z1298,(R u124 Z2268 124),Z3339,Z1298⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1450,Z2332,Z3437⟩,⟨Z599,(R Z1582 u91 91),Z2436,Z3762⟩,⟨(R u1 Z804 1),Z1892,(R u120 Z2835 120),(R (R Z4063 u27 27) u91 91)⟩,⟨Z1110,Z2139,(R (R Z3207 u122 122) u125 125),Z1110⟩⟩,⟨⟨(R u65 Z411 65),Z1482,Z2359,Z3550⟩,⟨(R u70 Z661 70),Z1638,Z2484,Z3806⟩,⟨(R u50 (R u20 Z860 20) 50),(R u70 Z1950 70),(R u120 (R u116 Z2904 116) 120),Z4089⟩,⟨(R u20 Z1168 20),Z2195,(R (R Z3263 u123 123) u125 125),(R u20 Z1168 20)⟩⟩,⟨⟨Z463,Z1512,Z2383,Z3652⟩,⟨(R u7 Z700 7),(R u50 (R u36 Z1705 36) 50),(R Z2726 u49 49),Z3876⟩,⟨(R Z1027 u5 5),(R u71 Z2004 71),(R u57 Z2952 57),Z4127⟩,⟨(R u121 Z1252 121),(R u36 Z2234 36),(R u124 (R u120 Z3308 120) 124),(R u121 Z1252 121)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1534,Z2413,Z3713⟩,⟨Z746,(R (R (R Z1795 u67 67) u100 100) u115 115),(R u120 Z2781 120),Z4022⟩,⟨(R u6 Z1069 6),(R u57 Z2080 57),(R u57 Z3112 57),(R u6 Z1069 6)⟩,⟨(R Z1318 u122 122),Z2299,Z3375,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1455,Z2339,Z3446⟩,⟨Z625,Z1587,(R Z2458 u64 64),Z3778⟩,⟨(R u65 Z828 65),(R u6 Z1909 6),Z2846,(R (R Z4068 u27 27) u91 91)⟩,⟨(R u7 Z1126 7),Z2143,Z3231,(R u7 Z1126 7)⟩⟩,⟨⟨Z425,Z1488,Z2363,Z3566⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),(R u121 Z2531 121),Z3835⟩,⟨(R (R (R Z897 u66 66) u84 84) u114 114),(R u7 Z1968 7),(R u57 Z2918 57),Z4094⟩,⟨(R u120 Z1198 120),(R Z2217 u123 123),(R u124 (R u120 Z3295 120) 124),(R u120 Z1198 120)⟩⟩,⟨⟨(R Z472 u66 66),Z1517,Z2390,Z3658⟩,⟨(R u71 Z714 71),(R (R (R Z1743 u66 66) u100 100) u114 114),(R Z2748 u125 125),Z3880⟩,⟨Z1039,(R u36 Z2022 36),(R u57 Z2956 57),Z4135⟩,⟨Z1269,Z2250,Z3318,Z1269⟩⟩,⟨⟨Z550,Z1543,Z2418,Z3719⟩,⟨Z755,(R (R u36 Z1823 36) u52 52),Z2788,Z4030⟩,⟨Z1079,(R u121 Z2098 121),(R u57 Z3122 57),Z1079⟩,⟨Z1375,Z2307,Z3384,Z1375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672699 ok1672699)
