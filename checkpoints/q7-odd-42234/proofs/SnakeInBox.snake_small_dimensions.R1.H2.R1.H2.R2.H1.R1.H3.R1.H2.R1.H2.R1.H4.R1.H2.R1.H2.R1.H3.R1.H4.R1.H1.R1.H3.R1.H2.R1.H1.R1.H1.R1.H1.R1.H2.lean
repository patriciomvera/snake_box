import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1805103 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (lf 101717107957927) (lf 12544200349672429617172) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244535) (lf 999920078253801626) (lf 139104127525053)) (node (lf 53330676293661) (lf 46734412161093) (lf 123710025179345) (lf 3391779)) (node (lf 12684992683) (lf 129207314768067) (lf 132506789388489) (lf 3309929))) (node (node (node (lf 13691617436) (lf 138550679928886) (lf 13691617436) (lf 13691617436)) (lf 12953526455) (lf 119311441748167) (lf 9372026984762097385646)) (node (node (lf 101715631349897) (lf 128658162139236) (lf 101715631349897) (lf 101715631349897)) (lf 105015911309471) (lf 121510733455565) (lf 17249067261)) (node (lf 12013854883) (lf 1026937276964839618) (lf 15772442787) (lf 3350935)) (node (lf 11879702695) (lf 14832738501) (lf 1071985919098699946) (lf 3416479))) (node (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 855787295844221098) (lf 53332287348761) (lf 9445818464107210014896)) (node (lf 1286173) (lf 11806208974138999439392) (lf 53332690001999) (lf 17248821441)) (node (lf 125356406571173) (lf 963883583378350274) (lf 1062977070778040484) (lf 3195211)) (node (lf 131953275027628) (lf 16040714443) (lf 130307900350669) (lf 116558433779736))) (node (node (node (lf 954848893111279762) (lf 131954818023496) (lf 954848893111279762) (lf 954848893111279762)) (lf 139101174472891) (lf 15101272265) (lf 15571026104)) (node (lf 1302559) (lf 5033730115) (lf 140202699612375) (lf 3178765)) (node (lf 102815948431523) (lf 128107668906181) (lf 1071984270166999238) (lf 3375457)) (node (lf 1387141674337476628) (lf 14430150867) (lf 9298240007367613317292) (lf 1753174)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 963870386419859607) (lf 126458467762266) (lf 963870386419859607) (lf 963870386419859607)) (lf 35738356211743) (lf 53332555817045) (lf 139104060407996)) (node (lf 1008894837821505688) (lf 112713432342723) (lf 9445746397716005191840) (lf 3375413)) (node (lf 12684992677) (lf 5167996997) (lf 13355938164705535279146) (lf 3342703))) (node (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (lf 12953526425) (lf 118211661586583) (lf 62129454063665)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551833775) (lf 139103053766813) (lf 17249067249)) (node (lf 8338730055520019054755) (lf 56630687883331) (lf 1603340847951945764) (lf 3522881)) (node (lf 12819226795) (lf 1695823) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 855786745484361882) (lf 48933972287513) (lf 9445818463007429755056)) (node (lf 6241624093) (lf 106115691389089) (lf 69825364451415) (lf 3195139)) (node (lf 56628540203047) (lf 1035945575865442498) (lf 1892455) (lf 3375445)) (node (lf 12550840499) (lf 8781650092566125297862) (lf 139104396091621) (lf 125354526933016))) (node (node (node (lf 47830836387863) (lf 119860995244116) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021037) (lf 1794139) (lf 1024059)) (node (lf 10805829787) (lf 14161584323) (lf 140202699579599) (lf 3293453)) (node (lf 129204361715875) (lf 8560226109437932765320) (lf 1071983720075411622) (lf 3514795)) (node (lf 101716973740181) (lf 14698602707) (lf 69826572574823) (lf 1884262)))) (node (node (node (node (lf 17716936713) (lf 109963377180726) (lf 17716936713) (lf 17716936713)) (lf 855785096552431766) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 84628054252200188107210760) (lf 139652607492186) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115691405495) (lf 68725987057749) (lf 141304358887615)) (node (lf 2617548835) (lf 125907840311491) (lf 15504023779) (lf 3506485)) (node (lf 1433647) (lf 7315497029) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 12013707411) (lf 125356808634426) (lf 12013707411) (lf 12013707411)) (lf 105016045559979) (lf 972895731106496662) (lf 13577312604388730732592)) (node (node (lf 120409073885339) (lf 131957099724906) (lf 120409073885339) (lf 120409073885339)) (lf 9371810785588751548574) (lf 139103053717661) (lf 17249050865)) (node (lf 1315079681447600162) (lf 127007083520195) (lf 128108474425509) (lf 3227973)) (node (lf 16040583343) (lf 7449731143) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 99516339626131) (lf 139650862661696) (lf 99516339626131) (lf 99516339626131)) (lf 35738221977645) (lf 119311441764505) (lf 15168323762)) (node (lf 14832345243) (lf 106115557171377) (lf 140202833862875) (lf 3449251)) (node (lf 127005875364007) (lf 99135754527527676485861384) (lf 13208364209916567142438) (lf 3490133)) (node (lf 12282388643) (lf 12396716465226540220488) (lf 139104396091565) (lf 138548666662936))) (node (node (node (lf 10256632915856673923090) (lf 131955623329876) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 139101174472861) (lf 121510733439179) (lf 876635)) (node (lf 12819095707) (lf 15235342531) (lf 9371954918371161194654) (lf 3244303)) (node (lf 1053937981860438178) (lf 12175256455500821782594) (lf 62129454243913) (lf 3424613)) (node (lf 846777897163571364) (lf 14698569875) (lf 61030076833839) (lf 2080894)))) (node (node (node (node (lf 147339658756124) (lf 125356540198966) (lf 147339658756124) (lf 147339658756124)) (lf 31339772813337) (lf 1540282755513507862) (lf 9372026984762366017742)) (node (node (lf 119309428007063) (lf 131956428636256) (lf 119309428007063) (lf 119309428007063)) (lf 140200686117047) (lf 123709890978005) (lf 140754603065534)) (node (lf 11476967587) (lf 125908377215173) (lf 15772475619) (lf 3473719)) (node (lf 4228243495) (lf 15906480331) (lf 1071986469458690250) (lf 3449251))) (node (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 105015911276715) (lf 53332287348821) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 139654083887216) (lf 120409073868947) (lf 120409073868947)) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 141304224686273)) (node (lf 125906229502117) (lf 118211393151171) (lf 130307766132901) (lf 3408201)) (node (lf 62126769446957) (lf 14966989007) (lf 139104396091627) (lf 100065759117336))) (node (node (node (lf 117108525703317) (lf 123158724870216) (lf 117108525703317) (lf 117108525703317)) (lf 95509714830349899919622172) (lf 15101272277) (lf 15638143161)) (node (lf 12684861589) (lf 9445602264933595480224) (lf 123710025162911) (lf 3383707)) (node (lf 10994520702001000833058) (lf 119311039013063) (lf 131407277777095) (lf 3473751)) (node (lf 6863008549520194945170) (lf 1008921229322191048) (lf 9298240007368016167084) (lf 1523770))) (node (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 9298023808194401697964) (lf 122610245001371) (lf 1711436585126035516)) (node (lf 14966841503) (lf 1613893) (lf 12986944728738600517712) (lf 3277079)) (node (lf 7315234859) (lf 120410282221763) (lf 128108608659657) (lf 3408231)) (node (lf 846777897163456660) (lf 1531274456747122756) (lf 132507192090855) (lf 109963242962996))))) (node (node (node (node (node (lf 548883) (lf 126455917625396) (lf 548883) (lf 548883)) (lf 105015777091751) (lf 121510330785941) (lf 132507192058063)) (node (node (lf 819742003801809042) (lf 138552827412566) (lf 819742003801809042) (lf 819742003801809042)) (lf 35738356244527) (lf 990912328639266970) (lf 140754468831452)) (node (lf 53330676293657) (lf 55531042054213) (lf 123710025113761) (lf 3227941)) (node (lf 15906218155) (lf 981897982156300482) (lf 15638241481) (lf 3441003))) (node (node (node (lf 148439304618014) (lf 139650191573046) (lf 148439304618014) (lf 148439304618014)) (lf 12416639129) (lf 122610110881991) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 131956697071716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200551866551) (lf 139103053766869) (lf 141304359002353)) (node (lf 15235080355) (lf 1026937276964864197) (lf 8634112179769926238370) (lf 3375425)) (node (lf 12819243183) (lf 15906480325) (lf 1941613) (lf 3441021))) (node (node (node (lf 46730922074131) (lf 119859653066816) (lf 46730922074131) (lf 46730922074131)) (lf 855787295844221082) (lf 48934106505241) (lf 8892402629997261095088)) (node (lf 2214830101) (lf 106115691421881) (lf 69825498701911) (lf 9482770506746634698944)) (node (lf 1368103) (lf 1035941177416278210) (lf 1044961022799544484) (lf 3342667)) (node (lf 131954281685166) (lf 14966972615) (lf 130307900350637) (lf 117657945423896))) (node (node (node (lf 954862087519248530) (lf 138551887888456) (lf 954862087519248530) (lf 954862087519248530)) (lf 103916399665325) (lf 15101272217) (lf 1040509)) (node (lf 4228112407) (lf 1450199766641705027) (lf 122610245099679) (lf 3195149)) (node (lf 129204227498147) (lf 128106595131529) (lf 1071984270166999206) (lf 3408225)) (node (lf 1387139475112755220) (lf 14698586323) (lf 1957999) (lf 1785946)))) (node (node (node (node (lf 1597603) (lf 139650057355316) (lf 1597603) (lf 1597603)) (lf 855785096552530086) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 963870386419851410) (lf 128657491050586) (lf 963870386419851410) (lf 963870386419851410)) (lf 69823350956087) (lf 68725987057755) (lf 2089087)) (node (lf 1008911880453079196) (lf 117111478853827) (lf 9445746397716005126304) (lf 3391797)) (node (lf 15906218149) (lf 5436448837) (lf 131407546245323) (lf 3375473))) (node (node (node (lf 13825851550) (lf 117660227125306) (lf 13825851550) (lf 13825851550)) (lf 864792845495992472) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 7969822190145161560200) (lf 131956831289446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551833759) (lf 139103322218701) (lf 17249067233)) (node (lf 1351717) (lf 56630687948871) (lf 1603338648727093284) (lf 3547567)) (node (lf 16040452267) (lf 5436465223) (lf 68727060930661) (lf 3359103))) (node (node (node (lf 46732801187861) (lf 128655746220096) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 53332287234073) (lf 1859795)) (node (lf 10805813403) (lf 141300197744825) (lf 69825364418591) (lf 3219847)) (node (lf 100617059360931) (lf 1646665) (lf 1612349146718330950) (lf 3391829)) (node (lf 12148170915) (lf 62128917192783) (lf 132507057823949) (lf 126454038577176))) (node (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021021) (lf 122610379350227) (lf 1040491)) (node (lf 12819112095) (lf 15235326147) (lf 140202699579551) (lf 3326221)) (node (lf 129205167055019) (lf 8560262138234951729288) (lf 1908841) (lf 3539297)) (node (lf 103916265447589) (lf 14430134467) (lf 62129856897103) (lf 1917034)))) (node (node (node (node (lf 17717329929) (lf 116560447045686) (lf 17717329929) (lf 17717329929)) (lf 855784546461073558) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 84628054252200188107194376) (lf 125359358771296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691405487) (lf 53332555767837) (lf 141304358756543)) (node (lf 2886000675) (lf 125908377182403) (lf 15772459235) (lf 3359031)) (node (lf 3288719399) (lf 14027432139) (lf 131407411962059) (lf 3482023))) (node (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 105016045559963) (lf 999917878962077846) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 9371810785588751483038) (lf 8265136760400524181660) (lf 17249050849)) (node (lf 99517413499043) (lf 118211393167559) (lf 130307497681093) (lf 3293509)) (node (lf 8781505959783715651750) (lf 7449862223) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 35738221977629) (lf 15101272279) (lf 17248887001)) (node (lf 10805813397) (lf 106115557171361) (lf 123710025195679) (lf 3482023)) (node (lf 100067236438178) (lf 119310502125765) (lf 1612349146650951718) (lf 3359063)) (node (lf 12282388627) (lf 114912858317001) (lf 139104127590605) (lf 139648178307096))) (node (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 139100905971885) (lf 121510733439131) (lf 876603)) (node (lf 14966579355) (lf 14161633475) (lf 9371954918371161129118) (lf 3260687)) (node (lf 1053944579064430763) (lf 12175328519692063703115) (lf 62129454227529) (lf 3457381)) (node (lf 846777897163571348) (lf 8043744303020015894674) (lf 69826438291535) (lf 100067638165556)))) (node (node (node (node (lf 1417373) (lf 126456051843126) (lf 1417373) (lf 1417373)) (lf 35737953558553) (lf 1540279456911376406) (lf 9372026984762366017710)) (node (node (lf 119307817394325) (lf 138553498501216) (lf 119307817394325) (lf 119307817394325)) (lf 140200686117039) (lf 123709890977997) (lf 140754602934462)) (node (lf 12013838499) (lf 954875284611965122) (lf 15504007363) (lf 3506487)) (node (lf 7449468967) (lf 14027432133) (lf 1071986469458690218) (lf 3187075))) (node (node (node (lf 12013756563) (lf 139650460008506) (lf 12013756563) (lf 12013756563)) (lf 105015911276699) (lf 48934106603593) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 11806208975238779568160) (lf 1826911) (lf 141304224555201)) (node (lf 98967590576290) (lf 127007486173379) (lf 128108474179749) (lf 3424585)) (node (lf 106114751783085) (lf 16040730831) (lf 132507057873101) (lf 102264782405656))) (node (node (node (lf 117110136316053) (lf 125357748158536) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187765) (lf 14564368585) (lf 17181769944)) (node (lf 14832345237) (lf 9445602264933327044768) (lf 140202833862863) (lf 3211529)) (node (lf 96218878664867) (lf 128107668906183) (lf 131407277777063) (lf 3490135)) (node (lf 1482805) (lf 1080978823360118984) (lf 8855504637150434525356) (lf 1572928))) (node (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 9298023808194401697948) (lf 120410684874907) (lf 141304224653533)) (node (lf 8191210140627843104918) (lf 46734143692867) (lf 12986944728738600517664) (lf 3424537)) (node (lf 3288703013) (lf 129207314784459) (lf 16175145191) (lf 3424615)) (node (lf 1396149973103861798) (lf 1531274456747122708) (lf 140203907735787) (lf 116560312827956))))) (node (node (node (node (node (lf 141841429446674) (lf 128654940913716) (lf 141841429446674) (lf 141841429446674)) (lf 105015777091735) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 963857191877664914) (lf 139652339056726) (lf 963857191877664914) (lf 963857191877664914)) (lf 35738356244511) (lf 999919527894007962) (lf 140754468831420)) (node (lf 123708011454623) (lf 55531042086981) (lf 123709890961617) (lf 3195179)) (node (lf 12685025453) (lf 1053955576194228418) (lf 16175145161) (lf 3342701))) (node (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 12953526453) (lf 122609976631495) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 138553766936676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200551866543) (lf 121510733455517) (lf 141304359002337)) (node (lf 12013887651) (lf 1630279) (lf 1876069) (lf 3408193)) (node (lf 16040468655) (lf 15906611405) (lf 62129722712165) (lf 3473789))) (node (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 855787295844155546) (lf 53332287332425) (lf 9445818464107209818288)) (node (lf 6241394717) (lf 106115691421857) (lf 53332690001951) (lf 3162371)) (node (lf 56628003266595) (lf 1035945575462789314) (lf 1062975421309026468) (lf 3178833)) (node (lf 131954281685164) (lf 16040714439) (lf 139104127639757) (lf 119856968712216))) (node (node (node (lf 954862087519273109) (lf 139651399532616) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916399665309) (lf 14564270233) (lf 1024107)) (node (lf 6375596055) (lf 13356277955) (lf 140202699612367) (lf 3244301)) (node (lf 129205167038635) (lf 8560262142083443769540) (lf 1044962122311188646) (lf 3440993)) (node (lf 11363464596172608667668) (lf 14295916739) (lf 62129856929895) (lf 1835104)))) (node (node (node (node (lf 13020446866) (lf 102266795671606) (lf 13020446866) (lf 13020446866)) (lf 855785096552530070) (lf 990910679573217476) (lf 131407411994831)) (node (node (lf 18143619768341) (lf 131956025983066) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956079) (lf 68725718605909) (lf 1720444884026638398)) (node (lf 1008911880453062808) (lf 125907571876035) (lf 9445746397715736690848) (lf 3424565)) (node (lf 15906349229) (lf 6241787981) (lf 131407546245291) (lf 3408241))) (node (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 999917878962176198) (lf 13577312605488510992432)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 7084410014100092207262) (lf 139103322218653) (lf 17249067201)) (node (lf 55528894275619) (lf 113812943986883) (lf 130307766132963) (lf 3424579)) (node (lf 12819226791) (lf 7449747535) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 99516071190675) (lf 131954281152576) (lf 99516071190675) (lf 99516071190675)) (lf 35738222026805) (lf 119311441764553) (lf 1859763)) (node (lf 10537361557) (lf 106115691323553) (lf 123710025195735) (lf 3326211)) (node (lf 127005338427555) (lf 99135754527527676485877828) (lf 1612349146718330918) (lf 3424597)) (node (lf 12148170899) (lf 62128917192781) (lf 132507057823917) (lf 128653061865496))) (node (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472885) (lf 122610379350219) (lf 1040475)) (node (lf 14966595743) (lf 13624729795) (lf 9371954918371161194702) (lf 3162383)) (node (lf 129205167022243) (lf 8560262142083443769480) (lf 62129454243941) (lf 3375461)) (node (lf 103916265447573) (lf 14430134419) (lf 62129856897071) (lf 1966192)))) (node (node (node (node (lf 1245321) (lf 119858981978166) (lf 1245321) (lf 1245321)) (lf 1515577) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 106115691405471) (lf 68725987057741) (lf 140203773386943)) (node (lf 1306066984232058915) (lf 117111747322053) (lf 15369789635) (lf 3408183)) (node (lf 7449485359) (lf 13758980293) (lf 131407411962027) (lf 3539313))) (node (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 103916399648923) (lf 999917328870719638) (lf 132507192107185)) (node (node (lf 120407194820755) (lf 139653681234026) (lf 120407194820755) (lf 120407194820755)) (lf 9371810785588483047582) (lf 9298167940976811278492) (lf 17249050817)) (node (lf 125905692565667) (lf 127007486189767) (lf 125909316706469) (lf 3342661)) (node (lf 1450033) (lf 14027448523) (lf 110016382146554406048989228) (lf 1245208))) (node (node (node (lf 117110136283283) (lf 117661166649416) (lf 117110136283283) (lf 117110136283283)) (lf 68723839311925) (lf 14564384969) (lf 17248886969)) (node (lf 12684894365) (lf 7121298999747529801888) (lf 123710025162959) (lf 3514795)) (node (lf 126455515504802) (lf 128106595147973) (lf 131407277777123) (lf 3408215)) (node (lf 12550824099) (lf 123709085573321) (lf 139104127590573) (lf 1474612))) (node (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 139100905971869) (lf 121510733373595) (lf 745531)) (node (lf 12819095703) (lf 15235375299) (lf 9371954918370892693662) (lf 3326223)) (node (lf 1053944579064422562) (lf 113813212455107) (lf 1621357445551784008) (lf 3506533)) (node (lf 828761849185206420) (lf 1744981) (lf 69826438291503) (lf 102266661453876)))) (node (node (node (node (lf 1679517) (lf 128655075131446) (lf 1679517) (lf 1679517)) (lf 35737953542169) (lf 12617996333166656798742) (lf 8855513644349823500462)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117023) (lf 139103322218715) (lf 1153061708313116862)) (node (lf 15235063971) (lf 1026932878649893058) (lf 15504007331) (lf 3522871)) (node (lf 7449600047) (lf 14832771277) (lf 1071986469458493610) (lf 3219847))) (node (node (node (lf 14161240211) (lf 109964048269376) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 48934106603545) (lf 141303419314353)) (node (lf 981871590655615122) (lf 11806208975238779502624) (lf 53332690034775) (lf 17248952545)) (node (lf 125355869642914) (lf 127008023044291) (lf 130307497435301) (lf 3457353)) (node (lf 132504104607919) (lf 13893198023) (lf 132507057873069) (lf 105563317338136))) (node (node (node (lf 117110136348821) (lf 126457259802696) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187757) (lf 119311307448473) (lf 17181769912)) (node (lf 14832607389) (lf 9445602263833815416992) (lf 140202833862815) (lf 3227913)) (node (lf 102816082665643) (lf 119311039013061) (lf 128108608413863) (lf 3539287)) (node (lf 33538661720085) (lf 1080987069898670284) (lf 9298240007368015970476) (lf 1638472))) (node (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 9298023808193998979228) (lf 999920078253867210) (lf 141304224653501)) (node (lf 1318945) (lf 46734412128323) (lf 12986944728738332016672) (lf 3490073)) (node (lf 7315234853) (lf 120410416439491) (lf 15638257865) (lf 3457383)) (node (lf 1396149973103861782) (lf 1531272257522401300) (lf 132507192090831) (lf 117659824472116))))) (node (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 105015642841239) (lf 121510599237781) (lf 140203907735759)) (node (node (lf 963870386017198226) (lf 123159932829786) (lf 963870386017198226) (lf 963870386017198226)) (lf 35738356211759) (lf 1810525) (lf 140754468700348)) (node (lf 864779649745649816) (lf 11953940561512800755778) (lf 9445746397716005191888) (lf 3309867)) (node (lf 15906250925) (lf 1679437) (lf 1080992019110461640) (lf 3285391))) (node (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 12416622745) (lf 122609976631447) (lf 62129856946225)) (node (node (lf 7969822186296669536392) (lf 139653278580836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866527) (lf 139103053766861) (lf 141304359002305)) (node (lf 15235113123) (lf 56630687899719) (lf 1603340847951945796) (lf 3440961)) (node (lf 11745452199) (lf 8707854109071898132676) (lf 68727060930667) (lf 3506557))) (node (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 846779546229620890) (lf 53332287332377) (lf 9445818464106941382832)) (node (lf 4093878293) (lf 106115691389105) (lf 52232909938767) (lf 3187075)) (node (lf 56628540137507) (lf 1035945575865450695) (lf 1062977070777794724) (lf 3342673)) (node (lf 12282405043) (lf 16040845519) (lf 139104127639725) (lf 123155503644696))) (node (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 8265118743802991411352) (lf 1024091)) (node (lf 6375858207) (lf 13624713411) (lf 140202699612319) (lf 3260685)) (node (lf 102816082649251) (lf 7969930299079227113608) (lf 1071984270166769830) (lf 3490145)) (node (lf 101716973740197) (lf 14295916691) (lf 69826572574827) (lf 1867876)))) (node (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 828762948696850582) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 84628054252200188107210772) (lf 138553095848026) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823350956063) (lf 53332555767885) (lf 141304358887647)) (node (lf 1335331) (lf 117111747289283) (lf 9445746396616225063072) (lf 3473717)) (node (lf 8707709976289488486564) (lf 6241755205) (lf 130307900334251) (lf 3441009))) (node (node (node (lf 10403094675) (lf 123157785346106) (lf 10403094675) (lf 10403094675)) (lf 105016045559987) (lf 999917878962176150) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588751548590) (lf 139103053717709) (lf 141304358772929)) (node (lf 55528894341157) (lf 118210990497987) (lf 128108474425541) (lf 3490115)) (node (lf 16040452263) (lf 6375989323) (lf 62129722662957) (lf 3441023))) (node (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311931) (lf 14564384981) (lf 1728691)) (node (lf 12684861595) (lf 141300197744801) (lf 123710025195727) (lf 3350935)) (node (lf 127005875298467) (lf 99135754527527676485877768) (lf 1612345848116068390) (lf 3473749)) (node (lf 12550856883) (lf 62128917192777) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 47832447049751) (lf 128657088397396) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472877) (lf 122610379350171) (lf 1040443)) (node (lf 10671579287) (lf 14161600707) (lf 8265145767599913156766) (lf 3211535)) (node (lf 837765199746654370) (lf 8560262142083443753096) (lf 57731273498697) (lf 3391845)) (node (lf 103915996881045) (lf 14698569923) (lf 69826438324327) (lf 2064508)))) (node (node (node (node (lf 1638537) (lf 123157516910646) (lf 1638537) (lf 1638537)) (lf 35737953558581) (lf 1540282755513507910) (lf 140203773452463)) (node (node (lf 101715094462601) (lf 128657893703776) (lf 101715094462601) (lf 101715094462601)) (lf 140200686117051) (lf 68725718556749) (lf 140754603065566)) (node (lf 11208532131) (lf 125907840344261) (lf 15369789603) (lf 3424567)) (node (lf 3154468903) (lf 14832738507) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 103916399583387) (lf 1777753) (lf 141303419363561)) (node (node (lf 120409073901723) (lf 138554572243056) (lf 120409073901723) (lf 120409073901723)) (lf 9371806279240076607646) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 125906229436579) (lf 127008023060679) (lf 130307766132933) (lf 3375433)) (node (lf 62126769446959) (lf 14027448519) (lf 132507057873125) (lf 98966247473176))) (node (node (node (lf 99516339658901) (lf 119860189937736) (lf 99516339658901) (lf 99516339658901)) (lf 68723839311917) (lf 14564384921) (lf 17248755897)) (node (lf 14832378013) (lf 9445602264933595545776) (lf 140202833862871) (lf 3547567)) (node (lf 126456052433063) (lf 110514274869385) (lf 128108608643239) (lf 3424599)) (node (lf 12550824083) (lf 132506252353743) (lf 9298240007368016167116) (lf 1490998))) (node (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 7084401006900703232156) (lf 122610245066907) (lf 2072701)) (node (lf 14966579351) (lf 8338874188302428700867) (lf 53332690051153) (lf 3211543)) (node (lf 1417261) (lf 120410416455883) (lf 15638257893) (lf 3359079)) (node (lf 846776247694688404) (lf 51132995510293) (lf 110621361578709332567638062) (lf 105565196386356)))) (node (node (node (node (lf 1679533) (lf 131953610063926) (lf 1679533) (lf 1679533)) (lf 12416639157) (lf 122610110882003) (lf 9372026984762365821102)) (node (node (lf 119309428007061) (lf 126459138850916) (lf 119309428007061) (lf 119309428007061)) (lf 105015911309487) (lf 123709890977949) (lf 140203706269886)) (node (lf 11476983971) (lf 1026937276696404162) (lf 15772442819) (lf 3277117)) (node (lf 11879702699) (lf 15906513101) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816351084699) (lf 53332287348809) (lf 9445818464107210014928)) (node (lf 981886983818403986) (lf 11806208975238511067168) (lf 69825498701915) (lf 17248952513)) (node (lf 125356406513826) (lf 127008023109831) (lf 1062977070778040516) (lf 3162443)) (node (lf 105564995961004) (lf 14966972619) (lf 139104127639781) (lf 109961363914776))) (node (node (node (lf 810733705035423890) (lf 128656283091016) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115557187741) (lf 14564368537) (lf 17181638840)) (node (lf 8117414157133615939732) (lf 4765294659) (lf 122610245099727) (lf 3326217)) (node (lf 129204361732267) (lf 128107132035269) (lf 131407143526599) (lf 3318163)) (node (lf 1387141674337476644) (lf 1080987069898653896) (lf 9298226494919463764140) (lf 1736788))) (node (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 999920078253867162) (lf 141304224522429)) (node (lf 53330676293663) (lf 55531042021443) (lf 12986944727638820388896) (lf 3522841)) (node (lf 11611234469) (lf 129207314800843) (lf 16175145189) (lf 3506535)) (node (lf 105015777091763) (lf 1531274456545656852) (lf 132507192090799) (lf 119858847760436))))))
set_option maxRecDepth 524288 in
private def p1805103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e32086470b9e0f6253bc6450b7229d63f186710fd529ce31d83d9073a1a0a538c29b005529be01582ab09d61a6a536c0490f6929ae07a843494d319cc4144a6788fe120417983848f37033c24146ed8f361bb2532c32714c715bc3b64a6185ce0e123b6c54b0eda149a52fc0d91311297601180710de61e1c37c452b87f21dcc29549618ada0c0c1a6896107f1296e350869694b315b4293474d8f321d3252bc60b0d2d29560e786508ee31e643b84a538eae105a37dc7990df52946356865e946b08ac33045978b2e121239dc7990e7511362268a348e3b1cac38e4a4f8b2e0922526c03b0175292e2888a49838e1942523c6a30c021a5a522c4170a96290e3be8758942b07643284793887e28523c8c7930f2129061938a3f879e0d3251ec1cd0ca1258e1f0842c8ea31d444b181e0947701ac10d8a0b0516027c0fe43f3800e002c1f9491b83fa246c0fd46f18de2008a51cc65905b526564ca84fa946f1a9c4e147678ed21d9a51ac3e111a127e600480b913f128ce327838111c608fc2424a318b56149a517c103141613ec3d6c7530ec11e2e3d6878a945b18842cc4a2b8392090a514c79f0ec5289e11180a8944b17942a54a2384fe1a62510c27f0c5a178c34c4a1f80aa07da50eca0f0ca1286e2d185269433040c27d41e38092078a50bc445142b0f3c27c47178f321c5a509c7af0ef71e643bd4a118a32166204fc75b0ed21c6a04cc09f013200fa507c0070012148a506c3270606105c36c83f8936326c41fd4a0b80d61062504c1e1140f1d4c3844a0587e202ea501c32506d12806125868893ff053c2b449fd829e15924fdc49d0d0d26a608189a893f30e1424249f78d461a0a394c5230ca11b5e36b872893eb17bc2a54631879e18c24f9c5ef0a991b263ce86c88dc71b8c01149f1864e0f3c315878b11af1eb446b49ef80920ff2370c6e1003125a602483fa8d8f25a429346c58d8e1b124f6c327082d27ae3d386d507f527a602481e093cf0c0c293877307f125f61f4897c8e7f1e6c39f427b85ce0e54190427984f6006c13c49e587c611fa4f1c6870d0a12c44c449e1806e020a4b5c27112d5277e1cf839b0a7d2776302814d0ac5276e4ed84ab0ba61a0a4edc9790d061a14256896a93b3249c1c149d78d2e1a6c14e8934937b0cfc4de45df874a008425685de93ab0e8418d49d387420c824e8c7ed0fba15cc3f349cf8c0a191a4e4c9c50ba617544e449cd8a22150a4e5c9c50ba2173c4e4c8fb0042271e1388686938b1a0c342826f11f712a447d49c385321a6a4e0c3350ac126fe0c580208e7b1e4c39e49bd8c0615824ddc14f041d26e60c48020936f089c32f49b5844e19724d9c5fb1259253e4a784168eaf1e643ab49b18db2105a3a9c7ad0ea51db64a0876c935709d413989aa935f0c9c2a549ad8a2619424d5c5cf00411bd60e4825b03e11b3e01186cf0de926a61e784fc8da31ddc3d6873688031b44200474b8e961e843b149a785ca0d0a4d2c0b90491268e2e58020934309b4343499f92d224f24c4c5cf1311231e463870c93030a444c0499d839e0a8c121499b89d2266630a8696932f0cdc2b049958f561d824b7c69912de1a6a4c9c1ad00551b463a684ff0da21d924c8c57b0cb5263e10f865e931b1c2c392498b844a197a385c7a10e151dbe3d0876e9313174401046fd8ed21bf24c3c5850cb51c4e38987ad0e4526161c084829307099c1214981839e08324bfc1c7043e08324bec4df12f70dfc24249798baa00823cfc7a10f3d25de22986c10cb525d6112865c92e723643844971870212124b7c4eb12db1824015496b84de008236ac6d50ea125a61fe87738ee61e4c3a7496783c625963a889638ed21c424b0c73912bf1e843a547ab8f5a1eaa4aec4e10869256e110865c92b3088432f49578aee196a4aac5bf0d09254e22d865a92a30cac20b83b30a95253e3ab87990f5d253611286bf0cb9131e263832b082d252e1558949855200aa4a3c3e1089a10c24a2c1c7043e083a4a1c70912831eb43bb493f8742008249ec3030a5524ee35584630cbd249e1cb892692730f84227842e926f150c2a083a3063524d61e2892e9267185c1e2802a926305b42d0492f836200aa496c6a90d2d24ae2f2889492530e64241492787321a0a492c64f046a11fa491c15d0489248615382a50055247e28b8650923b181c3518696923701bc036891692331c643bec7930ef9245e0a381491197232c002491580820fea489c2a709d61a7a086c10d01f5244612180f908fd243e05c847e921b0efc01546d38da61dca485c06b03f91b6636c87529213139c483c4e50055241628c86508db31b643a449038276151246dc005025e236a480c48311ff0fc447ec3ef001923ee253802091f309ac46a48f784d609a401048f583aa23ce0eb800c91e3166c2d0818d07320082477c0b111a923b6350869a91d71a8434148e986f60082473c6130ddf184401546e38dde1b2e00c86cb0dc523962f2854c8d8b1b1400248e38a3e0e042cf48e18a3e237e290800c91bb001446dc0190d8a1e6c37048d98f5a1c4a46bc7770a9523562e385c50041234e0e4825b0485234619b842c919f0cb4466c37d05ed232e01186c90f3a1bba464c6ef0045231e36887a2918b0bac173859891870fac1f6800c918301ec21848bf80b6104245ec0cd0041) (q (ReplayFast.packedGroup 6 0x11943c34a2780f6115c51348d188aa234257acaf509052e465c8847c974b16dc29f4ba38a8a2e86396859e973f1cb42a04b9d87e2074c3284b9b849a2b425ccc1d1172f14843284b9581e600fa5c9cb8909052e460798482971f13f41c684fa971b05442b44b8b8296082a5c4c0cd005e017a5c3c5bf0d112e165a888c8970716fc2a24b8187260f62127c24f02060aea245c4910915039e07384c111912dfe2bd87e896fb19342b14b7b863210325bcc3e908ae2d1a5bbc04507f52dd632f858308cd2dce1d8841685fb1bb417e88c884e3128c341868707c609c45474b71900a179c4034b6f8d0e1a142ea88fa85fb1b8417e86c896db130c20c492b925622625b5cb51169d2da6289854096cf047c0b74b65849a263259ac46516692d8e3a883fa96c3137c0154b5f867e00aa17ec2fd07f1228e45185e711412d7625489c696a708a45a94b2388ca2c8a4c6c04915a226340f04b5b849a03fc15d4b578cde1fc2590c5130b861512138c27112d6249c1d1848316ae104a547c6870d062a3c23f4b15962a129c2548b2095232354342479b89461a1c341818d07c62a443cd85bf0ba6008406780d90906104c5acc3bf14c11e6e25186870d0606341f18a910f360364010892709062d5e0178af48f3706341f184a3081e104c22d83a3063a0084173879a96ab17e42b04b5388ae197a5a8c493091e1b2a4b3c04912ce2d3e2238968969b285c3ee4b4b8d0a1a1c25888d49693113c32d445187c211445a3c07b085d2d162a1853f031604ea5a1c07b041927662df89d915161a0a5a0c8b1079e217a4ecc5d50a261a140c481810a8a166c2cf83130782276259fc74b07f12cf63418685124e2cee06e84b296732ce4435843b10b12ce621c843f10a52cde1938a44966b160c32d4b33878a0d02598ca0b103d2cbe28885770ac12cb61f2831305ed2cae326820c965315ec32e4b2788be2c96111865e9637117c58d4b238afa196a590c8d512d61a1258fc6750fc52c7658c87e0800b0c1c0028734963708a432f4b1988721f9258bc2230cb92c56341868704e22352264c48f060a0fe225ec4bd162a221c2648878962b12fc2618876897b227444284bd1121057e0af859c962705b42ec4b11879a0f2c3714b0f8cca10643e6806b10392c360768108961706ac0d78128961305342b44b0782da2adc2cd4b05956e1662581c029077e2c062d0872f02dd2bfe334866510692bf63e787cb15021efa57dc0f701112be61e1834895ef199c332888a95eb03cc05d4af38b52149a56fcadf116216a445144ed89da0f1c279802501ee18842ac843095e30f1c3108aef804a13d2278c52103961942276c4f1004e13b2576c6690cc620ea575c0f701092ba6185836695cf03dc0454ae58a361582495c92b112d2b8e0e58651023a07c2570c7d704361ed256fc5a70b56228256ec31300192b6e20880db08192b660e683e70ca11e8625087a095af01fc1064ad58cce19a44164ad385ce0c3c4ed479d800e07343ce4a0d803a02ea4edc5990e5e1782396c1190e591e8623684a50e5e00823cec0550f3307d40f9818902791e5e22d87878afa19823b4c1d103a600323adc38105ed1d062c186608e5f16640c185a08e5b05fc09d472b8e260ae2390c6bb13b51c1621d8a0c80331c8400c40058e42001236fc7210dbd008e3c380228d9b1e1c36647038f2e1c0a36ec7970db91c063ce87408dff1e7438242e38f320b8a08ac7a102291bce39586fe8dcf1da437346eb8ed21d6a171c72d05c51b9e39782e2822b1c0408a40238de6008a00cc6eb00311b9637280188d9b1b9c00c40058d9a001250ec3a5004124c6290893093cf15bc4f349f9807628724e5c3f113f11ae635c89ca952f15b454b4a9583a22a524c1c1c91305277628e89dc95571ad455546f5844a1bd2530c39514c12b46081821d05752b3e06e84b9159b007c13e4acb86fe11f2564c33f0ad12b1e1bf8598958b0f1c1dc8646958719041dd864895830dfc28c860d0b312afe1bf83c8957b1644241470d8f321c3255dc0d104852ae60798242956f16ec2de8020956b059412046ed8dda008a559c18302e12ac626b869a8ebf06740cd81fa8dd300643af86e88917122c4344aaf8c820e7c3234aad8f3e1d52364c6c900091cce3af87328e631e5c3984aab84c21a12554c02f019a018a553c121023e0902552c06b0f812a8e0bf82409543051c2a64a9f82da090254ec4e10d3d2a6e1f48650953303a406581088f1718ac3bbc78b0eed268e3cf878c91e30c5c29f45d98492090406788f08b9b17344d145d78bae007c2ec4a1d807a287254bc5e90a992a560a782129527007400d85da95230f8c251868713ca2a3e23e818d019e249c01042b181ea03e449c42af8562009415749fd8a3a27f2546c2a112692a2e25884af004112ae25584ad00410eae26084fd0756105a544c01d003e09da543c6a90cb52a061e785e50ae2169c3154a7d88720fe253bc1f503e229ce06c8060930f0e7c1ec496f850207ea2e7ca810d5225bc3548987150229f4543860903461a5c26b85cf14e629da543ca81005613ac4d98a7514fb2a0435484e107d21a6c34b89b30c1200ac07880f508fe121421a84a714f92a163048a83854a1a62540c4e9123929fe27584e90055261e22a898694fb0bb41c24a7b89d600aa53cc57f0a8d) (ReplayFast.packedGroup 6 0x2b5e2b68c5c8c37074c56b46198c3200a430d4bdd8ae62f72046c43d011932362f28c8c86eb0dd46514bd9839e2f62504c2191411125e175849696070f1c5814c078ae2301a584c51d1611327e2908c9e98a7182c6294bd7839e2f5a596c51516592d9e0d38b66995b0ef466545338a6632b262dc11918b52f3601a8bcc938327040154c45806a311267dc2230e8133e6130868699ef124453e4cf5800e04dc53b4cf3842e077a678c1530ac933be17483e10635235e193834d11ae1cda676c1d50ca133ae35a868299d3073c151820a970b17b45c24cc1838e29dc66080071869339e2bf894c99cb04840a94b1b8d5a2c6a671c11902793386133868888bb11742074cdf82da166a4aec3e912b9337614b8698822304442944cdb882a103c1f2831c93172c6c4c5805e99b325645a9808299af284c3464cd58cae0832669c1410251307610e8c1c99a3071c5e94ccf87d229525b6c43916d933362d786e099970bb41a14ad38b721a0a24bc31315a50c0624b830107f1309661286e29993088c33046db836e1b6a663c2b5023e09225b9c3ef0ca10ece1d98b72921f0fc44874cc5870211f2510ca210571330e1748650991b15c46464cc183ea00b453b4cbf85e20d0a15ec627057932f61788348997709fc56847478172091a061c0c30e8e0f4265cc46508b6019265bc4f3085d32d61758320996702e42414bdd879e0c0c3158bdd0a4d32c6248844513cd32be175831c995b0bac6324cab954e054a654c0ab015200b40454ca780b6103a652c36d17c60dba651c5c1062216641e282f69943099c0e48240977323145dc45b58cca1e7c4af849107f22ddc02585b50cf130d61078c350419327e0b6859e992f07d40f880d9192d32760e481f11937098c13280209933072c28b81f503e215042a180d90746325e0c68020992b1b3c3c44c93854a184c34f4c91844e0052647c467002a0da24b4c43d12d132362218b3699130f846444c8b8a2e1512644c44f0819321e1d280dd00412fc60e48bf0990b320c25684ab131209a43424c838d0e1a0c135898884eb235413a868699030a7434d4c7f8c2e0a6c34c4c7d8a2a145c0064c7b81ee020a63cc1cb039a00323c2c5630ac20cc40a7800c8b6b05f4182839100321e142da4c7780aa017405e4bf987c62fe44f24c758872012c636874b07f531ce01c8aea98e3085c0fd4c6f879a123c6274c6d8202124c27d4c6b8c9e082c10780f501092fbe1b78bef06d531a606c805e96d71a6c57582128db706e437142df85be105a0f2c049020607940498b6b0db6004a633c0dd01a20912632c3a30639318e22e805e98c30e541c14c5f819e02ea62ec5ab0a51316e0bf816e98b3034c16c4c5781ae042262ac0d10179314e28c856898a304f40fb44cb89960a3c3464c4f898613e2626c6a50d05236e12a8678860b0c1417f88da811f01ac0474c4b8a32183c6064c498c161a62623c6a30d313116077808483cb094409781e4988702041094c2182aa06bc6104c418206023a61fc4590d56197a61ec49107f130ee35a865c987311f41e38598986f1844272869e8c6f1a7c31b869a986b06b40aa4c33835e0552618c79f0e4906660cc819305712e0e2898b82985f027c20d48dd85f62372616c6a9132130ae13381f6985310f45054c27891a0fea612c25103be05ec15c4c238d4209f236ec16b0491004636e80109843069c2cd4c1f83620ad2144c16b054a0922037c217051201bc0fe4c1d84aa0124248844716c51d46024843d0ea225a260dc22b0cbd30660a98562982f054c2b4471f834e05c2366c3e30825096612c86cd0e3d30560fe897392e60782170c2e106e10b261648508982706940e04b5b850a2d6a1c6c6a713ad03263528696818f0e2c1c683f8818b031c15d80c501860fea063c0c9018e0fea500c5a314011d7e0db875f0c593046268869a981f1aec3434c0d82d6166a605c0f901e60912604c6c11315301e1938a24941310f40248a0914151eb64f687ad142d301621c8c03820625a4600c74b09f52ffe2b1856917fb15f41a04bfb852e1ab434d4a538f26294c3b246d98872282c36c8b4e97f30efc2414bf781e20ab25dacbb505752fd6076810a943b062c50e4bf38b8617040104bf180b607ca5f7c2ef076e0d22465c3290656232a5f6c27304ea008249fc6850d0609cc13a893e93731a14341854101ba26e25f5c79b09461a1c341826904d60e8c0104be9887a27ba5f3c0b109052f9621e80490ea20ff25f1c2e506912f860688246832f090c0c082488227065c089815897bf28ac12381a915652f763b7878c97b703b40834bd9843e2514105802d054202125ebc2a304812f561cb802091b704b446d4b558a322d525e9c21f04152f4627486150d3d2f3e3578ab0979b03bc0414bcb8a3614740064b018c9a2c024d3c4310786269a5e4c3c5134d2f1e379875c978b1b044ac49e9843a27a25e1c18d04ed2f061aa82e50639271e3bd89ae8e431c8425689c692f3174c4bc474780321d1a5dfc57b0cc12e2e0e88b8a811b1d5c3a68419011a0fea5dec5af0c592e7e5cf859a97770b9c5dcc39506392ede5c484128dbb1b743724bb58dae1daa5d9cbab06992ec61f184a3081d1d062328740975f0f3c3ee4bad8a8215142c1831a918f231c0f04bab8ea61cda5d4c5770cc12e9e10e8b648f0f))) (q (ReplayFast.packedGroup 6 0xc7c00e801f0736327c1b0836306aa15f42ad84bb1c02192c6fe8e0719c21a240a082310252050c3f88a131c12382e33588a09c13335c3f44a13915622c42f78a129c0f22ec702c66b1165380626784df193e075424182331c02380e08e86509c030754003868915ce018421e81f71bfa202445b88b3114a21cc3e885a500921b1a573c029004e380415a8ae70dea08a403180a69c030a443618b249bff227443a8439110937ee6fd88849bfb198c33288b49bf7227467b88748ab7327c30c83c8868b37ec29d85170c720754005831b068a0e5464f84810c3208f42ad81289bf7145c0ea8a9a9b33130c449463983aa00a400582a309ca18e428b85830a7615dc328815707c604a418d823d072a120231cc4e51b320a5c0ea80071bf62fe41f1823d046602c423e865106ee0f0408e86390d2d37ee2728d9904f637e664f8df79bea1fba21ecdf7087a1f04220886a887b10e421e87c69bef21e443384470f8537d633287ea9be7199443f4d999be20ddc6cc4df1890208cc344455d9022207c40e881b1502205a1a2c53b0a2e0754005831b072a0e6c24083c9047a0d142ae81289bdf2b7c3b78ded8cca149c4504deb88fa0f8c190831f07360d541e44de984d600826f3c35d07360c6a582c02106f62c126f2c1c90b3616ec55b8d4d993635326f1c1ad0569378607780350115377e00b80aa998b0fbc6624ddd8c961444218842f078632fa6edc2730ba21a12615c1c9185537661f18bf914c2120a6ebc4a307c62dbc34185bf12f2033c06c8bf9090629842094dd58c161a7a6e9cc790ca1374632681f480fb0fb403e84348023040408180109b3714446cd4a1d8a2215e450e4dcf81e6073c1248ab9030205c26e6c489169d311e3048c469b97042416d4dc9855600aa6e3c41115b6017a093c1271565361630a8d849b8b0cf40064c438556310a6e1c29f054200aa6e0c2910485300660083fa9b7f0f1c07c892e9b7b01fc1f684349b7703540834db98c221a7a6dbc51b001936d609b81f49a630544154820a95331854698463d85461a7a12cc6d900d6078c50484910926123c620812f04b107061d286b503820b6416b80d7045200840c1824504822a6407481d7093a02f20e0c3a5030e00840688c670486067c0ea81c10b7205c231cc029004e008405e837f0c72070c2eb818e8c7318f431c818e91d323a423f4db387c62794474c47d016223a26d8c64b0b421cbc5b34daf87e200326d6c9b5136e36ae23285869b53088c00a4963889e258a55ac26915692f6e2878bdb0a0d369e33986711059369622d8585150d368e1548d4e93571a1c4d586829667158c599856482d305a40154d358d2e34d434c4da18c2e1a626cfc24701e202f26cec25f04ba00826cdc5791381366647b8688990b09a454546b78d6e32126cbc2910415365605e802101e209a46c9c1610481364634c869b0356363e1e3802a9ab708f46ad4d8d8bfa362e2ff802a88bb013c22e4c55848e09040788c549b13090412181651b0f02c40104d85866a159a6c1c5b90b39360625284a1004135fe5f686851afb062c0fb45a98b52279a6bdc6991946084a6bcc8b9051621321edc5090a1a0e741ed4919944a24640fe4d7789ae2ac434b82a7126a10b421983ed010507e60c6818b03f134ee2be8d3a9aeb09ac1348233004223ec1bd84809ae70f041f4848512ba11f46b8c0d11a4935be152824103561a7a55cc0f9157135b6326856515ca06bc0a94bb39766106a6b5c1d3000e251410f802d0f3135a621f89ec94271a34509854c99af17a466b8a969acf0a2c3464d6591fe358a51dc4c31475358e6b188bb0cce22426b1c6630cda223a6afc8b70cc622e26acc2751abe16fc34088d50b8e034406d8d590392091c6b0c1f702da04f26accd590fb105be2cf8599035605ba07dc08701f5357e6ac868504ce1f625dec1b9177935762cc859d0a42356e0d4816e9ab309d458f8d57894e12a45f68a9084eb09d43414b7b8d6a2c5250ec31916f614fc2a18adb1439290e3bf86eb087e130c4f64443864e110c603841d948610725cac64d0c9603dc5ca4d55877a0bb41c14d5383aa00326a8c0090109353e30b869e9a4b03bc6924d4d8162091a6a5c9511235352612b81b90571351e30386969a8b03d401f4d43829a00aa6a0c3db0a0d34fe273802a9a7b11946474d3b86ca0da423280149a7311546564d3788a610b2531c30314c534d607c829b09b600aa699c4cf005534c630b802a94cb0e041a0470386062992372c397070904c63728703026134be10b87d69a5b03d41564d2b890a11f406880ba9a53006c25c4d27906e16ac4184d25806a02ea67ec69b19fa1a5a691c7f70fe61edc3fa8d2184360a041274a3f8ae60c0c2228a3e9a3f15bc2b68860891b201c24688029a3b21b440185b58b6a225268dc54b1a3315b43f6448d8ada152a245c48b10d612344434d1782ce09021c9c3b507260f7268ac27b090a11f406883a10971300e2238c029883012410e8c409a27036413e4d118492047c0aa4d0f81ee328a686c2a91a0d342e2748d098c221a5a683c6130d31341621c856d064e0c0c1e78bb313d9340e0d8861c92e725cc4854d0186d60db41cd832099ff0a745384cfd81ea24d2665cc1d0f69328e0d7802a8b6b1f2c60e884883bb07742da43758a3e0dd262ec2191215) (q (ReplayFast.packedGroup 6 0x154016805313ca251c0108e5909ea04fc0c782c517b61acc72642c58d820b1272cc055034606a414d86930d0604fc7264e5784f627d40af802b11fe11f458183c7196a357600f8d5c941b007c0b7415f8362057c6ae458182e616045068e57062633ac6ec4e5782e61604506852f0b06381c659800d07de120c72ac23b0ca1394e0e788ff0ca139464878e3d08f9393e01583bf19670fc46594a1f839a287a506ca0d1c31392633787d89c8310d4216845717992dc6724887485972dc440542c985960b22703c39505ce0c6a506ce070b0205cc14d852f11fe39044838a0c9c9b01540298279031e0082703ce071075392e33788ba9c93219421d88849c8f22d443288b9110a22bc722c3270bca2912712c809174e1f42703c5810a5e05cc703831307c63764328803b0019381e7128e06888721bc433881310a621b43e0844310e1390e420883d1092301c4264e41804e29844fa4e3f8cca2012703c1731c0e23fc23f847d01e2298471dc0290559381e2c0853b0a5e05cc1558a0d07de0fc471e8e0709012836328847f08fa00ec71e45818b0238ec0b98dd9017208ec1f18a0c9c7b0b9c0064e3b8b0238847118dd90d06263c3298bb09c73071c0fa4e37801a00b461a476d864e1db271ac02d001938ce1aa8e2c9c6301fc0064e2f94c211f2716c2e5068138ae45985ef115938a609f818e9c3f1d4c3f2866b10be22a46b4887e9c2b111443c4e0591fe120c675c0b9001916062c08af584f605cc47f8483017208ec506c00d05d619422c0c27b13ea05cc2c08af5141a33ac1594a0d84f627d45064af584f627d4303827b141b00ac287c4e511fe11f2162c2c50a1d160613d817311fe120c71180250b0215f44fc8c5f0d1120ee41d866f0cd620d241dc83b0ce622d24c7c02f1c29160618f832300122832118c35505ca0c7a0b9c1730b0238840158af5046205cc2c08e2100560a947028dd8846305cc2c08e21005606a40d8899307c6002c4c785170a760c642cd81291c3e29840e88dd908fa08c406784bb0d12108c584857f08be113c57f8e2790c622cc4568883116e1f44410844380d6110a211c4230681388607c80f113c9387e1f180071c3e376256fcadf1c4222924c7c98f15eb1484604498f804a16041f1800b000e376405d8e15003a385c18e458182e6002c4c78af50a2e14ec4908e27005602dc07c848114c20dec0b6831b0b3615e42c086209c4f07540d68df182ce04a2669c2a700552bd64c781d502e6002c190827b003e327c57a80f90056264c0b382a51bd633846f88cd29c4322cc2d288b69be3192c344823309052bd664f8df1090202dc01582a51bd5263e0058007131e192c297832104f6007457a847c931f05cc7108583131d30260d881a90b35263e0b98e2106c2002c190827b13ea0074118801f000e00ac05d81b109021664713848307d213d40a08c09055e263c35986069c4f001c05d84811c4b1a4c3418e2395fe20e433988b29c43002c18f831b0a2e14ec00e8395046308c44fac0f901e21202118c0070056264c05d81a90906193c0944173846205cc4fa8361004e0f8c0038bf91c3f38542074e1d95da386e5ab88389c2b033405d49f5846238540b989f51c3520ce2b5883293eb0f8c0138029056e145c70e483396ae209c41d882b106620d44178327148627d270ec1d10ca1386e013823102e6002c003831d003a02ec5fc4e1996ae1f6270ac17307c608c4013800709ca11f45fc83c10176033470a4e1786c2103a70ac3e3081e194c34b4777980e1ddc540491f8ad2048432841738016247c28b853b02e60ddc5d64e13814e02a406980629c2320dc426880711322e9c3e74e0f90e2201c4f787ce9c070fa42164173923e14ec28b82310052009c00580071c1e0adc1598173175a007405d848109be133c1e3859919d6160c2bf8aed1c0505ce0e8853b0a2e00a40058ac10af2053c18d8129003e05ca707c91f0a76145c11880270016001c1668e07817600745d6491f846200a4013800b000e0c8413d831f003a007c1b080bb059a0adc1598481078e35744ac86b50c0f2bb470342cd89ca1202118c1d50c0e0f8c48f86070462002c2c2831d072a0b3464f8bf91c0b08cc3448deb9bfa1fba579caf30fd536663318e048c0f08c400585850afe0c7a166c4e50c0e37aa118c1d504620f8c48f81d504620f8c1a28bf9046602c411e80071b32137c2c3836106c60c5420782cd0041380e4318e0f116d36660ea823107c62fe411980b1047a002c003847d06ee0ef418e802112c60d841b1840f059b380c1664ae79176220c261889a93e7366443d4639912a130c43e455b917222042618898859b00a4013818f03860b1c16682910dea32a402f43458a3a1942118c63903aa002c003827f0ad6156c28b85830a7615dc18d8345002e00741ca84bb09be133c64f8ae715563384344868317ea018c11886530caa02ac094843d028638343f48a130bd21a343d7877b13e6154442f8c8d864e21fa509ca1311092b9e25d8583002e15dc003856b191a2b9c21b8e0d1bfa218c707c8bb110622cc44d88ad1486301a706c881117222ac4588e010bde2912646cdfd10c622dc44188b3115a32343e84afd95fa1f32704c3270fb93806455832710c1284e43288b9116a22bc64687d28ab718e40ea800b04fe0be42b5832104f6) (ReplayFast.packedGroup 6 0x385672f86a10f361a0c34283a113a623ec0c4852f17592bce57987e692db1a6427384e512d92ce60e3821f1c72194408e87988a5710e429548559672215470a88669d0b3a144364e939d26220a757c4910fc93ab645b849111313a1674288ac9d5707dc0f8822700c12936327848317222932608c6ab18213aa61a184329d4f283454e83c5068529064568883116e226c5208862987b22cc44b8c3d10dd3a962178ea387860d0a750c3f102953a7e01a800c9d3b20e44178491105103a6269848101d2142a61cc37f187106ee0dd818e8d4f05a43534c8d819e2932353c59b19461a9a108cca304210d36454885f168232341a64e9b96b6232274cc87d14161f2a0a5c02b0296003273ac69f1cea12024f7c86b100227bc3e3414b8c9e052c1094e9790da219c4358d6910a53a5644b88e5112931663278b0b11fd036606c8c589d2721e424888669d233a040154e8f94c239d4272869c9d133a244094e8d80562c240064e8b829201b44654e89850220fa743c6730f993a1624888949d07198c4394e818b3206ac2cf4e7f90e620244f787d09cfb00943104d278cd2349a73dc0b5001939e66ea851915823124273868f18a6166c0d3802a9cef1a7c23e8e7587822982699c4d31a6539ce29081690b35058e29081630b3d237e218865100fe237a735c47d1cd6120a738c883115a27b44314e6d841600340a5802a9cd703cc4c74e618652105a6efc1510425348e5dd831d074211f2394c4a313a508be24c89d282e7348c400415f82e60e840af872907de0b9c17588c5056e398429d831314aa39ac736801b045e00ac15a8aab0972133c6ef45ef8bde17a42f388a88bdf22ac2f788b0845f068c1174e6f942e20f2730c15f0e5223141f782b705d60b9c0b983ef1cd639b46f58a55155609a415a8e6114e21942736c8fb1bd539ae1f78e031bbd1ca60af81730742399c3948e6b0a5e14ec2bb8bad07c636046f689589cd71ca40b983a102be2f04190831d09460d7c72e82a5054e285650a802a8e5305cc1d0815f0e5214bc29d8bad07c62afa5b0cb6112c537b61528297038608be11786508e5305cc1d08e6702be121c17c856b06420c741f1840b094636042be8adf0e5237ac14b87ef1bda38fc33288db109537b63d187711bd939a633288a08e5307244f081330e5129c60e48a709ccf15fc2c2831c9cc306a40d1818e9b1f121406884b8918b0bac17383ef0b3e3024462823d090a03e46c74e558cca22c2701c2a5120d377e72a84849abb05942cf4a31914e22e451888ba96a721fc261889695970ad415bc0f9056d2afe47a865094e3075409f4a1589ca184455f4a0d89c2380a4f0c1c91419256660481650b36167c1bf86208d2b20742d3881e845f08e4117818e82bf057c70c41ff88da16641e3862082bf07fc0af852f0a7605cc1d08695063239845d648338cd21fba34ac46d0d2a166218cc3ef00120e044ac41ff83fe20ea167c6b513910abe24f8020846303e426f8993005606c42b441ff82be07fc0058009046205cc235852f0d261394328894b03b224fc71141ff846205cc235815f0a5e2b2c24c8319081610140ff8577106603e426f8651068610c410389e1055e08a45a982cf1bbd07fe0b98acb080a102c252815f0632126411880f908d614bc270869309ca197c00b8a710ca207fc07c8bf51ab908c60b9823100120fbc50a460781b603740fb423182e62b2c251860702e62b2c252815f07c614bc15b82310ca229342428a61078200a434b86ad055939964598863110622b460388b69cc706c434b4acb82be14ec297817307422eb2353c1290019160635389c884631da4328415f846205cc2c0846d02be03e456584a31c3a03e44834acb8742274c65a800b159516060b985811cc3128c72fc7ef1caf19a43ec4e21807e0032118c1730462128c7114d5d8ca2357456c803715e93576006808b03962bd6052822a942b0b9c4acc2c509090ade01380f114c21212118c173074209ec11889d3196a0c8c00483ef06c20b14711849d090a03e450a8af509ea00a415982b70d6a256257ac4310ca2081c4f082af0d6a2d4a50ac3ef0016002434984e512961a145f68a148b0309ec4e98009058a11761f78484858b034407880ba82e705cc2c082c508ba14bc6048af50626388472f8e5895eb11742c18e57058a16047038d5c941b326c0fb445d95ea38841628e5708ba393c2c081731772283272fce4f001928365dd8d5c88bb2bd41f182c50b0205cc0d882a50352302422e8a0d0c9a02e41bd8bbb048e0d842078053004209a472ec7ef1cb7198c3f84e59921e003272bc1730b020b1470bc90f198a003257acaf5058935766df8a0c97b716142be8620941b16642ce864b047a120a22ec1b1118a0032162c45d1c421604162852f181205cc1898acb18122834006445d8b020b142978c0902e6117407c8acb960600aa22ec581058a14bc0b98cc50b061172506c3f1159600aa4a3c0f1001a0fc423f445d9c0e283418d42c5858a05cc2c08e571c420f8c1aa8947001200ac5fc83c7131e385c22e494782e6160472b8e2107c6251c5dcc30b0019251e5dd84830176007400d8caf02dd11765dc8d5d06390d561f1847d08fe2eec4c78e16858b05cc2c08e571c420f8c01481b10352068c0af88c517720dec006836106aa0d7c22e840f131e)))) (q (q (ReplayFast.packedGroup 6 0x29c237815f1a3908be61e80a708da08bc17583511a6530f64b680a708da14bc2bb8c3d15e216646f54de1814e11bc0af83131b02347671c88f3836623cc0cb4c3d8aee14bc4b680a708da133c609cebb1bd525b60af8c130d5225b2609c0a70afe0e842c2832316e3128c6f580a70afe0e842c28323094636047338b0f91c6059470e498b8356069c2b4492389ca139c6d0802a86c709a449141b383aa058412440a7814e00241f782e705d60d840d9847c86c31a242418b910ca208d462f41b3814e0b9c17583150366388a187c6ad05b2304c34c41bb878e187a0dac4d3005506ce72380a705ce0fbc24180b11722262c25d82eb062a057c0dd8bf516e21394270802b061e390c56f82eb05ca002417c856b161e0d841b183090afa00843f38ecd02ba149c12582410eea1dbc5eb81c914e21b543c68de100c61fbc0c780a51a3a06d421e81b30c5a179461e4b0f8ad621542c380170c2e36842b486530caa054465487ef1bde1d545878df29c870be42b5830d0aee1b426c3ce43109530e617582e500160c4c1858a55182e161a0ddc0a705ce0fbc24180b11722262c0af8b7109ca1ab40158d871b4230e4005813f0b0e0c240dd4e918616161a5b8c0a705ce2dc273bc8711102207c50487ce9b0f072412d82251b0d391e05382e705d60c540af8ebe9c8b198c3f7430f85d60b94189830b061e00846c9c15d0b0e194411a8a71031e06940d085689b0f09040cf82d6987314ec18881bb9b3a06ec010498b9872262a68bc4e316c1262e05382e705d60c54711898b18731ac43414b7185d62dc24c5c0a705ce0fbc1758b9113162dc618a8dea9317139446bce5900551a9e06c898a86a33a046f5434d9936090218fc25d037705740dd431587de2e4461c8e90838b003412e8a9e8367201c44c888110e22a8c40f86d90f9d048e5b88e46814f235c71c815f0d4e345c0538d8704d239dc6f540a79a2e1a9c46b8e39069a057c25d8b591966120c5c880b1046a08dc7658aab04d21a0c35086530caa1ac435986511d622fd400683450246186410580a709be00ac0e281b2814f09a4010824b0ad6022c18a831f00c60d8c05387f10fbe19ac6c98804862b0be45d8831518d232a40078a4306a219ac3f28865110a22e421f8e4486a322ac457889510fa21741e7843f1c3e1cdc1a84a43915222d442f887f112e17bc52189ae9d971a9c6fb4eb38312050272cc6a91509364e40e887f14121f3268bc6a711ae38e40af86891a2e39446c381d51b25345e5ac8cb3172237ac272800d03aa345c01546a791ae38e472c8eb3121e11f423f88e9124a02dc0c4837f001a14843534eb382be38e47598e0502be38e475988d7149e23cc3284e599c72057c54f8ecb1cb12f6e3108bdb0aee2eea765c15f1c722a7c7658e04847f167c11f86509d9711e447982429d67327c23c8408949f193423c8a4e953f075454f4ead846e167a204c1d50811361e23e847f072a361a74ac81d0516212a73ac0b7049137c61e183c70ad1350e0ea851d1a8637c2475c1610251235e71c83e307e2235c13d8ebd11d637e63f88d798cd61faa475c3e311ae0c7c2c2836306c20c8400f801d1af238e41a6815f05f239d44758c1102820f8c1f8806307d2193c325856b15be00346fc86550d5a1f9c085852701561dd421e87ef0daa199461e48d787c60fc471c85831c0e3af41f183e91af2160c2bf82f90ad63a5434186a10d662154756885f115221fc45a8897168217bc46b4ead8cd61fc274ac3e31af2057c6f583e30b0615fc1f482f90ad63044368c8551bea29043688e649bf31a6c34c84e5161618726bcc5770afa0c7a5d9cd79103d2a8e7568870881305b4124434d9c72057c0e4834d08120e842058d8119362a8c4f04409869a0f8c71c81c9176637e41b084090cb20c740fa8651003e3aca6fcc34d07c6103c02a800d1c720d3467083e31766057c2078e95177637e2762c6650fdd3b0e0e486509d2b015402e8e949d730d140064e9583920c5464d80211b2600325d9c1c91d610d361a689d30b0627521a6c34d06c20c7c2bb8e390392057c75c834d06c20c7c2978a9b19660c6c00e853b19c23b0c23386591d563b140fa8651012a23fc4bf8deb1d2a2ecc0944ec3869a0d8418f853b1c72057c75c8cb3039219642318a76869b38e40af8eb91966338417c856b069a0c8418f801d0b0a3b0c0068c9f1d96092c766cadf0fce149c36987a51d933b243f74ecb8392090408c8eaa9d93199433c8ec78fca12444374e75816e139c73a4ec1816e134c240434d9c72057c75c8cb319c207242b5852f0a7615fc2bb8583175a00747558ec31d8233840e482f91d4e194476288ff1d2a04a41a68bb29d2b08dc0b38e75059a34fa5d9c157023e2c2c12484770d3d0d364bf821f17a6019c0fa8143008221541a688ad116e220c4318bb311350d3642a8df3069a21b4435887110a62ece1e7832717650d361fe87490e9e25043a9873d0836380474a866506993b166598ebc9d8732cc6708c111d833af46f54ebf982237aa6f8cdf100553af664f800c9d77166474086209d7307241ca827b193614ec1208a2b13c202e445e81611c792bbe0148aee9d6f0f8c735840e95e71dc45794eb582a2082a759c11d027929861f18e6b1bb22984013898e945b3a0461c8a2c9d6314bc3284e399c32) (q (ReplayFast.packedGroup 6 0x1a1c341826717da0e8c1cc8edb9cd61b3276cc8d509523b5e47c86868e6b14a418285268dbf1b7c39a4ed582ca1d1a769c89710de21fc2618c4f099631b43468ed1851a2c42767c38100193b361bd88f6957b02c455e8d4c9aaf355c13a4db38e5e36ca765c1f91b013afe0b681289d63034c06a81f297031eec33487d08c8b19145c0859c8b7716ec6a24e1f827a047408c8e1e91d707544754e3383aa091a31dc63b1c662622748c1a90485281623e8a05090139e60ae824094bf128c4f18ad30d06262452f80cf1bb21b32733cd9d05260b62723ca0f1c87075c3284e3d87c6103271cc8fb08da11bc13481651aba19341234e379b3a3622719c0d50a1535161bd8c9e91e7075c4798d450055387e6a6837b0b3d35360e48d4d004138561f480b903ae23cc4be82491be7138c0b5802a962714840ea8b129bdf327c54f837b1b3937a60eb88f29b6736046d94de18392326c6c440c3890e23ec1fd84fb09f205dc0614dc19b122ad46f44d9397da1a223adc51f0eb5338e47d88e8874f0dec1d343af82fe338a170c3af05c1032e06581069b1f01fc197800c9a6701543664cb591f61a2264bc8b1112e2d043154bb7838e15140fa85150a2e38da29cc5390b82325a45fc3e3117d0d6e21a835b085d290e65a8d81176d14de1f1805d148506ce29b81b29a2f367468b4d2991d212043278591048d34766af8663115a208442785e91acd345e0e78dc0996b36044f24c139826218a649c3851965318e17b800c9827214c2488858981b13946a34bc184760df4242496d8a2606244ac896d170d2dc613488fa96a7387c3358b528e8f075c3a34b0f99c204e447d4af3993e05b4094837f0b3606bc3104a439b02104a0afc1c90172057c4874a1587de11fc23e80b106f20082479c0b9121e065c12184851b020abc06e8397097123b61f18d810826318c20648cf919e0032471cc67097114ee2ff8c0c855f126c157452f995a10d2252c37f0bfa1662190c1971b010b561be802a847f007c694415f890a0e5c64d81239456091c0d48170814f029c1d081b302460d44251815f047e0b546ea8e2285ab06cc05383a106a208fc2518e1c847f06cc05383a106a20f8c2bb857d195e2eec0918485063a002c2518d81178215ec11f8a551b26305c13d86151bd509ee1f7802b016e12120d9c12302be0b544768e190366029c1d084a505aa09ec47d8cb51aba37e216ac0a7074206cc252832107de048c0af82d51822345216ac52f0366029c1d084a505aa0c841f78009196a09ec0918d15090a127c29d452f8366029c1d084a506420fbc65a827b0246345424f80211aba37aa252c12302be1294476852e894b129471c82e707de06cc09180a70742057c2978c111b1d14be05383a1024606cc2528e3907de0b9c16a80090a5e1214068853b8176009c75d883a894b14ec29781b30246029c1d0815f094a160c5d68c110d36381c1f786a11b1d1db63278473032d12962bf853b0a5e06cc09180a7074215ac2c18bad1c0e0fbc1728a55090a03440108d5d1bd61274720846b0fe10d7e64d81c91d5506ce091815f094a18dc0d98a430246029c1d081b31782258c252815f0d3e178c31b84a31b020f8c24382f90ad61db41af830b11e602e44718adf1aa6194429181610482092c3f7867915e61e8a471c0b7192628523b6c2f9177632bc242823f15be238c332888310c622b43b688a491c7228442f88a90eda21fa252c123014e2dc425184a507c6238c71c800905ce0bac24280bb004e304a471c0a70946057c6f58d81161e059447141b3814e36041f1812302be0c4c71c81b3017200340ea8eb096e32dc4053434d93c207240bf834c961f36044b6864d0a4233ac0cb496d9aba11d447941b3890a06cc0cb81d71c790d462bb857d06450b562bf85850645067e0c0859e8247029c237846d0742057c17c896d0246133427084df09c60d4468b85830afa32d40158ebb1c32067c1b188fa833f15ac25c80d701ba319c587819f05a9345e1a8812309c6137c270896d014e11bc23683a102be0c8c297857700563aec6f588fb06c620ea1a8c0a708de057c6c08351061634721a8c0a70946048c270846d074237845e08caf06a2345a117cd9d0489048e0538123045e23ec350868504d2060470a88e3187b1f6461cc6730fd510764d7832708391b4642f889711521eb4437422f8246139c272815f182225b4053846f08da0e8417c856b045e12e400d80d701ba1b4465a802b061e3a0472f8b0f8486072476687ef1c7e09543bac66510951b46053815f0246304411784e709ca25b423682f90a5e15dc2c1802b1d0215ac368422f8246139471984e702be30444b680a708de12ec1d0848705f215ac6f0822f0afa39e4657802b0c2e15a40d38e2315be091412587750a4e1f9a3bac7750da61d9c3d286791bdd08be4b681231bc2029c6c0815f08de08bc521ce911c2908be0cb8587061623d2091c96d014e0e8411788fb093a128c6998aef05d6048c191857d03fe37e24e2c6b51389048e053822f094625b42bb84bb0b0615ac24e88fb1a660bac57781ff024611ae3358a42845f25b405383a1187a08bc577846b196a0c8c2be81ff1bd511ae1178aef014e25b42358d811a662c3c0dd8c391c392c3e0538d81161e34ca6f7c89b10c6220c3c988b685ab0b6432a82d49a67) (ReplayFast.packedGroup 6 0xe74324435b95ce39c2166ce5f059a0f8c3cd84a30ca6103c4f2840d019a029c46a8a60859b397c70c86330afe0b3424e835a859b1a846b98b6f0d36296c547868307de16fc4bc8f071a06033c166435b8c66160c2bf8e1906b6397c3508b6f049628142c081b30d3609fc52d848711f61a040c48b21191615146818f0d11fe19341e08d4b186a0854111863b0fa921064158867108221e231dc7df189a20bc31d8878989b1f6431d884190822e9c3e1463b8ea23a1a319ce5f1c321a8467a8633093a27ec626818d0c7603a413b80c9019e162a4a1c9611022085c0368b630e46012c4a18e1191963cac2a54af5907a21044b0c327079e2582319ccf51cbe3864350869b04fe18cc2c38af51c221f5423287d91df61f6a796c8790ea21f1a77dc7df0fca2e9c3da4e119cbe38643198af50d423844786869b14b606c415680f11df6162e3508a5b0d06162c2404efb9cbe3864350865f042a33d43198af51c22296c77d869b03620ab40708f0d04fe178c2b58487095223ec548817704961f543f687e90fb61f7c3f387e50fae1f84036872308722d8c0258f2d128704b4550894319e53cb621c88cb1a363cae52287790982257c17e4e7b9cf6192c2cf4e119c32397c52d86a10c66161c34d82ab164a24d400a86ef1a060f041dd826d094e3ca4162848507de1ca4708865906cd38463ec8e5f1c32296c2f186a119ea18cc2c38b250dde1a6c68183c104da129c7948efb087a15ac70887e89e5327e47914e118fbe121c162848518d6050c2a6877912be1f541fd80491d0d2c56708887095eb18cc2c38e191cbe1a8434d8a5b138a275c5ae8b15053a340c1e083bb04da23ec340818715ea1964114801506ce3c9e4e983ef01752bd632f82dd08ca0422319ccf51cbe386452d86a10d3606c42c285cf0bf61ae448e80170c66129c254894b055a34b407580f11e46018c792865915e93c9632f80a308cd3c8e00483f11e0e121267ace5f1c321a844d58d5714b61a6c68183c104da2edc6d681f91e1a087c660426d8d421a6c3418a9304d92ede25388fb17da0ed60c5868481ab033c06a8a6709020ed4285407f80fe30d2502cb6f1ae62fb2296c1b3043e14b41f883ef001a071c09b8cf51b6a2edc02b897881d327ec24e8b5d12d6249c1cf80e914093c86405886510ea214444e87d306060f3c024810308012c962328b249e3f1acc24e89fb0d062fb41cc839f01d23be24d0c86510ea2f7444e426d93ea28120fcc9ab138a1ad41128b5d04da268447d8dad031607e478f81f09bb721bc43f8b6d112d26ae3588ddb11f626aa296c21f0a5a292278fc03100c11cae3958c708ddf1a6c34b8d0d05561bba1adc3e906b53c763d188da9e370fa423f847d195a390278cc8b70bd222ea73ec0271cf93bde77b87d09e2f0e942f04f158bd21fc2784cf090fc12a0654087dc9e1b1a6c34b8e3b1a0539b61128a508a6317bc2f288b48a5b14c42968bb697a7071c32880bb05ea252c6a5897e970b0f8c24c845908191dde437885310d61ddc433493d839633d229cc5130366087c0e38a490a720fc41f78f010a890d6e78686530d3635c434b835b1a1624ba39cc30310c91cde334882882fb226c4418439116e218c1818327079e341452089610982131439c87370ede250449e8527135e05f45c24079838e087c4a5897f17a639b408b80791981270e35689c29e2713c410f8dad07e20fbc7898cc0933f0c0c0f981f1008204ac4cf4f1398d63c4608b800c9e1b0fa4786842e89e3087c27881c71672194461a851f1c693c3e335885e9e1b10b46568d4a9e1722a433288ac9e131dec4d787dc9dbf0f8c2518a8e9ae31a5c6b8869a9ae7174c25386828d3b3a4c34e4d719ae6340a6a5c47d1ae212120b1c8fb08e2171c0b14723836e052415c854d12821c8a60ac3fb0e1f012c76f406d80da011460a452b99e614ac387870905fe1df446c87531a953c1e1e083849e0b25e43448545031209da352c89702061f32064c6a5093a03247498f0507e227ec34d8c5f1e0e340a782c0c9093a1a947824f0787821202782c47d0782340c34d4e3b804e38ea05dc02700120df405d84849e070a044854ec7902e204c3f98b4f0f71318e1e283c118c53a4e01380250c393a163578c809cf712140b18e7a958f18445634d73878a35ca551caa318263a4c7428c071d8d3c0609b800c9dff0dfc3974efb9df61a6a77ec69b036237224edc37f13b53bee0d883e906b624d46b9802a8d9b03ac07a80a886ab0d543664ef9803a0e945024ef790e6220c4b488089deb0a9c0068de987e237a2252c513094936ce1cb8484931f303401546cd93ca263c3664d8386fe36ca351c1a91b0611b456945fb8d4617ea4fbcab70949216e4fb885a864311bc1904ef3847e057a763cec71165023e423889310f6206404787c89de3213c44d88211106023c3e849f7913e27b443d46338d2e18cc4fb4eef87d213847728c0d0c6e1824015835b89c203d4078835b0909023e081808e86b70d6c2974eed854a3bae589800c8bf717ec34b43158a3e0e0418a45978c9602e42cb87468a6f006c29b4ee98cf23b9e3348e9c9dcb138434b469d853a139c34e475b87de1d6a771c8830cd220aa770c4e7128d01de03b800c9ab71a4c6ad848483271df43c885ed0a9a064c3164edf808a0c1276ec4a307c6))) (q (q (ReplayFast.packedGroup 6 0x1b560158d0d0f991a8e126843d1cee1a8c10b821d0f711a8e36a86a30f911b561268a090506205a351c56d0f8e00ac74487b90322191452284170bd61d543ae876f12be1c745478f3c8c8b15b4195832912361c5438b876f12be1c9c5478e9a8adf226c4278883116e0a0c3e840c38fb22d5c72b80c304da1fba061c0c91cae1f7c0618c5d0fc212ec72b87df09ca139c354856f0fce1aa463784870e0a1f722b7c883005622944318609060615bc21d86990eaa068c0d48e230ede286c32240c38d52139c27284bb1446030c0158609188e1a8c7a040c3887a1aa412687110daa119c32f82150186216c3e487550e1627a2061cc6101861c243a9843a8e2321e401587c3188e09fc4c646d58d52161432e821506961f9c061c24d087a188c63087090e221d4c36a8767082e0cac63784871e5a13240614c6f95a630e2630c24d13d21ed2511c89b109e1f44015824d131a1824511426d8d6215fc136865a98bb16142328a8698b32ddc39a4c41873e0f7261ecd0d00552d46025849307f52a3e26485af0d962d4402583fa8b5f16bc0978528843310e410c40bf800e02fa4ecc3e9151d01fe003807e8d0303e434041c183822aaa118c33d046114c631185308e43375c4ec42598c163b9428c8c4913361a5c27582588d771aec3904bdf8c161aac34b84d10a32136c34c80f904b3264c2b4802b0352168460483991aa9079610e81e48433086412c4a53844a1f5221fc43f14a52af655e802088d71a2c23548f3817223ca4c6c21d13191cae10b872a97b719dc77449ef887a27ba05fcd95017d1eb622287ac86e710e41b9407f83a601fa0c9c56d03252da61e08bda82470724091491f8a3a247a340c0251b9d070634081c096cb007c6bf4b5b892631d2598c43918dd2c1e0e48bde919f23fc467434d803e0d32530c40b14c108c628d8230928f03e44a34af587de3a8251dc447188128de0058d6c93ff110451d443b887627b24ebc6131dd9272626e8e848a63152429849619c9e243a18cc3191989254607c8e028d5f1abc69a49438a3a27fa454c521160d227e2668d368713128c71e42e187120b82420c64b18b1108e1e18422901f072c6da4235846a3232213c42718e51cfe1738c608e47063464346e7879613e22a7c5bf16d10dce025849316c50b8e26280ff09f5066612686e10d961cfc362832905c61c9c5ad83730efe153c2a581990bd623221b9c6eb0dce105c260837285c70ca43ab877b05c625441b9428d851a17d434644a58b6e129238dc5130b7e14fc79b85408e27227c4368895115622a4161885c8dfb192c1f78936886b10bc69c84348ddf10f444087cf0ab62cc22fdce991035164e433883f0f823c0c409458b8732176a297c2270cfe23ec0e3866103e207cc0998095186914ae10f81c7151e19440f98a0f00c1117622a842f1b1e10b2166c875059a22e21ecc84510960b0c41e427788ae1982074cf211171035624e8f1f13f61a0c0c680e91512035413b40c981923862166c8a7110a22bc44e896110c90b0e2d28bdc84db1ac45b785c91e861a0c28a88fb0312061453c8de70c9106063248ac307b1032672f82cd0d4219742fd80c91aae089410f8f0c8193397c35081810dde397c350869b14b606041558935059a19746d48b17146e196c2fd852f04fe0324681846707760da417c826d16de092c38986a10cba08543ef86fd0fa909b652d83c104da12a479341819cbe0b34350865b0bf614bc21b865d042a296c34d81b104fe178c1618b7b0c220ab407080f10b16121c25384a911f6127418c83dd152223540bb824b030239ec2c989b908ba11943f687d50fbe27443f4871b0a561f8238dc84715ea2112295c7e712861f9222ec43708ce2c5422e871310521fd4295880c88bb2c54389845d0e362d94407471b8a5620043db800f0fed14ae38d806d16c61f2c3e387bd0f92012c2b687231c2204b4295445d88ba204a389c8410ff911764358867107e1fec3e082c597361c4c62e42c39cbe0b34350865b0bf614bc32e869b14b603247868d031d2627244e2822913ae0b0c1dd83c11df20054233868706d23ca4162845d0e5117ee72f85fb18793d0e6b985c913713d06339884a96cb204c3f9881716ca1ee2552caa510cd35c663e86508a5f1a5c6b8869b1a16184c2974f3f8d2e1a6c60686090a5d32663ee85710fd92f961cc853e940704dc64c49738d5a197238dc049043225ca37ecbe50f69032e28580cb09010a1628985b70a7e1504048ce071741003e21c810300d6086c78187150e36257c37e86eb14fa024420d82f9001e280a141c24d0872040c024821d174e27a45b1828505061c24388870b0ea61d9c39283ab058223240dc8b509e7b01bc4644f3b950e1aa458b84669e73144c6fa40118372004279bce0718b73a0462d859e9e6b089c3a04f338a262922798ce3b0d3d3cbe28a853e9d131ef414087b8849f3a24409883f0f82086c4358867107e204c3e0824f1e571c4c7814d3787d2114c2178d370d5633f2781c21b1e0505f645688b70ada115c232817c9e0f30743dd4efb8cd21eea297c3e908aa00ac07880f50a5e121267ac89b0cc62272626c4650cc12c8641e85a910952a3e0e383f107de31ac7888a76819b00bc0668060922b24540f949e5983a1f4a31dc88315ce213c60287d08c671c144314581874a) (ReplayFast.packedGroup 6 0x1c340f240018fbe08b418287270eca1e0c3c787ed0fd21a84008800100961f72000c56d07ee0f2c1e6843909ee124c3f585e50c5a29140dc832900321ba43a1870706e21624089854d0ef21dbc0db815900021cd2025c56d07ee10e417185af164a34bc025825104a61f5c588875f03261c621fbc62b0bca1faa025c56d144206e40db804b0fd500462b684390d420fdc00845af88720b8c2b686ff0e9e1b4c0c985af0e02040c36a84fe8e0315b43e6804b8bca012c31546ff8ada25a43e685e50c5a18ac0dc81b700950fde25d87030bc6296a182c7710e9a1bec38687ed0fd210e45a886a114b215b41818529060a121c1fb868704961f7418181e50f6a07845928d2e860b2ddc18246d582060b8c27d8b110976094c65d869a8b571a0c5b8868485c3000c0fc82e11012198c405863b1c7d0b8600182e10fde198c36a42e18b561fba025c3cb0bca15b421c88c916221bfc380804b16b62d4436382e10e9216244a0811311c91ee601582a7108116ae00181f90b5639a431dc7091242210401582898f72075c05c82888b57000c3ef81f90fd21fb42d5863b0f461f9433284910cf2236c125884b0e12248454f8949005605ac3a387b892930094273883b1de918ee3f287e109221d343b8843916a22ddc31d4841804a139c05b8de90812003441dc38104f51ee6309816b13ae147c1c085a08e13139461b837f0c2224c447f850f090a08fc78b823d0b39132e204800c851b10e42b68a4506561d943c787af16620a3426586ed177a1b8236accf5115e21d46ff8851114e22e424882550b5615b433c87a30ee21d345188c1515ad18ee2d5856d0e690aee11f8f16800707e4001806d8d62320c25384a911ee262434240038f720aec0368029004e1ee40fc8841117622b443988a51b320dfc2fe89311aca000c243896109060034058851f13ed000e573884f113622ec44186230c76000c410406d8f720aec0fc87b900da2bbc27a80f301ee03e42f984bb0c46396c44188bb113622b4439884f114a20846cc80030812121c6b28b9107020034322c1d71572065c689803e8be7073c688821280db1ee403682bb9012198c40541fd9626216a036c7b903f2210444188bb113622b4439884f114a2b9c6cc806d1042073c31d8833090e243c0068dc3162620ec204406d96b610e4311828b042e000c243848f121e3314006810f0a4205b406387270f5e0a3434685e30be622a42cd801b016234a4125806d05761b5407f87091849031e10b87170eae01bc63881fd1d16105a001c217051610e438286450eca1ebc27c82e3051a1a342f986ed0e8a0f44063874911b21b54001891a8c8b1d3438b875716ee01bc63884170292191242dc833001918ee573889b110618ec38282230ea2218a420c7b91cb520ee05b8d8a9067147c5b9470f90ea37fc44e849116c61d343868dfb03bf1c3c0ef47c3804a02dc23f8485072e2b3c11f84b9048e036c47987c3070a002c0b847c3870205b400647b983f21dce72c86a9181a34fc3548e5919a61a6a39ece8310e91c763ec87d50192134438e849d0d6609d441d471d8192134439e46318a262e920fcc0c30e3a1dcc3ec863103f219a470d463183f2032427284e70c6107e616781f88ee7386406487f509ca139c3568cff00561a64309867310091c763ec80c30fbe2d5c38e80c9106612ec35087730faa28146ab81c7043e36b466089d9176e194459c8687141e29ca3b9c7e10fca1f545028dad0fb610e43eb87b51416027c78147518b0a313239ec6691c951c7641989ab0fa91c46154812c8dab23643a9806f18e2105c322c147119515be45385bf1169030e3ec80c9018613445ab42838d4600aa137c647130e1902061c7e90192030c70c86ad09ce139414184bb0fbe15bc4158837105e00ac14d86990c2609bc1148e23059e294441884651a0a209a137c6ad05361a6430981db1c4609bc5ae81088adf0a0c27284e70fbe1ab425d86450ade00ac14d86990c2619cc43f456f84521b54167856e8dab1f9411486ad087219a467f897314a21a642b584650bc6291419388628d470a6c68346458d5a139c27281db0c622d74586802b04df27145bd82cf0d5a0a6c34c81a505b225ac137872302820e64420848313f2317a318c6ad005633fc34c86131c4515be61d8dab14a10a0e35c856f10720a0c576456f85062d5a1a7c7d31416208a141c4e509ce0a06015829b025b1aa4304869881871f645ab80c901861f7c72b84bb09ca139c141812d0fc106662f282c2825b1f6c234812d0332088c67d885505021a8458b856b069e0c9c52285e312921a621a7c02b1a1a19cc42f4281868e215445b802b10c639c415485710eb22e2c711873d0a2629045ce82f90eb600320ccc7ef0d422cd442a8c990fda1f741938a450bc6179434c87eb0b7e0ab42898c08825b04b472f86a1025f2c942c38b16802310ec3ab87650eb21cf43c88327079e1eb4243848f0d060d3c27e85a3002218c2096c7ed1a5e1f5c3f28b5b08720934140806d00561f9c0c8856d0ce619140968a07082d04b62b7824d03c2077c387812d025e06622b7c5ad09921dcc39a42838192395c27384e501861f7c25d856f0d421a8c5b7824b0fc21f6c35186a10fda1ed410e8751090e19cc34185bf0506225a351c7e10fb61a8435187ed0ce61b541418c3d112d)) (q (ReplayFast.packedGroup 6 0x1e8c46d86270c4a16cc2d882b909f21b2c07340e38bca07e42f180e3100a1fcc289811281c717ac2f685e5092210e42f181010e9a1d5c67b8c1d16ee0be407180ff0832144c25d863d103903fe08087570bd617b42f180e30832106c25d84c5064e18f44658811021e160c5a240e384aa297407f82e301c61d8c3b5879f0dae0af446d41018bd617b43b287a305c6236c31285b30b6213fc08086e28227073c1518b9d03f901a63ef81f9000200140258f1500d2198c40588b90afe051408987a30e9a33dc17c835b1bd5044e24888db0b46044c6fe4145892210e40ac87a30f4e1d343ab876719ee30745bb83b305c60be43e9835b037222d419385f114ba106a034c1f90002001402585e31e3222ec2bf8e2b0a2616dc5cf404b8bc609b40c98069117217bc28985bf009501a60c9826d0bc614942f285e90a6215bc289804b809616642cd8e0702ca05b448140058fbe00040fc800500d2213c33188510eea04562898071124213943088eff06fe1a5c04cc9310b4223fc6ad4071851230dc0db4069908a10e41368193109a214433584c31096012c41e8571166d012e2df85130326160c2a7853f061a0c5c4b688f71969001600287e48047065c0b840058faa07e40008069032600143d1878f0eca1f7c128834b0046012c2b587ef19320a146fa404b842e10e404c825509220dcc1718b63166e26bc260877912be1c2c1808cf300960772011c34b004615ac64c8f3b0fad008e19384390fde124446d82e3166e26bc60e84c10ef21dfc4af86eb16a20c0467b8b7707f6106c02582fb00e2077437b86f90d961b240118179028a0452128c1f9000201a40c980050fbe09443d187ef0922236c33285a30fba1fac2c1811284a3000403487df03f2026460e82e10f6902660c987ee80d300143d7800103f201a440584c30cc619ac34680931012201413f87f30a2616fc0e78b9d1b8220cc6a2800c80d300043ef8069013239720acc8bb1046124446d81cf0cca168c45a89ad1aca327c1bf847b1b86102204cc34b04da326414787f080d31f7c00287af0f46000403480990026024c24888db10ca19942d18583116a044e28982be8133026472289e5117502660dc8663013101a600287af0fbe00040fc811300d2024c3f8406988721d9439380690fe20b843da84c304a101a617080e50f1e10e43b2872716b61ed410e810302b2301427e8b8f00d2121c1e586db0c5a280416042bf84aa150429f82f9025633dc4b28cf2822709b445c855b0cd61a3408988b080970f3c025428f8872130c59b40c7839e082a04cc82119f6218a049c4c31acd012e36d862e802722ec5738d66800b1f6c3ea87e50132031c2b887df000a1d5c38b86fb0e9a000429284390fe2130c20b832b0652012c17087b500920874081896917d2024c24780128373219467d8822818f1f943bd87df000a00044d7852503721ed417084390ef62a8406387f083731d5c21c874d0ef61bec024821d020625a45f48093091e0afc009843b01cb130c3f840c789860a2c063401380261b7c18340058faa07e400081930fde026400087df000a1f92008c5a30b4e06e444b400584aa188c386874d183a33dc17c80050ad632643da8cfb0fae33cc0958f390a85001621c874d09222ddc67b8c1d03f21dec00882bf0f6a00141a5832701ca15441478143044633a2002c525000a2a84170c7dd19f61f5a15fc3290a950a3e3bd89af102102660008099051e201c405826d0cc62022147c099051e1f7c00082e100020afc3ef42e186e21f9215fc2bf113209b444d42bf8eae1c5c21c82bf08721d5c3a68525060a09b43e78e0f0ab60b844b4430588721d5c3a68ae71dee39fc170cd6905be123c2ba83070e661e0204cc28f0fbe00040fc81930fde02643b9889881331d341468c1d19ee0be417087ed0ad60262170c7730f9d03963ab84170982106c072874d16ee1dec48b8552851f1f543f287df060a1d5c38b800108720a3c1b882bf85c21d5c38b82be86e31d3433b8cf705f237f46af835b8afe18c2147c7df060a000414787ef04da1fb2182c1f9051a07e400081930ef61f7c182837106b61f921b8c8b718ba26bc431435b8e9a33dc17c87ed0afe026654386a9181a19741ad864b0c9a145428b800d017202621adc5430a7e2d1439685cd124207540588248860b07e400081930e1a1f7c21e83050f8e226c12a89e8860b064c37d8ccb116e1f4472c86a90092087451d8c0d1de2019c01582a3016e17ca170c26d1172156c6b4841710c20cac1948cfb0096207a15fc8bb15ce0d6c20b8cfb06560ca40258820851f307433187d2851b1dcc403425389ce0a9c34d4251843a040c27e862905820afc1288253051e3b420f2c3cd092a13e451488da8373144c1448ac70f7106de420802a83271a845b78d7311ed00462d883cd092a18ac4d188da8007248401584e70d3500063ea87e70fb61f843f487e500061f7c00081f90fe2130c2f48b5b1a0a0a343bd8a9702861d5c5b680670e2e15b421c84c30bd22914194832b009600443eb87b5039e088c1074159887228ec5e384188007000c3f6411384fe2ecc0e78ab51b8220cc47d85c506f63514702404b8516085c48d400180021f9a00cc5e5079e301c2b8878a80031f5417081f90d4216ac76c85a3000611a43ed87e500021f82008c74d0df6) (ReplayFast.packedGroup 6 0x44c507852305e2038405b80b11d560ebc09e8ca1003e062c13f8ce10d0a121c3ef8b1902f20ad43f2802907ba05f40724195898603fa0bec7df1632324432b86550fd20db464c846b059905e6002807303f200040e48113141e099c07080b11d561f7c09e818b19c2121c342812b0c96087c61a8b390a56019c020852f0ad62c640bc855b07f61d243a786d302fa229c45a85a50a5105f63a9866b1bb505e620c875512be0fea0afc4170a5238042b6857310b9044e0fc8001039205f40fc800104ce01cc00281c901c202c4755813d031633842398ec281cb1e6402080e507f61d243d587f101ff17bc34640e18392048c123801f00360ebc1af407383f2000408980990ee601ca04cc1c90a4205b40af8de50bfa00ac05b82470b76326a039c00103f2072404c885b01fe2bbc08981f90002072400289ab0132192c278885b0c4601cc6c680ff097602e415a802b12c2065c12183b9090e1c8c0df86430e7a161472d819480e703fc25d80b90c9607240708073157203e45ca843d1936293c02083871966121c39e817913620fec19387490ea617ea07fc0b90c96165c07f8484832b22b431988a48027198c009417982f226c41fd83b10e92257c3a98763069e17ec2fa86ed0e8a0f4462787e482fb0fc4328417987f61d243d587530026198c1a74073809a01cc01f415f8bfe05ac6f24013909e004c4104113822600040fc80050c761a846ab4113800a07e400081c90226192c28f8521028e33d4361800d0e7a02e421c8f131b5a1fbc0af849102f205f42cb8a2b15de2ae415a417d8172072464d81ed06f600fc57d848482f3192c6e88c9d00820dec1fd84850e9212ec3d587531a3a0d3a0afc3af027a06243a3414784ce051c76a800c828f23ec67085c51579044e00281f90002072404c816d02261b0c0a381291e26055c0d681af0bb105660be88a4828f07e400080050132044c3618cf502da04ac0998f131c3e35342d18f17073224c45788481016e307c54f824b03d619742b587ef028e198c33c849110e9051e3d187710cc614a4453411382da001c0e482671942091c05888d51d56256470f409983f2026400040ff86f6326a071c5e11e2e24a204cc1c90ca220cc6d7400583f2038c3b9800480d7139c77a40118b9623c2002c0e303f2000404c8113000a01ac32585150a2e05640ca858310aa051c63e80ff18fa145c32581c91ba207c4020804d0496098c0bc815f0976389c34a819b002222620cdc49107f61d243a787530f2230a457e415982b21f7a0cac5170a2a192c0fc8001013231f40ca80ff844e03fc00f823f1966243c1df8384832b145c28a864b03f207246e881f1193a1984026826308ce057c18b8af90a8e0e7c647415980d6145c325800503f200040718113013231f43f28439027207e40e480b902be048c25d84e703de00fc033808908323cd43ac87570efa1d947328aa309f219945a0406b800a07e400080e3022602640e4865107e223fc09b81450b0606cc42a8c8b0b46051c0ca8215044e01e475587e500d605644564079803a01e2035c4910496326c0bc8679070e1e8c3d287a70f521d5c3bd87910ece1b5c6c38afd0aba0b8c081806b008e0eac160841b0db638020cac1370392203c0f88041049605e63f28f0b02b212444f5867882b322dc4318019116505162a0854307460d7c03cc01b0bb900160fc800101c6044c0e4821f054633a44bf80050a2a145c63e8e3501720d3438f8248800b00040fc80e3054625fc033821f19d2050c0028113013229545ce8e5307de276403c8a0319f613942b5863d0bc605120a3c86d10e21ddc43941459e1615343bf86eb1c12106a089c099022903fe0e4815f01722bec09181ed007d038e07181f9000202646f540e796ea1972071c1f9000202640e4851301c6039c2bf84a506b616dc29d8541026e04e407f8de11936008446282b5157200341f8805111e503fe1bd831107423812073c00103f2072407380fe8203144c2e0837b1d023aec51681ff06ea121405c8ebc81ff23fc4d640e78a26072409b816d15e6170c2e08d4c81c7144c10f8f33173a20cc4ec80e30afe280c00640e38d8614e44da409983922814133819300960264071867b094e12a447d8b0f1d5632741f880b90e8e19544c1815d1596151a071c26719c225e42e985d5016235344c18b0702ce0ad407c802714cd026602582670392087c2968a0303e22c3c4bc80b1160d012e28985bf161e15140538540808b11d4122400180021f82002c85519f610f2000c7e90fca07e400080050096011442780990ee6045442685e510950266331885080d33964153898e808b07e400080050096178c3ef80690d161fbc022828d04aa038c07380990982131436787890cca17da073c195033a066c395409984aa124421c821716c61a2c073870d0e2e33cc0378665013207743b140e78d161d9417186650131038e07184e509ce00ac72c82891ca9038e496863d103d026627c83ad192a17da022c1f90bc614942f280e3008a2014289828912120a2434f8697054e00ac77f837f013101162f585ed092210e42f18255042e0dcc073874d0e2e1d5c21c806f19ee0954248821716c601141b986f10e6203fc25d869f04fe31c40a382fd0b66352461888da81ff124421c87ad05be0c1c1c881e481cf09542f687270eca))))) (q (q (q (ReplayFast.packedGroup 6 0xaf46b78adf04961f9c3f48d1b0ef21e7c76440058002023427080c917f600143548eef1e7e196a03bc2970d350016000808d09c203241f4800501fa039409d81930e12391c03b81590392096c3288083044a257421a800d078a121408e8a9d046603340fb41598002023427080c901ca03f40c98f1b000a1c2411681b702662b7c24387ef033238fc21b845702b216d443641598fca1f7c1368c1d164101de0028001011a138406480fd03261c2409980e5036e0fa47238adf027615ac1428a0d02b201dc0cc8cad0672089c571848504663a9a142c4570ca6020c77283c512b9066627083e9141a10bc192833900ce3a9c13f821903323c2a10cc86f0cca21ca0ccc1991c7e08645318cb112550866430883d10be085c48c4199913622dc43181991165064e000808d09c2032407e813b01ca3c6c002802b054a0a2454e8adf0266178c0d5871318ce347c25c8397050a0c942a5877b0f1e086464b8665059a21ca09dc02712260a9c4208e9281cb000404684e1019203f400283e9039e295407287ef0276064c3848df483271384151869b0c7a328c65f8ce90cae283209dc0270f8503f627086a114b6040434d82530546340c49a83c105090016000808d09c203241f48193057a0b7478d823f05be03f4170800481fb000404684e10192064c78d823f05be0b5c0b8813b18fa03f4567874685c30fa44d68c37047625f203bc4e107d228340ac842f067201da16fc19309c20a941448de905ae31f409d42dd87d20af40c984e1054629546f482db8a2a003209dc3e9057a19440e4813b0a8206cc48142d7874a1772167c8b91342229a166c8a5116e2f7443142c1874a14fa117c027004a02dc006827b02e20e5c117409b8d6a026a04ac07b044602545a142bf8cd2209215ec51719d90ae67488246851f0e74146c6490c7e06940df422585ea0bc414240fd8a2e089463e40e587d2072432880fd043e01fc660811d001a145459c83af019a0392142c3e91c82121213bc1d5172d09b63df87cd0b521f22130c26110a6111c3df4261888a112c3e0415987d210b42178cad02b1097e1b6836b07360f7212dc22704ed09464a2899312fd02360468e18845b32643f4422580020fa47798f1a8433226c0ffc665112d07f60b8824483f3036c03241ef890a1b9423f41ed912e1a945a084fc836f06dc40941eb88fa0f2425383de83cb1fc42f7819b0f5e1dec68d87e883bb0dac1758d008383225c402885f0d4a1f345a0844506060124200408d811a37e20dccd190fd106de40e88191036205c40f81991021067642683d9108d066e07f866b1d29065610b87d4830f1e4438c417d86c21a241bc88f682f314fc344831111ed05665e68484822b062c0a0408d9cb60232074c0e9114d04260c6827c81c70634071408d800202343f740fd839e2de41118b4309be370a046c08d0202193447080b901fa25f41238df30b2d023608083e9011a1942080ced90b5503f633f88f706f632ca04ac993041d02360ea81d7001a0e0404688d50cf62f9a046c3151c7228ca039c0451ab9000600087e0802303341d78246800300440fc87730022000435c8e5c8023004400081f9012a023435682970d361a7434c84e51946187408a81a501ce1f7c3f286ad052e1a6c25d8f0b045a03f411487e714a601cc24881010cca1b643e641018cca2072039c82100e61f4207ec4390d5a0a5c34c85e312e6294416b82db0ad6097c0848b3702b21194332885e81cf0a5c356809b838233e2046c0951bd61f943ef800103f21ad467c89c511f6061c04a87f10d6a33e424380e7038209fc11484c30872065404d87af011a1ed2073c4390d6a33e4243826105ae0b7413f80fd0137130c4ca8194812b004400081f916f618ec0008b7b1cb901ce61487550eba1c2c3798218802300040088ce70002004411281f90392096c0f986f5027201cc3568e6d052e0c3c04d80e680e7000416781f900221bd409b8139044a072412d81f31bd6096c0e480951b12008445e82950526036c015837f120100460fc80730ee6000403982cf03f200446f540e18452119a008c57f0a2612941ad85b70a761504142872d00220c346ce87470056003414a8dee80e71f7c3f28001059e040403986ad03f20a5c34d84bb0fde124433280e0822b088467440e18872201445886d10b0603844ad87cd0db22072080c001059e07e408a8072812b025447f810080e7396c03940e184521d0204ac5c11a8901ce00082cf0fdd00164a4802a80031f8400281f90ee6000400289ab00e637aa002c073000a07e4000809501c237da0afc6790fdd04ce73488a481c3072413386a10d0a1a1c54988fb176e060c3a38eaa812b01cc6f580e103f200040e48267022602543f84113800e12a447d81331d55025600280e1000207e413380950fca130c03987df08721f9c0058007039233842d18a931d5604ac09981191a9a162c65083a3073e09fc4fa82b5032a00a43d783490ee21d5c0af85290ad634f41b2409581c200040fc826700e6186400281c9043e2b8c0f881f313b204cc08c811711f635346508247128a33841cc827f1b8611dc0338095073e1f7c33083c9163215ac192841b0eb21d5c3be87af022622bc45c8a251169044e2f780ff13e6346c31c40e180e603846f540e583de091a070c073000a07e400081c904ce) (q (ReplayFast.packedGroup 6 0x36cc4e5411583aa000476181350056350c08a8c4a810b021472e41359d861f0a099c04b132624d42b140858002055c0008005010a07541a28df901f707546ba816302da1a244778246810b039447e80e50ca2295411d847f090a12a4042800d05da04d40d881ad0ad10216042800c81cb0fc47214005800200142bd806d1bd203ec1f48bcb137a030c0a280e481f700140368de9000215ec5e580fb0c06158419d800d162637aa086c85502660fec1fe8303182503ee0368de9000215ec08686bf028a07544ee802b016e090c4ad865d04520b4c07d41458d7e01b46f480010af6051400683ef032608fc117804b00560cc40de860504dd04360368de9000215ec072800b03aa2774084802b0bf202dc0cb82430492046408f85650682043400e80dd14cd043613e8cd1038a089c043c087021907163a88a7681cb01b46f480010af6051400683ef03260394176827b090a18140588563097206841d2839d0c85064e23e847f016e012c176800c828b37a41128ab7001a02c447f897081cb01b411f80010af615942b0800d0c0a328c1f78171016e3b0c56782448143225c45880a1114100160008005013637a40c980e5028a07141608dea855f026c6f5425d867623320e2c029047e15dc02281c505ae150429f8117074205c447141c58c1a2c4c597833b0019064e5e58000828b001404d8deb01ca0004002809b028a0aec1124145813608942e08bf31c6e02c4633864f0b221212072c005000207ac0a2819301ca00140f58dea82b32b9c44188210fa2282440440e582b200140f5890f000203940bc88fc82b30014487800108fa11fc05b81c50056056447a8eb882b305640f58a1505da09740cc82410aee29c42eb831e838b00144878cc5038a23a20f5c6b519f1030e0ea8344800b0004002864d0a36147400680b91bd2243c0cb88fa800b030c0008029004e00142be89c10c1a37e2002c0c3000a000415782c11bd600040148027094e23ec191876d0ca207540eb88f518c60cec16a81ea85832b0403982ba8327064c6f542af8002030c6fc8193921e18346628eea818700140618193057637ac000822581ca312c01541998aca15840d7861e8327030c6fc8de900020394662800d02f32c4c307802a8187000406181578a32051425389cb17950516000890f1795030e06180731bf104d630f8c168213158c0a6811f1cea00aa061c0c31bf1032e2b48e8d023e39d2039c4a711ee23ec25488d502ca01ca049c87b114e206426180928187030c3278dc10b8a0dec3448ead0901030e3288ce3124a171c3444093929e024a050ca3f10bd021646a8a32809715946518560800b00042888577000a0fa466782bd0ca2075c0068dc5146d001600085770a2200143618de90cba02140138029008a03240258b35044a27040a781170c1a0514115404b800215dc32e895708ce012c1138b17159e32aa042c0010aee0014361865d1bd214440488b35010a08ac0e4865107de030c6f080a1062e0b02061c5770a223c040a240a19bc20c5c2e089df074d02166f485770a2202143c2802501ca187a048c0010aee19744ab851108ce089c58b809100160fbc5a286510622030a048c5110682024449b4005800215dc2888005004e00a402280c901960cd46cd83bb014234ec4878317044a23dc55340cb80521444050804a81930f041de85608143129c47d88f70eda2954655404b921e11f41f78f110df901162b183c50ac9001600085770a220014050804b008902862bb8511014223ec09d876d061a2afa050c069016225e429f80a10d11011608085bf0a9e032433f872d008a167a064c5bf170e14fc050c31711ed001600085770a220324050804b0009032600085770a22129c47d876d14aa194409d80c3863638b451b40a18a22243c03480b112f2150429f81791c5a0246788856480d31204533839517c900162df854f012214fa000c0c3000213440648c11054e1aac34b893517f6001403484610cb6197c2c1858512420f5430885070a1a175c24f80a7020e02841b340698002030c26880c90ee6000406184d10192001403486ab0d2e178c608889f1242184456f8df5033101a600080c309a2032460886ab019601a408440cb8186000426880c918220a9c1528bfb0d561a5c09a802b07820eec065826d0936127c15783f1032504d6113893a8213000406184d10192001460882a717f61aac34b815708c6248430883c10776032c157826d0c9e0fbc47f847313aa04d40b08c8b0212091a136c485017208ec6b8415789a2304415182a50d561a5c32d81b302ae24841dd8507055e09b432588ff026a23aa136c3c1057a121405c8c7d18c5030e00080c3099a03f406440c3800209b4061428585721d1c6a9426d9cba000435981011bf1042603c8108844b0894467425b83ae2692112c30d001906de35e86470a02196a0ccc88310e622b4452870310c5057643a88851046202c50487d282b3243c0b3815d142a0032042cde902b2021457a40c381861c720c9c13906bd056615e82db14a904ee2a1818b0a7d03f60028e5c81cb039405b8de909950396012802710750016359849d13f616ac67c826b11ee0e7c493850b0a0e3b042318106800300041f4808d09c203240028455141a10bc1928333065e33f435086a9027600ac1528289153a37a42f1800d03aa) (ReplayFast.packedGroup 6 0x1d407c80b70122102400080130136134c04985770afa19440eb800d0702027c5c88559047e3c5c2cc4093800a004c03a8a5501f202dc048840911a6000404989ad03ae00341018a368127001403a84e3002603e404d84d3004e12ec04980e5064a0d041768b91090e038a072c00500ea295407c80b701221024000802519e1027e1c082f7013e2e42049c00500ea138c00980f9016e024420480010136134c07b84bb012600340eb803f1c6e01041bd8b91090e274c1ce8d3b064a03943318875110a37fc4d840e590e6220c07d89b081c73914442889d117210fc432409f87420c8a049c0910702001403a8001002603e45c880b7004a0cc42b282f70742367468b8caa8123004c002807501f20aba03ac005000201d404883ef07e20fa4049800d038a13d2049c47707d20fbc3278001099e059c47f4091802601d45bd80050002024c04f85770122038c0e2802a81c70004002801300ea2dec049809f0aee02440158b7b0aee02440748df0813f01cc025819909e9024e0008b7b099e024c2bb80910055024e267813302f2133c0e081b480eb004c00280011bd6026c0f58291052611bc01581bb03260f0c60b4013800a0004009857b00da01cc03a89dd005602dc07c84091bd501d60008005002615ec039806d097623fc76180930bf22d5403a8563064a2c140a180b101c6134c27182c1001a0e041988b910b3221542438acf0b462ae40e7809f110a214440588bb082e2ab446d409f8cc6027c427828b1041038e09981c10055024e000801311fe3b0c03680050126009426980b70582003407182ed172208fc56781711815038e00080050026024c01286810af633c2049c57b00e604cc049800d0056032e0a2825a812715ec03980090056024c30281a1036d01ce1e183c70ac1004e0028001026a0394009800b03aa0d1454d847702ce009407c84090c3e04245fe80ca8027039447e80010026039409a800509762954071802509a6138c05b80f9001a01cc30f8225182e15dc2be832502fa1fc2039c073130908960098a55026a038c00080250c3e30620bec8550cd621fc0508bab082d0286050886e81c7000400280e50ca2038c006802b046a13d46e28231131605f41b1824511f6089447b417d80020394237847902fa0bdc1d18350846b1acc24e89fb11ee08d4112c3790905038e006809300961acc24e82ed13f608d42414013826a001400080130c9e0fbc1f4847701c6059c01280f90492102408f861f17fd059e0158167049204cc0d8857d06822c22071c8ff0027000406180011d8604d400280130aee038c6f58091005602dc160800d07022e4415d8599014e15643ad4199867a2afa071c001002615dc09a80051bd606d4048cc4b0c1e05ac2d084790702038c1424013826a001400082250d86004c32881d7001a024c271809106620c343ad8198812713d46e2804a8027089409a8005000237ac00984f5009604cc70a8dc4802737ac1128ec3000a02dc07c82c1001a0e045c882bb159e166412185e3039e0004361865b086e0e045c8848709c612ec39e82cb064a0cc43f0841701261d543ab895f0f5e0fe40098738859728dc00042c181ee03e4322429589ea2d7c025422f91ea008e0118248844b000409a800509a604cc0da81c11bd5080e1728b448383183c0b585a104b63b3a0d0c1a50342158a0a2c1a70356158a09ac005000200a46f881350ca2295467241358052009c32788ff08ee053c66340fd822a0032074ca5502a501d60b285bd0b35001607e800100ea01b4002864b0a3a14645e580b9121e0454242823f00520ddc074411581720514487400580ea01b40028dea81f704d44394099959e299c042c01d1599001604281d500ea01b4000857b000a09fc04c85f916aa05b445481c50ac60c942cd80b10266370c0a185a30b6e091c14a811504960fa407d8875113a214440588231176229c0ca84910e1e3c7207dc73d01f6198c09ac89b0872220a07dc663013f220c57388211012213c20b809f18e1024e42380931125021600080750af623fc042860301921584242833b19d5021603a806d000a00042bd8133052a0a8405b8135090a075c00682ed146d01d60008085005203ec325851b0a3a146400680b9121e12141cb807502af08fc074c4b902e203743a34075810a03ec32580010a3a146c00680b9090a0ef41e083930a22243c4e98397090e14643268029004e001447d88f702ee1d1c5598aab0b560ad46de82030afa155c32a88551ad6083c03a80e910aa055c3ef81c114da0b2a0e0c19d0fce19ac0e042038ace0824101803f0cc234ec02084370fe2055e4e887df07f61d3c3698f0f02ae228c18185270fd616943f6415792be1d8c3a487ab033a19ac76988b081f702140ab80fb000237ac0e2c37f0c1a24c207dc15703aa194407d81eb08e6064a07dc00502ae00040ea865101f62a6c00380850052009c15a814f008a15ac2bb857d002e21540e28225016208f41198473021604a434386890ca619542d1818b041e31ac2ed814100ce02ac1cf8041045e178c1e483250fbe0b0443288a706061b1a160c8a310aa0b042f3899f10c10b060508bab1bb508be16788550fbe1f9c335899f10bd08960c98480838b0f041de89428327075425388fb11ee058e0b0824682af001404288ff01ca19445e0800c828b))) (q (ReplayFast.packedGroup 6 0x2e142688e2e80b3016434c82a500cf1e6c71140598bc606c40d5869b09c2019c22f805917d60e2202cc45f00f20164027865f013a010410a8b27136e196c1f180c90ca2035459a8adf0bae1fbc053840d090e128423783dd06ce0c9457c800b03b2091412587e70cf21e8c386877b03c2123206ac3e3068e161c0d9840d08da2cb400681d51cbd032665e8c7d0bae161c05388ed06ce007c1ee40798cb60f8c5d8841101b204d2033c1ab004a06c42f183e300ce035407286510192116c03c865b0cbe175c0538dc703d21042064c3e301ca194401285e3036206ac03380d50192073c72f40e786262d1432c8dc68193035434d84e10191039601285e30362328c0d5806701aa1a6c270864d16d632f41f1801518fa175c064845b04be029c1b38091081903561f184a31dba1a1c5f58c690825032625d80c880cf1a6c27084bb00be096c0338ad9173a1e6c115865f08b60322033ca0f00f2193402f879b0d36138425d822d019235ec033802d01b210dc06a88ad10c6107444140d5845a03544558861083a220206cc3e30cb606cc20840d5845a1f843f480d90b4e107406a885881b3212c42f81ed138e1d9206ac9f10fb9032671387ed0fd21fac11687e51e121e3c540405f8d5a017c06480cb89ca2662064c6ad00be31fc06a405f81ce1ab402f84e517f61a5c3088e2280bf017c07380bb0d5a00ac14d86a31b22096c71140798b06254a02fc0bb0d5a0f8c02f84e517f601e202fc10900be039c06c80c901762c6c356802b05361a6c34c801509c2069465e80cb001a145c072845b04be1a9c08640cb80be1ab405d80c9021200ac14d869b09c2036407383e30a2a032c07240e78d5a039c138410991c2017a06cc49908b2134460882c9187d035605d802a80bf02ec35683e30ca2035400381d500be00ac27280798d2e0f04695405f8d5a02ec06a810907c619440ea879b0236072c00380c916360a6c608869b0d3213840d2805f021a196c22d80e50a82150c03c8e8f080a293202fc0d900bd0426351802b09ca342206ac3e30ca202ec35680d5007604240ab84e517f21a5c2508f2282af0f8c35680bb01aa194401d810903ae1e6c0188ad90012032458d802b03de0a6c27084d10d320694086865b08b603945a284051bb104361f1810d036604d62eb80a6821b104c2088c5714710426351802b01f713944bd40d581760f8c06a84e5001a0df45fd8d2a81ab02ec58d86ad01f60a0c06a40fb81761ab44e182990442138434c8aeb042103561f18651019202ec58d86ad00560a6c0068c110d361a6427081a501960d1c06a897503b2039c0728313168903963f68adf0fca1fa43f587dd00321f8206ac3e30b0e2cb40d9846d0826103406c86591b95032e58d830b08b639b46e340c981761ab4606828081771ab42738c80813f18344ed40998682012a04bc6b30cb5022e35980d4810b0324176804a80e7121423e80d1017501b6000800500da009c27382a7016e094c5fd869f1baa304435086a90bc637a4039800b0a3a07541a2824304920fa404c8119023e099466880870196089c1a081f50aca01042b5857704322b7c086874f0f223b1464b4073816e0a9c2738025004e01ac01183ef039211fc04c823f03f901b6002806d0d5239644c7406d800a000407280730116073c151809f010a002405c809704b6090c2728d9100561a846988289043e01b204fc2a30a3a053c54c8ce90ac6195434c4085800a039404582a3039e0004042809f09ca00ac69886551b410216072808b000a000404284e50056185c006815101d3146c2b140e5800a0004356829717f6368448340e3801600ac1a086171611022e002808b0002139401582a505123684070c6a11bed032e11387868147185c006833115c9022e03980050002024c04b808b013e00ac30a81c514b637da050ceb10215027e000857700e6025c5e58073012e0004002809300560014000861511fe003412e8a5b1a29025e00080050126001c1f880b9121e00ac242861506fe0ddc52d815681270a946a7408b8002021428e80050056185402280c90d3e270408b808b0dfa09b2045c073010a00ac000851d000a18542b089c1064a1a7c022811f022e296c0e280c903aa022c0498481048e121c1258adf0fde19e43d1873b0cca0282049c0b104663aaa045c0850056000428e80050c2a158419f808b008a270400b811f14b603244cc81d500e6024c04f80b11552025c08586570145027e2408acf048d025e0588aa902160292049c46714690216002800117960212048c39d07b9021600680750266353c01540758c2a0cec2b04073800a304400084d10d562664490406d810a2b3c64940138a22192c19b845503ba10c433080970029001600080050a3237e2002c0050976000400980750af601b435f894d00e6134c27180910c9e256c32e8ab90452092c0ae8663013d02460028073000201d42bd80f9016e009452a80910bf2102460c40918002004c03a8073004a001426984e3016e03e452a809119da024a04fc15910e5024e012822e81231afc2bd800b02a61594198899101c21972039c001000a01d42bd80730122277401540918026000403a857b0d7e0014039804b012213d419e8133052a032c006409180e606d430281bd139e2abc2818e6680eb001403a80b701f2024420488ff000a) (q (ReplayFast.packedGroup 6 0x29e32a80a717d6175a044cdb7009501ae25084a3195e175c053804a809f01640018bbb0076195c32c84050196094c6598e2d1796012a001c07300b2017c001804f00cf1aa42bd860100b62a1a027c04f0712000c711404f80062e1401d807300b2017c22f86570cb21e6c56f806700b6178c027405b81961a5c34c84e7055a06b40448132809f2bfc06a400380b2000c3548c0d0c02094c035400387c601640618b85007601cc02f80e10126000c1c4840d08222b7c24380e500b6013c0ba81530caa1fbc3ed8e5502a2178c074800c81cb0f8c07080030822017c01d807300b208ac76180551795000e02c80930076195c00140e187c601645c2803b00e603841c4840d08220104072805b01ce254449140e788de121c56f84e709ca12ec01d821500b219543498321005619340a282450496057c3d187a70e1a1d9c0f0880102f2201a072c3e3081a11bc6c0841100be08ac0f4826305722422070c4e709ca016432b806b0c2e2422035ca83005500fe0e489e104c605fc123403b80b20f8c01f806b0a2215dc5d483130ca210146ec803b001a04840228e2d0ac901ae01f805900d60384072865d0f3604d2070c3e3007e2eec02c806b01ce10140618e510a1e38b407040e78cbe1984350813481c30f8c02c80c31776101465989090c2e0a9400689230ca62b9206ac84f113620844418863114a20e43e883cf0ae63c0c0c3862a810b1854798406b8d522ca2033c8b701aa213201fc03f01c2019a029c8250cd2213a01fc05907c6030c01f85110aee3b0c5a2403f80d6139427388d701ce01ac0ab805907c6030c61f803f1d861e746db403f80e62bec27384e500b2017c1f1808503ae02e4015803f0572185c15280530d32065c611408587c60164061813f086e139c25d805f12120a946d0800d0d42194c28d8085028a06840ae8b93082505762eb8adf090e36040c7824b0fde19e43d3876702ce213444c8a190f9d055e1f1865f081a1a4c19081d70392371a044c5670a36108a035c05900d6021e300892c80d7039c0ab83e300b230fc0ae83e300b2030c039805f00d605d43508089010d039e61f807300be0f8c22f80e715b6139c00b8bf51951021e35085d7003604fc0438db71bd9021e049869f0c2a021c015417580b2024c001c0cb000502261f1800903ae02e477a8089121e101c01f4087816e021a0abc0e700b20f8c5df815702bb3b0c3ce8bca82af0f8c2088041081a121c1c4805f15be01cc3f787db15c238fc080c2550201039e61f807300b2017c1f1845f00b62efc1c4840d15be005c24380e70d9a1a7c2f187ef1caa1f6c0a8c1b50f1a1e7c46d8e3e81cf034c654407380b20f8c0de80730a32182c4828b9d14aa00341c08b010e5e34343888d810d42125c76d407387c601640de81510446087c0398511173a039c006407382a201641f181571776057403984e509ce38b40ba84a11d6e00ac32b81b282eb32bc4848617171901ce5dd810b1a46146c039894b0ca21a6c10086550ac905765dd83e300b206f452a851b195e12847024157843e088c02c815702ba195c06581b31a7e069402c415d87c601640de813f071210342088dc709422e240e9802d02ba1394273802b0552377a0aec00900be0f8c0f78f23005224b40ba81c30bae39320abc21f0446016415181cf02ae195c0658253036d055e1f18389081a371c1908de882a30f8c02c81bd02a214442bb8a4b02ad05461f1805902ba05f40de8151177629840c984051bb211f45c8850f188a0704716865d00961a4c5954193977e19845d8813482a30f8c02c815d02fa064c0cc84e509ce070432e86930d1e00ac0a88b7d1d69070627384e50ca606de01581b3855236820ccc3e300b206f402f8da30366197435086a90bae070c0cc85370f3a2f4c006419984f206dc035419380b20f8c33084110332064c27284e715d609446e3415d80b2117c5d4815c837b07441a241b782ea38a20dac9d10c562ebc3f241b380b2194c0d2c0cb1dfa1a5a0ccc05907c6198456d84110326371c0e38bd31d71064e0e98b9d005a155c107417d854629540e7851d041a34c4622802282bb01641f1845f164e2efc33086a10bae029c206815d1c4505e63fe87930ff1059e3f287e10f261f720aec05907c60a8c52a81cf0642155434f415997c6097a0abcb9d021b2b745a2406b87c6290a02cc0590d4201ac3f7410b85ca348a080c8c711b501ae08080590d420f8c0358df481f70f8c272861106fe360c242851f19d501ae13b80fb05120f8c035802b0a3e13943088d8281a7042c06980d7081d03ee013894880d70a24035800d005602e407d41099a4e032202dc45f07c6329c02d82271d96117c11388bf014e1982080c05901cb1a8472f40d58f9e207c44c8881106e3cac69040719072213c44d88210fa22024162888280b3016406a810100e203644a8869681b3184449040d58f36397a064c66911b61fd203ccbbb0a66168202cc05f07c60164013802909ca303434d8697126a178c1dd83c116c211f42428d81093201e4136823b046608f43288edf0bae070c0c7811d027e148c6d680150192116c57440c99e162b7c3f7822d0fc21f740ff809d93e222c400c87ec80f301642728edf1cbd016602c80790c3a34fc34b407980b2000c52f8e2280b301e402c8a5f150a388a03cc3e30932) (ReplayFast.packedGroup 6 0x198410a82f90d2e1ab413f800f00b63cd405387ef1d5e029c21e83f90e92236477186691702242c406405b808a000c000857700be182c036806b1baa14642b1808902a6045c4e682f9023e166c5f98ce5120a36c423886970d5a0ab40758bf7028609fc007827901be01043f7805b1dce0ffc3ef405b8e9223643348066808b01ac001800100be182c34b86ad0a323754043800f00da022402d8bf71a5a01141f4847f085e01e43298562808b000c036808900d6000402f8dd50c161a5c356800f010e016c1568bf7063209fc28c80450afa158c0a1807913ea11fc770837b0c9e0fc408f81170b36168c2f0801b031a3aac03687db0fde3b9c3f780690f460322034c71700d101e611f82bb16ce166a02dc5191baa0264155837f15823be404f4045801e000c035800100be182c34b86ad00da375418c827f0a32021c04480751a5a0ab41a080eb18a615843298655182e339400b80a9000e045c0538a770fde1f6c3f2849100b500ee00180010a2215dc01d804500ea24dc5ce8f1080eb000c036800101961ab404240698fae06540fd4067901a31c43fa40638c0e3aaa02fc00f000601b4711400f8006000403586a114b61a6c4cc860b00ea03c402f80b5001d017e2bb851116de35cc03487231371003e03a800f000600040358a5b0c161a844cc869b148e01e432783ef07e2003402f8487094e019c39483dd1a76018a033c8fb04e6044a031c003000201ac52d860b0d421a6c03a82ab148e178c05d807907e20fbc006800f0fbe01b405580c3033a005c42a810f0c9603ac07a827f00ce23ec254817700c63c9410a822b014a19642b281430fce1f843eb896f0e2a1c5c4af8727099229f406286e105fe0c0c3628b770ff101e603586a10d3601d4078800f0006000452d860b0bc6291c03682b7090a0e4c69d8079187202aa03cca6910dd01d6001800100d61a844cc80890055003e001800100d6296c30586a113321a6c2af89330ab202d4078865b00ea0fbc1a08353001e01e447d8068801f000c036832500d60e34350869b0002296c3058933016a0aac2ac865b086e03c403a899907de0d0459180b906b2291c3ec80c30fae003c243805f8d061a1c02f89f4801f3a1c339887f001e212a061c673112d02e6433882910262a946178592816b0fa407a80f100ea2572055c82f106a20dc41882c3104d028e4af870b03be0fe204ccdc91ba902260358003000201b46a78617035224b452d869701320fa40518519011230242d085770ca60aec1cc85e1085e11fc00d8d24813301ac01280030002185c0368d4f035a026401480a301122ff462940a38006000430b806b00da296c71140998012146c2b483ef05da34aa035c90909c2026458e80b5000612ec27084e509ce064405182890c26000428c80ab025a312435686a1013219a44178837104a20ac74e80b9064a105c3aa875712be1e7c3b286e700d502e641b8b2f009620c42be882706062cfc3c940b58146000c00080ab18921a843f740ab8006000428c861309ce139427081ad035204cc62985a10afa2992035c82f106e20e474e8c6d19ee0b8c27c806b162202ac2d98bda8157124463682e30dda095c37040a79052093c43940a38fd6000c03686730fb1026600187de80cf1a1c0338682812722544358859087621e2044c0250052375428c813280b3002402c802a80eb01d424240318062003203cc5790a2204ea03ac3bd05da07ba039c2a51cf101c66c98bed1af901ae1c7838b09f1019e5498bc280bf06342c54059816a07ba027c055007d00ee28d807480070164001803b09c2113201dc00308b601642be865b0d421aac1f18a1d0f2e369402f803b009e146430589050ac2158c198833504020484006803115b200dc208840f06ae121c3d08dd504fe264c07580a500e20afc02dc7e502121ea436b817304aa2b4477d404f8006016422d857d0cb61a84711803b8006116c02c857d0cb61aac6d283e3018600ec027809300b618546c2863d02a5016e1f1811517720f8c20684a1001a0f741988364809f00ec1f180590186000c22d857d0cb6139427386930056028c0eb80b906423764206400380b2017c1f18003113e1384227893912c60cfc19e8cfd0d42013c02d85190c1624146ea8c79006e00341588207026639cc06980830aee19541aa85a3002e02ac24380410fde1f6c3eb819502021f5202dcd4b070a07bc00e8d24809f01642708963067a0cfc1f180c3007603f2001c05900be0f8c03980030a32182c01d805b09ca139c027802b1c5a262c59780790b35016e30585191baa021418c834118a6247c0d68c16809f000c01d805907c62414305851909ca139c3d080e3082639ac0188ece807701641f1890504ee0a240eb80fb001a242441d400380e6016402f83e30076000c28885770ca2013c02d831300ce021471680990aca0094672406789ca139c04c405b87c604ec2a18d8103ce046c209803103b1013e1f180590a2219442bb80c31d86075c086400380e6016402f804f00ce000c01d807300b20f8c053805b0216348c28d8a370ca1016e01d8003014e013c5dd807300b2017c27284e71c5a01ac75b86570056185c02d404f80b2013c6168003177600ec02c83e3014e02240498d230a3601d413d40898076000c05383e300b2030c5dd84e509ce38b40358cb30111)))) (q (q (ReplayFast.packedGroup 6 0x6435a804d0392099c0088063011e01843368842811f006402b81c904ce0f9c02a8a1f03e604e432b8a8b081d018613381c9009a0064008800700c207c40f98139019a00cc4d6812280c3099c0e4804d00ae1acc35a86a10032001425e801100c6087c0304063913a224442887d3115e11042888063147a21d4019848903e628bc10f88228023015c35986a1000a12f400c86b5009a0724133810b007e004444e88910fa6040c220806310ea122451784fb10461d9410f874d1229018e22083e700aa07cc10f86571046103c2438a2e800b0064004800700ae1a8400283e30262243c6598d33028e2d6201fc019000e07241338983005e0d346284011897a00fc0084061811e19b4443403f8012001c0e483e700aa287c0f98c51043e195c00f818b02fe00fc20780c50166121c15a8029070616743f2866b0f9a20742208a2e80231f940e4866d0f8a27fc40a821f0021006602681c904ce00640318061002307c400881f280b712f421e87e5011e208c43a889100b61f4a047c08f0cda2052047c9ff0191018602b806302160064036806119c2168c35886a10d6a1acc02681c904ce076c10a821f1922195432b809d03ee3aac02080cd003a030400d8a93048e0ae451580e90b1a05b40a9827f0ca2158c00683eb05d22fbc3f889d1011e1f2c43e881b13fe2252047c4bd011e1a3433685e91119023e21e87af0f621dc43a686fb0eae1e4404786ef01263a5c66b84c90bd2027a04ec1c904ce062c1d7813d1942091c062810d00160474078801d15260ad42d080290705018e0308ce10b7e006403680570d42017e05d87f080bb22bc336888880330184670805704ce00644bc85d300ba017c61586570a7a105200cc06300c2338402b86b10392099c00c80db01ce027407f80210bb601746b040ff80ae01341d1839f07120054088865506dd027602b8ce10b461ac435086b3009a03fc2ed83a319120e2420684bd0c960f94088865513a22ccc50987e90bde1f843ee809d0fc903fe46a85c500ba336a073c1c904ce069c08f8ab318a2017446a40db80ae072413386570211006602b810b00c6018467085a30d621a8435a86b3009a07241338ca1048e09fc07880db03e6017c63b85c507320e8c1f1847d19120e2425d8aef09ea10dc329845b056a06ec1e18ae3001a2f64572814301ce227445c88b5115e221400c886481cf17bc07f8b530f5e1d843bd811501ce382a08ac7cb115622544d4885c81cf347c2a640db8392091c078821f1922195432b80c5056a378c0148c4101b6192c1f283e107c6158c6528c7718ca105206dc40d081e0e8c45e406380c2338402b86b10d421ad4359804d0392099c00f801b0b8e060c2ea805f1942091c0868015043e195432b80b7179a0f8c1c482b50ca232bc0148bcb02b2097c3f38939064a12ec0f2406180ae1ac435086b50d6601340e482670cf604c462a8061151612c4257816502fe058400a81f103ee039c006821f0caa195c20181170a8e19440138ab905e2146c1ee896306ce1f9c3f487eb0fca02ec45c888510ca169400c406180c604640bf800d00c2036c08a81f30a2a1954661853e80c30034030802103e631441d086551e5d015e1338687024e015c001813189460012093c2670d0a1a1c1d281010392001c08a8a9100422c1c0178b64822b006c06d8c5080af099c3428687074a04040e48c5503062a2c010806301b60464628404d8392099c1138bf103e207cc0368057009a04340bf8021022a1a141d28686822f072405e82b9056a28aa086c1c904ce043208ac6a10fe2099c1138bf1019701b4065411389121f7a088c1c904ce07c40f9879d075e0174086cd9f1941042e35a87da82130ebc0f841018392099c342868712aa25e42ea80d10c0e04dc09140fd8206112c27f403b89ae00ea053c5bf0a262e8a044c0a7011103ee46a868881eb12244b340a791f2029a061c0c307f1012e21580f70095028611381c7144e2d0c07580a081d3193464d89e1117a091c15c858f024d039e1d081f70c0e102c25940e58a0e1434071c0d7020d038639180dd0a3e15141d082e7033e008206fc6671085035600d84b4819719b43f140c98cda1f12062c247048203c460f40c390c60c0c45240bb8cd619b444540b983aa058a05ac44f07c2269c49c40ab87c210446e3802d001224e47518430815316b466640a78d0e171c25540a580f6384a04fc5290c5a04440bd81308133122c447889b091221ca045c26110b211243e340898d0a1a0c13484aa810f12241fc408581ee01e2035c30900560cb4035407989de000c27a4075874a12ca035c3d306d101a61dd83c70a19019e1f283e70019017e0e481f3193a01744df405b891228ba029c5130b7e1c6c02983c50ab218846568e8080a7144c2cc859b05da32b4703854502321cb46e283ed1ba5003e2898bf30a8a04e409b8bd502dd000e007800300da13440008bdf0116388a022c2a30d3500ee7318ab0801f000c0358089000201b4007805f1baa182c28c827f06321a5c3568045165e00ec04c8d2d00b60fa46e9842f08ae014c03387370cd220bc78387f480cf21cc44d8e25107100ee0018001066a00ea02dc0030002017c305806b0d2e1ab4007806d00a6011400180010aee017c3058b2f00da01ac6ea831900ea0d0428c85630112054c08b89cd06a6) (q (ReplayFast.packedGroup 6 0x3e6fc80018042144c2df80310aee003c0008037018a1a8435a86530d66027402988c307d60fb40558e0717061cb4049859b0706188400e8397004a06c405e84091e0902ae1f588c30b7e029c64f8cef13aa2a245c3409d8b7e144c65680a717921662029c42d086203dc27684f3077e166201bc00f0062144c010800501ce1a8432a865300a624f446189ad149210b421881cd18f5003e01885770b7e008422783e10e4226b43508037191202ac56d8005001d00de2bb8513062602d401b800d03a20494041859f0b3600945b440318b7e153c0648103089e0f8433089ad03ce046c01888f517620272081c5130b7e14fc2a7871b1c0e00145d040c98a2616fc29f854f06260b9c38d8005019101266e68049043a223442b83fd0bca0f3c2b882f90a8614fc09585a30c561e3c38681e280bf21243e58889115621b444a885d00be12243a5804681ff1f344458dcd1009017e3e58889112a37344014059905a20a43dd8dcd0fe9004628c8c490c16295c07c807900222c0c1e18942804303fc2e7802100be1adc02c84bb0c6e2474153810280bf017c07f41098d0a2a24074405f80be016425d8101936600f202cc0590b9e03fe02f80d78fc6018633687f080b3017c03080590fc619d43ec40618fbe00842c287dd01fe1f9c35880611906121c01085850d6e215418183f90e921d4c06b89ed0fc1035e5bf802080c3017c010857b0b0a03fc35887df0fba1f9c3f487e10e0a121c569803c80bf00842bd86b114be000202cc6b100c2278a010c6b100b2320c72486b100b2008464185b90fe2000c01e40598042174435880590c6a017c34c865d058e068c0df408d8d3203e434b405980b21ac432e80ff004216e42e885df00be173c080808d18ba035c081c02b00f2182449640d78ba216e44c480d701a223ec39181030456267401e4103853a0b62046c6b100be040401085d101fe16e42ef8723131209bc304802b11f61ac4046869b054e00f2046c0f9011a00f2080cac5123902360688c67048604940b8405f804216e42e888fb00bd016601085d111f616e4002803d9b4e20d433a888a804300f435886830d0a037432e865b020200845f6896b11ee061432486410a0a0604232845b06b203a4001808d0c0a159402c81030ca223fc4fe822a8207080409081d880b3001c5ce8152807b1ac4341868501ba192c32d810100422fb40c286490c822b0c282818108b632e41ac80e9000602345aa803d0c0a2f2c5ca805882031ac432e801f0b020e74168828c81ff1ac42bf85c901fe1974341868501ba0614168828f004103fe2e4857f0d62192432d86830d0a14142c080dd030200841ae818914f1012e22a857d066e23441e3804a81fb1ab466e40f187b6007406b8d408177040c10d80ba80eb1a1c03a8684819b342c6868a6e818b031406640e98d062cec34240e7820216fc13a8955127e0374007409f89b6027a071c3f3057903861e3807881b724d421940cd8a2616fc4aa868301ba00840c480e1175903262898ba0818b171434189270742029a05dcbb5008d027e26e802a813b144c29f854118b61cb404bc73f0782166a00dc0270035024e325859b0782167a047c60d159101f632583eb07d201c62cd85a107320e0a031c29f0db9018647b86b1095e320a014c02700520aca02ecb4f12be1d8c6018e6e80b71c543aa8e611235015e3b7895f18b101564cd892100a3266c34d8da114f5013e40387b710021fdc3fc8047879e03f2021c449184e0fe4180804700862372026c16d1c65012e218804b0859010601581531be100fe6e28569132603e4535403d8c0a180c015403381c6141a017c66f0cea21440018842805b00ac26d8d088033114c04b40119c761a641e3869a800b099c0e480570d661ad435086b10032001c00480110a9200bc01f800507ce015403181f318a2087c64886550cae007c208804f063a02cc0ac801b80520ad2002c02f007e015c08580110a92001400c80070d421ad4359804d0392099c03880cd006600b415c801b0ca200f402082b5004e2ae403e842f08aa32fa020c04d00ae1acc00c8005002200bc0388033000e033400d854909e100f62a4806109e2016a017c0110a92001400c800700ae1ac435086b50d6601340e48267011e0054020802f057228ac00d8b870b7e144c4d6800702aa0024019803903e6251432a8657056a14fc013815913a900be002808f0082015c359804d087a1a840088549097a099c0e4801500321ac435a80af005e00f44bc81f319c2087c32a8657090e12cc1ce83a106de26b43f88443045a066c70687af0f661d5c3b38b4d0125010602682670392005404780050032001c02b86b307da19444d6801b015e00d4017897903e630ac67086550cae14d4259839d06de377200dc1c904ce091c091801b01390046002801900ae1a840e4801107da1944020851100b9010600881c900320fb43288005000e015c35086b3009a099c085806300e201040668051048e027409188d50a3233843e588af10da225444484870206111c25f8c00813b007c0c184b319c101c60028019000e015c35981c904ce314400f801b096601c2031c03f00320fb400280570d421ad435981c904ce015450f844f05622ce41d782b5048e00a401a8cb6802300443f04061910a19b443b401180ae1acc3508005097a) (ReplayFast.packedGroup 6 0x23dc05f80b880fb1a145498074802f33ec00b807d006102263b48e311869007e00f80d4810706e43f3404787c6011a02acc9f072e0152040c5a1077e01c203fc1cf1b2d01f61f0845f08a2289c07680d280f70e0447a407980d232145a540699dae1a0a02ac00b0a420152031c8ff19d6120c766804680bf358c0368e1c80b3144c2a785bf0e5a14fc04b859e806b1c8401a40558b36167c1e0838280a71a8432d40518522026a027c1cf10660f8c52a8b991c2e33ac01e848317f200ac4a38a4e80970efc2d040498d660222023c047057211fc4868482808f02dc48840438d2e1a641528a7e805b3864004c0030fc600bc33a802d0fb1001e00480ef000d002674f80ef001100c622b803080671a8434c4031806200ca014c003005101063b488de807f230c22e403d839e018a01dc60b14210036057800c807302cc006403780720032004c0090179001e00380bc805b1aac01b82a7054a00b201bc6ab0d361a64309809e806b3564062403380f6088c00b807f0142384a008c5190c1631245ef8a5700220234152804100f20efc4984031844601ec018864f1376230a018c22308ae2d1c460833f006203e4019864d012900c630d80308067115c460833f168e03e404a893503a2074c01f40319b8a10ac54a40138afa0cdc00989fd1186012c4cb402f94ea000c6fc4029839e0a8c0228699078e3a4c30e8d7b03562f5c124826b006a02f200cc6a100c1003e00780170031007633387ee8033115c1f083ed04460292007c00f0fca006400e87f080330f843ef801907d21f8a00cc03d0faa1f743da84bf091237344af8763142e1fb2007c01d07d2003c0108d62801f003c22986c10cbe2f144bb83ed00761aec2c380290032135401740198032230c327864b00560534094898b02b6109425583db05a6303a014c1411d660ed200cc027020a13641ed400f88a600741f683eb0052109c26c84d5001e006433080311c39003e01484d509b2109c22983ed07d6003c01086bd1836052c6e18e5e801f00740198587001e00ea019c02909aa13640158427084a0fb41f588c31d1a36fc3078a95006500c61158dc3029500a62298029045600c432f403388a608ac01b865e805f009c029402988a60074461864b005e053c02380330052370c19f808f008600de3598df6806715ec461814f08a6193c54a820b0852020432a8943006e01a41dd8032805315ec461814f08a6193c01480490caa083c2148081125e250a024c03701d60f6a023c01d07d200646b1402f805e00c6359803a805f114c1f5802f086602040188037007b008401dc01d07d2358a01bc3db01e2041a018c453003a0fa401885091b761a1c6b1403188a6196c00e83e107d200c4083850d07ae0e742c3800f096d00c62568d62805f0d0c1db802701c900761f083e907d6230c325801d006e00c4027802f08a6135c01d8697007a252c1e28042807b135c6bb8d2d1c763aa2017c64b11860fa41f0801d006e00c4027827f007a008402f802f0546033408485a3045a1f6c58a87e500921e3c3ca874d0dae016402387d480932ebc1fb404797361ed2021c433040a197a017c3e90c96230c1f0801d0062013c01789211a1629d2017c3e1003a00dc1f4803d0042192c4618031009e09fc71d81090b46011c01788690cea20a2017c05f0116010c01786750f8a221c5d387fe808f008432588c307d20f8400e80370062013c0008c1b1a06107c34b4043905a20bc41888270912279a01ec64b11860fa41f0801d0062013c01e80431296248460d841f0201010e2748d46807b0fa41f080990c96230c00e8031009e010c15180cd00fa011c3a6870d007a0142023c76515aa011a021c3e107d2026413f88c3021e010c02487651a16011c4908ad4809f1a8435486ab0d22026402a87650f46013c0238ad5009205b42cd85a311b6037a02ac6ab0d4202643a6805500fb1ffc333880880871d3404c8ec700fa1fdc40387b70ffe20043fd87f9101202ec12b804280fb1d3404c805580aa199c3f287c5169e21a202ac7d111362d3c4394051907e21145a787bc807b1f6412687df13d201543e84031806e00741f083e907da192c01e8051004e13a4041869b0d3e36e435086a90d560f1421984370ca600c4024c0990eca2bdc023c8b7109e1f4444d804710c500c602f80990e9a00c457b884f0fa2202443980c30092226a018c031112d01461f480510d361a8403bc7ef00bb199c3f14051807a007420f84eb005604b460d84d707c200741f484eb09761a84347809900a22bdc45b87d11012226c02e887280ab19943e64051918605a403e403d87da0fac01e84eb09d2109c0a5403d87d2193c34d869f0d4200f462187ef11ce2bda01ec69b006e0fa4350869f007a184457b87ee807b0fac32783431946020466a8432806f00dc0288bd100aa1a8401e405587da0fac21284eb0d1e3a3201ecdd51bed00de46180370d2200f44a5833f128500f601b8691007a0fa4350869307da1fbc56a8921054e014e19f8083086500f632586530842158201bc25900aa00da00ec01d0d5a0f841f488c30c9e192c3f2803d083e13ac2748a5100560854351829b0d322c2c09587e30ce221bc3e680f5100900f6356869b053a0a6c0158d0b00ee00de1f4803c806303fc437401d8d5a0fb44e48bcf08a6135c3578cd901b5))) (q (q (ReplayFast.packedGroup 5 0x540aa8013002e084c063807b04461654233865100a600dc73e8d50802701b40098015853e00f2009c00f012a00540008677005a10f42f1806d0062009c00287e302aa004c13f82a105462a3401587f1097a0eec34683690f5e0be43a689ef010e1f7a009c1cf0026084a018c3f31731004e036803d001e025400a8027000200840e78c4500f610241218595002623dc3288037084e0ba40358bef1cfa195c022400f801e009e052806d0fc6005c6248060804b2aec03a400f80da1f8c00c800f002f01b401387e2801f01a433b802d00da005c32585210a3e00140078021025e07e401287e3039e01ec2ca869900c1009603481cf1c42034446a8a91096608cc11b89270426167401e8154802f01b400087e3039e19441f98017186a19540348025004f0a8c0304025839e084c610815511aa05ac633401780da00041f98021001e161c33b802d006e0bbc17480170026088c32c8da90caa35441b38069004e024200bc06d00020fcc01b800f00420a84052812f1aa1004e03681cf00f601c4063400f8002001403681cf01c600d402c89ad0a2616fc32a85771842083c01b82f305d2029a000c677005a0144002806d001e005c01780590b060002007c02f001e11540098677005a0014010806d0062018c52a82770a3e00fc71880410666019401282a1007217ca032c677005a00ac27986a11a19018e0108093118605b404d8dc300aa00f401486208063171c47c81410062192c46183eb02da018c54f8dc317ae0824199843301320202018c8f911aa073c52a8277001b147c2c7800d048d003e0028021039e003c01789050062161c03e4031800a003c52a8677005a0144018806d039e241404f82770a3e022432b8e310d0a03a4135892700ca38841198237042630cc2ce407d800a003c52a8677005a008403681cf015602bc33d872300fa01d42c78be0815f001400781cf005e01a44828657013d02ae32e80a58d42028606587f0811309dc28f8088813f00140078a5504ee147c7188ea5008100a6350806900421a84014409d82261f9204dc52119bd024e461816d0125022e258808a81330f1c73e84f2811b03cc046407b848209241358006807b073c0d581af007a090403d821280c7075475f404780f2128c02388f500c5011e25180470cfa0c5204bc149050e07ea03fc61314fd017e3ef805d80be000c02e407182d6055202fc67707ea017a024c0fd0d5a0884022807f13020f1c687402d8fde00243f8802d009235e200dc01b00e102562328cc8811f185c5a48a7f0ab2258a046c025054e008a03dc0cf000d011e1f184a301f602c45f3807b008d022e2578a8b0946) (ReplayFast.packedGroup 4 0x1c943aa878d012e01bc26386ed0db602a45104009800e003403486770b7e001400488f911aa002c243800101a201b400b80250ca2230c123858d014203f4008801512420ea452d84bb04fe03042d187d70fd21f943f387d50fbe1f843ed8439042e015c02d4017800e01b43f1801711aa003403480d111f2163412280d900c1005e46a800d000e002447c800b00da035c34c8a5b0472012c490400f800e0282006c0070149002e326800c8013001c0368001001614840b6800f11f2235454f804d01a202b403481eb0d42002400d400f800e01b43f1816d00aa00643414007800e1f8c007801d0d4201e2007c00701ad00264738c1e800f000c3f883e304ee011c72240018002001c00187f1005e013c2518e44800f035c1518001039e005c01480070d4200cc0078a8b00f20f1c046826900e600aa003c0010052019c00b80d70546012400481cf003e00c406e802719a225fc0038249034e0554482802280630a8c0e78bd7133a03440038213034e055448281708053005c00081cf011601da013c0dd04f9005e06b80770546002400086a10066003c0148079011e18540708085152a1a0200ac7ef0042020a000c0010027017c3f74001800200ba007c6a100890006000801700da00cc06b400180da00040188027001e19dc0168021039e)) (q (ReplayFast.packedGroup 2 0x17400387de8003001c009800700020284350804301b201fc34d4001800e01b43f1809d0012001c0368001001e1a843f48b3d00750006003806d00122aac00280010faa035c350868501d2092c1c380d70d421f7c01085490cee1f8c01a801501ae1fb43f387d70fb6085c3f287e108720dcc5b180a30e2a) (ReplayFast.packedGroup 0 0x21f6458f80031c3200060178001005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1805103 : (runProg 6 (evenMask 217) (s1805103,get4 s1805103 0) p1805103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h20 h58 h60 h61 h64 h84 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1805103 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1350,(R Z2143 u58 58),Z2837⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1535,(R Z2326 u125 125),Z3204⟩,⟨Z755,Z1704,Z2466,Z3479⟩,⟨(R u70 Z1091 70),Z1895,Z2685,Z3799⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4075,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u124 Z1408 124),Z2198,Z2857⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,Z1572,Z2360,(R u124 Z3291 124)⟩,⟨(R u65 Z832 65),(R Z1744 u66 66),(R u121 Z2532 121),Z3613⟩,⟨(R u71 Z1142 71),(R u70 Z1949 70),(R Z2752 u125 125),Z3875⟩⟩,⟨⟨⟨Z421,Z4092,Z421,Z421⟩,(R Z1476 u125 125),Z2230,Z2907⟩,⟨Z633,(R Z1613 u64 64),Z2387,(R u124 Z3309 124)⟩,⟨(R (R Z897 u66 66) u84 84),(R Z1794 u67 67),(R Z2589 u122 122),Z3663⟩,⟨(R (R Z1212 u72 72) u84 84),(R u71 Z2000 71),Z2785,Z4021⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4109,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1511,(R u124 Z2266 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z686,(R u1 Z1647 1),Z2420,Z3372⟩,⟨Z1035,Z1839,(R Z2641 u123 123),Z3758⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 Z2093 121),Z2805,(R (R Z4038 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1365,Z2158,Z2841⟩,⟨⟨(R Z525 u67 67),Z4134,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1540,Z2330,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z787 u72 72),Z1720,Z2484,Z3563⟩,⟨(R u70 Z1100 70),(R u6 Z1912 6),(R Z2723 u49 49),Z3825⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4079,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u124 Z1420 124),Z2211,Z2878⟩,⟨⟨Z578,Z4153,Z578,Z578⟩,Z1578,Z2365,(R u124 Z3295 124)⟩,⟨Z840,Z1760,(R (R Z2563 u49 49) u58 58),Z3619⟩,⟨(R u71 Z1150 71),Z1958,Z2758,Z3879⟩⟩,⟨⟨⟨Z437,Z4096,Z437,Z437⟩,(R Z1480 u125 125),Z2238,Z2911⟩,⟨(R u6 Z653 6),Z1619,Z2394,Z3319⟩,⟨Z916,(R Z1798 u67 67),Z2594,Z3707⟩,⟨(R u121 Z1249 121),Z2005,Z2790,Z4025⟩⟩,⟨⟨⟨Z481,Z4114,Z481,Z481⟩,Z1516,Z2276,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R u71 Z714 71),(R u65 Z1675 65),Z2425,Z3378⟩,⟨Z1043,Z1848,(R Z2646 u123 123),Z3763⟩,⟨Z1298,(R u121 Z2102 121),Z2811,(R (R Z4042 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z4065,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R Z1373 u123 123),(R Z2167 u122 122),Z2846⟩,⟨⟨Z552,Z4139,Z552,Z552⟩,Z1561,Z2341,Z3246⟩,⟨(R u1 Z795 1),Z1725,(R u121 Z2516 121),Z3569⟩,⟨Z1110,(R u6 Z1924 6),Z2736,Z3829⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4083,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1456,(R Z2220 u123 123),(R Z2885 u64 64)⟩,⟨⟨Z616,Z4158,Z616,Z616⟩,Z1583,Z2374,(R u124 Z3301 124)⟩,⟨(R (R Z866 u2 2) u20 20),Z1775,Z2571,Z3635⟩,⟨(R u71 Z1156 71),(R u7 Z1977 7),Z2767,Z3884⟩⟩,⟨⟨⟨Z453,Z4101,Z453,Z453⟩,Z1492,Z2253,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z668 70),Z1624,Z2411,Z3333⟩,⟨Z942,Z1825,(R Z2619 u59 59),Z3713⟩,⟨(R u121 Z1257 121),(R Z2034 u8 8),Z2794,Z4030⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4119,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1523,Z2307,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u71 Z726 71),(R u65 Z1682 65),Z2431,Z3385⟩,⟨(R Z1053 u69 69),(R Z1874 u5 5),Z2653,Z3778⟩,⟨(R Z1317 u122 122),(R u121 Z2109 121),Z2819,(R (R Z4047 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4070,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1378,(R (R Z2193 u41 41) u59 59),Z2853⟩,⟨⟨Z563,Z4143,Z563,Z563⟩,Z1567,Z2356,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z824 65),Z1733,(R u121 Z2525 121),Z3577⟩,⟨(R u7 Z1127 7),(R u70 Z1941 70),(R Z2747 u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4088,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1465,Z2224,Z2896⟩,⟨⟨Z625,Z4164,Z625,Z625⟩,(R Z1609 u64 64),Z2381,Z3305⟩,⟨Z889,Z1783,Z2580,Z3653⟩,⟨Z1178,(R u71 Z1993 71),Z2781,Z4017⟩⟩,⟨⟨⟨Z460,Z4105,Z460,Z460⟩,Z1505,(R u124 Z2261 124),(R u124 Z3098 124)⟩,⟨(R u70 Z676 70),Z1637,Z2415,Z3341⟩,⟨(R Z1025 u5 5),Z1830,Z2626,Z3721⟩,⟨Z1263,(R Z2059 u72 72),Z2801,(R (R Z4034 u20 20) u84 84)⟩⟩,⟨⟨⟨Z506,Z4124,Z506,Z506⟩,Z1529,Z2317,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z732 71),Z1693,(R Z2456 u64 64),Z3427⟩,⟨(R u6 Z1067 6),Z1883,Z2676,Z3786⟩,⟨(R Z1321 u122 122),(R (R Z2138 u41 41) u58 58),Z2833,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4057,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1353,Z2150,Z2838⟩,⟨⟨(R Z521 u67 67),Z4130,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1536,(R Z2327 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨Z758,Z1707,Z2470,Z3491⟩,⟨(R u70 Z1093 70),(R Z1900 u69 69),(R u124 Z2687 124),Z3805⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4076,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u124 Z1411 124),Z2201,Z2859⟩,⟨⟨Z574,Z4149,Z574,Z574⟩,Z1573,Z2361,Z3292⟩,⟨(R u65 Z834 65),(R Z1745 u66 66),Z2537,Z3614⟩,⟨(R u71 Z1144 71),(R u70 Z1950 70),Z2753,Z3876⟩⟩,⟨⟨⟨Z425,Z4093,Z425,Z425⟩,(R Z1477 u125 125),Z2232,Z2908⟩,⟨(R u6 Z644 6),Z1614,Z2388,Z3314⟩,⟨Z898,(R Z1795 u67 67),(R Z2591 u122 122),Z3670⟩,⟨(R (R Z1214 u72 72) u84 84),(R u71 Z2002 71),Z2786,Z4022⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4111,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1512,(R u124 Z2268 124),(R u61 (R u57 Z3106 57) 61)⟩,⟨(R u7 Z703 7),(R (R Z1661 u41 41) u49 49),Z2421,Z3373⟩,⟨Z1037,Z1841,(R Z2642 u123 123),Z3759⟩,⟨(R (R Z1293 u25 25) u58 58),(R u121 Z2096 121),Z2806,(R (R Z4039 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1370 u123 123),Z2161,Z2843⟩,⟨⟨(R Z526 u67 67),Z4135,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1541,Z2332,Z3211⟩,⟨(R Z789 u72 72),Z1721,Z2485,Z3564⟩,⟨(R u70 Z1102 70),(R u6 Z1918 6),Z2729,Z3826⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4080,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1422 u84 84),Z2214,(R Z2880 u64 64)⟩,⟨⟨Z579,Z4154,Z579,Z579⟩,Z1579,Z2369,(R u124 Z3296 124)⟩,⟨Z845,Z1763,(R (R Z2565 u49 49) u58 58),Z3620⟩,⟨(R u71 Z1152 71),(R u7 Z1965 7),Z2764,Z3880⟩⟩,⟨⟨⟨Z440,Z4097,Z440,Z440⟩,Z1481,Z2241,(R u121 Z2942 121)⟩,⟨(R u70 Z661 70),Z1620,Z2401,Z3320⟩,⟨Z935,Z1799,(R (R Z2615 u49 49) u59 59),Z3708⟩,⟨(R u121 Z1251 121),Z2019,Z2791,Z4026⟩⟩,⟨⟨⟨Z484,Z4115,Z484,Z484⟩,Z1517,Z2303,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u71 Z720 71),(R u65 Z1676 65),Z2427,Z3380⟩,⟨Z1045,Z1849,Z2647,Z3764⟩,⟨Z1306,(R u121 Z2104 121),Z2812,(R (R Z4043 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z4066,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R Z1374 u123 123),(R Z2168 u122 122),Z2847⟩,⟨⟨Z553,Z4140,Z553,Z553⟩,Z1562,Z2342,Z3247⟩,⟨(R u1 Z804 1),Z1727,(R u121 Z2519 121),Z3572⟩,⟨(R u7 Z1116 7),(R u70 Z1935 70),Z2738,Z3830⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4084,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1457,(R Z2221 u123 123),Z2886⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1584,Z2377,(R u124 Z3302 124)⟩,⟨Z876,Z1777,Z2573,Z3639⟩,⟨Z1158,(R u7 Z1978 7),Z2768,Z3885⟩⟩,⟨⟨⟨Z454,Z4102,Z454,Z454⟩,Z1493,(R u124 Z2255 124),(R u124 Z3095 124)⟩,⟨(R u70 Z670 70),Z1625,Z2412,Z3335⟩,⟨(R (R Z945 u67 67) u84 84),Z1827,(R (R Z2620 u49 49) u59 59),Z3716⟩,⟨(R u121 Z1258 121),Z2038,Z2796,Z4031⟩⟩,⟨⟨⟨Z501,Z4121,Z501,Z501⟩,Z1525,Z2309,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u71 Z727 71),(R u65 Z1684 65),Z2432,Z3386⟩,⟨(R Z1054 u69 69),(R Z1876 u5 5),Z2659,Z3780⟩,⟨(R Z1318 u122 122),Z2112,Z2823,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4071,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1381,(R (R Z2194 u41 41) u59 59),Z2854⟩,⟨⟨Z566,Z4145,Z566,Z566⟩,Z1569,Z2357,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z826 65),(R Z1741 u66 66),(R u121 Z2528 121),Z3578⟩,⟨(R u7 Z1129 7),(R u70 Z1944 70),(R Z2748 u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4089,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1466,Z2225,Z2897⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1610 u64 64),Z2382,Z3306⟩,⟨(R (R Z892 u66 66) u84 84),Z1784,Z2583,Z3654⟩,⟨Z1191,(R u71 Z1994 71),Z2782,Z4018⟩⟩,⟨⟨⟨Z463,Z4106,Z463,Z463⟩,Z1508,(R u124 Z2263 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R u70 Z677 70),Z1638,Z2416,Z3352⟩,⟨Z1031,Z1833,Z2627,Z3722⟩,⟨Z1269,(R Z2060 u72 72),Z2802,(R (R Z4035 u20 20) u84 84)⟩⟩,⟨⟨⟨Z510,Z4125,Z510,Z510⟩,Z1530,Z2320,Z3198⟩,⟨Z735,Z1695,(R Z2458 u64 64),Z3434⟩,⟨(R u6 Z1069 6),Z1886,(R u124 Z2678 124),Z3787⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z2140 u41 41) u58 58),Z2834,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4058,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1354,Z2154,Z2839⟩,⟨⟨(R Z522 u67 67),Z4131,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1537,(R Z2328 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨Z775,Z1710,Z2472,Z3519⟩,⟨(R u70 Z1097 70),(R Z1901 u69 69),(R u124 Z2690 124),Z3817⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4077,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u124 Z1414 124),Z2207,Z2862⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,Z1575,Z2362,Z3293⟩,⟨(R u65 Z835 65),Z1746,Z2541,Z3615⟩,⟨(R u71 Z1146 71),(R u70 Z1951 70),Z2754,Z3877⟩⟩,⟨⟨⟨Z431,Z4094,Z431,Z431⟩,(R Z1478 u125 125),Z2234,Z2909⟩,⟨(R u6 Z648 6),Z1616,Z2389,Z3317⟩,⟨Z911,(R Z1796 u67 67),(R Z2592 u122 122),Z3689⟩,⟨(R (R Z1215 u72 72) u84 84),(R u71 Z2003 71),Z2787,Z4023⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4112,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1513,(R u124 Z2269 124),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u7 Z704 7),(R u65 Z1670 65),Z2422,Z3375⟩,⟨Z1039,Z1846,(R Z2644 u123 123),Z3760⟩,⟨(R Z1295 u58 58),(R u121 Z2098 121),Z2807,(R (R Z4040 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4063,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1371 u123 123),(R Z2164 u122 122),Z2844⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,Z1543,Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z791 u72 72),Z1722,Z2486,Z3566⟩,⟨(R u70 Z1103 70),(R u6 Z1920 6),Z2730,Z3827⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4081,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1428,(R Z2217 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z609,Z4156,Z609,Z609⟩,Z1581,Z2371,(R u124 Z3297 124)⟩,⟨Z854,Z1773,Z2568,Z3625⟩,⟨(R u71 Z1153 71),(R u7 Z1968 7),Z2765,Z3881⟩⟩,⟨⟨⟨Z450,Z4098,Z450,Z450⟩,Z1482,Z2251,(R u121 Z2943 121)⟩,⟨(R u70 Z664 70),Z1621,Z2409,Z3327⟩,⟨Z937,Z1820,(R (R Z2616 u49 49) u59 59),Z3710⟩,⟨(R u121 Z1252 121),Z2025,Z2792,Z4027⟩⟩,⟨⟨⟨Z490,Z4117,Z490,Z490⟩,Z1520,Z2304,(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),Z2429,Z3382⟩,⟨Z1048,Z1850,Z2648,Z3775⟩,⟨Z1307,(R u121 Z2106 121),Z2813,(R (R Z4044 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4068,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z1375,(R Z2169 u122 122),Z2849⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1563,Z2343,Z3257⟩,⟨(R (R Z814 u25 25) u49 49),Z1730,(R u121 Z2522 121),Z3574⟩,⟨(R u7 Z1120 7),(R u70 Z1938 70),Z2739,Z3832⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4085,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1460,(R Z2222 u123 123),Z2889⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1585,Z2379,(R u124 Z3303 124)⟩,⟨Z878,Z1778,Z2577,Z3641⟩,⟨Z1163,(R u71 Z1988 71),Z2776,(R (R Z4015 u20 20) u84 84)⟩⟩,⟨⟨⟨Z457,Z4103,Z457,Z457⟩,Z1494,(R u124 Z2257 124),(R u124 Z3096 124)⟩,⟨(R u70 Z673 70),Z1634,Z2413,Z3337⟩,⟨(R (R Z947 u67 67) u84 84),Z1828,Z2621,Z3718⟩,⟨(R u121 Z1260 121),Z2042,Z2797,(R (R Z4032 u20 20) u84 84)⟩⟩,⟨⟨⟨Z503,Z4122,Z503,Z503⟩,Z1526,Z2311,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u71 Z729 71),(R u65 Z1685 65),Z2433,Z3390⟩,⟨(R Z1056 u69 69),Z1879,(R (R Z2673 u20 20) u60 60),Z3782⟩,⟨(R Z1319 u122 122),Z2117,Z2824,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4072,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1387,(R Z2195 u59 59),Z2855⟩,⟨⟨Z567,Z4146,Z567,Z567⟩,Z1570,Z2358,(R Z3262 u123 123)⟩,⟨(R u65 Z828 65),(R Z1742 u66 66),(R u121 Z2529 121),Z3579⟩,⟨(R u7 Z1130 7),(R u70 Z1946 70),(R Z2750 u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4090,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1468,Z2227,Z2903⟩,⟨(R Z628 u69 69),(R Z1611 u64 64),Z2383,(R u124 Z3307 124)⟩,⟨(R (R Z894 u66 66) u84 84),Z1786,Z2586,Z3656⟩,⟨Z1198,(R u71 Z1997 71),Z2783,Z4019⟩⟩,⟨⟨⟨Z466,Z4107,Z466,Z466⟩,Z1509,Z2264,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u70 Z679 70),Z1639,Z2418,Z3353⟩,⟨Z1032,Z1836,Z2630,Z3724⟩,⟨Z1286,(R Z2061 u72 72),Z2803,(R (R Z4036 u20 20) u84 84)⟩⟩,⟨⟨⟨Z513,Z4126,Z513,Z513⟩,Z1533,(R Z2323 u125 125),Z3199⟩,⟨Z739,Z1698,(R Z2460 u64 64),Z3437⟩,⟨(R u6 Z1076 6),Z1889,(R u124 Z2681 124),Z3789⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2141 u41 41) u58 58),Z2835,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1360,Z2156,Z2840⟩,⟨⟨(R Z524 u67 67),Z4132,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1539,Z2329,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z786 u72 72),(R Z1716 u2 2),Z2482,Z3524⟩,⟨(R u70 Z1099 70),Z1905,(R Z2696 u84 84),Z3823⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4078,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u124 Z1417 124),Z2209,Z2863⟩,⟨⟨Z577,Z4152,Z577,Z577⟩,Z1576,Z2363,Z3294⟩,⟨(R u65 Z837 65),Z1754,(R (R Z2562 u49 49) u58 58),Z3616⟩,⟨(R u71 Z1148 71),Z1952,Z2755,Z3878⟩⟩,⟨⟨⟨Z434,Z4095,Z434,Z434⟩,(R Z1479 u125 125),Z2236,Z2910⟩,⟨(R u6 Z650 6),Z1618,Z2393,Z3318⟩,⟨Z913,(R Z1797 u67 67),(R Z2593 u122 122),Z3696⟩,⟨(R u121 Z1246 121),(R u71 Z2004 71),Z2788,Z4024⟩⟩,⟨⟨⟨Z474,Z4113,Z474,Z474⟩,Z1514,Z2271,(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u7 Z706 7),(R u65 Z1673 65),Z2424,Z3376⟩,⟨Z1041,Z1847,(R Z2645 u123 123),Z3762⟩,⟨Z1297,(R u121 Z2100 121),Z2808,(R (R Z4041 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4064,Z141,Z141⟩,(R Z1372 u123 123),(R Z2166 u122 122),Z2845⟩,⟨⟨Z550,Z4138,Z550,Z550⟩,Z1544,Z2340,Z3245⟩,⟨Z792,Z1724,Z2487,Z3568⟩,⟨Z1105,(R u6 Z1923 6),Z2733,Z3828⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4082,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1455,(R Z2219 u123 123),(R Z2884 u64 64)⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,Z1582,Z2372,Z3300⟩,⟨Z863,Z1774,Z2570,Z3629⟩,⟨(R u71 Z1155 71),(R u7 Z1973 7),Z2766,Z3883⟩⟩,⟨⟨⟨Z451,Z4100,Z451,Z451⟩,Z1485,(R u124 Z2252 124),(R u121 Z2944 121)⟩,⟨(R u70 Z667 70),Z1623,Z2410,Z3328⟩,⟨Z939,Z1824,(R (R Z2618 u49 49) u59 59),Z3712⟩,⟨(R u121 Z1255 121),Z2028,Z2793,Z4028⟩⟩,⟨⟨⟨Z493,Z4118,Z493,Z493⟩,Z1522,Z2306,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u71 Z723 71),(R u65 Z1681 65),Z2430,Z3384⟩,⟨(R Z1051 u69 69),Z1851,Z2650,Z3776⟩,⟨Z1312,(R u121 Z2107 121),Z2817,(R (R Z4046 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4069,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1376,(R (R Z2191 u41 41) u59 59),Z2850⟩,⟨⟨Z561,Z4142,Z561,Z561⟩,Z1564,Z2346,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z821 65),Z1731,(R u121 Z2523 121),Z3575⟩,⟨(R u7 Z1122 7),(R u70 Z1940 70),Z2745,Z3854⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4086,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1462,Z2223,Z2890⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,Z1586,Z2380,Z3304⟩,⟨Z880,Z1780,Z2579,Z3652⟩,⟨Z1172,(R u71 Z1991 71),Z2780,Z4016⟩⟩,⟨⟨⟨Z459,Z4104,Z459,Z459⟩,Z1496,(R u124 Z2259 124),(R u124 Z3097 124)⟩,⟨(R u70 Z674 70),Z1635,Z2414,Z3339⟩,⟨(R (R Z949 u67 67) u84 84),Z1829,Z2624,Z3719⟩,⟨(R u121 Z1261 121),Z2045,Z2800,(R (R Z4033 u20 20) u84 84)⟩⟩,⟨⟨⟨Z504,Z4123,Z504,Z504⟩,Z1528,Z2315,Z3158⟩,⟨(R u71 Z730 71),Z1687,Z2437,Z3424⟩,⟨Z1057,Z1880,(R u124 Z2675 124),Z3784⟩,⟨(R Z1320 u122 122),Z2135,Z2830,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4073,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u124 Z1405 124),Z2197,Z2856⟩,⟨⟨Z569,Z4147,Z569,Z569⟩,Z1571,Z2359,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R Z1743 u66 66),(R u121 Z2531 121),Z3602⟩,⟨(R u71 Z1139 71),(R u70 Z1947 70),(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨Z417,Z4091,Z417,Z417⟩,Z1471,Z2228,Z2906⟩,⟨(R Z631 u69 69),(R Z1612 u64 64),Z2385,(R u124 Z3308 124)⟩,⟨(R (R Z895 u66 66) u84 84),Z1789,(R Z2588 u122 122),Z3661⟩,⟨(R (R Z1210 u72 72) u84 84),(R u71 Z1999 71),Z2784,Z4020⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4108,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1510,(R u124 Z2265 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z682,(R u1 Z1644 1),Z2419,Z3359⟩,⟨Z1034,Z1837,Z2632,Z3756⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2063 u72 72),Z2804,(R (R Z4037 u20 20) u84 84)⟩⟩,⟨⟨⟨Z516,Z4127,Z516,Z516⟩,Z1534,(R Z2325 u125 125),Z3200⟩,⟨Z749,Z1701,(R Z2461 u64 64),Z3439⟩,⟨(R u70 Z1089 70),Z1892,(R u124 Z2684 124),Z3791⟩,⟨Z1349,(R (R Z2142 u41 41) u58 58),Z2836,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1805103 ok1805103)
