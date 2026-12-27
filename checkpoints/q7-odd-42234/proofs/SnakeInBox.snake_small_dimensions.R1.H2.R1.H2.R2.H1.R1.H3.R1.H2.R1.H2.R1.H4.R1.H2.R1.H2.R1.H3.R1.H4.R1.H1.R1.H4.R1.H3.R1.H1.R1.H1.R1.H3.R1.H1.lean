import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 117661971955796) (lf 101716705222793) (lf 101716705222793)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 66526963769431) (lf 132507192058063)) (node (node (lf 119307280507017) (lf 15301640199) (lf 119307280507017) (lf 119307280507017)) (lf 1400987) (lf 68725718556701) (lf 8120893496)) (node (node (lf 123705863954589) (lf 100066832859176) (lf 123705863954589) (lf 123705863954589)) (lf 1026930679425286276) (lf 141302345474265) (lf 3227907))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 15771984035) (lf 136353804124246) (lf 15771984035) (lf 15771984035)) (lf 132506252353743) (lf 131407546245323)) (node (node (lf 84672462880915) (lf 12080685108) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579666835947558) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 1826911) (lf 2072701)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 8486466157489704943750) (lf 59930162520133) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3506533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 12544200349672429731908) (lf 68727060930605)) (node (node (lf 6641530511650192507012) (lf 1884165) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136297) (lf 136904298930377) (lf 141303419314385)) (node (node (lf 1319069) (lf 15033573472) (lf 1319069) (lf 1319069)) (lf 17114325175) (lf 140202833862875) (lf 17114718431)) (node (node (lf 125905692598437) (lf 119858981978166) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769540) (lf 129757741613220) (lf 3490073))) (node (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 139653681234026) (lf 16040583343) (lf 16040583343)) (lf 52232641470487) (lf 1080994218402152620)) (node (node (lf 6715326495144419672198) (lf 12080021511) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184567) (lf 122060556427466) (lf 1666398938913718322)) (node (node (lf 14966595743) (lf 98966247473176) (lf 14966595743) (lf 14966595743)) (lf 13356277955) (lf 53332690051161) (lf 141304224686305)) (node (node (lf 127005875298467) (lf 128655746220096) (lf 127005875298467) (lf 127005875298467)) (lf 7315497035) (lf 62129453998121) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 15436775508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 663569) (lf 3473791) (lf 663569) (lf 663569)) (lf 1482805) (lf 66526426882073) (lf 140203773485287)) (node (node (lf 119309428007061) (lf 15704342535) (lf 119309428007061) (lf 119309428007061)) (lf 1581229) (lf 123709890977949) (lf 17249018089)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 47833655337027) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 1080987069898670224) (lf 130857723322538)) (node (node (lf 46732801155093) (lf 13422362629) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 123709622509769) (lf 62129856913457)) (node (node (lf 14698111123) (lf 12214255633) (lf 14698111123) (lf 14698111123)) (lf 69823350956063) (lf 69825498701911) (lf 1711436586065690716)) (node (node (lf 29139809902627) (lf 123157382692916) (lf 29139809902627) (lf 29139809902627)) (lf 57729259987013) (lf 13134568226422340206660) (lf 3260687))) (node (node (node (lf 368657) (lf 3457387) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 12544200349672429617172) (lf 110016824881924623227781164)) (node (node (lf 47832447000599) (lf 16107044869) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023605) (lf 9150593986187843240136) (lf 9445818464107210014928)) (node (node (lf 1810589) (lf 1884305) (lf 1810589) (lf 1810589)) (lf 1581121) (lf 123710025162911) (lf 141304359002353)) (node (node (lf 8412526040113556504708) (lf 128655075131446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8560262142083443769480) (lf 131407143297191) (lf 3211553))) (node (node (node (lf 647199) (lf 3539315) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 12885426183) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101716973658265) (lf 122060489179290) (lf 2039991)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 12986944728738600517664) (lf 141303956250817)) (node (node (lf 8486322024707295297670) (lf 139650862661696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7315628109) (lf 136904835916005) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 1342097980676988962) (lf 138552693194836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 1712273) (lf 1089543) (lf 1712273) (lf 1712273)) (lf 1387139475112869908) (lf 66526426865737) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 16643981319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482909) (lf 139103322218709) (lf 141303956054201)) (node (node (lf 7084274890716363292816) (lf 15436415016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 118210990497987) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 1417387) (lf 136354072559706) (lf 1417387) (lf 1417387)) (lf 5704933395) (lf 1941613)) (node (node (lf 99516071190675) (lf 14362001413) (lf 99516071190675) (lf 99516071190675)) (lf 1515577) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 2214830101) (lf 13422362641) (lf 2214830101) (lf 2214830101)) (lf 12953575599) (lf 69825364451415) (lf 16980484317)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (lf 128106595147973) (lf 13134568226422339960868) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 3285391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702695) (lf 15705358442) (lf 11879702695) (lf 11879702695)) (lf 120960776315076) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 4228128799) (lf 16107315312) (lf 4228128799) (lf 4228128799)) (lf 11806208975238511067168) (lf 140202699612375) (lf 141304358969569)) (node (node (lf 96218610196643) (lf 139650191573046) (lf 96218610196643) (lf 96218610196643)) (lf 12175328513094859710530) (lf 66528037642341) (lf 3227941))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 14967038103) (lf 69826438324303)) (node (node (lf 48930482233367) (lf 14227767303) (lf 48930482233367) (lf 48930482233367)) (lf 136902151184553) (lf 68725718605909) (lf 1892567)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 123710025212113) (lf 9482770506747171569856)) (node (node (lf 57727649128485) (lf 123158724870216) (lf 57727649128485) (lf 57727649128485)) (lf 7449747535) (lf 132506789404873) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 125358687682646) (lf 15772000427) (lf 15772000427)) (lf 62128917192777) (lf 1925227)) (node (node (lf 3422724115) (lf 10201636888) (lf 3422724115) (lf 3422724115)) (lf 12416622741) (lf 53332287234073) (lf 9372026984762366017710)) (node (node (lf 1270031589472165906) (lf 17046683655) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12953493677) (lf 1008927827197329564) (lf 8389615707)) (node (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 127008023060679) (lf 6778806307) (lf 3178765))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 15906250925) (lf 15436873824) (lf 15906250925) (lf 15906250925)) (lf 6107586579) (lf 68726792478797)) (node (node (lf 99516339658901) (lf 15033171973) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 123709622493337) (lf 132507057856721)) (node (node (lf 10537361557) (lf 14362001425) (lf 10537361557) (lf 10537361557)) (lf 140200686117047) (lf 69825364418591) (lf 1720444884832075838)) (node (node (lf 99517413499043) (lf 105565330604086) (lf 99517413499043) (lf 99517413499043)) (lf 128107132035269) (lf 129757943210180) (lf 3227927))) (node (node (node (lf 1417349) (lf 3408241) (lf 1417349) (lf 1417349)) (node (lf 12819226795) (lf 17047535742) (lf 12819226795) (lf 12819226795)) (lf 120960574849172) (lf 132507057823917)) (node (node (lf 100615985504407) (lf 10200743943) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974313) (lf 122610379350219) (lf 1007667)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 127005338443943) (lf 119859653066816) (lf 127005338443943) (lf 127005338443943)) (lf 129207314768067) (lf 66527500738601) (lf 3408169))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 48934106603593) (lf 140203907735787)) (node (node (lf 84628054252200188107194376) (lf 14630469639) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405433594024) (lf 68725987057749) (lf 2039929)) (node (node (lf 53330676293661) (lf 136349643374616) (lf 53330676293661) (lf 53330676293661)) (lf 125907571876035) (lf 141302345490641) (lf 3162371)) (node (node (lf 97318121824393) (lf 131954818023496) (lf 97318121824393) (lf 97318121824393)) (lf 7449731143) (lf 128108608430249) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 119860995244116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 3691421747) (lf 53332287348761) (lf 132507192058031)) (node (node (lf 88520954912905) (lf 15301927012) (lf 88520954912905) (lf 88520954912905)) (lf 12819194011) (lf 105180088500219139439820828) (lf 66527433523256)) (node (node (lf 106113677910169) (lf 105564391079976) (lf 106113677910169) (lf 106113677910169)) (lf 1026937276495052932) (lf 141302345474257) (lf 3260675))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 138552827412566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132506252353737) (lf 130307900137643)) (node (node (lf 1220629) (lf 12214255621) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 119311441764553) (lf 1974385)) (node (node (lf 14698127515) (lf 11275477032) (lf 14698127515) (lf 14698127515)) (lf 35738356211743) (lf 53332690034775) (lf 1711436586065690716)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 1646665) (lf 59930162520101) (lf 3162383))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (lf 12544200349672429731860) (lf 68726792429645)) (node (node (lf 7822230220957683957892) (lf 1884293) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136281) (lf 123709622395033) (lf 141303419314353)) (node (node (lf 14832378013) (lf 15301640209) (lf 14832378013) (lf 14832378013)) (lf 17114325167) (lf 123710025195679) (lf 17114718399)) (node (node (lf 125906229469349) (lf 123157516910646) (lf 125906229469349) (lf 125906229469349)) (lf 7969930299079227113608) (lf 16040927463) (lf 3195163))) (node (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12617996333166656897094) (lf 1135039063399415980)) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107875993) (lf 999920078253801626) (lf 2089209)) (node (node (lf 10671579287) (lf 100065759117336) (lf 10671579287) (lf 10671579287)) (lf 13624713411) (lf 53332690018337) (lf 141304224686273)) (node (node (lf 6715398561535624495238) (lf 131954281152576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436448837) (lf 66527500509225) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 128657088397396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (lf 31339638579237) (lf 53332287332425) (lf 131407411994831)) (node (node (lf 101715631349897) (lf 15704580202) (lf 101715631349897) (lf 101715631349897)) (lf 1581213) (lf 139103053766869) (lf 16712016089)) (node (node (lf 123705863938201) (lf 119858042454056) (lf 123705863938201) (lf 123705863938201)) (lf 47834058006599) (lf 8302034753247350751392) (lf 3416479))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 15436824666) (lf 7315234853) (lf 7315234853)) (lf 1080987069898621072) (lf 1071986469458493610)) (node (node (lf 46732801187861) (lf 13422862408) (lf 46732801187861) (lf 46732801187861)) (lf 12416639143) (lf 136904298930391) (lf 13577312605488510992464)) (node (node (lf 1286173) (lf 12215001142) (lf 1286173) (lf 1286173)) (lf 69823216672815) (lf 53332690001951) (lf 208915598770268)) (node (node (lf 55528894275619) (lf 125356405981236) (lf 55528894275619) (lf 55528894275619)) (lf 40136939708425) (lf 13134568226422340206628) (lf 3293455))) (node (node (node (lf 630801) (lf 3178861) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 47832446984211) (lf 16107217008) (lf 47832446984211) (lf 47832446984211)) (lf 31339638497305) (lf 8265118743802991411352) (lf 9445818464107210014896)) (node (node (lf 1302559) (lf 15704342545) (lf 1302559) (lf 1302559)) (lf 35738356228129) (lf 140202833862863) (lf 141304359002337)) (node (node (lf 8412526040113757855876) (lf 131953610063926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8560262142083443753096) (lf 15503777959) (lf 3277089))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 91882494582086001678942224) (lf 139654620758136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14967054551) (lf 69826572574827)) (node (node (lf 1253401) (lf 12886007872) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 1810525) (lf 2089191)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 55530505150531) (lf 12986944728738332016672) (lf 141303956119745)) (node (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 128108608659657) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 139652204838996) (lf 11745468587) (lf 11745468587)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 1204243) (lf 1187845) (lf 1204243) (lf 1204243)) (lf 11363446580124630417428) (lf 48933972287513) (lf 140203773452495)) (node (node (lf 7969822186296669536392) (lf 16644104312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2072757) (lf 123709890928797) (lf 1153058409375531192)) (node (node (lf 8265006124671624773776) (lf 128654135607336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127007083520195) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 6107619411) (lf 62129722712165)) (node (node (lf 117108257235091) (lf 14362386518) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558581) (lf 136903762043033) (lf 132507192107185)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 12953575583) (lf 69825364451407) (lf 140754468831452)) (node (node (lf 88255274378863047984037892) (lf 136351522422836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 110514274869385) (lf 130307766132933) (lf 3277077))) (node (node (node (lf 1286289) (lf 3309935) (lf 1286289) (lf 1286289)) (node (lf 12819243183) (lf 16108011632) (lf 12819243183) (lf 12819243183)) (lf 990910679573102740) (lf 130307900350637)) (node (node (lf 87421443301523) (lf 17046741118) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 104576584825608357357961290) (lf 9445818463007429755056)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 1441187618644951072) (lf 122610245099679) (lf 141304358969537)) (node (node (lf 100616656707747) (lf 109964048269376) (lf 100616656707747) (lf 100616656707747)) (lf 120410416439491) (lf 62129454227529) (lf 3162407))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 999917878962077846) (lf 69826438324271)) (node (node (lf 48930482233365) (lf 14228185172) (lf 48930482233365) (lf 48930482233365)) (lf 136902151184537) (lf 68725718605901) (lf 1892535)) (node (node (lf 35736342749209) (lf 15436283928) (lf 35736342749209) (lf 35736342749209)) (lf 55531042086981) (lf 141302345490653) (lf 9482770506746634698944)) (node (node (lf 89462576903014139050622984) (lf 125357748158536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5302214727) (lf 132506789404841) (lf 3506487)))) (node (node (node (node (lf 73733) (lf 3408215) (lf 73733) (lf 73733)) (node (lf 11745452195) (lf 15436791894) (lf 11745452195) (lf 11745452195)) (lf 101553901283135817486237712) (lf 61030211084387)) (node (node (lf 10134659219) (lf 11274616837) (lf 10134659219) (lf 10134659219)) (lf 12148056213) (lf 66526963769369) (lf 8855513644349823500462)) (node (node (lf 10671595675) (lf 17046757502) (lf 10671595675) (lf 10671595675)) (lf 12953493661) (lf 1135030266232520860) (lf 8523833451)) (node (node (lf 3422871587) (lf 139649252048936) (lf 3422871587) (lf 3422871587)) (lf 7896134315035445444742) (lf 1876069) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 3391845) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417381) (lf 128657893703776) (lf 1417381) (lf 1417381)) (lf 1744981) (lf 68726792478765)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558569) (lf 136903762026697) (lf 141303419347153)) (node (node (lf 1286299) (lf 14362484822) (lf 1286299) (lf 1286299)) (lf 140200686117039) (lf 105784551419033653416149022) (lf 1720444884831944766)) (node (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (lf 114912455598217) (lf 129757943210148) (lf 3277079))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 990910679573102740) (lf 139104396091565)) (node (node (lf 118209782161559) (lf 10201653272) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 122610379350171) (lf 811091)) (node (node (lf 10805829787) (lf 17046683665) (lf 10805829787) (lf 10805829787)) (lf 5570601027) (lf 9371954918370892693662) (lf 141304224751857)) (node (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 119860593516738) (lf 57731139051561) (lf 3522857))) (node (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 66526426882133) (lf 132507192090831)) (node (node (lf 88520954929301) (lf 14630838362) (lf 88520954929301) (lf 88520954929301)) (lf 9150449853405433594008) (lf 53332555767837) (lf 66527500640313)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (lf 125908377182403) (lf 123710025113761) (lf 3187075)) (node (node (lf 101716168335497) (lf 136352864600136) (lf 101716168335497) (lf 101716168335497)) (lf 7449862223) (lf 136905372803301) (lf 3440961))))) (node (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 123159530176596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 270353) (lf 3408255) (lf 270353) (lf 270353)) (lf 3557187619) (lf 66526426882121) (lf 140203907735759)) (node (node (lf 119307817394325) (lf 1884167) (lf 119307817394325) (lf 119307817394325)) (lf 12752076954) (lf 123709890978005) (lf 66527433523256)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (lf 1026937276696404100) (lf 123709890896033) (lf 3293443))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 1008921229322158224) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 12214902838) (lf 46732801122323) (lf 46732801122323)) (lf 11437233557518980268054) (lf 136903762043093) (lf 62129856946281)) (node (node (lf 120407194820755) (lf 12080021521) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 69825498701915) (lf 208915598884972)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 44535120453701) (lf 59930430971941) (lf 3211535))) (node (node (node (lf 7379454313395251101828) (lf 3211625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449485359) (lf 15436906596) (lf 7449485359) (lf 7449485359)) (lf 12544182333624451366932) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 15704342533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953542185) (lf 136904298930329) (lf 132506789224625)) (node (node (lf 1286293) (lf 15302008932) (lf 1286293) (lf 1286293)) (lf 17114325151) (lf 123710025162959) (lf 17114587327)) (node (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (lf 8560226109437932765320) (lf 15638257831) (lf 3277083))) (node (node (node (lf 385031) (lf 3473779) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 12617996333166656897046) (lf 1135037413930598572)) (node (node (lf 7896026202252887867526) (lf 12214255623) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297257) (lf 122060556427418) (lf 2040039)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 13624729795) (lf 53332555800609) (lf 141304224555201)) (node (node (lf 8486322021408760414342) (lf 136352327729216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7315529805) (lf 13282160193960214593576) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034107016) (lf 131955623329876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 1319057) (lf 3539327) (lf 1319057) (lf 1319057)) (lf 31339638579221) (lf 66526963769429) (lf 131407411994799)) (node (node (lf 6789122479188201341064) (lf 16107044871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2072769) (lf 121510733455517) (lf 16712016057)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 12027628456416746422278) (lf 9445746397716005191840) (lf 3449251))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 5839167571) (lf 129758144315562)) (node (node (lf 83418980732527781374738436) (lf 14227767301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282290327) (lf 123709622509721) (lf 13577312605488510992432)) (node (node (lf 2214830107) (lf 12885426193) (lf 2214830107) (lf 2214830107)) (lf 69823216672799) (lf 69825498701903) (lf 141304224653533)) (node (node (lf 29140078370853) (lf 15436513332) (lf 29140078370853) (lf 29140078370853)) (lf 57729796874311) (lf 13134550210374361710628) (lf 3326223))) (node (node (node (lf 368669) (lf 3342701) (lf 368669) (lf 368669)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 121510599237781) (lf 139104396091627)) (node (node (lf 47832447049751) (lf 16643981317) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 9150562459341049888920) (lf 8892402629997261095088)) (node (node (lf 2214846491) (lf 15704662122) (lf 2214846491) (lf 2214846491)) (lf 1441187619047669808) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 1071984270166769830) (lf 3178789))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 14967038151) (lf 69826572574799)) (node (node (lf 18143619768341) (lf 13422362631) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280857) (lf 53332555817045) (lf 2089175)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 55531042021443) (lf 12986944727638820388896) (lf 141303419248833)) (node (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 5436465223) (lf 128108608659625) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 119861129461846) (lf 11611234467) (lf 11611234467)) (lf 53331750412361) (lf 9150666052579047833768)) (node (node (lf 1543675923) (lf 1089553) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 66526426865689) (lf 140203773452463)) (node (node (lf 7969822190145161576584) (lf 16912449543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2072749) (lf 139103322218653) (lf 8523849851)) (node (node (lf 8265006124671490523280) (lf 131952670539816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 118211393167559) (lf 7181475939) (lf 3383707))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 5839151123) (lf 68727060930667)) (node (node (lf 117108525670547) (lf 14630469637) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813353) (lf 123709622493385) (lf 141303419363561)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 17114341567) (lf 69825364451359) (lf 2089087)) (node (node (lf 95119098552483) (lf 138550545711156) (lf 95119098552483) (lf 95119098552483)) (lf 128106595147913) (lf 128108474179749) (lf 3162391))) (node (node (node (lf 1417361) (lf 3342703) (lf 1417361) (lf 1417361)) (node (lf 16040468655) (lf 16644882552) (lf 16040468655) (lf 16040468655)) (lf 120960776315028) (lf 139104127639725)) (node (node (lf 100615582834835) (lf 1187847) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 104576584825608357357961242) (lf 1007715)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 17248559289) (lf 140202699612367) (lf 141304358904033)) (node (node (lf 127004935774371) (lf 116561118134336) (lf 127004935774371) (lf 127004935774371)) (lf 129206509461699) (lf 62129454227497) (lf 3227943))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 1777753) (lf 13503521126143666798638)) (node (node (lf 84628054252200188107210772) (lf 14362001415) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614182553) (lf 68725718605853) (lf 1761463)) (node (node (lf 53330676293663) (lf 128653061865496) (lf 53330676293663) (lf 53330676293663)) (lf 97926681079912863791333380) (lf 123710025179345) (lf 9482770504547611443392)) (node (node (lf 89464347826477860678565896) (lf 15436677192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6375989323) (lf 136904835915977) (lf 3350935)))) (node (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 123709085573321) (lf 109412288176133265261609034)) (node (node (lf 10403094675) (lf 11275378728) (lf 10403094675) (lf 10403094675)) (lf 101167217803412) (lf 66526426767385) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 10200743953) (lf 120407194837147) (lf 120407194837147)) (lf 16980123829) (lf 1135028616763703452) (lf 8523833435)) (node (node (lf 6644097059) (lf 100067638165556) (lf 6644097059) (lf 6644097059)) (lf 8486430125394151096454) (lf 59930430972003) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 48933972369429) (lf 68727060930661)) (node (node (lf 117110136316053) (lf 15301640197) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558553) (lf 119311307448473) (lf 141303419347121)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 12819292335) (lf 123710025195735) (lf 1720444884026638398)) (node (node (lf 125906229436579) (lf 116560447045686) (lf 125906229436579) (lf 125906229436579)) (lf 128107668906181) (lf 1062977070777794724) (lf 3375385))) (node (node (node (lf 94568470151300) (lf 3482023) (lf 94568470151300) (lf 94568470151300)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 1761367) (lf 139104127590573)) (node (node (lf 100615985488019) (lf 11274616839) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719529) (lf 121510733373595) (lf 811059)) (node (node (lf 10805829783) (lf 17046839422) (lf 10805829783) (lf 10805829783)) (lf 5033746499) (lf 9371950412022486253726) (lf 141304224751841)) (node (node (lf 100617059360931) (lf 125357211287616) (lf 100617059360931) (lf 100617059360931)) (lf 128656686538946) (lf 66528037642313) (lf 3195179))) (node (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 48934106603545) (lf 132507192090799)) (node (node (lf 88520954929289) (lf 15033171975) (lf 88520954929289) (lf 88520954929289)) (lf 1564843) (lf 68725987057693) (lf 8121024600)) (node (node (lf 87045020344130017658339344) (lf 139648178307096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125908377215173) (lf 141302345490593) (lf 3195139)) (node (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (lf 14027448523) (lf 132506789388489) (lf 3506497))))) (node (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 125358553464916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 401425) (lf 3441023) (lf 401425) (lf 401425)) (lf 3557187603) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 101715094446217) (lf 1884295) (lf 101715094446217) (lf 101715094446217)) (lf 1581237) (lf 139103322218715) (lf 66527433523256)) (node (node (lf 123708011454623) (lf 116559507521576) (lf 123708011454623) (lf 123708011454623)) (lf 1630279) (lf 141302345375905) (lf 3326211))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 123159932829786) (lf 3288703013) (lf 3288703013)) (lf 1080978823360086160) (lf 130857723322570)) (node (node (lf 29139004497941) (lf 12885991488) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835849238) (lf 119311441764505) (lf 62129856913489)) (node (node (lf 14698143899) (lf 12080783412) (lf 14698143899) (lf 14698143899)) (lf 69823350956079) (lf 53332690001999) (lf 208915598884956)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 48933166964805) (lf 57731139018789) (lf 3244303))) (node (node (node (lf 237585) (lf 3391851) (lf 237585) (lf 237585)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 12544200348022960848916) (lf 110016382146554406048989228)) (node (node (lf 1237015) (lf 15704563818) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 136903761928345) (lf 141303419117745)) (node (node (lf 14832345237) (lf 1884177) (lf 14832345237) (lf 14832345237)) (lf 9371810785588483047582) (lf 140202833862871) (lf 1153061708313116862)) (node (node (lf 6641602578041397330052) (lf 15436529718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8560262138234951729288) (lf 16040911015) (lf 3178785))) (node (node (node (lf 385055) (lf 3506547) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 12617969311018801217558) (lf 1135039063399366828)) (node (node (lf 7896026205551489900678) (lf 12214919222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184565) (lf 120960977551514) (lf 2040023)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 111063963566275) (lf 12986944728738600517712) (lf 141303956250849)) (node (node (lf 8486322024707362447494) (lf 138551351017536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7315497029) (lf 132506789404901) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 1450129) (lf 57349) (lf 1450129) (lf 1450129)) (lf 1387139475112869924) (lf 53332287332377) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482925) (lf 139103053766813) (lf 16711884985)) (node (node (lf 123708011454617) (lf 125355600674856) (lf 123708011454617) (lf 123708011454617)) (lf 113812943986883) (lf 9445746397716005126304) (lf 3482023))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 6107603027) (lf 130857655943338)) (node (node (lf 86321931657363) (lf 14228168788) (lf 86321931657363) (lf 86321931657363)) (lf 855785096552431766) (lf 136903762043081) (lf 141303419363565)) (node (node (lf 1946378261) (lf 12886089792) (lf 1946378261) (lf 1946378261)) (lf 12953575607) (lf 69825498701855) (lf 17249050845)) (node (node (lf 55528894308389) (lf 128654940913716) (lf 55528894308389) (lf 55528894308389)) (lf 114912455614661) (lf 13134568224772871192612) (lf 3195157))) (node (node (node (lf 630813) (lf 3162479) (lf 630813) (lf 630813)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 121510330671253) (lf 132507057873069)) (node (node (lf 84022336846697872777953286) (lf 16644087928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279119897) (lf 9150593986187843141784) (lf 9445818464107209818288)) (node (node (lf 2214846487) (lf 16107044881) (lf 2214846487) (lf 2214846487)) (lf 1441187619047669792) (lf 122610245099727) (lf 141304358969585)) (node (node (lf 10846892702916925472774) (lf 138550679928886) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 58829979623499) (lf 1908841) (lf 3195173))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 122609976533143) (lf 69826572574767)) (node (node (lf 48929945346069) (lf 13422878792) (lf 48929945346069) (lf 48929945346069)) (lf 106115288604825) (lf 68725987057755) (lf 2089143)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55530505183301) (lf 123710025212121) (lf 9482770506747171700928)) (node (node (lf 57727649128487) (lf 119860189937736) (lf 57727649128487) (lf 57727649128487)) (lf 6376005711) (lf 136905372803303) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 53331750395977) (lf 9150666052578913616040)) (node (node (lf 1812111379) (lf 1187973) (lf 1812111379) (lf 1812111379)) (lf 1387139475112755220) (lf 66526963769417) (lf 9372026984762366017742)) (node (node (lf 7969822190145161560200) (lf 16912539772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 2072733) (lf 139103053717661) (lf 8389615723)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 127007486189767) (lf 6778806339) (lf 3178761))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 1450157) (lf 125359358771296) (lf 1450157) (lf 1450157)) (lf 6107586627) (lf 68726792478821)) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813337) (lf 136904298930389) (lf 132507192074449)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 106115691372719) (lf 69825364418639) (lf 1720444884832075870)) (node (node (lf 125905424130211) (lf 139650057355316) (lf 125905424130211) (lf 125905424130211)) (lf 119311039013061) (lf 130307497435301) (lf 3211543))) (node (node (node (lf 1286277) (lf 3375473) (lf 1286277) (lf 1286277)) (node (lf 11745452199) (lf 16913318012) (lf 11745452199) (lf 11745452199)) (lf 118761551593620) (lf 139104396091621)) (node (node (lf 118207768879251) (lf 1187975) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 104576584816600607743361050) (lf 1007699)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 17248559281) (lf 140202699612319) (lf 141304358904001)) (node (node (lf 100617059377319) (lf 117660629778496) (lf 100617059377319) (lf 100617059377319)) (lf 129207314800843) (lf 66527500738633) (lf 3309863))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 53332287348821) (lf 132507192090855)) (node (node (lf 84628054252196339615170568) (lf 14362402902) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7084382990303170461848) (lf 53332555767885) (lf 1144050660230742198)) (node (node (lf 35736342732825) (lf 131951596797976) (lf 35736342732825) (lf 35736342732825)) (lf 117111478853827) (lf 141302345490649) (lf 9482761497348356702400)) (node (node (lf 101716705222823) (lf 128656283091016) (lf 101716705222823) (lf 101716705222823)) (lf 7449731147) (lf 136904835915945) (lf 3375425)))) (node (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 15772016811) (lf 131955757547606) (lf 15772016811) (lf 15772016811)) (lf 132505178595529) (lf 109412288167125515646877738)) (node (node (lf 10403111059) (lf 12080021509) (lf 10403111059) (lf 10403111059)) (lf 34638441930775) (lf 103971162662587912732344344) (lf 9372026984762097385646)) (node (node (lf 10537361555) (lf 10201735192) (lf 10537361555) (lf 10537361555)) (lf 1135012671294636188) (lf 1135030266232471708) (lf 8255266907)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (lf 8486466157489772093574) (lf 57731139264549) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (node (lf 1941677) (lf 136354475212896) (lf 1941677) (lf 1941677)) (lf 51133264076821) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023607) (lf 136903762026649) (lf 132507057660081)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 12819292319) (lf 123710025195727) (lf 17249067231)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (lf 128106595131529) (lf 127558718357668) (lf 3408153))) (node (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 52232775720983) (lf 1135039063399416036)) (node (node (lf 118209782145171) (lf 11275395112) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 122610245001371) (lf 679987)) (node (node (lf 12819112095) (lf 92369177608216) (lf 12819112095) (lf 12819112095)) (lf 6644359235) (lf 1843297) (lf 141304224751809)) (node (node (lf 127005338427555) (lf 15436611648) (lf 127005338427555) (lf 127005338427555)) (lf 5167996997) (lf 66528037642281) (lf 3178801))) (node (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 7084346957107568115856) (lf 53332287348809) (lf 140203907735783)) (node (node (lf 119307817394327) (lf 15033491552) (lf 119307817394327) (lf 119307817394327)) (lf 1564827) (lf 68725718556749) (lf 8121024568)) (node (node (lf 87046200935750735069642768) (lf 98967321215016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 954873085387358340) (lf 123709890961617) (lf 3219847)) (node (node (lf 101716168319113) (lf 139651399532616) (lf 101716168319113) (lf 101716168319113)) (lf 14027448519) (lf 132506789388457) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e207bc47501ee03d401d817b126613044a04b758fda1c3c4aa4b518fda25545a882f105ce248c0d7892696a31fb44aa81a71516248c0d78307124d2a2e047808b041a17dc4a44893951620f23f6c4750fd921d643a870305620afc1698893125521d6047808b0b9e176443a89229127248c047808b03b6080a3f6c1a7011e022c3f689230dfa173c43ac20d10770ac438047ed8bb21bf23dec1ed06991dee5ba894c8e2312c4253893316ba24da1b7c36f124606bc49388750e211de6048808f0c6218cc5a84711929a0c4c5ba45a7860e24ba265c75b0e650dbe43081a7129a16542cd847511aa224c047808b010201544a485a712aa17dc103820d039a076c158871105e20bac17a892b125e249c48f81ab03620a0c5c289510cc218cc41d836915de24ec06484cb054a0d6c21684350fda24dc001879509761de43de89330ef62e041b7879895df12bc252893306e224da265c91f08ea0244045845d01920a9437087f30e2e1c7c3c88959127a207c39984670a0e142c1c383c5099520ee41d880f08ea16a42e98933097612bc49b8aef12752e164a6859b0122023c5bd86d112ba19a438d832515930a8456487f08b4f252441d81a7129a023c04585a7170a08341588b8b88ea1c025c4c091011e18c431b86d30ec625625c3c5950c6617442d44b858b2a173c2f985a90c6625425c1c6f312550eae23383ab01ed2e060bb80a701e91df6438877c8f371e6c0354b7f8dd625722d3c4750b4e1bf25bec6f112752dee048808f00aa19fc56386650d992de6186892e96ef0a0c1514b7596b225625b9c2eb04192dc6047808d05920ae45a9892e95df02a45774b6f925e0c744934b6d8dda24ea5b5c313124d2da637a892a958f02440478749158d1e663cc805096cf2574335895096cb082c5b1c1db12552d8621680a908852d7e2fc82d712452d762eb83710b512d6e167870096b31c5c31b872496af0e1c1b483c496ab1e2c43a872495431dec5504b53867224aa546ca8d10212d46369895086730ce41ac48538b522a3441e47ab80d619d43d5882b10a52d3e1b1838285bb0b745a6c1db04152d2e34186d096930234048893b128212ac2c84b478cfe25225a2c055012219943694b4393ea176c4c8450f8a1e01725a0c685083e1b4259fc2ef031e045259ec4c30b212cee38e873a96730b243804b3784be082a59ac71d16492cce36982550d912cc63c588310ad12cbe462863711792cb6122835096570c9439c4b29902a16bc3c88840963b2b4443948cd963a2332593c529164b0c9439d4b239596118a590c86d10392c7e4418818963b1b9446043f1838617fc2dd43ef87de0fc2416c39907911eb6416878980d61e243d64b1b901e21dc4184b1985060a4a58bc12906091f6e3c987da962b192c3664b1395a220e2588cadb15852c3e1be85b8961b2a2c3f24b0b95162042584c5290e752c1e57e87d8960b097403f4b03902a1c9c3c8887c96031f8c3fc43f187e21cda57fc30b061201723f1c8770fc52bf643b883a95f7196c02e47c1906e1f02564cac90e712be63f688830fed2bde0b6834687f71cec1fd87388f8721c43e14af588c60fe439b4af38cda1cda578c27d06b12bbe216844495db19fc3654aeb8a9e0f5c2744ae990ee21d2573c4ef15cb1e2c43a872695c72a6c3f04ae187b213a256fc50509c91fae3c987ea95bb1e4440a4adb888a2b6641f885d10252b5e40a88370fd12b5643b880e95a72ae43f34ad191062202567c4ef0e4d1f5643587d4959b0df41e54acb903a2b264368886958f19fc3684ac588aa052402e4ac386e216b2560c1490a3503b61418881110e1e543c687e10fee1fc4148834f01da0a8a55fc5bb157b196402e4ab386fe16fa558c2210c5d2a8e2ca86370c391e963d28a3b0e2e29044a088bb15461e9451d8717062a2902548ca9100052a9628b805c8f4b1e945588a408f4b1e9410c8941117601740a48aa50f4a087c110894111fe22ec38a87191486289c1ec8ab3002e2aee09484e495731e3c41f4ab781920a8a55ac46508862abe5578818954b1e9410f894111fe0c045528a431562290438c8a2709d22ace2ab855500fd2ac63d28219128222ec5514aaf8f2a2032555c5c10b72180c0e34a9d800606c454e4aa58f4a08644a088bb0e2a2904551c31700b91e9647f89411546290c55587a50c5e18a455288bb0caa290438c8a2707ae01fc556c34306092aae5518a43154a0d141824a99862e2a62551c71514820c5c5514655862e1952552c94111fe22ec09d8aa5024e2aa43d28aa314852aa6314823f00b92a9e12e81a4954b289c38c8a41128222ec09d8a989547250445d8715153229023d2c6910d1e01fa3cdc7a50eff01443bf879a95431de40014a9f87b218b254ec0510ef221bc3cc4a9b91061fb254cc31500b9195632a805c952f0f5c2aa84e0952b18f43924a93871e0f4c1b34a9180d61df443887a4951f1e940354a8d8e462a2e3c6887895130d8c3134a878ba21bfa542ca6f0e012a0654089de95070afc3804a818e020afc4e34a7f859226e253ec47514de11441be8a7b94f6285c24b89ec94f7120424289f094f326ec24289be94ef29d44dc82c9133929d615c82bf133d29ce52a8a450ba2294a538ca19090228da537ca6f14e228042408a0494e3123423d8a1694df283c5108477147d) (q (ReplayFast.packedGroup 6 0x2dd638a8091011e2dd25e9cacd12652f4643f87eb051d215e440888310ad2f3e34f8626979b24ac4ae8715125e2f2e3ca8b24979325242578932978f024404585cf0bb20f2c1be8944978b023404582b105720b0c493891f094e2f0e05e811697831c54047808d06b20c845dfc7950e752dd636986d10c6219a43918b1d0e6d2d76048808b0b9e175c5ae479591021e545ba4bbb8ad21c9c3a6cae910610ce6047808d0e9a0ce25d9c497175d2ec614182909703106424b856696c70a0c1474ab5811a022c15882bf05aa24ac48f80db094e0452398c49b16f5151e0298ab50e62151c2a885188e632e0455a89370e6225045d8895116c62eec5d94bbd864a2da25ddc5cf174e2ee624686fc97671934048808f0e5e1b4a396c091011e1b4439686cc96c72e9c047808b091a1bf438085cf05622ee44a285d70bb224cc4a489230732082c5d98b6297730244047807100de195c36686f10d412ec63988ab512822ec45b442998e360a625d8c93717622e9a5dbc5e90d3d2ec62468bb112662ecc5dac39912912ece048808b0dfa1c042e782c3079212c448f4bb1891a2ebe2ee86fc895f024404583990bea12bc1e44bad81520a4a5d5c48b175310642b34731956a1cc45d3c6e712a91fc643687f0974b08843164b9f835e0a3c5698ac28e6325745c08b9f124e1cc45bc42df81b60b7c08a4b9d892a1c0a5ccc08d01160ac41678b9c8e632ad429e893d0e3a24dc21785730ade2e0429084eb0122023c1648b990f2a208c44084d30e6e0f3433487310d9e25443358ba38c4e25325cfc31317012e665cf8b9897430afc3c64b9f901a0244046808b0dfe1c042e7849112660f241e5846f06d2043c0518446973b247c06d8114973712545bd4b998e02125448f4b81956a014c28f853d0a392ad649b807100da24ec5c08ab50ab52e0649b893b1702250423b86e30e7e1bbc3a289551256023c046883b06b22a0c4974b9785721c025c2c81f106e1fca07cc08f011a03e2598c81b10ee2182407cb31101d2abe2318aaf08812e0649b893b156b15bc55a878b170a25545c0892e972b023404582b105aa045448f4b93968e1b425c2c93712761e2c4aa8ab50a4213ac5c2891f127611ec5c8c6fd0e02173c5c7c2d712462d444a44b8d8dde24aa5a9c08f011a0ac41618b5297131cc43694b8588f610b4048808d0116045408782ef0562028c4918aef101a1e5440c84630e060e1c2e785e3107d2e0623d808d01162dec48f883b02292dee16a870096eb21cc3934b6581522bbc406879510321e3a40ac0c902f6119440c8795105e15a23c8c8150f221fa41484b298dc6255255ac0c7126e24ec29084eb011a022c59489270f16255423d8ab5014602a45abc91f1076045a594c08d011601b446b8b571652255437480e705da045a594c0c7127610b4048808d011601b446b847b08ca20643ca880d08820da459480e7022e0ac41748b6496530da449d847b05b6004c06a891f16ea2dec4998371128a0a740e1892305ae2ca25bdc091011601c446b83cb0786173c1d08b5f0e052dd6048808b05620b645b2c7031246173c2f18b5d879624ca16dc08d011601b446b80e301d20b6c08b4b57818e24ec03688d70146026c07486e912aa11ec55ac42d15692ca62f1870296230324232483f879224ca409c80d01921ffe3ca881908c912ae25582908d5b09a4356478f970211923bcc6690d991c46216844085cb023c04582e5169912ae58f87e0853319ac39b410996ae118a07bc03b129a165423a80a30532247c07b89590e2224dc08484b3098e24ec499842d06e21114409878f107e16bc56186330b9e25443ad87788213253401d8299123e1c4449b80a30b2a11d44aa8109128212b4261893b126610b42eb8371162104264aa8299123e11d4084893b096212aa3c6c31d125d04262af89550532247c388845d0992253414c891f0e2224dc21680a30212166c23a8091011e022c46b8055112e1bf42e785d10bb22a2c4a889231292082c5bd819f03b625740e4892b0e3614a4058801707260f141b48445101a1e5440c888108ca2c2414f87008e2311d438840f78b2a11d438b863701ee24dc388c4bf097a2554255c9330bae1bf207bc47501ee25542558941095a130c49d8933085a1ffa255c47509f21c8c43c878d102220f45778711127503de23a80f70956131c4a0893b126613e41b88b2915df10b422144ab81ee250423a84a515de24dc2d784f909552d46047808b05620b0c5b2487580a621d2255cad9089103de25580f7127521d622685188ef70f742744299929a0a6431b895906260a643c5895501d6166c23a805500a6225c49380c1059e00440e48707129a18cc4a885cf1712252443a892e85331e2c4aa803b08ea0a645ad8926853325342ca829b05322a2c2d5883d0f1a21e43bd831d125e0b543814a8b811e022c2e785d9041a248a3ffcb5d06e22b6a3f6c6e712751efe1a787938f261ffa3c5c6e512910dbe294873681f30cd41ac40f788ea130425b8933126e10b41b88adb0b5d00ee4a681a706de1e2c3df87ed12aa2d444978b751516248c0d78927053a028c189803b12b224ec38b863701f2247c16880f717030324546c6e9125503e623a84bf098a131c49b8941126610b41b884f9151a111201dc475095612bc25989411266247c0bd803b05a2) (ReplayFast.packedGroup 6 0x151c0488081011a014c0a6851b0b221474275829e90eb13ac393485b8c021e9a14fc93b0a621cd421989590e321c9c43c887310da220c40e88810e76216c499829f12aa1dac3748bcc853f12142328701053e2e0c4a4485b8f4e20d62f589488ebf173c2ee87a712650536397814c8d3b024404585cf176a0f220a6c78b12aa0534040893d0a8e0244046805309d616444a085190ebe254434e8bd90f4f02440458acc8ebf02440478bec8d3b173c4a485eb0bda24cc4918091011a16444a08497011e1a744ae871d0a4a2e0441a883711161c1c39d82b105a60c845f2469d812202342c889410dda1bbc49d892b09021d7c383469b90ba216a0a6c06f00e2053434d89550dc61b9434f469b829a01bc03887a70ca21a74375869a9067045c48f47a7829a25443348081127a024404584eb12922f744ae87a7126e10bc43a83691066206449983c9070e0e6449d847b0a622aba40cc5dd103121d62dc88338b9e17ac499881989221bf23d3c71d09d614444a085250e6e2204441882f170224cc2f58b0e85b70b6c493414d829a19dc4a4478d8bfa2c3a3adc6570122023c3ad87038bf61b4a0a6c6570cd2020449e8091011e0234045805309d6253438f814d0bce19fc2dc86d312ba1d6c3b1876112aa24bc4a085190a4a0df422787371266220424b8883105e15a40bd8b56829b195c04085470122023c046806f00e21a843a485910da625042e785fb0bfa17fc4aa89331246125c1898927059a1c0a040c54700a602042af8581029a24ec5a484a1095212b44aa89370a3a1e9c2c084a1126e12a449984ad123e0eb43c68945103212a44998be7095a247c1d684a1173a24da40cc06f00e22064378869e90330eb4048808f0cae1b4c2e78b9c8f4f255449987a70b9e177439689508f4f247c4aa83ad17391e3623a85d70e0515be06482bd16220c945c282a2829b05344aa8053010212dc28e84c5123e24dc49e843308ea13ac2b7895d0a622d945b5456f9652053649e80810b02014c0a6853112ba15bc28e8b8d127a14c44ae84750e021d7e1588b711742249a382c7a700d515be49e814d0a622574040858108ea12d4048808f0ade2d1c1a586d08adf24cc1d4cbaf12a1053623a814d0e010ce60978118829b05344ae80810b0211d449e84eb0672144449b83ad123e130c49982b10e3a10cc047808d075221b4443873b06420d64497841985922daa1d4c811103a110423183a90df90eb616a82cf16dd0ce615880810b02014c27589590a3a12e45e0891f05aa24ba0a6c0810b02014c5c5814d0a3a12e448f82d516a624ba0a6c58105622dc44938475174224ac19c892f05aa247c261893317ce1bf2040c475127a023404580531282146428d88750102053408684bd097e0ac44998955075a25745f38706875b12fc4aa84a7127612f44998475075a25442ee8706875b1c7427584750866148c1d687370cd21cb42e78704875b221c440886d1106207441784630e0e0eb42b3414d928211d4275891f029a255425d84a5126624ec20c89490eb6024404785ef17111066291843312a210642b3883310da20743c7414d829a257448f844b128211d4275878d094624ec21985230ade2d6c436892710661d7a3c6c6f90dda133a0a6c91f0896250423a84eb0a4a0534251893316b6249c3af8835106e222c292871d0e6e19a43c68bb312a11e361a5872c8ebf15a40bd878c829b250429286f9123e11d449d84cf086615bc4368833029915be048808b103a118c1c383c50697173c37e414d8a4a2fba040c0c717ba25742b7871d0a4a11d446a808109d603ac25384bd097e24ec49989550866119440d8819103e21dc4418837104a20bc44584d5170215a42b38b090e6e2544096814d07de19a4126872d00d6173c3d4870710a20d2c3e5817c8adf2f744ae871d0a4a031c23a806d11ae13ac48f8beb1276039c21984651032207c4418837105e222c5f78955011e02345848569064205ec497875f0add2fbe2b48b5b02f62dba5f5c4a517d625525f6c6570d9d2fae48f830d0e6224ba5f4c2d716a2248a5f3c5cf0bba2524563895097cb0d644974be3906e20d25f0c01302521dea5eec6eb12912f6e240870097a7023404582ed097e2f0a2a3cbdb0a8e2ca22b7c2e106b1151e2b7892f060e151a5a2c7190e4d151e493856f125e2f5c49d8b4512a22f6c2a3808f01162f4c15882b9059a2dc449589230ae6250424086fd0b9e0b744a44bd38122022c3808a870dfe11d424289450b9e2f4a2b7cbd712762d144a885470ade249c1648be08adf2f5c49d8b4512a22f6c2a3856f0a8225042408bb30e621c04499891f097a0b6a2b7cbdd17ae24ec5a289510a8e014c28d856f05b62f863808a870dfe12144a285cf17c224ca16dc2bf05aa2e54495891f01aa02f416d4b4597b61cfc5ed8b4517192f86048808b06fa0f2c23a84bd17bf1c0416a891e968b151c5eb893b17b62f745ef892f0122023c3718955168a2f843684b458cf22f8415f8091011e022c5a2870108ea12145e94be18b9e1bf437f8485058224cc305892297bf0cd4047808d06b22f7c5944ae58e2e2b925efcb470562024404786d10b9e2f7c49984850e052f7e2f8894897bb2f5c2a3807100da142c288855897b72f5c2a3807100da156c282855c97b32ecc4994bd78de225225eac5cf0dfd))) (q (q (ReplayFast.packedGroup 6 0xe400b4037806e005a019c033002d01de03b8016806b00d400b40518fea0142001c7f500051e16415878480d72144035478790a21e1a3c1c8510f051e0643587808fa321ac3e847b990d61ee23d8c86b0f61201e43888068fbb21c43ee47cf90e21f3a3d7c8710f5d1f4e43787d28f6b21bc3da47a990da1ea241bc87710c1209643b88248f43220c3d048239106208a413c837104d207e41b881e8dc321a4370485f90ce1b823d4c8630dc11e8642f86e08f3f2194370406b8f5201aa028c7a100a11e763ce80508f0f1e7c02840038f0e000a3c2c78500051e0e3c180028f031e0400140ed856e03b25cfc5db173d2a165428a3e94fb1be453e4bd785ea2f5a5e0c2f517810e362408b3881a300b4068426b810e09aa0bec08502f905fe042817e815b007405641b3803e06ca067c02d019d073e01781ce86eb00c41c6403d80420dd200dc01b0079106e044841a98271c5439c4aa38e2e2a8a172c5f705c90e8601c83a0873700e41cd439f80720e7a1cec03907390116019804488570244215442581221092214c0910851109e04884268183009406040c3804a030a13fc08f04fd06460468190808300cc0204195811a0652021c0330085038601a80e081c700d407140e7806a039a072c03501c9079e01b81e683c700dc0f140e9806a03a21bfc02906fd031601280c48503023c14041cb804e072a0c9c08d0325079601b81e483d300dc0f4438380520e0a1c0c02907010e1601483848393009c0e441c7804e071a5e6c02517992d3e0148b4e982305ec163834e981f052428f4c0d807e0452605c3d709c130261eb862c90af215c39c4c07881e10043684c058d96100c3694c0387ae1a2c3134c018c5e189c10c866697ff00fc1e44bfd87ae104242ec2b7156d212642e884897f700fc08b4bf9851e1f9643687e4908f21dc4234bf7886628025fac64f00b91e8e3d1806a97e7093412582a096ab18f45aa4bf18a6210cc2314bef8e2e2fb631a872497d713bc5014be795d2206a5f2c3090cc92f7638a8b548efb1df40014bd98dbe2c425ebc60d098e1c4a5e6c09d0272030a5e4c03f02192f0601f84c702292ed638c84ef0e452ea6064896897472d544424ba18e2a1c925cec43314052e663b684230da12bfe49b88af15fd2e36182813b1551200e4378802971317543564b85847e04ec02e45398a721cea28ac51500b9149e293856b07da118a5c1c4770e212ace55980290b7d218643086e0970306dc2dd4b05806e2c125bfc2730d0e1b425bec0250052115a5bac7eb05212dbe489807e96bb1b8c3768a2096a3165452847a390de1e8a598cad3051d213e1b183dc902300940a28afa8e5b1b845988462821325245bf8949021225643c58955128a2c5404084eb0e2a1cb44a08505126e10b423d86fd0b9e17442eb85d912a224cc4918b290e4621e4436881108821c041b48b5116ba130c48f472d82121e2c4aa8949128a2c5422e805309d6157c24085290a3e1cb437e481d90de213a396c95912aa1cd4047808d011601b446b85cf0ba2175c2ec89511266248c5ba877105ba24ac38082b10586247c25e8b6e82131e2c4aa8945162a11740408091011613ac283850b128229bc49b842d12922df42e785d10bae254449986eb0e5a257433486770a52253438d8737110e21b4408881d021211025bec0810a1624dc3c5850712822ee44aa4b71870e2dc23ddc06b019e1ea442887ba96e3031c2334b6f822a045c04d80e896d71c5c31b872286df1c541b74b658e2a1c8a566c5291599216e25d885a96af18f41b88b0b8e462c2c2204b5390da204241ec86d10792d261928b4695f30d3c57c82a2968f0a0c39382b30fd92c565eb893a958f2504282893690eb2c544a2483f8e2a21d23f6c8790fe20a8a06dc91f01b624aa397c4750df9146638d8738829b1c5439340818a8e024404680530102053428c851d0e5e16420a6c7ed029a251428889410f16255441f89510ba22524378893d968e24ea41fc94916fa1e2c4aa87ed0a222504240834b0f1625543f685111282120449e8523086625240a6894501020244045872d158e19a44ae871d0e6e221c436881d08c61bf41c385d7107d2d1e24086fc959b1b8c4ae488188fe2ea23f6c14d010224f42a38091011a014c275851b0b222b344aa88810fd92b365668b4712762f145b44b47829a251404080530a36151c048808d0b222b3416d89510ba22564275893d0e3218f4391887910da2074158808b08661bf424284891266247c08a8117018e113c05e83c3124e0e1c1648469125e14c43ac895c85b71db43b3892f12aa0b2455a82da959b151c0488081011a014c28d8591029a24f42758acd16922d1c4aa4b49928a1d9c44089511276174c5e44b47959a173c2a3809101020234029851b0b2224f44ac8719029a251404584eb16ba175c543844f126625444a483c90eaa0e1c1cc895d127614c42198b290e4621e4436881d08c611a424480c7021e247a594c091011e18c431b86cd0cee2532566c5470122020404680530a36164449e814d09d62b3449d88810dfe2552440c43312b21c644a280550ece1d444a8866712ba18f4298872310e6220c411888109a61cdc14c83cd0cd22e8a566c6ff174d05365eb814c955f24ac5e286fe91ab2f145cc892a853f1274383414d829a2f744ae414d927a) (ReplayFast.packedGroup 6 0xa40138cfd117e17fc2df4cfd857233ee2eb86fe99cf00a4012850b08b12a461778ce687130e24548445b8012001c0028883096e116a571cae3052132c62628cb098b314ac62c4cf98aae138267bc009000e0014375885099eb049c2724cf3860e2282678c34f026604c45774775861a1dd2677c32b17e61ce2676c21f0c5133ae132834c99d30c9415045a195d21c8c56a88370b421102673c023004e09f41064c9b8b2e166455046db86e22b0c14986db19352cc65988c3e99cb01ec1ce44ab885a11f405484ab1621338e23e856e98f3045c089815d0325203e1e38c7907951d3623b817b101e2d822b6c17b0ada1d343954ce18f4221ca66fc40709cd05860b0819299bb0b5c3804cdb8942115266cc65300b9335e02d866499ab181c1e54cd38246139a668c42d08fa02a43c88444999f108c1e443a186c20e82666c4230b25332e3728a5899930c14118831e998f08c41824cc5838616ea3f6c32505061fb45d04cc38baa165433585a917122bf442c4cc1907a1f942d58cbf8dba0a3a463c7ad0a0a31c427288c709cd32f60b081908f3f1e7c2d4486d92820034005886c9977166414287a8953b06ac54e4cb98c8a1c92070c16301c132de01f83c6996b176437f4cb3801a003c01a4cb1831e045a657c5e30dfd32b624e8487144114ce2998736995710bc26a4ca9892a2d6a653c47b189132962e8898e833306640d94ca38c7a1aaa650c8731046134a42fcadd10bd327e0c7858c993b0ff421343b187620d841c047ad8a0a115229dc7ad0a750e6e1b284050735326e56b844499330a6452845458a9215146234c97970e2c4c14c479f95721e7a64ac66f0e71324609f85928a8f151c648445b804a00a4457851108b5151e04680910a8e164a649c51108a90b7e0c784ad05bd324604680910b21323e018802d08cd323631985a899170b3416289e4991312a42888c5c990f12d42828c5c8c83190439242d185a205ec1a84c8586c60e02641c7e5052132062dd85c10c020dfa63fcb0d052131f61be845698f71b9437489c698f30ffc214417d82fa138263bc7b1015931d60d0862c98e7179c32b85ba8f9729742ca8a4a82fb059c273406b82fa01ac3e54c71827202740604c6f87d21dfa636c9270016003c006886298d712045124beb89f22faa634c143022d20a658e873a8a07140c3c3882898cf00343fa4c65801a21aa631c49b16b531865cb88a28ad7224c3924435812a10d4232427b84f61b4a20ac4150ad5317e1be85bc98bb0df42284c5b86f6114262cc1510ad1315e21880a508852bd629b8af498a714b46294c558b32165c3be47b98a5231220fac42d1449020e041808703e903461518bf30f720342629c3ef0acd31462468700989f165450e4c4d8152304458082909897085c3144c49885a1192623c00f001600da622c64b1881310e32985c09883179c2dd4c3f835e16c25c2c733170a139261ec407109d1e0611d81c689ef13ec27b877e88932b5c224441789ee105a21cc4390f0130ee4a389050f3530e62f189f2874f0e9c1d28566882f105c2b34c37859a1c0261ac5bf0b7208f40e34c3388120f6a618c01d003e0a4a01ec477085a221c4458b53164200f43d448038f262232400c5fb0b750fb62f4860113e90f8e179871286bf0dec1b34089811202142b5403d97c6118c2b3835f07da11041d283e3007a200440183748f731ee43824c2f906e22121f9c03107e60dd40018804985b0dcc2204c2b98560b4c164897e9857260c166899e985330a416082cd133930a64bf82b91301309e6138c29144e14c450b4c298a4a14a450a4c27948628942918a34984b28fc2778a309847100420583c8984308845c64c1f876e0ef43664c1d90d621dc541887092bf257c4c082d712c5257e16182c112bd306e4e486371389306652785d91335305e12d825f034930561108bf50c51246e5fa8626922f1c6438b8a2c921f243c489ca610c6e293a487ca611206293a07bc0f71289242e5a889078c6e16a2481c5950b5123be4778a5b0c6e292247fc40f0d3e01e42ad48fb804e009414e48e380ee01cc2ad44998932238c24b849d12dd238e4f8849b12cd126651f8979093227ea46bc8e311ad23de0b580e891e717542ef8a4a8087022c02148ef8c6a18f452348e391c6285c244896e91d7115c0a384509197151c46548e7845a18a2471c481093625aa46fc86d0902225a46dc3631801235e51f8a21090625e244ec9a9134a12044d941a183422272468c5df0dfd232e26c850d04660172463c3d909b20e0422848b787b20d9a119c627046618ba44ec22f038d005e4658016912f22cc46f4883915e236a43bc8a711ad21c6452888290df234443b486d917621c2435c8cf10dd21a6469886c90cf231c4354865915621a2431c8a110cd218644c886490a3230c431482b917e21823fac89d10a101fe45b882a808b225c3fa4033804600ca021c0230089010601180408057008c021401b810600ac00d400f801e01fa006c00d00fd002e005807e802f243c00b48df91ee005a46dc8f3002d235e47580169107239c00b4877922e005a438c8ff002d21be489801690db246c00b486b9216005a434c8ef002d219e471801690cb236c00b4863920e005a430c903002d214646f8016905723ec00b47f591ae005a03ac075002d01ce03980168073)) (q (ReplayFast.packedGroup 6 0x10de21b8438862f0c5c18a8514862f1ccc18b8a90989b108c25a8588988f24ac006800b001e21c23b1c76304fa1b4a2b1c5630e4e15862b087008ac721fc3c987010ac60d3a610c73907f603341228a8e982b108c3b685928043008400f85b097eb0144426864697e7168c65f4b8d99be13920bcc477015605e458d8aee970b247c006800f001621825bec28305660a820bcc17909f615a2596c145018115161de837e800b00142a24afb800a32ca56dc00519b12b160028ac4958700145c24abf800a311a55ec00518292aae0028c2080eb001403a48e3800a238a48dc0051235232e00288ca80e700140394035800a00d203bc00500ed00de00280368073001401c4aa5800a2a92554c005157914560028514953b00145c64a99800a2fd2548c00515f5143e002850e91f7001455f48d3800a2aaa02ec00500b9233e0028aa88cab001432a48c3828a115245fc71d0a621cda45dc4bd0181198611f8660916712f408748af846e0a02455c0051531229e2ef85d10fea070c41548a58a52159a450c37306da2a7244cc6770b9922560d582850525224605485268ffb1304685470f8c121c4a36ec68d19d91b6e358858e8a4f176c1b88adb075513de0d88296882f13d4393438b88660e2a1d5c1af0db61b74561438b8a6211921c4c6f30c210b66194879a84931c74298873a848310cc2918464800b001437988c2833710b4233415389c203d62078626819b05440a9873a80ff11ec38040298e4a009e57487f8804b0b6414e40098492002200cc19b1a1d0026120834c800f073415340058012001c002801910d62a4445388a5005211d45414019805200644508025004e1c3c14e40298052006445082b111f500a60048007000a341c4358019114200940048007000a009c14e807f11320ba43fa86ff0bb200a445f407f9522229c0048007000a2e6c5be405789e22d12011c42f09e2110a00cca91114e229467b88d3064a03341c48019111a1e4c6894019819a015c44c8023004a22941418c9311662a4445382b319ee234c19283890546031c0878171064603d41d588bb0a5222544488009000e00640028b270e7a1b5c38a871d17e6344c437807f0ff61ff467387e516422f8c457838d08ee233c293856905ea2a3c3fa8d1109ed0e260668c9311660eac45d8cf711a614a454888a7114a0c9402b889905060acc01280230012001c00287f30fe2313440f87fb110e21bc593871d00fe339c45784771a1a3122066cc9311660eac45d8cf711a614a454888a7114a0c9402b889905060acc44a8891004a008c00c84751a2a0e3446784bf098e22bc455842d07121fbc3f987f115aa1f8c40f8be30ff6221c6788c490716105c113873d018e03343bf810d151e05c45964389914a0a0c02b88991522229c68a8cf711a60c94159802500460a8c063810d02e20e24446879319f90e2654883ab1a2a009402b8899004622941418c931166229c1598cf711a60c9415180c7021a05c406582a1064622ec1c688cf097e22bc21684c7115611d429488951122006439e8bf319fa1fec3f28b21051e0e2c23181970711345664988b3075622ec54888a7071a1c3c4674b7d96fa220a689c8a500ae22641418a91114e0acc0128023054634360638d0d021d34460d6828e9a1f065c1474227851e089c1a64d0d82e233f654888a7114a0acc1a74c9380ae22640048007000a33f4649888299fb001400480071522229c45283ab11760acc3738c5110d5334610f83049927129c5be4c4d8e2a225444880190fde1fc457487e30ff6221c5d0814d051e0d341a7873b0e720fec11583e9026609140a9879a8757001400480070756225c3788850977f12443804aad84c20d1a3e0c21f15591e4619282830566221c44687e50fe21e4c14787bd054114ee38a84f10a622efa1d5cd0707550c8e14182b306460334151438b8a6e0e2c231451982fe0d3a252c171069d0eae0048007000a21ac1d588af08f6229454888a705661c0222dc66b0a310eae02b889909722df207ac02500460014089811702ba03a202cc73b07f614ea02bc005000e002407a886b19fa0eac45d828908b62a4402c8057004a11d4649831e88b72a4445388a5000a002400380f5150621aa1d5c009000e001407a8c6310d503d64528a91114e03d419283aa81eb2a444538005000e002407a88bb02f6229414182b3189a0d3c44187fb08b61fc455b88b288b712945be43ab8dc6234a07ac8a505062a4445382b30012001c00286e711660324686875d08b602a423e84ab0f220a441d5852109d61fa443287c1098203d40b8858c875710b423e80a919a20a443f087e9163e1f041d54d0d9522016402b8289063d1e46054847d0f222d82409c42f08fa2d8429888129a171da4303871295232a444678d078dca230a36dc1af0bb61b6a679cc7f0e492a4667988a50012001c0028a910fea340c68388be9a1319c43d14d07857200a437f4d058c621c92014c029004e173c2df4d038bb233fe15c86fe865b0cb415181590e7533f665488ae9523229401480230012001c002802719fe09f454888bb19fa21943058423040e2e641e2825f0b9207a2548ccff0012001c0028b97092e126c43288990c162a4267fc2b90012001c002801719fe22ac680c5dd0dfd33fe0048007000a005c54388bf0052009c30285be99fb) (ReplayFast.packedGroup 6 0x349a3dcc4770f71215e1698cb490672e8c39c47518cd6215c5c4469d90f22e822b1c08f011608340cf820a8a8f0834105819f039111b62b18b248753149459a439d86ca0e7216fc03b12821c042408b14853f24ac01d89410122022c3c58955057e1bfc38085cf0bae11d4240894912660f241cc893a81b719343994081857e2a1a01dc765011a020404880db126e00ec49984b50b16022c0368071053e257434e855d07522ad45e2892f12560b7c4a4891f16be2fa21d4c0db126e00ec49984b501020234048858b053e01c4036895d0d3a157423680db126e00ec49984b50122022c5ea83c8853f024406d8937007624cc25a854701161d64497829f07522f541e543a98a8e1d64497829f0eaa254406d8937007624cc1be8a8712890b6e5e9891e8077151c01d895d0eaa1d4458a8b9312a10a7e06d8937011a022c15882d50592247c49384b9178500ee3b2803b12b21c5414f88db0102036c49b8091011a01bc036807105b624ec2508ab50b16148439b88870fca1c0437f8caf093a173c491891f1292345c4958cdb014602f45d88c6c85b7236c06d8937008a1214419429f8a8e0b6c4a6829f12aa1d443b38b66853f0a7c58a8547008a12144ae875507510a7e46d80db053e24da419c4b917bd0b6e46d854701b624dc557876712aa21d416a883305b521d63348aaf0a8e1d9c4aa86ff0122023c2e785d710e92abe46d834912a22abc4ae8b6d0a8e1d445c9c955172317746914aaf8a8e00ec39a878b0edd236e2a380db126e022c497876b0eda25544a885dd11b61274242891f12760b7c55748db8a8e24bc3b589550eda0ea2416c37b11b5151e06d89370a8e11d425b84b512aa24cc41682dd125d20b606d89370a8e12dc4aa829f8972247c23a8b7a8103036c49b85050101036e41680db125e0a7c5c984c50986255449982dd811e022c037806d00e21bf438085cf0bae178c1588949128a248c16e820d1256070c15c8c6c905b036c4978b9112ba11d42a3876b10592e6e280872681b71e2c4aa80db12912e4e5c8895d0f1620b64aa80451629042637386e9021112b63c88b24813702340458053022e045404d80c281b70a7c06d893b08f61c0437e8a8305a6173c4958d171245036e14f8091011612b406d8bbf0dfe24cc2e7882c97232e4c5c8875112aa1d64497875512a20a7c37e85cf0bbe25244918a831a2e24aa5c9cb910ea2255423d8b1497230a7c2a384c5098625544998b91103225425c8c29f0a8e13144aa8475069602440478b928e5313ac394429f853e247c23e878b172225525cac2bd01520a0c57183ac971f1ba44aa4af5963e2b4457a4b69971e1c023ffcbaf0ecb1e2c4aa475f86d216e214fc93b174e247c24a893b0e02247c1618b68807700ec3ae89550e961d8414f44198ba21bf21d6c325156d03de1ec84e080771064048808d0116151c2c784750a421d7c318878b12aa1d9415883ad123e12b426184b9127624cc49b842d175e254432b864d128a00ec07b83710bae04342d880c70ffe20e23b2c78b12aa2e2c2a3475f88321cca397c3010c511a76048808d0ebe162a20cc50701010a7e4ae872f128a1d944978951053e247c20c869c8ebf14f4022893a8d3b1a7449d804508ea130c38385dd12651a762568d0112661a7437f429f8eca24bc16a8d2912762e545cd89370ebe322414f89329a531d94497804509120b545cd8707126e177425a8932972b12a449985dd053d1cbe4a885d10e5e1d9449785d1008a24ec37f80db857e2e5416a80da9a4f0afc5ca82d501b624ea692c2290699348e24286fc82e705cc1a74ac781022c54240847b158d348631b85aa80af2ba402b4d1f9572347643d8b589a0b1c546824d1b8f2a1cda429c63d10a52c2e31a8b0a9a332ae443d8a949a0f009c1a74b298252139a419c4b9123d1bee186895882130234045806d1a25011622e8091011a01b403887351292011423d84890902121449b891f128224cc2a38467128a0424683858b0b9e174437d8bc70aba2544491876112b21c5459488331a2e23dc04d87ac9a2f023c0458d1583b60b8c1054833811a022c037806d00e2045408782e905c6028c636892b050633ca233c5eb0f4d111627383010c590116222893312921174047808d011601b44198045126e1bf403f85e305622fa4491891f0416045c08a81db08cd344e08b811508cf026c074404590661114499894908ba023c046808b00da119c38085e305622fa402289230416247c00981db01d20452419c5cf08cf341c4a44445929211142e78d06888b11144a4845d0122022c1e483cb06c20e0c3808045811e0234045806f00da01c41588be9123e045408b809b01d202f402281e118da082c1668922888b2524048808d011617ac3d383c9079624dc1c38369085a119c40d8ad5088a1c0405182b117d220ca233c42d129202340458467018e1c04158811517d2247a687c47b0df9343605e84549a0f1174047808d011601bc03680710dfe1bf4158847b0912121449b891f1266045c08a80bd016631b407482c9059a24bc49185f905b933f61e483a1079533de13e86ca99e32a241c04cd999b20a72673c30f0622017266fc29d0b7633660a2823f00b92a9e310823d154e2a72659c21f0d2218a2649c305029208c402e4b6185d60bb4020451588fa2d8221cc14900b9)))) (q (q (q (ReplayFast.packedGroup 6 0x176c1d5435d803e2282170c2b30fd90b7e1668cb485bb0adc255406b810a01aa16dc8c118750a7e1628d108213122466e40e186ba0fca04dc6e319950246202839c811f027c070408d86d20f02045c3c707fe0f2a038c03b001a002c007885080df00ec006800b001e21da036c03b160901160068abe80770234499829f128a20d402289550dd200ea022c04500e201bc0368091107500ee022807100de01b40488c6d12560acc3c5895517161e2c14f8945011a24cc3d3804500e201bc036809118da24ac1598955007624f44a040558fca1ffa029c48d16710116047895500e201bc036809118da0114029891f056e2a32029c04505620234499808f12aa131c084404580e201bc036809118da0a7c4a2808d1266023c4aa885b126e1804497803b1282014c17082f31256247c141848f01522de44ac804509f218c42dd85b9034e0da42248bac80a7022c0478955125e026c37d807100de01b40488c6d12560a0c14f8945011a24cc373893b10b624dc3008055008a0b6c31888170b761fac0d381c7175a0044029891e8137023c5c7408b811e2554374808f12aa24bc17886e50115023e0468933053e251404d89230c0a023c49b87a7097a11d45b4891e811f026c16e892281170a7c4a2808d12661814047808b00de082c2b181e885bb00ec4a0848d053e251404689330c0a01c4037806d012231b4047808b0e020ac415c820b1256076c4a4409b81362de44ac803b1282011431882dd126e1234038806f00da024425742dd811a24cc14f8b0f1289026e038806f00da024463682cd011a24cc14f89450bfa23444a8409185be02444aa809b12460c1c169892e81370b7c158808d12660a7c4a2808f0116070c302820c81230a7c4a2808d126600ec4a086010dce24ec04d892f063a256416d880d163e2b34048409b88ce248c04d82de81230a7c4a2808d1266216c49b86e7127610b430082dd0122022c23183870792131c3c7891e85bf1e2c4aa82dd0e010b6e0228631011a24cc14f89450b720b6c1be893685bb0234499829f128a00ec4a082dd12aa216c245893685bb00ec4a0849b158e247a16dc29f128a00ec4a0804509f218c43af8b82811b0b7c4aa8a8d05be2554381808d053e25142fd85bb034e0b74497806f00da01c43b288870fca0b6c3ff8c6c85b71d6c16e892f05be2554233892305761c0c04684b30e9e25743b2888d0f260c9401d89410ea6256427c834f126e05ec16d47ff85662d8a3adc7650eb622123b2c75312b20b7c4aa8703011a12cc3a7895d0e2a023c048829f128a17ec36686690076250416e892f06de1ce45de893a8eb70b7c4aa8703011a12cc3a7895d0ea62564264cae902990b7e3a986f900760b744978703011a024404784c90ee20b7c3694753853e2514381875b12aa2a2c14f89450e061d6c4aa803b12820b744978497011a01bc03680710b9e178c4918cc5167231b2381c03b12821c0c23f8b148e071ffc4a844c98dd600ec4a0849705ba1bbc54042dd8f160b72259c29f128a0244047870285bb00ec4a08955092e0b72258c5c30c5112be61b8c6c874f14a414c40f980220302046c29f128a18c432b8959008b02341838045126e00ec4a080f9074e31444aa43a7899221cc568892f0076250437186e90dce2574495893b05cb1c5459340f9811a0ac4497829f128a023c04580f912aa0b4c49181c3041a0b7e2e7887481f324bc233892301370aec546408d80de01b40388c6d05be023404d892f058a0acc491892b05ca252204dc08d0562011449b803b128213e404d8b6512ba1d4c07c409b90fa2f8c43c8b53011a0ac4038806f00da31b402289370076250427c86e912560adc15a891f1246026c26384b316ce11d4499893b12ba2e0c29483a712990236158807100de01b46368045126e00ec4a084f9012202340458955091a0b3416782b90592248c48f892b125e026c25784c910f22d4c59082dd126612c449d842d15de2e0c0518369021a2dc41e244c98076250402288d4895f00ec14f89450c0a1bd426442df85be1d92245c48b08ee24cc49d84af129124f6628893680a7014c061808d011601b449e4b678ea60bc407c493d81362d9c0864467853e2514301808f0116119a41dcc6d007625041c68b14853b02f4174829c808b2524375804488cf070c5b94045807625044ae8467126624f414f89450bda023c045806f00da01c4378893b08fe1b944aa8045099e345c495883b041a070c5cb8c6c88cf24f414f89450bda216c233895508ea12f448f8be90e0124f6491893d0f1625542f18933178e11d425e8cdd123d2efe1928b7c927b248c3c58955177e00ec4a086f512792f0e16686fe977f24ac5d3c2c10dfd2e4e5ee888496db1da41f14b67896603a25afc2210c51235646a8936958f00ec4a08475091a2b1c6868936966b00440614a8b8076250446dc4970df9090e1a78353048609aa46ac4f90e55169e14182a4853f01c4037806d0b4e31b43c5895500762504631891f053e1bf45dc86ff08ea120449b88d512750a7e2d3878b12aa0a7c497859b00aa173c2ec892305de236c54545a7853e169a42ec28310b92ad63ca8738955f13e45b2494d8a5210b427c846317ce2d92493ccd507420f2214fc29f12911056296841491b7158c0e4429f8de60a7a43ac03b12821bfc37e84750902) (ReplayFast.packedGroup 6 0x1ba469b852106420da437a875f11c60ddc23f4d7b909e0d8c03b4d7993a20ae44db475f9a8e1cec443883d0dfa1d7a6bbc3b9084935d6303838494ff29fc4e682b313c929fe53a8a7e9ae7343c24889ec907334dc41c86ff0ebd2546290854f0a7e351c537873b110a2ba437e8a0f149629745348951147d35c65128d0f14d534765378a0f14d228842168d1c991b293452f8c8d14c935be5088d0f144535b64878a6c9ad70ee41c24d699a1e282a68bcd171abe00346b3cd551ac135962da825c9ac30bfc65e4b1396a234dc2e78d610c1235945268a6d14be299439d8633162535964778d191ac72e8c39d4d19949e299c68c890e9ac334dc52b8a590e762914443883d0b59357e0b68d5d82ca13926a9c8ef1aa6293212ec25d1ab7086c0d24d5986860d140064d5394be18cc532446794a6294423389de9a6f34dc6a94d579312215c4eb4d5584c209643144c2998521bfa6a9cd4914d9336666c8a12907320e4568873b0dfe29aa6a8c16d02ca138a23fca7b13f6288423f8a3e9a9f069437781e69a9b044c08a813f018534be6978a069a9720f452285ad96a216b422489af035e264a3afca5d14961d7c5344d498e2a1c6c52f47078e0e29526a3ca6b18d61bf2383cc2b0e0d351637e8a549a871dc43674d418c0634e269fcb5111de294c52c8c99110e34f641e85a9148934ee5368a230a5229021d3ca390a52286a168ca5913be28e450d899114a225cc1d3880305a134e637481e703492d465a88a449a6f1c5438b8a609a3b298c52e8a0f1a3a28fa52dca67143e28f42948a5a9a6b28842948a3e9a6729c45254c6b948631ac5354a5b94ce296c52489370b2a34c639d8b13962616a23bac7750e6534be27c8a369a5b29945368a6914be325c5264d2b940e284c5058a0d192e283a694ca37150e28fa693ca211432287c5c38a1c9a433484693896909062812693c47708fa25ba690ca171402123c4b54d1d89f20eaa68bc2ff171921763f786fd139a25e442e8a2099e333c44d94d1194ca279c5268d0985922a1a678c99d136226ac53a8a8699cf0bfc2724ce182461b9c272855308e211ac0058a8d001600cc4aa8141028a31b422a810f110632a45c24cdf84ba0d1a04fc163013e03a266eca5709e228aa66cc48d08f6290c29e8a2497cf00345f34cc384fa17cc1054cbd971a213c2734c93971a139c427845899131b3c364824f045a17fc13f4c6f953233c2633c2c90dfd2cf62118b3c98cb12d4631c5eb1265088e18282310445030622b88eb018115de2bb857308a130ee1ec8626986f02a46794c21867a00325f5c145018503160a280c497d3094c3674be78016003c4344bdf881e05b4130800c97bb1b44364823904fd1f463e8879c97a705040c84bc7801e002c00688968503082c104823505012f1625c893d08a92bee0e28afb0b8124ae2a1892a977b19f413986cc971f10b439644d78ce6342218dc4f109ad0c6618d831911552de60a288aa96e702ec45547cd89ca089e09188aa83db00241a6828f044e07b40e787cd036508a638a87fb10f2221c1a6834f17421c9c1148c21026631ba580c34d16020a3a161c2c312ca0afc4b142c385aa0b0c4dc4b718b2632f42c442d184d20b4210ec21d001907860f081d30c292dbe360858c96d30c2c5b3c30911552d8e11f866696c31b6c51143178ec20c5a3d5c73907f61eaa5abc31511552c5652285d913212a9e52685d9133100ee01d8aa6887300ec21c4b0b80762d82582c03b19252bee01d8cd8862f00ec18b4ae38076337a002c03b00092b6e01d8ada958b00ec5624ac380762b0a55ec03b15792aae01d8aaa923700ec48d400d80760032005c03b0015003e01d800e954b00ec5524aa980762aa254ec03b15392a6601d8a98902300ec4084a9180762a42287c03b0a1d23ee01d88fa808300ec020402b807600aa467c03b119d195601d8654959b17c434083970b992b1e01d80450016003c00680390b99017601d850d00b92afe2ca8d20956f08ec0e44a8d8076003c6324a8b807615542ab8b6e9503299c19289e292bb109c2c8495989121c024aac03b19cd1ebe3d787c892a313e45b548ab8076017236dc03b11551abe35786da929b00ec0078c6692931bd44e34945860e279a4a0c45508b212d41c0493d8076144c02e473d864a1cf22b7c6d90dae14a42b7493b927629b438c8a3492771c5438e8a32926f299438a8a66926700ec1be85b90b7e23ac11e805c8e1f0bc43b4870e925f00541ea8222925700ec02e8509023a1392493c1b7182d248e00980e2923f163435d858a921704fc0c849078c6a26ba3e9c2190c5112ae30584aa8f9b1f4c3e648d58c161b4a450c92700760804020487787fa109243ac16302d20c12437c42d08f22d5a42dc0d300e520ee116827e906b08ec60b47ed909234723d3cae916b11e3e01d83d9024604a402e8aa700e91e2e56888230e761cdc269824d07ee1eaa3b2c8ef0e491d7e2ca89068eb7181c26083c08ea73384391474f80b6147a381c40506ca0f6a37dc03b00162bea34ccbeb140a13c45134697969e13a4270813d0a3d158e5718ab6896700ec006800f001621ba257c03f041912ae01f820a8917097c022c03b0089119e3198cc2875b0af41d642dd85060b72224c61912150ffe01d813900b90fce34b807d0d310eae38b8b0a873b)) (q (ReplayFast.packedGroup 6 0x1ba42158309068d10ae08b8427071216d464086e3089e14142388a5a8713109c08b82a909d60da42e783830702142c2fa86e3065f354c69b874314ad0aa62fd86070701045e2138d61022e0aa41bd8379060605941b1842709d60da42e7832f181e0cdc215838907561bdc2e785ed12aa30a21d5ca0f14ba27ec5318a2114d211e41d543898a7a0e22215c37906f61bcc37a8ce114a90cde19b8388865f045c181816506c6109c197857307110cbe1548427022e0dec60742a9822e0c0c0b2836106c6109c27583690b9e0aa419785050a160ddc215860f0d261bc43afcd3708fe1bf428f430386c618b46aa8a89060613a40b68be8865f109c6b0832e8d270d0c00785550d261042197c11702ca109c1c283bf077a35ac1b18369065e0e2228fca4b14ba165428f432f865e0cde1a18555001d0aa608b8363084e0cdc02e8545066e109c3838427066e045c1b183610a0a142c0b282a9002a004c2e7885d0ebe0e2242ec77115ca0d1a154c3430552003c20083888a8b08643164337866e35842134337822e0d8c19b838985fe13a219bc11706c60d846b582a9084e0e141df83bd06d205b41978d55151219ec007432f82da0c842e78d3712a20cdc00742a986860d1400785550d0a104208bc4270b9e15141978505089e017408b838912be0aa41be85ed1ace2edc238830910b911c603e8d6500ea04a4050847117c10aa6213832f022e0e244af805d089e15141b485cf07020efc2fc83090a16017427582a912aa359c69b8d5314aa33c43a18d1085531414286833f0dea064c15488d71a89257e2ff860b07010e261c48427065e1c1e184805c87131c1c08b8427065e0174282838912be0df430a86f10962296c1a3816582da059252dc07d00f235942ad8be100e9257e213832f00ba045c27585050a161c1c1c4895506420da42e786110de2257c258c2190961257e69b8d471aa633c44af882914b629fc6948529189f313c50c495f9a6e257a1c4c38906fa1bcc30a4707884e0cbc02e83090e0d33963938a568e0f109c197850b0e0e179c1be8505022e15142e7877115ca21745dbc47f1a89217637a885d19ca0d1a572c07d1aee2182383c427065e01741848706811f023c2394707884e0e042f883b9077e0ec408b832f0a16113c28685050a8a173c3b8886112aa217437b833f03260aa446b870690bb1bd41a3816902da11ca08bc427065e14145db837d022e17b4376847f0b9e351208bc32f176e0df408b86eb0c29045e213832f00ba365c1a084270a8a0cbc1a28bb706fa010c28283350a1a064c227895505f2045c37684990a1613ac19085cf1aba29744d98a6915ca21726aec3410b9e30a25dbc427065e141419a850d068a064c02e850b089e1514275836907020efc3768955176d2ff62aa868f17f92ede1a2833506820d0c19085cf1b1636642fc8d9b04322edc314868f00162f1c037886d0df621ac240810f1ab9366e6788a7f16a220a437f8a5d0e2e29a26ccc6eb0c21362e2e785f10c16295c17c811711ae362c6cbc2191b1f19e43144d8b8dfa297451089cd13ca26cc4bc871701922d1a197c5cf07060dfc2f58605065d359e6aa82190c5218b41eb869e865f25546b3832f1b1329546c3cc2b0dfd35ce0b486fa9ae3272431a89ca9acf30a452a4d61862a143a6afca6f1a3b1bf468e4545889615126aecb7b170934ae3168231115515ce29f85730ae221840074d178a1222aa1d5c42d0755339e23c871099c31bf46b98a089923069403a4c09892a11ec4b54be9881e003a5dbc21718120032538c0a100e5257e6a98d2d0e4621e4439883d15a21cec6b6486184c22fa241cc00f001a002c47148299aa6147c37e8a710b522ae443d87230e8b29042408a2282cb01ec0b2884f09d1147e5258a6910a6298a233c99108ce291219bc521066e34b42f88a56866f094c130807d02da148427583210b9e0cdc2ad85730d9e354c6958723105235c219bc25304c2148427583210b9e14f4378851f028e050c3a18a55107223bc158860b0d9e045c3b8833712bd1d0e5a887231a7a21e2213c5cf1a2e35844308d55176e0dec6af837d0e86339c6c1807710ca362c2fd85e9084e1a7c314821911561c24670870b0ab6324422a47438e8a1f3410c87430c512ede6b088611aaa345c2e78d971aba05b46c18bb70c020de46cd8d88976f35740b68d6110c235546c18d971a2e173c6988627081e003c4328bb71b1535766b088611aaa16d468b85cf01ee2aec2708d5d110601dc01a80391a6232041de8a8d08e6361a44bc95518d921866cb8d8f1abe339c6b38d831ac2345c2e78d99077a0efc1bb80771b36225c2ad88610bea01c2430c03500ee2a3437e86ff09120ac44308d0d022a31b40c782c900dd366e6c180770dea0d1c6708b669b33321427383030c59365e6af8ce71ace15546cac6eb00e1364e4e5899513c61e444d844ad8e2a12b26c8c2bf0dfd363e6b08b4f05fa18b26c6c6070bea1a7a6c5c00b1b152ede2fd8bb69b1701dc43586fd090a125c5e3853d10d9362643588831b0f343c44b4d85957635ec2704d838016101c5944d81803207b26bfca6b1af21bfa6bec47b110527ae242847b13d534c61b1837e8553043c154811691c7237c37e475f8a420c841b4833d068234dc3af853f17ce003c25988671056165431b8d308ebf) (ReplayFast.packedGroup 6 0x4042c9447188e219aa156c9e1164a2722155c21311550aa609185cf0bce17fc4558955055908c60be815319c2003a10ec231043a0aa427084e51b0a1f3442783010dca08ec03e8d410702183469c42a9843a30f4273812316ae08c43718231043a1b9429083690b9e0aac15484459a6e0ef65a8890f0ae61cdc4438885107a2ba43b28c8c855314842f48d3714a6296464c8dad14a1087611883bd1576138427287cd024e0c0411d86e305520f5c22281df0439111615483d700ea12c431443bd8db61114434811712aa137c5a78c8516d20ef422a8a89828a3322434c1170462255430084451a62137c1828b6904321c2c6648145158912c634f8d8d0bd23212155c2a9046308c41558955022e173c22284df1b6a0c1410c821f115605142588d8302d6028230bc55702521f046c14231855608c427084e50f9a0f5c30b895f0432049c55d823b1922049c65980708c2f255415587cd09ca049c27083d7022e173c55d83090476185c5558c170019185e6c3886a85570aac4348c3d09ce048c5ab42ab8c2e257c155490f949e29842248a6c85570aac4aa88690462173c1b4890f129b36a46c38a5d089229a2487cc3d16ce139a434c61704620aac4aa85cf07021f3430582ac90cf291452b844910d1185e4aa82310556185c433894d187a139c09185cf16ae14841b48d371a5a1d9443c8873107a2b444878a718ae61cda4a6c6110b9e1f3410a830914aa2ff40e9886395121bfa3b7c26f0e7e1b3a335ca5d14d2112452544b190d6218c25886fe85571b6c11885b50c2e0aac2ff866b12aa173c3b78c3d09ce05f411382370612253437b8daf0802103c29f8d42929b36742a78d770ee236c2461c54f0a7e2eda3b7c2ad0f9919ae335876f0aaa150439f87759aee36c23b7c4e10f9a213c10a807d1a9d0aae30b85b50462255443382ab0eea0c543e6853f0a7a150c6d786f6855716d4155860503c20efe3e68c3d044e139a0f0c5cf1ada0784184816388e2058c4e6438993920c944f042ab8b6a173c30a837d055630f4273812311560ab61848d88855718541df83bd00220da42e784e109ca213c091807d115635b40f382ad06121bd4155876f1a9a0e2467c8d1c90cf08c46a281230dde173c45586938612058c4e3447188e21bfa30bcd85187a2ca4435811712aa218c5ea84b1806a00dc15882b9055e21c2118c11710ce300c36e82310c2e12c4110800d024e0c1230bc5f10be61a4a259c3150f9912c61188c9710ce08c44aa85cf0c2e0ef437985c31a3e18a45a78219118622aa256c2cd11a108c643381170462170c55542318db6219c36e86f30dd617b46018955022e173c2588d1f09be0c1411888ab06160514256816b14e112b62908d8318da2f9c62384b3129a12b40374d1f965236e2258c86709621f32433cdbb1a3e219a434ca5d135e33fc4e448679b7632f409486eb10d2219a64bc5f9070121a665e8123115608ec2e28d6c90cf0da46c2852110cd077e6ad81df0019219e435882b002e219c64b88689b7725542da85ed197a049c0948123115617146b680770de6173c2e28d5b1b7330a443542d194b2294c6db82d095032a044e54db793be0c944e34da19b4228325f6c71717d92d9e0918b669b6b08841824db393ba18dc4f04d1f8be20e02224cd1f089136a6525898f1b5227726d8c00d1ab6305c12886ce9b5f00340ee8d5a932729744f08857132536b64428ae914ae2fb65f68a529ab7356c0064dab93ea121450d4da985a61bfa6d3cba500ee36963138ce10d3d058e52a8d9113bd038e0b180e29a7f296452b83a71a7d2f3e6708153179d368e6728a089b43299427c8a3c99cb339452b4d9f8dfe0b4c4c48d0f130d367629e84e0995b1b141ac45f58bea32b424489ec9b3312e46864d978dfe0b246c5c9d71a1e2752483c9071361058e0b581629adb08c40d24d359a6a29aa0b1c16309c507d60fa8a129acb02ec22a4d5f81762f120a9c3d702a5087610e8c9081eb0f5c07a4d5d936e0b244f448ff91fe13826a3c3d70a7e1382648c6290916324434f4d4589ca139c2aa884e99f330245108a0f08fa25e2604cc09140212244b4466b8aae01ec67c84e5109e19e43354d2f8cf21d1a694c2f902193446044893e99e3213c4a885550e8d2e1e5c38a3a99cb13e451c4ce18c4e096c3164bfd836a06925f4c8b302260bbc0c94b13824a01ca572c369169e13842a08d5e951329fc6784a5b8b5234ba4a8c409109d236e2a1853f0019224e0c38c1490bb085c316466b823a049433588aa8d27321430986770c4d19ae62580728beb25ac2428966891f28fc4bc848f141d11c653a8a7f133910ae4ff8a6b11b6290a213ca4f14c229b46b6889316d50e261de83b90b110cbe2858382860714141c14117884e045c1c4836306060cbc2f486e3085611c22b9ca530cd62942215c4eb06420bfc18a84e91a6e10aa238c4eb0642143c4558d37024613a4215ca590a421cec19bc88515d23392197c38906060d8c08b842706d20cbc28586e30dca0c844aa8b1305fe1484274432f87120c0c0b28363022e109c1b483850c0e17d42e78337087213ac18a832e8713045c21382a9071210ac2da85e9190201743718d6688570e24213811705520ec41c1838100ba0ee42fa8d6706860d145fe80708713109c08b83890b6a320402e81650dc6))) (q (q (ReplayFast.packedGroup 6 0x27344d9879105c9078609e80e302c60ef427583690b9e2d3c1c285f10de21a5c30985091156151430782a9084e354c5b28879107a349c4818d0f140d04f60718117027a01743b780e3027a14140b185eb06f61bc423f805d0bce16d41de84e9025217146b6821510d504f60b185e70bda17ac1de80e309d60da42e78d3109d204f445586f30a8a1bc41d581e1060e30a20f0cd9f1b15058e0718d6107621b8c0f080e302c60e141d8860d0d862d3c1de84eb06d2173c34b8509115615145b48467084d0ec608b80e303c2058c1c183bd0d2e0ec41f986ed0a1222ac5a784e909d60da42e781270a8a12c45b489550dde184c431860f8a3e1c5c52e44b18c221d5400786870e8d0fce07181e102c60ef434b850911562d3c27583690b9e151469b83f3096229546a987431add12c65b481e101c6058c1c2860b169e0ef434b8509115615141b485cf12aa25321f9c0e303c2058c1de86970a1222ac2e786f50d250ee6385870912b9080e0218d2882c7080c371816285a31bfc52a42a985a22872101c2a90b6a07841de80e3022e058c3018601190234c41b086e909d204f409388ab0a8a0c5409e88ab0b9e2da41f9801503ca080c20884b1001d080e275841314a6295c69b872710f621cc34d8ad113be29642b987390d560c9431a89c882c7038c6b080e30872058c4aa86050405058e0f080e3055213ac1b485cf1a6215144aa8b6902c60eac6cb89ac82c72da44aa86f50b9e058a154c5fb0551080e5b4820285a335a452e42038b9e36220f0c2030dc60782101c1e101c60b4437385050406142c08b83690b9e21a469f42d183c2038c282820300ba113c286844b022e180c3008043121e1ba466381270dce027c5b48193021e0b42101c1e101c617ec37386090a0a142c27583690b9e0ee43748b6912aa29645228a1b14ae352c10188790a522dac51d43b983c217ec3038c8501c6151402e41e181c6141428584eb022e0da42e781e107721bb4307895510d22da43778d9a8c1f078407183b911860d8c02e83770dda141423f850b06d2173c2a2860e8c231a143a386c10821183e37e866a8773078407185050b9e0df43768bb6842b005c5d7886483c3038c282850b00ba112c1de84eb022e0da42e7877503c20ec4307861107720ddc43483f316a234dc663882902521374093847310a2104437d821503a22ff20f0c77501c6141402e844b077a045c2e785b506fa0dec4aa81e1198e04a44b38bb6921f1dbc2a248678c6e27723bac90f01c61dd437a850b00ba045c1b485cf12aa2c1426e854510cd1dd648780e30a0a142c02e844b077a045c2da85ff06f61bd44af84e90252049c4b38215034a2da40f3877100fa1dd24b3c039006a11ca4afc4dd1609243e07185050b9e230c1bb8bb691872da4071850b0552045c1b485cf12aa257c4a6886980ba086402e862d0edf137466346c38bf635d235accc700b918564fa84911411184e6b78a688bef086402e45e9842a0c121dec0e3022e087626d8b0481c7087400a836301c608c42f483bd1b0917be25f8d0c8bd31c2439944cb96a234f223ec53f0a86003a1dec0e30dc60ef410e836302fa11f411880e3099601f4373855a899714841b1817d001e153c26583690b9e0dec3728d3e89971b9452c8d3706d2173c5388887110a222c41e8ae917c6295c2658d5316a2296c5b244cb9472294c1f68a0919ca2eaa1dec21d06c608c408b80e30dc634dc23e852106d2173c5b484cb0c0617dc1de44cb86c605f429f800f0dc6139c091836909961b942338a58899700542f486e907e6079445584b1842608dc131447d81c6132c10e836301c61ba437182310bde0da45b48a590bde18242fd85210b9e2554101ca451a92295c6a5888704060ab2222c47908fa259a071c21d01c6005407b8d8482032dbc2c540e3843a0d8c273812316ae08741b1823109ce048c0be85cf01c615542a88541001e35dc080844515ca0ddc375860e888b08741b184e70246038c2a0817d0aaa003c6bb86870ede22aa080c36906f20dec455810108fe173c68e41018d0e1dba071c21d06c608c427380e30202048c22283690a4234b46a98d370b9e2da43928d1910e62b4437982aa888b173c1bd85ed0de622ac4aa844514d633646bc8700888b148461489b314ba265c4e68a6305321e4418489e485571cec156829915010406071821d06c608c429083690b9e111410e83630462038c1f984e7024605f408b85cf06f2185446188ab001e09b4109826312aa2da40eb816281c708741b1823102fa139c08b80e305561b0c35a836309ce0c040be8b690ee214fc080800e88e3273419289e48803277459289c485570c0415489550b9e0da436186b5022e2da433587711b0e11c429f800f03ae098a154c5cf0bfe25545b48d888407112452b40fd890a275a071c0e3043a0d8c0be84e70246045c07e800f0d060c0445582370203171413140fd820208dc45540e392aa08741b184e704620aa41b485cf01fa038c10e836309ce05f411882a90246173c30982030ab60da45b486f508e1080e080827911550406200840f0d9d038e10e836309ce05f411882a906d2173c29f853d001e038c07ec60b16d22532071c21d06c608c42738123002a004c08b83690b9e184c1558ab70cd6219c13985cf03ae098c35b86ff05620abc10180e301fa) (ReplayFast.packedGroup 6 0x1e6a6dec8bd1202250c3cd42558da61b2412a827e935f18dc4d74dbb8c62358a076c96901da268a68fc2831a3d36e655485b89b6310a41e445638c060bac2b14daf808a0a02044c6e70111178652989910bc227d2564c283159136b615982bb12fd2dde1598b769b530cf419f8070818b03140504da58e421c543ca88289b4709541054d9f82461aae11f831e839708ec0e546558caa1aaa5e7cbcf191e139a6cccc7f0e4d34fe1eb84e681132da40444c8f82462b6a213c439084d1ee6348800d1ab236623a6c05b0cc514ae02d81c511f502264aa808888ef180c69f436f8b82038c2dd4089943628244d686e3147211dc4ef842d14b20dbc36d8a571b461c54393887315a22bd4584824d01110dbe52c8a390db6295c6d1836e81131c5429484f908ee10b40a6874d10f221cc43e8b5316422b445f18c57191e1ee4592852b01121eea6cdc12306091cf6294873c963b1b6c508436f829a2c741b747c1868a3662348c69102521f026ccc1271b6a365e03c855719ca324e1ec81168d231a4410f8c9307b218ba333c74f0ccd349e38a8283064a0acc6934d638e2a358a6c6c2830ea5362e26086010e2536262628d1296171d9c26084230e262c2c67e45638386158c106820904a207a26c3c5070eba19443994d8385e2183438941fd89821d9c303871308462ccc36985bb001a08d40fe81c685ef1c4c37482f6999b13046664d77808233f2599c7670c0e108c5994d6984e635a2685c4250da1131e17984c71a1535d6005800f001a220a6b7c64b1aa935a630486ca9ac3142456d4bff8986108c5ff44fb815613ec2214751807e1d425f4c2c5196916063198580856f0a0c15b431b885e0c6a3c5c71d0f150aae39a82aa8ea312f45f445818e361d421e1c03307850c0e2c08302995b32b41f14ce3885a338a3c7c6230f1d00ee110803a82f313ec0bc431b8e320c6a2b7c4830add319e25c8c6699271a4464946178c2e2aea3adc4230eb52f061a48bc086771d5c19d4a7f851229fa2fac6f90be924be03e892e9a9f0d8c1ed4439847e10e2257c2ef095d14ae29581750ad1350e32584269a8310141e44ba98da630142124ae3975228022b1c1bd15c502361c3808c856f02a415b85629a73131469c4d3f83860bac5714d3d898a0bb43894c758c9616e42dd8d3118e934e617a87129a5b13942748d171a6219642dc4bc19a520af44b04b4f8ece130421187130b221624450818b1a2e23ec55482350da52cf63b384c10e262cf445043e38ed613141f143038b060c0c1e5444589c213945a7809f098200fc5e0858707950b2e50d8445143626b44c88973059627d259ec76708462cf42c4810b19aa0c0e1e48361060522863b384230b2216240a18d17032201ec03c88a111231b4c368864f0d410b2e21682cb112134a615982b712c9349e3d482289a3f0b1c0548c83990608a25c4c9ab12fe2e244cf4d1980263464274485f90be11021e1c03900ee0f0a64ec50515f712dc22847098c021c34384870b15f6345c2708c9d0b1120ae005882a995b1d9c303860900860bcc0c784c5022a16446898169195934760cf80368b5b0dc42d64ac38a162b0a1aec0ab06b9346620483dc804b070c0124d11881a10241b380769a1f062c2c54c438a1a017456d8c43045e18a2676c15f02d2045219dc68706761d1a672c3450c1e01ca669c6591552048c3b74b6b95161a1c1a18b6b0d6a185a610c3d7184132663a38685193132ce508847b144520ae006800f10551ad626d86b499331a1c0384c97831a163a1acc2ef06b1324e1a18aab00e908c61ec823081af035c01a435d814a0d72648c23f1155323624d84951409319e05d87ac9877277c16489ac878710a41e14c2184662b925d7ca390902286a408cb6910212eae15c8b76952308840d2481194aa173c4aa89ad18ce277a09dc4bd1a19036e28580db0e662a44408813b192521b6007886c96d72aac5b5886b0c9e2a641ec805d19a52dbe3278b6f15312e6e1ec823296df345c0a0858e96d72aac61d886a85b31c5443c8229064e0b625abc49b12390ffe1ff845495cb01743e64a93810a021c1a8480b846e09fa20dc80b08352a366888935091a24fa52dcb6913a927264aa899e92bf021c0428352877b12d41de42d997360b624aec76d031e2cf24a6c0cd069d243e0ad81370321240e2828c4c918706bc55f48698a86139206ac0d5006921962828d9882c716cc0b148638a421f32414c7750e2a295a3bacdb70e7511c62388a6a8edf0174272475f82460524272474387ba2ca2361c123063d1b063f88b7c8d5735843994697867e3082349c30504c6049c006466b87b20d9c313840d1b49184e5d28221034a0f5c314825f0d3d184658284e48c1f04a455d8cc70b8b017468b8c0e8b6b2a4c03b451f80162a32188c311115512c6006800f00162f1c242886488cf345c3e6442b8cfa33b2213c3d70cf6189a1f9cb6913bd0ef6282845087631bd44e643ab88a2116405e84ce855308ec02e421587a6003a0f0c1c5115504f611d831e81c7058c37281630dd6038a08bc00f024e13a2071c0e31ac2038c08b81e100ba1dbc0f0816301c604f4378850500ba25542758369042a173c37985451a6e147c3af85f9185108560f0816301c61bc428289550b9e17c42f9842b08fe1bcc5b486fd132e29a451f89e51442)) (q (ReplayFast.packedGroup 6 0xb2e2b18089007603b412d84670dd20d1c0af85fb04b603b401d808908ce026c3748563068e057c0b4807b00861ae46df85091a2e15fc3e98be114122914061810f0595202e50c89dd117a24044a189ab085a349a2fdc0890ece16442628a09059629122b1c08900760c5c076825b08ce026c2e787670ac61adc2fd870909d6295c038867b13ea282452283710b5a210456e8ce71435158e044803b062e03b412d85631016241a1c4cc1b07120c9443349078112241c2108070920f022423387670d9e2dbc469ccd70d551c2638484c50b11158e01d8089062e119c374860f0136049c2b18089024e13140c28b050201184621c86ce88cf14fc2a180708137255412d803b01120c5c3b3809b05ee1ba4233834700f6049c2728d170afe08dc44844679016119c2fd80710842301421c87088137096c021803b01120c5c3b384c50dd2295c3088321068e01ec093818502d2139408784eb0a12345c0618be1153208dc365866901361e4638a8ab48c23202c23385fb00e2108460284390b1117ee03d8c930d41119e5ee84210c220b76093807084b700ec04487670c1234e401584670a7e150c038827304b60bac389820b0aea097c368425b8076022418b87670dd2182469c84670a4214fc2a18071005603b412d8321155a35a431882dd0bf627544de8a1113462b8c17045fb938e1ab43c8890711a6277a12dc3170ece09cc304825b1ad2367c6648305043e335a233c08900761d9c3048d39005617ec1398ab305d608340df8466956700ec2fd827300f202243b386091a7200ac3748ab3155a337c6b48207047a119a559c03b0bf602243b386091a7200ac18b82730c12096c6b48d9f0c21096e03c807d04b6122c1828207024604f22fdc955011200ec3b386091a721ba418b85fb0a0e108438485091a2e09e43558c048bf700ec044807b0bf61a8430483170ece36fc2848d1704f2278635586ca8bf7022401d85fb0c9e24aa2fdc089007617ec190812700f61d9c3048d3900561ba418b84e5125609e444886cb0afe19a411d8713040e0ac40e6809b138e1ab44d687151591211e5098a2513a22acc4db4791916224e447a89d7134a347c4b546ad944628444da82b712f517ee09387670c1234e437483170bc3183c2b1c0e502de060466440ed811200ec37486ad0a7e150c07685e100e225542a185fb0ece0bdc2ba8563155a195612986d08bc303b404486ad0a8614fc374803b0bf61d9c69e8c7500e2158c55682530da21b2c2b88aa90246139c69883dd002a30d22b1c3170caa332418285090436139c6988c3481db00ec04483170dd21ab42a1853f0ece17ec69c802b0ac6141c3c882730a420b742f08aad19be35a4105863101d9178601d8089062e1ba435685210ece17ec69c802b0ac6150c29f85070f220b7413985e10246211c318830504ae082c076c2b101da271c483c28313590b765098a2513a226dc16e897c81db34dc52b890713aa26f419280ed1649241e4e38907134a30dc4b5490791a6259416e899e91a7338c4b948478ece35a412d83048f23192c215470997a6163a356c08900762554356421384261f32356c5fb062e34b432ac123027a23ea2f0c2730bf62aa44558d690382122c103450780de2f1c6ba8be7188e2e145ca8c6c83670bcc0c78d8880772da4044803b0a7e14840d984eb09b6141c68b8a5714b236946d48cc688ef086456d862c836700ec29081b30dd211dc52c86db1aa6211a23bc03b0a4206cc3748089066e295c52c88290e2a22145748a45152a294a19bc75d0ca906ce01d85210b361b6c37488d314ae29642b988290366222423b869b0bc2294c4ef8a510c6a1ab44c841b394ae34dc41483370e12221c4468d7107d2241c3f287f10f260a0c4f083250f222df415987ff032e0d3c5498c311a4a06cc09987d091a71ba404486db0076150c2908bcf1a62137c46983471aaa18c44238a5895670adc4be48479b8e20a2384cb9314e11876179818f098a044201dcb690075138e6e088aa87a703dc55d8da7191e138a01dc0890db6371437483d3138e295c01d8d371aa62d4452c85731b6e372c59588850e46211c27584e1079a1874528403b8076345c10c8dc30c272c141c2c43909ba18b201dcabb09c2351c3e68385001a00ec11d861287a71ba46e286db19020f4c00981290c1e13a41a3807d07b90f4e04486db1b8a1ba46408bcd09c234c41e987091b922962384c015037a1c245594dc99a62295c69b8db71b92372c3188d71110e17044f087e5034e1ffc4d643d381121b6c3748dc519022f3407483d310a12f362758a59066f34dc19b8db71b950f4e27284e11b0a1f3409183d31b82180c1dc87090e1a1c2c0218191179a044a640c08919020d1c6aa865308cd3206044860f12aa34444288db502462b6c09e8c809a230f6407b8d17087215121c2c85107b20e1460088b71a220e7a419c7151065372e2b987389b9315cc39c8dc7910a2ba45d08a5697df255435549e193c626e44f08b2b17dd234e6da8955198e0c1431188d29b8b022436d807b024e1ba427284e909d6345c5828d3102be0ee46e089c714ae370c69b8d5314b22cac3914dc38872359a6e0c5bf047a16e2595c87315a2277c2b98b2a9927324c093860f1b6a01ca649c07900f6324a6dfc12710d1252e6638d1710d11e6e46289091296) (ReplayFast.packedGroup 6 0x1caa181c5d510a50c066d7848b1b450bde6a2845885b31a3431742b78cfe2b1a131c4390d99096e3f88b7684b31c5468d425393ce0c944e741958dca03b20b7c2190c9e18a2062ca6d139e279c19280c481cb03940ca816e843b06ec455421393560a0c4e242018a522c8c39e40ed8dc603b20fec7670c1234e20f2c405078103b6373803a81371a4c18282370d8502263b584c11b060f8c6bb403b96d2022401d84c101361d9c30384230e261ba40f280ed161634f429f88a083cb084c2a1815f0b2103b607680890076130404d86070ece1c4c18b842303ca2cf429f8cfd043a181c10088d30da507963038767169e14fc2a181fd0cb22aa468b8141199903b6044803b0136181c3b386e9084603b40f28b3d0a86084e5568655068d07963038b4f0a860792076c0890076130404d86070ece1ba43898317084603b40f28b3d0a7e33f4109821d85ee042c10e8ccc8427181c5eb82010a0e19f436841e59a86192c0fe40c594da293453289e71332160452f409b92aa026c1908259018a1b6c1298a58818b022401d809b0dd203140f28259066e271c5048a5714b2286c38a821304b6098c4d689df0e4a21e43f287ff148a06bc4c842638c62355212dc52114b21c54190834700f61a7c67a84eb1a2e086412d8b65135a277c43c887f05062d246d68b530fca1e4c679828f005a117c3888a4515260d7212dc6310c510316374809b0642031442342598dd2026c19080890db6295c52c871504b2372c4428ae90601096619082591aaa18c43298d1710c6358a12cc34704b2194c49542599ace24aa0f2c4c1007e0bd4676834700fa0792129cd530ae620cc52b41f5850630ba04dc6e901362964062ca1b138e28244b98db7056e26b204dc0c500f201f4374809b0076022436d8a09138e079452b8a591b6e1c5450d842d042614840fa82528427295c6db88291b26291431e8d6283eb087c309860f01ee01d41098c1715550796260860d007e34e417a8cfd0b0e344a062c0890076031436d86e9013613040f2825900e214fc20e8d371aa62d444e38bd30b1613ac12d81f514da36344db425b938e15cc12d8db70f21096e4f383250d59079604486db01da01c429f83d70c1e07944288db51b3e2e920f2c0890a7e3442062c6e9013600ec04486db1412271c06281e714ae29646db8a1b0e2a10b40f2825396a2354c2b98dcb110e22246c987a90d360a0c5c441e581da01c429f860f03ca088410981a483cb14fc6888850818b0224306803f1a720bd41818281088a236c0f4409b811200ec26086010db6026c062804105ee079403e8cfd0b0615e455d82d883cb031404d80890db600ec30081e50dd2079c12c85070a7e183c12941e58136022436d86e903c9031604d80890db600ec30086e904b601e4073826307a604a406243d380f201f41e9807503a206dc6ad43d386f216e46e0866286032fb45284263843e098c1808b1700e90c061ec83790cd635845e74263924e2aaa12dc03b01121ba404d86db0c02079412c85070a7e183c1318b8104b5098e3a686aa84b716d41bc807684b31b6c2a181270bc1079607685070a7e0962076c5431925026e04486db0076180407681e504b601f413182d9002604a466383051a2e0f7404d42d985b2086c182821302461aac2dd426380fa087c127825f04c62c5c16ccc3506f201d2131c2131ab5096e30086e90db607940f380710a7e183c1298d8700e214fc1eb8d471a2210e43078da684b30f5c1e9850908ee345a129c2530b7e16e43a6813c84a70de403b82130b7635b433142138342366c09e41e5824e252a076c6e90c020224260803f1a720bd43ae80ed00f2344c2be860f01d23532076c28103d206dc457820c81872d0c522409b8602139a01dcb6912aa026c12d803b01120c5c07680c30cd219f45a88d370dd2295c52c89f5141207945a1880b138907962bf88871b6e1ce2061c09b04b600ec044831701da030c29081e50642094c12c8a5714b21c5410985cf0e76221c4428ae904c62824314857f13e9098e6828a588427022418b8a570a421d9c6dd86ca83cb030c290809b04b6010c01d8089062e03b43b382130af615c42ba81e500fa0bdc374824f04c60b2e009874284c723dc5f5810e849f087c54e42138186148404d825b0076022418b80ed0ece084c0f2c5cf03ca34dc3748a5714b227d450487750afe221a0f2c21f03ca18a2109c6d10d92093c137866503cb366c54c40c38136096c01d8089062e03b43b380c30b9e0794190833d04b2295c52c871504261ae44e3862913ea2824522857f0596277c3fd88870c8a18dc3218dad15260fec462890905b1084e52c88610c622dbc4fa8a090afe1a720f2c0c30b9e026c03e839f04b600ec044831701da183c2b186c51ad6119c3748a5714b227d4504857f10f220fc03e821304c6079400a83dd09c115fe41e85ad1489158e03c87670e12345c13786108187026c12d80430076022418b80ed0ece1ba452b8a590186094c3658631138e158c4fa82cb1411158e54c864f0a121f32165cb5110162d0c1b88d4b0d39030e04482cb0dd201e418b87670c1e03a42b185090b0a15fc061810f05ed158e2728123115609bc4f04467955622dc03a42cb80f21d9c368826f1a2e1c2204dc955011200ec233809b0ece158c16586b70dd20d1c0af870b0b21))))) (q (q (q (ReplayFast.packedGroup 6 0x7921ddc193097a15fa19dc4bd196d0b7608182cb00ba09bc275809b06761a1c371816303ba16b437586ef0dda370421c86cd08260b7446b82c3147e29a42c289e50ada25e216ec4bd08ae028c19b8a7705b90cde4d98a690b0a273453f83368597026c1de42b783b2086e01f820683bb17c4408409b8aaa155c04d800b0b0e1554165809b92aa026a0e8caa90f19026e2ab85550aa2040c371809b151620e42e782b700e1026e0b184b306ee01d404d805d09b60d0c2f4409b82061a1c259816306fa16b4371809b0dd61d5c13a881117ca1b2a04dc4b3013632f463881030d0e058c2d681230d560c7c1378161983e115204dc4b3197a058c1bb807502c612f408186870aae15542a885ad0dc60d0c091821b0d560c7c0b0809b01c609bc0ee81d10d9a0be41dd8d128967155c2aa85510206058c37184b31516158c0068c6d11be00e42228661105617f430b4661801a111401c8c6d05be1fd43058617878e12f45ad8b848aff1d4417c81108967161c36142dd975e1c0209bc57f13c9040e08181370a820b7209bc4b3020604dc34883c2896704dc081850b0c2d119e01f8cfc86bb17644ca41378206119c081835d0f821bb40b181370dc60df41ae86eb06ee040c53986910f72238c28f435d86ba142c259435d8dc6040c09b816306fa0ddc37586db14e615542a886910f72238c545413792aa04dc33081030a160d741e1c4670f82002a1aec3c3018211d43718103026e198428584670f721f045c2835d16b6147a1e1c1370cc2142c0b184bd0206058c23387b90f820f0a330c691020516d617d8204826f255409b83bd8682058a0efca7f14ee26ca09bc5570aaa040c3488d948207058c0ef85050a8212d456f8c870b6a138432f83bd109e038c03d841d080a16242c583c90eb204dc0c881030f590ef60b183bd03bd18ce2f58dc08aeb10141b2877a88930bbc60641df92aa1b8c37586ef14aa077c22481631266173c3028c288787003c1e1434b82c6128c25e80110ae9077e0b1847503be11241be834100ba0d2c6e044498dc61a3c331434189ca2aec091866a822f13740938117001a237a136c6ff16d229da0efc6e30cc625545b481df04da155c2aa85510b0e184c4368481178d09b61a086b483bf09b418381df0aa229f40b18c5d097a1bbc161426d83be15443758a7d0dde1c04107c9ad0572271a0efc9550dc61a4c52e8a4b14c618cc2ca8a8b02c6083c1b481df09d601742858a690cbe1c5c429872301c60c0c5398879132e1a5441e826d03b216bc2e681a70766081a0efc20f187a058c1bb83690dc61a4c52e8cbd1496155c2aa8b29024621ac45586db047629a40ef8a730891083e349820f0dc61ae4545420f8dc61a4c52e86610dc6292c54583430dc6298c3198a69041e1b0e3618162841f1c5c2ca8b171652083c1e687ed0c3d198639f86608d87114422c84bd1659198628586610e651ae626d834316091ab61c983668d272554347cb690dc61bac53986ef14ee1bfa335c451117611621d5c679061305bc57241638cd60c240b182dd8a0a2a5c56f86eb0d220b7218ac2b9150d0c2618486eb0dc620440b1866b0cf22b94233864f084a0eaa184c66b15ca0c243358ae5062a1a4c371877702c619ac57283150dd61ab434787c100e11ab60b1866b0dd61d1c1a28c2100e11a4e34881628d1b1bbc623466b8dd6058c2ab85550d2201c20b1c6ed02c5098e25c8c9e82c7098c0b1866b0eb214142708adf066a04a4678845108b212e41838b2c8cd71bac3718a550cd60c3c0b18263044e2b7a335c6ef14ee1bac332cdab0e01198e3758a5484c7098c308c6eb0dc62952131c6ed04c50e7e209877884c7098c02e8309073d10260948be11a3213a41fe83ab846e1b321cfc6e308fe0bde37789550c25098e37686eb0dc60bdc408816309ca13840918127073e098c3ab833519310e7e6428d850f9a2aa40ddc1bb0b75098e371826285ff003460e42f782c613945b386eb0db61b8c3bb82f702c613842728abb024e0854428800d08120bfc3a342f782c60bdc5b384e485ef1bb4371816309c201f4427826388fe0eac377861282c7058c37586e310220bdc13185570aaa01c2131c5410aaa1a1c13142f78dd61b8c52a86eb0dc620441cf87410e7e058c2a08555084a1b245548123028a0bda1cfc1630aaa150437586e310221cfc3a08d0b0aa211fc2ab839f04e601c21cfc0c30df90d7e35586cc82c7058c26d805d0aaa0d7c6ac85e886bf1bac2a88555073e18440b184d906be155c4288587001519562ee89f482c7184437586e30db6295432a8163187a0dec65e8b29024622ac42881bb06122fbc2dd46558dc615442a083ab0dde11fc5b4861394ee1c02308c6e30dd615442a08a73176d183e52689b505be2662092c1250ef50b0e16187008bf717744f945d38ba6292a2f0ca650ba229322d9c5b301c516d63a58ac28b5b1d2406d458786861ad22c2ca5d149618dc53445818bae17644c2457f94ba273453489b30e2e36b4679426380ba09bc21282628afb0e4c1e0457b83b217322bac013025233940738abb089a0282072c345024e039219bc283066d15ce1e98d128ae30e846d845638aaa155c0074507814613ac22a435d86ba1a4463684678aaa1a3c61044458016003c01943d3832604fc0a1845486bb01ec6cb433798fe) (q (ReplayFast.packedGroup 6 0x2bc22b9c9d1117e26fa28fc63d176912c62ec88c2808b0bf43144033859208a2005c0330a3e002c0224477845a081a222c4230c160f221e3c27d0c162e6216bc5f3113109a6141844480e314a433040178982005a037c32505660a0c641403988ee22aa005c00b00671b9403840178c0e333a006c0bb0316043a005c51f0016005c37f400b88ea0034007800b00661bec158803900de0afc16482d510e231b45c286f502262f1c05e8d7c80730034007800b00721fd416b86f504d2311a16bc475001e003400580330df62f1c46f8489167e2e1201cc2b108ea0034007800b00661bec16b82c1170a21c408a86f5031e237a00bc071001a003c00580170dca21aa00bc00b001a003c01c84750b9e1bc45e3803309621ae423d83c7002e220c2e8837d10550116380804500de1a6403840458dfa01c42e782b1001e00340058033008a1aec3fa8cc30412005c4538c6d057215ca35dc00f001a002c16085728d730034007800b007200cc25888df084617c41e44699801e00340058a830ae50b9e1f1876b18e20b9c38945738de621c2255c4bf007e2f5c17a857300f601e467e86c709560d2e1a5820c8d2b24ec69b805d0cee05ba30bc55f144625ec2418616873312a41cc84728d27052428e43f5942613e453643b9864a0a0c58043638dce1ba41f1818f195a06cc03d83b8832333f403d8c230b1216440a18190863710e40a483631a55000638c8001012e0c6c65583f507a11a4638c89d101362702347c5b319391a360b581148d0f330434e4685896e1eb2330c4830cc1146e02d851a8cd72b4459246178c2e25ea2a8c4330aa1185e4f38617139d198630982e48c2f29b469d856f164a184e44387f116420eb65ec83ac8ba70c946b145758ba615d450046019836273a2fdc91314d917a65148a330c6e28b22eac9c1064a27622e9c575173916b621c84588b0f01f413f441d8a7e10742c4457f964a0c9412d88868af72a044f189b116ee272a2b1c0c9090609022adc1af0baa18f466044ed8d3228cc52084ed14210ed61da804288c705ac2ac43758f1220142168c4908c61eec000837481a7082c1048277039102be01f82ef04e209f466184af008a08ec01f831904fa0bbc66184af03aa060c45581c9015e34741c98379078a034c1ac8169028a0432069c6bb0ac502be17780af01a50d76177803f06ba082a2acc5590136156a0c4c18917f515d6217842d142909c60ec8271041515b600980e881a7034c0c18bc88ac717ac2dc45578806103c2c845558c0212ec49945518abe117451a8c2709de20522a0c325029a08a443f87e50fe21e4c14787bd19d111161638325075a104e3f8822888131d846264151839a17320a7c151029e0a8a1ddc9d708f6275217fc2ff141d026e04d81950775101632788e70d950f4e2f68cc4878701fc50d42cb8dd61c0415f82ca877b282c23d8a1c87771bac52a8b690dde1bb4375809b1412286c4e3819b13bd0ede3758a5686b3060c1ac43ab824e1dea1b8c6590d990d7e6468969091a25ba0f1c7571a5d068e0d181e286bb12bc1a5c19f03d1066e15f807e806300c4016819b11e90d0619b8a6306ba292219bc8f3194a265a16ec2dd14c629242eb89f885bb0b742e989fa85ff27ec1b88a4a85bb17442fd42cb8dde271a154c8fb038222aa134c2b9060e31b210ac02d0f7507964fa81dd8bae29120b1c2691331058636d8a64826f1b6c52b41178bf215ea081c9f50bba294a072ca05194e285a04dc1630206026c2a087551205026e04d80e50756040a072c6e302c6040c0ee809b0aa215542ab80e5022e2a2c2b1800b001a237c08186e302c6077408b88970dde2e5c623411782061d5c0b1867904ea045c368850d028a11641db845481cb155c2aa85510dc6058c07281371516158c00586fb001a01bc22288df16f62e1405e84bd07a6043a09bc6910135045e54c88ab04de1b2a072c5570aaa15443718103013616b45b586910f720f0c2b1868d11be29d4380409b92aa2da404d409f807e22ca04dc16301ca0ddc04d81030dc6027c4a886870d0a13842748be10896049c377811705fd027e0b180e50dc6040c04d81dd0dde027c286805d089e104c09b83bb0dda235c37786e30dd60cda09bc6ef020616b437680e90d56102204fc09b0dde058c072837d0dc6040c2d681dd09c2139442784050dd6049c091841f0dda027c09b8c710f9a040c0b1823f046e058209bc4bd07760f24051803f03ca26cc2c289cd050604da0f2ca770965064e2ba84e881cb026c0b1819301ca1c1c1a041938dc6040c0b181dd19a60d0415485bc81cb0b7404d86e302c6040c0ee81930596143437786ed11ae079410a868501ca0ef210ac6e302c6040c0ee809b05961bbc0f281930dda0b742d684130429079608185ad02c60d2c0f2421591ae017428681dd077a107c10a8041078a0e5c19bc2c314a9085613c835e83270b7404d86e302c6040c0ee84bd042a0794209819283cb2f8409481e509d1064e04d810302c61b8c0ee82dd097a0854377850d09d616b40c98117083e1bb41e583c101d2227401f8397077629fc051833709672c5437f4117801e147c006877b12ce045a209c127068a2c120c9c4bd03260ef420f83cb007e104c37682f9014603a408844138c260cda1dec00f05fd085627084e5024e08541ee81e5883e) (ReplayFast.packedGroup 6 0x1ce05b8072823f047c03940df81be01ca059c0b300e502c6058807281d304a4039409d813a01ca049c09300e5004600880e882c702ec289837d08a5055e5d1877482432da44ec40e789e2204a072c25314d902d628983c481433374504406b824201ca029cadb12aa014c0ca846b18ce1a1405a8b2c80a715f44aa8adb0246026c329864b00a614f468b85430a7e002c10f84e707b2188454e833d028a01b40728a6714d626dc5128d7913a2055c03980a101ce01fc0358a1282af356c0db8cff0bbe266a072c57d00a6150c29f8adb0246194c68b800b09ce0f6410f8621153a01b45b48145067a14f44aa86510c9614843118a65136a29a44e789e714fe039405080731ab6069c0db81630771039651180e700fe2844035c4b90f59014e04d857d0a422b6c318805308d601ac51f8a6b141e2abc38a887315a20394091875f029234fa072c09b14d61cec5b4847080d711ac029809b12aa15f4290863100d6358c66c8701019b033452c406b8c9625542be85210ca2026c029846b0eee18c4072887310fa2b445f1806b136226dc4d4871509f212345dc81570e6d03963928ba10e560fd43d2406b8c962b6c4aa857d0a421944029846b0eee04ac318806b01ca314451c40e585920fca035c52101ca2e8443c887310fa2c845688be300d5039604d8cd90e0203363798d7880d732a438a8737049a03944868a3d1b42123459c856918a6033403540e5951a206433680e509f212345dc81578d4e159a072cca911fa1bc45378a85142e039415c815706e91dde31887771412026c5098b6913aa0c9437989bc8eef026c6b18a128ed336d45ef8ab08c4718c431183050642358a235c57d15b6048c329846a80a72554328857d15b6048c3298a4114d2014c508846b80ba139c5c68623060a05140b68ac508d61562029c9b500a60c2c4f3475f82460cf4005833f02920c1431180368afb1d7c56d437986f215f23aec6df091a110a02bc05711091a3611d836e86c702ec286845483671b9c179818f03661a341b1475994ca1c6449b809b145d0e0641683808e971b94529441388262df215dc2bb05061d2a3a8c45f1ac51d3622f873a80cf019c03486748e9706bc3a0474395b230fa3a0cbf904511cfe5e887268a2b2b5c28a4709817a31e217ac35f0c12065425b87670e26065417a82eb0d0a327428287088e7b1824178870f0ed209f425d834b00fa342a384cc711979197e642884f07fa00fc6a0435f8db61b9452b8955032a0d7c25b86db0cbe327407186850a0a1ccc3728d53014632f417386e9138e26b41418cf30566277a1afc09b0dca1b6c3998a390b621b9c6a98a1b0e4a21cc5688a590a520d7a2d8c6e5026d15ae2b585b08c2f16d42e641258c2e2902060c70912c6267416389b88027004c2748d7b0181004e009807b02491cce399809b0db634da399c6db0e3d0d161a2800a8e3f245c38f8a5e8a830a0c162c2c50a81156e1628a950ab621e238fc71f14651c4608d83048e132f04694899e8e0f01ec03c86a08df72634584898882a3028403940dd870e054201ac0dd00691b4e37289ad050631ea12fca1b0a6228aa128c25f04a21b2a363c4ef16891b165b48c2a8d7f02e463443af82da15621bfc3af06fd15362a5854c8d7b103c2ac467d8c9620022a6c54d001519ee205816b0015154651a84830aa1193633d867d001517d6650872286d71df41b5877e8b97193433e867b0cee188433c800b0cd218c421c8d5112760c8452b872510e62b4439c8a58891f1e4452c41f583ea2c9219ec33d19a110a62148cfc86870d141a1800a88ef143407643c5896e22ac22a8c5b078302d403940f781ee2aec039435f9a6e29c2180c76d192d0a06140807906010b5e0da847717f907e61c98377078107de4bb8489143d07862fa8a2112f2121c4fd415d82ba162a0c0c1e10b75051e05f851308a904761af848e80eb01d451440778666002a03ac5d1145d01ce039807700ea002a002cb69000a1bcc4e88a6b13d21bc46358a82806f047427340058de6274453580050eda27a415f86f1144a00dc21189ff0283121438040378de228945358005006e1bcc4e8876d13d20afc2f986770d9a2a64327870108ea11ec2448a1312fa24f46b240378eda1b1c35e8279006e0504455403784f222ac13c89e90be619dc01b807b0c4e051c0fc85cb0de225544958a25136e353c1e289ff090a2ce20a3c6c505ad00de139800b18061bcc1a389e90cee2aac3138703080e0f5416b8037023e255458289b70b1611d459c40058de6274453586d304fa09e413989e9057e22ac002800b0de210845128959028e062c4be40058da609e433b88ab0de62744535827d13d20afc00282d70de2289436281810c4e1afc0a3c70100fe11d4509893d0b25001637986d304fa09cc13c85f303aa07dc0fc8a6b13a227a45418677000a1b2421189ff090a04363788a24800b11d454c86bf030216442c9800502d624f40a3810d18111b4e2f9867714d61b2c368842313fe192c52785d70de2348c51246c592561c0a249c18f098611221cec0a9092606bc15a8283175a2b4c1ce434b8c1212fc374802b0696082a2dac6830d02002a10dc21b0b691116261803f08891b0e2fe89328d7710bc3a946b984922b2c1c54699958234322d3c02d005e169c472424d8e6e093439d466185de))) (q (q (ReplayFast.packedGroup 6 0x176418e86fe81070124025805f00c2018c02384b11b7a1b944a985d9095a069c3eb879b157e210c3ed808305821bcc49444b18fa612c449885e3100912c637289530de61bc4494893905822f6c49f8c6500fe24d2256c04900c6012c030804700be1f5c3cd8955124a1b944a984ad12ae12c43e0894289630b340d785d909622c1c04147c18dca254c4aa8925059a23444a785e70b7e1f042f1893106fa24d403f87f4900b25545e18924895b255449286e5095a254a3fac6f1127112b6256894f059a0124031804b00c2011c02f8c73196a36f2014c02912bd0c76169831d12591fb6375895a8faf25543f6894f0fae24923f6c7ed124a018c030805f0096011c0248c450fe920065b4892c8feb36f437286f312a6340c49447ed83d6072c0f581a1124a1f444a787d7895a1f4e37289528fa3192c3bd47c9925a0c6449247c18dca1bcc4a98ba712511dde3bb85d114cd1efe16789588ebf2c4c43446b387b208c42a28d1686170c2c54c40b58b7606dc0e080b48d5f2aa432c8d5e8d430ff46a7445386d2114a32ec4b5182917062108c050da2301c21c86ae88230d8420845a38bfe33da203c4071a9e17022a8c22b0fa20662287c5f319ed06662d18198840b026c52c419581362964379809b14b2026c4e8819509d62da43728a6b040a290c2c985e70cba29b428789b718a20a0c509850d0d2a154447d469f80fe2892287c09b14d6081452181950c0e179c295805d18a2284a102c195013614145098ccb14d601fc08641db8dba002a0cac439013625544db820506de0704287805d032a29ac2be81db0b710816665899b059a29aa0edc5b30df20ac404d8289059a35746bc899b03b6284c02e850d0a0a070447d860683b716cc04d869f1a2e070413b820503b6296234fc43b181d1976287865d0d190c0e181836e8d2705f42ac84e08c0f2da42c9ca670b2627fc30389e90ebe29aa303ca6b148611d42468a130c0e293c4aa8d5d150d181e6318a588b2729ac5338bb314851576029836e806f05240a2803707b205421efc5051b7d0f46059845686db08ec5bc4303836e0704455806b0edd055631e8b6510e62b4443c8b530e6e1cec126866d02aa2a3c403830307be0db41e843038606111c04b8c54898302cc22a40b5816a22aa206c221119d08b63148c330c59064660b869e821714c412c4107845a041c0c884c10c0e1d9c3898423081a33342c4810b030a062c611801700160d845998aa90705103608386db0dca03b4349422d8eb61d9c21184c10c0e1c4c0c88cd5021616442058593020e1b8c37286e701da15740b681671609041e0c884c10c0e1d9c3898423045a115c0838cd4845b1d9c30386e70dca0644260871308461b8c1bb840d002e041c0858685178a1644116855780fa01e42ae422d97ba155c1ed88910d421acc116862c881b0e8403e840d17b9064621187670c0e130402086e50dce06423dec0b102a11eee4068b1f07151ae624386b88f73277c48289471182271c6db82ba8ef719dc31447778b361be460c800514b11d7e5418a590de62742395c5f9169905ce19481728a6714d43d184d70a651c2637889a485af075416b455b8ab62642353c30f127919861308d728ca71d9c25b87128ca30ba4384439187220e0a300c329129917a6683872681c7038c64e43898166044a125c76d04fa092a131c93d1899092e21188d480cb01943bd414b927a098a032c72100ca1b942c240658e42019437585fa80cb1ef43af8b691b661c843798601057e23bc3188715071201945418d910296173c330842304961944378872b08f61a9c28c86690d9a09941a687fb0fee1fc45688b250492117c2f48b7710ca194a28ccc130f22223409987be84972da46d986f30e42180415f824a80cb052c0328660849725643dd414b96d236cc39086f30c021f04541406591de092c0a585b516d236cc37983890e42180415f8065111a1e4c6c885cf0f7a1d7c318842319d61b32125cb2f16d236cc37983890e42180415f8065111a1e4c54987b91a4a1dfc3e48a830f7a1bc439584890a3101965b486f307121c543dc83fb00ca017c030877680cb1f5c5b486f3071236cc38a83fb0f721f4c5b486f30712304c6d987210c021ef43af8b2f00ca092c1e286530de21cac23d848904921a9c32888650bd11f5e5b48db30e421bcc54186008fa71ddc25587ba8f7b1c84379860116d21ef45418db28f8312143dd47bd89021eee378872a8f73190c31c8a4680db16d403685cc8e7b065417a873c8efb154c2a7800a8ef7291431b8a508ef316d4366475f8ebe28da3bbc777148e19143cd47778c7618dc6de475f8c6e28ea3a3c4c318291cae50e863714311a9e5058637140d19864fb863713e5194e4d789aa8ca325d431b89708c4715343a346138be2107c36445df8bf220422bec5ed102115be15c8283065900ce19280328a6b14d4194873a8ad3063c3b686608aa3069c39f41818b7606040e281bd016914de29b8af28a7312fc5b645118ade2c9c24185290c2501a63058b7e800310bc38c84d509a6000408c806907a112ae194853888d719bc193873888271f5c0e7436b98aa16ac2d481ab06d51026251893287eb12e422a8c5b01650f1615984128773131c255437585062be2038c0710aa1094e33b891a82531444204403b813600ea05bc09b19b1) (ReplayFast.packedGroup 6 0xa7402e81530d2608c41b781bf1156071c5728123075e36d214ec02b00a61a32015c2c500560a743278545058a00ac16d864d0cd21b6c3718ccb0dca18940938305064205b427284eb0f22295a14ec2c500560b6c32686e70dca00ec02e817d16f20a7216dc02b058a1b9c372803b061205bc46588ab0246139c0a2829c80571b940ab802b1471055e37386e5143500ae36d86e514ae1b8c66585290dca1ccc16286e700761ba403281570056030a0abc0650dc6332c29486e50e660b14373803b0dd20b6c015c1570c121c3c39e82f104fa14e41a5802b166d0b6e3728a4500ca1b8c66585290dca31ec16d85d313bd0b6e03286e319961b945a8869d107a16ac1838991035e26b2162c35f0db61b943718a390dce286c66589f5007631ec16d82c5097e25cc28883f285b71b8c66585290dca1ba427582db16d220a216dc88b17c6220452942c58db61b9c372803b0dc611441c08c8511fd0b06316862f1532172c388864c853b116422a84bb190908b6269882710fa1c9a0dfc303038206dc23184df11560f040a841b38dce1b941168629053219343af81bb1255055637486e502aa19320c1c1fd098e041a0b3c4c910350556262804303661d9c37386db0dc601ec38381850306055438681670b2216343588299037e19f42dc81a11a9e18b214cc505007506fe36d86e319961d9c2c684eb037e07a2128c029005a22c44d2898913ae288c2a089be83d300a401689ab138a084c45e89dd131e0b1452641bf935a26443dc8a5682cf1bdc2628043036606140b6816b02ce2a240874155830a1d9c262811502aa1c4a0c1c1850ece13141768d3d022a055635b816b0b2104ce2c08c39131d03b649e8cda81b71be43808cb51a65020e38a8690806300a401684f1085e1c5431e85f50e4621cc56888230532055426a402f831e1d1a016c0ed005a00c447281e91222241454188571b2224042f1818311d900b646e802d11b207a4488803111ca0afc4828959026500b60f489110062239415f8083005a238401780bd11f900be482813303d22f6c488402d920a06fc486802f12321bc401888e5064a07a448882bf0b4e1fc44438a9b010623d41c6824911fa00b447c89150ec2036a0dfc1e9122200c447282bf0106241454387011b22240423a85dd18c623b2099c6f111e9020e04188f50de22412041c8f103d2244401888e5037e07a403f891080631bcc482402f8dd62412016c029064a1c5447a87e10fee21cc017802d111e2efc2bf814d17420a0c15980830fe614c40998d2507d20a4440f8503087e00c20f4c6e5120906fe15c82bf11c20c64474419f90362ba436340ed96d223a2044c76701da141434284b70846333420e813f01122dc20c1c6f111ea11ec24088f118ca23f208dc9bd08f626fa065c06b02a1021e4f589ed09222802031c219023622aa030cc5701961eea02fc18310b61122025c357041608340ea8ab6809325544d3404789fe30b2014c049008e012c02f806100c600a416d40858a0e17a2041c2b306e900a63e98029127e251c25687f480530124025805f00c2018c02380851b7a021c2e8894f128e175c49885cf00520c7404189210846067c496876d078e16d42e4818717fe24741ac8700833f251c3f686db12ae0124025805f00c2018c02380851b7a021c4a385d7126200a40e681bf12520c7438b83250e2a1fec3fb87f115a20a9c3808b25018e148422f83991271021618e8701010a253c04385dd1262251c23a86f1127211ec3354087863a1bfa042c31d00c6018402f804b008e01245b4892d010a18c432586570f360b044ab408596d224b414e8083124217fc01481cd037e24a418e8087010a07a44ad819f06420d443fd87f116fa0fc449241e996d224b404189210bfe1b046628924833f1d5412886230cfe067c0f446c1805207340df89290e2e0c9436087fa853b24fc5b4892d053a256c25686ed12710a7601481cd037e24a418e808312421c5c19287fb0fe22df46288925126a070c380829d16ad067e0cf85ba8e2f06fc494831d010e02141928350895b1204256466b98c624d21acc475091216442a48938829700fc177818f0926344c0b58169029609dc1ac4029895a018c030805f0096011c0248029126a11ec3eb402988ea19ac19081bf12520c740418921010e018c030805f0096011c02488010dd61bc44ad8939090a12042448931127e24743e485f90e2e02f46de894f124a2b3418b8283015e255c49687150fb600a42d28b009003018c030805f0096011c02482da8fb706fc6c889288cd7018c030805f0096011c02482db0fb61bc449c866b129e12b438bc31d01062484031806100be012c023804908ea11ec49a87c9150e36f2335c6f112721bac4ad8717037e24a418e8083124202142568481091211ec49f891d126a0c5c2b480bd12ae24b4492834f06ea1c543fb845f0cd51f6e498831d0e02018c030805f0096011c02484850faf24e437882da8e2f06fc494871700c6018402f804b008e01244ad86eb05b51f2630289328f83047c4554717864a2002258cb73178912b6380831d837e24a415c82bf0f9106fe3798946817b02f414e81bf1789020e02f80610092018c023804b01060b6a160c7170051072e1bb8450810712c425681eb0396020c4ab84b10dca254c024804b00be018403180471b7a)) (q (ReplayFast.packedGroup 6 0x5400b8013024e01e41114013824e05b43b7801300e63704408816d024e1dbc00980731b8215f422b833f066613944aa816902be0f7c3788633040601c2039c12702da1dbc0b485b302ca0dec02981bb02a101c62258633099d004e093833f066605b4272876f12aa11342278dc1102217ac009857d00860be46764013824e1dbc272844f1b82113428680f90026170c621405781d2139a018c03d0e75008e51f8a211a6a148c04d8a30800f1b9436d8a5700461b9451c8b690dca277c0ab86e30db6005c49d8c7b19960b944428ae900622b3c02b8007097e1b8c36d8017127631ec66588b5134e1c9c283806e80af001c25f86db0046005c34c403198f61b8c665815705ca221457480230db6005c49d8030800f055c01186e30db62da400b86e7184e31ec66586e9024a001c2ba84ed1a4202844b6896512d225bc02b82e4800f1ba401186e316d21b9c36d812502ae005c63d8ccb00e2059c0038115117226a40e389da80e31ba401186e316d21b9c36d812502ae005c49d8c7b199625b44b2896f01c20b92003c28902ae008c3718b69002e31ec6658167000e01cc03889c880e703244ed89f1064a1ae2003c1570dc631ec00b802316d2059c06486db12761b9c6138ccb0976051c27584ef08aa11444ed80bf06ee0c9459282bd00e622ac44381b90fe2001c6b64167944e01c44ec4147828e2f2c4ed41478192120c0b38240822b067c2b140e195ce2212050c167162100c6276872680470b0418682db0dc6005c49d82c10ed6051c63d8ccb0dce1b9450d8a2b1412295c05086d3135a204c4b984c507c6008c4c88d8303fa180c4fa874b10de2912011ca2b1996282450d80a1102625cc1f182f314ae097c460802308f227d41f687fd0061008e15a81eb1456332c5048a1b0142204c4b9818f05e6131412f88c1127615d40308023101a205c58f88230fd60e2c5f884d3018e187408a80a300860a4c1d181a901c1008e0f583e305e6028452b8a091996097c51588c10ed615d4011844101460da465883b500861d6c6c580318e9600c452242db860e0b02062c0c500550b1636d89fc8583051c00b86e319961b9c37486e50db6295c50d8a2b141236dc29d42bb816a00aa153c8b1144601bc4d24147896e005c63d86e319961b9c37486e50df22da436d825f13be20a4192888515d2051c4d682bb05060acc27588cd08aa028c0f38a56828f0b045b486e30db61b9466586e90dce005c12f8829110e2c843f88c7b13be0c9450d84b7028e1a9c22a85ef12e6032415e83ad054e121c0e689f511560ddc03981b91ad90b065b486e30db61b9466586e90dce005c12f8829110a2ba457d84eb0577053452b402980521542019c02917e900b6016802900650166016802900b10a7601680290a650a66014802d06d509a6014802d057508a6016802907890856014802d0e8107a601680290a8101be016802900dd079e01680291905071e014802d04d106fe0148214837b00a40168d26836700a401687aa832300a40168228830700b464d4181805a00a426b4155805a00a43c54139805a10da083c0290a050346016802901a1038e0168784800700b400140cb805a1e0a062c02d1541030e0168029151d030601680290e0902d6014802d0f45027601680290f110226014878680a300a4028408580521e7201dc0290efd00ae0148798802f1b9c372803b00560a6464e84b7002e32f4042823f07fd021637386e5007600ac64e8299002e32f43998369096e1a1436d86e319961ba407182e701120bd40428107190a030c27085210eea295c44380650995022609c8c5b115606ec04e4085802e1b9401586db0dc6332c37482f513be031452281bd12aa26b200bc02b002e1b9437382991a8e00ec25b86850dc602140a38c91046201cc45581b90322312a042c02b0dca1b9c01d8685028a324437286e70532351c01d83df0016087c00b86850db61b8c1188d5516d218a4544836d0322027200bc6e70dca00ec25b8299002e014c3478c5b0cfa02d40c081a10365005e37386e5007612dc00b81fd0c12194c04482eb118d005e37386e5007612dc64e801706c6060c0aa8c6e802f1b9c372803b193a0a646a383a1096e010400b88c7190a051c0be806b8c9a246a015c9550db601ac5b486e70dca00ac63d86e31996021451c877313be286c5eb80ca810b1b9437486e70dc600ec0158b6900d626b430683b9024a03044ef802d005231ec3718ccb0dce021445c8a1704d225ba042c029005a31ec3718ccb064a1c5425d86e70dca032c458896b00de05ec04240cb8a2225ca035cb690dce1b9401d802b0aaa1b8c66586e9019613ac28581e900d6295c4ef89ad037b1c542ad874a80d71b9c372803b0196017403586e30a16086423b84eb16d2332c3748a9902de0b042158a9f0cd2193426c84dd03ce21d409e8c931ada0c840a880b30f220492065cb690dce1b9401d802b097631ec3718ccb0df2115405186db005200b44d68a5713be2334037406b96d21b9c372803b005615542d880650e661b8c66586e90e4a21cc56883a70ee900ae035823f00d61a34015406b80d61b9c372803b00ba0efc01586e70dca00ec02e845908a21c2c1b685be80d700ac37386e50076014c1b7829d00ba08c40a988ab037e02fc0de80cb00d6118c3b741bf8dce1b9401d802b00a6) (ReplayFast.packedGroup 6 0x28c450a870100fe11d402f8485140604644f742338f1a27ba117c0071462173c2fe8d2313dd020600380811461088e37a89c0842f0b2403f42099452026c52742078bd60df42df8b0f06da16b2101c05f0e0107f633b86cc82bb05ac0ae41d5807e081c15b81d5001604be0598146812f1c743938b0d0e7e0a5c36f828509aa134c12c812f07ee025a0fdc2bf064a07ec2b08b2483f722343c987010aca0d3a0e0c00714a906262fe837d096a108c09c83cb0382010209cc4b5023324f462e40b9817223ea04bc14d10e6208c38a873b065209340c480c10f8604e426a80971b320a1c08c4143828618aa0e9c3250451072e04a82a2835318a441d86ce812f025c19c41a389f21e520c4c535049a030a0a1c3d7001504961f780b50835044e12b81a281c71f7406140c5814a02ac062409f81c6104a045c0bb0115017e37c809f0902044c02f8955113a0b344688a3c8227017c37c8955113a027c2408a6f14f611d416f86c3146d022e177818880bf1be446b8a6f00be22ac05d809f090211d4092898c80bf027c240898d0db61d143d2847514f61be4537805f18ba28dc46b803f12aa22740898a270866022c51d80650b2a050c51c81a9147a203c2e883690f3e2a1c145856a835316543d2803f04f22d6443c87a9050634544e1414382862632045c09f090229ec04581438bf228e2045c1130df2235c53d803f14de11d4045870306761a841e4408b88ea29ec37c8a6f11ae00fc0458377101e193c2a2408b88ea29ec37c88d7007e29bc04f848100be022c0d480b3028506a602d81b510ba08cc54c8239101e36c42b885c9040d050e23a86f914de049602f8454811700fc04583770982085c0928a388227017c37c88d714f600fc53784750bbe044c0a18c231815050e23a8a7b0df229bc46b805f0bbe044c36d809b18d61d144aa889d013e120434983d914721be42ef8481007e11d422a88b9014602cc0da81d50de6081c4e1827700de276a089cc5d02261a4c1ee884f06ca0cea089c03f0116308c32f84e080bf1be404f848111ae017c17782e31386044c36d809f0902276c27586f912aa22743a2851b0f4a026c3938c6b10e60c945a48ad10e99044e37c8955113a027c24088d700be0b8c4e18283056213ac5378a7b08ea01745528a270e8a10cc3d287270dfe1cfc43c85cf0f52167c4998a3680bf1be446b8a7b14de11d40a188ab03a611d453d86f914de235c0a18955113a027c24082770396017c2ef803f085201f40dc835c80bf28f413b803f0bf2318c3958271095e06a44078a37138608bc0da823d039a0da41bb844f05060ae402f81130016031c1cb82a507921fbc1fe840315fa18ac5c341cb94f61be446b803f0476072a0e9c6f911ae29ec01f847514de050c63c844f115608ec0e585df101d072e30582790419050e05d814317f5027e37c88d714de29ec23a81cb013e074a0adc03f05d21afc328409f937e0ae40fd8a19013e340c4c4409f83fa027c0518202813f286c22a84eb137e056c4558aa500ba050c5118a1517f6027c38c82ef018e275c5a486eb1449056e2fc803f137e0ae40fd8a190512056c1048a1f04f2081c0da8ab684130c544df415b86ee0ae40fd8a19041207640ea85f9007e0954005885b021e056c0a84203937e0ae40fd8a19040608265438a1e840726fc50d82830572080c01f8377041222ac111845505ae02ca111c9bf05060ae410488ab04f2286c50b81fb04060ddc111865b065e285412089d705221f8456883a9144a1d245764255872e107c1e44241815e107c3b1422389d60a0c511851b01361a546cc420986c602ec50a845509d6145c51187191b31080e15c8bd483fb26fc15c81fb1432080c01f88eb03fa0cec4558a1b07260b5c1e84203996a26220fec5cf19fe26fa0fdc9330c0a17f44c488d1143d074e4aa889c83971bcc50d41b9807e0b8c455808b06ee06a40e980d5071106a61048235041506961718bfa833f1bc45154193849e188a0bec30713b105a633680c282cf0cac64a41658e4224ec38c81578dd628aa0a3c18510b6043a092c68b0c5d045612a8ba90b0e1092070c05b06e208d447d40c98bfa317a050c9730912286a03cc9710912286200bc0650e49004e03c8127014200540708013044605b4187876e80271b6c00b80e10192004c5b4809b07be049c03c877d0dea1bc4408870703be1dbc3b88237047e1b2c53982d081c302841ec817d00ba036e11f85448193028400a812700f2032419f82228193026c69b8b6907be004c0508015024e01e40ef80e104460c840b68165032603e406486ff0b9e1c0406d8c6b08fe235c19d86fa81f326d44f38a23071a2902064c88515d21c04064847508fe13ac0e540e194d6008c534858508e2358a064c0650e4500de0938079198e088c01b831e817f044408781fb05f1028609380a109ca142c3b7809b198e02fc10c823b08720c8427586290cd203240d285c701c1032605f812701421dbc10c84e50136331c19984390c5219a419f80170a160f7c0b4832109d6054405980c90de203862478a568193026c37b81250ef61e442c940a1817e05b40b580a0817f01ec1d5816d0d6a0f740be407194d22d645254013824e01ec00b801300e2331c02e876f02fa05ac1ee80a1824e331c6da8073806e22aa038c07100a62a7c2fb823080e3)))) (q (q (q (ReplayFast.packedGroup 6 0x2da029c1270246065402980368073004c07a8127001e03a40918c91006f054c4558835001500d600381570e2a29a2007c09b0026134401c8045001e055c3bb8035006e1bf201ac01309b608c411f8034801f1c540038013007229a409180f504622a642f0801501ee034c1ec81270dfe00d415882191736103c0be800f0916255416c82af041d01165268715041100de003809b0026049c01a8b9b0c9a0f6427080f50e2a055c3038505142611ec51286f1040900d61138013800e00d404d801300ba1c541ec84e7198e10e468b86270c0e19dc52c40358136004c02e871502ae0f642738195149e1ddc570817d119602dc37e401392aa026c00980350e2a055c4db803716be015c0298083149e1ddc67f4037802600d45b4804500d603dc69f8073067a002c0b6816b006d01ce0038d3f01ee026c38a89b713d2055c26886d9010601cc455814502a2031c0b5800b043e0c141908b770fde1f8c1478d7f034e1ddc2ae820880e7086411f862880d700d438a80bf008b026c01a871502ae25540664035800e004c5348b6913ce011416a82c9057e25ec4da89cf00ae00d43de404596d225540098045067a015c01a8151028a2a2435582fd067e050a01ac0070026015c19e8a6901aa00d406f897b0016288c69f848900e5015e5588db507ae1a5a022c00713ce26d4534801301361b5407289cf008a015c2068b5f029218c40298a4d00d6069c3ff87010fce11d455c8a570b5e1bc41b488eb196501ae04d8db504ba2bdc2724057800e015c5348151018e2ddc3f887fb069e1c0423a80f312f6035c65987ad0e89015e0038a690db21bfc14887e10fc62a6c3fc82a117560d341a78701039a031c0f7817101e211d44cc897b0222043c0ff8a9102a101160a28a890d560112009c00700ae0f5c3128621060a355403b866102fa2554005801302be0cfc0ef84e50292067c09e806b02a202fc38a80b10de2295a05fc09b02ae065452787770dfd01ae04d8b351ada02fc38a806b0de2296205fc00703be29a44da8a11195225ec5c580be80d71c540418157142628940cd89e880af13a406d87690b8a015a02ec3d909ce01ac06d800714d2345c02e8a41091a284207ac12309ba03d4074803903ae246c60041d781ea03a426e812703ae08a400741d78d16295a07ac4dd044210e4316407380d601cc07484dd156101ce0a4840d000e01ac5348b6913ce01cc1eb8aeb09d214fc520873112f603d40a880d51506273a07ac0b3016101ce005821f119d01ae1ec80730246049c035800700e600e40eb40738446288c1ec809b14da1b5c5b48ae113ce03d42a18a4108720c6c31383670cd20e1c1008073139d03d657082331736232c68b80f50ab108ce35e8d17047e1aca111c3d904462b843be822988723382111c3d90246049c01c806b044500e609183d90071088e00381d794d2178437e40d3800e03a40918a6904622a6402985e10dfa001c09180e904622a6402980f707b2049c5348475044628441148a230ada248c3a284851a1a351c23e89fd0c1e087c2ef81d7007e0b8c31780d3050108a600383d914d236742378a41116e125c1bb89fc8447001c534843b091a32cc6ce87a481eb2b8404d82290a7e03d402986668163001c5348cb30e02088c058897b05aa2512111c00714d226d415c8223139d08a65368d491276109c69f42238de6295a039c33f024e324c6da8cc702d601ca108c09b0049038e071821083970a9c4eb419f82920c7a0b2c01d003e0a5a0abcccb14d504a605c870081331b740b7862704fe06a436585f110ed012604c81ca804b00940244075894631f2012c007146200945138b6913b20e3403a41218dda017a05cc6f100bd009605c8007004a28c4090807f14290486111800714622da44ec82bf0e0200940038a3108f601d2012ca03004a2da44ec800714620b240904081893a1c02012c025046501d651586f11429009651586f31406081c5148b6913b2270401285f1010228ba012ca03004a2704517820714522da404089d8804b280c0128423025228cc0ab8075146a1d5433f86c904c608e43684157800e2da45018a3113b2270415f8207145232d44c5407596d227042ea8075000e2da451889d9057e1bc450a88b50e02256422f896d017a269c12d802c80eb2da44ec8207145205940038a31057e1bc450a88b5164a08a44428ae912b225b405e89a7050608542d28ba0804b2da44ec8007146214840cf8a1500ea055c51a8557047602e41208423145617c40128a290e0201fc4ac885708ea280c4b6898b17fe00fc205867b07961bcc0068d4f0baa094c0328d62848302e4119c0071462067c1198a14847728cc18b8074846705044f741218242269a03ac007146228bc0cf8a15017201fc5c886ff140627bc03a8c65145508be36585790d9908a600386ff1461070e11482831b0105f6130816d081e002a0adc28319dd018e10f821900c6002c49787c080ef0cc403b413b85361152090c00714620b4c16a898b017a25b205cc0b91456048437989c08243001c51882bf02f9046618c84bd02b604ea05cc9a7000e28c41648120804b001c5188a15004a262c169870100fe121450189ef040e28aa012c0071462285411780250e0201fc08c8485140619641194025800e28c416482bf05aa269c4e0896d038602e40124119800e) (ReplayFast.packedGroup 6 0x742014c1c102d6039412080a7005203dc37886a3013a1c6c07a80b7004602c421681c900aa203441787e109f601445c18031007a159c62c8737049a04941d2861b0e59014635188cd09f20334028830d053e03c202ac71b15a21e8430d873680532da4014403181ea02dc0118030805307040b580730c620f4c04d81eb014e039438d873501e21bcc06b81530de2027407a80b7004602c42168179161207240fa88870052015208ec5ed0d06076413985cd0d9a077c2dc41158bfe2e0207fc27906e102ae0558d98814f2da405340e3848e038a05ac37b0b71029e0e8816b00e61cd412080f501ca2334318872102c618ec31c80d3014e13ac27e808500561ec408a80b501fe026a05ac0eb023a03c407a82c70276028c22c837d017e02d414e828e816b05ec3f487e317c61fe420a817318220c9c05a413b81e223340378292822b01cc0e2809b03821e3439a872101a603c421d88cd0bce31042dc8ba906f608d408a81b7012602b40378298814f039431c863b02c605ac039843b0482233431880a7038a026c02b88790fca04ec07b85ff0382310411585b9034e06dc095837b052a024c63b808482771c6c09d873f053b069c62081c0838b1cd439080d301ff07140e040a781ca18e431d816302d601cc38d824101ea18c407f8955014d071610383d30389029e078817b119a026c1638bbb0bd23664297852d064e029c15d40ff81d61e3407f41c59882179c0e2429b85060a6637980d68527062406b41d582c60752120c189048107160e281148483035c141824084bf1bc40e0424192aa026a113c2830dde035a0eac3130199074636d80cc83930f941f483e7114a2c6c5c1405180a22134324411d88ea047462e80fe836b097c120800a834b026c06b80071761062637981c082d7166c0afc6db02bd058e072863501a9041638086f1020904e654389b0819303240b181d08193062409c86590191051e03f89a4817b12d43e4401193ae03c423a820100be1224103842312ca111401f80bd016624f4455818b001a02ec0d2858b02d619ec00882730392089a059c445072e00fc21181f904f2075411e81b50d9a02cc0a385b48523062c12b858a8233130c0dc82551a1d003e36d800e817b02f408c428b89a21472142c4d107b50096273802485031384012427789ca0092074c0e90049098628680248247048c0124127824e009212fc553004909762a1802484b714fc01242598a7a009212bc50900490956282802484a70f5c01242418a9e009211fc3d9004908ee390800f1529015e3908056800313c4000415b8572056a0a5c4bd0295012e1aa804a84731c6c14e402180420a62119c7190be906e625e81b882e70b1c0b942318dea02c2115c5ff0551031600e80c484531c7429a40af8bf202ba113c5f9056d088e6ab80b6811712f404542218be2095210dc2b3176100a600f802884331a043094163897a058a107c5eb06f1003625c800c80f301e4039420998c22332050c0a10381046e08d80d6833308ac0cc400580260012102c745019908061dd80f083ff32cc06641ef9b5607020f1caa70199078653c80d683bf0d841bf41dd8d8a03da0ebc0070de630ea0e6c4e90049001e00381de837f001c1a04023800e008a038c00700e1068e00387ca832b001c10d4005800e00120c9c00705b905f600381e0823b001c08e4175800e0bfa0b6c007066d057e003858482a7001c2384149800e33e20a2c0071325050e0038c6a8277001c6454111800e23ca082c007113903fe003849881ef001c4cb40f5800e28fa078c00713c903960038a5c81bf001c17d40db800e0be206bc007139903560038a6281a7001c3b840cd800e29a205fc00713f502de0038a208163001c537409d800e283a04dc0071365020e003897880e7001c525406b800e29ca031c00700c628fc5348a0f09f2004c0ab800f00d61484292802500e619a43268c9306421e42039c007001e004c1a48a3f14d2018c03581570a4a0094290895500e62d7c0b784390f9901ce07b874f033d01ae009815700d6001c59283b080d7001c0d18a0e80c7001c51f8a69141e004c0ab800f14de2884011805d885a13e43938bbb10f221cc0bd817516a62c845688af50886119421a8b25049a06fa02bc00f0e4d014e4fa81dd0df900de2cf8cbe80271bb4308801300be0b2c0038663006e1bac4ef403780261bbc37686eb060e26b402f8b97138d004e33c8013006e0d0a01cc60b08cd00de00380530cf21d54376803900f6152c21080570b12163c02e8037099a242c22c8941190a104201bc679031603fc0828abd1532246c01b83d502a1017603d84c317a5015e33c816f062e24f40a4809b0a39014e19a805c8073014c02b87550cf2192c01c8c890842018c6b7834480c7015c02ec6790025015e02986110dda017c17b40538cf2192c5af862701360cd43ab85a3060e078c3c08406808b001c04d8025144210cc011800f14d2309426940398c96363a007c00f0e3e026c69b40378c52018c3134035813a2152009c7550325003e00780250e320edc49d400f8136004c093800f01d2088401a862f153a2d7c3c783d700ee1a5c1a340358026003c0748221070a001c04d8013024e19343ac803909a2003c074871500a601145b48607006a048c01b8d470c42002c2708c17047a106418f84750276)) (q (ReplayFast.packedGroup 6 0x2e6413a800a800301640e0818d0dd6000201bc00f0346089c3d04001801e000402c80d500aa027404d807300ee21e43f286f1016e00dc106407d801e11ac03e8063801e180202ac6db001e018c44288590fde01640ab8073019a000406a863d013a026c466807710f220f45a9808d0de6035c141832d02ce015403e803b004213fc1b98431014a111a046c1b1198101f600780c302d20fbc65140778db6003c54a80cc80c71b6c007805900e603340008b5501a9016600080591346281c5068d0914b501660008b6900b226ac0eb806300d701ac37f406393ba2ce423d801a80c31bcc4e2405980022da402c806b00bb075c37f405980022da402c81d70e02017468486f10401017623d86f1143d01660c680010271006e3788a1880031b6c007801b019a0274000809b16d203c403180290346016410882270389016600d81c10036000404e806101e21bc436d800f02ae03d4066802300ba02da023c6f300b201f200dc01b00ee05e437986f5008d01de00d81d715fe006c0bc80770de6291203bc001003605e411886ef003605e4379813714b2006c0bc86f50036000403b81d702f205ac16786f31472023400784f904fa182c4b98a1b074e016421685a1106222140c4408d801e13e41468b030eb901de0c689ac8037000400d87011412018637880b08037000438080b1091a1bc451c4001803600040e0405984fa0bbc0c34055801e1404055405383621a1a00dc01b00022822018c123153203a200dc001148a000401881e50036011e04380528063000402380590062176403040318062015402340618986108c144899080ab015437f40598062011c02a84c30846000437f85cf162a00fc222803907960e3c1c1405583ae05ac01784390495011e0188001195225ca018c0011359006e37a826c80031bac378800080071b6c06b8157019a2334001400180b2055c04e809b00e602a405b842d000211d423c80bf0be2108c37980d70036090436d80d7013a02dc23c80bf02ae033446680f7006208040a98268806319dc21185f10eda00bc21c86c880371b6c0078283019a233401481a3037a1e8407888730e5200ba000c6db001e016404e80b7085a055c04d8073019a233405480010de605e406b8283003603dc018815301e2079c0c881bd042a2d4c65d85970362011c06240318be601da00dc6db02ea02fc04e842d00e603342ed8527003616642cb8031018a190c3a18046806306bc3228b30803702fc0398b9f013900060188059013601cc05486f3003605e400080f68037108c05740018db6035c05b8157013a033446680010007054c13480f080031b6c0d782830846130c2f883a30cee1864075802f12ba01545cc84eb0a420184132828b025602342cc85970306000c065879710121f1400d80010fb2206c0f980dd17e100062168ad5104a011c0008aee811b003c2168b8f011a217a018c6db00b2068c04e80b7085a055c04d80cd119a1bcc01880d680b31bac37881c908ea016450380a9010e17c4211824113460b7c4c340598de21b6c00781c908f60a840c680590cee021c0ff8a19144a22c416f89890de60f1c08d820103960a0c016843f087a1cfc3d4859f0dfd02be26185f10481016605482a103921bc436d800f08f611d42af8087077a07fc50c8a25189e18dc16f8989007e088405782010e4a21e443987f115a21bcc08d82830ade056c19281c500b101de13e80768543072423d870883931c040c6c6f302f102a637586f10de605e41508073013602740418157016e035c5ca80f10eda02a433b818d01ee0c2c287418d8db60a0c06681af073a072405f84f100a902a607281a3015101563b686770be2108c5cc840504ea22ac092818d060201540fb42a18de605e40a4c1490e01005e36d800f002e29320e4c515175902a638d80b701060a0c04e80a9085a2dd437041b5836a072413b81270015023e14082770122023a14ec42f17ed0a6e37880b68413082444f42958ce20342149ccef03650a26305803f088a0e441e541a98be606a2111c2231431091e39c83250ae5090601f844507960e4c1c1423f824e097413b423d8de201aa106c42d05361ea20fbc25d001500d601a867483bf27745238a4f1492077c4e2409f94b236dc59d40098012027a0eac23f03a903a607481270c9901e60fb8a8700f21c020fbc9b112ee07dc5ad410f818e06140874025804a30f413b41df864a116a0eec5fb0e4a29b20eac3770d5907261298280802b00541428ab0838b13c435d40e9824606dc55e80e880ef01dc2b441b7847e189a025c6f10bf200fc025418f831e0a0469885b882d319bc0b4417b8d1605ea03ec0af00f601f20a5c16f1155012e025814a831f02d45c0815e83131cdc1cf8566830f00fc3058547047a08320bdc2530c4d03b645580bb01d901de0c7876d0b8201da03ec60b04fa01f420f877906b905e65b4800682e7048c012416b85120b340ee41638c0a10220afc0e904ed016e02d828a8277160c3654029831200a2092c2571155029e0c385b480ab108412d858e806306f45b480f080532554014815f16d200c418b80cd01e2026c00380550c22055a02ac0d7050623343188325053a0852028c43316b900a60e08029007b1bac0ab402982d601cc014809b038200f42f3852b062100f601481d5013500a6014803182c6) (ReplayFast.packedGroup 6 0x10cc41b82870dfe169414b89590159004636d800514ad003625980058dd600140068a87149d0036002800d150e28dc5ed801a801b005400286a3001a1b6c000825516c6019a006c005150e00344428ae9002d00360028011150e1bc400286a3001a1bcc0ef40158252001400a8a87005e1bc400789dd117a010450c85310de62714200802d064a22343f28793038500be00280110d461bc400640158db600145438a4c802300140b686fe800b004400286f102861c02002c011149e001467d89fe800b000400282550022299c00a805500990056000800504aa00445278a670082266c0178be913d10046002804116d200540088a4900761bc451b89dd071a286201dc04d13e61c04242801a80232da402080110076278c378805f167100ee01d81930dfd019e11f817b03b500ee36d8001000a09545b489e31192299402086f10076075437989cb1282028c037403b8db6003c50f8a6516d21d94380887910e61fc456886f30556117c2bd4011802a2da4002803b002204a2015c02b0d9101860ea86770432052c3978b5f04c209dc1e0846302a100462f980010082095411f85b5009a1bcc03080110de22a640b982530736002c036824e80c3019438086f1009f003c0f0817d050603ac027872505c233cc43c8873012a1fc402ccad1001e0c94592873907f6056422f80d0809f03f44e9404d8002095411f85b50be6016425a8423009a096c00581d904e6045c5a586f301be082c1d98576809b09542c5890f04ed00ee5b4803b0db61bc407c403b8db60054000803b19f627f201dc6db00b21bc44bd89591445005636d800f16d200140208001007622f45268a4913ba0054392887910fe1f943c9806100970c940e140158db6293400a80d30095005636d8015149900ee01d81bf0dfd00ee5b48005007604a2025c63100ca19dc04c403b8de200ea023c0fb020100ee020808d00761bfc2ec898313121bcc4c08701064a1d44170403b8002005612a863100ca004633b817b036e1b745af81f702bd003637f80790b9e00ec0c94005808200540028a4f001a1bc44ee8a19086614c437f8701002212144f940118db6293445e81eb0746179442286f30f9e27141098325037a358c0cc8214801b00540028a49003600340a089f2801b011c4ac8970800b1b6c00780150082003453380050de629844e885950506077443c87a908660432006c70101722da437f800d0082004411e800f13c6287c21985310de62a044e58d630b3a07d2008c6f1002100d60278879107a1f9405f401196d21bfc2eb8701001a010400889ed1152274c2198531006a358c19286f303c100d62ce86f3037a0782008c00f0abe2da438084750dfe175c2e7800d002a07ac02080010876108c00881f9009a1c9443c887310fe20f43f28ad10f2602fc114804f00ce1bcc33b804b0c9e2a6449e8247001e00d41a68245036500d619083271556047c01a8a9d078205441f5821f02ba002a033c00f143a14c437982ac809f003c392887315a208a443c87e502ca21fc3c9882310f621242ca80ab0f8e1f7c0578243009e0f3c0bf8aa30c3e03cc3398671112a09ac071834c809b003c00680410dfe173c5b480150e02004423a800103f210ec31880650c6e191432185a50de619dc0fe8265009621cc3fb87e1082e0d4c0b2828f052e021414380f318ed012e0078ad1153608a402582490366056c4df404b864a0c9c2b980350c4e0fac142403b80020bbc0458493007e012c13880d90372002a019c00f0e4900ae43b8626801b1b6c00a8041000229945b489e70dfe1c042eb89fd00561b6c00784750be61bc45118531091225ec379803f0166273c2bf80c7001a22aa015c6f1040900560208001014e293c4c7803300ce1c0437f813301721b6c52689dd174221e437f85cf10e62b44114887f0f26208c59087e50e0211d4524843b0abe108c0fc801b086614c4084802b002a13cc11983cf02a900ae02681ad04ce0a7c14b8353050e05fc3d780ac802b1b6c00786ff13ba293445e84330a62042400a84f5012e13540f8812d06a5005636d800f117e19a4298824d164a10cc1148a4d117a00ec0158dbd0f6e02ac1f583f9148e0054049406794921bfc09980a9025100ce36d800f1492293445e80010c62019430c86ff0b9e04cc3788a19086614c410180770846019c01983e907c208b2033c1fd044a1b7413f4033801e14c421980330c8e105c27a884b10e6042c40e806702a9029e0538cb51335029e02080010876029c04686ff0b9e06fc2ec85d70266226c094855f084612d405481f913062e84380887910e621fc41e87e516422b444118793045202c43e387df017e090c057804f02fe1efc3788222817f08940d884f7127a32fc05184530b5d02c6007898304521ed440e80ab028a19dc3788989086614c445f824912b22c94126867506420fe4555809388d2024c06740af801e1f7c410802b048613d40bb812d093e10cc29884d4815708a411c8181064e304a054c02f087201da053c04116d2023437f85d90b3a260c44d86f1131210cc0de86f31301023636d81e30dfd01de3b685f1005e108c13d893c808326ac5438041135600044d886ff0bae268408286f1134a01644ac896080b312d42f980b30961015632e80a7078d01064d58cb512fd00be2f884b5005e224c02085b50442))) (q (q (ReplayFast.packedGroup 6 0x22ac0dd823501c204ec1fa402b8de6002a013c4b9040e179c02186af096202d40dd812e80231bc4005c1c1001619940058b69001200040648011028e268a008c0c9002200bc50d401184021c02005ca59135a00440058b6913be185459c4011935a002425086f500022da4460813713be36dc4e3828300de085405186ff034e11542e780108017002c5b4800d0012000406489ad004e12a406484230a9206142c5805b00d5002e52c800b005627d465789908057002c00489f5005602044b9402b800200ac30a870080570094289822a801726b4004800101922da400580279412277c4b984951671002e004800101922da4006800b118204dc50489df132213c40f48948801703ac06485fd0846117437a8445072a002c0138a51118204dc50489df1b6e271c2788191050601bc02f87910fe202940a78294804f192c5de401793aa22b401689bc8023144c47d400d80120004008801703a2233404d81570de22da400680b701e2020c0e38298802f000400880090de2003401580010de2081c0a4400d96d2179c013800d04ba049c00b823f039a095c6988aa9007616f200bc185024e097403d85e70846130c10782910b162aa4092823703fa0f740e6400d804e179c2da801700a2002c0068257024a2aa413786cb0b061b32006c5b50bce002c379804516d21bc4023800d024605cc1cd85cd00da044c182400d8bce2aa4117826f001901462f3842104b6011c0708124808f09dc14081231a62138a022c5b50de2179c022800b03b2047430b8aa90736095c0b940458bce108412d804501fe0492022c5e7031e09dc0918aa8802f16d40138b690bce108c261820f0072038400b812511560a440b9825b07b900e626184230bce1bcc222803f072e0f2c00581d9023a09cc2db8194804f095425c86af08aa31041fa80bb043900460e08a59135a0044013803787862822018c07f13ad009e5b480110002166c50489df026e230438086f51b6e271c0c8806f0fca10fc025802700ad00be10b8a0880532c74011c07f16c100460e0800900020324332825501921bd42508cdb04b200a40088281004603b404881bb008e11ca015c17d0e0100a612a86f50942096404740258d5e04541fa4023955204fc48f401184aa128412c83f5011d002601080f502ae00440e884ef0136233400080090b36008a008c02101ea055c04d88cd03a20024000859b0022027427c802396d203c402b887910fe1f943c9804b053100460108157013623340e880010012179c5b480f10de6035c0a98283042a069c62285bf002223ea010c1290011005e3e881a1188900260e08a390012004e380848d141100260e082031472000437f87010026173c24d837d001225ca009c701092e27d2008c12304c20092004c4a711d636e2000c0010dd601c2000c071000a004404d800116d21bcc46681d102ae03c406b81530506005c0c88029034600bc1708d6308c20a6a001c00502ae026c03981d116d203c400180d5038218f411d805310f221ec439887f107a1f943f8869b15a21e4c03e86f301ae054c0d28049069e04c4010400396d200140e880f102ae004404d8073119a0004038801301ae054c001828303a601bc0c88215107a1fc40d58049002e00a407281a30b521e9c0de87f906b6002200bc8cd03a201bc051867702de1bc45e280b7038e020a009c6f300e1004600281d100e6026c00980d501ea0044108851f10e6070400b803708660a6a00bc00500e6004400980d50382074407a82110a3e21cc411868904be01141e680308027001400880130346084407a81d109de004c014809b044e00e40288210802300140398b6900220704078815703a2035411d887315a21bc40118015053100465b48011000a074407a800100ee070400b888515d2019c019805701ca18c427780610055005e0e080b702ae03d400b86f302a501de3788070805719dc36e8627005621dc0d44071800a070202dc6db00b5011636d804480d71b6c0cf400f801e07ea034c00f0a6d019e36d807080cb1b6c15340638db6094202fc00f0bd1015600784aa809b003c235403b8db604f201cc00f0ea500d6007864080631b6c600402f801e1ea200dc00f168d005e0078b08802b003c59240118db6034a006c6db063d00160028a45001a004409087008023001403586db001e00340028b6914ae28e452c89df0406004444286f5138e36dc23640118db6003c52b8ae900ae2e8427584ef03f601944e381b500620cf2006c001000a0034035875509661c0423a86ff0b9e079421180690a9a098c2c882791682002c0c286ed01410036002806b16d200440068005000229644ef80150ff21bfc38085cf03ca11d4211801704aa006c12c858b02e20d3c37a8db680370954211847513be028401c825b0232162c6db84a4802f003c0028b690022296400a86ff03ca175c2e789df0ff226b444280630e021fbc351800d03d6000400b801b0c321bd44e38db705060a4a00dc4750abe10ec0328a51006a2e8200bc42308ea296450d80a10a6200fc01c809f0372308c2898d0e802b003c00288c10abe000421d8ae916b232e45d0814d14a2190c2758015020e08fc095864d0295005600289ad13be2ba45d087e31182000421d801514361bfc2d286f50ffe271a00ac00f15d232e45d08643082e02243d987e317e6) (ReplayFast.packedGroup 5 0x3545b480f1013623340e880730006044411d887910e61f94568805500d2013406087d50012035c0e9800d0ffd002e31f813505750016003818d000a00044d8800700821bfc2ee89a1040e268c0088146800b002c0028b1d16d2075c0088022800b002c5b481d7000a001c103800102c23404162400b96d2075c00380190022002c375869f1425002e00880190012005c5b481d70036004c00587f9110a1c0408d832518261aa41a6400b8026004400c801b0012005c5b481d7000a166c57487e300ae00cc01a863f0d4a003c00584f10029003e5b481d70e01002e005811b064a086c0078519087e041a00cc0070dd6007400c801116d2075c0028007040e27fc5c88a24803b007400cc01116d2075c0028007040e002400b80190026173c2ee89bb11520a0c1928215034e1c042dd8631009d007600380010dd6299a00cc7350012005c5b481d7000a166c00088c91502272c0c8828300de074c3f287f1003207b45bb80490e021fdc077805880372da40eb801a802f00045b481d7000a001c4f180130bba274c10389d5002200c2009cb6900b90046378800680131bcc003c1c100262da400880070012282437683c280231bbc004c1c114b20fcc004801d16d2001c09b89ad000a166c4608a09138e36dc141802d00de32a43f287f1014a012c5bb870100b21fda004c01d16d2001c0028011002e007c3808009017a07ba00fc017003a2da40038137135a00141f988c1138e01bc05186ff00ea195200ecb6903ae004c37a803680370004506807f143d004e5b481d70026002400bc00114a5004e5b481d7000a004400080bd002d00460e08a3916d2075c009801d0036004200ec00116d2075c0048a5280372da40eb800502c62da400081d7002f040c37f401196d2075c101400d832e073a005c01d003e2c64451400991a22642000c00102f21bcc0e0800116d2075a000c0090dd6070400486eb001600dc010800101921994005c6ed00130044012802b16d200240ab89e9144a284c0cd89d080132da401580250022003400481d1013a02dc0a9853a80132da401580250022002c00680090052009c000859b002a13c438084750402021c08d847b064a01944d280630036028c01c803f021d005614e89a31402275445689bd002e0a0c29881d3037a0c943f28015033a200c0f640278292074404d8083013a02dc07380d6804b0044000800b0012081c5b4802b004a036c01782070086009a012c02b16d200040058207002200241158513004a00be0be802f0e02055a017c17d041200bc0e8809b01e2020c05b81c701ad00be0be82c2804f009c2f385b50972344c0c58aa911f6)) (q (ReplayFast.packedGroup 1 0x1cd400080d516d203c404d88cd03a2035c0a9806f03221f943f881c306461fe43fb8ae915a200cc02b803500d201340054003800a004405b87350002) (ReplayFast.packedGroup 0 0x2554003818d000a001c01e80090006166c0028011016e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  intro h51 h58 h64 h93 h94 h102 h123 h188
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z994,Z4113,Z994,Z994⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,Z1213,Z2229,Z2838⟩,⟨⟨Z562,Z3965,Z562,Z562⟩,(R u94 (R u93 Z1462 93) 94),Z2348,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z769,Z4033,Z769,Z769⟩,(R Z1742 u102 102),Z2473,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3725,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u93 Z1048 93),Z4129,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z2045,Z2729⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3908,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1344 u59 59),Z2250,Z2858⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1534,Z2382,Z3158⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1798,Z2547,Z3380⟩⟩,⟨⟨⟨Z188,Z3782,Z188,Z188⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z2138 u58 58),Z2768⟩,⟨⟨Z468,(R Z3927 u51 51),Z468,Z468⟩,Z1384,Z2266,Z2902⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4000,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u93 Z1573 93),Z2411,(R u123 Z3254 123)⟩,⟨⟨Z884,Z4068,Z884,Z884⟩,Z1846,(R (R Z2592 u113 113) u122 122),Z3437⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3835,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),Z4161,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2183,(R Z2802 u102 102)⟩,⟨⟨Z521,Z3947,Z521,Z521⟩,Z1408,(R (R Z2323 u105 105) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z4016,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1670 65),Z2436,Z3304⟩,⟨⟨Z939,Z4097,Z939,Z939⟩,(R u6 Z1915 6),Z2666,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R Z4117 u51 51),Z1001,Z1001⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1269,Z2233,Z2843⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,(R u94 (R u93 Z1509 93) 94),Z2359,(R u123 Z3083 123)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1748,Z2482,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3746,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z2061 u102 102),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z437,Z3915,Z437,Z437⟩,Z1354,Z2254,Z2866⟩,⟨⟨(R u93 Z625 93),Z3985,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1544,Z2388,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z847,Z4055,Z847,Z847⟩,Z1802,(R Z2562 u58 58),Z3386⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3806,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z2143 u58 58),Z2779⟩,⟨⟨Z484,Z3931,Z484,Z484⟩,Z1388,Z2270,Z2906⟩,⟨⟨(R u94 (R u70 Z679 70) 94),(R Z4004 u51 51),(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1587,Z2415,Z3292⟩,⟨⟨Z896,Z4072,Z896,Z896⟩,Z1850,Z2639,Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3841,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,(R Z2196 u59 59),Z2806⟩,⟨⟨Z526,Z3953,Z526,Z526⟩,Z1415,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,(R Z2458 u64 64),Z3308⟩,⟨⟨Z950,Z4101,Z950,Z950⟩,(R u6 Z1925 6),Z2675,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4121,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z2005,Z2695⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3897,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1292 u30 30) u58 58),Z2237,Z2847⟩,⟨⟨Z576,Z3973,Z576,Z576⟩,(R u94 (R u93 Z1513 93) 94),Z2367,Z3097⟩,⟨⟨Z786,(R Z4042 u51 51),Z786,Z786⟩,Z1774,Z2486,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4137,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u57 Z2074 57),Z2753⟩,⟨⟨Z450,Z3919,Z450,Z450⟩,Z1375,Z2258,Z2888⟩,⟨⟨(R u6 Z644 6),Z3991,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u93 Z1562 93),Z2394,(R u94 Z3204 94)⟩,⟨⟨Z863,Z4059,Z863,Z863⟩,Z1828,(R Z2567 u58 58),Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3823,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1142 71),(R Z4153 u51 51),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z2164 u105 105) u122 122),Z2784⟩,⟨⟨Z496,Z3936,Z496,Z496⟩,Z1392,Z2276,Z2910⟩,⟨⟨(R u7 Z694 7),Z4008,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1612 u64 64),Z2420,Z3296⟩,⟨⟨Z925,Z4076,Z925,Z925⟩,(R Z1875 u5 5),Z2658,Z3491⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,(R u123 Z2215 123),Z2820⟩,⟨⟨Z534,Z3957,Z534,Z534⟩,Z1419,Z2335,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1707,Z2463,Z3313⟩,⟨⟨Z964,Z4105,Z964,Z964⟩,(R u7 Z1968 7),Z2679,Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u93 Z1039 93),Z4125,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z2028,Z2700⟩,⟨⟨(R u1 Z376 1),Z3904,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u94 Z1307 94),Z2241,Z2854⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3977,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u94 Z1518 94),(R Z2377 u102 102),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z802 1),Z4046,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1780,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1099 70),(R Z4141 u51 51),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u57 Z2083 57),Z2761⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1379,Z2262,Z2897⟩,⟨⟨(R u70 Z664 70),Z3995,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1567,Z2401,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z876,Z4064,Z876,Z876⟩,Z1837,(R (R Z2588 u113 113) u122 122),Z3425⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3827,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1150 71),(R Z4157 u51 51),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z2168 u105 105) u122 122),Z2792⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,Z1403,Z2304,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1638,Z2430,Z3300⟩,⟨⟨Z931,Z4093,Z931,Z931⟩,Z1895,Z2662,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2225,Z2834⟩,⟨⟨Z553,Z3961,Z553,Z553⟩,Z1423,Z2341,Z3052⟩,⟨⟨Z755,Z4029,Z755,Z755⟩,Z1722,Z2469,Z3317⟩,⟨⟨Z983,Z4109,Z983,Z983⟩,(R u7 Z1977 7),Z2683,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z998,Z4114,Z998,Z998⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),Z2230,Z2839⟩,⟨⟨Z564,Z3966,Z564,Z564⟩,(R u93 Z1468 93),Z2351,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨⟨Z771,Z4035,Z771,Z771⟩,(R Z1744 u102 102),Z2475,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1053 u69 69),Z4130,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z2054,Z2736⟩,⟨⟨Z421,Z3909,Z421,Z421⟩,(R Z1345 u59 59),Z2251,Z2859⟩,⟨⟨(R u93 Z616 93),Z3982,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1540,Z2383,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1799,Z2548,Z3382⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,⟨(R u7 Z1118 7),Z4146,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z2140 u58 58),Z2770⟩,⟨⟨Z472,(R Z3928 u51 51),Z472,Z472⟩,Z1385,Z2267,Z2903⟩,⟨⟨(R u70 Z674 70),Z4001,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u93 Z1575 93),Z2412,(R u123 Z3255 123)⟩,⟨⟨Z886,Z4069,Z886,Z886⟩,Z1847,(R u123 Z2625 123),Z3443⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3837,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,(R Z2191 u59 59),(R Z2803 u102 102)⟩,⟨⟨Z522,Z3948,Z522,Z522⟩,Z1409,(R Z2324 u105 105),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4017,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1673 65),Z2442,Z3305⟩,⟨⟨Z945,Z4098,Z945,Z945⟩,(R u6 Z1918 6),Z2667,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z4118,Z1002,Z1002⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1271,Z2234,Z2844⟩,⟨⟨Z570,Z3970,Z570,Z570⟩,(R u94 (R u93 Z1510 93) 94),Z2361,(R u123 Z3086 123)⟩,⟨⟨Z778,Z4039,Z778,Z778⟩,Z1751,Z2483,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1076 6),(R Z4134 u51 51),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z2063 u102 102),(R Z2750 u125 125)⟩,⟨⟨Z440,Z3916,Z440,Z440⟩,(R u123 Z1357 123),Z2255,(R Z2880 u64 64)⟩,⟨⟨Z633,Z3986,Z633,Z633⟩,Z1552,Z2389,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z854,Z4056,Z854,Z854⟩,Z1803,(R Z2563 u58 58),Z3388⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3810,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2154,Z2780⟩,⟨⟨Z490,Z3932,Z490,Z490⟩,Z1389,Z2271,Z2907⟩,⟨⟨Z686,Z4005,Z686,Z686⟩,Z1593,Z2416,Z3293⟩,⟨⟨Z897,Z4073,Z897,Z897⟩,Z1851,(R u123 Z2640 123),Z3472⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1186,Z4166,Z1186,Z1186⟩,(R u123 Z2202 123),Z2808⟩,⟨⟨Z527,Z3954,Z527,Z527⟩,Z1416,Z2329,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1699,(R Z2460 u64 64),Z3309⟩,⟨⟨Z951,Z4102,Z951,Z951⟩,Z1958,Z2676,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1032 93),Z4122,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z2011,Z2697⟩,⟨⟨Z368,Z3900,Z368,Z368⟩,(R Z1293 u58 58),Z2238,Z2849⟩,⟨⟨Z577,Z3974,Z577,Z577⟩,(R u94 (R u93 Z1514 93) 94),Z2368,(R Z3104 u122 122)⟩,⟨⟨Z789,Z4043,Z789,Z789⟩,Z1775,Z2487,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u57 Z2076 57),Z2754⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,Z1376,Z2259,Z2889⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u93 Z1563 93),Z2396,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z868,Z4060,Z868,Z868⟩,Z1829,Z2579,Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3824,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1144 71),(R Z4154 u51 51),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z2165 u105 105),Z2786⟩,⟨⟨Z501,Z3938,Z501,Z501⟩,Z1393,Z2297,Z2911⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1613 u30 30) u64 64),Z2421,Z3297⟩,⟨⟨Z926,Z4090,Z926,Z926⟩,Z1889,Z2659,Z3498⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R Z2218 u105 105),Z2821⟩,⟨⟨Z540,Z3958,Z540,Z540⟩,Z1420,Z2337,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z745,(R Z4026 u51 51),Z745,Z745⟩,Z1710,Z2464,Z3314⟩,⟨⟨Z972,Z4106,Z972,Z972⟩,(R u7 Z1971 7),Z2680,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3718,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u93 Z1041 93),(R Z4126 u51 51),(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z2034,Z2701⟩,⟨⟨(R u65 Z396 65),Z3905,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u94 Z1312 94),Z2242,Z2855⟩,⟨⟨(R u93 Z609 93),Z3978,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u94 Z1519 94),(R Z2379 u102 102),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z806 1),Z4047,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1794,Z2541,Z3373⟩⟩,⟨⟨⟨Z161,Z3776,Z161,Z161⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4142,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z2117,Z2762⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1380,Z2263,Z2899⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3996,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1569,Z2404,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z878,Z4065,Z878,Z878⟩,Z1838,(R (R Z2589 u113 113) u122 122),Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z2169 u122 122),Z2794⟩,⟨⟨Z510,Z3944,Z510,Z510⟩,Z1404,Z2306,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4013,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1649 1),Z2433,Z3301⟩,⟨⟨Z933,Z4094,Z933,Z933⟩,(R (R Z1900 u69 69) u102 102),Z2663,Z3515⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,Z2226,Z2835⟩,⟨⟨Z554,Z3962,Z554,Z554⟩,Z1424,Z2342,Z3072⟩,⟨⟨Z758,Z4030,Z758,Z758⟩,Z1727,Z2470,Z3318⟩,⟨⟨Z985,Z4110,Z985,Z985⟩,(R u7 Z1978 7),Z2684,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z4115,Z999,Z999⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3882,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),Z2231,Z2840⟩,⟨⟨Z566,(R Z3967 u51 51),Z566,Z566⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2356,(R (R (R Z3077 u59 59) u64 64) u188 188)⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,(R Z1745 u102 102),Z2476,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,(R Z2059 u102 102),Z2742⟩,⟨⟨Z431,Z3910,Z431,Z431⟩,(R Z1346 u59 59),Z2252,Z2860⟩,⟨⟨Z619,Z3983,Z619,Z619⟩,Z1541,Z2385,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1800,Z2554,Z3384⟩⟩,⟨⟨⟨Z190,Z3794,Z190,Z190⟩,⟨(R u7 Z1120 7),(R Z4147 u51 51),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z2141 u58 58),Z2771⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,Z1386,Z2268,Z2904⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4002,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u93 Z1576 93),Z2413,(R u123 Z3256 123)⟩,⟨⟨Z889,Z4070,Z889,Z889⟩,Z1848,(R u123 Z2629 123),Z3446⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3839,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,(R Z2193 u59 59),(R Z2804 u102 102)⟩,⟨⟨Z524,Z3949,Z524,Z524⟩,Z1410,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1679 65),Z2448,Z3306⟩,⟨⟨Z948,Z4099,Z948,Z948⟩,(R u6 Z1921 6),(R Z2670 u51 51),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z4119,Z1003,Z1003⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1272,Z2235,Z2845⟩,⟨⟨Z574,Z3971,Z574,Z574⟩,(R u94 (R u93 Z1511 93) 94),Z2362,(R u123 Z3087 123)⟩,⟨⟨Z781,Z4040,Z781,Z781⟩,(R Z1769 u51 51),Z2484,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u57 Z2067 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z443,Z3917,Z443,Z443⟩,(R u123 Z1368 123),Z2256,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3989,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1553,Z2390,Z3198⟩,⟨⟨Z856,(R Z4057 u51 51),Z856,Z856⟩,Z1805,(R Z2565 u58 58),Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3817,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2156,Z2781⟩,⟨⟨Z493,Z3933,Z493,Z493⟩,Z1390,Z2273,Z2908⟩,⟨⟨(R u7 Z688 7),Z4006,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1609 u30 30) u64 64),Z2418,Z3294⟩,⟨⟨Z898,Z4074,Z898,Z898⟩,Z1852,(R Z2643 u113 113),Z3488⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,(R u123 Z2213 123),Z2814⟩,⟨⟨Z528,Z3955,Z528,Z528⟩,Z1417,Z2330,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1701,(R Z2461 u64 64),Z3310⟩,⟨⟨Z952,Z4103,Z952,Z952⟩,(R u7 Z1965 7),Z2677,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1035 93),Z4123,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z2016,Z2698⟩,⟨⟨(R u1 Z370 1),Z3901,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1294 u30 30) u58 58),Z2239,Z2850⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,(R u94 (R u93 Z1516 93) 94),Z2371,(R u57 Z3106 57)⟩,⟨⟨Z791,Z4044,Z791,Z791⟩,Z1777,(R u57 Z2493 57),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u57 Z2080 57),Z2755⟩,⟨⟨Z454,Z3921,Z454,Z454⟩,Z1377,Z2260,Z2890⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u93 Z1564 93),Z2398,Z3211⟩,⟨⟨Z872,Z4061,Z872,Z872⟩,Z1835,Z2583,Z3422⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3825,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1146 71),(R Z4155 u51 51),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z2166 u105 105) u122 122),Z2788⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,Z1394,Z2299,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u94 Z1626 94),Z2422,Z3298⟩,⟨⟨Z928,Z4091,Z928,Z928⟩,Z1890,Z2660,Z3501⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1198,Z2223,(R Z2829 u51 51)⟩,⟨⟨Z550,Z3959,Z550,Z550⟩,Z1421,Z2339,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z749,Z4027,Z749,Z749⟩,Z1716,Z2466,Z3315⟩,⟨⟨Z977,(R Z4107 u51 51),Z977,Z977⟩,(R u7 Z1973 7),Z2681,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3719,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,Z2042,Z2721⟩,⟨⟨(R u65 Z399 65),Z3906,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u89 89) u122 122),Z2243,Z2856⟩,⟨⟨Z610,Z3979,Z610,Z610⟩,(R u94 Z1520 94),(R Z2380 u102 102),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z808 1),Z4048,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1795,Z2542,Z3375⟩⟩,⟨⟨⟨Z163,Z3778,Z163,Z163⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z2121,Z2764⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,Z1381,Z2264,Z2900⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u93 Z1571 93),Z2409,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z880,Z4066,Z880,Z880⟩,Z1839,(R Z2590 u113 113),Z3432⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3830,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2170,Z2797⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,Z1406,Z2311,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),Z4014,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1653 1),Z2434,Z3302⟩,⟨⟨Z935,Z4095,Z935,Z935⟩,(R (R Z1901 u69 69) u102 102),Z2664,Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,Z2227,Z2836⟩,⟨⟨Z558,Z3963,Z558,Z558⟩,(R u94 (R u93 Z1456 93) 94),Z2345,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z760,Z4031,Z760,Z760⟩,Z1733,Z2471,Z3319⟩,⟨⟨Z988,Z4111,Z988,Z988⟩,(R u71 Z1988 71),Z2685,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z4116,Z1000,Z1000⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1226 57),Z2232,Z2841⟩,⟨⟨Z567,(R Z3968 u51 51),Z567,Z567⟩,(R u94 (R u93 Z1508 93) 94),Z2358,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z775,Z4037,Z775,Z775⟩,Z1746,Z2481,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1069 6),Z4132,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z2060 u102 102),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z433,Z3914,Z433,Z433⟩,(R Z1347 u59 59),Z2253,Z2865⟩,⟨⟨(R u93 Z622 93),Z3984,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1543,Z2387,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,Z1801,Z2557,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3803,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z2142 u58 58),Z2776⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1387,Z2269,Z2905⟩,⟨⟨(R u70 Z677 70),(R Z4003 u51 51),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1585,Z2414,(R Z3261 u125 125)⟩,⟨⟨Z892,(R Z4071 u51 51),Z892,Z892⟩,Z1849,(R u123 Z2638 123),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3840,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,(R Z2194 u59 59),(R Z2805 u102 102)⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,Z1414,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1687 u105 105) u113 113),(R Z2456 u64 64),Z3307⟩,⟨⟨Z949,Z4100,Z949,Z949⟩,(R u6 Z1924 6),Z2674,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1291 u30 30) u58 58),Z2236,Z2846⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,(R u94 (R u93 Z1512 93) 94),Z2365,(R u123 Z3088 123)⟩,⟨⟨Z784,Z4041,Z784,Z784⟩,Z1773,Z2485,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u57 Z2070 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z448,Z3918,Z448,Z448⟩,(R Z1369 u89 89),Z2257,Z2887⟩,⟨⟨(R u6 Z638 6),Z3990,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u93 Z1561 93),Z2392,(R u94 Z3200 94)⟩,⟨⟨Z860,Z4058,Z860,Z860⟩,Z1826,(R Z2566 u58 58),Z3413⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3818,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2161,Z2783⟩,⟨⟨Z495,Z3934,Z495,Z495⟩,Z1391,Z2274,Z2909⟩,⟨⟨(R u7 Z691 7),Z4007,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1610 u30 30) u64 64),Z2419,Z3295⟩,⟨⟨(R Z921 u51 51),Z4075,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1860,Z2647,Z3489⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,Z2214,Z2815⟩,⟨⟨Z531,Z3956,Z531,Z531⟩,Z1418,Z2332,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,Z1705,Z2462,Z3312⟩,⟨⟨Z958,Z4104,Z958,Z958⟩,(R u7 Z1967 7),Z2678,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,Z2022,Z2699⟩,⟨⟨(R u1 Z373 1),Z3902,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1295 u30 30) u58 58),Z2240,Z2853⟩,⟨⟨Z579,Z3976,Z579,Z579⟩,(R u94 (R u93 Z1517 93) 94),Z2374,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1778,(R u57 Z2496 57),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4140,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u57 Z2081 57),Z2758⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1378,Z2261,Z2891⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1565,Z2399,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z875,Z4062,Z875,Z875⟩,Z1836,Z2586,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3826,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1148 71),(R Z4156 u51 51),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z2167 u105 105) u122 122),Z2790⟩,⟨⟨Z504,Z3942,Z504,Z504⟩,Z1395,Z2301,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u94 Z1628 94),Z2424,Z3299⟩,⟨⟨Z929,Z4092,Z929,Z929⟩,Z1892,Z2661,Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,Z2224,Z2833⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,Z1422,Z2340,(R u123 Z3050 123)⟩,⟨⟨Z751,Z4028,Z751,Z751⟩,Z1721,Z2467,Z3316⟩,⟨⟨Z982,Z4108,Z982,Z982⟩,(R u7 Z1974 7),Z2682,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u93 Z1045 93),Z4128,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z2043,Z2725⟩,⟨⟨(R u65 Z405 65),Z3907,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1328,Z2245,Z2857⟩,⟨⟨(R u93 Z612 93),Z3980,(R u93 Z612 93),(R u93 Z612 93)⟩,(R u94 Z1533 94),(R Z2381 u102 102),(R u57 Z3122 57)⟩,⟨⟨(R u65 Z821 65),Z4050,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1797,Z2545,Z3376⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4144,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z2130,Z2767⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,Z1382,Z2265,Z2901⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u93 Z1572 93),Z2410,(R u123 Z3243 123)⟩,⟨⟨Z882,Z4067,Z882,Z882⟩,Z1841,(R (R Z2591 u113 113) u122 122),Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3833,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2177,(R Z2800 u102 102)⟩,⟨⟨Z516,Z3946,Z516,Z516⟩,Z1407,Z2317,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z720 71),Z4015,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1656 1),Z2435,Z3303⟩,⟨⟨Z937,(R Z4096 u51 51),Z937,Z937⟩,(R u6 Z1912 6),Z2665,Z3545⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1210,Z2228,Z2837⟩,⟨⟨Z560,Z3964,Z560,Z560⟩,(R u94 (R u93 Z1457 93) 94),Z2346,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z761,Z4032,Z761,Z761⟩,(R Z1741 u102 102),Z2472,Z3320⟩,⟨⟨Z991,Z4112,Z991,Z991⟩,(R u71 Z1991 71),Z2686,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
