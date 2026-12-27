import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1834136 : Store4 := (node (node (node (node (node (lf 1335443) (lf 106115557187757) (lf 1859747) (lf 92369177608216)) (node (lf 981871590655615122) (lf 1026937276964839618) (lf 68727060930661) (lf 125358956118106)) (node (lf 10920940896786848227366) (lf 14295916691) (lf 16846119099) (lf 10920940896786848227366)) (node (lf 169328817668149) (lf 9224371956933029609626) (lf 3440961) (lf 169328817668149))) (node (node (lf 13825851550) (lf 9298023808194401697964) (lf 1044961022799544484) (lf 116559507521576)) (node (lf 10805829783) (lf 128106595147913) (lf 139104127590573) (lf 10805829783)) (node (lf 129205167022243) (lf 990910679573217428) (lf 7449862207) (lf 129205167022243)) (node (lf 12013854871) (lf 139103053766813) (lf 3359067) (lf 12013854871))) (node (node (lf 954848893111279762) (lf 11806208975238779502624) (lf 57731139051561) (lf 138550545711156)) (node (lf 12013838499) (lf 13758980293) (lf 1080995317913600174) (lf 12013838499)) (node (lf 3154468903) (lf 122059885166742) (lf 3416479) (lf 3154468903)) (node (lf 12416622745) (lf 123710025195679) (lf 3408241) (lf 12416622745))) (node (node (lf 101715094462601) (lf 13624713411) (lf 16175145129) (lf 131954281152576)) (node (lf 1026919682631049378) (lf 16040714443) (lf 1859763) (lf 1026919682631049378)) (node (lf 132504104607917) (lf 14564368537) (lf 3195163) (lf 132504104607917)) (node (lf 1414164371881811994) (lf 141302345490641) (lf 3441023) (lf 1414164371881811994)))) (node (node (node (lf 11275534473) (lf 103916399665309) (lf 195720318353509) (lf 109961363914776)) (node (lf 14832345243) (lf 13490512067) (lf 132507057873069) (lf 125359358771296)) (node (lf 128104447385737) (lf 14698569923) (lf 208915598770236) (lf 128104447385737)) (node (lf 101716973740197) (lf 53332555817045) (lf 3408201) (lf 101716973740197))) (node (node (lf 14161191059) (lf 1564735) (lf 15638225063) (lf 128654135607336)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 12819095707)) (node (lf 11611234469) (lf 14564352199) (lf 17249050817) (lf 11611234469)) (node (lf 101167016493206) (lf 139103322218701) (lf 3440993) (lf 101167016493206))) (node (node (lf 18656460823) (lf 141300197744801) (lf 15638241481) (lf 119859250413626)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 13577312605488242360368) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 48933972287513) (lf 3547567) (lf 12819243183)) (node (lf 1515689) (lf 14967070879) (lf 3506545) (lf 1515689))) (node (node (lf 7969822190145161560200) (lf 8338874188302428700867) (lf 130307900137643) (lf 123158724870216)) (node (lf 19730382887) (lf 8781650092566125297862) (lf 17248886969) (lf 19730382887)) (node (lf 1080969475564880044) (lf 1794139) (lf 3457321) (lf 1080969475564880044)) (node (lf 7010609527555859234970) (lf 9445746397716005191888) (lf 1376296) (lf 7010609527555859234970)))) (node (node (node (lf 1679517) (lf 106115557138605) (lf 128108474425541) (lf 125354526933016)) (node (lf 12684861589) (lf 1695943) (lf 139104127639757) (lf 128658162139236)) (node (lf 1400875) (lf 186923151458389) (lf 141304224653533) (lf 1400875)) (node (lf 828761849185206420) (lf 123709890978005) (lf 3539273) (lf 828761849185206420))) (node (node (lf 99516071190675) (lf 12953575599) (lf 130857454813382) (lf 105565196386356)) (node (lf 14966841503) (lf 120410282221763) (lf 7584211051) (lf 14966841503)) (node (lf 12685025453) (lf 14967005383) (lf 17248952513) (lf 12685025453)) (node (lf 35737953542185) (lf 9298167940976811344076) (lf 3375461) (lf 35737953542185))) (node (node (lf 10671546515) (lf 106115288670369) (lf 1908937) (lf 131953878499386)) (node (lf 125906229436579) (lf 15906611405) (lf 9445818464107210014896) (lf 125906229436579)) (node (lf 16040452267) (lf 15101272277) (lf 3211543) (lf 16040452267)) (node (lf 12416622745) (lf 53332555735073) (lf 3416479) (lf 12416622745))) (node (node (lf 87421711769747) (lf 125907840311491) (lf 8781713157805590528170) (lf 138551887888456)) (node (lf 1384615) (lf 132506252353741) (lf 17181638840) (lf 1384615)) (node (lf 12148170899) (lf 122610379350219) (lf 3424565) (lf 12148170899)) (node (lf 9224218816401005428890) (lf 9445746397715736690848) (lf 1638472) (lf 9224218816401005428890)))) (node (node (node (lf 148439304618014) (lf 139101174472861) (lf 128108474179749) (lf 98967321215016)) (node (lf 2214846487) (lf 1477237858288345158) (lf 132507057823917) (lf 138554169589866)) (node (lf 129205167038635) (lf 121510330785941) (lf 1153060609606910140) (lf 129205167038635)) (node (lf 12819308711) (lf 121510733455565) (lf 3473749) (lf 12819308711))) (node (node (lf 99516339658901) (lf 864796144299262110) (lf 130857051930790) (lf 123157382692916)) (node (lf 1008894837821505688) (lf 129207314768067) (lf 16175194319) (lf 1008894837821505688)) (node (lf 15906349229) (lf 122060287918278) (lf 3187075) (lf 15906349229)) (node (lf 1405158271937314840) (lf 9298167940976408625308) (lf 3506533) (lf 1405158271937314840))) (node (node (lf 48930482233367) (lf 9445602264933595545760) (lf 132506789388457) (lf 119859653066816)) (node (lf 125906229502117) (lf 14966989007) (lf 2056419) (lf 125906229502117)) (node (lf 1450033) (lf 1777865) (lf 3424537) (lf 1450033)) (node (lf 1531963) (lf 12986944727638820388896) (lf 3539325) (lf 1531963))) (node (node (lf 120407194820755) (lf 125908377247941) (lf 1941613) (lf 128657088397396)) (node (lf 1384489) (lf 1080987069898653896) (lf 16980599003) (lf 1384489)) (node (lf 12550824099) (lf 122610245001371) (lf 3178809) (lf 12550824099)) (node (lf 68723839311931) (lf 15369789635) (lf 1867876) (lf 68723839311931))))) (node (node (node (node (lf 1597587) (lf 106115557187741) (lf 15772442819) (lf 98966247473176)) (node (lf 10805813403) (lf 1026937276964864197) (lf 132507057873125) (lf 128657491050586)) (node (lf 1333122668064800809) (lf 1794259) (lf 1135045110511911098) (lf 1333122668064800809)) (node (lf 20669988917) (lf 9224362949183415074970) (lf 3522881) (lf 20669988917))) (node (node (lf 10134659219) (lf 9298023808194401697948) (lf 1062975421309026468) (lf 119858042454056)) (node (lf 12819112095) (lf 119311039013061) (lf 9298240007368016167116) (lf 12819112095)) (node (lf 837765199746654370) (lf 972894631594852500) (lf 210014103650366) (lf 837765199746654370)) (node (lf 12819161239) (lf 123709890928845) (lf 3391835) (lf 12819161239))) (node (node (lf 954862087250813074) (lf 11806208975238511067168) (lf 62129453998121) (lf 105565599039546)) (node (lf 15235063971) (lf 14832738507) (lf 62129856946257) (lf 15235063971)) (node (lf 4228243495) (lf 1777753) (lf 3449251) (lf 4228243495)) (node (lf 1515701) (lf 15101321423) (lf 3441009) (lf 1515701))) (node (node (lf 101715631349909) (lf 14161584323) (lf 15638012073) (lf 138551351017536)) (node (lf 1026919682631073957) (lf 14966972615) (lf 1728691) (lf 1026919682631073957)) (node (lf 132504104607913) (lf 15101272265) (lf 3260711) (lf 132504104607913)) (node (lf 103916399648923) (lf 141302345490593) (lf 3506559) (lf 103916399648923)))) (node (node (node (lf 13423018121) (lf 139100906021045) (lf 195720318353509) (lf 116558433779736)) (node (lf 10805813397) (lf 1646791) (lf 139104127639781) (lf 128657893703776)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 208915598639164) (lf 8560118005452542083208)) (node (lf 99517816152213) (lf 68725987057755) (lf 3424585) (lf 99517816152213))) (node (node (lf 10403111059) (lf 4362592315) (lf 16040927431) (lf 131952670539816)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 14966579355)) (node (lf 12684992683) (lf 14967054535) (lf 141304224686305) (lf 12684992683)) (node (lf 104465954029718) (lf 139103322218653) (lf 3473761) (lf 104465954029718))) (node (node (lf 18656509975) (lf 106115557171377) (lf 15638241449) (lf 123157785346106)) (node (lf 125905424130211) (lf 15906513101) (lf 141303419363565) (lf 125905424130211)) (node (lf 16040468655) (lf 53332287234073) (lf 3383707) (lf 16040468655)) (node (lf 1515673) (lf 1008928926708908190) (lf 3449251) (lf 1515673))) (node (node (lf 1269787) (lf 117111478853827) (lf 129207851638955) (lf 125357748158536)) (node (lf 11342766243) (lf 1712209) (lf 17248755897) (lf 11342766243)) (node (lf 1482931) (lf 1558297154291458122) (lf 3506473) (lf 1482931)) (node (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 1474612) (lf 9224227824150620029098)))) (node (node (node (lf 1679533) (lf 106115557138589) (lf 130307497681093) (lf 128653061865496)) (node (lf 14832345237) (lf 1646665) (lf 139104127639725) (lf 131956697071716)) (node (lf 129204361732267) (lf 186923151458389) (lf 141304224522429) (lf 129204361732267)) (node (lf 846776247694688404) (lf 123709890977997) (lf 3375445) (lf 846776247694688404))) (node (node (lf 99516339626131) (lf 12953575583) (lf 130857454813350) (lf 109963242962996)) (node (lf 1318945) (lf 129207314784459) (lf 7584211023) (lf 1318945)) (node (lf 15906250925) (lf 14967005335) (lf 17248821441) (lf 15906250925)) (node (lf 35737953542169) (lf 8265136760400524181660) (lf 3391845) (lf 35737953542169))) (node (node (lf 1237139) (lf 141300197695649) (lf 1908905) (lf 138550948364346)) (node (lf 99517413531813) (lf 1695823) (lf 8892402629997261095088) (lf 99517413531813)) (node (lf 12819226791) (lf 14564368585) (lf 3227927) (lf 12819226791)) (node (lf 12953526441) (lf 12986944728738600517712) (lf 3441021) (lf 12953526441))) (node (node (lf 120407194837147) (lf 125908377182403) (lf 9224444023324234301610) (lf 119860995244116)) (node (lf 11745419427) (lf 1008921229322191048) (lf 15571026104) (lf 11745419427)) (node (lf 1532083) (lf 138003676373211) (lf 3473717) (lf 1532083)) (node (lf 9224227823600260169882) (lf 9445746396616225063072) (lf 1736788) (lf 9224227823600260169882)))) (node (node (node (lf 1433759) (lf 139100905971885) (lf 130307497435301) (lf 102265856147496)) (node (lf 2080595991) (lf 12101532535098593321030) (lf 139104396091597) (lf 138554572243056)) (node (lf 102816082649251) (lf 121510599237829) (lf 1153060609606779068) (lf 102816082649251)) (node (lf 12819308695) (lf 139103053766869) (lf 3490133) (lf 12819308695))) (node (node (lf 117110136316053) (lf 1581121) (lf 1908841) (lf 125356405981236)) (node (lf 1008911880453079196) (lf 981897982156300482) (lf 16175194287) (lf 1008911880453079196)) (node (lf 8707709976289488486564) (lf 122060287918230) (lf 3219847) (lf 8707709976289488486564)) (node (lf 1405154423310975000) (lf 1826911) (lf 3539301) (lf 1405154423310975000))) (node (node (lf 48932092846103) (lf 9445602264933595480224) (lf 15638241481) (lf 123158187999296)) (node (lf 810742502202319010) (lf 16040730831) (lf 2056403) (lf 810742502202319010)) (node (lf 62126769446953) (lf 1777817) (lf 3473689) (lf 62126769446953)) (node (lf 34638710399019) (lf 141302345490653) (lf 3359103) (lf 34638710399019))) (node (node (lf 120409073901723) (lf 954875284611965122) (lf 62129722712165) (lf 131955623329876)) (node (lf 1333096279248805926) (lf 1745107) (lf 16980598971) (lf 1333096279248805926)) (node (lf 12550824083) (lf 9224371956933029675210) (lf 3359035) (lf 12550824083)) (node (lf 68723570860085) (lf 15369789603) (lf 1917034) (lf 68723570860085))))) (node (node (node (node (lf 1597603) (lf 139101174472891) (lf 15772442787) (lf 102264782405656)) (node (lf 10537361557) (lf 1630279) (lf 139104396091627) (lf 131956025983066)) (node (lf 128104447402121) (lf 1728707) (lf 2072701) (lf 128104447402121)) (node (lf 20670021685) (lf 9224371956382669815962) (lf 3547567) (lf 20670021685))) (node (node (lf 10403094675) (lf 9298023808194401632412) (lf 1062977070777794724) (lf 123156577386536)) (node (lf 14966595743) (lf 128107132035269) (lf 9298240007368016167084) (lf 14966595743)) (node (lf 1053937981860438178) (lf 990909030104334484) (lf 17249050865) (lf 1053937981860438178)) (node (lf 104465954128038) (lf 139103322218709) (lf 3375457) (lf 104465954128038))) (node (node (lf 954862087519248530) (lf 11806208974138999439392) (lf 16175145189) (lf 109963645616186)) (node (lf 11476983971) (lf 15906480331) (lf 13577312605488510992464) (lf 11476983971)) (node (lf 11879702699) (lf 53332287332425) (lf 3482023) (lf 11879702699)) (node (lf 12953526441) (lf 15101321375) (lf 3457393) (lf 12953526441))) (node (node (lf 7969822186296669536392) (lf 15235326147) (lf 1630363545496281130) (lf 116561655005256)) (node (lf 1368103) (lf 16040714439) (lf 137454121795762) (lf 1368103)) (node (lf 864788446912544936) (lf 15101272217) (lf 3408169) (lf 864788446912544936)) (node (lf 105015911276699) (lf 123709890961617) (lf 3539327) (lf 105015911276699)))) (node (node (node (lf 13423149193) (lf 139100906021037) (lf 195720318353509) (lf 119856968712216)) (node (lf 12684894365) (lf 13893165251) (lf 130307900350669) (lf 131956428636256)) (node (lf 8560118009301034123400) (lf 1744981) (lf 141304224768237) (lf 8560118009301034123400)) (node (lf 846777897163571364) (lf 68725718605909) (lf 3457353) (lf 846777897163571364))) (node (node (lf 12013756563) (lf 4362592303) (lf 15637995687) (lf 138549740404776)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 9298240007367613317292) (lf 12819095703)) (node (lf 15906218155) (lf 14967054487) (lf 141304224686273) (lf 15906218155)) (node (lf 104465551376534) (lf 139103053717709) (lf 3490145) (lf 104465551376534))) (node (node (lf 10671562903) (lf 106115557171361) (lf 1974505) (lf 125356808634426)) (node (lf 99517413499043) (lf 14832738501) (lf 141303419363537) (lf 99517413499043)) (node (lf 11745452199) (lf 1549291054346960920) (lf 3244303) (lf 11745452199)) (node (lf 12953526453) (lf 1843297) (lf 3187075) (lf 12953526453))) (node (node (lf 155035032076315) (lf 125907571876035) (lf 9224444023324234498250) (lf 128656283091016)) (node (lf 11342766243) (lf 62128917192777) (lf 17181769944) (lf 11342766243)) (node (lf 12550840499) (lf 1558297154291458074) (lf 3375413) (lf 12550840499)) (node (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 1523770) (lf 9224227824150620029082)))) (node (node (node (lf 13691617436) (lf 139101174472885) (lf 130307766132933) (lf 131951596797976)) (node (lf 14832607389) (lf 1477229061658452038) (lf 139104396091621) (lf 138553766936676)) (node (lf 102815948431523) (lf 22817734741) (lf 139104127525053) (lf 102815948431523)) (node (lf 846777897163456660) (lf 139103322218715) (lf 3391829) (lf 846777897163456660))) (node (node (lf 117108525670547) (lf 12819325103) (lf 127558517047462) (lf 116560312827956)) (node (lf 53330676293657) (lf 120410416439491) (lf 7584210991) (lf 53330676293657)) (node (lf 12684992677) (lf 14161600663) (lf 141303419248833) (lf 12684992677)) (node (lf 31339638497305) (lf 9298167940976811344028) (lf 3424613) (lf 31339638497305))) (node (node (lf 1302679) (lf 7121298999747529801888) (lf 15638012073) (lf 109964048269376)) (node (lf 125905692598437) (lf 14027448523) (lf 9445818464106941382832) (lf 125905692598437)) (node (lf 16040452263) (lf 1777877) (lf 3277079) (lf 16040452263)) (node (lf 12953526425) (lf 12986944728738600517664) (lf 3473789) (lf 12953526425))) (node (node (lf 120409073885339) (lf 117111747322053) (lf 9224435015574619766954) (lf 123159530176596)) (node (lf 1368227) (lf 1080978823360118984) (lf 140753059381432) (lf 1368227)) (node (lf 1466531) (lf 122610379350171) (lf 3506485) (lf 1466531)) (node (lf 1548349) (lf 1876195) (lf 1785946) (lf 1548349)))) (node (node (node (lf 1695903) (lf 139100905971869) (lf 1062977070778040516) (lf 105564391079976)) (node (lf 4228112407) (lf 1477237858288402505) (lf 139104396091565) (lf 4228112407)) (node (lf 129204361715875) (lf 121510330671253) (lf 1139548160517701820) (lf 129204361715875)) (node (lf 12416508055) (lf 121510733455517) (lf 3539285) (lf 12416508055))) (node (node (lf 117110136348821) (lf 11806208975238779568176) (lf 62129454227529) (lf 128654940913716)) (node (lf 11208532131) (lf 1053955576194228418) (lf 16040943823) (lf 11208532131)) (node (lf 1433647) (lf 118761350283414) (lf 3252619) (lf 1433647)) (node (lf 12953526453) (lf 6510338139) (lf 3359083) (lf 12953526453))) (node (node (lf 1261056277933662230) (lf 9445602263833815416992) (lf 15638241449) (lf 125357211287616)) (node (lf 1026915284316102818) (lf 13893198023) (lf 2056371) (lf 1026915284316102818)) (node (lf 106114751783085) (lf 15101272277) (lf 3490073) (lf 106114751783085)) (node (lf 34638710399003) (lf 123710025179345) (lf 3383707) (lf 34638710399003))) (node (node (lf 120409073868947) (lf 1026932878649893058) (lf 68727060930667) (lf 138552693194836)) (node (lf 1333122667527872550) (lf 14698586323) (lf 16846250203) (lf 1333122667527872550)) (node (lf 169328817668149) (lf 8191345281055680184474) (lf 3440955) (lf 169328817668149)) (node (lf 68723839311925) (lf 1925347) (lf 1966192) (lf 68723839311925))))) (node (node (node (node (lf 13020446866) (lf 103916399665325) (lf 1876069) (lf 105563317338136)) (node (lf 12684861595) (lf 13490512067) (lf 132507057873101) (lf 138553095848026)) (node (lf 101716705222821) (lf 1728659) (lf 208915598770268) (lf 101716705222821)) (node (lf 169328817668149) (lf 1810525) (lf 3375433) (lf 169328817668149))) (node (node (lf 12013707411) (lf 9298023808193998979228) (lf 15638225095) (lf 125355600674856)) (node (lf 10671579287) (lf 128107668906181) (lf 8855504637150434525356) (lf 10671579287)) (node (lf 1053944579064430763) (lf 990910679573102740) (lf 17249050849) (lf 1053944579064430763)) (node (lf 104465954128022) (lf 123709890928797) (lf 3408225) (lf 104465954128022))) (node (node (lf 1237015) (lf 106115691389089) (lf 1908965) (lf 116560715481146)) (node (lf 15235113123) (lf 14027432133) (lf 13577312605488510992432) (lf 15235113123)) (node (lf 11879702695) (lf 53332287332377) (lf 3514795) (lf 11879702695)) (node (lf 1581241) (lf 14967070927) (lf 3482023) (lf 1581241))) (node (node (lf 7969822190145161576584) (lf 13624729795) (lf 130307900334251) (lf 119860189937736)) (node (lf 19730333735) (lf 16040845519) (lf 17248887001) (lf 19730333735)) (node (lf 1080961229026328744) (lf 14564270233) (lf 3424553) (lf 1080961229026328744)) (node (lf 105015911211163) (lf 123709622460577) (lf 1245208) (lf 105015911211163)))) (node (node (node (lf 1417373) (lf 139100906021021) (lf 23891607653) (lf 123155503644696)) (node (lf 14832378013) (lf 1630403) (lf 130307900350637) (lf 138553498501216)) (node (lf 8560118009301034107016) (lf 186923151458389) (lf 139105067180253) (lf 8560118009301034107016)) (node (lf 846777897163571348) (lf 68725987057749) (lf 3490121) (lf 846777897163571348))) (node (node (lf 7748434236364146507923) (lf 12953575611) (lf 16040648871) (lf 102266661453876)) (node (lf 14966579351) (lf 1663051) (lf 1957999) (lf 14966579351)) (node (lf 11879686309) (lf 14564253847) (lf 17248952545) (lf 11879686309)) (node (lf 1515577) (lf 139103053717661) (lf 3514795) (lf 1515577))) (node (node (lf 1253527) (lf 141300197728417) (lf 16175145129) (lf 128655343566906)) (node (lf 125905692565667) (lf 15906480325) (lf 9445818464107210014928) (lf 125905692565667)) (node (lf 12819226795) (lf 1549287205720621080) (lf 3162391) (lf 12819226795)) (node (lf 12416622761) (lf 53332689952801) (lf 3391869) (lf 12416622761))) (node (node (lf 155037179559963) (lf 117111747289283) (lf 9224444023324234498218) (lf 131954818023496)) (node (lf 11745435815) (lf 132506252353743) (lf 17181769912) (lf 11745435815)) (node (lf 12148170915) (lf 122610379350227) (lf 3391797) (lf 12148170915)) (node (lf 9224227824150619963546) (lf 9445746397716005126304) (lf 1572928) (lf 9224227824150619963546)))) (node (node (node (lf 647215) (lf 139101174472877) (lf 130307766132901) (lf 138548666662936)) (node (lf 8117414157133615939732) (lf 1477237857751474246) (lf 132507057823949) (lf 131957099724906)) (node (lf 129204227498147) (lf 22817767509) (lf 1153060609606910172) (lf 129204227498147)) (node (lf 12416606359) (lf 123709890977949) (lf 3424597) (lf 12416606359))) (node (node (lf 117110136283283) (lf 12819325087) (lf 130857454583974) (lf 119858847760436)) (node (lf 864779649745649816) (lf 129207314800843) (lf 16175194347) (lf 864779649745649816)) (node (lf 15906218149) (lf 14966907031) (lf 1157563658807279808) (lf 15906218149)) (node (lf 35737953443865) (lf 9298167940976811278492) (lf 3457381) (lf 35737953443865))) (node (node (lf 31338296188951) (lf 9445602264933595545776) (lf 16175145189) (lf 116561118134336)) (node (lf 125906229469349) (lf 14027448519) (lf 9445818463007429755056) (lf 125906229469349)) (node (lf 16040583343) (lf 1843417) (lf 3408153) (lf 16040583343)) (node (lf 12416524441) (lf 12986944728738332016672) (lf 3506557) (lf 12416524441))) (node (node (lf 102815008776339) (lf 125907840344261) (lf 9224444022773874507946) (lf 125358553464916)) (node (lf 1433767) (lf 1080987069898670284) (lf 16980599019) (lf 1433767)) (node (lf 1466515) (lf 121510733439131) (lf 3522869) (lf 1466515)) (node (lf 35738222026805) (lf 15772459235) (lf 1835104) (lf 35738222026805)))) (node (node (node (lf 1695919) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 109962437656616)) (node (lf 10805829787) (lf 128106595147973) (lf 139104127590605) (lf 10805829787)) (node (lf 129205167055019) (lf 990910679573217476) (lf 1153060608667254972) (lf 129205167055019)) (node (lf 12819259543) (lf 139103053766861) (lf 3178841) (lf 12819259543))) (node (node (lf 810733705035423890) (lf 11806208975238779568160) (lf 62129454227497) (lf 131953475846196)) (node (lf 11476967587) (lf 1053962173398221003) (lf 16040943791) (lf 11476967587)) (node (lf 3288719399) (lf 122060287819926) (lf 3285391) (lf 3288719399)) (node (lf 12416622761) (lf 15101321435) (lf 3375473) (lf 12416622761))) (node (node (lf 1261056277933719577) (lf 13356277955) (lf 16175145161) (lf 128655746220096)) (node (lf 1026919682362613922) (lf 14966972619) (lf 1859795) (lf 1026919682362613922)) (node (lf 132504104607919) (lf 14564368585) (lf 3522841) (lf 132504104607919)) (node (lf 1414164371881812010) (lf 141302345490649) (lf 3408255) (lf 1414164371881812010))) (node (node (lf 837756402579759250) (lf 1026937276696404162) (lf 68726792478821) (lf 123159932829786)) (node (lf 1333122668064743462) (lf 14295916739) (lf 16846250171) (lf 1333122668064743462)) (node (lf 169328817668149) (lf 9224371956933029675162) (lf 3408193) (lf 169328817668149)) (node (lf 106115557187765) (lf 1859779) (lf 2064508) (lf 106115557187765))))))
set_option maxRecDepth 524288 in
private def p1834136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ee22880e9838613ca04cc28b0679012e00c804705f61b9419e828505c60a2c2f8822d00be026405a85f7078a008409e804b0de61cec2aa85e90e2614fc2f6856301d203ea116c5570ab615042a2856f0b1a0a6421d818309e602760e185ea80b7125c00a4059842a146a00cc343008e00642f787070a661c142fb401980b601641a180470ec21dfc2fb856104520274116822b009617b42a981730a7a06b42a6801905a61cee07b80f50e7515861a184f1039217a41a184ed087611342fe815b0486158408147818b96159a3bfc343069601bc2f8476180b601640238761013a012c2a9853d0a9a0d0c116822b003217b416987130e0a03dc07a85f70e771cec010477d8a760cea3b0c7610bd6060c2b786f30e0a15042f485f70afe14bc121815b0bf91dbe058876582a608e23b0c3430dea070c279875d885a03d4351833c8def07d419d818d017a1a8a0c3c18706d2142a2b0c75d0acd15461b685f48a770c0c2fa44b389361d921b4c6a90ae10a1e354859683bb08bc3aa41d981e210ca04dc2870bd501be22884ec80db0a2c21840178136012c2a8853b0ac201b400b804703b208a40ee874d0bd601bc14381b50edd0a1e02f817d0ed2155a037c1d9068601bc27881c7096501be04d804b0aa214ec2b081d9008e01bc1b4828709671bdc2f741d98136012c2a8853b0ac201bc03685530a7a153400b80470ec207640d784b309e20d5c1aa85f70be60e2418885950a82169c1de83d48ef702c4171877982a600823bbc31105da165c1ec84b58a8616a2259c1d90eea14cc29485310bee17fc2fe83bd07160f542d2854b0bb6148c25984b500311dd62f78773836e1dbe37985e883b3017c2ab85590a82150c2b785950b0216a40c185eb0dea1d340a981d90ea60d5c1aa85f70be61d8e1c4831083b3076429985290bee17fc1de838b07a907660ec85ef047e07e42ff8527047217dc05883bd0dca0f541c485f28ec3026c02585510a761584037836900da005c023834300b61dbc0e384f1050f071c29987630ec217c42f986f9050e1b94171813f079608cc0d34771889a13b23b7c5ef068607643b785eb030607dc2b8875d047d1dbe37a874d02a603d411c86a301620cea3b6c7690afd1dae0e684f08ed317442b74767877e0cea2d9c5d10b651d9624e80148abb16bc2ae4761868e1d823b1c34b0ec314cc2fb475f88be13b2382c34b068e1c123aec5cb0b011d6e2fa84f90a351d6626d833a8eaf11342fe475582e6069a3a9c1c309e11d460fe817c8e9f09e400a474d82d6070c0d3474b83f2142a2b4c5450ad11d2625080148e8f114c3a2c1d309dd1d0e05f81248def026c11586f700d9173e2e885ce8e7f0fd422384308e7b150439ac56f030503fe1ab853309d9005e00b805900ae026c023804b0aa214ec2b0806d0de617a407d85ef038e1cd42f581830ade15d42a085470aca166c07f8315087617cc39bc35509e51cd639b87350a6210ec2fe84f308860d642f846f383921cfa07dc1d9047602d42fb873d0bd6060c2b785410aca1bcc07d473d86ae05ac37a81c3034e03dc07a873c8e830d54278473f81e2114c0d4813f051e1aca39ec2390e771a8c1e2833a8e730d542764737839a1cd421d84ee8e6b03fc2b285410b2a16cc18a840f0be617e4399c3550e63111c279472f839a13ba396c35909d91cae27c837e8e5305ac0de81a68e4f0f241a0472585720e122bbc5490aed1c8e0e9816302191bb61ab86ec81cf085c00a4017802e026c02585550a7e158c07347218a8e166a38fc40f0b6f0c542ccc5b70b8e166238ec1830b3616bc2ba457b8ba216522b6c1cf09e5077e3668572828717742ed41418716142a09fc17702ea001a00bc13f0876050407280570136011c02586f50aa2154c2aa85eb0a7614f429f85610a9a158c03681830ada152c2bd80170032050c0ef81fb03ee17fc2f7871b8a521c660e384ee802f005c074471789de073438ac1830bd51c4e0b9870d035906ae0e381ab0e2308cc387c23100411c3611b870b846a008209fc0e500ae026c023804b0aaa14fc2b186f50bd6060c2b785410aca040c09f80e88e1314a4383c1c709e11c162f985f10e070a2c37c4701888e13b237fc48b09ee146237ec1cd0a6213ba37dc3570bed050604d81410096155429f856301d11be617d835306791bde2b0853b0aa2012a37ac16b038606a2379c0b502b617dc2fe86f186ae1bbe22686ed8a5e13b2375c28b08a20d6421a84df06791ba60fd817e8dcf00ec0e885290a4e144c1d783ad031e065400a84e302e205bc0698323000e09ac006806500d2028405d42118422005236ac2c30da91b9617d835506751b8e210841f059e126400a46e18842107c167827a8dbf0b9436b46dd824211da36dc47b08c903b6076845308691b6625c80208b7b17742de46d782ae008236ac2c50a2d1b4e27181e306fd1b4604a81ec8d9f01f41bf46cd8a8a16da365c3fd09c91b261858309000d1b1e1cf80148d8b083c35b46c3841e083400a46c182f21afe0bd80068d7b0b1400a46bb8566005235cc403057211d235bc4930922005235ac16d03fe07b2359c4e10d3d1ac624086af83fa1422356c28b06711aae15a82688d53150c2e946a784ca098423646a585560aa416382f68d470c1418380068d43013c19e469f81e210d234ec0850029) (ReplayFast.packedGroup 6 0x73c277456f89b215ae07a84388acf03d421a456589f20e5428d4563857a0e122a4c5490b05158635485b48ab70bb42624559889a149427745578b6e10222aac5d70e420c4a2a9c1df0815154611585228447098416082808443088c00782208a9f0bf41bf454d81e20432073c21901cd152e16582c70839151e25d80f3086503f614880fc89570b4400a83ab09551516166827a8a830c141478431068212ec25c853f80aa008229cc3570d1112d61668280845b08b425a861f087e19aa25ac443087a189a116c22d0d250f3e1a6849f09420f3a1f1c3f508410f3e0f08015069f086428d434d8a2e146410b81e0852f06d402f422d8cde110431541e187421b1a0ddc4bb0db106e609b801481d703ac0d441ab8b8e163207ec4b9086103e607a81a8813717ec23f85f8809704d400a404987fa10c200bc04b0092005c2f3835b013501260258049035e011c07c843b09ce03f42f785330a5214c42fb85ff0bfa07742f681fb030a15bc2b885410a8616242e9850b08a20e3c1c585f10be617d41768297050a0bf419e40fd8362114c2f440f9835e06aa024c04b002e03e402481b90a9e17342bc40f9809606bc2f581ab09ce10ec00b85e7008e08ec024874d0dea05ac2a7822901ca14e42bc81bb01f208b42fe815b01fa159c2b585430a8e16042c784510be2003403381e1016617dc12083e30ded07862fe80170bce0d340f085f305da0d1414e434d879a14da116c4e7002e179c023852f08be003403380650116028c05d41ab802e179c09ec35b09e5012e02580170bce0d6c1e784f081df04fc272404b845a17ac00b85e7008e0d6c1e7804b01de17cc09e85f70a66149c18a81ab0bdd04f607785f3027a17fc38e82d2827b1cd42a085890a4a13cc2fe843b08a204f2077c2fb067a13cc142843b08a217c414c873d0b11012e1e780170bce0d6c11685eb008e13cc07784510be20d142fb85330a4e17bc2ff81fd030e0e3402540ef802e03bc1a6859f0a72153c02440ef802e179c1ad83cf045a17ac27980470be6005c2f3835b05f60cf4142843b0092153c29c859f069e060c2b785410b1203bc14b43cf802e072c2f342eb83a213c214ac15b020508b600b85e703a20d6c27980470eba1bd20f0c1d106b613c401d82fb0dce0c8202cc21d043601620bec3f709c9016624d801480af05b40ff818c809717d400cc3030ecd005e00c8047002e015c02587730bde01642f581b50e8e17a202cc1af09de10ec3b985ef01360d642f883550be60d5c2fb8059062216542a08589053a03be176875680b30e1c1c783890bfe17d427c8058813706bc278404b80960d5c1aa83590bee17cc2f887750a5214c42ff85fd071e1dda04cc5950ba2169a025c04b0bde14cc29485310bee17fc2fe80990be60e3c18885950a82169c1ea83bb077a1df204cc1af05f61b9419e83bb09e60a1421d84510be20bb414c83d7096a162a025c1b3036e17ac2f4874d0dea03bc07586a3067a0cec17180b10041005e00c8017008e012c04c83550be6026c11483150b36151c2ba874d0e29026e1ab85f706aa17cc1ac85f1045a17bc04d817d062216542cd85410a8e16242d3857503c20eec1e783bd052a17d41428303068107861e982ed0eae1c5a0bec387071e0e242ff85f509f2146c0fa8215040a17ac2f6817d0ae207842a1857c8137017c2ab85410b2a0c441c3838f071217fc2fa84f90a3607d410a809a8133012c04c87070bdd026602380170032012c04c8229045617b40b981ad01ea1a8c19e842d09d9026604c85f300de17c411685f709da10ec18a85930b2a152c2a085a10aae162402f8299053a02cc14282eb067e0fcc1dd83bf070e1542116c0b500be155c2ac85410a8616542c08311047e0e1c1c7838903ea1d6c2ff41ab8bfe166c0fe809d8a8e15d40be409985f60cf414284ed087613c403785f1053216242a0856f03060272025c019008e08b4025835706aa0d6427585f70be617c404c85ef0a5214c42ff853f0bf90266114822b0eaa17b2025c22d04520064023804b0bde14cc29485310bee17fc2fe80990be60e3c18885950b2e15042a185570aca174c02f850b0a0e02cc0fa84810bf2071c2798255087611740ac81030bd1026629885fd0a5217fc29985f705f61b9419e83bb050a0b8c04c85f105da0a542c585430b520f4c1c585f50792008407b81aa81330bec04c42d3871e0c42116c019008e08b42f785330a5214c42fb85ff0bfa0b4c1aa83590be617c429fc38f05da0c442ca85410b12169c14a83d3050a0eec1de853b06810b4e16985f105da14fc2f9838f062216542a085890b4e0a541e9828507760cfa29fc2ed05f61b9419e83bb050a0a542c385890b16152c2a085430bb615bc2d4852307a612c41c581830bf617d42f5816b07fa14f627e84e485a71c0c2f9838f0622165c2a185d30a0e12042fc845b038e13ca116c019008e012c1ab835506b217dc2f985f1016a017c2ab85590ab615042a185450b2a16a42c68311071e0e242ff85f50a4a0c0c2fe82ed07ae0a541dd8285068104f62f882ed0539012e00c8047009617cc09e85f1045a17dc29785fd062a16542a085650de617a40ad8443020508b605a805f0aae15642a085430b2a16a4188838f071217fc2fa8525060617f419d82ed07760f5a09ec3150b36151c2ba81830bd6)) (q (ReplayFast.packedGroup 6 0x146428b841f012a012a45bc20d041e1e6c00a82cf0a2d22d61678014916707b409581f28f7f1b9c0f8814f0f7d1e8e06b841e854b10fc2588409049b1e8c2d985c0814b0e9428b851b02720a9400a82cb07d20fcc12680a5016d0a960468091054920f61fe883c9163070c0d248af83f60e3404e48ad87fe22ae2008006915303c40e4810a914f14c442d48a5896e10ca451c35d0e0d16be13c85ae90b3008c01f4017802e060c42c85e6914314cc383418183660602152c527074a0c9c1f983ed05b20b1c27682a505e9227e09c821e913b1e0c19183a311370a7c44cc25f04f9225e17e83910641225621f87168e93127c3a4489385f60c82420c4f7108121961fa886491231134279488f836e2182446c58b0539090e0db80b50485222e1308889858209f211fc22b047d221e17e839b0641218e27b88628bbb0d9c2ee488588b609ea3dcc1fb0f71220e21d84f290f71b943c1802310f5211e0d988469103114403647d786ce1f5a2f4c04f06b617a243fc15b0a87150c11e46ad86b21ab243ec22b103707dc40d487b86aa0bf43c1831f10ce00fc12f854f06fa004427e82dd057921ae435837a90f3120c20e48778b4611d243ac30b02ee1392437c2ed10dd21ce115887183ee1f321e5c2e3079521be221829c90db219c1c1486b81560e0a434c0f70871219e0428025007d2196224806c90c7122c28e48618456217e0fc823f816a08fa2e3c38f0b8d217637b85d30dd315c437445d78bae16b41ea485b88ae1c6242cc5750aba017242bc273063d0b4e2e9859705a50f4631e84b10c7d0a5e2ba855d0e4215cc0d58347061e0a5c1e8829c90ab0fdc20f470f818a048a35bc3c70e1d0d3e1a786b70699211e0fb884690a70c0c427834110a30f1c010484f85220082426c5a70b19212e1ac806e9093197c2588660869b13e41a6434f89f20e841a7483b83aa20ea423c5430f99211620281170f4d210e1fa8445083d150e2a1858090831adc28c483f85be1e1241ec4b7086120ee1ad84f090731c7441848378b1a185241ac4470cb920ce176834b07a520c61a38312905f0d2c14e482d85da12c4262482b809e0cea414c1f70301209e210841d026e036a412c54b05e5208e02781a69043056c122481990420bb440c4821838e195240fc69705da19b240ec5a90b2e0c4a2f2c5490bc9206e0ad81b1047920660e38660902f0bfc1398268902b0fd420e4813889a13ba408c361101f072c278480d8b2e0c52405c1cb09dd202627b85170a36086435b480783ee1f52089c11308e5201616c82e30555200e01e8213031d200605280b88fff09e421147fd82a2055406447fb81e610e23fcc01f05be11dc2e881228fef0b8c16f82688feb02ac03f47eb8fd61a5c23f86928fe710143f8c16f09c91fbe17f840309c91fb61ff84308fd711f424086908fd30c8c049831e8fcf014c0d347dd800205c43ee47e58dee141c240863a8fc707ec24086e906d214223f0c01100fd1f7e23685d10959168e05f85a28fbb00dc3edc191031e04d406e47d986be1f5e22884f28fab06c40bf47d3857209a22eec45b09e51746236812d08ed091605a81b70489168e09480da8a830ffc2a045638a02158a2d0c5d10b4516162ee85a08abf16142af46dd880a13fc36e45878882161a3b8c4810ee110ae1ff842a8ac70c2c2b1474588ba1d123d0c1750f41151e200854681db100407646d389ba1b4a3dbc5290f6d1ae627e86b88f0b0b043c247d188ba13ca3e7c1730f491f3605a81b3047d1f2e04a83b90f93004c11347c7856e0dea3e2c29108711f0e26882db09ad1ede27d87b68b970adc1fe84bd08d903960728285086911a623483828ae3172c2b847c1815607b2243c487091200523dfc12d024901de03b80068f7b11f428445c7871619ca1f3c3e709ad17162e285c70b550a6e0d5829a8f7713142da85c28f531ea426247b98ba6172c2b881848f6f081428c47b588f619e23d9c38b0a0d1bce37985088f6304840f5475782f61d5a3d7c30309c91eb604f808301711eae26387a98a1212962e785c080b7126402d44a38946004c25247a789fa11ba3d2c0f103491e8e21f85828f4303d40d6479f8022003c253479d815a02c437245678802159a3cdc3af075a00523ccc3a9075600523cbc0110026087a3cac0b104711e4e0c8818d012201023c8c64f03f2197a3c7c2cb05e51e3623085788f170d14187442588ae10923c4c0870029027604e830e8f070bec3c14787815a0d023c2c26105791e0e1aa83208eff0c3c2cc840e8efb11fc28345b58b9616d4204477789021dd62aa85068b2f172c2cb477382e613923b8c43d0ecf141c2b0c56108151d862e585b48e2714c43b8458b8b96162a1a9c3530e2511ae23581f28ebb00b403f475b82d613923abc02b03d91d561fb84ff09c91cf622384328e7707f428547358b8e17122cdc2fb0671027604e859a8e2f11ec20545af888a10722d6c5af0b591c4e17d86ac8e0b11f42834563800601f42b145438a8615c40c0442b883a10ac13446f783f6142a379c5d90aee05fa2edc5db0bba16fa373c16d03d91b6601d80688d8f173c2d346a989e6071c29b45e98396019a2e6c35b05d5167e145845106b20aaa2cac3470b1f02d41ea458d868a0bb41e9458782fe077c207410182b604022c1c15b098d15f60e481a88af3) (ReplayFast.packedGroup 6 0x22c02249d38ca2198431f868d108e18524e4c303067111264e489cb0891274610881bd031911260ba841907f6007c00285cb089203d413d80c90026049a4e2c9c50ced272e280817913960bf44e649cf839e06324e6c40109c9272e22389c9800a271e228827e938b0e3c34449c38d5e141c32b838f0cb5270615182c704f525e61038978937f02b405381f288e70e743c1447188e61364238493189fa0c2449846cf86161b3a4dec2c7059a0fca4ddc2fd11821e141c149b99206064a3bac38d0ee926de183805106811f061fa844b0865093644a847b049904ae055817303e61f040958124936b05dc01080f70ff91ace1c4883087bf0f7c4da445588aa0a2435949b587b60c7a457c643115e198a4d9c28f000d26c6148870c8d3f0fd434f49af846608c442749ad80a622b236bc2e701621b5a4d5c053060e0d024d4c4bf097a008202dc05b09a5269e15c8122923b24742ec49a582b61eaa0dfc16b037e268a42fc0f7109e0d020a0c1f910be15fc2e7814082d3024c020410b821a042c09781688f5b004404582f507d51e4e3c98041001e0372287c12f02cd0516168850f0a52051412d8257011e075400a812d03de07ac3d6809f02f60e54040414585a2143c0998015011223fc0f6814502f2059c2428124934703c40d442118426084245ac783121a024445a46bb86fe0dec03a86ba9343136c26f84770ba21c3a4cfc1cb039200224cec3550b35266e231835f1333072427947ff89f6139218cc48d088e1cfc219897f018a11da121c15b0485016628d80590a2d047608e80208407080c10d821d0ffd080e27184db0326080c18c87490a39265e0f880a90101080e271803d03250806101820100291ffe26f80150e921ffa483c52b120d265608a81ea91e307c40f580a911e1264e03a801487330e741cc8014917700ec046808f1176138c1904991826a03824c7c8b90a32244609b81928adf0b8c173856e8f4713f423640d781ae1e8c21082cf12210fb61f683f105920bd24c6c139026e06524c5c86111c624ca4c4c38f0ef924960d48435124a10ca4c3c4a509891f0605887c0930b0e8c1d38014930705dc00086f50386008c3ed412388ea11b40a88122930311b42398405029e048a1a7c529069d228e0e98531114525fe16e826705751ff602981ac8197032c3fe4965814e25924bec08b016d25ee1c6850692f301d40f8497782b204324bac051000d25ce17a83e892e30d5c19c496f81ee10ca4b6c0f7038e06924b5c2c3057925a600783b892cf1944240864c92cb00ac03f45c78b8e19d41c6867e92c7088c1c2837b01120b341dc4961868e231605a88c51061089e048822685030aa415582c70501249605686de923f055401047e780aa0cea14bc1b5052d0a9623d82a4876b05dc3f343b1876200441da4917887a24922d7c4810f550a5e2208296892f125c2d747f985ce1fe23fdc4010ff523de27d891e902f101448b45cb89fa172a3a1c3f9102d1c3e0a6870e8827104c3a148d5817e23da156c2a905ae0ab22eec1cb0bb9081610288d48f5f13e43d7495f800203443c9445988b21e8a4aec17909c9256e1de838b07a525660db810292af05ac02781c103512556000803e92a7115c37e482d888620b24a8c1fb0de5253e0fd85088abb157402f494d841614724a5c003007d24de22081b7016a056c17683d7126e16a24a4c0e3019102760d9809c928f05ac458494589f61dca4a1c3030ee5250623f840a927f02f406e493d839613ca49dc4ff0dcd24e622384ee926f1e040814935861601f4280837e852b110c0db8294926707e4284493185720dea34fc44b0d3d098e13184e4925f06440118792925b01f40f8476789021d9a3bac47d0ee924ae1328280925310f438b492780fa0e0a492c2ed0f75248e132827c8e87099447e46b5845e06f40078923010a022c35a81e904aa13fc0a287430319248e0de818e8aa711042a98806924311840e484ee923f082c0b681ea91131a9c444491d8a9208f248dc0930a8a24660018040922f13fc0908474922306440c68091122124560b6818d040f081c1048014922705bc1fd8191031a107c2108091059e244609c8014921f114c2b6490d85f60d5418f490b85a2025400a490982da22ea483c90509f60eac3cc84b3041a1462482c4fb0a36145c10784b28a5b14b40b184d6920705bc480c171000d230617e88c10a9d0c0618082ff000d00a6014804291ff025404481ee91fb0b3c13e48fb85820aea47cc08700fd23de094812291eb022c12a4247842a091c047808b0a3613740c748f3811e02e2478c08901011f3e0c78193039e03720e2c1c5045e1f3a477c36300dd228e23084f48b6f14cc451411f89fe0ff425f811e881f16dc20748ed8a4e0d8c27648eb80aa06b2454c453115123a61bd82e708d9239e0ad81fd0f55239611e850911c7173c2bf48e1871a142a46fc38d062523760ad82ed0991236e2bf85cf0e75236609281f091af114c279409d83fa0e3c1a3809c91ab13ec28d48d386920c42207c441081d1b6e25886da91a30bf4192411f823e11ba467c0b1015607ba466c3570ed714cc3b54297852e060a465c35b1193075c27848c787de139c1f548c581320f52461c46309e5230616f838291270d4444948bf891e123400a48bd83a222ee01d818e9173086c10e80148097))) (q (q (ReplayFast.packedGroup 6 0x69c0d280f513c100fe17e83210a6e204401f886706fa0f241e389b481e71144445827d00220b341aa875d05fa0c8401b89e907920f1c003802101e622c2503c82d0d21279e312865b054a1a2a3aec4dd0eb926064e3844713020d74228888b04fa0b1c4f34a0581ee06924e3c447138d24fe49f82250319279e1df89dc8fc30bf405589bb0f0a00743f042d985ea007416c89e693d3102419d40c382d6070c4f484e501861f6a2d7c15b0b5d280e34d838f0d1928060c9818d03a201023aec4e3070621ac3ae46438a16067c317873b0c8527fe0cf89f30c5d1e4628585070f2211f4328874b0cc127f618183bf06f527ee322822b0ca927e623e84c693ef00ac003472786061c9a4fac6530c960e3c32348e9815e029c1be411d89fa0adc47440c9823a1e9c48f80c89043182c31088210cad27ce0fe864293e327bc01049db93b6189a3fdc0210ff6001a4f7c46d02a211d237bc6510dee18fa03cc079000d27b6240894e93bf278419e484580e601e44228014806b00d400340ab86f602ac1c14845908a001a055c0ab0fc127761be83eb013e279a4eac64d045619724e8c6530456198a327c64f0456197a25ac39b096926061c884b49257049c285877d0f2123662c6865490a321444ce488988a209f241dc23502e623623fcc11908e91fce36084e48f8f02b401047a389fa03ba385c4e50fe624021e7c529079d0e5e1cb80148e0b1bdc37cc63f0e0a18f2353c093012a064a033c44700cd15be382864e88bf05ac4e840c98192001a0e0c1c113d1067e0fd81f90c6100be0178006824f19343a5865c80cf1a9c0588067024e0e6c18d839105fa0b3444d83c7067a00842b786a700ce0b3444d812705fa0c6c19e837308be248c0cf89d48d4f019c093831b05fa0b3444d833888230334003429f8a6e1d4a071c9cb01c5054e294883a824f019c166811388a20a0a071c5b30b9e141c385406781c6054c27e8067024e10444ee811304e6277c3e384fd054d044e093845b053e019c0a989eb0225049e09389df00ce0a7c35389ed02a6038c37c87a28f8f27b400347a39116044a353c23500cd0a9e3678006853f038c0a984fd00ce1b3c498800682271b5c27e87a308e2137c0f3838280cf044c4ef815309fa019c20889dd01c609cc15384fd13ba0a7c003411382a613f4033841113ba038c08980b1054f1fe4010411382a613f4033841101c624c422d8112853f13f418587c70041088e054800706160dfa089c9eb13de09ea033c11301c6054c11189df05fa13f414f86a70006008446082e70fc2019c15346a781c6054c11189df05fa1a9c37cc26b000d1a9e27e888b070601fc008800f1246048a153c889130209f214fc2fd06f60dfc44587e100cd044e071815304460bf427e815702261a9c4448007054e0a7c19080230df1088e27e82230702044c01086c906f61fe4173892b1303004c4c049ef8026048a089c1570226260235bc5010d9e1adc1bd49ed80420b7c493c5010616249a4a1c501128527ae160826104f510264b2837c82a7111c0a941e5806600ba0a9c1270812140407189bb00fa07940a949d585fa13920a9c2fd02a51ade13080068813049c4ef840909f226ec28b87e109ce221a204c127081227544ef86b693d305ac0c849d593be114444589d493cf0bf41be87e10641278601180068813049c4ef82290472278422683bf0811279601b800693c7014c00344098a6e0eec21d835509e21d4c22981af08121a5434c86630c5a0a9434d44098fd6278c4f284090c9a254431d49e58b621b340a185d50a461424258879093c719444a8863e93bf00744ef49e1824e007c00d878513ab0df43f08782910b1b2428083830e2f01f40034127824e140411180e30d920e0c03e81e502a7001c13284e4824f049c0548152824f049c111837d01622142093c12701c61c5a3f0c02513a91c5e11186c90706006c0a9c45104fd049e0a98157024e136421c470b8e161a52284c7eb0a111c2e34c87170d3515be196856e84ff09fc14180030fc1089600880130449049e14f825f04fd038e0718127110a277c38544198cba07f431d40e3824e22144ef8021029e1de407183fb083205d406449df816202a42a7837d09fa1e12071c0e3080a13f44ee49db82b619722b7c231033614dc278444989b215ba071c15701c60a7c3fd40e38802049c3c2815302ae006c002800104fa0044009844900fe0df43fd833708a61bd407149cb8fd6277c34a4885824e00144e589db07f610644f0802100f602c41be8785056622124f0c17902a6046c06449db9396049c11189db01621c2a4efc69908f61a6a4edc37d00f61c2a4e5c1271396116c4ed49dd82ae053c23749db824e272c14f82230702275a4ecc3030705275e01081570ff5272e002827f04f60fec20c8011058211262248381816202a41bec37d09b60e02224c0210ef211240a7856f89ba0322224c00100421de403f814f0706138c06441279396112409382a7053e007417e80010ade23044ea83208adf0bf400e80010642275426c856b0ade0b841be49d5810a01fa093c9cb08920bf44ea83fb0832049a43dc87b1339049e0ba801f003a00042e580f509ca03242b78127001e01fc1be82dd05c215aa4eac01d1396112417e8005000209f400882c100fe0f1c1be4067854e0c82022c06500ce) (ReplayFast.packedGroup 6 0x11a235ac34b126d029629380a4825702c40954145828a1eda1b8c50106e1047615c811c8a6b242c35a424982ee1ff2104c20904910f9e29a83e688d311a400a431988020c62052c35d014903260b680c88257006c095451581261eb20a2c51502891efe009898e86e705b43df431b86e60c6a091c4fd02450576280815c8fc30c743f042238162088a207c349081d1aee27f86ba90a703dc42945d189fa17421cbc4ff072d0476201811c8ff313fc3fc46b5827222d22b5c4010ad5032e1fd80ca849305ac35a42478492091a45bc4fb116d282e07b884e91f30fec47c47b187361ec21e7c4f9079d222627f8888929b13ec4a6491b863a246a24bc3f5092d23ee13088fa921704e4485485589162152503c9fb0cd2195431988470c1127c633486550c6621cc30449dd87ee122c20e89dd083d19464f8865094070b1425349f58cb6197c48b865493e3198411589d293df1a4c31f86150cde0a5c315491788f6245a179c4d70f860bca471c6910cda161c31448618e96238c430475b89fa1d6a489c0d1122527a61b289e8927b0d9449e49e983ae13d24eec9eb13a327bc46a84748eb70fdc3ad49c787f210724d3c1c309dd264605080b687cf058c086810f017a2644070825d026e0f9a3c4c6770c6a1f8c33d4191810a063c0c882250f1102160128085008126961ad899583ae13ca4c6c65511a6181a4c3c2d10592135a4bcc63b08f618f2326c65d0c9a18ec344861112db08ac4234969826e26344b4818c85b30b644ee4969804e0102256c2d109591fc61fd87f092bf0bf41c8835d063d22c61858309116105be0b7895e9283261c283480f86ca203a496c0bd000d23e625080cf084523a60c1863091a30b8415e42b58d1602d4309407f803a000c15a807f07091e2609a878888d70b94170846a8d7304a435c4671857224c4338872691630344003456f8e0a15bc37b45d1856e1742093c1270a0e142c4b3848103f219821b8c30b06e10dd6161838486370dd418d488587aa1c52367c3090d9d1c5632d874b0c950e5e08c839688d301d42348714811b022c046818e90031814303874b0c2d1f4e0bc81f08f7b000402047b185fa0c7a393c4fd000a100c4d3471582da25e400a437182f60dc2373c8b90a391b3e20187d2813f16cc4a04083813e020c05b41a78e22069a35fc03711a1048e09180d903c2218a091c13509160fdc06888b90566048a35bc6970d16207c2624671870a022445f454f83f22692239c3990a9d11ae134800688cb19941c78668873b08340f0439782f624b21bbc94d01b207821b8c07d0d9e22cc0f6838507320dbc04a82c307710dbe1c98396863722cc1cc427f856a00820cbc01312d1032637381f1029e049201fc0c9059a00fc2238067113626720aec309004201ec1c241138a02138c1bb88b281c719d4176866481bb18f439d865e80cf111c089403f88a200fc06482cd088e0a0a01fc0c906ea0dcc033839901ba09ac01f40dd81920e6c1cc831d073a0c6c1df844d06ea0dc41b9836f059a0e1c033843b01ba226c49187b1067a1394235845303b6065c2748537040214dc0ae800d139609fc108824f00d221a425782a701c61704262834d0ece1a3c1768670869b189c3358a070d110a9e315869b0ca218fc30a81b510b909fe12a804f1001080610081ee832f065c278425b8c4219e433b824d0cad07ae294834c83c7096c274825481bb03241ba837300ce09cc1cc803f807e037435f88b283b705440a6843881bb05e408a81f28193032400180050612098412f826503b603741be86b703c6111c228827f11d21c9a0f1c25f1339076e27c851d070621ac27281e311f10376442844d077603241308265023a097c002800300ce264c23983bf088e114414180110eba114c0f580130022272c21d80dd12da089450087bd01ee10e425785230c9e0a9c2d886cd0b7a175423286430a12076c4fa41eb939607ac34d447393260eec132825f04c20c24001827308e6137421d80f7140a10e445881af038e12bc3de85230c9e0a9c2dd85770e29264e1e383c900411fd617384c088e70e0c05584730fe907ae34c86710d2a07ac347488581920c2428082650ee51ef64e585e10bbe1d842e7840d0d2a1a4c348863b0f7a19723d8c3c910a1047627e811c8da719ac33b83490c2111ae27e89ee854f27544a089d083d712c448b411d861221ac08e89f08193271c01f850103d6032435b86d31399032601f8501138e07ac064883f0706078c4e682a683d703244e3803f0a02019c0f586b7132605e44ca41eb8a020a9c0bc81eb080b031c27242a7907e2212064c9c7007e1404153846b0d9e0dec1bf86bb0da601ec09a82b7000e1014064446b80ce00fc4f4888500ce00fc4f489c70a0211ac1bcc6bf09c90a9e01f850100ce1ec41538067007e14043d888850a020de435f81ec93d3140440b8379111111ae270850106f211aa3d8c1790f6122260bc8888932714041bd837f0582264a4e3c2fd138d2606501867a8f7b07f43de4889824207ca25ac16d09c90f062fb838f0cf103ce03d83c106f900fe223803f09f212d428b851d0a5203cc3cb888881e700fc27c8447096a145c273851d11720b044e382fd0156221a01fc44700ce271c4c08451089a222c13e8011059a03cc1aa875d05fa0c844f4803e941306d43f149e9838e)) (q (ReplayFast.packedGroup 6 0x67c31747898f12191a2bcc4530af11f0607a856709d206923c9c6a714011e1603d83d6895b12b439347578cea195c31a88710c151d1e20087da8e4b04a409246bb81e21f02355c0b50c111a5622383f51145194e0e587d68c831a2c34488950c49038e071867a89ab146c26a85168ba317441c242458d261a24308862713b6091432e4027804e001a2e8c2dd04ce0f5a2e5c6e7117224422b1c93106f60dfc1598073090e21122a3c3fb019e107a2a1c749002a147409a841e89ab1e7c44f44a9916e146a20ac3f507261e1420e84a90ac900fe20a803e86f30fd41398a1906f1134e13387ec89a30ffc27244898fba22b2235c1751399106621481a88827198c1f0c62d0ca619040ad81f70a850f760b9831a836306c4300410d8042247c08643b985fa02ac190439d882600fa13dc6e1104e036c009827a872f03c40e489250f490dd629384ec86e30e4c13388a280cf019c01f42f98f261f6a177c6970cbd0b8e32b86210cca19dc35a860a84cb023405d40f38a0203cc4a183ff08020ff4132807b01620582132c94301e60f1c4568021046a26d2030c3f509be0a2c1ac8265067a13cc03080088553183c30488b50c25058600d81608513151c0104145845e0512128c2e305ce10c2033c2cf00cd0806283850b090210620b0c6c1126e07ca0a8c3dd07c213b2089c14d02a210ca079c0f307fa137c08982011159044e08980f309be09fa079c11304a203cc226852f09720bbc1c984d5099e04cc1b783ef07d20df41b28161010503ce18180f283cf0be434a40f383ce03ca141c6930c2a18ac207866e84ff0a444b840f38a0209443648113050603cc1448447094600fc13f87f28513044c28082510d920e4c1c2807d05110a0e2808283056e12f42e886c906de0dea128c1130a0209442268371055200142a3802100f60c0c1eb42a984a21b2408982a906e3140425b837106061f921b8c119091211ba128c30303ce1b24089825105530804144c9b312e1094618181e70d920aa4223811301e6140412887e505120dc449a83970042242c08f4371943a001c15c87de8553044c07986c904a21f94154850102be0dc41ce8007091e0ae401084bf0fbd0aa636482898a0208141bc42018a0201f4100893482bb00443e4411382ba140408984df08020ffc003807d070a0b744d54283856e0aa20f3c1790a022732089c2830512057408980f5051a0b9422984470606079a154c4bd0db9079e0bc8501096a0dec1c2819703ce2522146c2e105ba15aa144c5010d921dca100c3750ac5057e45187790dbe10ca0aec70d0225051e0ab84c082271404089844d13120dc418188ad01fa0b0c0a3853113120dc422682a9000e0c2423581970402228c010828902be12ec268414793120dc422685010552001c184846b051a099c0ae8385097601d421983b9028e0b4416484d288d714041bd837f00f61aec45142a986e214041ce8487000e01d43648724851b26240cb844d0a0210d421880070976247c184812500f612d43e581ee84ff0a343554145828a09a629487468227140435e830304fe044c1b8887912c622b415485cb04d10b0e0bc89cc85530c0c0898371115a1af4280896304fe21e41ce826992ba065c00389b304d20b0c1dc88ff03b60492089c27f06061af4280839f0d860aa4148833906820d643ab88ad02250aa61cf828307fa286a141c303128909fe2808303126a05ee45687728227007c00e8501073e0784141811309ca05e40bd86c108d60a3413f82a8873b0e7408f802082ab10d421881550981287625f80209437158c4564a0d93de1a324f4c67b096219e245ac4b1122d228e21a891f08611af61fa89428d77099c003439385c20b7421842e588660b9421a425180260e4c35d41618a5e05841b783ef04a213ba1f3c52f08c20f9c4f4800a826f04dc07045658aca1af420e47e586de1aea2b2c421026e10721cec20500f60dc445142058036007445a40f38a02149c1ca8565073a081410786c305961b541f783e901e60d9405b46f78fca1bda100c501003a006c03d800702ba0494161820091870d6446141458a5205141024885809e072c506882290030e3c40080b5110903761c780dc94330fec4ae4a178592285626b84cf029605924c4c525073a24141d084b281bb03744c4865d0a0e1cec06e847f0c75284e2928920868b0d1433283470c110d161a2834b0c1528460e8813c941f192c32d860f0c7207dc0c0423f847e180a503ca070c890ba6174865e92d71a24346866912521a2a40fc6f50ef21d3234cc1c911850f5e1c2896b06fd0be634c86630d36093431642e98d160ad440f83d685530dec174839f05f10a0612d867a84cb0aa413282808d2f1a2c34b866d0c261ad431449f58cc227d432e497992f218fa06ac3a103c21d2406a841e8f1f0d643c7410d82960432075c04f01d528363bc81a8892314c438c4469841611a41cb800688d307844a6849108d112a6008800f0951265600780d90dc5035e22e81cf01ad0dde28083f709160ddc4c7c423007e107a49bc8b30249017e2ce855f00bd118e0b981a4873b140428b839d0a310d9e1b38463132922d615c815c914722240034879832e12b23fec3f710f11ede363858c8baf02d42eb478f88c613b21f3c1d307ce228a268c4d50f1e13423d6c1f70302201c300446989fa) (ReplayFast.packedGroup 6 0xc6049816d060e1ffc1fa816d01260c1c3ff80d1000200e42938031041613ec01b8129010a00cc0f8816f07fa03220b7c013025a0ecc4a6412981a2024c00080390a4e05b410584fb0f9e004c00783b30b9500de049830709f600dc4b180c281a3024c001800101e60bf40e88935124e1afc234883e812700e4292803102da082c27d8093129a034409481c3031e0104042879f03e2119c0908007060a1dca094c12901262534250848b0416034401884fb010a03240e1816e8253082c0b681098386063a068c093129a082c0e181b9059e2432049c039006205b410584fb0a22074447880930f3604a40e1818c81271e4c05f8129000e03440498109031e0fe42748263083903460038041002a063c3e782cd09d2271a01cc20b09f6146c068803903a30e6c07940d1841613ec28c851b05a203440b680010212210400a8373004a1efa084c00f01261f3a01cc20b09f6146428d82d101a205b4478812d0f3600543c98093017e1f3a018c16d041613ec0e88909031a063c079803900620924094801502121464168851a821305b410581d1031e063401885270a520422124c16d041613ec322409981321632084ca1106b607441248957009e04241508915067919164cb88f68bd30d54145845106a6201435245cd871220cc04cc0990f1503460b6820b09f6146428d86ff0e92128404486a701a203222c8c4810f650f6605a834b07b10416508835b0492255c027810505420cfa2acc66b08f619b229fc7b50ced148645b86c5126d12d6230872288970d7c3af443f89e213cc230853683df07bc26e81e8879b0cdc05788a2865b195418683cd0c12281c0798667053b0e241de896085130e242e6884b068a0a24187857b077a2132144c84b0be109960b581cd128e1ca407a8022849307440b585e91046028c132424385da10fc35a829d0b22162c2a485c30486148446e41bf88a605ac0df89ad072d032e34f828f01e2112c1fa82e50d76092400381750f42032c29f4241811e02da0fcc1c90fa100fe01f895e83cb003c1db40d78de2113437e855903ca035c2fb8241056a28441de860d0cb207e432442418ab217fc2ac80d7096a113437e81910512014437888910bee28441ac800b065a24ac2e98597131a01442ac8289089a1bf40c880d7096a24ac2e985970de222442fb8a1106b2002c19682410c0a234c32244b58606113438542418ab2035c22686fd0de2064444882890bee28441ac800b065a0d0c2aa874a83f31564144844d03221d2c2ec85490ba6165c0fc822b0dfa035c37888910bee28441ac800b065a02d4447824102b21534469861e865b195c33e86470c161d2c11581f910c202d42ec81b70a92188412080f112ed035e0f28289089a156444881910de201440798a1106b212d406b877d0d1d035e06b82b50a0e174c2cb83bd0ce6199c469860c856b0ef434340d7877a035a0f2c0510ab20a2422688910686064437886fd056a19d432b867d1422182c05a83d50b4e173c3a581e5096a191a15ac559089a22441a181910de21bf419682b506b21df42aa87148efb113450886f100a21a241448891032212d4345877d050e1cfa15ac44d0dfa1bc40c888910ab20cb41a187db0af6165c2d385d307aa0ad450888010bdd0ad622686fd00a21bc40c888910ab20cb42cb85d3142212d415a877d0bf112d6226883d07fa13fc19484b4856b0ad432f47db832222441a18310865b0d0c34786631422231430b428986aa22420c8c44d01d20d5422680e906b61bc40e18559122205ac22680e903220cb41e488530351064622686f1070e03a40e1816b0ab2244407986fd03220c0c412805106fe0df426c84fd07260a240d480f505f2000c4228013127d0a260b581c300a21134011828901ea02b44a340238fb6008c17c48259006268c196837e8e1720f414783fd09fa1c2a39fc67508ff23fc18741e58cee1df433c40d78d021a1c23f868280a3014422681c31225014602880d7051e1cfa06bc99900a1016e331838d0cad014622683f5000e03f44d580511416228a028c307089a0fd407e817101ae265437e801b00a205944c4833b03ca2194412805a935711341fa8007086610d425d884f00a21bd20f2c17100e2079219dc3c506ae0cea4c4c051085e26244db4999889a12ec25c80210a8201544c4c0b10e991bce4a889f30de5089e459822703d912a627d83a50951258e1aa895d88a626624a2c7970a3921b6443839b09f221b24a1c5250e7124de28d84930f3124ce0278044924b136429284cf05e6147c277812f020e092c0b2475f8a621d7a48fc6770d020e24344491589c60c14496818c9223171c343868f071219f247fc3450cd20d2430748db8d021a2445dc38912c10a86150800c916b13ec45a48b789f6149c45ac5190a2e08343cc489f88a613ba43cc3fd10e3114c1cb484587260af2401c4dd09b21e9407889248597145c16583f287e30b6c17383f08fe7034418047e5839a200a034c03d03a20d8445d8068899f1f0c20e801f02961f9426747c3883a1f0c26b87e5854620923f0c2150a5214623efc349062906e60b6818f122a00f40dc423d83fa056c46d823c877313741aa890d11160ee2393c4f90fc11ae635c87268fbb0f1c19581548faf0f1c14581548f9724cc2a785d30c52189c30f876112511f2606c841e833f)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc31d416f84520c5c2b48479091a08e40b785d30ae21d442f5431787c21a6a0d9c4e309be21c20d8c597062d02de05b86070362180a05bc0b7036a06cc30e40b78c6206dc30c408f87da023c05b42a38cae181c32a834905450cb619f819b09e10b2629f84c48547195c31888af0cb10a5e34d86170d1e113c33e423f847e19e2138c3bd089d098619686648483056c32285c50b850626223817d891613dc063803310aa0904130835505f613cc0be81890182009c36088870ad109861fb848b083a215427b89dd13d600c443b424187ee122c20e885509ee09cc138826113ba00c42e5423f8c261acc34140c782ce1a7c025845d134a0a2c1fa80f105221cf400581c902150296025835d014a13c2025c44d0095017e30f87df0c01016612086728097149427683550a4a13b41ad852509de070c292805909da0d5c02f834309de13ec27c804b1242071c068821f018e19fc33386230c6e0a5c306421f8c6a195c33a86210c8e182c403876d10e5031e06382198c4a19a4207860e818f0594503838908821dfa02fc5250e59016629284ed06b2250c29284ef035e13b4509805f0966031c28d821903ea016448284790096087c1ab810706b6281c3268165047e181c31882970cad08fe0b28441081a16ec2bb854902621f343d68604843f250c29284ed1426017c25980c70a36021c10c8059120a126c24284790096202c1ab89d513f6041c0b2823f043e0c0c1c1837f05be0af41e483ff06e108fe11f824b8c0e103c32b423f877a08ac32388bb0c09087e32c822b0c9104c631c862f047e18c2063c52509de072406340d18416116433b40c780be121424e890b0966022429284ef018e202c38c80d1035e13b424e879b03c2012c24284ab070e11e409840c782e607b411b81f1107606640dd80c7086504c61ac8343020e17c4326813102cb187430c861b12da1802098c1310c6e18d430183bd103a163a098c441081616e42dd87210aee23a4414878b0c8d041e1ac86390c4a19a429c865b0aa6192a068c525134d017e29285170a320254276805f002a04c426b83e506b20bca02fc52509de0254009898707520eb4164824b142a017c3c6821e8097149422b84950096034426c84ef0a2e146404a81310496005416682c9084a041c50a40d188ae149427680d10096115c24a841f0a4a13bc08381c702c903460258457092a107c097841d0a4a0d743cc851f01a213bc083824b01b6285400289c080970fd424a852508ae135c20e80d109da0a8c3e1835d07ca012a0b2c7c302ca107a2c7c6390b1e18c2173c35908a20a2c35682e7054118a64de889a8a7b18ac30f86010c42188c31686290a5b0d243ba408f87da004404789728a570c0c29e44cf80d607ba11cc79504720fac00e82f487f71e0414a42f189e613bc1ab853682fb13dc0be421786b2116c2cf828b10ca0b6c352420d8d561952025c04b041a149422b84ed092a136420f84fb0a3e1e5c3788924841b149442d404b88ae149424a85170a32012c0738217059a0b24212841d0a5a0fec06d404b892a149428c851708ae012c483820d0d86017c50b404b892a149428b809508ae1e5c10f804b026a0fe42a2842482cb133c097816481a3034424a89530a4a115c276899505e21f0c267816485e314ac3cc8a150a3e0bc445c468789421f22322c44311b9059e29487448117022c12c825d0292059a2e5c3f709ee11d44e885a30d86017c43145c58f0225622cac88d0b5115a61fb841d083e27442d188fb05c211ba1bcc379104d04160b581cb1046255c3b781048ac7149c40745138a4e145a050c0a3014206b2288c4bd0f89043627f816d07fa139417d86a3021a0214084447788de11dc16282ba87a3103c33a4375852209444ce4373803a007c11c41d183a219d21b3c80d0b51017e0798387076213ec018837306ea1494289805f0c6a18fc31c86370c620ef41b385a70b4a16840a1836d00d605cc0f682290a4621e41e843678b1a18cc1b385950c05017e2fb85f301e60ec41ba852506e60e1c233805f0a2219844b086148a2303cc1c383b100620dcc2f9846700be144441885e68a2315ec2d3858d065a11a61ac869880bf0ef432c860d068e06cc02f831088cf075c1ad88d687571e2c337437581e60ec4509837480bf02d402f43758bee03cc1d888cb0be60dd43c783ab06e600c41c3809981320cb222cc61111b6197204cc099118a19642e686608133026430a444f906215ec2d3896111b10f6632c867f12c218321e6c5c507a50ece17683d8875703cc2fa83bd0bed0dd63c78343119223fa1b9c0f304d20ec2168c6750ce6038c4ad42cf92f60a1e14388de811b023405c410d89fe04843e9410b8216006c086420787fe0a3c0f4c33907860a8208ac013022a081c0f442a1867a0f3419c4299883e107406c874e84c700f41d38320849309444514241877a19d2107c3bd0cd1082e34483bd0d01074607183d2837326cc21c877901621e1a0d5c5290e5d01ce27e80730705063e27e856282df0e1c283412981e2113c080c3fd1149039612083e881a3125422c4053851610041ff800709be0d64029833c81971c3c23b40ad8d76032c078869f0dbe02b40d4828f027d03261d2851a81270bb41c58940807313ec45a87490756083c28d4037888615a40d5810101ca0a62019c35706e9) (ReplayFast.packedGroup 6 0x97c03f8154805b1b244228007005a0e12015c04701e617b4029802b010e008c1ca80410096011c079864d0ca2023c23480ab0962281c48b892903be283a055c68b0c26211c31e4053809600ac229808700460e5442489f50606014c3eb86ac811f08a4327822b03921e94258813f08aa27d2015c08700460e54020804b008e03cc326802b043e02cc50640878082008c1cf839503c207ac29480e70266071c03ec25d04ae028c479405d89c60c2418584110f25010601183950ca6011c020404587ea0352011c04b008e03cc27c8023008a149c1b2870109e20bac0ea84d4808b011c01186530083072c07984f90606054c1ad8467009e1a84082813d001a011421388748057012c023845106061ab403087d68047011c27c804100060174043807d12060c2c001800101e6070c04780230056114c412856c811f1d3437a82230ec901f6043807d0a4e0174020830b0096011c07984f90c9a023c1c1886b06f600b401580ab078e214c4da857d0452274c059c21f140e23fc15489e702ca090c12540ab90a61baa047c05d008e03cc020830b000613e404782bd05be0b74395802b0681023e1628944810f010427c808680fb010427c807d010f0fd443a407d8096011c020805d01e613e426a85790616145c28d8139140602ac061405d80820c2c025804701e613e41e781eb0a521e7c28d80e70daa0e0c3ae896509ca071c20c87188083012c02380f3008222b402e83cf03d61e7c03e405d808e22b402080f309f2017422380870e921d742a1851d083e13944588796810f017422388ad0082021c04780f505c9023e0258047008201740438005115a031c0048011088e023c17b87af0b3e0304370408f89f227f2043c447115a13e400386c910d60dec147824880bb012c02084f900ba1e7c28e808713b101f63ae87ae80bb010402380f309f21d7402e80070612134202ec041008e03cc3ae84010f5d01060258047008201741588007080213e4047851d01e607ac3cb89030f5d010627c808f0a3a07d4025851303d6011c079845108a6111c03e80410c9a02dc4bc821f11c611ec141404189f2023c28b84e9008e111c22980410a3901f627c808f0a2e139c2748047088e114c228843b0a3a144c0f5807d00831b9c10e82b10082240c3a387ae811f012c02384f908f20b1402e843b08a2114c22384a70f3e04e428d852709d2139c4b4852900fb012c02380f309f2193410f88ff140e0c0c206846b0b7216ec2d989b30b5a15dc2e08339141e0eec0b289ef105a0ba202ec05d09a622ac422406b851e1fb202ec2e10982234400d88ad06e1011e023839b00ba1c9c3c1405d87362432023c35509f20e6c17e831f137601f40bd40398a4e00e2014c0290d46138c0e5804701d6003202cc4430ecd011e1ad82fb060e072c4994029811e17dc351830305f600a41a2806b011e138c26d804700ba12bc4f48059070e2444294880880b319cc02c84db09be07442d485a70ec216841b582af08da1b744d08479063210cc33b843b0815017602c80e30cca0d1402e81d10b4a050c2918229038e03d40d2405d8cf60e1c48885290a36145c0738479093e19dc21e87ba808f14ec35182fb005217ac035823b09c602741a280b30bce0ef41c486b30b3a15ec2af85a707a6163431581b500ba011c40c80f881670e24304861f036a20e204ec1d301331a8c076832911ad01ae2f58029011e0bec181806b013a06cc04c409d86060bec047802900d6098404e80c7016502764888345017e03441de809d0569034614b80d10c0e113c33040d192c21cec3db8614817f244432b80590cfa0744363873a813309841a280d10132195c30580590c421ad433d409981321834207862281330e241de809881670bec18284df031202cc22386e081670bec014806b04c20c0c18383050d46137c49680b3087610d439e82e5066a051c3d040b3816e0d1405986570c0e1964330838904e102ce05986850c2a0a7433d40b38166182c4f482410c4102ce38e8313047e0e24258860d0482188a035c08f0bed00a604782fb00521a8c18184e309b6137c0258911030217ac035865b0cea19fc347873b11fe0a1a035c04b0bd624441a2806b0cae182c02c867d0bae1cea035c04b122201ac3318617056a2582035c5eb00d60ef404ec659013a1832035c04b068a17ac48883d902de012c1d889110b2615ec2cb85850b4e174c1b5836d07aa190c4e1850b055e01ac059847903ea205c04b81f101ba02fc22b86e2830314c4226871882df0d14187408f86ae228404783c3078a0ccc1988307060a1a8c3fd86d70f410396209869a811f0d5c17d83030d46137c07a81b302de1134223808f03021c3414885110ad60cb42578527139614f40cf80e503cd067e31e86310c7e093431d40e58876039432b86070caa103c41a40e583fa142447385d30b6a1a4a047c44d0d4603d41ab84e30f42069419a805509d215ac04783f105b603920c0c44d0d4603d41ab84e306e6060427481a9066a01544eb4181811e028c1f6416f836602dc35180f506ae0bec18184db09be1bb4019856705ca10cc19a84af0f4208a40af89b102ae051c05182a3062e05bc30a860b0c1a180c300838d047905be05b822905460c5c0b78789045a067c0fe81870de606041c689670ed21a14311857f10f9067e31f819f0c32)) (q (ReplayFast.packedGroup 6 0x3ac24880a9070208844f580970ac9027e2e383030059014e1fe816b0a5500961c7850506ae0d542e3830306b211941c3835b005a188407380d70cf6110c07b89c50902009402984fd0782027c2e0882c804b070c06b816b060600b44d3853704ca26bc06a87110ace13641ff8747078e009207bc38f06aa0d6c1ab85c7060600b4310835908ca035c33d844301c60e1c28283f50eb6111c3ee83c1082a27a423e837d0f5202140fa80cc81cf0e3c310860b0b8e03cc2f684650c6a039c0fd81b507ea111c03283c101ee17f407189e9088611f43d440f7914e195c43986e90b01039e1c786210c1618d40da8505122203cc3c48181043d00b6056802c804b00941bf40e5842a039c0c640e190ce089a06fc70305160aac0ce84cd086d03664138421083a02f4265873c819b05ac08440278f36086c1d7879b0e920364013819309c2240c1398422804f1e6c06c83af0e920c7421188f903bd004628081f2800b0bec0278357019a001400883db07460e9c372899d10b22264191401186ae257448680df04be224c02780cd04fa00444aa89e105f60cec4278005004e23f444585eb0a6602dc17d833b0a66149c50581ad045208d436f814f01ca17b4238811712a1037e02780cd1126243400285270a660bec1ab897102ae0f0c1e280110122008449182a108a6219c05b886903b612bc25f814703de079c4e580e10bd9001617d80f712e20f141e1802106ae1ce421d84f1019a013c0d381c9022a0e1c1d18985074e0e940ab832304fa248c002886903b6037c25784bf0296079c4e584a3034604ec0fa85fd0ee2276c3d54157929625540b24115809e0d5c486889312fa0fcc4de817a81ef0d5c27881af0e72033417d804f01ee069c0e4816d12fa0a44147842d07da008409f8337035a08a411a85ed022a18a44864115870e0e9407285f9054e120407040f785f60d5c44e40e192a217aa066c3570ea60d5c17d80cd12e20cf41e183c507b6008444981c302d603dc502819f02ae10e2066c35701d2149c1ab82fb04c606f41ef832312be0c7c372800302da0384213828f085a081c010811513ca08d40664115930a149c17d828f085a240c4f284e5022a03320dec04f11360e8c16381bd07860f1419b881e837b0d5c17d82630ed61b944c888c682af055c3e340638d860c9c03182ca8373152c17a41a786ae228208fc3fd02e6037427f811f0602205c090828d0e1a00844df87a0834b08bc23141a38cd619540dc863282db0f143f3414d859a248a0a4c56b13c6068c1ff8438822f14bc3f540f180ee07ba075c4dd11d5035e0e180d6814f05ac0d3405783fe05b410481bd045e07740d2800303de0534062872500ad000e00180a70291000e4fb80a7000503861a88291067102ee29388ee80df1144354806e805b06fc01640ad839202b2034c0f101d60762032c07500761ae420f404d86ba1bba01bc3b3006e16aa01dc3fd0f4500360e187d902d601141b088110076038445e800d00ca04d403486d9009a005412780bb0a4e0892066c95f130a140c06681170891081e0b5846b09ca0ffc4f24203941606b20f8c35f00dd07ae2288303008107861fe852a806f06dc1fa803683bf0fe44f241d7839210fa0e8c9d1131d07061b084f28373158435740fb86b203ea0d4c7f30405067e1ff840113c100f626d84d9083e0a6406c803d06420ebc1cc850282fb02bc4d44007800e00ba0bdc2f505ae0f0c2cd417981ea05de18084e482eb0c34144417182ea1f020b4c2fd10d9058603b816082cb1a8c4ef411582f20452040c305040d01c617f885680870d3c011400780e2001a012c025000d000e00180808003000402141498002020204ec04f037e02740e380ad0059016e02d8658827b185430386011036181207cc6090c1e03e441b4137868a23fc33a41338ab6160c32a410b87d613ac1f741058c4a0ef431140f98c1e0ef430640e784ba039c12c40cb89fa0fdc29587f1120101d603a84fd091e0fdc22380cb10ea0c0c2358007136619c41e4869481db192c31c868f0f72253a065c4fd056e12f406582e481d70b94085407581e622fc03a84fd091e0bf41cc838305721b043aa40e78292143a070c03b0381037627f8772817f05f4011404f8396013c05f84e301f21a8a05fc1cb06b620ac3508291017e02c406e84e1110902fe1da80be81bb0d6c3508291105602c444286df02ea05dc0dc40d382be0b9412880d281ab26bc11984350492034e0d1885e81a3084c12a40bf93660cdc3d040b3871602ae0fe873b06d21f52047c1fd030d018614580610ace1a8c020408785fa0e6418f8321137609d434e407f86aa1ce427981d30a6d01b60dd843680bb04dc070801305e500ae22981c90055011e2808784808b0d840eb88d680830b9c036402d88a6072440188c308d6002c015c8a90a9a04bc0704023808e008c0f08041005a00ac10d804501a6073c4e7819502e205a2029c1c302d611ac17c84e50852260a022c045008e008c0f0802d0056086c02e8087008203cc27c81c302d6030c23582f9076a0214001837307ad0116023802303c200b4015821b00ba010427c83c9078e00840e180f7130605ac23582f8805b0104011839f072a0e840f0804b008e03cc27c844707ea128420e8547008a1b2400484e5005a09440aa821704be1512016c6c9005a) (ReplayFast.packedGroup 6 0x14140378137011606fc2fb838f077a17d4029802505a6051a012c0250149022e2fb838f061a141404585d30b2e013c037847e8117022c2fb8505061a0e3c0378029014e0194052814707fa037437b85ec814b141402f80a4814f0c3407985ed0ade019c37b408b8392230c04540a1809e00b2045c04f005200b2033c3f501e6019a03cc38f0bc2177c2f185970b9e16b4053858d021d01d6062847680df0d64037406780ea055c4f5807880c725ac2cc873e80bf071c398802500c900e648c800f011500ae0d9811b005500ce2ff80330bd6149c1ab8752806717fc01c8447006500e609780390bfe02ec0258063000a17b40fb822b0a4e0d5c27881af00be072443f862080bf149c1ab84f1035e20a4293835709e2158c2ba87690e4215fc43e81c900bd018e0a685fe807317fc293803900ce04bc05d80bd0142149c0258067013e018c01c823b0cf604fc12d40bd8096027c337866d0cd6093409f861e814317fc05d8039017a04bc2b180a10bf104fe0e4889e8143149c45b847900ce012c05086130c2a0a9430081c906ae13c205ec04b087608b40e480bc825f069c2f740bb817617fa024c4af0092027a046c5e906a6167c2288150802b071c004813f000a0bec1aa808502d612240a58055011a05842cd80150462052438884bd0fe900561aa805502c2166c0b587e5038e1cdc38382fb140a05c401089e30fee09bc22f8211002a04bc0f14161935e282c4a3413f818617a2072c3f5072e076434f81b301ca04fa096c0cf0a8e04b4224415780ea13f40e8414f85860fd4223837881a301d406841338266156c30f41358902056c472412182e600c427d83fd023e05dc24980f50242252208cc065053d03de1a38242805711ac01540f188a607240d9880308d6046206dc2fb06aa24343f483b680a30fd422b82fb01de014442185a301ee140c06d80f506ea01cc38680ea81b7014442185a301b604d40a7823701e1053e1fa845700e503de22280f68237072422988028123008411a8867029e00d4048811b03dd053e26e815710b2080a0a6c04b0bf9052e26d87590dea1d343bd833c827b004c0f2413985da0f342ad41198056266c005406987ea01a207ec5ed045621cc09e40b18162187206cc28f0e8502c632a84430cc102be30c8633088618fa03dc3f501b101ce07e81bb12de008200ec39100e60af416a801d07d20fac129897c80e70e4416c4011802201ec00d8501008f0bf44c985d11339004600882fd0a02081415c840310d60e6408c87f90272233a008c07b0022140423986c1046e22ca008c0110d820bf428080b1015e0c6c039886a80231b0403d801d05fa140402380b1002210140b040738a0201ec0f688b3056622240398014800f137426d80068263152409841478136141a09dc9851125048e0ff893a822f07bc001833c81c718843b1862280bb0f9c02e405b8402016c35880e2822b108412f86e0821f1644335410982e621e2083c027064a09e413988b9137103e6298881281ef120c3fe83fd096e1e9c23882c112fe20f200fc85501ee1a1c245841d09ee274400f82c113d61e6c37340f786ee048a076c3fd051e10e419c817d0679039e35184e4817b149c277405d83a614c40b18461096a1e3408780bd00b9039613384cb04be10aa071c677071a1a0206ac76903f6061204ac26b12960c8a039c6c9012a024403982b9005d03461fb84fd131e1ae417e80ee81930854072818d011a006c28740c38a6623ba020c0410516159c35140b98bba002410b845b11d9001e4ba8006803f0fdc27b88550916274420e88fb04ee09b400f88d50171030642e85ec817311bc23a82e10575028e29481cd042a095c12e80a3048e02e205ac5c9036e02d41a5855c815b072c0e040a985f60d543c1814d0645029629b870080c70d7429384f1074a13ec25480c900c60292053c389075502861a48556813f17ec25885fc812f20bc3034085840e030a033c4f70a4e1482012c00106860fd40f580ad0df600942e985970b16019a03cc4471029019e2fe85f110de0c44310402586aa03cc2f683570a0a0d6c1ac850b0a0e07d423c80250f221c144e58085019a111c1fa891b083900961aa80f306060ff401240658bea1bec000835506ae0d6c1ac83430be20194071867b0c420b44221859480cb0c3c2bd85a701f20ef441985fc804b0d5c1aa807900ce00ec0cb806509590006282835506ae0d6c1ac838708ca171c07985ed013e00044c08097078211f425880250c4a110c2a7865b01da02160e38085003a0154053408582d6071c04680850e222814010408582d6071c0798303003e0f1c1488341125e143c050814905c20df4042896504260332050c1c701e609940688447082a102204bc35706aa171c1c380798606019c03c84bf132624c401d406786060d54033803b051e1b3a03cc4fd07fa0c0c219806b086203d41958a0b00f20dfa000c35706aa171c1818387089a000408084b7107a0cac197818f10bd000600083f5012d00061ab83550b8e11340c8835906b6027c07985ed08ca0004219806b004a03d430786250c7209ec0da81fb0b0e2712000c35506ae0d641ad8001012f0d541ab85c7013611340c8835b013e03cc0128491020d000604f85c7089a12ec4c98541037606440798303070e141413d86e1000202f406084e50142))) (q (q (ReplayFast.packedGroup 6 0x9e41c88071112e0bf4001804f077e21ec065801c80af0014023c7d9133e023201ac6190c6218ec1158134805f0dd43ce815e800f00d4003402987a60f54176820c804b009401940118cae0e2432d400f8c6218cc3228618800705cc01480030a020bf400787ef0075003e001802302e6140401482fd09ca003c0088057038e072c0e1802f01c202a2017c0570386000c008800f039605cc280802905fa139411a804710ce02a2008c6bd0005003e00180290a02003c17e82c2801f015c0e181cb00520d7c00182fd0a02021c0078095133e05cc008871708a222cc11a819b004200bc460831d0559015e01487d902e6000c280802905fa139439b839d121a109c0148003002221444ce823507b900ae02280f08007000c2ff84fb005205cc015817707fe015c045830100660d544f186e5067a04ac1e54057800617fc27d802902e600ac1fa8176805700a400185ff09f60bec161400380b614140148003088e00ac04481730052111c17d875507ea125c0418773072e015c03980d901d6014407a84990a6a01dc03340898a0a14dc39c402b8052004e0e387328007016c2fa8029015e000c0e281c7045e069407c87d901ea08b418080a1013e1cdc21680130d1a1a2434586410b621b342d985bd0baa170436d85070a12131c0888387000207d40ac811711ea0c82009c22d0f66174c2ea85fd0ec21cd404986b7069a225430f4003805205cc044844d000613fc08083fd02f1000e02d80030a0a0224014844d015a05cc17d835500ae00ac00984d9037612e4075842f0541015e22680290e6e08dc11a819900ae0082009c44d00d600a405680f100120d5439c873701be0bec0b9802b09b201cc21980f500ee024413e8013011d0246014817305f60d54056802b09b2243406d813d011f057403340898a0a016c00180af0bea00a429b881103e2022407881a305f6028404f80a5012617f2001c05b0a0a00a40e180d7000614dc3a0405b80520d742db808f009a016c04881c30fb20012048c69312ba189c32e815b015e00a431d86af0baa1cd405c8691013e02444fc899f110502e6014817309fe0bec36540918d26189c32e815b0d22027c4fc808d0459016e014835d088e03a44ae82fb029e02b41fa817302da016c04081e901a60244505813b035a04b44f140af805211e408f809a811f101c014835d011e14bc4ae8005009e0024046408f880e00a402681f10009018e08c85fe805300a40534031843219d2014c08f00c213ec018817300521b2c025809f028a01e407980630501029e01285fe80c70c340308062814b1a3432d8689014e1a2a030c45100f20182031c30d003217fc047804b028a00cc2fa8079009e0a0c0528063077a082c10783d10209018e00c85ff009617d41418033013e27d41868063123e0e2434b80a7849a1892031c0190bfe012c019830d089e018a052c2a90c21023e0b984fb0062012c1fa844709ca0e5c05c8028811704240904089887613bc27681c906be08b2036c325020e09e420d86e680af0a440364003845e1ca410480570006048a033c06703dd020e1c982be80cf044c092405982d61b2a015c0e106420c8c16683b701121b42012c5f3003300ac01288cd003100e60ca818d0072240a00cc0590056022c186802500ce0d5c02780830bea03cc00c83bf0606243c2f6833904fe08b4029828f013e023c05285d30a1207d44f180cd0a2a1ef2052c09b0b69023e04d822d0cba1f2c349408381060e340158059009e019c4708147024e07d408640678056070c2828059088e0bc202dc3c304fd00ae01580598de20092015c04f00ce022c012830d0056016407985ed06ae00a40d383bf0bd6272405b828f0076026c4a8405980ce022c015822d004a17d402c866f0cd612040d182cf0a660d0c38340598bea0e34015804f00ce022c186805b0da60d2430080590bf9016e2fa838d0056013c033808b004a023c0d3805a811f0e3431d87770c7d016e18685050506155402d402b8116013c00580670055020e05285d280cf111c03385f5071a022c012850501fe0d5c01486ed05e207e40d780830c3218c431f80af02b6023c1fb80dd0bda190c4ff822b1239023e31f809f0c7a1be425289f88107009437680ff0a0a0bc40d7893d071a022c2fe80830182061c0b9875503fa197c29686548107023c3034067804a111c07f86ed061a111c282808b00ce10540128303127a0fd41ab8019077e272404082f104fe04544f181b9019e0dbc1be8083021502961c681b081170094045836312b9022e186845100c101962298447013e051c252843b088e026c09940418b2e05ba012c08b00ca17dc1c7802503020c34226804f016e01840528041077a17d407985ed0c8627fc42e81310bb1029602780650bee0e3c0128181061a00a41a285550c86051c050c3fd01b901060278025089a022c03285f7071e060418683f500e601041a2830f0b26165c2c285d30a0e142c321847903ea03cc11b88430bea168c267836c811717dc1c780250302141423081d712420d0c09480e50aaa051a03cc1b30141019606b8025811617dc282830d071e06fc027806f026e029c01285f500ca02943a9807906ce14dc1e982650452148c2fe84c3059d0096027830d0a0a01bc09b81bf0bee0e3c029809f004a08b404d85fd027217c2053c04f061a) (ReplayFast.packedGroup 5 0xc3403080190bfe001c22380bf0bea17f40108389061a111c1a28011002e18c43198619006e180a00bc021002202dc186800f868a005a004c0110042000c2f6801f001218d432b81f7009e01e4030860b1042188433283fb0b01002600f801d06aa001c00880030bda006c02780b7001217fc29b89ff0e0200d406a857f0fc60912004c007009e006c004808d003a0d540088021000617b40118027013e00a422383f50e620dd40aa82850056003c318402b804217d41de8011016e001c01586070caa02c440c834b053615cc0c1402b800e008400185ed01fa17942a84029807e17d2013c2fb06aa0ff427b86cb01de0a3c07681a10679008e0088003004605a43d880d11115007e00385fc8037266c022800b0392001c008845300d200aa007c6190c66180c31f80b5001d001e00e804b0bfe006400880030bda001c31a865701aa08ac027857f0ead001e03c844d009617fc0088021000617b40568009016e1ce41aa873701be001c00d86310c0608ac0a08861131617d41c3809b0772078200dc01100f2000c2f68021009617fc22680ad000e0d5439c80090e6e037c17d801d01aa15fc4f885ef01aa15fc439801f0c01001e226873905f6012c00183f500f601cc01782730036015407786e50f42264c0038051090e140a00fc6110166154c05585f508f2026c1c3811d0075004602780330022007c257804b013e0ff4440818909ee014c229804d008e17d40108345077a0b8c1c4881d0051007e257804b013e0ff427b804900d610cc14889030f5e01d407340118066012c010801d000617b401680c7088e0fd4508801f01f6008c2fa8027068a0ef42fe803d0b5217840148551002100f61a285970f02038c18a86570c160a54332402787ea111c001801f06aa009c39c850d007900b6019804b005a17f2029c2fb12c60212026c14d0065011e0298022805b013c01980fb008e00b401185f50096008400e80030bda00fe4fa822b077a148c2ed803e808f011c016c1cf013200b2023c0fb008e00841a280030bda014c2fa83bd05c60e2401485a50286154430385cd0ca9011e01982fb008e13dc02c4047800617b401989630096003407d822d0042007401185f5077a00fc2e185bf0b16050c2a8865505da025a01fc22d0266156417684c913b611ec177403381f6035c0198453003a070c2ff80190042018c29b87530e82000433d805300c900ce06b801d0a6e269a013c44707ea06a401384e500da240c0c5827307c500862fb801d806600642f9804d00ae011c1ae80330a0a000c17d801d02da111c1fa81e906ea0204505802101de10cc25f8502803b0d7401f84f312be)) (q (ReplayFast.packedGroup 4 0x17cc00c85ff009614a40d58215014600140b380390192105c26e87e0800b009400380010be600642ff80430bea14a402580050d2605d434440058002009400385f3003217fc0d58009052610ec09b871e80030074000800500120a4c003800b008614a413485f502a604dc2fe81c70e3624e421d801105da0ef400986350c4219dc30581b5001e16a42e183d3070e202404f82c8801f1d843c085710816040c0bf847902b207d40074013877a0a4c1c4858d008216a2008c0310d11002e003809d000200142ff80190cf618d40048007000617b431084430026017c33b4001800e03e40ea8005009617fc00c80070a6218d40088939089a13d400185ed03f60024149800b0c1601740008621036a061a008c1c7000d003e03e851e800b001c1aa80050e1217fa002c00f0a0a0024149800706aa1c4c00280030bda00442fe85eb009e005c30786891412189200bc00f000617b40048293000e0d5438980050a0a004402785eb01aa162411685fd05da004c4178610802727b424085608023001c1aa871308a601fa007c013000d00262f880610be2001c22580070186212c294806e800f0024186806100f2013c00380110042007400b8a0d001e18c431986190c7603dc301400f802200240278079061a018405b800f0041005e02780790012) (ReplayFast.packedGroup 1 0x1c000800506aa07340048003001a1ccc4878014801306040034005800a001c0a980a6800b00940038001039a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1834136 : (runProg 6 (evenMask 217) (s1834136,get4 s1834136 0) p1834136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h63 h64 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u91 := (R (R u2 Z3909 2) u27 27)
  have u107 := (R (R u2 Z3919 2) u43 43)
  have u115 := (R (R u2 Z3927 2) u51 51)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1834136 := ⟨⟨⟨⟨⟨(R u65 Z31 65),Z1509,(R u121 (R u115 Z2529 115) 121),Z4015⟩,⟨(R Z628 u69 69),(R Z1744 u66 66),Z2764,Z4133⟩,⟨(R Z976 u4 4),(R u121 Z2100 121),(R u121 Z3150 121),(R Z976 u4 4)⟩,⟨(R (R (R Z1292 u10 10) u25 25) u58 58),Z2326,Z3616,(R (R (R Z1292 u10 10) u25 25) u58 58)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1529,(R Z2591 u122 122),Z4037⟩,⟨(R u71 Z717 71),Z1835,Z2797,(R u71 Z717 71)⟩,⟨Z1048,(R Z2166 u122 122),(R u63 Z3231 63),Z1048⟩,⟨(R u91 Z1362 91),Z2365,Z3733,(R u91 Z1362 91)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1611 u64 64),Z2663,Z4061⟩,⟨(R u65 Z826 65),(R u70 Z1938 70),(R Z2856 u127 127),(R u65 Z826 65)⟩,⟨(R u7 Z1122 7),(R (R u107 Z2222 107) u123 123),Z3331,(R u7 Z1122 7)⟩,⟨(R u91 Z1404 91),Z2412,Z3827,(R u91 Z1404 91)⟩⟩,⟨⟨Z561,(R u65 Z1673 65),(R u124 Z2691 124),Z4098⟩,⟨(R Z896 u66 66),(R u71 Z2000 71),(R u121 Z2943 121),(R Z896 u66 66)⟩,⟨Z1204,(R u124 Z2265 124),Z3443,Z1204⟩,⟨(R (R Z1451 u25 25) u61 61),Z2469,Z3883,(R (R Z1451 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1513,(R (R (R Z2562 u34 34) u49 49) u58 58),Z4020⟩,⟨(R u70 Z668 70),(R u115 Z1775 115),Z2783,Z4140⟩,⟨Z993,(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64),Z993⟩,⟨Z1297,Z2330,Z3653,Z1297⟩⟩,⟨⟨(R u65 Z403 65),Z1534,(R u115 Z2624 115),Z4043⟩,⟨(R u71 Z726 71),Z1849,Z2803,(R u71 Z726 71)⟩,⟨(R u70 Z1089 70),(R u107 Z2198 107),(R u124 Z3303 124),(R u70 Z1089 70)⟩,⟨(R (R u91 Z1372 91) u123 123),Z2369,Z3760,(R (R u91 Z1372 91) u123 123)⟩⟩,⟨⟨(R (R (R (R Z498 u3 3) u9 9) u27 27) u43 43),Z1623,(R u115 Z2676 115),Z4081⟩,⟨Z840,(R u70 Z1946 70),(R Z2884 u64 64),Z840⟩,⟨(R u71 Z1144 71),Z2238,Z3339,(R u71 Z1144 71)⟩,⟨(R u124 (R u91 Z1410 91) 124),(R u107 Z2421 107),Z3831,(R u124 (R u91 Z1410 91) 124)⟩⟩,⟨⟨Z579,Z1687,Z2736,Z4105⟩,⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),Z2005,(R u124 Z3096 124),(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R Z1213 u72 72),Z2276,Z3512,(R Z1213 u72 72)⟩,⟨Z1475,Z2482,(R u2 Z3905 2),Z1475⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1518,Z2570,Z4025⟩,⟨(R u70 Z676 70),(R u115 (R u107 Z1789 107) 115),Z2787,Z4148⟩,⟨Z1004,(R (R (R Z2139 u10 10) u34 34) u41 41),Z3198,Z1004⟩,⟨(R Z1319 u122 122),Z2356,Z3660,(R Z1319 u122 122)⟩⟩,⟨⟨Z450,(R u91 Z1565 91),(R (R u115 Z2641 115) u123 123),Z4050⟩,⟨(R u71 Z732 71),Z1883,(R u63 Z2808 63),(R u71 Z732 71)⟩,⟨(R u70 Z1097 70),(R u107 Z2207 107),(R u124 Z3308 124),(R u70 Z1097 70)⟩,⟨Z1386,Z2376,Z3775,Z1386⟩⟩,⟨⟨(R u107 Z513 107),Z1630,(R u124 (R u115 Z2681 115) 124),Z4086⟩,⟨Z880,(R u70 Z1951 70),Z2907,Z880⟩,⟨(R u71 Z1152 71),(R u107 Z2250 107),Z3424,(R u71 Z1152 71)⟩,⟨(R u124 Z1417 124),Z2450,Z3875,(R u124 Z1417 124)⟩⟩,⟨⟨Z607,Z1725,Z2749,Z4111⟩,⟨(R u115 (R u91 Z933 91) 115),Z2051,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u115 (R u91 Z933 91) 115)⟩,⟨(R u121 Z1252 121),Z2304,Z3566,(R u121 Z1252 121)⟩,⟨Z1479,Z2486,(R u2 Z3915 2),Z1479⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1523,Z2583,Z4032⟩,⟨(R u7 Z691 7),(R (R Z1823 u4 4) u34 34),Z2792,Z4160⟩,⟨Z1039,Z2150,(R Z3206 u122 122),Z1039⟩,⟨(R u91 Z1353 91),Z2360,Z3712,(R u91 Z1353 91)⟩⟩,⟨⟨Z459,(R Z1584 u127 127),(R (R u115 Z2646 115) u123 123),Z4055⟩,⟨(R Z787 u72 72),Z1895,(R u115 Z2838 115),(R Z787 u72 72)⟩,⟨(R u70 Z1103 70),(R (R u107 Z2217 107) u123 123),Z3318,(R u70 Z1103 70)⟩,⟨(R (R Z1398 u27 27) u60 60),Z2381,Z3782,(R (R Z1398 u27 27) u60 60)⟩⟩,⟨⟨Z534,Z1636,Z2686,Z4093⟩,⟨Z889,(R u71 Z1993 71),(R u121 Z2939 121),Z889⟩,⟨Z1163,(R u124 (R u107 Z2257 107) 124),Z3434,Z1163⟩,⟨Z1428,(R Z2461 u64 64),Z3879,Z1428⟩⟩,⟨⟨Z619,Z1736,Z2753,Z4118⟩,⟨Z951,(R Z2063 u72 72),(R u121 Z3137 121),Z951⟩,⟨(R u121 Z1260 121),Z2317,Z3581,(R u121 Z1260 121)⟩,⟨Z1485,(R u121 Z2522 121),(R u2 Z3925 2),Z1485⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1510,(R u121 Z2531 121),Z4016⟩,⟨(R u70 Z661 70),(R Z1745 u66 66),Z2780,Z4135⟩,⟨(R (R Z977 u4 4) u18 18),(R u121 (R u107 Z2102 107) 121),(R Z3155 u127 127),(R (R Z977 u4 4) u18 18)⟩,⟨(R (R (R (R Z1293 u10 10) u18 18) u25 25) u58 58),Z2327,Z3619,(R (R (R (R Z1293 u10 10) u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z396 65),Z1530,(R Z2592 u122 122),Z4039⟩,⟨(R u71 Z720 71),Z1836,Z2800,(R u71 Z720 71)⟩,⟨(R Z1051 u69 69),(R Z2167 u122 122),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z1051 u69 69)⟩,⟨(R u91 Z1365 91),Z2366,Z3735,(R u91 Z1365 91)⟩⟩,⟨⟨(R Z471 u66 66),(R Z1612 u64 64),Z2666,Z4077⟩,⟨(R u65 Z828 65),(R u70 Z1940 70),Z2862,(R u65 Z828 65)⟩,⟨(R u7 Z1127 7),Z2223,Z3333,(R u7 Z1127 7)⟩,⟨(R u124 (R u91 Z1405 91) 124),(R u107 Z2413 107),Z3828,(R u124 (R u91 Z1405 91) 124)⟩⟩,⟨⟨Z565,(R u65 Z1675 65),(R u124 Z2693 124),Z4100⟩,⟨(R Z897 u66 66),(R u71 Z2002 71),(R u121 Z2944 121),(R Z897 u66 66)⟩,⟨Z1207,(R u124 Z2266 124),Z3503,Z1207⟩,⟨Z1460,Z2471,Z3885,Z1460⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1514,(R (R (R Z2563 u18 18) u49 49) u58 58),Z4021⟩,⟨(R u70 Z670 70),(R u115 (R u107 Z1780 107) 115),Z2784,Z4142⟩,⟨Z1001,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64),Z1001⟩,⟨Z1303,Z2332,Z3654,Z1303⟩⟩,⟨⟨(R u65 Z405 65),(R u63 Z1538 63),(R u115 Z2626 115),Z4044⟩,⟨(R u71 Z727 71),Z1850,Z2804,(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),(R u107 Z2201 107),Z3304,(R u70 Z1091 70)⟩,⟨(R (R u91 Z1373 91) u123 123),Z2371,Z3761,(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨(R (R (R (R Z500 u3 3) u9 9) u27 27) u43 43),Z1624,(R u115 Z2677 115),Z4082⟩,⟨Z875,(R u70 Z1947 70),Z2887,Z875⟩,⟨(R u71 Z1146 71),Z2241,Z3341,(R u71 Z1146 71)⟩,⟨(R u124 (R u91 Z1411 91) 124),(R Z2432 u127 127),Z3861,(R u124 (R u91 Z1411 91) 124)⟩⟩,⟨⟨Z580,Z1721,Z2745,Z4106⟩,⟨(R u91 Z926 91),Z2011,(R u124 Z3097 124),(R u91 Z926 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R (R Z2297 u41 41) u61 61),Z3514,(R u121 (R u91 Z1246 91) 121)⟩,⟨Z1476,Z2483,(R u2 Z3907 2),Z1476⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1519,Z2573,Z4027⟩,⟨(R u70 Z677 70),Z1799,Z2788,Z4149⟩,⟨Z1034,(R (R (R Z2140 u10 10) u41 41) u58 58),Z3200,Z1034⟩,⟨(R Z1320 u122 122),Z2357,Z3707,(R Z1320 u122 122)⟩⟩,⟨⟨Z453,(R u91 Z1566 91),(R (R u115 Z2642 115) u123 123),Z4051⟩,⟨Z739,Z1886,(R u63 Z2814 63),Z739⟩,⟨(R u70 Z1099 70),(R u107 Z2209 107),(R u124 Z3309 124),(R u70 Z1099 70)⟩,⟨Z1387,Z2377,Z3776,Z1387⟩⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z1632,(R u124 (R u115 Z2682 115) 124),Z4088⟩,⟨Z882,Z1958,Z2908,Z882⟩,⟨(R u71 Z1153 71),(R u107 Z2251 107),Z3425,(R u71 Z1153 71)⟩,⟨(R u124 Z1419 124),(R Z2456 u64 64),Z3876,(R u124 Z1419 124)⟩⟩,⟨⟨Z610,Z1727,Z2750,Z4114⟩,⟨(R u115 Z937 115),(R Z2059 u72 72),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u115 Z937 115)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z2305,Z3568,(R u121 (R u91 Z1255 91) 121)⟩,⟨Z1480,Z2487,(R u2 Z3917 2),Z1480⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1525,Z2586,Z4034⟩,⟨(R u7 Z697 7),(R Z1824 u4 4),Z2793,Z4163⟩,⟨Z1041,Z2154,(R Z3207 u122 122),Z1041⟩,⟨(R u91 Z1354 91),Z2361,Z3713,(R u91 Z1354 91)⟩⟩,⟨⟨Z463,Z1587,Z2647,Z4056⟩,⟨(R Z789 u72 72),(R Z1900 u69 69),(R u115 Z2839 115),(R Z789 u72 72)⟩,⟨Z1105,(R (R u107 Z2219 107) u123 123),Z3320,Z1105⟩,⟨(R (R Z1399 u27 27) u60 60),Z2382,Z3783,(R (R Z1399 u27 27) u60 60)⟩⟩,⟨⟨Z537,Z1637,(R u124 Z2687 124),Z4094⟩,⟨(R Z892 u66 66),(R u71 Z1994 71),(R u121 Z2940 121),(R Z892 u66 66)⟩,⟨Z1181,(R u124 (R u107 Z2259 107) 124),Z3436,Z1181⟩,⟨Z1430,Z2464,Z3880,Z1430⟩⟩,⟨⟨Z622,(R Z1741 u66 66),Z2754,Z4119⟩,⟨(R (R Z972 u4 4) u18 18),(R u121 (R u107 Z2093 107) 121),(R u121 Z3138 121),(R (R Z972 u4 4) u18 18)⟩,⟨(R u121 Z1261 121),Z2323,Z3589,(R u121 Z1261 121)⟩,⟨Z1488,(R u121 Z2523 121),(R u2 Z3929 2),Z1488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1511,(R u121 Z2532 121),Z4018⟩,⟨(R u70 Z664 70),Z1746,Z2781,Z4136⟩,⟨Z987,(R u121 (R u107 Z2104 107) 121),Z3158,Z987⟩,⟨(R (R (R (R Z1294 u10 10) u18 18) u25 25) u58 58),Z2328,Z3620,(R (R (R (R Z1294 u10 10) u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),Z1531,(R Z2593 u122 122),Z4040⟩,⟨(R u71 Z721 71),Z1837,Z2801,(R u71 Z721 71)⟩,⟨(R Z1053 u69 69),(R Z2168 u122 122),(R u124 Z3301 124),(R Z1053 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),Z2367,Z3758,(R (R u91 Z1370 91) u123 123)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1613 u64 64),(R u115 Z2674 115),Z4078⟩,⟨(R u65 Z830 65),(R u70 Z1941 70),(R Z2880 u64 64),(R u65 Z830 65)⟩,⟨(R u71 Z1139 71),Z2234,Z3335,(R u71 Z1139 71)⟩,⟨(R u91 Z1406 91),(R u107 Z2415 107),Z3829,(R u91 Z1406 91)⟩⟩,⟨⟨Z577,(R u65 Z1676 65),(R (R Z2722 u49 49) u61 61),Z4102⟩,⟨Z898,(R u71 Z2003 71),(R (R (R u121 Z2945 121) u122 122) u123 123),Z898⟩,⟨(R Z1210 u72 72),(R u124 Z2268 124),Z3509,(R Z1210 u72 72)⟩,⟨Z1466,Z2472,Z3886,Z1466⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1516,(R (R (R Z2564 u18 18) u34 34) u49 49),Z4023⟩,⟨(R u70 Z673 70),(R u115 Z1784 115),Z2785,Z4143⟩,⟨Z1002,Z2117,Z3186,Z1002⟩,⟨(R Z1317 u122 122),Z2335,Z3656,(R Z1317 u122 122)⟩⟩,⟨⟨(R u65 Z411 65),(R u63 Z1543 63),(R u115 Z2630 115),Z4046⟩,⟨(R u71 Z729 71),Z1851,Z2805,(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),(R u107 Z2203 107),Z3305,(R u70 Z1093 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z2372,Z3762,(R (R u91 Z1374 91) u123 123)⟩⟩,⟨⟨(R u91 Z506 91),Z1625,(R u124 (R u115 Z2678 115) 124),Z4083⟩,⟨Z876,(R u70 Z1949 70),Z2893,Z876⟩,⟨(R u71 Z1148 71),(R (R Z2246 u43 43) u60 60),Z3385,(R u71 Z1148 71)⟩,⟨(R u124 Z1414 124),Z2435,Z3866,(R u124 Z1414 124)⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z1722,Z2747,Z4108⟩,⟨(R u115 Z928 115),Z2028,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u115 Z928 115)⟩,⟨(R u121 Z1249 121),(R (R Z2299 u41 41) u61 61),Z3563,(R u121 Z1249 121)⟩,⟨Z1477,Z2484,(R u2 Z3911 2),Z1477⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1520,Z2579,Z4028⟩,⟨(R u70 Z679 70),(R (R Z1821 u4 4) u34 34),Z2790,Z4151⟩,⟨Z1035,(R (R (R (R Z2141 u10 10) u34 34) u41 41) u58 58),Z3204,Z1035⟩,⟨(R Z1321 u122 122),Z2358,Z3708,(R Z1321 u122 122)⟩⟩,⟨⟨Z454,(R u91 Z1571 91),(R (R u115 Z2644 115) u123 123),Z4052⟩,⟨Z758,Z1889,(R u63 Z2815 63),Z758⟩,⟨(R u70 Z1100 70),(R u107 Z2211 107),Z3310,(R u70 Z1100 70)⟩,⟨Z1389,Z2378,Z3778,Z1389⟩⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z1634,(R u115 Z2683 115),Z4090⟩,⟨Z884,(R u71 Z1988 71),Z2910,Z884⟩,⟨(R u71 Z1155 71),(R u124 (R u107 Z2252 107) 124),Z3427,(R u71 Z1155 71)⟩,⟨(R u124 Z1420 124),(R Z2458 u64 64),Z3877,(R u124 Z1420 124)⟩⟩,⟨⟨Z616,Z1730,Z2751,Z4115⟩,⟨(R u115 (R u91 Z939 91) 115),(R Z2060 u72 72),(R u124 (R Z3103 u123 123) 124),(R u115 (R u91 Z939 91) 115)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z2306,Z3569,(R u121 (R u91 Z1257 91) 121)⟩,⟨Z1481,(R u121 (R u115 Z2516 115) 121),(R u2 Z3921 2),Z1481⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1526,(R Z2588 u122 122),Z4035⟩,⟨(R u7 Z703 7),(R (R Z1825 u4 4) u34 34),Z2794,(R u7 Z703 7)⟩,⟨Z1043,Z2161,(R Z3209 u122 122),Z1043⟩,⟨(R u91 Z1356 91),Z2362,Z3715,(R u91 Z1356 91)⟩⟩,⟨⟨Z466,(R Z1609 u64 64),Z2659,Z4058⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),(R u115 Z2844 115),(R u65 Z821 65)⟩,⟨Z1110,(R (R u107 Z2220 107) u123 123),Z3322,Z1110⟩,⟨(R u91 Z1402 91),(R u63 Z2385 63),Z3801,(R u91 Z1402 91)⟩⟩,⟨⟨(R (R Z551 u4 4) u10 10),Z1639,(R u124 Z2688 124),Z4095⟩,⟨(R Z894 u66 66),(R u71 Z1997 71),(R u121 Z2941 121),(R Z894 u66 66)⟩,⟨Z1191,(R u124 Z2261 124),Z3437,Z1191⟩,⟨Z1431,Z2466,Z3881,Z1431⟩⟩,⟨⟨Z625,(R Z1742 u66 66),Z2755,Z4121⟩,⟨(R (R Z974 u4 4) u18 18),(R u121 Z2096 121),(R u121 Z3148 121),(R (R Z974 u4 4) u18 18)⟩,⟨(R (R (R Z1290 u10 10) u18 18) u25 25),Z2324,Z3593,(R (R (R Z1290 u10 10) u18 18) u25 25)⟩,⟨Z1494,(R u121 (R u115 Z2525 115) 121),(R u2 Z3931 2),Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1512,Z2541,Z4019⟩,⟨(R u70 Z667 70),(R u107 Z1774 107),Z2782,Z4138⟩,⟨Z988,(R u121 (R u107 Z2106 107) 121),(R (R (R Z3179 u58 58) u61 61) u64 64),Z988⟩,⟨(R (R (R Z1295 u10 10) u18 18) u58 58),Z2329,Z3652,(R (R (R Z1295 u10 10) u18 18) u58 58)⟩⟩,⟨⟨(R u65 Z402 65),Z1533,(R u115 Z2623 115),Z4041⟩,⟨(R u71 Z723 71),Z1839,Z2802,(R u71 Z723 71)⟩,⟨(R Z1054 u69 69),(R Z2169 u122 122),(R u124 Z3302 124),(R Z1054 u69 69)⟩,⟨(R (R u91 Z1371 91) u123 123),Z2368,Z3759,(R (R u91 Z1371 91) u123 123)⟩⟩,⟨⟨Z474,Z1619,(R u124 (R u115 Z2675 115) 124),Z4079⟩,⟨(R u65 Z837 65),(R u70 Z1944 70),(R Z2881 u64 64),(R u65 Z837 65)⟩,⟨(R u71 Z1142 71),Z2236,Z3337,(R u71 Z1142 71)⟩,⟨(R u124 (R u91 Z1408 91) 124),(R u107 Z2419 107),Z3830,(R u124 (R u91 Z1408 91) 124)⟩⟩,⟨⟨Z578,(R u65 Z1679 65),Z2733,Z4104⟩,⟨(R (R (R (R Z922 u3 3) u17 17) u27 27) u51 51),(R u71 Z2004 71),(R u124 Z3095 124),(R (R (R (R Z922 u3 3) u17 17) u27 27) u51 51)⟩,⟨(R Z1212 u72 72),(R u124 Z2269 124),Z3510,(R Z1212 u72 72)⟩,⟨Z1468,Z2479,(R u2 Z3903 2),Z1468⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1517,(R (R (R (R Z2565 u18 18) u34 34) u49 49) u58 58),Z4024⟩,⟨(R u70 Z674 70),(R u115 (R u107 Z1786 107) 115),Z2786,Z4145⟩,⟨Z1003,(R (R (R Z2138 u34 34) u41 41) u58 58),Z3192,Z1003⟩,⟨(R Z1318 u122 122),Z2341,Z3658,(R Z1318 u122 122)⟩⟩,⟨⟨Z417,(R u91 Z1561 91),(R u115 Z2639 115),Z4049⟩,⟨(R u71 Z730 71),Z1852,Z2806,(R u71 Z730 71)⟩,⟨(R u70 Z1095 70),(R u107 Z2205 107),(R u124 Z3307 124),(R u70 Z1095 70)⟩,⟨Z1375,Z2374,Z3763,Z1375⟩⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z1629,(R u115 Z2680 115),Z4085⟩,⟨Z878,(R u70 Z1950 70),Z2906,Z878⟩,⟨(R u71 Z1150 71),(R (R Z2247 u43 43) u60 60),Z3422,(R u71 Z1150 71)⟩,⟨(R u124 Z1416 124),Z2444,Z3874,(R u124 Z1416 124)⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z1724,Z2748,Z4109⟩,⟨(R u91 Z929 91),Z2045,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u91 Z929 91)⟩,⟨(R u121 Z1251 121),Z2303,Z3564,(R u121 Z1251 121)⟩,⟨Z1478,Z2485,(R u2 Z3913 2),Z1478⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),Z1522,Z2580,Z4030⟩,⟨Z682,(R (R Z1822 u4 4) u34 34),Z2791,Z4158⟩,⟨Z1037,(R (R (R (R Z2142 u10 10) u34 34) u41 41) u58 58),(R Z3205 u122 122),Z1037⟩,⟨(R u91 Z1351 91),Z2359,Z3710,(R u91 Z1351 91)⟩⟩,⟨⟨Z457,(R u91 Z1572 91),(R (R u115 Z2645 115) u123 123),Z4054⟩,⟨(R Z786 u72 72),Z1892,(R u115 Z2833 115),(R Z786 u72 72)⟩,⟨(R u70 Z1102 70),(R u107 Z2214 107),(R Z3314 u127 127),(R u70 Z1102 70)⟩,⟨Z1392,Z2379,Z3780,Z1392⟩⟩,⟨⟨Z533,Z1635,(R u124 Z2684 124),Z4091⟩,⟨Z886,(R u71 Z1991 71),Z2911,Z886⟩,⟨(R u71 Z1156 71),(R u124 (R u107 Z2255 107) 124),Z3433,(R u71 Z1156 71)⟩,⟨(R u124 Z1421 124),(R Z2460 u64 64),Z3878,(R u124 Z1421 124)⟩⟩,⟨⟨Z618,Z1731,Z2752,Z4116⟩,⟨(R u115 (R u91 Z942 91) 115),(R Z2061 u72 72),(R u121 Z3136 121),(R u115 (R u91 Z942 91) 115)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z2309,Z3570,(R u121 (R u91 Z1258 91) 121)⟩,⟨Z1482,(R u121 Z2519 121),(R u2 Z3923 2),Z1482⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1528,(R Z2589 u122 122),Z4036⟩,⟨(R u71 Z714 71),Z1828,Z2796,(R u71 Z714 71)⟩,⟨Z1045,(R Z2164 u122 122),(R Z3210 u122 122),Z1045⟩,⟨(R u91 Z1360 91),Z2363,Z3725,(R u91 Z1360 91)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1610 u64 64),Z2660,Z4059⟩,⟨(R u65 Z824 65),(R Z1902 u69 69),(R u115 Z2845 115),(R u65 Z824 65)⟩,⟨(R u7 Z1116 7),(R (R u107 Z2221 107) u123 123),Z3324,(R u7 Z1116 7)⟩,⟨(R u91 Z1403 91),(R u107 Z2409 107),Z3826,(R u91 Z1403 91)⟩⟩,⟨⟨(R (R Z553 u4 4) u10 10),(R u65 Z1670 65),(R u124 Z2690 124),Z4097⟩,⟨(R Z895 u66 66),(R u71 Z1999 71),(R u121 Z2942 121),(R Z895 u66 66)⟩,⟨Z1198,(R u124 Z2263 124),Z3439,Z1198⟩,⟨(R (R Z1450 u25 25) u61 61),Z2467,Z3882,(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R Z627 u69 69),(R Z1743 u66 66),Z2758,Z4132⟩,⟨(R (R Z975 u4 4) u18 18),(R u121 Z2098 121),(R u121 Z3149 121),(R (R Z975 u4 4) u18 18)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2325,Z3615,(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨Z1508,(R u121 (R u115 Z2528 115) 121),(R u2 Z3935 2),Z1508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1834136 ok1834136)
