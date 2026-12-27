import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 59930565173291) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3440955) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (lf 114912858317001)) (node (node (lf 1433745) (lf 7449960551) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 3424615) (lf 128104447402149) (lf 128104447402149)) (node (lf 4228309023) (lf 136354743648356) (lf 4228309023) (lf 4228309023)) (lf 14564368537)) (node (node (lf 47830836387863) (lf 1007723) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 14228168788) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 6376054815)) (node (node (lf 4093878299) (lf 3326223) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930775) (lf 13422362641) (lf 34638441930775) (lf 34638441930775)) (lf 1663051) (lf 13208337187768711561254))) (node (node (node (lf 73733) (lf 130857723322570) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3227975) (lf 99517413531813) (lf 99517413531813)) (node (lf 103366643761306) (lf 126456320278586) (lf 103366643761306) (lf 103366643761306)) (lf 5839151123)) (node (node (lf 1450129) (lf 1080995317913796782) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 3482023) (lf 58827831877675) (lf 58827831877675)) (lf 35738356162593) (lf 104576584825608357357895706)) (node (node (lf 6715326495144419672198) (lf 16980345020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 16912523388) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 14832836817)) (node (node (lf 14832345237) (lf 3244315) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 16643981329) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 66528037642343))) (node (node (node (lf 1630343) (lf 68727060930605) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 3342673) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557187765) (lf 117661166649416) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253)) (node (node (lf 84672462880915) (lf 1085498367919587536) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 3219847) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 51133398294557)) (node (node (lf 101715094446217) (lf 8389533761) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 13422362631) (lf 3691421747) (lf 3691421747)) (lf 8486430125394151096454) (lf 6913024035)) (node (node (lf 10671579287) (lf 3408169) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 131951596797976) (lf 66524279119913) (lf 66524279119913)) (lf 15906480331) (lf 108807751488355205487820872))) (node (node (node (lf 9887797121271134814212) (lf 132507057823917) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 3473755) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7084401006900703232156) (lf 119861129461846) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12617996332616565440534)) (node (node (lf 117108525670547) (lf 1892567) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 1187973) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 3383707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638464533) (lf 16643981319) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035271) (lf 130307766132933)) (node (node (lf 10805813401) (lf 3375413) (lf 10805813401) (lf 10805813401)) (node (lf 136901614297241) (lf 138549740404776) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 128108474212521)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076604459) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550665770) (lf 125356540198966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16174948559)) (node (node (lf 1695879) (lf 7449960495) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 3309929) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (lf 16711885001)) (node (node (lf 47832447049751) (lf 8255266875) (lf 47832447049751) (lf 47832447049751)) (node (lf 91277957943850287122169894) (lf 14630821978) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840344261) (lf 14967070879)) (node (node (lf 6241394717) (lf 3227925) (lf 6241394717) (lf 6241394717)) (node (lf 34638307581975) (lf 14362001425) (lf 34638307581975) (lf 34638307581975)) (lf 12175256455500821782594) (lf 131407277777063))) (node (node (node (lf 1122437) (lf 130857655943338) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3457353) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026797) (lf 138550948364346) (lf 35738222026797) (lf 35738222026797)) (lf 51132995625029)) (node (node (lf 1812111379) (lf 7584211025) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 3473779) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 909375) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 56630687948871) (lf 122060556402896)) (node (node (lf 2214846491) (lf 3244321) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813337) (lf 92369177608216) (lf 31339772813337) (lf 31339772813337)) (lf 5167996997) (lf 66527500754985))) (node (node (node (lf 79791760533807327459983364) (lf 110016824881924623630434348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 3473749) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665325) (lf 128656283091016) (lf 103916399665325) (lf 103916399665325)) (lf 118761551593620)) (node (node (lf 46731190509587) (lf 1085498367650955440) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 3441021) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3195139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 14362001415) (lf 3959873587) (lf 3959873587)) (lf 1646665) (lf 57731139264549)) (node (node (lf 14966579351) (lf 3522857) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (lf 14832738501) (lf 128108608659625))) (node (node (node (lf 1679493) (lf 139104127590573) (lf 1679493) (lf 1679493)) (node (lf 57727112241189) (lf 3277151) (lf 57727112241189) (lf 57727112241189)) (node (lf 9298010295745849426076) (lf 131955757547606) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564384981)) (node (node (lf 117110136316053) (lf 2039929) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 11275378728) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 16980353229)) (node (node (lf 120407060603027) (lf 3326217) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 10200743953) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107132035269) (lf 129757943210180)) (node (node (lf 1335331) (lf 3506485) (lf 1335331) (lf 1335331)) (node (lf 101716973658265) (lf 109963242962996) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 136904835670185)))) (node (node (node (node (lf 1204359) (lf 109411845445267746617638954) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3440961) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124557991190806554) (lf 136351656640566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16174948553)) (node (node (lf 927837191354318982) (lf 132507192090855) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015911309471) (lf 138554169589866) (lf 105015911309471) (lf 105015911309471)) (lf 9150562459341049888920)) (node (node (lf 87421443301523) (lf 8389501021) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3227927) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 15301640209) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509478091) (lf 131407143297191))) (node (node (node (lf 1105927) (lf 68726792478821) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 3195211) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 33539064504349) (lf 119859653066816) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771588)) (node (node (lf 3422740499) (lf 132507192107185) (lf 3422740499) (lf 3422740499)) (node (lf 102815948431523) (lf 3375481) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 10330428900450345598996) (lf 1024121) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 12080021511) (lf 106114751766697) (lf 106114751766697)) (lf 118210990497987) (lf 122060287901856)) (node (node (lf 6375596059) (lf 3195173) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023607) (lf 105563317338136) (lf 66524816023607) (lf 66524816023607)) (lf 6241787981) (lf 62129454227497))) (node (node (node (lf 7379382255801213173892) (lf 132507057873069) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 3408215) (lf 127005875314855) (lf 127005875314855)) (node (lf 139100906021021) (lf 117661971955796) (lf 139100906021021) (lf 139100906021021)) (lf 52232641470535)) (node (node (lf 46732801155093) (lf 1007667) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 3383707) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 14832853205)) (node (node (lf 7969822190145161560200) (lf 3293443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 15301640199) (lf 3959840787) (lf 3959840787)) (lf 12101424440460528091144) (lf 59930430971941)) (node (node (lf 35736342749209) (lf 3260715) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974313) (lf 116559507521576) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 136904835915977))) (node (node (node (lf 918828892453732484) (lf 9298240007368015970476) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112224777) (lf 3375461) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592315) (lf 126458467762266) (lf 4362592315) (lf 4362592315)) (lf 14564384969)) (node (node (lf 7822230218758660702340) (lf 16712016057) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8707709976289488486564) (lf 12214902838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 120409073901723) (lf 3260685) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 12080021521) (lf 101716973625493) (lf 101716973625493)) (lf 128107668971721) (lf 129757741613220)) (node (node (lf 2886000675) (lf 3424567) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184553) (lf 125356405981236) (lf 136902151184553) (lf 136902151184553)) (lf 14966972619) (lf 9150634525732254580904)))) (node (node (node (node (lf 1597587) (lf 131407546245323) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3195205) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (lf 5704933443)) (node (node (lf 401425) (lf 132507192058031) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3342701) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 860289795624386718) (lf 52232909905995)) (node (node (lf 118208171548823) (lf 14020088513050138345532) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 16107217008) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 14967087265)) (node (node (lf 10805813397) (lf 3424537) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 15704342545) (lf 105015642742935) (lf 105015642742935)) (lf 120410416439491) (lf 62129454243941))) (node (node (node (lf 581639) (lf 68726792478765) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 3359055) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311925) (lf 131954281152576) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545656852)) (node (node (lf 82814444134824463330082835) (lf 132507057856721) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 3473785) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 88520954929301) (lf 991297) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 12482723847) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 10805829787) (lf 3211559) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 119856968712216) (lf 35737953542185) (lf 35737953542185)) (lf 7315628109) (lf 66528037642313))) (node (node (node (lf 630801) (lf 139104127639757) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3539287) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139101174472877) (lf 128657088397396) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358086)) (node (node (lf 86321931657363) (lf 1666398938913718322) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 1105925) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 15704342535) (lf 31339638579237) (lf 31339638579237)) (lf 12101532530700077006856) (lf 13134568226422340206628)) (node (node (lf 106113677910169) (lf 3211569) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719513) (lf 126455112319016) (lf 106115288719513) (lf 106115288719513)) (lf 5302214727) (lf 132506789388489))) (node (node (node (lf 385055) (lf 62129856929895) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3506533) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228341815) (lf 138553095848026) (lf 4228341815) (lf 4228341815)) (lf 119311441666201)) (node (node (lf 17044108140563) (lf 1024123) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228259887) (lf 12885991488) (lf 4228259887) (lf 4228259887)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 981886983952629915) (lf 3211535) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167217803412) (lf 12482723857) (lf 101167217803412) (lf 101167217803412)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 11208532131) (lf 3178809) (lf 11208532131) (lf 11208532131)) (node (lf 9150449853405433594024) (lf 136351522422836) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040845519) (lf 61030211084387))))) (node (node (node (node (node (lf 286739) (lf 59930564976683) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3506491) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (lf 14027448525)) (node (node (lf 1695889) (lf 61030076833871) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (node (lf 96111964126363120197550110) (lf 138553766936676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136903762026697)) (node (node (lf 47832447000599) (lf 1007707) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 14362001413) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 6241361947) (lf 3490067) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 13422960712) (lf 31339772698647) (lf 31339772698647)) (lf 58829979623499) (lf 13208364209916567142438))) (node (node (node (lf 172037) (lf 130857723322538) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3342663) (lf 125905692598437) (lf 125905692598437)) (node (lf 104466155389082) (lf 128655343566906) (lf 104466155389082) (lf 104466155389082)) (lf 6107586627)) (node (node (lf 1712273) (lf 1080995317645164718) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 3359091) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 104576584816600607743361050)) (node (node (lf 7895918115861830975622) (lf 139104060407996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 1187847) (lf 26941189365801) (lf 26941189365801)) (lf 56630687899719) (lf 14832836769)) (node (node (lf 14832607389) (lf 3277083) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 16644186232) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 62129454243913))) (node (node (node (lf 1122313) (lf 68726792429645) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 3375445) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187757) (lf 119860189937736) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076)) (node (node (lf 1220629) (lf 1085498367919587504) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 3375485) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869298094524989600) (lf 68725718605901)) (node (node (lf 119309428007061) (lf 8121098305) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 13422878792) (lf 3959857203) (lf 3959857203)) (lf 8486466154191170060422) (lf 7181459523)) (node (node (lf 12819095707) (lf 3424553) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 136349643374616) (lf 66524279119897) (lf 66524279119897)) (lf 14027432133) (lf 132506789404901))) (node (node (node (lf 1286289) (lf 139104396091597) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401697964) (lf 125358687682646) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14967054551)) (node (node (lf 117110136283283) (lf 1892535) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 10200743941) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 14832804045)) (node (node (lf 102815008792731) (lf 3178761) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 16644104312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 12953329821) (lf 3391797) (lf 12953329821) (lf 12953329821)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 136905372803273)))) (node (node (node (node (lf 1204357) (lf 58830516477995) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3244351) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14027432137)) (node (node (lf 1433759) (lf 7449927759) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 3359083) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691372719) (lf 138553901154406) (lf 106115691372719) (lf 106115691372719)) (lf 14564270233)) (node (node (lf 84022336846697872777953286) (lf 8255135803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 14967038159)) (node (node (lf 4093878293) (lf 3277077) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 14362484822) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12175328513094859710530) (lf 15638257863))) (node (node (node (lf 1220741) (lf 1941613) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3490121) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026781) (lf 109964048269376) (lf 35738222026781) (lf 35738222026781)) (lf 51132995624981)) (node (node (lf 3422724115) (lf 111225344864161882050265136) (lf 3422724115) (lf 3422724115)) (node (lf 96218878664867) (lf 3506547) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 1253401) (lf 778303) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 98530627489893313900199942) (lf 999920078052524192)) (node (node (lf 2214846487) (lf 3277089) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136309) (lf 98966247473176) (lf 66524279136309) (lf 66524279136309)) (lf 6241755211) (lf 57731273269289))) (node (node (node (lf 79791760605864921497911300) (lf 132507057873125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 3490133) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399665309) (lf 131954818023496) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172)) (node (node (lf 46732801122323) (lf 1085497268139327664) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3473789) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 12839352759550854397980)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405347) (lf 14362402902) (lf 3691405347) (lf 3691405347)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 14966841503) (lf 3162411) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 102265856147496) (lf 66524279021593) (lf 66524279021593)) (lf 15906480325) (lf 136905372803303))) (node (node (node (lf 1417373) (lf 9298240007368016167116) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 3318163) (lf 31338833174537) (lf 31338833174537)) (node (lf 9298023808193998979228) (lf 136353804124246) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 119311441764553)) (node (node (lf 117110136348821) (lf 8121032761) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 12080021509) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 16980353181)) (node (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 10201735192) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455598217) (lf 129757943210148)) (node (node (lf 2617548835) (lf 3522869) (lf 2617548835) (lf 2617548835)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 9150666052579048063176)))) (node (node (node (node (lf 1335431) (lf 109412288176133265261412394) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3547567) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072)) (node (node (lf 1187857) (lf 132507192090831) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 3539307) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 864796144299327662) (lf 136355548954736) (lf 864796144299327662) (lf 864796144299327662)) (lf 1794139)) (node (node (lf 100615582834835) (lf 8389500989) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 15704342533) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 1004422578034032798)) (node (node (lf 10537361557) (lf 3277079) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 15302008932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120410282221763) (lf 15503777959))) (node (node (node (lf 73735) (lf 59930565189709) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3244363) (lf 1368103) (lf 1368103)) (node (lf 68723570860085) (lf 125357211287616) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771540)) (node (node (lf 5570224147) (lf 132507192074449) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 3408249) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 122060556427418)) (node (node (lf 10330428896601853558792) (lf 1024113) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 12080701492) (lf 132503030833321) (lf 132503030833321)) (lf 127007083520195) (lf 120960776274080)) (node (node (lf 4228112407) (lf 3227941) (lf 4228112407) (lf 4228112407)) (node (lf 31339772715033) (lf 109961363914776) (lf 31339772715033) (lf 31339772715033)) (lf 7315529805) (lf 66527500738633))) (node (node (node (lf 7379454313395251101828) (lf 139104127639781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 3424599) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138605) (lf 119860995244116) (lf 106115557138605) (lf 106115557138605)) (lf 52232641470487)) (node (node (lf 46732801187861) (lf 811091) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 3408255) (lf 4094042157) (lf 4094042157)) (lf 6644359235) (lf 14832853197)) (node (node (lf 1269787) (lf 3326211) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 15301927012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 99135754491495030974873608) (lf 57731139018789)) (node (node (lf 35736342732825) (lf 3309867) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974297) (lf 117659019165736) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 136904835915945))) (node (node (node (lf 253969) (lf 9298226494919463764140) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 3391845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4362592311) (lf 128657491050586) (lf 4362592311) (lf 4362592311)) (lf 16711885015)) (node (node (lf 7822230220957683957892) (lf 16711884985) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 12482723845) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 1826911)) (node (node (lf 120409073868947) (lf 3293453) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 12080783412) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035209) (lf 1892455)) (node (node (lf 3422871587) (lf 3473719) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184537) (lf 126455917625396) (lf 136902151184537) (lf 136902151184537)) (lf 16040714443) (lf 9150666052579047833768)))) (node (node (node (node (lf 1597603) (lf 131407546245291) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3227973) (lf 99517413499043) (lf 99517413499043)) (node (lf 104466222637226) (lf 117660227125306) (lf 104466222637226) (lf 104466222637226)) (lf 5704933395)) (node (node (lf 663569) (lf 131407411994831) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3211631) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 52232909905947)) (node (node (lf 118209782161559) (lf 139104127525053) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 16643981317) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 14967054545)) (node (node (lf 12684894365) (lf 3490073) (lf 12684894365) (lf 12684894365)) (node (lf 12819292327) (lf 15704662122) (lf 12819292327) (lf 12819292327)) (lf 129206509461699) (lf 66527500755045))) (node (node (node (lf 1122439) (lf 68727060930661) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 3178833) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570810925) (lf 136352327729216) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237829)) (node (node (lf 10134659219) (lf 132507057856689) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 3506553) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 1810525)) (node (node (lf 101715094462613) (lf 925761) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 12483354682) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 10805829783) (lf 3227943) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 125354526933016) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139) (lf 66528037642281))) (node (node (node (lf 630789) (lf 139104127639725) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 3359067) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139101174472861) (lf 131955623329876) (lf 139101174472861) (lf 139101174472861)) (lf 1540282755446358038)) (node (node (lf 99516071190675) (lf 2040039) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 1089543) (lf 7315365933) (lf 7315365933)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 15704580202) (lf 31339638579221) (lf 31339638579221)) (lf 114912455614661) (lf 13134550210374361710628)) (node (node (lf 10805829785) (lf 3244337) (lf 10805829785) (lf 10805829785)) (node (lf 136902151184567) (lf 128654135607336) (lf 136902151184567) (lf 136902151184567)) (lf 6375989323) (lf 132506789388457))) (node (node (node (lf 647199) (lf 7584211051) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3539301) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228341807) (lf 126459138850916) (lf 4228341807) (lf 4228341807)) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 8389615723) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 13422362629) (lf 7449485359) (lf 7449485359)) (lf 112713432342723) (lf 6376087631)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 12483436602) (lf 103366241058964) (lf 103366241058964)) (lf 8560262138234951729288) (lf 13208364209916567371846)) (node (node (lf 11476967587) (lf 3211577) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594008) (lf 138550545711156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8781650092566125297862) (lf 61030211084363))))) (node (node (node (node (node (lf 548883) (lf 61030076801099) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3522875) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115755) (lf 117659958689846) (lf 34638576115755) (lf 34638576115755)) (lf 14027448521)) (node (node (lf 1302663) (lf 61030076833839) (lf 1302663) (lf 1302663)) (node (lf 128104447402121) (lf 3506535) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405495) (lf 128658296356966) (lf 106115691405495) (lf 106115691405495)) (lf 119311307448473)) (node (node (lf 30238650327059) (lf 1007675) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468967) (lf 14362386518) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 14967070935)) (node (node (lf 2214830101) (lf 3178773) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680279) (lf 14227767313) (lf 34638307680279) (lf 34638307680279)) (lf 58829979639883) (lf 13208364209366475784230))) (node (node (node (lf 303109) (lf 1071986469458493610) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3375433) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 131953878499386) (lf 1548349) (lf 1548349)) (lf 6107586579)) (node (node (lf 1204243) (lf 1076488969238724782) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3391859) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 104576584825607806998102042)) (node (node (lf 7896026202252887867526) (lf 139104060407996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494649641645491191824) (lf 1105937) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630151012419) (lf 14832771233)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 16912449553) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398221003) (lf 62129454243881))) (node (node (node (lf 40134926082057) (lf 68726792429613) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 3391829) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187741) (lf 125357748158536) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740)) (node (node (lf 29138736029715) (lf 8892402629997261095088) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 3391869) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 68725718605853)) (node (node (lf 101715631349897) (lf 3162371) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187619) (lf 14227767303) (lf 3557187619) (lf 3557187619)) (lf 8486466157489772093574) (lf 7181459491)) (node (node (lf 14966579355) (lf 3457321) (lf 14966579355) (lf 14966579355)) (node (lf 35737953443865) (lf 138548666662936) (lf 35737953443865) (lf 35737953443865)) (lf 14832771277) (lf 136904835916005))) (node (node (node (lf 1417361) (lf 139104396091565) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 3277149) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298023808194401697948) (lf 126458199326806) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14564384919)) (node (node (lf 99516339658901) (lf 1761463) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 10201636888) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 16980353237)) (node (node (lf 120407194837147) (lf 3211529) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 16912449543) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128106595147913) (lf 128108474179749)) (node (node (lf 12953329817) (lf 3424565) (lf 12953329817) (lf 12953329817)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (lf 100949364644900102929465414) (lf 136905372803241)))) (node (node (node (node (lf 1335429) (lf 109412288176133265261609034) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550600218) (lf 128655075131446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132505178579145)) (node (node (lf 1695903) (lf 7449927727) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3391851) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691372703) (lf 131957099724906) (lf 106115691372703) (lf 106115691372703)) (lf 16711884953)) (node (node (lf 84023517438318590189256710) (lf 2072701) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 14967038111)) (node (node (lf 6241361941) (lf 3162391) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 14630469649) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 113813212455107) (lf 15638257831))) (node (node (node (lf 1351813) (lf 62129722712165) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3539273) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (lf 46734814781461)) (node (node (lf 5570207763) (lf 132507192107241) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 3539315) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 13745439023113) (lf 7449862207) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 11274616839) (lf 132503030849705) (lf 132503030849705)) (lf 98531217785703672605851654) (lf 122060556402848)) (node (node (lf 6375612447) (lf 3391779) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 100065759117336) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 66528037642341))) (node (node (node (lf 110512261243017) (lf 139104396091627) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 3539285) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 136352864600136) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740)) (node (node (lf 29139004497941) (lf 1007715) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 3506557) (lf 4094009387) (lf 4094009387)) (lf 6644342851) (lf 12839492372788972978204)) (node (node (lf 7969822186296669536392) (lf 3227907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405331) (lf 14630469639) (lf 3691405331) (lf 3691405331)) (lf 57729259970569) (lf 59930162520101)) (node (node (lf 8191210140627843104918) (lf 3195179) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94300641436780481776779288) (lf 105564391079976) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906611405) (lf 132506789404873))) (node (node (node (lf 1679517) (lf 9298240007368016167084) (lf 1679517) (lf 1679517)) (node (lf 57727112241161) (lf 3342687) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (lf 136903762043093)) (node (node (lf 6641530511650192507012) (lf 206716307046456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 12080685108) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3195149) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 11274616849) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 3359031) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280857) (lf 117659824472116) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597575) (lf 109412288167125515646877738) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3457347) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 105565599039546) (lf 105016045559963) (lf 105016045559963)) (lf 5839167571)) (node (node (lf 139273) (lf 132507192090799) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3178861) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 864796144299327646) (lf 138554572243056) (lf 864796144299327646) (lf 864796144299327646)) (lf 51133398278219)) (node (node (lf 118207768879251) (lf 8389369917) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 15704563818) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 14967087321)) (node (node (lf 12684861595) (lf 3375385) (lf 12684861595) (lf 12684861595)) (node (lf 12819308727) (lf 15435874321) (lf 12819308727) (lf 12819308727)) (lf 129206375243971) (lf 1071984270166769830))) (node (node (node (lf 188423) (lf 59930565189677) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 3293515) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860077) (lf 126456722931776) (lf 68723570860077) (lf 68723570860077)) (lf 1531270608053633044)) (node (node (lf 3422773267) (lf 132507192074417) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 3424633) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 10330428900450345598984) (lf 1024065) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 12214255623) (lf 132504104607917) (lf 132504104607917)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 6375596055) (lf 3309861) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136297) (lf 116558433779736) (lf 66524279136297) (lf 66524279136297)) (lf 6241755205) (lf 66527500738601))) (node (node (node (lf 237585) (lf 130307900350669) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 3473751) (lf 127005338427555) (lf 127005338427555)) (node (lf 106115557138589) (lf 125358553464916) (lf 106115557138589) (lf 106115557138589)) (lf 47834326425623)) (node (node (lf 83417800140907063963435012) (lf 811059) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 3441023) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 16980353243)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 15435874311) (lf 1482805) (lf 1482805)) (lf 12101532526851584983048) (lf 59930162274341)) (node (node (lf 10625612834976808796176) (lf 3457327) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 136901614297269) (lf 119858042454056) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 128108608430249))) (node (node (node (lf 385041) (lf 9298240007367613317292) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582308) (lf 3424613) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (lf 14564384921)) (node (node (lf 7822230220957885309060) (lf 136904835801273) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719403) (lf 12483338298) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 52232909938767)) (node (node (lf 837756402579759250) (lf 3326221) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524836) (lf 12214255633) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769540) (lf 61029942616103)) (node (node (lf 6644129827) (lf 3506487) (lf 6644129827) (lf 6644129827)) (node (lf 136901614182553) (lf 128654940913716) (lf 136901614182553) (lf 136901614182553)) (lf 14966972615) (lf 9150666052578913616040)))) (node (node (node (node (lf 873787397950718084) (lf 130307900137643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3342661) (lf 125905692565667) (lf 125905692565667)) (node (lf 104466222637210) (lf 119859250413626) (lf 104466222637210) (lf 104466222637210)) (lf 6107619411)) (node (node (lf 1187977) (lf 131407411994799) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3285391) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 104576584825608357357961290)) (node (node (lf 100615985488019) (lf 16980476124) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 16644087928) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 14967054497)) (node (node (lf 14832378013) (lf 3522841) (lf 14832378013) (lf 14832378013)) (node (lf 12819292311) (lf 16107044881) (lf 12819292311) (lf 12819292311)) (lf 129207314800843) (lf 57731273498697))) (node (node (node (lf 1237127) (lf 62129722662989) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 3211601) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810909) (lf 138551351017536) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237781)) (node (node (lf 10403094675) (lf 132507057660081) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 3539321) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 51133398294605)) (node (node (lf 88520954929289) (lf 8389599345) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497287824) (lf 12885426183) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 12819112095) (lf 3309863) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023605) (lf 126454038577176) (lf 66524816023605) (lf 66524816023605)) (lf 13758980293) (lf 62129453998121))) (node (node (node (lf 368669) (lf 139104396091621) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 3391835) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100905971885) (lf 136353669906516) (lf 139100905971885) (lf 139100905971885)) (lf 1540278906820018198)) (node (node (lf 117108257235091) (lf 2040023) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 1187845) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 16107044871) (lf 33538661834773) (lf 33538661834773)) (lf 119310502125765) (lf 13134568224772871192612)) (node (node (lf 12953329823) (lf 3309873) (lf 12953329823) (lf 12953329823)) (node (lf 101717107875993) (lf 131952670539816) (lf 101717107875993) (lf 101717107875993)) (lf 7449731147) (lf 136904835899593))) (node (node (node (lf 9961593105864873607174) (lf 7584211047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3359079) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4228341791) (lf 128658162139236) (lf 4228341791) (lf 4228341791)) (lf 14564368585)) (node (node (lf 47830433718291) (lf 8389615707) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 117111478853827) (lf 6376087583)) (node (node (lf 2214830107) (lf 3260687) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 12885426193) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 13208364209916567371814)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 9150418326558640242840) (lf 102266795671606) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1712209) (lf 61030211084331))))) (node (node (node (node (node (lf 548899) (lf 61030076801067) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3178813) (lf 55528894275619) (lf 55528894275619)) (node (lf 32439015923739) (lf 119858981978166) (lf 32439015923739) (lf 32439015923739)) (lf 132505178595529)) (node (node (lf 1433735) (lf 7449960527) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 3539303) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691405487) (lf 131956831289446) (lf 106115691405487) (lf 106115691405487)) (lf 136903762026649)) (node (node (lf 47832446984211) (lf 8255266907) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 14630469637) (lf 7449600047) (lf 7449600047)) (lf 117111747322053) (lf 14967070927)) (node (node (lf 4093911069) (lf 3195157) (lf 4093911069) (lf 4093911069)) (node (lf 30239992635415) (lf 14228267092) (lf 30239992635415) (lf 30239992635415)) (lf 58829979607107) (lf 16040927463))) (node (node (node (lf 565253) (lf 129758144315562) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3408201) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026805) (lf 136351925076026) (lf 35738222026805) (lf 35738222026805)) (lf 1744981)) (node (node (lf 1543675923) (lf 1974385) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3424627) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 909407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 1187975) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 14564335777)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 16912621692) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 66527500755017))) (node (node (node (lf 79790579942186610048679940) (lf 110016382146554406048989228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3424597) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472891) (lf 126457259802696) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315028)) (node (node (lf 46730922074131) (lf 1085498367919390896) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3416479) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 14228185172) (lf 3557187603) (lf 3557187603)) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 12819095703) (lf 3506473) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023593) (lf 98967321215016) (lf 66524816023593) (lf 66524816023593)) (lf 15906513101) (lf 128108608659657))) (node (node (node (lf 1679505) (lf 139104127590605) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 3342685) (lf 22542605918217) (lf 22542605918217)) (node (lf 9298023808194401632412) (lf 128657222615126) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962077846)) (node (node (lf 117108525703317) (lf 136354878636214) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 11274616837) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 14832803997)) (node (node (lf 102814874558611) (lf 3227913) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 16912539772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 7084274890716363292816) (lf 3473717) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184565) (lf 105565196386356) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 132506789159081)))) (node (node (node (node (lf 1597573) (lf 109412288176133265261609002) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3350935) (lf 55528894341157) (lf 55528894341157)) (node (lf 94905178115550791936065562) (lf 131953610063926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16174948557)) (node (node (lf 1695919) (lf 110620845065368920025317422) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 3441003) (lf 128104984289417) (lf 128104984289417)) (node (lf 105015911309487) (lf 136355146301546) (lf 105015911309487) (lf 105015911309487)) (lf 136903761928345)) (node (node (lf 84023517546408279781031942) (lf 8389615725) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3211543) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 14630920282) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416455883) (lf 128108608413863))) (node (node (node (lf 1613957) (lf 68727060930667) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3162443) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504365) (lf 117660629778496) (lf 33539064504365) (lf 33539064504365)) (lf 51132995510293)) (node (node (lf 1812127763) (lf 132507192107217) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 122060556427466)) (node (node (lf 10330320810210796666888) (lf 1720442135247568958) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607919) (lf 11275395112) (lf 132504104607919) (lf 132504104607919)) (lf 113812943986883) (lf 122060556337312)) (node (node (lf 2080595991) (lf 3178789) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 102264782405656) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 62129454227529))) (node (node (node (lf 6198790635083801870468) (lf 132507057873101) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 3359063) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100906021037) (lf 138551887888456) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 46731190542357) (lf 1007699) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 3359103) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 12839492372788570325020)) (node (node (lf 7969822190145161576584) (lf 3260675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 14630838362) (lf 3959840803) (lf 3959840803)) (lf 12101532530700077023300) (lf 55531981545509)) (node (node (lf 1318945) (lf 3244331) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 109962437656616) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 132506789404841))) (node (node (node (lf 1679533) (lf 8855504637150434525356) (lf 1679533) (lf 1679533)) (node (lf 31338833158153) (lf 3514795) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356244535) (lf 125358956118106) (lf 35738356244535) (lf 35738356244535)) (lf 119311441764505)) (node (node (lf 7822122132367603810436) (lf 16712016089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 12214255621) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3244301) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 11275477032) (lf 103916265447573) (lf 103916265447573)) (lf 128106595131529) (lf 127558718357668)) (node (node (lf 6644080675) (lf 3408183) (lf 6644080675) (lf 6644080675)) (node (lf 106115288604825) (lf 119858847760436) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023) (lf 8855486620552901755048)))) (node (node (node (node (lf 1335443) (lf 109412288176132714901618730) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3490115) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (lf 6107603027)) (node (node (lf 270353) (lf 132507192058063) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3309933) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 864796144030826654) (lf 138555109113976) (lf 864796144030826654) (lf 864796144030826654)) (lf 51133398278171)) (node (node (lf 100615985504407) (lf 68726792364093) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 16107044869) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 14967087313)) (node (node (lf 14832345243) (lf 3408153) (lf 14832345243) (lf 14832345243)) (node (lf 12416639127) (lf 15436226662) (lf 12416639127) (lf 12416639127)) (lf 129207314784459) (lf 1908841))) (node (node (node (lf 319495) (lf 68726792478797) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3342667) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570860061) (lf 128655746220096) (lf 68723570860061) (lf 68723570860061)) (lf 12544200348022960848916)) (node (node (lf 5570256915) (lf 132507191877809) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 120960977551514)) (node (node (lf 10330428900450345582600) (lf 991345) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 12214919222) (lf 132504104607913) (lf 132504104607913)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 6375858207) (lf 3162407) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (lf 7315497029) (lf 57731139051561))) (node (node (node (lf 368657) (lf 130307900350637) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 3490135) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472885) (lf 126458065109076) (lf 139101174472885) (lf 139101174472885)) (lf 52232641372183)) (node (node (lf 83418980732527781374738436) (lf 679987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 3473791) (lf 4094009381) (lf 4094009381)) (lf 97322144410151951708749891) (lf 14832853149)) (node (node (lf 32437539397651) (lf 3416479) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286643) (lf 15436144742) (lf 33538930286643) (lf 33538930286643)) (lf 12101532530700077023240) (lf 13134568226422340206660)) (node (node (lf 10805829789) (lf 3178801) (lf 10805829789) (lf 10805829789)) (node (lf 106115288719529) (lf 125355600674856) (lf 106115288719529) (lf 106115288719529)) (lf 6376005711) (lf 136905372803301))) (node (node (node (lf 647185) (lf 1957999) (lf 647185) (lf 647185)) (node (lf 89464347790445215167578120) (lf 3457381) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 34638576148511) (lf 136354072559706) (lf 34638576148511) (lf 34638576148511)) (lf 136903762043081)) (node (node (lf 1237015) (lf 136904768684216) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 12885426181) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 6376087639)) (node (node (lf 981871590655615122) (lf 3162383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524820) (lf 12215001142) (lf 103366442524820) (lf 103366442524820)) (lf 7969930299079227113608) (lf 61029808365607)) (node (node (lf 87650737709102135901454371) (lf 3522871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7084382990303170461848) (lf 131953475846196) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714439) (lf 1925227)))) (node (node (node (node (lf 1089541) (lf 131407411765419) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3211591) (lf 125906229436579) (lf 125906229436579)) (node (lf 855787295844155546) (lf 125356808634426) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151171)) (node (node (lf 1319057) (lf 1080995317913796814) (lf 1319057) (lf 1319057)) (node (lf 58827026571307) (lf 3408241) (lf 58827026571307) (lf 58827026571307)) (lf 35738356260897) (lf 104576584825608357357961242)) (node (node (lf 118209782210711) (lf 16980476092) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 16912449541) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834058006599) (lf 14966988961)) (node (node (lf 12684861589) (lf 3162395) (lf 12684861589) (lf 12684861589)) (node (lf 12282290327) (lf 16107315312) (lf 12282290327) (lf 12282290327)) (lf 129207314768067) (lf 57731273498665))) (node (node (node (lf 1368199) (lf 62129722662957) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 3244369) (lf 56628540137507) (lf 56628540137507)) (node (lf 95509714830349899919622172) (lf 116561655005256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 119311307415701)) (node (node (lf 10403111059) (lf 132506789224625) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 68725718605909)) (node (node (lf 101715631349909) (lf 8389599297) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 12886007872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7896134315035445444742) (lf 6913024067)) (node (node (lf 14966595743) (lf 3375401) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 128653061865496) (lf 31339638497305) (lf 31339638497305)) (lf 14832738507) (lf 66527500509225))) (node (node (node (lf 630829) (lf 132507057823949) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 3440987) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139100905971869) (lf 138552693194836) (lf 139100905971869) (lf 139100905971869)) (lf 1540282755446259734)) (node (node (lf 99516339626131) (lf 2039991) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 1089553) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 16107233392) (lf 29140480991253) (lf 29140480991253)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 106113677893785) (lf 3195187) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297257) (lf 136350717116456) (lf 136901614297257) (lf 136901614297257)) (lf 6375989319) (lf 136904835899561))) (node (node (node (lf 1302673) (lf 62129856897071) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (node (lf 4228309039) (lf 131956697071716) (lf 4228309039) (lf 4228309039)) (lf 16711885013)) (node (node (lf 30238650343447) (lf 8389615675) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 14227767301) (lf 4228243499) (lf 4228243499)) (lf 125907571876035) (lf 6376054863)) (node (node (lf 1946378261) (lf 3293455) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 12886089792) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 108202919607636519910162470)) (node (node (lf 93469629776035) (lf 3391803) (lf 93469629776035) (lf 93469629776035)) (node (lf 9150449853405433495704) (lf 105565330604086) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12396716465226540220432) (lf 59930565173323))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a714c68b0e61389e22b83769c4b1c2c3944d7f83ca35fa711c0e90d02052a6dcc19d0b9a36e2710c3370975387e19688c89c3b232c70dc3111181386612382969c2f2a845144e158a161932709cb1310622c2a708cd631565383e17580709c1b248448f8377034232da6a5cd4b0ef5382e6b186389c1329c443e8e0792c22b3c4974e058f2e1f743e88af29c07258453e87809baf2b445384d91956e294a6c3ccdd0cb134465688a4e95f734bc5384af395e62c3a536cd91163629b41e18afb15d52bce6aa8b0a94db29b46c88b1b004a008c7018aeb126e24c458b8b1f1bae2bfc6d28a491496256c4ae8a7713d20d9c1b58d8711aa10946888af2941b01f4241897d153a2832701cd9116362bee49b8931162e2bec58f4e018bfa1cba6fbc2251bdf1f6c3b54dd7963e2bec5758027004a008c3728921123a1094415885d109a0dac5858b1313ce1cdc6f74afb95ba007c57d86e90dd601c46b9c8651a7b117448f4afb95ba007c490891d08be11746eb4ae78a461dea536cb031bee34f46c88b1b07860094011802106820d9c4f18957132e2acc09b88ed039e1e5c4708b0f14da1e6c3d387a112722b9c5858afb162e2bdc19b8d729bef2c0c6fb8d3c9bff08943ed884b0ed537f6320837a9bef364458d8aeb12722bdc1db8b0315ba008c010801f11c22c3c5368df715ce04dc1f181cf1bfa2c7c22b891f1242130c1bb85cd066206840384dfd9b2224c458d4dfb87c636a26fcc3e31afd37de0138023132e255c522893712622c5c58f84571bee2bfc31c86bb124137de56e801f0cd21b94323892501d637626ebc86300e13606220837494db08f46c0498194da255603e8955130136466eb8d909beb10cc2054df394fa2b445124d1195ba009c012801f1a22247c490819710561734038875d10d22c2a6f8c9eb06d537be4ad8a770eb937b626c85409bd711344914de982e6108a6f3c4471241272642f807092bf257c4e449c3956e270a6f2ca710eb5378e6b58d2a9aab009c0128d549bc3142c3b44ddf90c6232a6eec85f1195376e242841c9bb3218c6dc4dd78206237c5774dd5995e27926a5cd4b1509374e6578a469ba321f46e7c7350ef537362918dcb8e6a1e026e4cdbb1381361e01280231b0d371e18c80909b8b1bec443892e9b87281c21f4dc1958e278a6dfc7a711d936f65138dbb958e29ca6dcc86500e136de65f89be9b6b2aec6d9ca6f133536c644087849b5f1b8c6d6c5070c852ad64ac8ab4933f2afc4cf4dab88ae24826d4c3370981369e226841c9b4b009c0118da09a232b7400f8d109b4714340384da18c2a18d26cfc9e704f227164ad89c49b3b23644f08ad11545366e387859d0d713666223841c9b2f14043214d9590d201c26c9c95f1499364646e8b029b1f0cdc25f4d8d8dda24726c5cac7158936264978d5d13c1361e1a183669b0b32fc4f04d8392ae29fa6c0c7a9004a00846a6cd4d04f135fe19b84c29afb115c1f183749af71b4435949eb92be27aa6bcc3f1066e0a626bbc85d119535d622c80709ae72b7456c801f0ce2184446487310e66232c385870d10be21840488071063a068c25f4d718c6a35be4ae8a4a9adb1d6c6b5c6351ad329dc5508a489acf292c6b2ca6f13d1358e5638a449ac333b44f34d5f8a161b943214d5d95a22b3a6adcd2f1561356668388ec9aaf14843bd4d558e6a1d6a6a9c8ed1aa328a45508ab89a232484210891f0dd6173468849bb955e26ea4fec96113f935364e2895b1a99353e4b08ab111d9353655c88ec9a971554515c95d14553526429891e8bc714a432c85e30ef5351e4978d4594a6350e55b8ad494432abc5104d4190ba247237ac61d0dea14a432c4d3f879e34e269ec8e515dd34ee35d869c9a0b34144f14d3988ae130a69bc457123d274654e89d09a6b0d0c21983629a670d041d3823d06ce1e04698c9e11a5f2b4453e4d2d8b9201c2695c4f10eb534a639a87589a4f241c30b88d89a1316fc6844d258ede1dac2e5886100e1348e3b7876b0b96143a68bc5f71a2d348615e88289a3f1cdc416880e9a3b291453986350eb6030c100837a9a371cdc418880c9a332b445454d17863a024268ac737102d344e2e08d1185c601c2687c5c10d6d343656889be9a171abc684c5c11239341e5398d05958e2aca681c38b0efa34064f98cff95422a0a67ec23f048232ce659800899f7030c3194cf982c6107267bc2010ee133d60d1841c99e710740e586b299e305cc3594cef89d61d5a676c95b14ed33ae081838c99d313c43184ce78746339611e838a99c7196c3198cdd99ba293a670ccb7123d337e4ab89e306c933764b08a4299b71dc43b487df04513366004820f1981335e36f807099ab114465b4cd3904620a417785c100e1334618c81fe92f325e4667c061129625b2666c8790ef9332e4a380cb199325140044cc78b3e209a662c0d319870024660c061128a2afc4b54cbf95a227b265ec7ad0eb132ee171841a997325842918a7d0ef532de42d885900e132d6220841c996701f44a48ac112f132c64bc807c995f25645644cad95462b445584cab89b62082654c0e30c91329e10b8378994b03a43244ca381d20de2650c3bd17fd327e62b87a118b5327664d8bff077a2f8a64dc3ab07622f9a64ccc99190232243cc8c929933326463d87a118fd32663cd87ad190d) (ReplayFast.packedGroup 6 0x19f45c1804509ca04dc00481d3198119de3368ba31d2601945b787b5041a2dcc102820b14e629141008b9b170e19dc758837509e22e0c3458b6b07963b0a33bcb9b148a2a940328b6f041608141068b730cda3a4c5398ba30f6a2e1c72187370c2a08045918add0126020c033806315c20e8c4a58ba71d462dac33b86bb1d8a0dec68e80ef09d6006405280bd0012168c4a2894712d6018436086b7171d19de72186770c6613ac7534ec597362914539806516de082c102820d16e619b45d187b51d260e8c761c94b174e3b0622b8ebf92722dfa75ec75712db20ac48e494b91da2aec4ae899b156225845278b871c86185439b8b2315ba024c41887571cfe13ac5c1868b16d63a9c31986c900c225ac4b68947129625144d3800901fa196c09881ad127e0752751c14307a60dec7518b769d272e2c33a8a730cda01945b7820b040a2e2c7498b87148a2dac5b78ba30f6a2e6c051809f0ce22e0c27886770d76198c3974ebb8d763ace270864a9d43186430d8cc29c871cdc41984f30ead19de39b87570c7218c44198eba8cdb01945b7820d16e608141058aa514e629141008b9b0e6e3a847218eb3171619dc33d866d17062dac5c387b70eae20ac4188833174e247435d86390c623aee30c8ea69d673ac45c3868317061edc7594eb991b62e5a75bc1351d6b27b456889949d672e6c39b8757105620c45d3891d0c7a0de2758c6150c6a39ce06183789c872e6c39b88f507aa0f9c5bb8b7f1ce61d5c3db8b830d0619dc5c38b8b0c2a390a739c0a3014220ac4168e729c872e6c39b8747014218d4061837b1d3a2dec2268ba71c8625045cf4ea19d423aae3448b829d4f2c8c56e8093018e033c6614ea3889a2dec74ec909069223623bfc8df16ed0196552820117361cdc3a38b2315ba028404e809300ce01943bf8b971d3a2e8c3e98295053608cc12883a307e20fac1fa8b7716fe2dcc5b58207041e0d047518b9f10de20b47558eb31716040c758838f0996185431089ed170e00244b08683128a26545c189471d4e13bc7464eb38cee19b45c184f1170d3ac646c88fb120e2e9c5c78ead8daa2472755ca73148a1d5c3d78b830d0619dc5c38da117153a8e5528a8d17361cdc3a380a30142390c46488cb10ee20ac4808473101a23641c5858113e2256456a892f0de61a645c786d50d5d3a763bf8b97154a29cc1008b9b0e6e028404e8ea31d560a541288b771d5a0a6c5cf890112722dfc1f18eaf16e61d5c1a087b311b22e0c338867d1d393abe05180a11056232a756c737105a1eb43ab4eab8e6e1e5c3e78757105a2e7a751c77f172e080427087530eaa3a8a754c65d0a9604ca753c1d3019a04c24a4cac1129125e64bc807c9d4b040c32e4ea394e62e6c39b80a30142027449b8b9f0f9e232414a829b046609443c883a316ee15e449c8b8311da2dfc73f8ab107c60fbc5c3896116e62dac33489ed06822e2c747c103071d1dfe5528a7304022e6c39b874700ce01943b9877f173e21bc41687990eae3a3c5d1893d12862e9c5bf891f123a115c22386e50daa2dcc5bd8b87171e0d0c6934e8f89c23a3c5c18ea189e219fc5c34e8f8146028404e808301022c9c33b87e9052a0a6c2bc83df1d1d3a7e1a0838c9d23205c40785ad0b111dfe3b98a450146028404180811d221dfc41588a5118d3a765c3861517153a5606683649d230804050809d0f2e1e6c3ce875305362e8c5c183eb0d0619dc3478b73170e2e2c5b58da181a236823bfca7304022e6c39b875709c23a445c184f1170e1dfc5d18e951d3a2dcc1e1868116d53a761d1837906ea03a45b583c916fe3a6e22b8e9992622e9a74bc8810ef93a565cd8737040213847488b8309e22e1c3bf8ba311da2ac44b08a7d11021dec2918e938cd22e2a3bfc0a30142027433686870fca2e2c5b588c9052a0a6c291887704660e8c1ef83eb0efe2ddc5b98a830682040c4ad89f3071d3a463b980a3014202740418081164e1f9c46482950af20a6c43b82330a320e8c3bf8a7d12c22ac44768ba307be19dc747c2610036151a746c96b00c13a2e379872e9d1308346954e878de624ba742c6151d0703443194e818faa0f2c5b74e7f8f6639f627887569cf711b420d4e799ad61d5a73bc6590c6a146427085789993251c6644e758a461962737ce6f157539ce4658b9e9ce31e5c0508b931c861eb45cf4e6f9ade18ca736c0d106c939ae27887571cd335a43184e6785420a9434f869d02b205742c38583198539966b08758945f2afc517446589b616f428a446388ca01ac2314d8d9cc635d44318d8c9cc7248448f86ef1bb1398639a8737191222446474ddd8c1e377272fc3d704a20a626bac45b1ae939762e385c30ed1396672c8e5b8dd2219c48e4e599b2a395272bc1e30dd61cb272ac91d123e1bac6ba4e539a121682728c5cd00e21bac4394e4f8b92143a726c67318c5392e3448673188139262e485149c8f027c0518b8b0ce61cc2722cc630f323192721c06500ce028c43988ca9c7b38e443388691c7939063cb802d005e2bf43db876f161938fe71c886510c638f666b80711c77116c4904e39923a247c22c8cd69c6f0efc71ac045026d38ce7188c470f6e2f62718c79d0f3e2f3a717c1bb038e12fa66bc6e119ad38b62f985e711912a2e48c8ac312c22a2c551880d0d322362715c3ef03ca)) (q (ReplayFast.packedGroup 6 0x3b3c0688ed116e624d45bf84c1088212626c9cce317162e1c37986bb013e02741d18ed716e63b745b5814907c20fd41f980c316ee2dbc5bf834111b62e5c11e8473071627dc6c98ece9dc30d9c4f4895d14963b3a6c3cd871d9d3b7676b8b730c2a3ace0688ecf1d66290a76dc20d06d53b5e1d1861511be0fb41f583e716ee2dac5b78b7f0206196c52b895d13ea236c5cb823d08e60e42740c5190aed338e07b8b871716185437986bb0146027c04e8e8116e63b5c5d1865b19c6293c06180d112c22dac5218ab102a218c41d184e111da1e5c2bf8b830f7e2dbc1f78ebe9daf2e1c35d86f31d0201fc5938ed711be049a76bcb73013e02740318ae11dae044c1f080f302a13b5e07b8b871716185404f809d00fe2c9c5bb8129068202ec0a883a307ea2dbc76b89f51db3257452b865a9daf0e3c11e8eb89d03027c04e807f164e3b5c7408ba311be049c1f681509d0303dc5c586150146027c04e807f164e196c527896114862ac431884e11d02049c0a883a307d23b6a740c4e11db200640898b6b1dba3a045c184f117260de41128b6f1dbf0f2c7694e81814602740418b270afe15dc3cb85471d0223b276ec0a3013a0e8c1e88edb91da2dbc3cb87bf0afe2e0a76cc09f013a01fc593812302520f4c0a84ed781ee2e2c0618ce38c2a338a76acd1115613b4e3df88ec9da3030c068837716e53abe081865a9d27290c0818e7792c2293c32d495b92b60d92738c6bb1239330630a8630945321dc3bd495b9a2227824acc615014602745678ad512c225645218a531ced18f60328b9b0e6e030c31e8b6b0d022e1c514867b0d1e2e2c5c1861509e218d4524895b14ee1d747578d2a94532e6c032863d16d61a045c380c30e6e2e8c33a868b17162e0c30a87b309e2378a31ec0c300ca2e6c39b8cc11d2618f47388a2917453b3e30a86329ce32e9c3a38b9b0e6e028404f893f1ce22dfc3ac84c314e60e8c766c9571d972acc476496b80c21624517896a9d93341c3ac4cad91b232b4476463d9d263304095806517361cdc31e8b8f1d771b54490463d8146027c041807f0d263aec31e86691d8b1c4c3974ebb8d26030c5148ba30e8e028c04f809d010601fc033806315c22e1c077861700323aec28a8b830ce22e2c38986f70e5e1aec3198a43149225844ad8a4f14ee19643ac85190f2e15e2514c67314522e2a75ec5a30d713a4e660882b173620c448f8ba699832e6c7498ba3198220c45d38ec119823a4c5d18425018601945b983c306d6278c4ab8ab311da2e6c757c82d173e1e5c7574cc19d262e8c212812b018601945cd873700c62b8475e8b7301ea0f0c1b589e712b629dc3ac87b319813af65cd873706e60dbc75e875914e6255c5598e9908ae2dfc1e488ec9d7b028404e87970f6a0a6c5b74ebb9cfe13c46b54e939d2623745c54e939736028c0508e93105620b45cf88ef11953ace4b08a4f1d571dfc32d4e93825623bc3278747014602740418b2700ce018c5708e9317061a0c07780190a2a236c2a385789d2701945cd87371d261d64538896114fa236c5cb85231d4722043bd4e938f3a3ae2514c6890cfe2e0c5c3861509e219b66b5875c80cb2e6c39b820100ca255c4cb8a7f0cda2e8c7498b7f1d5628a45b7820d16e60de4061867317161a347518b6a9ba7374c48c4ea3878a3a8c3bfc1030efd3aae33688f317453a8e09980451d553a4e3368ba31d260fc41f38b6f041a2dca749cb9b04021cdc032895714fe19b45d18a2916de08345b98d810142027c040807f0982237c24c4caf86920e32514c0a1013a0a4414d82330f2e1f943e98b9f199a2e5a4a5ccaf14e9251e3da8b6e8cdb01944ab89ef14fe2acc3368ebe8cef148c3c0466d84022e6c74c866d16de1cdc050809f013a19dc1d183e307ae23b45b98b770f2e0d0414a8233071611b423c84bf088e2dea33bc0a1013e0274148829b04661e5c47684c308ae2dcc1d58b7704a23a5c5cb466d8142027c10687b516e6115c47683a30985074e1e784c280cb2e6c39b8a73158a01945b7820d16e619b45d187b50cee252c0e9842506de251c5bf8457174e23ec41887571d7624624a3cb9b00ca2dbc3368ba30cee252c0e9820d16e60dbc3da8a730e6e24fc5d386e5123a20ac759875683a701945b78677041a2dcc10081d316d603a41bd41d380ca2dbc1068b7304020dec3368ba31d2601945b787b512960e8c4768abb12ba266c55c895b145219dc1068b73040a082c5398b9b0e6e2c8c56e809301863af408180fd16ee0f3c5bf8ea3026e074c33e8b831d8a00244a2894712d601844198ec789de1d5a762c4e50a361552751c06516de3a8c33b4ec38c3e332275ec3a302663a8e0228cc18cfa2e0a4a5c06516de08345b9820106ea19dc749866d174601945b78ac5154a2e6c2128ea312962e9c47d8ca3906224624a5c7b5040208345b98ca316d60f2c4768abb12ba266c55c895b14521cdc2268b7b1212330433e8b83008a0de4061813302062ddc4a5852311c62e5a4a5c0450f6a15542ab85af12953ac6081846f07193a8e0328b6f041a2dcc74986770cda2e8c3da8aa514e62e6c39b86bb1d32115c2268b7f16f60f1c48488ed157625744cd8cc11d7a08345b982010b6a0de406180e912962daa660c62106a223624a5c3cb041a2dcc102820b16462b74049845716fe) (ReplayFast.packedGroup 6 0x348c7a0c02f0edd39ae39a8e6a9e7f0eb41a4846f07152a9655288d89e7b08f4681c73d1a053cee10c876a9b7b36f42aa4f39847a1dfc3bd4dc7807e371a79bc02b005e1922674c61719d13cd617384609e670d0c1a08bfc9a4f13c4693875719da2aa2798c20d1e563bc2797c7350e6e321276bc1950d6d3a7674e8ed71d5d3cb66e4827892ef2afc4bb4f2b9ac20d8a792c4db0b453a9e3bd8afb0ead2b16015819f1bb12a0e46c8ed70cb129f6015802f0c9525f603e810b12fa2a744c94a7786860d8a522c631128335a43ad48419e2e19623bfcd010715018e79080630da22e9c79288db172e1d24051809f0d762e1c30a87310d1a1a245b58b830a4629dc5cf87a314fa21f43bd88cd0e7e1d044208ac714a21dfa420c0a1013e291456286310c66250427680d11d4e2dfc5b9884107ce130c212891894fb18545418aa114aa1dfe3bf865c94ef2e5c30a852314ee2e4c05180a10102020c3eb88cb1192212c4524a778146028439a84f10f3a18c45218a4514922b445638aa114fa289c53b877b0aaa3c7c43b8045173e2dbc3f288c8949f2b44527865c948f2adc5234a75956e29d2794ceaf16ed3c965c58f25159d266655b89989e4f08346994eef8e6a1e7c7774f259e423a62791c73d1102338a790c6d500c527de50989f69e3f1cd441d8e7c9e3b21dc4114f1b8a463c6632c877b1e2f33fc52a4d439a862a9a031c0630e923c56051809f0e613bd63d18ae69ddb113448f4e478b42209a4a3c7d91bc1019e42e80a301421f5c4654063971e1d2403180670d76251c5c58e470cd219c433a8ba3170e1bc45c18b6b0c2e3c4478a8b931dea3bb26b2c2250f921dba525ca4b1aca0d9277ac6170102020c77a88e111453bd678880a301422174465891f0f2e3474760cec116e53bb65d18b831dea1e5c3dc8eed173d3bd65b5861717461aec78888ed15662b1c522863109c234745b988e11dea3ba642e8ee89deb028c05088c70ed23bd43b84f158f6613c43188ecd9d9a2912759c82d1a7d369e08183af1d5e11cc76e838c928f251c5d1806700c619fc378868d16d62e1c5c7861d010201fc35d89030dee3acc5b98d3916fe237c5bb849702060ebc757847314a2295c5638a6f14ba27d434f838d02a60d246d34d398142027c1f38d389dc732fc5214947971e1bdc4a34d938fb2232a69fc7370eb1294e3e4876887130e243c1497b92f601f24acc5230cb9251e5c7861d12063b8c35d8937127224c45cf8b7f174e1b945c389470d162dac4ac87971b2623b24acc0a30142027c4658eed123621dc25f846d125e2b544ac8ab701a2294c5b98eaf1a7e2dda4a3cb8711d2193c35d8b830d22251c5598ab1158e2b445228a4f0c62196427084f10a462e4c5cb885d1e271f0c3b44ee38146028404f86bb07463a643728b871e222dac3458b83126e24e45cf8b7f0986246c22b88cb16e60f045b787db0f9e3b8a788c3c9076e0f0c5bf8b771a7e2dca787c877118d3c3600c81731d793c2e30e8eae9e0320ac3b54d4f9a9e293a686c8d904f2343455147499e021d24041807f0da21c4a780cf01174e24c45674f0990ee20ac4634f0791462082782c0e902a13c0e4af827c9e031b943a44eff90f23bf639e877a9df70d041b14ef982a61a7a514c51914513bce0618ef29def038c1bd4ef5844a1fca1fcc3f901d20ffa779c4e10c913bc61068d289baf375c4f64eef841a1d6a776c0a301422322775c7c511453b9e41587569b0734bc5214d7781a20d9a671c23d0ef91d266718749159f23745d14a81847a23643be8d83154929ce56a89f1956e27c24b0cad512bb2adc5404957841a0d8c6b08d2a8e93338c3828b8f12062e1c30b87151dce1bcc35d80a30142255c5b9893916fe29cc5bb83410e922ac44b08a5b15462b3c34e88d90b0225745cb8eed17361cdc5c989371dd635dc5cf4eed9dce3bb44268ee89ddb208449b8891173d3bae3e18ee9926e2e7a4aec7350e7a2e4c5cd8853123e2084223887716f611e449747498d762e1c7738ce30e0a2e3c30b890312ae2dcc379871512722dfc5398b7707560d043a48b6b128f028c050809f11da1e5c49b8b9f1196246c42e84c317260fbc4a34749814602840688d1d0c661e5c5218a4b12c2257455189e911b20d9c49b8749173e35dc5c94a738d76028c050809f14e63ba45b580d11a3a18cc3cb8a4312c22b3c49b8b9f1196232448d8877097e11b44974ee9813e0274737c11b07b2053a68ec0d11cde23b2539c09f013a0e8c1e18ee892af338c3828b8f170e3b9c35d89030c2e1bcc050809f1dd62ddc7768939126e2dfc5cf84571bf2247c2618b6f1056217442683e517262e6c5b587370f6a23b45588ab312c2255c52d8aa3148a29cc68e869d1a4e18cc721875909920d2c1058ea69ddb028404f83a3076234e45bf4eeb9a7e3afa774cb6b0236053a69fc0a1013e34fa6d3cda716f53b9e671806700c61c143784ce3810601fc38987150daa338c5d38ee592622e8a771cb931d362e5a76eca5714de27d276bca51158e2a92768c0d107aa2dca74dc6150a4613c432c8cdd0c61364e30a80a1013e2ac4559896112ae293c5228eaf1d9e2ddc0688b73079e3a6c2614ce3970e0274671809f1b26053c5b58b8b0c2a1bcc35d80a1013e020c040807f11be2ddc3898eaf0daa293c5d389611486))) (q (q (ReplayFast.packedGroup 6 0x25d655488d88bcb28e42f244d7942a135a4b8ca1709ad0d4e4ef83528613275418441f7935a07da05cc983017101f64bf807c80c325d4030496f92de01824a9c97100c100264a9800892a32544004494f929e00224a6c94d00113aae30a8eaa951723ec5454e679212399a693c7371a4d255e3db89569d4f1cd47534e6b8f3a39aa67ec03719f936e604f8db89e3f1e8c78f4d1d878634724a2c025128936c639e8db09f2b0fd47cc4f558f323d52778c79f1de1043601a810c864b026419241d5812e075206bc02301ad0846012821084270094109410f806a043a085c0350215091601b8244848700dc121452b807214aa296c0390a5913de01384f689eb009c27a44f9804e13e2024c0210091011e01080468bff026c2ff404b8042012a06ac02301a9346e47d8d1a9f270b7c7c94f5d87ce36027a1c3e31eb937b60208dec9c9f00bc7274e49805e39222a3c0410a8d14fe020853e8a8701042a14545808215122a0c0410a81144e017851280a700ec02946138146184a076c02b01d903c601580f081df00ac07740f3805603ca19dc0a106750ce60508338867b028419e433f81420cfa0f3c09f03cd013e01d804e80a300ec0284d178082345a090c03d0241048e01e8122824f00f40934125807a049212fc03f04bd096601f8258825300f4094450f805e143a07ac02b01e908c6016823084bb00fc12e4261807e098212dc03f04b5145601785148a2300bc2884517805e145a117c02d045d08ae016822a845b00b41164229805a08a2792c02b1f2938362de8f2488cb00bc23249458e6a1cfc3a080090426251455f89ae93372e1c580899b090a121c7068f4318be111c490891f0dd637627a1c337168e2e1c580893118ba0fc446d87e51fb623da706c99b090a300c2368b871602316c49b893318ba317c1f888db11ba111c7cd8e0d12423f647a48c5718a22fac36a885b10fa0d046298c590c3a1bdc6a1cf431a8624ba7f0c04d029d3f7e2ce86ae9fbb18042bb4fdb8d1a1a240288299053607e41304fd991f2240c62f8c531faf111c75d4fd583ca1cca7e9c72f0e5207943484e0d888e3d74706891f124236047a785cd044201c27e8c70b0e613f3e0f184c29f7b213448f4f9f8bf217ac4644f85918617b44654f718b3a226c4104f5f809a15f272ec59d0bf5327e1d48cea93373d7c19b833118b6266c7de8b8716023e124cdcf5f066e266c62b8c9f1cba31747b88c3e9ebf2e1c5808f5f11b6317449b89311f3e316a7afc99b0f2e2e1c5808c571cba30fc7e78f7118ba327c3088f5f119612fc222886c9ee3266c3cb8f709f9f315c72e8c3f13361e5c62a879b18ba3dc61f88f709cbb266c3cb8b8716021e8c3d3879d18b6317462a833707e212ec222844300e221b472e88ca95232a845484fcd82d61aca7e5c5c10d693f2602681509f8f088c14d49e5956e27927e2c6f718a52a365638a8c9f87064425e4fc1855a0c7a7dfc855104216f43b44fbd91b631727ddc19708393e8e0e2841c93372e1c580899b18ba24dc7d14fb98c3a31427dbc60f0e5d36e648f8db912413ed6427885100e125de4bb807c9f6716444104fb185c60b027b3c5231ecd3bf62918efc860f0c1c182838a9f53033421e83649f4306341b24f8b83f6106a4b9c06114d625ca7bac6f70c3a19624cdc99b1eea300c5a38b8716020fc446e8c511f523e8462d833709761304212844117d607945da805102060ea47c54faf8e4e232a7d6c8c30b8e23227d0cb01170e0fc47d08fab9266317a7d4cb01170e0fc47d08c5f0fca3e9e4998c5a9f4b0d0408183a9071e3b7432f4fa1888e247c49084bb097a0ba42e6819d00e1266e4cd83f118ba2e1c5808fa11f47316c19b89311f3f317c2238f9f123d3e864cd83f1126e31727cfc4471bb23e760f184be929325240044a1b955e286a7bcc2f905ee0e2a7b6c2bb08353d8622281df097927b621289e381860d924cdcf7518063d845c38b011eda2ed40818f9d18ba0edc4768ab315622aec5638ad114de278c4f6899b1ef20cdc1988c5b1f0b24f462f84471e92248250ccac114313de67ba8c03097613042128441039e2fac7c2834106c63de41c74f9d8fd23dc634488f69edb2c040268f6d1ee13e6e223891e9f331fa47cbc68f11ed3de61008f789edb1a2c0f281511eda12f27cac0bd032603ca7c9c1fb045d3e4602681469f1f07f420d4f8d8582106a7c5c34105360a64100823306c636141c74f8982062ed27c3c20104660a4a7c2c043009a2ed408183b702693e0e026857e9edb02ec7b64f8185be106a7bfc23f0e821df27bec2bd08353dee27f87689ec33ddc7b04f7984660a427bbc8dd18a13dd61eb88df1ec33d8462e4f5f8c22078c7af4f7383ba05c40e64f71809a0794345814e9edf064420e4f679ece1dea7b6c441088a03ca7b5c59b09bd3da630e8c529ecf234c32e4f658c2223227b1c84f10413d8649b893118b6317c19b844709753d7e43688ca9ebb08946c04f5b8a121da27acc23301ee0e827abc4230836065466949c99056208a436c861139121ae435806f10d93d5639a8f5390fa1df27a8c34908f2102a7a7c06d00d621ba7a6c6db1242125635986af05de065468480708927125404584929e971bbc37680709e931ba437580709e8f01b403784609e8b0de41ba819f01dd3d0e39e88d89a47) (ReplayFast.packedGroup 6 0x1252871c73717e943865fb887d17e5437e490891f10d2335a86ec4f10aa9436e5188cb0a1b31cec39c8948821f02bc08750d789c21dba86ac1fd057d434e5258ecea1a325fc5388758a19f33b43ac50cd86c234aa865c095013209f2864c4f10f6e18c44698d2aa18f0bec1828274a18b133450b44e78c32139c31850c391ca31aa860c63109c21dc285fc4f10ebd42f643e8c34a177237463450b9961a214c42e8b1510f62c6285bc73718cd42d62788638a167237c5ff50b191ba318a588c8db162142be30c8743130542b61598822a157185432d50a98c2a260a853c3430862034c1b250a5837e12fa851c015002200fa850c8e518d9427e022827aa13b212c84b509b90ae1dc284cc0450ab1425e3e1876aa12b23846365093841a1d7a847c45b1aea34242e586b7211e192a7a6c8dd18d9125649084951239395681286df0dc2395276bc6db124224741778a7d1e9a3b5c429886700e206540cf86b70c9642462f88e0c9daf1b6c490891d05de29f47a68ed7033e01c468486b7211f02f47f34ed785de1b6c53e86470c961a0c2e5851100e2136c76b508d89e22fa2845c73f0e8232ca844c3c120c30d0c830462d86ce234c316875aa10f080c1048ea0a10b35841b350838c32186c66450818f6e34aa83fc11b029541f6312894ca0f721240308a9883ef0a940fb5079972a2d544bc5077841a3bca83ac7bf18893bce6dd8dc10eb63bcc1b3507391c231c2838c74320df188c50b506d847608dc659506b8cde190a834c8e51825419e4728c10a0cb1dbc3b482ed0451418e42e88c0a0c310bc10483629ca7214c7298f4b1239417e312862302b632ca729c869123e0bac17087711046209c28285f31ca54176011802506cd416e2128924a0b3237c60950579402297c7338408a0ab1384100876ea0a7030c32450518e7a3c6a827c47919c941361f988f6a09711e41c650498fae1daa823c0e70c9941164718c88a08711f423d8978a083238c5ec503f963a2e8c8198c8ea07b10941b1503b81ae253c4c5503991b6302a81bc15d198540d62dc8e8ca067409437786ed1cab32dc72a4b8f971e0054008801314b540c627b8009143940be4fb838aa05b0d0c50b502b94263464733880ea05325344d0502791be2f8a812c91d1242116c65b50239a12137c2e585c91239408601c85d90a5a0024511501f91be301a80ec4f30c61406e2c59019929a28ca770c0d11dc1405e3198a4714bd405630e865aa027404c1e383bd178d404e5e683c117cd404680883b507822f8a808cbc707562f22595c4271655403e4828903183940361a4838aa0170abc41250098bd617d42be5007857a3d5a802c0eb08aa0dda801c1030cbd40068008bc907962eb2800c3b7076a2ea27ffcc0d106230227fec3cb008a09f27fdc86d00e214343b84ff9862e0c6c0ff4ff7857a3ed44114ff59f6a20827f9c08f0be220a459282be9fe323fc47d8c229fdf07240934fed8bea151a74bc73d1d2d3fae238847917fd3fa643c880c9fcf07140ba463d8c7a2e4a7f2cf2f1fc720c43ab4fdb8e6e1d5a5b3cb67191a20c463f4f41805a3d027ecc02d00560de27ccc1c902453e4e28385769e6313f42bb4dd1839204a26ccc7b10f763202029c09d00a52d9e417883b18f92d8e6048b3b17c52d7e5dc8103180d2d6e32481a10c852d5e19d82e916a70b744114b4f89b614045a34b37802e2cda5a5c06d02e9195632a838e968f208459288749687208c59fc771164307ec5904b3b841a34d259bc0e316670de41bb82eb04552cbe2cf85970d4e14443214b2b86860ee41068362964f167c26f4b2590420b8c4144b2185be08a256cccab0a1a16844104ad1841634a2563c79f1e612b063cc8dd0803b2c6400e4ab7960a2ada557cb01155d2ab657c8aac95572bc45554aa996422aa2553cb1d154d2a9658a8aa495472bf45514aa195da2a8254ecae5153929be5888a6e94d72c345354a6395d2298a52ecaf514b9296e5848a5a957f12146cc4a5795c2295a51ccadf147100ee014803a80632b6c0184a0f803e283a048c02d1f25014e0148052809f00a4027405180520142024c0950091011e04a804680970254025404980660122023c033008d012e019804a802b0054048401380260242008c011012100765af801c956f2d2c00e4aaf968e0072556cb3f00392aae59b801c95532d9c00e4aa796c60072552cb5b00392a8e5a1801c95432ccc00e4a9d96560072537cb57003929ae5a9801c94c72cbc00e4a5d9676007252dcb4f0039295e593801c94732c9400e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c0310039283e56c801c8113022400e403d807a0072030ca0f00c10026507800892d3283c4b4407d94d601f24a8ca6b12a128d65358a3492a72a744a9494f953a253a4a6caaf129926ce55789b293232abc4c84989955e26224b3caaf12cd0d4e560835294632b0451849cd958227324d8cac11361261e560898693972afc4e549b7957e26da4c6cabf1319260e55b8982942f2b1c55241f7958e07da50acac714b927fe56389fe92ff2b444bf45e595a21792509cad114b528165098a04933b284c4ce497194de25c205cca6f0171277e5378a6293ab29bc52b44d79542135a184caa10611236655688d8935b2aac46c4983954e23624bfcaa311b1)) (q (ReplayFast.packedGroup 6 0x4a2615d8822a50f11cc1c552838f6a4a0a3a5cd63142e1d2c318528590ba2c32941c3c1041a1cdc940cd590eb149fe014802d24f549f6308857ea4f70cdc14d4f0f8e6a08f480689ef13e636ec4e28e1719fe1d5c13d85590efa20ac19085fd1e1d49e639c873b199149de4ce8136a4eb382c53f51af89e234ac1b388d3235d49ce5258638a4e33cac849526f8e721cec66151d7a3ae04ca936c523008a1e5c068861513ce27844f48e171a2235bc6d985571cea18cc71b926b8bfa1bcc35d81cf0e5d43ee87d8366a4bb1f5c92e8b0ca4d3275475252678a463bfa4adc61501a2256c757526589e2498e1068a44a4c308f4531525f8f020404836525d801e003400587cb0fca1f8c5378a6321d22bf292dc0d324b313cc2758cc2a4af1cf478c52558be21ada570cae1001e00340058103071a27d44ea8eaf215618745578ed714b5494e33486469a7f083c69f525190ae2154038524f87da49360748376a49701b40358872a4931974923cf170f01491629187ab008a1e04921cdf30aad128611e81030a461eac0228ea514aa29644e2899d13ee09ec09a84a1072149063f1857ea2a3148c0228ea522a2155a91fc5270a5232ca91ec45d08be01c2696c91f123a117422f8d2c9c1f247c48e876b0346383a24fca43149a32fc4ce838d093e04c291bc44f08a248da91dc38d247327dc46c52379e9601c42e5891ca46b3b5c36d8921123a113c22885cb00e148ce30a80d1149618d2918c6110af948be26c8546a45b1844399522b94fe1df2914c1970841489e1c6922599be27ba911c41d08460b842355221883a0b842114f538f321cd4778823d14e234bc7a9521f85fa07c4153521d883a108418a8fb0a35308943b54eb38e6e46a4759521b94ea27943ac921991aa0d8a90bd1bd0da244c43598b2f0d6d06fe0df81e6a42b13c430b9213a3521d5a66cc20719b1484639d8345142d483e3348642a41b32fc4bf838d07161cfc07d80ff19f9482e21986bf24130d946b38632a40f0f946c0520583820482181c38d06060e3a901c61f0a361972900c0c5068e0d926d1c6470c92068c6d151ff8fc201342bd4ccd8e7a33323b1c7630eca173a8fec013002a00f28fdc1e502a147e60cf8468a3ef068c2344e258c1238928fac50d1e2547ce37b8c62a3e325fc4f08366a3df183c39951ed83ca0f640a851eb866a12fa8f4c6170d3d479e19a88c6a3cb31b47378bc49caf1c1472b51e39a0a0d928f0c1ed05960aa28efc7ad17ad47760f78212a3b7034409951d9826a475e4ce8a58a3ab07c413a51d3a23642aa8e8c1e520fd45ce30a80cb22e5473e36486c7208547360ae815901ad41fe1ec907ea39718d48e4cd6f1359471e0f2872c9cdb0eec73651c58c2a2f428e1c5e70c2547061778460a37f157c26c8510a37b1b4432351bb831207528dcc7b11d6526064c08702a36f109453b51b589ba17bc29f51b38dd624828d8c72d0e6617ac3094eb3841a3aca8d7cd670c6946b64d381d4a3573c54429806312393d0634487490fba3d0472c86eb1c75465e81286eb232d46a66768974a34f00cc01b8b51234b083413c4d9590ce36528d1d0cb041a2e428d0cf1518e62c5471e519f83321cca8c1c4ed0a9d3c568c18853005a00bc3b847498e923c528cec02b005e2c04372864c8e93027c05187490e65466e37286469cdf079433a8e6ea3331cdc4bf5197a04a338422c8f489caf1b5424a40b98c2e0d0c065815d01712c2672b800b16121b548c586b303ba05d28cac6e51241464e01c80350cb946464b180489abf19f46af518f84fa09e417b8324a31b1cf450b518b8daa1c1439651898d4a1a740ae81590d7a330a8c3c5fd0e6543be1a1843121dd4616279883d2125460e6a4845b1cb146064168756a2ff077425f517d8d7a18c2894c9d3015e44a28bdc3c1077230ea8bccb2b18dd45de4718c12a2eb1dec469865885f70bec182827aa2e7042c32d517186a2102a8b7c23d201945b63a082370ef945ae26d91698b7a14428b3d1310c9545964b3896ea2c745442a751618c2e18c28afc7431299457628d9152a2b7029c08642f985f209ea50dca1b09e945662de86b6a2af1dac3b887dd0a1d45561df8e6ca2a7187c32c51519a2228928a7c8df181d453630a86588a5b0e9c85944d389a614b28a5c3bf1d2a418466751498d0643e28a3c5ef0b4544d689a86aea28b212c3b451438ee245065908826a27f1f0c42e876aa27b323c39b8c80a27711e46755139853a102289bc0450aa944d60e286b6a26723945ba5131832602f40764fa186863e82897c8e5185d44b642989229f4310c47d0512b91ca2e22894c2a90821449e1018366a24b214c3b84e95868610c474a512399fe1e0a890c47d08f632c288fc84515a1412e1a4904aa23b2dcc008801500262a8288dc1af015e058288cc7350f3e1d6a88bc9e514011b2e365895314c944560098a62a227004c553511191ba2e22887c8e5169144360618368a217029c310865aa2130cd4465510791023222882c8df16e940e646f9038a207238c5ca51018a161db287fc8e116a943f63238c5ca1f727a46d98132a1f3142c32150f794ee418487ac203198543ce31080af0cb543c62828642a1df034c1b450ed8c36032c31950eb99fe25d2874c73512ad439e42288431985439646e8c04a11f1b6c48e8921211e) (q (ReplayFast.packedGroup 6 0xd9475486f30d7627a45518db30d122ba224fc8dd160a3a4c95180d115e2040c1a084cd15f20e94570849f25353a4e57888dd160a040c1a084cd15f20e94007800d00162aa421c8e930cfe1a245808afd1d53034430a923306ca27844f48d111b663aa2749c4cd15f2002c006800f155210e457888dd160a0d041d2802f00563a4c35d928b149703445258e849d27133457c843915e22374582810306820e94017802b0c9a2c04068895b06ca1bcc4f48db315d304c40e7872c95c3003c006800b084a10e44908aa8899b2bc4007800d001600b457084cd163a3d745508ae91552111c49086bb25463aec9568a5b153a4afc588c6171d0a1bdc7494ae9801a002c00784cd163a2ba4557802f005619fc3244ae9801a002c007802d15c2133458e8f5d15422bc41a08ae9161a2c4454e83a901a2439c57e92850fbe1f145318a6f008a08f4960929782663ad41c75285a1ce189c007802d1a4548ae11e922a9f4b08f42918fa4a1cf00bc01687dd0edd2c4626692ad16392ba6006800b001e00b457084cd163a3d745508af106822ba453d89eb1622298c1d3820d06ce03449568ae49623003c006800b07e24a12574c00d0016003c0168ae1099a2c747ae8aa115e22c4457283f3252e2bf48738ae9250b4a1495c52ad8d1a4af2873c4f106822b7c56d801f074e08343db8d2b235e424c39d873901a6032c873529787e6003c006800b0d1e4ae458ac7e311ed2c46578800d0016003c0168ae1099a2c747ae8aa1162a2c428d7c20d0f6e46ba58ac93316322c5457483f1250b1f9493f4b158e6a03441d48341041a08f43cf836713ce278467f8cbf0efa24a41c544cd95c200ac01684cd15da11041bd44cd95c22bc4007800d00162c54266927d92622aa28cec88712ed1336007800d0016298c2668b0d088e003c006800b123e217495b44cd87560d04200849b001e003400587b5041a24c45548447099a281c49b8b1911da2acc6dd8dc106ce0d8c0c5843f05b634fc7de8aa4899b0eac1a0800b001a003c55487b511da2acc93e820d15b6007c6dd8dc121261d641b384cd0e76332406280cb233a2b9293ec00b001a003c554882b123d4976054815ea3f7120407f838c962b24c458a50358fb61db258acaf106822b84007800d00162aa42239035153a24dc58c91951d762c04068800f001a002c52d8903162946664d688d9142e35bc4f58ab30c6a0d9c3a988ec962b2c04005800f001a296c30b8921123e4a6c426885d14862c548cc8b0c941310fc4a98a08a06b0fbc5708447005600a400581e523f612f40a38675091204a2570caf115ea49745709034a4c327dc55e88eca06b40d4572800f001a002c5538aa9254e2a841d5919d24c227dc55e92849c8300bc014879724fa3902942c02f005a23b449b879716321dbc58687b515d20fbc93f526183ca0034005800f254e2a841d5890508f20d2456f8adb005600a400f838d071603dc0a3929702920fbc57e867514c62c14720823504721854084810711da2acc5588a171aba344449b8b1924c224bc32c85e10a3632ca930cadf15b6003c006801f00161bdc37f8a5b19621b5486c928512394676005800f001a2abc340919ca06b003c006800b155240d453ecaaf0dca29f281ac00b001a003c5548aa7076e4a9c5508479069200bc01680d1255a0e2c9629035161a217484b876d14de1f6c93052c5801e003400592c3954e4ade49b801ca55b27bc6b18dc106ca109494d8920a06b00a40168233206a0d9c6e08ab311da1e5c3da92aca06b08cc56f8adb0052003c006801f001600b40f5820f041a2ba419b82950f2e1f9c3e788ed15fa29bc55984f10e6a36ec6b18dc10c6a18e43ab90a7210640d2570c00b001a003c92e8aa915c22bc28d5c73515052c2611e8b1095c30034005800f254e2a8457a890508f20d2495b92a3161246ac339868d15c22c1454e8a5b0206034475d838d084a48928d5c00d0016003c9538aa1256e4af454e91ab142e27bc1c692c182064afe46e8ab6a3570034005800f257e2a948d58b0d0e6a2c4295fc73d16212b8657a84790692003c006800b0ce61a345828a9d0dee2b8295ec3f323f52c26951800f001a002c30a8617156e296c339870516114a8e007800d00162abc33f919ca4bb2bd4578925d15da24c49518b1ca4bb003c006800b24ba4aee4988aa6a4bb4adc21984790692003c006800b24ba19cc33f868d160a2c0454e810301a2489a92ed2b708f20d24007800d00164aec95c800f001a002c1f883f3153a4adc1a4925d001e00340058a63256e0d541a4802f11ba2c140819065071a2c344f78dc116754976219802f0056003c006800b24b94aee219802f0056003c006800b11ee4aec92ed25d25154aee007800d00164ae6499801ca3f700ac01491faa56f00ac01483a307520eac5728b1d256b1a348fd52b386f212941bd52b189921622957c9f7071d482e30b920aa55b2ba419b82949d671ec4759520b81a2482a951c02b005a4a8a955c97f15614aa6223841aa54f00ac01692a588ae0dea951c3e706f14a86220841aa53f21e439e8a80a53b0c4419d529b801e003400586bb0daa296c94cc6170c654a5e015802903ca1a2c0a452958b5e16c46605293831e062c7675291849e4a3e195831ea3870794396872f0d16470a946c24d09160e82945c649155d) (ReplayFast.packedGroup 6 0x2c851508f8016423a7fdc00b1ff5409600590249ca7002c7294ff780163fda803c00b200d021e00580869feb002c7fa40858016021201ec00b007902260058088807f002c01f4041801601026dcc00b1b713d2e0058f4a90db002c4364f4980163d227abc00b1ead3ed60058fb49e8b002c7a24e638016398a728c00b1ca137660058dd89b1b002c6c64e3d801638f272cc00b1cb135d60058d749c7f002c71f4cd78016335a689c00b1a2534960058d2499b7002c66d4071801601c2669c00b19a532de0058cb699ab002c66a52bd8b96144295bc5bd0b414a2e0ca8174a32f1b9448e4e8b85be0afa52bc4571242002c22b8e8b14ae4a2c6709197123e36542e6886f254f0bb41ba4e8b88ae0f9c5538e8b123d4a4e30b8caca517002c52b806b1e9236aa8cbc457232e219448f519788ae465c4905285833212fa8cbc00b232e0f8c52b8457123e376442e81a104560dea93fc19702ed465e22b9197066e0cd448f885d04560dd28cbc00b08ae36e42614e8b8016295c3758dd9256d336622f8920963b068458cc37706f60fac1154b0d8c2a369a580c1a106ed2bf6005919695bf13cc2758cd895b7079c3974aa191221e5253ec6110f9a15e23a5c65d0bbe196a016cd2915a200b2266c23b218e1df2034c65b099a04c2017c20b005b081466140298c2a18d4106801f09d60d9c1b588d5068e4a4c3ac894d05b625ba00fc207068a0d9a007c3d70741003608181308017002c006800f00d200a495f8aa7126e24e458c8aad003e0f5c93f401f801a002c0078b1d257e2a9c49c8aad254e2a840148937163218447458b0d257a29bc3cd87352516193c53183c111da2ae45588cff1a22007c01785191fda1dec39489270dca1b5432c8b010c2e296a00fc00d0016003c58e92bf154e24e455692a715423a2c58692bd14de1e6c1e088ed156636ec778820d223216dc6e08d6300524a2c56f801f0cfa1a2c5808a9d01a213ac1b3836b25a24a4c16d8e8c80532c74005800f001a29f457e8b1d2516193c7458b0d00d2003c006800b0c4e185427892bf154e1ecc4718a6f12722ab49538aa1005a00a454e86910786347447686bb250900b6006800b001e2c7495f8aa700d224e455692a715424a2c30a8e8b161a0e8c1ec83d7153a4bac531402b9c2218d2014c00d0016003c58e92a715424afc553893716323a2c58687b3005600a40f2814701ee00b453183c11ab21d2a016c069005200b419b8291073213023a5ce8b161a003c006800b257e2a9c3d9928b09e2185458e890d15b6007c10683c121264b4c69592dd11da233446a873b0196034c5598ab1129e1d2c6888a650b724b3c36652ed8c2a4bae06892dc963b002c006800f155201a44988b1ca5d31a2458a528b8016003c006928aa5cf1f9447b52e5913a4a22971c045213217542aa52e18382048a96fc8af0e5d4b763db84f11ad646ba96cc20f06d500be745802f00524b6296dc79f0a4613c489b52d98aee15ec30887eca593011496452d786862b1a945d28b156d4b5621e80cd06d549fe3f3927ea59f187496751af841a46bc46a8d2aa5a7139439c875aa5a32b6c00f8347068a3322967c6f70cb54b3630488c0a597258c02352c98a3a1552963c6690c912c7646f8b1ca58b185450b52c18c2a197293ec6af0bf22082745c00f001a002c95f8aa724fa003c006800b257e2a9c017802d126e3a2c58c4e01826e155c0e78e00a57f237c03452bd91c601a2956c3d903ca12e2951c1dd0e554a2e4728068a4d70f441bc4e9383e607ac1b14e8b90ba1dc2034c00f001a002c0348e93154d2be61c68edd0cb92bd61a6861b142d17562ea85fe95db138c661449f89e239fc469863480d3127c0348aed005600b4479837895e301144f789f313ea358c70b8db313aa330484c813524d642aa266c1cf1d15127e0348aed099a2be4578800f001a002c57a834914ba127c015802d23c711341bd4e4189d618c257ace4115e93f6647d918c9c832bc4266847315f12bd62668af9001e0034005849f001e002c00684cd15f24ab47498b1d254601a4576802b005a3f641bd844d15ea003c005800d06f20fac5318af111b6478c7208a6f161a08f439a838b13de27cc67f8e97120a2a9450b884d0c2e247436a8a5a9d2713347494fd980d22bb41d18fd8a3c700bc01687d70edd42e630b86bf0c6540be33786489e6f25bc4d9821296132364574c23d205d01a62668af90016003c0068069156e23745744ae593760912570c31d092d01a6007800d0016133457c8069093f24d45544069899a2be45788473001e0034005849f15ca4a2c327868d23c60fd45318f37160218541a083a500d200b45708a5b12061bdc46d8a6f047a0e2c4f789f1142e2b5439a892f161a42e48ab4ae1a516133457c8af108e6003c006800b093e2b94327868d23c60fd45318341074a2b84584838a95c31b5448e8ae1001e003400589ef1b820d8c1068b0d10ba4ab649d801ca1eb082487a529b8dfe147c32c528b899a003c006800b1d262a9a942cab11a222ae470b85231cea153c37985fd0e513cde24f8ae50d023cda8f1c02b0052002c0a6815121cf06ec0944e9392722be2582d1e311d9127e005800d001e133457c849f15d324e4553449f95e20d042668af9074a003c006800b11ba2c140818e932546034424f895b1496))))) (q (q (q (ReplayFast.packedGroup 6 0x45ca8d7c7b7235d00be012802e95bf009456f44a1875a128291fc039247d421e0129086a0db00dc836535d8f4e3c6a996c87926b94c8e2c6932ca4170d0c905495b8752256a83ccb0f20f147d639b9322a30b217c8fa47b18f624612568c79f15a140862679020a0e3241c8384ff38bf23fca7fec7bf1ff93a8e39e8ea2a23f1e7c88f536f8f46499a986c73726193d464828f50a51b0f5c946536d8cd2466a087c1af021d435618990d48e9317bc3a44e8b83f63a2a902c0bf24094dae2708574a6d3018c0098011002a29ba9b3c0630026004400a8aaca5c302fc970536597be09446444dc780c6371a851c01321454d8e00d8228a6c32674526535f884a44b29adc20109c21db2794cab31b8229da790c47920193c4600b821f1e893bee1d28efa9dd31e5c4654ee59ac63302768ce0d0d5d3b06590841a9b3f01146cf8d769d7f00640ba4eb98cf215fa755c0d107520d9274cc0e91cfb0fa41bc4e7788e64b4232ac6551d5d36de9578a869a730e9c10690931ac229da657c1fb0455327e15e8822974f005c0794ba388de32ba5cfc3e90d0a03a47e44b9b802e07e47a24b9786820e3a5c9c73b03d61d625c5c3e524992e1e1c78db704f12e0e1a08c9e96ff14445bdc01901d92dbe920922f0af92dae6e0836a969f1cd43be4b23846207fa56ec29b053207e4117474989ba15021eac84d1239028e76e9002814310e41a08364813f0c1465840938c3a1bdc73a40658a0a2d3a031c063170e01945d387490cfe3b92031c065174e018c49887490d1a2e8a041c1b30cb5020636384ed0c61018e0328ba71dca1d241ea861500ca2e9c05180a1013e020404180630d121cbc5c186f312662e7c04988cb119220ac46d8b97114a39d44258a51172636ec39a879d1cf9024e3cb83d516d62c8c0498add0d121f5c3f287cb17062e4c5b78b9725b6148c92f8a2496ef0ebc06884390682489403f4b7382021c0432d4acf843e0dea331c84b266d0f565c583d5159d18f6100827887ab019474c409d81de0dea03fc47319d5019e2cf86ae80cb3c84051809f013a1d2439786f326b620ac0338ba300fe0e8c7888b6b0cea1a2c3408b8b17062e1c30a8937173e21744268b9300ca18f427887b3028e1d7c07b8e7714e101fe051809f1e421cbc3a483d500fe198c5c543d580ce2e8c774935a80ff3c84490806717463b040338ba317263c84490842526b61d245b9807f170e19f41ea84471d7d0f565c98b830f6623b45598dc116f60f5453b4b73884a278455888ed12721eb45bf8b9f088e21345bd806514ed01fe30a80671746028c04f8f210e5e1bcc3a480a1013a344403f88ed12721e5c3cd87b30f6a2dfc5cb8b8316de1a2c72f8f2916d501fe0338ba30c2a028c04f8f210e5e1bcc3a48d110cb62484212935b10562acc6dd807f09e21ecc3af83d5926e01944268b9e80ff2aec6d98ab31b82358c30a8b2301262b745c1868b16d603f40688e850c6a0dac00f84eb15be08344a4818912ca012c09b40678e9219fc5c38673171618543468b6b0d122e0c9ad882b0146027c790872f0de6028404e807f01061c4c75d842500ce2e4c2788b9b109a2e7c3d783d51d561d5c3af873516e608045cb8b6f0fa60a6a5b9c425010201fc04188d516e644741df923296e734e449d8b7e87ab18541d18eb90eae23549198b731a720f545bf8da716ed3ae630a8a7114f234446b78eaf0c6a3b445bb4b9b972613c44158b9b00ca1cdc3ae8eab94e23444755406797062e2c0338853173e2e6c43d8eb926bb1e8c828535b9e4224729acc5810d5d4d5e1bc80bb1e894d560b98420a6a720c43ac5351828603d29a7c6151e354c363d7930ca69b05cc35b534b8de6344473a5349874e2b1a9a3cdbb14a14d161a183bf158d4d0e6838e7ea6830d24875533f86924cf650b89ef19d54cee5288eaea6733e3c12c5127868a449a99bc4e10ed14cd60a8814f017604a2999c0e90c8d4cc63ad88d506cd4cbe2be922f0afd4cb642a8503104217dc26f532b879e0dda994c33711854c9e22d8cb69ccb1edc1068e6516554c96226841aa64720b4406465591ae19528b4ccab22d14c865fe8f2318454c7e00c80eea63b0af4413531586f20dd40cf9314a6370dd498cc449089601c298bc37906ea1dac3b7819f0b964c56177807099a320641768cd11ead4c4e15d841b063a208a988c41d0846068c1708070a4bf34bc68891750cb2197c44588d30c3e188492f51759a5e34448ba530f87d60fb4027530d905a39f2985c5cd034601c283ec62320f94c260c88174a60f4c0c3758f491bb24c16227891ea607248448e84511bb1336666c8cb6a60348643ad52ff8546205a97ec6110cfa1ca2763c8431d8d40ae483902aa5f72ddc0098011002a2aaa97cc33711952a4e5028a92a5ef1b4492952f5926224e461e52f3804e00943af4ae395c62da44b952f180c22a6442352ef81c603ac0bb5255a4aa1aca54ecb6b002600540088a9ca3570d048d552d186820e941c552bf833e03b28b7d15307160e3411e81031779454e632916f183534b626391528017002c6965235801648d291bc00b246d48f6005923ca3fb002c8fe4d9580163652928c00b24a133860058ce0a067002c8194e578016395a707c00b1c1d368e0058da2892b002c24a50df8016437a72ac00b1ca938e60058e38a147) (ReplayFast.packedGroup 6 0x17a429f54758d02502c3235473843e0de2a38c37906ee2ccc3b19456a8df014c0a7546d844e4c543b8546b8a6a199a9f3c70927cd51a644a832d11894f560f582fd05964f52a33c3ef03ca052aa32c30103e21dd412254638f3651861d588eca8bf185454152958b9a3eee7dd84bf033a32ec0384fbb8b9a0ba47dd8070a33b22248ce5183a52a460aa2ec7cf25f14d76440873d26b9516e0728376a8b31afc351545788aa114c03854558d661abc0b5859700e14f5612293d504250f7e1f083df009d06fe39981bf0e51514e48489071839510e7319443123e2474376c6ed247951466b08b3aa89f0b84161544d822e0732a25c45706ea247c6d582ed0b9a21baa24c6e71f69511e10b8374a88b248448e944390c648f2a20cb2b0e6a3672a1fc04f0aed0ae615c8012a87b2804204425784ae09243f9543b8842070c0bb5439888a110c038543786823f62a1ac451089e01c2a19c921123a11446ca54318b0625e2a17d3031cc6113c7a543f986ea0fe41bd542d8a461bdc621542b912622540085429a8522f5c3d48c7aa8531e6c3da8bd8a64f320c3da8be080c7018c9934cd180c63342985c06326154c3e031930ea623018c988531580c64c5298dc06326354c1e0319306a607018c981531780c64c5a57ec06315f9002e031800aa46b018c91a523780c648da91ec063247936560318d94a343018c8d0525180c64942670c06319c140ce03190329e2b018c78a4e5780c6395a707c0631c1d368e0318da2892b018c24a50df80c6437a76bc0631dad38e60318e38a11f018c8474ffb80c63fea812c0632049394e0318e529fef018c7fb500780c6401a7fac0631fe9004e03180128023018c008401580c600527a5c0631e9521b6031886c9e93018c7a44f5780c63d5a7dac0631f692b160318ac49cc7018c7314e5180c639426ecc0631bb136360318d8c9c7b018c71e4e5980c639626bac0631ae938fe0318e3e99af018c66b4d1380c6344a692c0631a49013e031804e80a3018c0284d1780c6345a038c06300e1334e0318cd2996f018c65b4cd580c6335293fc4210836070c93f54278f36083c69482db06c550963e688970a6e1e52a11c7350f361d5aa10c0630dba1b64038541f833649329a9c73726a55076175822ea837018c91e891f28330bb41bd511380c60054889541780c608948d4876f0b964c52a0acd2f197e4fbc46a838ea8271cb439885c50c254c660319318a8230bbc176837ca81f03941f28376a22b018c00a91149f4724f449f8c38824302ec0904f2d83963e8a6e1cf2d223112761d3823d0f3e1cd4106875b14e229ec6978cbf12be27ac5a7878107160e3c266827506c60d9c2f081b305a612740c589771b85458e8b1865ca81b191c325867d0a21502e03186e30dce01c2a04c8f9120631e2a03c8f9192950164138821062e0afaa01c0630026004400a8a5ca8030c5415f4cd980c6336448e53ff986e24e464753fda5ea325a9fdcc151272309a9fcc06312622bf45fd4e5580c639529fbc06310ba3d6c70753f187e2236c5f988dd17da4fc45f493f58fd223da9f9c0630a1643e43b4876f16b617341768070a7e34b9c5fb852310fa1e8c9f8877b00c60fc49738bf714fe36ec47b87df17e224cc5fd8afd17ea4c345f586e50c86247449085cb1ae94fc61f8873517e21f7c47b53ef847a1eac3c052e787e24b9a9f6c52326de4fae78b865ea7d3006c2cd82c0a7cf018c2cb80710dae059435953e58032048a9c0c1c127014f8e0e593dea7c31ecc278854ea7bf070c35953dd82d610829edc2b510454f664408bf4a6e31f9c9b853d7876e2f8a9eac9b7135d4f4e11e823f04214f460f28730a79f272c746525d8d461a740d8925ca79b1f9c46553cb8e6e32b29e4c33509854f1e0e5872ea78b018c46188c1066a183c7a48d7512494f0e5238cc0a78320ac9dfc5fd11812dbe5b793bd80c60a3402753bb87ea3f229dcc47906920e4a9dbc11101094c260e080bf26114ed644a93b392662fda9d8c8c305ba0ce29d7c0630e3e078c7da88c6816b02d40af53ad853a203a9d5c24b052d4e36278938ca75311e49d3ca1715a624ba9d2c5f51b8d4e8e29193a191023a9a9cfc0630b3e165c0b5817300e23344043539d80c61a2449a893317ce2fdc3f18611162a0fcc1f8804f16dd4e6e0318689126a24cc5f38bf70fc62c547b283f307e20cbc027900922394e6627886150e6a39d49ca8a509fc71cdc7f1539789e2185439a85230f3a4e545288a7f1cea249c3bd53959b76358c3ab89110c614e4e03187e30c221a2458a872907e60fc402792410afa1364724539189e24e3e291938d8f3a3a9a9c5c6151cd54e263f186890ae94e1e5f2834917c520ee6128c1f1796308441d8bfca70b307c1068bca96c72d8c5e45383874a0ee45e45381817e05d29bfc79d0f32312a78fcbf717d62fcc78f8be8a3fb018c00891fca6fb18641038cc4a6f7241c77fd0eb1dfd01a61a08615020603441d48ceb13de27d46b18db313aa18cc35d8068a44b4894675537980c6004c00a801115514dde2a393758af615f42e18514a6e7013414d5371809a0a628c4c31b2147018c8514f539216462241dc83b1ea54a7e3d2929e80ff0ebc03f495b8682256a7f2c7f71fc934fe41a8d3e9143018c0c98070913f227c04788a0a313185c8c4517381a2)) (q (ReplayFast.packedGroup 6 0x15bc24594e10fd21ccc38284a903c605d400c851500de2c649cd8c291906324462f8c9518262f846368bfb0692545e30a8eb2a73724cca8b939aa9c35384aa0c9312a710cf605e833c8adf022c24984650d6e54dc2b7856d2a6a1ccc0c881e702ea4e0405e8395029937d66fa953f940a23627f8cff118522424648553d8692185494f553b861e0c74a9a88c6a303320c6489181192954e64998c92aa6f144c28b8019169554d62b485c30a2d54ce2e188c6aa5b01b403784668587157c26c851284af095c9f18013058654cca91952caa671d94a99552d8586095c9f18013297e10544918487061e0c7400d952d2a5e1f8c46385c30a2154b616194bf082a248c12b93e30026121c9fe42c384ae4f8c00983151b8e0b0c3b281feaa27313c6488c8b18da32545e293ed18253e966438bdd1896303c5e08fa518d14fb608193ec8587548c04582c3002e544c2b68647067a52faa89c2571c1a006ca898510aa572d9ca968c828587095c00d82c32a561d94a99801302e2072c3588e0d0b2e0af428788230f8e1f644515533863254c615b81feaa570b0c12b801b0a2a1194289806f0d5e072c0098dc7056e121ca9587e90fc654bc6f58b22aa5f1e2464a893b18791e264998788aa5b32444168c94aa57072c00984872a4e4ff2a94c3411b4d549e35b84151249547e6f593fc8587095ca8f876505863834a9180130396548c9ef8012aa4b23e44828c28aa470c74a90c31510450b0e161952303965482a91c6b102ca54860098dc7062a07faa8fc01b0a2a1194a89c06d05870b0ca79c1cb03861ac2161c01729e5095e12b9513058615b4046801724aa0cf4323551daa1203ac10d8070867b064c0ba42c384ae54743b287071fbe0234047849911c6005c92a817511be239403582c30679547604682570036005c288806d02ea4952a8dc56d0c8d54661a18df4aa2f32346128c7f192a2f746078831086634e2a8acbf317da2fd49b78be8aa27006ca72858f0bce17c4a73d4e70a1d54460a6814f033203caa87c73d0ef9543662d861518d1542e62c873d18ad5426a2b9507879e0dd2a82cc1b0c2a3062a79c1750d6d1e3623286b684af023c12b9255083253cc3b287db0f861e32a79c257003653cc3f185110b7a5392a81cf2f14ea25743ad94fcaa0329d44ae94fd29ff3cbca7c54fd98fa318c63d8c4529f7148c75154f98eb63f945fa820d17b553ce38394f2a9ef23e44808c90a9e7095c92a841502d6006c357858f0be6179c28887cd00e253dc49194f327f953de047808d11ca479c24b5107a20e323aa7acc7d110231ea9fed4b727f953ce24288e6a9e3323c7f28c80867b07fc1cd88e684af023c12b92550832236c19e93a18eca1f7ca74433d8e0e0cf28e1c3eb288d1e3e5b38c87191a31fc63494ed27410cf612b878f24aa10540b58419011e023400d80170d5e163c288807111ba15b42b787e90c8e0cf410d80ed11be470c24b54eb99062d945d28c8b17c2304c5fd849d8682127219ec08f011a0bc419e84ab095e12147ae933501d91e3e12b808f00361e3c3ee87650f8a1f7c28785bd29d553be6348c87191a53b492bc88124ad4cb66278c9518da32449968c8aa9db321c2918c4aa9d71adc20c94e991be097c0ff478f84ae006c28a84650a26170c2af87d10e0e1e3a797cf2f18fa1cf463d478d83fe0e6c12f4789926a30e212bc08d29d21d943c492550a16143420c841502d607fc038878d04ae535417883310fe51e26a7487650f121c3c2f894eb29da1adaa75c6b70f1a10640ff4789a9d21d94a7587890f8e1acca76c8e708320e6c0ff478fa63a227c2fd4789a9d61d9400d850f0f1e16f498e86b5113e10643c481fea9d71d94047801b11ca1abc35988e10b1e106428781ff0fc2097aa74c01b24aa53942c786ad0bce1444a73c56d0e51539638386aea9c70dd41bd83e901dd538664a8937192d537e1a0838a8f1f1d9400d850f0b7a170c35a85fb0832150c3c781fea9bb170c287520d82d6067c210508ba41a25fc23f908aa9b733f41c554d99046213c7da93dda6324f72a6bc1c70382108aa6ac319092d534e0e080bf0251534664586bf18e1533e29186150a9e28ac4d654cd80da01bc2344477841a0ee413c447588ea11dc65851b3951a29fa72cd1b31cb1532e1e18dbea99308ec442877ca98f170c2e487329dff1cf477f54c58656530e24584c0a9830cdc3e78298a6fb13c46dd8d631c8634ac876863926fa18c232aca5113de1952a5fd2551c1a1adaa5ec6db21be24744298d95032a067ca5dd2550d6e383432554b9918e230418582dd0fb60ce28b4cff51f6a45a2a5bc931126a30eaa5ac4fb0af216ec26f54b380e2515ca2d54b1842e4eaaa57c77b1ab623b2a56c5c928ad38a63088e28a95701343458150a94319f4a5054a986a225faa53c2191a455296110837ca06f056481b54a381d240baa50c7c727e5527e48e892108b63652a4ec3d90741526e0288290a1af435c31a54998e661c2c30954978c261ccaa4acd751249524e18788c6a923160434e548f8bf2072c18e8012a91b232446082e90671522e4d9896ea9134eb420d54878336079aa42c0150022004c55b548392c6012aa40c1a105da51fe2e68070a8fb068407745d58aaa17542ac547b809e15f2a3cc0710a1a190a6dacdb5026551de172833a8bd3) (ReplayFast.packedGroup 6 0x54d427091590396557c3798ff108da1e5c92287e30fa23cbc9598c952302382464552b39e5e54ac7f887891266122c3828c2518fe5434607834924254916187831d118e53828acc257225b119472480191dd71ae42b7c197038605d212bc2570ade4acc8ac87652a4644b4775850527c6142c2869549248a0224ac287d70f8a184c4518823056a01c4477919fa33e191aaa4d52319e251543598089056a105441182f1116a1e1c451512da25a113c228841300e216f44134eeb8ade4564a9182572a92072c77587dd2b093baeaa481cb0ade4564a9182572b0620842fc8eeb2b0955262b791590eca019c35785972b06455cac35539a6320dea8acd2b322b255949f192b32a9e54e4922856f04ae552427e8aa92b0a1f8c95c5549a2d65522aa7d3e3256615bc12b806719e2515435986af056a10548b589231046021c044937927be553aab2d2b30ade1194aa4c82708321ada9efc7e30fa2228a959c91d25664f7c282825727c615bca9195492a461acc3578fdf02ea167403581952802248c4118aa912622a9c775c7d71dd54f7e2b792b32a46095c9ef81cb1fe60054008924f0fba1f6400e9565123a4de2ab2c1cb002224f488953df8ade4acca91825700ce493c3ee87d927be3f7c48e95649fbf3f7c008556595522a9c49e801ca49f560c927850ea567247412b856f25664f8ca8d953904ae4f8caa4c49911be5612a8dc6af0d6645ac19e951aaa73548c2b754f3aa72325a959c46529e63b449598ff30d5d4ace2329548a49f01bca024ed1863a20822b7ced10ade45664918415089e11448ac80708adf095c2b787651da24acc92795650a0a52fc77b81732b0a1f5cab3556584ae15bc3b28ed12566493cab287d70fba560c9a69567002a1c1c77b5567a5722aa2ab2c2570ade1d9476892b3249e5576ac28ef6a567023c18a830f1c1a4d3435b8087082a05ac2819564a48b00442f8934c9def33c4ab086ae9da3247492792b32aba53842b792b30a1a142c282956f249e1d9412b87970fb61f0cac48499063a0c3c0438ed10de63bdc3829559118e191c2fe871f0186037492283fd09861094ab34ef7a8ae3bda768d24f1da21262ac4d56f249e095c245958504ae55bc2b792b30a1a1abca5f8e0d0be6179cab081692aa7479c0384d4b991e31346448bdf18d62f0c39e88810a4601146a554e798922f6c6428c672aa62efa959d56f249e15bc3b2846d0f2e539c24c808f1c1a56243eb87c50fbe1f7402988f111de237435786b70de60cf4a6992b3029a544c4998f38ab1f32446098c8b1e462f8279ccc8d184a31a46078c8717ba2fdca7683430e7a22041d38f38aa7b2fdc5f28be317ea2fac5e3953d17e5562692794e70932023c706830f063a55bc2b7876509c21abc35b833d256653843798ff10f2e1f643e18705118e17f4ac4958d9262324462f8c6d1916313cac5c61526b949166478c4d19122f7c6088c6b17861cf4922558998ba309c6478c4d191231ac5fc83430e7a533a990cc2126422f2aa73d56f249e095c24588df2b0a539aac3c7d929c15616383801500224aee95d9378ab0716f426d850ea9cf1abc70685bd09b6179ca735153980a454c5e95581a8ae0deaabfd1c9198155be48e956eaaf7309c5fc8343081555961788070aaa7148c89b5551aa0a305460d8bfd182e30845e584a1175d540e62c8c51180630fc62b8bb527da316a927c08d1c1a53ca703c343084e102a2b7c25708da13843cb93e32aa652fc0b984151246558435786f30ade121ca7b924f0e0e00549bc8aa514d6236c7f2936914e22204703524f8e0e55422b7c56f2aa6095ca5f81732ac21abc3798415124605ac20c93e308da1384abd849715c20c3c04384fd0a0201c4178870527fa236ca978f2f040253dc3cb87e5118e08b42fe924f2a0631b46098c4f19162f845e29245847a4912a81d503126a2b54ab2557d910224baabdc48f0e0e55e69bc9577926a4d9aab0ce0d09b60222aa9c91d0ade4f8caa994e12abb19fcaae53d9a7b22fcaaa9c56f27c6554c24c831d1da20c3cab055759902323c64b8c4d18d632249d1c8312745559e4988c291922304c5fd8c6d1916313c1a483ab1102148cab38364aae332446098bfb18da322c5e28881170629cc4975553aade4f8c24588df2aa615bc97e9570aae7148c7535571a2d61abaab7c4932adb237c9fe556b8e6e308aab4c33d297d559e8ba89e0aacb24bcab1cc37110230d2ab0d5592abb52fc19e91bcaab31c6c4634ed1811e3b42aabc4d90a7d53c649894f0aaab32444408c8aaa4f31146048c7d18f6318c9f68bba8f1b0fa41bb456f8ade1194a93878caa9722049a7478d8f1a15bc23294f304ae5554aab954b2ab2125caae955f8e0e0052aaec40109c21454289806f0fa21fa41158f5d29d61c1c499955b80220072aacc8df2aa9555e3c6955508ca53cc3f1851329ca0052aaac46529e6552caa9c707002255469bc954f9262444aaa6d2bb1551552e23286ae994308f4666478d8ade119418e8487061e1adc20a89230f192d2e5a58c11074a30ea5a5cc9b19411e36a9a88c72a5d15be2b7846529e61e34a728b4aaa931adc5a5c01500222d2c28a554786865516291945eaa8712a4399456f923a15baa9dc9051202308a2b7c08b08ca095c35b833d2a6e15b4357831d2a6a13843cb953b1fe2))) (q (q (ReplayFast.packedGroup 6 0x3014617846f22a5588e6008e75181558861a48a82a50b067c942561f80d605a404382beac3b522c108561b86923042b0cc6151d5d02ee05d803c9973565c65c561781a200a2b0ac7092bfd584e0ba82b90bf21ad265cccb929c158461d088e6ac1f208418b8826ac1b0eac1e18baca57300449bc80132571582e157960b010d4ed69da8bfaac17091c0ff5609981e2fdc1d58364ac0f31b462f8bfb1b422f12b02c08b114642b2b01c2af104558060b78084abff1ad439581b902e957f61108374abf71cbc0dc81e6abf324cc60755f7926630e2afac32b097557ce30a921288c7118ca5f90e70c8d56e62f98e0ca3030de41bd952d09661cca65cccb92b7246041ea55f1982a11cc5fe55b9ab324ff4adc913522d615b4af3c1dd245956e665c95b92bcd57b6219840eabcf32e4af388952856224c95dc0132575579e65c95e70ada57b4283951b1046191caf4859d2bde57ac1579584abdf0ae441155e18566209aadcd5b90fce01b403785bd2bc2573a856c16502de42b403855ed88ca2082af5c071057e038404355e98d5e439c35b55e7a2d61fc44488820abc31adc7f38017280942b68568084a70f31b46458e75189d3cce7999386abbb11e460150e7838a0cf265cd59719710a0647187f107a249ac14083a099731e5c8738cb90ada15a43e687e72bb9570e6408c8f17be325c6088c892b863f92aeecf2f0e0a5664379953b09c24ff439981cf03ca577458d8b611742309c6408c8f17be325c6448c6b29e220c44408a711d4e35746978d190a4e14a4497916d101e448420289490c42484aaeecf2f126230a46418b1f16ca2e946458c9117c231b45e28881079623b45598ab915622aec6dd8cff1aba344492f8db30eb62d3c49785270a52099c23e906d221604da65cd0e70e0a5664379953b09c21e5c288806d0b865774af087cf1e5e4ff419b88c710ee579449894f1189a32246358cb914e157966278c8b18da575c57395e392c224baaf0c7070e121fc49fe912d2bbf004cac2512d913244b2aeec7071c1a1c2447187f10d6e4e0479c928d27f9575e614847918255756aea84792bad439eae795992bb12cde0a88b3721ce0532aedcc29189e322c64b8c1318da2f141a4847915ce0edc6808ceaa00330a464b8c1318da2f141a48479200249846754fe3926232047f18c8eabb315b42b48728abaf575c60f55d5abaa3022aebcfe3184557566068fff1fb5573e8b585110b921abaae5c20d17f5565e48e91818db63922896c32f118d3ce6008817488c71abca8d808d1c1910662378c3284af13843cb846d04ae17242318f392b2e136c26c912d2302572c3b284ff0a0a1f5c3e287df11be227c02995a72b9e005424b8f9b08863d7438386b90bf610642fe87210e4a0bc425588dd266a45444998c5f189e2f846098c6d17f62f141d38b8302062bc28a8cc8718962f746348c0f2a1a45445e055d1aba221f443d8c84aba7321c6258c691dfa3232ae8cc8711023232ae7c4872b56113ca9755cb84ae1b44ae555cd87ce0ddaae5c4632b2e44b48c084d909b63ce412b85c90a2e54d43f187d12b4e227c982952f090e0054adec7070bf5565e12b85c91e7256f43b29596ab7b095caccc5c90da21452922c7d70fc6144279cc46304ae4914acc8f3929c156ae18a830f05e13ce6922876508c63ce4896918109b2136c12b85c90dae01c4ad586b90832105417888bf2b7944b626d88272a4632ac20c86b9039644b2922c25708c656ec92294e0ab9332544a18c3cab8f30241d58bf0a48b095c3689244ab8b0ad44135245a48a118c12b95bba60a335a922c2570b92145c3e684631e72136c26c95350ada4914add86b8ab872bec79155c1a00256fe4988c5f2b1231b2adec2f1292622d42fd8014ab774ff424293d12b6e239a922cf392a6a072c383924500293ce612b86d11e7156e63ed87e70a2146060e59180a16f42dc63155b7a40a199aadacc6d17f6304c5c18bc49e73095c79c8e48ab67548c15a8823104e56c62ce88a2ab5f071c8fe55ad87fa130aaccccd72567113c86f446384ae118ca9192b32b31565e3689156a567006c2528ff30396005279cd5971c9d3bae35388210bf2228a704c66711cd1c560de8730894b00642cf8eea88c738243b282570b9211b43cb92b30de6072cacc84ff2a7656b43eb87c50fbe014c46e87070dae1c6436a8715002a01c418a830f05e256bc231848b094a3ce499a89332ae156be46f9457092556b6acc92b304ae1b54a7081cb2b571c1c38b9493002956a649c89371871569e36b8070ab4b317c30a8c6ca567095c9599598ab470dec1ba83d301dd568662e8c27191e31ac6448bf90c2a330439e83432391567ea8493fcab230684ac85549811a5522accc2570da25662acecc1b2b37040c5d75515aa2a2fda9b7cc91189e31b4645936f19295666704876504ae172472791572b2f1f6436a94e0ab2b515c1ba5593895a1cc2ac8c1a306f556267668cc0ab0f0d2494f556f98ba31ac6088bf900d22f0aab2c3d306f144b62fc80149c13382412b912d0d4e3b440e586d11c92006c7f98014a25b095c368912caabf0b84413442d886610b45f34e0984ae1b447045493863a524aaa7d45706ed55260478498a567006426d8eeaa30302340e18e0d0d71382612b86d51c11456630a8a449c13095c2e485171c92) (ReplayFast.packedGroup 6 0x559a7d1c0eb0a1a0b0e98c80710836107415a82ad056205c4aae409d81da095c04e85c91c92393c98c87dd0fb210740b986d51f450276161856d0a261d94076825728e24d3404e88f50d1a3d1204ec25701da51c49a682c30ada144c287806d0eca0274a8f47f38e0e57aa161c0ed04ae51c43f985132a6a0b0c92787e30fa24d346f595972ace4c7444f95bd25720adc20d84412a5d493e3f995950a2a01bc03680ed1bd6095ca38934d249e4ff4220841b2c2a021c16056158882106c9a681fb013957fe0098255056e1e1c18f524f81da095ca38924eabd7004ca988ff9061a231aae4c01304a654c2acac7f30a2a01bc0768deb0a26095caca87e72b9208ac0fd841b08824ff2ae4c0ed04ae51c46f5934d0fe61454aca85132a6a572403693fd245a11040f295d9083603bc383837d096e231c18b88a4ab934c74aa6559581da095ca3895970fe637ac1619535269a1fb4ab3931d042e227cade9594ab2f05c438486b0ab2b54c412392b88fe703b43b287f30fae3d746f5952e8fe71d940768deb0fe6425ca705531aa62004a3f9c0ed04ae51c46f587f3269a1d943ec850f00da4ff404ec441240e02723f9c0ed1bd6095ca38934d1f461fcc7a193fcaac34c74044952d9042583c4514fa38eca142498c9539083610740b588a101de0ac49038fa3154d51c62de846526321d9420d841d2a7205cc45082b505625582076d32d2b2e03b224ecb3916f2307c5e58c21093a2ff29dad61f02454e6eaf486469973508441dc8f12bd60bac1bb40ed9972236c65c94710cfe46f4996959901da1f8c2af40ed997251c433f91bd265a5664076855fa2d657a2076ccb928e219fc8de932d2b32095c27087970ad21fa4283952d2a5e157c46f96332bb21ccc379870703c6079495c807101da0c9c00b825d2a4a4e6c79982af063e21dc9da883b1916320c5f08c132bae1cd410683a7125e3bcc569483b926620ec63f8c8717ba31a46078bc10e6a08341d3847919d63bcc4f7552da8e2141c65c867f237a095c07580712a5a0f9ca2b84bb05ca0dd2a96ccb928e219fc8de80eb265a56649998569037d51c6a388cb9265a144c3e887e90fc615b423295351c9213843cb952d0abe58ccaec873303ca237c78395250de64e6e44f939b2bae55c2a96ccb9265a144c3f1952ea8e332e499685130fa21fa43f1856d0a2a01b423295351c92095ca9687e907ce5764af486b728e2005c7f3552d9c92119428a806f00da54b419f95c9045607ec0fc8017104e5854aff889f0e0e0c7c95c532da65a52f49968cb90fba393c48e532da65a1b44aca560590fa1e0aaf5c8f106f15656996850d19721f743ef87c50fae5654af596050cfe584c323564d9266544ab02c67f11be3ccc93e86130c8e030cb0286b30de61ccc38281e51f4a24cc6458c4f17c231b45fd8c132c9a2f12b27cbc719c62f8ab26c23d008a0e9c0819296abd757ac65c5613abd252fc706808d06795656996850d19721d94b0983e72b29584e9968cb90f8a1f5cb098f07226a5932783d60f24fa3c1ab09ccb90fae1f74996850d2c263834046964da97e0cf44778646ac27167430988ef0c8e4ccc07581bea65b32e43ee87c50fae1d948ab8e4f2c264cb2936d26d08664552996c06d0fba560c72787df00a61f143eb87972bd21abc35b88ef11ba237c47886f327020534a89932d2c9724cca86532da65a592649994eeabd71f5ca9755c9abd20deaacfcc7b17b230d45958bf29f4b3e945fb54af986a11bc605518186f60dd41f680ee9973460436a91811972538436887d91c9d3cfe11e8f3e9f473e8cae45181923a4602833cf2320cd493e3c38820a30332e492795eb29c21f0c8c094af2ad2239aa57ccb929c21f64ac19641197253848c087c311cd461e6138c8f17be322462e8c1118d60d24791873d0c2a43aa8c0c8e51972538492791810a1a1f0c3ed87d90eca13843cb959f27fa52bc6478c8918d631342918ea3150a28ac6a5854f0d0207948c354af9262322c6368be1189e2fec64888810e7a0f0429194aeac8f22fc26056458d024ccab21cc4d18ba31ac440873d269d460665c94e10fb2143c2e195830f8657ac9278ff10eca095c8c093fd1fa61bccac68c27191e31346448c5d18d62fe41a1873d2a8946068c0833d0d621c1c9fe83cf2c860cbc46391891ff202ec1d05643a14647f41d05181aaca1a448c05569aad24bdab20c7050d5d58f61d1837c8abf15a42af856d0e0a1cac33381e327021aca05fc0bf007957ae92795eaac3f07240e086b0abd702347069134a49f32e4927850d29c21d9412b963d24fa4ff495d88232bde587c35995eb23ce0b8419a871f097d57ae15f95eb065e556432352bb912a50ac95d561fac3e3fec1578f38ac7f05a4359563d9972493c28690ad29c152e6a5c8822a15b1c2435990ad037222cc397524f997253843ec9583249e20844138893226a0ae2b1dc0e728e949f62ce927cac730abcb1bc32705e142f685e8c38ac0b581419e55fb8d661cbc0c895faac6b0f441ba5613ab06143c9278821104e583c03680172c260234451549b87ae0044126928d0656044ca4d54e58b3a5392b19c709254558c66328eaf177958be94f8ba88553103c20582ff055157b647f95ecac5b4174575562ba2ea2ac27e1c1951f8558a667f93eeac4f148c9f756259836)) (q (ReplayFast.packedGroup 6 0x3f0477b851700de08ac9d094f99e5e539ea288c91189e317c645954b18d9514649a8c33185a30bc61a939918554e8638f840129ee1bcc19781e51eba231c43b88df1e5e53aca808ad5125e551446b966529f24e845388a791a5e344451594e72cc6235ca285665988a318c78d8c7aa7434e8462c55459e5e5514a7c8a7114f234bc4bf8a2b29ce4e8430a966397a631947918c04aa8b311462a8c632a8a31ea77bcef70802006c270850111be01c4b19832903ce591411694eb05e224d42128c33186e2ffc61a8bcd17ce20c41d38341158d59869cb8c2aa8a342ac1c296229f83136c35b816b0e121c1c00a87d71f8254d447787329f831f2c3f2801b0cfe140446f873300e2097445f88b31f8108c604e84db04621aba7f1d65f184e325c6408bdf17f251447f1565f926223b46148bfb19063e8c794565d866e0f5c25c4231813a136c00c82312cba1adc89a928b1245590e3cb84ff0a0a1f0cac6d58d191e590c644565da9c208c404e84db0032095c35b91351fce4a2c0c8965527f9596e0619580acb3317430a8c6a9d1f300c7478bb48833106460f5657879e0df2b2ac707097e0cbc00a428385060c7a118c91d046158dead48c93127630eaac5d3ff127230ac6168c2f2b1630d293ecbeb041a2f42145d27d189108c604e84db03d21adc0b591350036095ca7093fd2b0a0cbc118912d0b861c7ca1c84be846358dc382801b0de613843cb828b046213ecac6957484635384ac293fd065e08c412b9633a872106a145d63700365614a7093fd065e095c27e85010fe201c4a1c9633051612eab1bc01b0eca140c0389633a7fa5614a1c9532abff10e44ab55c982062e5aaaec4432a670ab4b1b54e9982211cc61d53a3ac322ec29d0cc5f18a230fc9d18c56a4fb31646428c67248b185473a4fd5841a2f7a77bc30b04612ab6185841a8fe70ab420d4231855a0c5ca99807083d344d493e960f0029027607681e9123a027467886af2c6608c4aec8ef71c1a45ac46d82b1011e4e82118c0ed056a16f492282572a5e55742218f7c813b03b40f4891d0fe6424435b816b226a4d343798401013a095c270879729ee2ab446d82312a5e227c383870500260adc20d94391faa54ac79793b50fde15b428394c7096a0c7c12994eb273a24cc63f950d181e0d0490953b5865657227eac7df0fba143446f805311de23c407994d3029a59347d2423181da07a4270809d123a1fcc848934d155a236c89a87d70fca491403785c3046253a415b8b238e0e004a556c797154a2aa4499801d0fae1f8c3e5870514d62a8c53793a3156d1fce12b80ed276a07a404e8aad0fe62c8c9a69566955b1f5c3f1924522d6144c2e1934d155224d4556867f1faa485aaf5cc0d18ce256c5df54e9abd6023ca74555d8b7a49142ce80872aba208a3f9c0ed0fe657fc12b80ed013a16f4356846522d650e42b686472ca7067c91155ff84ae03b40f4809d0fba1fccac185bd0d5a108ca1c82b511de488c0cf8da2aabb228c9ef87c522d5547ea1c93fc83d3095c07681e92a3e24743f993fd0b7a50e2a8fcf7d124a547c678954caa3f3df4591934d226a55729dad31d0d5a0a02591c6ad08391fce35b8417104d07a648e80ed2ca6424435b816b226a1bcc9da951f2bfe07a43f9809d04ae13843cb93fd0e0e1c1400982b7065e106c22180710b86231c43b91891646098c3f3957512622c7c5b28c8b18da313c5fd8c9126ba3bf429186210c3e2a1467f894914562ae44b285552996011ab29c7f32bb2573aae4c247063d56e65ec888117b51fcea8f87652bfe4ed407682572b72424435b91350fe60ac420d82e72c82239cae496518bd617e446347f382d601c42e187f2ab731abcb198e0d2b720ac42f3841b05ce231ab19c6af0d6616f4b0fc16b00e158566068473186d57fe0768ef721224d3489a8087123a5612ae5c03d007e0e8c1d583a1155554c63e194e0aa3f547c07693b50f9a573c8b59135013a1f3c289934d2a62144403782310e0e0952acac3a7008a040c5c35531810e561491b892484ab54c412a8012aa4f0ac40ff551f8f864ed648e94e0a6df0d0460791b91791360e9b78d832c0d4b0e1a0929ea49f24cc6434fa3ab962f827c0c2b100e10a0615e8422813b03b412b809d0502172432094211bd74c643facf812a710ffea938c7e85030274140867f237a038c07582572c8a03b41ff8deb0fea45ac28895cf226a01bc2e187071f46559c3f2822b1eba06fa7d1c013056e106c22081be8feb141c3f1924e87ff1d9428688f126350a0604e87f50ada03b431f8fa32b9e14442e1806f22d644d49a68deb04ae591433493b505024b0ca7087cf2a3e08ac599837b08820ffaa8fc707002644b49fe5471986620c461b52c384ae027407687f50ada18fc7d186692c8a45ac9a693b50502239a7d1c7650a1a54e23fac09d0c8e038c075933301da37ac12b8fa305861fd43e6916b0a22573c89a85c32aba1c1caff8013065e06fa3fac25701da02746f582c30c8e3e8c071947122d61fd4ae791350e0e4b0c10b824b2a6151c632380e301d6141c98c807108360ac496142c38c8e3e8c071933328e20b0c8b587f100a2573c89a87072a3e55760439584aa3f085c00982b7048e0cb420d836f05210b0e32380eb0a0e0b0aa38cfa301c603ac3f58507249f4c64038841b0562) (q (ReplayFast.packedGroup 6 0x190c9bc871d2ce7121c9d0562bac3e1f4c37994f70fb21f6c09d87972b1a58ac6448bdf189a325c6478bf918d6220439e85231dfa29fc6e08a8d0da2190c325868101863c648988bc311ae1adc1df83650b02244c406562b8f2e1bcc4988c8b19222f846278bfb18da22041e085232c5623b2b21c6d10c85587e38287d29c03089c3b849d792ee275c19247d38fa604ec3688d7b19e21abc321864b0d0219a489895c301861f643ed87971262322c6488be1189e31b45e288810a460f2c0228efd150a36cc5158e00ab871dc4113821f1142164c553554d91023c62a9bc5990029456620e8421062a0b023e9c7d90fb604ec3e993fd22b24ff43e98cf10fb21f6c09d87972c8254c4359816b2a6d36d64988c5f19162f846278bc507820114a6580d11b6954de4728771040254dc113821f00e2164caa65537aa6e4044ae0c8ed157233fcadfc9312b1d45667e9860f28724564ad6d61f0d6554de6448c5d17be31345fc8c1117860e9c1a0823d1b3d54c633a91c6a7d724d46484e0985d611aa3e9c7db02761b4c36b807127fa50e48ac87db02761b4ca1c86d700e223943b8821d044e2c8470496730842121c0b986ab0fa6590a8dfc6092b2545664738771090a089c7604e098da61b5c0388335287259e43918675090a56b23e9c4df0a76095a2b6cc891d46323a09dc0ed11b604ea12bc01502e21ae209dc09d0daa1f4c09d809d0b9203b428b87cd29c104eea9880ed813a1b5412b87d3013a172409d85170a2a00642b6953508ca03b435c86d722b1095e3e9809d0b9204ec28b8e090fd24fac28a953508ca46fc07682570d721b5c0b880712b8a227c2fd80152a5e59b4a9b532d8442538a704c09d0b921f4c09d851501da1b5c23286b90032145c2b695351c1245660ba81b90e613826a708e09013a17243e9813b08ca03b436b80712b8a145c2b695350d76095c27087970fce4ff4a1c93d1066a12ec1d19159079e5704ae151599e5e56fc62e8bdf190231ac5fc820d22b1382604e85c90fa604ec23280ed0a2e15b4a9a91bf11ca199c35c920527a24ff209dc09d0daa02742e480ed0fa604ec99684db09fe38249f5801904ae1ae40cb817500e202340dc952f282623d425e82e7098159ee47794129c13027436a8e08acf31b5c39192b3a3d601c28a8cbd318ca319c602823d2a1d3826a70813b265a136c07686b9003202740cb817503721f4c2e4807109b2006c3b282570f2e38246558cc7116a0b8425f93fc9c131ae40cb81750372022c04685c900e21aec270953b058e229470493fd066a130417883a328ae568447383d911da2acc6b189312c0d38262e4819700e24e04333872123ce4ff26c1c2dd097504ee09d87650fa603b404e85c909c238243ef87dd22ae560c00c84d911be1ae40cb817100e25714b3b92b3032e0064079889f00a61e5c46e94d32a5e54cc00a85fb0bfa1c84392814922a224cc6c15677a6324602704c09d0daa04eca7041438e4a12fa09dc7d70fa603b404e85c90fb2560c287801909b21ae40cb807102764accb3b413b8eca4c64a9c95a3263603bc0a1813b1c1159de3e9809d0b921f64ac180ed0d72065c03895c50fb61aec12b84e10f2e4ff419a94392ce612ec47292ad074656fc6a5567597a208f46015673866a50e425f84bb03ca0ff2b38c6092b7959ae1108378acab1cd45735643808200f43334ef7845a1f4619a943905e103b604e85c901da1f4c77b87c50fa2145a77bc09d0b9203b43e993eb04ae590c28b85150fd23bdab21c0ed013a17243e993eb04ae1d943ef91571def006c35386d50dae1c1c38c95452a5e01c4a96889f1ded4fae3eb87e30a2d3f9ea1c841e9fc73bf429193ea9def0c9c46f84bf04ba0b8418f46a9982e2f3c6238c011e7e30aa076c09d0daa03b2118c6a9262103b6a70809d0b921b5c038871901da551438487d30462095c270879706523f9c28b87e71dee4ff4b2a84c128ae10941d18fe29fcf03b411887050de6590a77bc09d0b921b5c03886a904ae48823e9c6d1013908c6076809d0d4e583caa240ed813a1aa42e48257262203b204ec09d09b6247411886ae858b19fc39642318fa63bdc04e84db03d208c412b82c488c703bc59942c588c6136c00c82c52a6a3f9ab26cf2f2cd50b16aa284db0036006427f850305893f9eb26952e858b023c30987df0f8a593444f86b71fce01ac162833f063e237c12e564dac9a1adab33c3e706e959367f38fc1032223d439944638a0a23bc23155458e0e1c2400a5537aa8a006c11687ef09f654ca7c6c4411f191f4e04e84db0d6e05ac89a8ef70de607a4118801904ae1c1c38280152a5e54dcb3696670fd21f4c1f8832b098212ec38e81e5084a4fc47cc928d2c9a59bab33d52f2a8a006cb36822d2a6613ecb33566f98b631a4607895b178159b622083e72cc5545e6488c5f17c231b4641951717f559ae53a895d0eae53f2b32d6651fb62fd2b34c2e70835599e46d87eeaccb3f6c8498bdaacc7106c18584baaa971c7425e52ed98922f6c6338bf518b24bb45df55458eca140ca99d4392a6601c2a9bc5012a0358cc1568070a7430cbc25f4fc19f863f9a77bc91d013a08c477b84db0e121f8c3eb8fc12a6e1ada7e0c67f27353bde04e84db0e121c1c00a960f0e0a095c11887cb0fca1f8c3eb86f3003613843cb86b702d6) (ReplayFast.packedGroup 6 0x27442587d90fb60db43bf879702161dc41008227043e50142cb859f00e233dc5ef8c4d184e2a9c0b480df018244341cb837708aa4ff2886c0f7191230444738349047a04545e1804507662e1a67bc77f021602744258771044e0db410f94050b2e01c42cf8cf727fa24c41e794571552037c1bb4cf791ce50142cf85970e0601c2534c0eb2d051c0e49895a70e0a58fc554410b86da549404e884b0fb21f6c029877f0f2e44a46448c9717be31345fc8c2708660d0c9fe870314d223946358cf713ca36444ae96a1077e2f0c0f2810b0746148c7b3878301ee0994886814699ef2fe461383432c56280456a957b0812054c14e882310ee22cc44a892f22261bcc24681dd039a35ec39881170d2129a65fc8c27192e2f7c425962b08da24ac49488e518d629a41d183bf1786079426084bd065e0cd42349113032a1c24a264a698a4645d44f08cf689f3255452084f88e07309c5fc8343192e10cc5ef8c8916c22c6ca92962b0d26304411e8479074e40344f789f313e237044ff8cff15aa34d41b2957b0812080c054829d198e208c43b92bb0f0624bc0d385230a421474381894f14d15a864f28cf799ee34d2894c36d2a4a027442587f70fb21f6c3cb93fd27f224c458f8b65174a322c6148be1189e0d0c1e088ed15662ae45588dc113fe33fc65f8d1120c2570c4728c6d0a4644a443b8929124e222c41193870cbe457414e88d30c4210443c081af20d944a62918d1122ea45b45738f670f0624ac38086ff0e7e08ec03e912920d9552e0da954aad3f075409b55c39826575c67255bf88660d0c2044b4387820f2c5d542f984760be2085c877168502761b6809d02164ff2aa5c1ad026913e62aa85570b5e17fa085cff10fb21f6c029879709f2325c6148be11a960dfc1e788e5189e322c648888118da3bf467f8ab9150a275453f8d63192e1cf45b28b1f11da0f2c5e281e52186317cac686150e0225640858a169a972f846148c8b2b7e304caeb8a87076a08f44fb900c89f31f643ed8053114e1dfc3a3879712625a6c47284f9189a3224647888118d63bf467f8ad7079e3fc437f892f2b1a11b480286d110da192c32195e901c6570c3b886b306e6552a27cc931189a3224647888118d63bf467f8ad700a65a6c1e7837f184e3fc427c8d4b25ff1c044974d4b989a3224647888118d63bf454289d514fe358c2918b611636014c3498d4b025607948618c5d0c2a3f6432e810b869e03dc0a383510186042c31a898f09c625226a5cc4d1912323c4408c6b1dfa2a145158a7f151a148c39e8bdf17422d845e18d4b008a155c2d785ff147628bc4bb92b125fd13e64988c4d1912323c4408c6b1dfa2a144ea8a7f151a1cf46138ba116c23fc449591212b1a286431386d10c965914af485811a964574406883709f15a6e6138bdf191e32247f88c1106923c8c11e8479150e27dc1c5839307460ecc07b8bc303ca388c0a78675230d430e3689644a143169c0384f5988da3d62574ca3122411dfe3b080ec813b1f643ed836d0f2e430c3bf876101391dfe3cb836d0fb61f64861877f15d2325c6488be117f60f044768c8b1102313c55c8cff1dfa4282574c93115d232246478bdf189a2fe461386430d0222041a184330c9619a45e180c318d60efc77e8d3106c9430e3bf86d11fe22ba46458c97185232445f08c4f17f6317c1a1873d07823b4c5598a170c2a4282574c9311912323c6268bf9184e3174440834315d229fc77e90c295d33f6430a90c28eff3ccc3bf90112b7e24c45438c8b17c2304caeb8ae88eff3ccc6448c8f17be2fe46088c27074e3c8c11e84790efd0db61b694e0a4ab50e46ed4cbb888632ea591c5c10b9a1aba1b6c36d10961f6c3ec886110be21b445d816b27fa50e4b4f8ddb24aa32d48ac8f2d090e2c8a92ad43902d65a6c0e584872d42508435b9255002a168ab50c6f30f2e1c14ac6569f82d65a76ad386b2ad3712ec25f81df07f95a661a08be92c4e2f1ab4bc01305815a5630a84a0ad27313c2918c6c99af1cf49f7436d86da04ec3b8891d19ae0bac86f56918922123c009568f847a3c8c1a08d01250d5a36211831f02e2004ab45c22905d63b02b44d31908395a1e2cf84df104217dca965685a63a0af40ff859d10460c6c451436d86da5382b41d4210c95584629884deaa4f1acc357816b0b2601c29acc6bb26b13e3e0b98cf11b6b4884ad34b3fab4e15c23e9c4431f1e549a2b8c72f0ae21cb21b6cdb50fa64a243ed813b167e1dc410f825b2d06072c0e487111e5a0db4b085683a5125612aefc3e529652cfe944962b167e209c35695df0396108a6dac7d3251258ac3ed813b1b6a444c0b896830ee2089c9f386b8ad0758ac944911302e21acc35c85970ee22c84b41807103461082b41c2eb0841444e00891129b6b1f4c09d8db50ee2089c10f89312b4e33c4b40c067155136d63e992892c561f643ed93fd12624fe46458be1189e4de41e08171091207746bd81cd18be03dc7698db5156204646888c6d0c2a2562b3fd5a728a94a2644a9288ab4f1b4cad3567d8cea4f42b15c59d11262082b0fd13108455276242949c8fa71f4c37994f70fb204ec3cb961f2c5659f46448c4d191e31ac4408efd19fe2b5c49793fd2b1a11b436887070e12110465a864302e61c749d09112acfb1bcc9fe958d12621b4438387090882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcb9082212e5a56ac24c82f104920b1a740c93106a630a4a92809d1906322c39a8c5f174a2c7c9fe900b0f2e1fc45f085711d0207943388bc518da0f2c30a88ed15662ae45588a1719fe34441a783512dbe3a8c5b9923e9fbf01bc614809d1906322c62f879710a22dac3f88c4f2e1a2fec1a18fdf05c249d40ee97330e5d49d603388512e2a2aa4a1588229fbf214419a87352e0e3bdc5e294cb07861acc559816f0c5a3f7c100963896d715c4b6d81dd112622549bc43539262317c64593fd201633c41a987e7066e313c93a95ad0c1e3f4c397964103ba549c2e0858f1552231c9bc82b7063a462420d9531084a11042598051178a2fec14880d129960f0c1008b6b156549d69fe893106a61f9c6278337201633c404e8c8319161cd43cb84432e0e3bdca7b8c912aaa49d441588b92e023f4c53896411a32513293accf1066e110c77b8c91178a01bc62f84f10e6a4cb45fd94cb156636ec6b18a8d1a56581c10096410fa2160414e88169def01ac7da970f2d010d4e2008931013a320c645873518be2e945b293fd20161e5c34987f117c218442b8872903ca078c0ee8671178a31b41e5861511da2acc55c8ab119fe3444b6f96f316e632c41a996e31dee5b5a1a9cc8b0e6a5bcc5468dc11ac636ec30a8ba516ca2c7ca7b8c912aaa285c74b8f231c8645b4b0b83529def01bc5f08c830e6a3ed415a97152dc23bda805c6d524ea1a9c37986bb013a24c43cb93fd1916320c62f87050dae1c1c38486d32b4e1c6419a8c6d26f23a6c62787e726fa402c6a5848b097e130421294570746597a805cfb5112a402a9bed439090e12fa93ac6d5013a59e43f895c10d7624c43cb93fd163e2d945d28c8b1906313c62f95250da6569c19b873509e20b24abf8c912aaa49d4a2b8bfb26fa29fc5598ae728c641a46365275989e5c1c0288bc51c162fec1f182212e5a0df411980c324ea3a5aabfcc4f066e569c36b8c2919161aec7da973117f60d0c7058bc52e0e0b84b9a8c6d0c2a55fab9ac67527a25cce4598822ae631b5c7da83372b4e1b4cb9094571bf21294b879709155159e636a96788c5b36ec6e0862d142d59e63f395c10d760274498879727fa322c6418c5f0da6569c19a87352cf232446a58e810ce21a2c3918c6d178a185468e8bfb28ae074ab3cc6d30c221f9c35d89310f2e5b6c449889526f207747148731178a19c48008c6d091a1854b3c8d1d28ae4fe2ae0c9312b821b5404e87f10d764ff46458c83189e317c36b86d32b4e0cdca1c84f12e0e01445e28e0b17f65c841f182212e5a1214243837d04c25cbe00b80ee9c17532c0688e0b15655cb61f182210521570636a87e7013a24c4b968f2f0f2e2f849fe8c8319221b4ca1c8e810d1659e45e2848507965702740c61119161f9c5f0879727a2013c5e283cb11da2acc55c8dbb19fe5b247408ea2ae5b0274b9687f10daa4ff4b7186d72b4e0cdca1c8fb5056a5c3cb7c935515515cb636a93fd0c225b8c36b95a72dd60ad4449889526f205c424481dd29ae0732b85c9652e1521263ad85b710915cae36d8642ae531b44b20916b0da2483ab93c09b012a2e242918556ae4b3b1c469808086bf0d7c31a5723adc65c8619b83e328ae12eab71c60f2dc52ba65748588ae3f18e431880d31d415bde42896f6a15b1b44b68864b067a03ac7da90acae3b0ad49aa970f154d5c6e077837cae331124afe532d99e201ac224932c947b259451e80470ba95c5ead3872f03221acab8ad62b2bdf004c44a95eeae27167c26f8a291fe95c4603786d11af6019c856833d28195c3e10a82b305e15c36110833300d601bc1f194572e065c1cb1c837d1fbe03bab85c0470ab15c260ee87252856231ab83c3ef2e0b07942614e7d81b639f2b81c1dd1bf15c066458c4f18be13c4a1156ff83361cbab7ec59726395bee0d08070adf3167cb15928904ad4f769ee8070ada3183cb6856f788920ccc15a822105e15bd691e8920ad5b2fe421993449cbb184438286712d5a3974398889503ba444a662c34719895bce44585290ef55bc612d83a0addf121c24491129cbb224c30385351cb95bb668396c8adab50e4b6a5115802244527b6d4391ed95bae7da9552add3549447c8c3d26f250e4b73c895065e121c9d784beadcb4c64b6ac41d083605acb6a56e3909e04ecb6856e18f2e515cb6d8877116a224c44a8ce326f2304c0ee81d2adbf08ec4468b4eadbb16e43ab56db8c225b5cb6cc85123cd5b5e03881e3167d5b5615a8070ada720ac3ac56d1909e165cb67c6d30b9d5b3601c80370f015b2e2cb85ceac8719f4b2156c98f2e138477380ec858719f4368864309fa0b0a657c2df195d5b1e27988430ead5b1636a9444ad87176c95856c191ca563a1a9ca31139a0d4ab5fc5cb01d95af60f28e28ad77111c49256b983725ade0c881e6ad6b18443388728ad670d0450b435386a600142c4880d102e20d490f56b1943a13d2b57c6d125f95ab630886710e0a479cad38728ad57121420d56a9841a4d4ab53c62f06d55a961a3923ead47321c74b8c8ca8db01bca3656a18c1e01c2b41cc211102308a95dc0e30c95027604e8e3d257658dab1fc7090d6551362c0880ca5772174756409d813a5382894c945142d44363828f678ce2199a67bc11300790e2639f877a86db148c1c48f6682172fac1d58c02813b) (ReplayFast.packedGroup 6 0x3e3c07787f517f23a1479ccd691de1352e236848518220ecc6a54ea1898612fc71483a308da12145e18c111a973c8c11e8103150e345e4fb83909613569c36b87e717be18446478c890f2e19c439893d103ba2c245fc8ef114e234bc8334b098fce013c58482e319760bb49aa84ad2e352c2609d91e70aee14d468b87f322250abe0148c5d192e23e49fe809d1902322439a87972dc60abc37987050e0e1c246359113273218541978895189a4ebc3f384c3097e4df45ef83a308da122c6138c1107030d2458442afadc600a462e8c9711f24ff404e8c8119121cd41c087f1189a145c19b970709e201445e18d4b184e3a84a7286b302a63f7c5fc80d12002078c0ee8fb500e23ce415790ad912a208a800c3430866130c25f83a308da0d9488b95189fbf0cdcb7197231bf25c0c6e381e32e5a01c2750c3371a96309cb838bc30f2e1aec36b95a71f6a5c3c7508bf9086603441a186391486293469789eb2e260d9455383a32e12130a750d5a7066e1b5c7da970f2e4637e4b9684a52e1200fa6a5cd4b00ce5154428971c9a971b5cad38fb52df25c721c0d6e32db622b445a8893112a39748898c6b03ba185426184bf1c520e8c23696ef091a2f0c613933f182100a60148381198b1b6c73183d5123a3764562819529750e060148931013a1e5c9fe8c8b190633143f88c4f1a963f7c37987050e0e1c2463693790a463a84a7b8c912aaa3bf47f1917519fe03dc5588ad7251a23b4497838118253a86384870726f21c1463686f3189e0cdc3cb96e3112a515c9d78bfb1d422cbc5e24ea18a46532c7508ab10982531465f846d1706304a597c337112a4ebc36886810e662cbc45c88209fbf352c9fe8931005202746418cc5189e1b4464587971dee3244aaa8fdf20022fecb948c6d1dfa33fc55c94cb178a402e34091c6a003313c64587350da21e5ca2b860f0e5e1ca40ee866918da3bf453f8dbb2d924aec9458d7a9fbf313c3688c8b28721104b94860f17f631b43978efd03ca33fc5e28ab929953bdeb718d7b2872515c0ca84691f6a5c426a5d3fd126200a404e8c83198a313c3f8833719161cd43cb9707178a352c37987050e0e1c2463693790a463a8426184bb090e122c18e95252bca4ebcaaa4ea187460f5c4768c13156234448014d4b92624ff404e8029190633143f883372e0e2f146278c8b0e6a1e5c6a595551d423bdc5fd94cb157233fc573972918d93bdeaaa8c91066e5c1c6278c8b0e6a1b443cb83e31bf25c0c25d81e31dee31b4aed8efd2c6a122c53f820104424de46dd8d2900e21824b64882b0b1e173a77bc6d10cd255a43214ea1992253dc19b9707178a313c6418c8b0e6a1b443cb97290d5e31b42c08efd14fe33fc5468ab9101a205c47694cb10560a741d18bfb09765c6466f93dc9a9724c419b97071906331436880671af6573c6a590ad22cd352e19b8cf11dee5152662cc8b0e6a1b445d28b65163e1e5c3f396af0c2219f45f086f30e0a1ccc63681e5178a0f2c4768ab3156236ec92f96c90a320d4a014ccc51c7e00a21a9c71d03ca50fa014c3530e0a3314b6286f32016027449c8797186630b461a8b3d16fa2bdc5f38c2f0e6a18541ea93ff2b16240444087e71e32404c5e6852711da2acc6dd8d631b82285c9088e43005133161a986f3013a24c43cb93fd1916320c62f87050e0e1c2439a8c6d26f218541978ea129ee3244aaa958d1e321f9c30885190a4e2f848008fdf084a33146a5932d17f60f04b2f532d879e515c260871d03ca013cb5f8576998b18545d28b65163e50e422085a717f60f044768ab31b76358c6e08a17242200a669f8cc500514006498848b090e352a7efc797097e12ec38e81e50746013c47696ed0aed3a869fe83530e0e24c43849379065e317c3828c6d0c2a02746418c8b0e6a1bcc80589392dc65ba444a93af26fa30a475087f1189e148c541834327f2515c6fc4ea1865e4df449887970fce48b45f0868b178a40041e5848b097e1094a2b965e9d0320345b5cd1914e11c0e432845912490d4e1a9900b0e06247445c97171bb11c0e432891c86a7402c04e893127fa322c6418c5f0e6a0d4ca928c291fbe1c0c6488e810fce313c5b58ea1299a183c7e9872f2a6207740288bc5265a0f8c30787e7189e0cdc3cb813b0b9e231c2c79189052208046958ced11ca2ae460983b711d93a862788735174a2d9458f879700e2515c0f18bfb0e5e0d0c75085fd299e2f14a988c6c96d71f9c6278337192230a462f809d1906322c5d28b65163e1e5cb838bc516d6078c038860f1fa655fc5fd8ea19d42532c6838d3eaaff0cdc1f184bb19be4cb62e0964099bf183c09d85cf118e524c2c788a496d70cdcb838bc518522e945b28b1f098637e41d183d717f623b47998ea101a22acc2178cde8e073f7c498809d27fa402cb71806716d601c43f881e32e2e1cb445c88b30e0649d60ca86b28e074ff419b97070d22208438193e72e293f7e49883531852549404e8c8319161cd462f8ba516ca2c7c9fe900b0f2e0b240378fdf19223a043f38c4f09e249d4a2b8bfb06863a845e2953118da3f4c2fe94cea4eb313c6488335059230a4a928c5f19162e945b28b1f2e0e01445e28ea117f65c0cb969275046620ac74b8afb2e013a8639a834301a2532c1e19199156636ec6e08e43214e007c7505275866a)) (q (ReplayFast.packedGroup 6 0x4ffc440892f15aa27944ae8b2b1dfa2f7c3f38c4c855f0abc05186d5123a158e45c96ff1bb10b0e36a9302855f3aec05142838396429209ec34112021cd410683a71e4618b453f40ed862a1072051c09d0052320464487350f2e4ff464b88f901da0abc37987050e0e1c24635911305e60cbc16187f1189a4e642918c5d0146323caba856d106222042728a7f19fe36ec5468ad726a6203c4978201059607b42368283184e11e460883d72936093494684c1052204f47cc428396c22c6c2008441054e2fe44e989510c420d1c4ba40a38da21c243839113065e1c1463586f32dc6225466f945717f22cbc5e185631f6a065435b881d01460a0c26040a388da122c05145638da204ecaac864285871c2438391130e0a31ac379842511f2322439a87970fce18445ef82c3191e20c43fa8c27167e158c0f28bc31b3637c49a28bf89be3515c28396429b372f0c440883118d623e439a8ba116c22c6c62e86151be23c645478ac915aa14a44078919125e0a848e7456399121c1c38491130c221f9c5ef82c3191e1fd4613832f0e0a10943cb922d0cfa158c8c3848b09824cb41d192d717f12cfe21286bb0da21b4c48c8c5d28ae2b0c30a8bf912d70d0c4bf47f591020cbc39a8797088650e422096ef2b4e2fe47788a711a5e346474b880d101e08cc2c0829d063e22b409d85ce85871f9c5ef86110e121c1c889832f084a5b8c44a8cdf2872515cb7588c7184e2fe436b882b068648b4563868b077e2f0a157c0ed084a00a464b88f927fa02746408c8917422c6c3cb8693055e31341618c8f106222044b58c89191e22046408831189a23e439a844328721fd4ad3860f18ba3f4c278964129e216047404aa79a3220324b5cc2712d61fd462e496b910220c447c873509e24e34a7885210a3a29c46768d1915962034407891905421b24363896a85874ff401480ed2dc60b0c0f181dd1f6a01c4b8a82e1198e2a9ca158cd2858703b4b7182c30e5e1acc459819500e22c261708cd2858700a4644809d19024ff407682af189a325c77b8c5d272e31acb719439184e515c5fc83430fee1fc419b842511f21cd45b08b1b0f2e1aec36b95a71f6a0b2417082eb2e6a01445e180d1216a290c5248a4d13fa25fc67689eb0c3618646958365040e0e8c1d4895109820a4460889d3091a371c15481531b350abe2128c9711f2322439a8ba116361e5c3f396af17be31741578c8f106222041618c27161231ac59f81e5178637c45478ac91a364d6448c4df18c2a1cd453a8d9112ba260c7ed85e316e63a5c1a884eb20d9352e2c791170b9d2cfeb578c5d0fce2f7c2128571167e38a435d845317862fe41df834314950b0e212844308822cfc5fc81e5041a3bc45e18a7b01a20efc6f842afad5e3174b71943928ae5b6c6138bf9115a224c44a83431cba444c63581dd0c2a15c4714897f0d762f0c5218e8481db4ff404e8029190232243cb80ed055e1bcc38287070e1231ac889832f05861fc462697070a4601445e18d4b191e22047f180f702064a346084d4b8e121c1c889832f2e0e2f0c3828c6b0de63f7c66f8bf9098612fc1eb846d014730440518b8285871c243839113065e1c1463586d1192e32243cb87e70c2219f45ef873303ca013c5e18cdf191e20c41618c272d5a5a6c1e7848b09750b0e6448881192e20c45e18bdf11f21cd43cb8d4b05862fe47788a71083634649d64cdf865e22549d742af81da00a464b88f927fa02746408c890f2e5abc3f882af191e20c444087f5989a1b446408c890e6a1abcb94858118d620348d98efc855f5abc19b970700a21b44a7280671fbe1accae7916681db00a464b88f927fa02746408c890f2e0abc647883111021fd437987050e0e1c24ac691130fce18441978bdf01da309c8c3848b09760e8c1e78ea081db31743828c6b0c2a1c1c3798c890e6a1e5cb7784bf03c63c6428c835301da172c65d80708feb00a464482af191e220404e8c81192e31749fe87970fea1fc462683372e0e13c40288bc329e255d45388a791a5e34646b78e971a3608cc2c096410d76569c31c972d01a22fe23fac09d0052320464b82af191e20c447c93fd19121e5c3f38bdf0fea309c5849187200215c40f28bc32d5a00a49fe8611013a325c1578c810fea309c3cb87e7161223e48c390010ae2078c0ee87290ac6471c1e78cdf0975471e45a832f066a444c038858f0bf5337e308809d00524ff464b82af19021fd461387970fce2c2447c918720021ca42b1857103ba078c257848b2226471c0388cdf0b1e445a8e3c3cf00de1abc2f988c720cf0bb498a500198d61f9c5ef8c81191e20c464486bb2b4e0cd4800872303ca07740278bc32d5a0cd43088c5d0f2e0f3c25d848b2226419c2bb80ed08ca445e45685faa0cf0cd428c85f70ada231c53f94111ac6030c76750018986074c1d18ea197f210cc96b4b09984e2f7c3088c97191e20c4644867127a2013c5e196ad11ca5a6a3fac7e717be18446448c8f1102325c4188c5d11f21cd45d08b1b0f2e1fd42b88cf10e5207940f180ef0ce22f0c6358d4b0c2a2c245fc8ef114e234bc688897f0ada5b7c8b68b732d492c26440883111f21cd420d829d101e2a3c53a895d26a63c8c100965718211fd63f38bdf192e323c4188c5d19121e5c35d86d70da6569c19a8b0918d63a840f28bc31a96) (ReplayFast.packedGroup 6 0x1f5ca158c7b0fc6311c62b84f119161f945ec8c210f2e237446f8c0b08f22bc4b23970d926a30d2578cc21069231945de83b302062bc48b7542b80520b1401487d72e1a320c39a87e3189e30a4a1595250fca1e5c62f96e311ba31b430a970f11be5c4ca54570f97f63e8c1a1970e966f03a41f68687166d5c3601482c52e195c767798a7e997303a43438cb926655c3601495250fae1f8c46e89352e1a5c6e6198c2d2cc35984617570d805223743eb970d18aa307c631861511be5c6a936c34324d95c6e3f187d7188a318c29187e517ae3024b238479047a345c5dd570d80521f8c46e970d183630649cb8c16ae1b237cb8657118e6a5c44b8bc523272e2bfc5c28b4517a22fac5da83bf1676279c4f08cff24be249cb2a570d8e6a1f943f187972c8e5c34b84d7091d1f1cd4291939717a2300cb3a8bb506924fbc1d98d011d1d345e75281030766345c52c571593aa26b2b89c3e728ae378aacacbd1180659d45f5927d2b2a2ed2b23c7e30fca014c1f981e50d1a053c3989335038e591ab88cbd318a22edc5f6834308660efc4ab570f92fe29c4695570d97662f3c61f8c411802040c30a8349047a48e49dc570997a631446028bb709e23c3ab80c1e50d1a053c99a81c70979378e278837706ea030c1008de2807f07e401f51c5a38a2f4ab7ec8dd00513c3e022847907663c3ab65cd632d963302b77cc5f2bab24d46165341a6825752a7fc4f129fd5a6e60c8c59180631545e88beb10624d22aeacc4118da319c6288c632dda13c48a88afb1fc950ae01487e50fae1f8c3cb88dd058a50ac6328c4118da319c6288c632dda13c47f28a711a5e237c8a8542babaa237cb5f42c58da235ec33f82c52856191aaeac8df26833cbc7f892c52d364d04aeb8ae714fe33fc6dd95d52bba185427896fd12e95776aee8c18ad975b2c31a52c59e5e3fc4b4d934115ce5bbc53f8c2918be4b146095341979e312461f8c17180218549a08f22addf2b9c53f8a8719fe27dc56b892f2dde18549cb8a172dfb30241a48c1eaddf3064601967506920e4c3298974ad375ba4b759683110218542918bdb2d363032b76c88118cd5bae4408c48add3220462c54a99852313c5f08c3d2952304ab5fcf2f1fe2308464296bf19155b86429891cadbb0b9417584beadb73b34767516790ce459ab65c18d0d995afe63d8c5718ca311c605883109e20d24af956af8c1e1b4c7e956ad8c1e515ab52c3a717f15a6e1a49681a1d64fbab3cc10307660e3ab2fc3431dfd40668769018acaf27c46755227820e032c91356419402102a854d0a918d558e62f985a2ac6b321cb0bcc39181e3cfc5ee55fd98ce33ac5df526b844a49aaaf4cc6318d247d4632887918d1579604680190b3205d435c55db832a01c2ae0c735186956fe2da96dcab5b2fc439a8bf2ab1b0884b1a558b9872109c5fb557f8bee17cc26f8088aaeb569c3575569ab4e4f9c35755598b023fa639e8fe888cf334c1708466aa9f06f40e3814eaa630f8caa752c586924b12a8dd50d26b2303aa78c331097152ee6148c5f18da304c30a834912fd52b662f8c6d1d0a2fea9d6d3ad191152a6291949b9e7e34049f7542b83720cf29fccc572cea3a3a9d7c8ff2b7d4d261a4843326914eb679f8c1092d724244b553598692285a5cacb952e4e2e029a2c013002a29aa568c83515a1461e8528c44a1b7192c5998379043650821c3c781070e25fa852cc7b18aa4914631500198ae3144b2a8c3e9caf2f5c6198f3f18112c160f1872e94d30fbc26047edaa361acc19e864a83d3167c0f447eb80d629a23c6c0e50f19027608a803c805300a404e87eb18fe24dc64047eba002027401487eb0fda2c146448c93127630ec36a908f230e395c635873510fa1b546d58bf915fa323c416890117862e845b087970d26317406886151cf213cc7eb8c27068640b44c18eff14a229fc547852916e63d548fa8d1f25620bf486d4b058f2e24dcad48c87230e1b5439a8bc11b562fdc8528b0510564d14847cde7211d4d1664689012ba20f0c643873516ba2e743498c5b11da2acc55c8ab11b762a3467f8d112846390c407880d2d463a8c27582fd0b0217642c49641146e31a4a868b7312a92c1636a8dab17ee0f0c3cb813b124a590c212844718b6309406883431609429636a8dab17ee0f0c852903310b2216c9848c5b2dae30940688705120a0d0ca869198a67f1b6c490891d089a48f42e585c12bd2192a852c6d502764294a4a44958daa1252996c7350c66290c524897f19da0d1c945c73525154c2665b86e119aa2482945cd2915be1d5a4b4c9691439473e89894bea38f2f941e18baea3670ad49aa518b862607f4130502d920a40b28c3c3ef009a1b540f2868b1c5615c48c587070e124cd4a6291fca2cf1b7c48e511781ce46f2886c58f0b26151a852c60b2d95400601494e09fbf57f40384a67a9461fd4a568b8a8d9b018453386cc9f570eac74f4f99857a07fa77bc19903360dda750c6710ae21ca42b0910d26121aca740c6d30c161ca272ecfab18b537c6634893318d9366e562891c967f0f5c24283a0815b02b406b4b2f924a130c0ef8dd88feb1a14999456da10652a466442c389e2382a157c84f2df9028e431891c805302740148c891902028c1578e3f0de61e5c61d86d52d8a1c145fc8c6b0586309c482847107aa))) (q (q (ReplayFast.packedGroup 6 0x38c461f971718a12bc647b86730d1a1a24028964315e2393672688ff0e6a38c4b848c3f1c962ecc6008bcf0c2a0d2423c8103076648ea7d7c33705320a6c0fc941d045e130c1768fae95e32f6462b8c7b1816311c3db847909e22bc2726cc551c9a30245dd8c4517ae185423c85232ae5590e19b8299053607e4130831b0632232439384c095f32eb41a4960a883303d446f970d11ee1a34344964318aa30cc7268c091776311430a8103069210641d7852315f1590e47b86730d12575449a9660ac171cd45d98bb70c2a43ae87593c0abcb0e941d48bb0ab9f080469555b1869248e479f553faa7e3d4203fc349142e27bc03f551785d601c282cc34920b14f0630a873512ea33b4278879d2caa533c3ab8877278152b605e819301dd50fe3cf9352a7bf235c67d8376a73b1cd42789348a7171e7c09e52758b9a171446550df8866255a580c45516013fc63d58bd696472fcc5f58bf117da4e2c5f446b59fe2321a2b1cbdd184a321c63f8bf7187215bcb0b40f581ea158c36a8ebb123a49d46ca4571a1be459c91e456381ea2c8c36a8ebb123a158c1778d0b1e8e1184437819503361ad4397859d0ae2184a685cebb0daa342c6ba5349a39218c2522c4f114892c8e07a86d51d762474591923ca4db5b14162c3e7289503d607a82c50fdb493c6454467874e0efc5d640f5adfa00a407a877f2e1e00a407a87df0fba014c162846718be313c5f08c6d0a461854a9788df1826575c8e1823d1a2e2f12233c467005203d43ef87dd00a60b14b9187ed238654ba3f6c9330fd9470e34681e507e6504c04693349d431cf40dc47ed97ee30946348c5b17ba312c9368bc0837343ac57340f59d4203d436896430ad21cbc6bd81b90fd93a8607a80290da25c3c3f6916b226915be6c28b2a81eb00a407a87e91d4112966f889331cba312ca76938c81eb0b143f780f52bb2129207ac029058a54bc3f786891d025b5c03580f51c92119409d80190d720ba42b747b198522c7c5b28ba5192a320c62f8be118da3e8c0b783430e6a1854a92902d11b225fc53f8ad313d629c4b6f96f321de1ec48218e8d125e1c044bb4ea1858a00a43cb869311ba470c4998c6918b631fc9cb8c4a998f13c490944a588ce0b1401487970fde54bcb918ea10ae207942528c291906317c5f08c6d18262fec0b787350c2a08f48168a7f169d1296499942b0d122f7463f8c0f17ee1cd41d393491222129207ac2c500521e5c34986bb01ea54acb918cc70fd223747f8893323853fc66348c5b18fe4e2c6254cc788ce0b14014879711ba3ccc7f895d1198e545c64a4cc79266331a12fcb1f174a32546418c4f18da05bc41e40f5858a00a412f952f07e2097cb9182c508ce00a43f488dd2a5e1b5caf280f48f1f0c64130416f90fa3252093c87d18fd03d636b80290fd22374ad382c5066205bc2ce86ab2cf607740f292b9024e03d40609567042a582a0b7c6d70da6569c35c816f0f1e15be177856ea3872c7c5d28c951906317c6278c6d10fa20f278fcf1f17e1360ea568bc48fd7173443a425f805223c412f44a59e6612945f08bc5295a3b8cae144a5809e129430285770a3224cc62d8bdd18fe303c5e08bf7041a034469944a59e6650ac499939d086612922b7c56f22fe05d2252cc6918b6292c5e0425f858a1fbc23380292e46569ca97825f045a024417682e505d6208caf084bb0be60c749ef425f8dae569c01482c511ba097c3f584a52d0e0ba417784ba8fd700a436995a7058a1fbc344956702de16742a38d830fd60ba417784c28fd71fac19395230981360e0f28725287d1fae3f793df16ae4ae441181dd05c2130a0b7c6b9168e05bc3c782e905de12ec18e84988f1f54b4413954905c2360a12fc2b303fe097c186831b0632334c25d446780521e3c233877f2e1d119e01497130f1e0b14b9a802907d61fa4162846722d6573c09d86af0a0221d4320941088cf00a43f488dd07d60b143f595e52cd6559c10b91c311de190c36c942128ae4c54b0595e12b62119ab35d2bb01c659aca1055e5964e57942a25713ae261e3ab9ac86b2e6704ecb875713858a1fbc01497130276141c43a82ed11e24c52b89c0292e1f1b44b65c67f0c85561e29186152ae708f468b555b8026556aa36d4571dee12f2921d2430ef51e3e014878f0efe0b143ee88f111de51b4ad386af1d7b1ca42f385bb0c25331e6128c8d0e7a48aa3c7c02911ba1e3a41fc0bb16651e3e3c78c5f18da185464182c5192a2e9458f8c2900521e5c349952510fa20f462787e917c2331c64888df2b0d20f630a84f12caa55cc53f883f107a5b2a3c7c2c52e625c4c16280290f2e3af43f489331cba312c278878e9d7b0b14a1597131e5e3fc401487ef2e465c3c34483e71d025b5ca2b806b10760dd417284bb098655240f281dd01de0cf400c8ebcae275c4c1629731926631fab94cc2518d25434a768bc1181e23fc752951b14a15c4e16297132a5d5c8e46f8028ae270b140148cc70fd21e5c499873518b6543462597130b2e1b4c3574cc780520b143f78cc72a5d5c3e499970e998f1a241f38e812dae515c1ba821b05be0bb41728cc71046209c25d84c32ace0c742ce81dd0021561eac38c12a4572f74607951b24554d160089344ae1f2f74607951b187227bc79f4e73840239caa15c93318490b1601482c50052) (ReplayFast.packedGroup 6 0xd545a553e9879e389a985c08f27d14ac62d492b0a56f136c95b45e385de4c2a04fc5e317422d8458d8201040e08341078bdf199e3a3419b8cc926e6149c5e187810ef61974080809ea6e70fbc9b9573d910a0904a87562b909658aa0bac49502e95cee429876920b341643b55631ac62302ab9ccc51185a2ed47188c02ae6f17044375735844e1daab94c36512d62782b4ed16710ba383a7c4cf8918a105d646e8174ac5334043c15505aa0a1eac3d18bdcaa0b312c3d28bcea2a74c5c112829b052e0cac1304419854a3a420bac41901ea05d48a983e721be23dc344950528ae1b4c35795830b821da2a82c37506ee089ca56969ca907306462b8c51176a300caee8c3f17a259d408185232772345c4f988d32c513b0e3108ec2a62f087c98b536b8a324daa8b7c5c90ed1454e46f8175083203d43498f3321be454c6148b1f174a317c6368bfb18262f141d481032bae412c91289ef085e10c46b18e852c0e16d43665153a2a645bca3dc93318d145be8a9942b276603d486f8fa71e6610cc4998c0f2e6a2f028a9c0f521be3ccc47c856722de314460d8c0517da2edc23c843301a20ea41b289e1197e27f48a9951925ce054cb944567a1be212c9e0962b0ed21a24308922f0ace51ea8b7c0f521be3ccc8b78b791842306459c950517ca2ff46118baf1fb203441d48103132e27bc528813323f60c0c5cb865d0e9625dc11e8523290545be07a90df1e664fac8b78bf318162ef4219973588f248928b7c0f521be4fac30a88f91e6645bc5f18bf5175611e47ec810313de29441c6865d0746148c47b868917d145be30a80f521be10cc8b78bad181a034439e88d912fe27ac521836920aa36828b7c4330c2a03d486f8479244a2efc39e8fd911b227bc502951902a645bcb94c6892e2545be47b92e7074645bc5d4522581a20ea491253eb91f23ccc62b8aff170a2d145f58c032bba3164b748bb508662e0c1d489ef13e237044ff8fd915aa480469a93af0c3e24bc0f682a30dfe1c0465953bb8d1e4eea2b3d2e7066e159c4654175883203d40ba8c5f18da18549f5952f187a31b464596fd11be5c5c6278c13178a573c2508be0a7d754bc46f817517f631b462f8c8b083203d4b7e93eb27834f048a053ebaa4a30f461484270c2a32449f5873d178a52a4aa8c68d1d5105d620c81752a5e03d4b7e88df2e2e573caa8972391be573c7f59587926a30d46168c2f17fe2ec4615958717995c5e34683ed11ed05d60ba952ead6f1cbcb5b86b082eb106446f8174a283212c3b4876b2b0645029f5c3431cda27844bf873d27d505d607a96fd02ea5a1a754c3f511ed05d679997131e4a534c0ba8935182a30b45d88c2b17fe2f9c216810307523aa20bac68d11ee0fd4029814903c2076c43681750ed20064ac18e4f0d5d5c4e35986b92b4e560c4308768ae1357941d78baaadfb1a2430888f70e621ca45b781e12b4e582e692886d05ca232aae7c3eb282d52ee42587690ed6560c113821f28094f0642587690ed6560c1118219280943aeac18768a0c3087c6915059ab061ec6b078e8b104d106646e84191906317c6458c2901ea1a4c63690eb2a4a1ec4627879d20b2097a3d8d52519061cd461493930d12325447b879907460f6c1f383f129762fec3d88be113c24182875c41918be30a407a95252a5e31b46418c8b15f2313c82cd0591d1f185439a90ea95f31a2447b8e8f16dd106646e84192e621064a158af90832493a86fc68d20993ac61a48433075248ca57cc8df0e6a2be420c80f521be4f0447b83f31d614f0639a868d1d61437e39a88ff15f2106407a868911ee0e8c1f383f11e66592c9d988d9126627ac59d8bdc9d6324ccb944e3186920ebc7584af9aa5e106607a8419074638c457c83db27260f9c1f883f311ba3ccc86f8c1f1812318c5f88bbb188a040c2198ea8a1bf3cccaff8d552a0a2f945e58baf25d6305a6aac7351aaa31045f690df17a5355639a88ff1c6618544bf8a172c1629c44f08a2514a229fcae796c71aaa2d8c5ca91930bc64f0423a8bcf22962fa2affcc6517e62f645de9573188d2be646e88df083238c41d180f515f2308460f9505182a2ff439a96fd0d1a0fb41fa8e8f17ca3ccc5e595ff182d5bf660a8c1b184203d45d796fd182e1a245b756fd89e2148c2508ea5179629441f58d631b422f9257cd70d15f2393649a8c3295f3106472696870e6a23fc71880f50c2a2be41f683f51e66285c4f78a7f1d1e4f043544e8f8c2238a43948145248215f426c959895f323fc1d180f516de2be47f595cf1e660d241f58e8f18012dbe30887310e520674ad381e7011a022c5b796d79196232442888a49c9b106471880f51c9a5a1e49a8c2e9c9b1a2447f868d15f20e8c7f595cf1e660fac72655cf8c2a1cd450b89ef14fe33ac9e08c009c63315c62a95d507b64e4c1f383f107e63ccc61f8e312b2a3dda20cc0f511ee1a24339868d00a210646108c19183e2ebc60d9505182e1cd4291879d2b9e305446f8c212c862ff45e5966b820608f492455cf91ee1a2460b867318361a345d780512b9e598646f8bfcab9f1e74291873502063a94250924914a22f2c1198dbb2b9e0a5a20cc0f50832237c57855738c2a4bae1df92ea9c9710cc1a188ff1c6248ecb0595732e22392aab9c7350c2a25fc50b89e114fe45549e08bcea477)) (q (ReplayFast.packedGroup 6 0x595a57fc6d5123a2484177842506aa11840cd819f15fe5b34b0b975b120a5d62badcc2f127631a2bacc3430c2a2a0c29194ed2e2324ec6155617ad9a2414b0b86152a1a24ec61756178686236450b89f715a65d6446f8feb2e22585a1fbc8f711be0fdabacd3bb11be3facb37971190fa24bab66cc2d207724ec62d4aff8daa24841aa891d05de11840cd817b084a20ac1a1856b109a54ec57f8d55207630bc6208c632dda11c4278879d2c9b24bcb268ad4a07718544d68a1713aa2b4c9228c2b2dd611c44974d558d1248b257fc343185a314457f8b4518aa5ba4238892f11be2b5460189e513e2260c1d28ceb0c3e188481d4ce78686027c38387090de60d54673923b1aaa31b430a8905135a285c4ea8ad3248a313c702816f23a724bc46f95d69c0b4e643f197549aab0d5438487070de6339c91d83430d2623fc6aa947b0c2a26b44ea92451c0a24cc6254e0591fe0d0ca3d861512ea33fc46c8a0512fe278453889ad13aa10cc34497110f2e1f743f48e052d9a24cc5ce8bdd18fe5bcc106911f2d8e43bc7469043133e474c2055711a1be5c4447b57578c2a2a0c49994ecae230f6c6c4c9332cdd355647f835519ce48ec1a193991aaa1e5c3eb87e50fc636247258c629b1323fc219834306aa3624b888c409b131854912897f17662f3c4f091549aab23fc219834306aa5d546aa8e4b176e318c46f8567180a5bb423c8d891d55392e30a89ad1506275429190ab1766237c0818c009aab01441a183550e8e3ebc72588f707460f6c6aa57558d12184497393eb809e4cba9ccd0df03ca0fcc34697490fca014c99a8151029e044c8fe80f3065e122c942523b98a2317cb4e893318b64fac4998c5b065e1d1c9cc97550e8e24cc62d80512d3648ea9f5cc5511be1f5c2b390df27d55d5686f81e507e61a343f284c100a6122c99a569b8fca3ebe1f88faf25cd4e6619787e30d123d9447b92e7112a0f6cb4d4ce7adde339c859cc2f1a1724d46364ce78c2a54bc6858ce7187a320c4828471205a29445699245125e313c43b95550c224e62673c615068610cc47f89ad11b227544fb924521661a3449a8c3318561f5c7ca88df11ee2f347f58ce717fd42ce49a8bb112b642ca685d52f0c2a0d0c6859755187a2414816897f14a227849228b2b189e3e545f057558d1a0d0c21992252aee24d461587e31c3a3e5447b882b179a0e8c5634d0baa5e18541a19755187a2f142138d0aaeab18541a1843311fe48944bf89e1126a30ac5d8868901a20d941d18b149c3b1f8c3088e1caea730cc7368bba892b0cb424a5751926a317aba7cc91086657aaba6c93b18495d2e71e8e551e5d5d261f9868f16295a7600880152d395d1e5958d851e7d25b663f937f12d95d0e008801500262a8a4b6cc7f189613c49228e9b12da2942b57c3bb17595a760098aaea0770e9477d8365040e40ea4b6cdbb0eae1aec4b64f3791be3cca685ce6d13c224144bf456b8fae5a7224ac7e5118503d630f85271505027e34980f502ea322424a809f0e6a1cf464091a129c21cd4640873d191e31741aa884b0ad627a46b78f3718d62f0c99b8da08ad7323c640884b184e1a4c8d08c9708660d0c62e83551e6e2f0c068915506ca0da45ef83a304020cdc3b6829b119615ac028409f892a05d404f8c811cb205d464b8d0b29c15686198822326e5342e0ba8c5d184e0d0c635861511fe25fc4f08a430866027c640849501ea0d54685884b2b424d6e0688da126b60da2ad0cbc31e6f5af49e04d0b892a05d462e8c27068631ac30a88ff142e29444c18a8f11b228144bf89e11486027c6408c8916c22e8458d8c8f1102342c79b8bc303ca5af43978c4d2d5e182429192452536197449587012a324ebc0a980af054a0a8c358897b0b4613144a64f37886623fc1a180d11d0a45541b489110d8e1b2440782cb054a3cda685c49502ea317463580f506aa1aec36b95a71d0a21b419a8bc31f0a230c0f288a52b420c7427084bf05d61db204fc49502ea309c07a8d0b013d55c65488974813f0d0c6448c9711fe10cca798c5d18d6185450b8a5112ea33fc4bf899513c2290c7478c4d2d7a18445e180d122aa3684742836506d22f7c27986bb0d920e8c1008753013e0cdc39780fd0536073c021812e892b1254ab856998d16076c39656558a1201c27afc68b0c223d7aab8c17527f9377e3068ddea9b7034c319402d8f3e00b2a5cd4f72ae101fe482807e86db1e9c1b65399909652e2912c79d27313e6e1a092249237246c7cd53f78fb24fdaa07c455281d52f63ce965499431e9465054598c2e516272dc8a72e85394ea5e8e529ae735cc7a494449cb3396472d8d74a5e70e34084810729b520f63d7883c805b4bcc0165057920e415aacac79d2b294dee39e937aad1f2354b4c567f80d659fa6cfc3bf1b3d370e3cf8dc286a71c7c1a95647ac8e437a4ebc09913ad0ee61dc968eacc7121cb315295802a4ae248dc91b25294e7e40e939ea83701bca0d5415847a5052668c2bd19a14b263d592c8acdb121cb3656df8f3e5b7a3e8c06f0fa137ae0378deaac271904b0954c98e7a5322a2cc8fd28b15d163409116ae5b0cc4b9657438ee65742ba0c86523cd57b61a195ecaa3323fca8c54c587ae5312b9fc79b11d9474633a91d0a71318449c451278782449ab84c49b2e115b0e2d496c29697) (q (ReplayFast.packedGroup 6 0x27044f78a5114fe29c444593b91d5e1e0488f8109020e25dc4eb923f12c6081402482769c0b57e46094af1a34205d4384870711be0f9c5398e0526d2322c81396bf0f2e2bc2702c1750e121c1c46f91a11c0a05d43838a7323420f9c3848e5518da318ca428c410f3a409c9a087e515e1409e197889519be130ca2b96e31f5939560ba870714e6468448286f30c2a39549228a5114b236446b189f715aa3694813834908f2285c49787350e7e1d043bb888b111a2e445a893b921c304240838cb2a04f304c9128c089cab46841f381750e0e1c246008c4f2e8611e4578832f0f2e1f949628cdf2dc6515c2614e4b9f6a231a702ca7307ce5a7446f8c55187e1e7462f8c512bba2bc43f292c52906014c66f8ae98d1a4cd22b3c96d120a2ba471e8bfb276625b45f58bed17e605d438387090de6237c9cc8e050ace3ccc5fa873d1c952ba60ba890517d62fb45f98b7115d625b438387090de61a4c5f88ae917ee4384499883d17f62fa472a86891f82237ca9e4ae9ab5a24145f58bed0c2a4e645d58e45204d25b64b68be5182a2ba4b62974c94e71f8cb37496d92da29cc2b88f372d361cf4a9781750e0e1f5cb8b966f29765c8c648569baa5e05d438387d72e2e237cb3797232b9e09a2b37c6890c2223dc987932eac2f0fac3ef941694e725b45398c35126a322cb62893b190d29ce4b681750de629ccb0b96c50daa3364797953b2ba2237cbad86151fd624bc569951b1fd624bc56a8983069224ec5ff5617a166241471c952f14e605d437988df0c2a585c61e8c1306922c3450b8bc513de5c5c79f87e517c1585e30a893518662ffc9128c2b0fc65c5c7228bb094e730b4b7796c5207525b65f98be712da1cf4ad68bf514e6585a4b6c96d17d9595e5f39617926a2fea4b6cbe702ea11c44828beb0c2a1bccaf48bfb0daa585c4b6892eac2f4f641ea90e0abd324d45f354a987c6505aa36c7e1282d49b6112931724770a6c14b830d04c1474e3eb83e71182217ca36886ca34338f472a926ca2e729fc9f74e319d5e3b747184e5b930a0352722c3492e2a3aba2b5c82b118509a6a548c6c813f1a4c04f846118ba322461387090e0e444c014856b04d21cd439e8c81191e4684a708ac1865e212c44a88c284d32414014834318d618546448b6117421bcc349902d215225fc53f8ad3151e2b2453882691cb2320471f8c93193221f456096f3125e149c8908a311c8a2bf46474e45a3ea390c2c442698e121c1c88986f3192e53842198615205a29449228c4d068624144bf89e115a629fc1798b6117422c6c19786111eca232c43b8895105624bc6478919101e11e423e86c70d920a84152897312de410c4de89910a525bcc8b9878506d209a4121456b88c2027c6138c5d18d6185464486f30ad61cd439e8c81191e29cc9fe456b987611c4482902d15a624bc9fe893b11021b5464983d5191d118604f835508c215ac61087350e7a307c6118a7318523914a1585678fae159a722cc1f184629cc57f4d89926a3052539c6d52dc115ae38387090de615acba58a73191610cc9278c6518ae1bcc1aa8e4494e75d2c46a88cd06aa1cd439e923b14e636249e08e5b18da05bc62792451b222b548e94e5b886624cca3d8c4b248a29446e095c300a62f748aa8bc103ca0fcc72d55c38fbe237c86f966ea7831cd49fa4d8986aa4e646c488df0fae4f04ba74d8980a20d546418c63188a2eec219924514a237048aa969b17ad29ce1aa86891c0a3f049fa87dd11be437c47b83a31b12575c0b78be1125e29ccae14d89886636229fad73119053f061f893f49cb71a3446f93348ad7396c36a891d0ad63f04aa1cc87251f24ec61a4fc18e7a4a3c39a8fc08ad715ac1ea8f2ea51f214c646893b186d3f06619893b18fd396e72d8f37986a3aa649a8c8a9cb70d5439a873d1d5254bc67387d72782396a77acd4524893aa638387092a5e1cf41aa8e39050e212c72dcc91126a30da143c6890fc623dc3088e1d11961dac00982e5050e08a271cc73519cf39346414461813e1c1c38486f308c2315c6328c210c2a0d0c482897f14e227846738e5b19161b5471e8e551c7238fc75d8c7b190a321c1778d75261a5cdc2e585c71f82311a72dcc5718ca30841aa8433249e39169cc8bbd12b640e2673c34318ae0d5461a84271cda24ec49a8bbd190e322c346856b2b3e13463f28ea888c3027c38387090de6134460d8c1908c2339c36a8e3d1caa38e471f8ebb183e5a0c41582ef1aea4e44b9b85cb0b8e3f0460b4ce79832306c1aa952519ce305c2918f3728bd339e61483551c0a50aa230cc1906aa305457f86d5123a248417784610336339c60b924514aa33fc7228c2510fa3bd2722c82b183215ac4268c1f2d064e42673cd552e992bfe60a8ae9926a30a24b6cad51e6e260a268c09f0e0e1c2437986930686339c36a891d124220ac1778aff1c7a395471f8d752a76227cb9b85a70b96171cb0b8fc112da2e245a48c4118d2318c72296ed18ce4c34278938d14e2484c26885211aba34644978ae92bd125b630a896d135a25d450b8e5b13aa33fc5488ad3248a3124ba18c451d66347c4978f55179e0a742368233251d3f0638386890e66550c25988f70fd20d4c35b854700323f02b0bd53b18a25ba4b0b86890d1a237ca81561791be1ccc60195dd03ca24bc5da8ad50752) (ReplayFast.packedGroup 6 0x1ca434696b68baf1f5c0b897128acf5a7400a801100265214ba19369222a2a9430a85230f56495a193cc6d18be322c5d28b65189e3244aaa937917c22f1430a85230e7a0bcc3d580451d46490c78c8a850bae1c0451584f880cf23a4033846112da097c46f832715e2468428bcc2507ff24cc614432791d211844b6825f07ce05d438487070de638f4aa180511e225dc43de9483064e544ca3d86152c910c9e19383ff0a2e0c3ca9184c303c6494228bc4bd0976078c188830b24a2208a1ffc49911462d5c25d4327a8ae114c2cb88552809097e2b38be480cf019c383870919a2097c38c86d30daa569c94a828f864e4df212fc0670e0e1c2466888df0a8a1bcc3498de70a2e4a5472e8e05090e59b412f88f91be2185414795611d5e29446dd8d631b823c7c6d0834101a2256c1d484e1142e0d9c212874f07fe0aec5938f7d26aa29aa147d0df07e6079434693350fde0a3c260451799a2379c033870911be1bcc356954327da59b424395430a2e4ed477583f12be94fb638487070de655140088013290a5d0c9b492fb153a00749f68aa4aa87437c1f981e50d1a4cd43ef8052a76b10949da89332b862fda9dac05315d23bae4998fa495d30fcc0f28ae88d5b334477594390d5a3d741f38f432cda089ca3b837700e2336e0cc84c28d5b33440338eeb28721c2438397672daa560c35684870842004c15a8cdaa4d3078c0d251c387e65c02668ccd10daa54ba811c42501d9374615a9251104d3346a9780670de6470c44f88df19a21c1c2a28921123a11442269435105617049a68dd101e649a434690230d6e105420b93b50f7a5b34ae88f2f22ce5d6c30a94ef269e4a3a9dac3f511ee053414782852d1a00ea934d5d12a060ffc8b3975b2722550a8e1d3092a5d459eb888c4a99a30854a9744a593c23bea10ad1671241019e349934100ce334472e952b04be085435d9684842b1a4c9a08cd11cba097c03394f72afe33c446f86b30d5e38140b8816b198e52b410a87bd094a3af622095cc842b237c3498e5d04be0fc410a844106ed08560288e051cba227ca7b84a50f2e3af4a1c80712cc60cc4a9b829b042a559a75ec06f0b1e5dec94a8487056e4ed2663c1e50d1a1cb2252cdf10c2a3cbca9584a518f62fcc6238341198d1296ae8952b094a5cc2668c0672afe4d0446f8ebd0da6569cbac8053238649a4bac88df19a15d661f887df0662088c86f964b80a20a6a75ec6b30d5e05acac195f911de3af2afcd7a10ed21704038531b87e60794346814aa4d30f9c788931a99a3145cb2594f70a2e57e492795d10f7a3344a8a8be917562fb4542852324d133461a0893318d232347508c4a8a2f304c5fd834129ee322c64a8c912aaa1cf4bd14067aafe4d0403385170d6605c466845178d26397412f86bb0da6569ca1c85172b6620acb42c9330d69145ead391b31efa145a755c3411d5555864998bc080cf55fc775968500ce143cab0859d0c261cbc39481e311de5e84038556180ce33c4ab097590d615a1677586d72b4e494415a95b32b8a1aac7f3557fa68254ba668ccf10d5e5394a2a85170026334498982eb2d092d1e11396768a2f559c2cf80670da6145c5a38b272afe1512bd1cc6d18be313c30a87a30371336e40e8cdaaf431dbc1768768af3f05c4b1f425f9916320c9bf825f19155e766368c8b189e2f145f084a118255e6e12b81711f1e0a0404242578116023412b5799844e0dea9a0c6d51d764d046f38451286a171c684872f0e52565c34681e6a7674ecc5fd56e9add2315a9a8c17300220304076819f26a15e5e5898b59173225e2bcacb0b16a22e444bc48718b9a21c2bc9cbfb18260d045fd8c13178a5e461d48d76af1f0cb4bc6c24d05315dfe6458c830e6a5dfabc5d1812f1305ac076c0ed08415e1e46588c106220ce2bc2c7ab1e455e0e62f8c83189e13c4a75578190622fd2bbfc79d1a555df61968298aef708bc91d57799906313c648879d1a562bee57d8e96aeef08cc1008294aeeb21b43b45635ac6a3092bb9c9af04255dc63ef83eb24d91ef6a828c8717b21ef462343a5874a0eb45e34e9f874a3a7abb7cc8717ee2f74bb6c3b919195dae177846aaed3172c28b5309a6124d02bb3cf072eb21ada741d1c91d055d96657841aaec71cd4bb0c79d1bc55d7e1a090389237246c6f3575d9dd65b52bacc16b24a153661a6894c855f0af4bab94d91126004c0b88421055e4c626c3c6151b0d5d5e44a82bb29b15d3e42f8f5aae9701b40358870ae4701ac1138d24a6374c6498d8377044e52b48ac56e187da5b12775c8550b2e583ca968f071dd64c8c35c81732ac15b1698c931b06ee089c07280709f2f1f747cb56bf8ee204ec3b5569ba4420b021c4c527071125a6025896909ed56ee3eb9144aa7b05ac21154bb8682260a8b3d16728694d1e9a38d2aa78300e401a803724914d06add891ca58b1b2476742578b3e095a8e9c6890fba23da72ac1750e121c1c46f83e70fae29cc47b94bb0e3a1c6c72a832f09820c744644e55914a12648e94af182ea1c2438388df23421bcc57892951caa1fb2915c4c3061e12f272ac2f323420f9c6f88e0508f20d2472e89050c2a48ac72a93c12ead395624d85490d123f0447b87971ca948ae641816f244b1cd49d34e558c2a0d244998b5d162e2e7463f8bdd0e6a08f450b897f2456))))) (q (q (q (ReplayFast.packedGroup 6 0x344ca7c41d7864e4c64307971703ad0c9e20e841b02d605cc657918083af023c04588a703ae232446086f306162c9c1938ff19bd651447198fcd9fe231ea786c2bb1ead344e15d8b2710452d5e9258b56964f54f47da444b986a2f345f38c37027a2ffa157ca7512ba53fca7e42579e8a569c1568329118e178c20d41d791920ca4ad38f4481df091c15b8067260e095c07781d711be112c45982af092e3e3c7a286d30dae4c64bb29676855f22b409d88b3011a12542a288a5037a0abcb718b270e5e4c6404291b32b4d112e03382b7048e075c46f930704ae03bc225860f0c1255e498c81712f3e108436b95a7195e0ad4786918088973f3422584971f1e159c7a288c70da61b5cad3846385da59da225c08d089606f439787310da61b5cad3868d11ea3c34b3b821b08c5112e0b88567083a488421188c70896569c68995969f9b0abcb718db526325b9446396f9092e0ce48d9808483af019c983825701de075c7e688b311be125c0de88ef0e613f360eb846d00ce4c1c15b824704ae100446f9783092e06f47e68401048e0adc033930704ae03bc46f978303ae125c0de81c7011a11b4029860f11725e7c36b95a70e424f6c78680f30292561a7e6c7310d1a561a0ebc067260e0adc123825701de1e5c20081d710ee22cc24a8f450d76237cbc19577112637acaea8e4d09e253fc5388a791a5e35bc660915083af019c98382b7048e095c077879711be075c2b384012f0623e47e685fd0c124d14a4297432d3a4da497d911d0e6a13c41a094ce9f9b095c4638db524965dac78f841a9e8b57ec3468728877344549b3801526d20ee497d4f1f9f62344c00d80131c13150cb384db5acfe3ed20ebc067260e095c46f8f8f02e2075c0b8868d03b636d43964deb926a30aa12bc7070e1255e2077c247056e019c9838ab711be03bc24b808d02e237ac4528257055e144c9f180852da2569c98c91b29bd75234307931908424ec41718e0881df019c55b971711be091c15b93071f1e159c78f84951f9a18247c288932bf6492cad380ef1bd53c7e7d688c326325b94439924b05da460270dcc6d18be320c6278bfb17c255cc5e24cd198da317c6458c832722313a56dca9d222a4d14a4297432d3a55cc88e4ab7848e019c98382b70802237cbc189352e3630d2356d3971859159e6688338892b0234bcd88a487730ee4552424780ce4c1c3f2955100a2091c38387092af20cb424a83eb11ee0a6438d831b11911256033930711be1f94aa882470e0e1c24abc832d00a20adc2b3846d15c2535418a849511923eb414a85fd05da01c40b58421084a5bbc2eb86ad2d0e185470d88f9126a30d46158e8f1865159e983856694df0bb41174567865a1f9453784951f5a2adc91184230576492a123c0670fca554402888df0ace022c1968adb07d60a6414d94d5048e08847c780872b4e549a56dc0670ace0cb404587e52aa2014446f82b7260e2b6c57094d5092a3eb414a82ed1c13569ca2a887295b7019c2b387e52aa20144983832d0fca29bc24a8fad15462ade0b580712ed61fca551d3110d6529be045808f062e4624211841b052a05ac704456780ce1f94aa888df056e159c1f588f71e3e125c7c78f450442085cad3952714d62adc5578aa314de2b6c39a86152ec13c7e04681710d66569c39083332dad159e03387e52aa2237c9838567092e1d3c30495fb0dae569c1998f8505c62d5ebb5841a8acf019c0468567114a05c43f293072f3e1b5cad3833311860b8cbb584208acf019c2b3846d02e202343f2955111be0adc983956906660ad4b6b84210bfa10942eb86ad2baa5a1c30a8b571f363bae49a8bb09c370d045abcbab17d22fcc5f881030a4613c43ce91628d5b31b462f8bfb1f362f122ebccf11825159e0b887e52aa2237c9838f8f03af04940e681d724450ade03387d711be175c38387090d5a159c7e682b716ae2b8418783151bba230c43093dc96af2d5c0b594ad10da37ac038860f1c3637725abc41d08464c641858ddc856f1c243eb83f70e360adc5708b47861e23222b3c6ad0bae1c2438386f311be019c3eb97172282159c15b8ae1061e23246ee88c30e2e21b40b586b72b06168c00d9064856f4c1c15b816b1a4a382476042b7a446108c36b82b70d6e560c83246ad8bae1c2438388df00ce1f5c983955100a25dc43a7832d1bba2d5c0b5902300ce4c1c46f85d70de61f5caa880512ee21c24383874f0d5a2d1caea8cf12d0e24d45d8895b17cd33c649a8bfe968f30f4609847329711ab642592888baf237c03387d70bae1ab40478609092e2d1c77595fb0dae569c4368f8519a30b74b344b478c121f5caa895fb0dae569c43683331f091ab603385d70d5a237c9838cd11dd63c7c7e68cf10da61b5cad38f0d168d33c66788adb2f16087c1139256a76b33c415b82ad24af549c0434adba632112c3078ada9f9b4d9ca4297432d3a4da497d8a9d2d2a445278fceeb0fae4c1c3a783f72e2605ac4368d250ed23824590958308361abc39094929dd7014c3eb93070d1a5c5cb89816b29a63c944368d2502921da47048b212b06106c3578ae1092e0c3c39288c899a31f5caa880512ee21d3c1968ddd16ae1b5c7e64b57865a1f5c4368071092a088c8c482948e9f4d9c9bc94852d3a4bec54e8b7722391ab6add884b2b065be4727850f0c1e) (ReplayFast.packedGroup 6 0xcfe3448fc121be4faa12bc60b0e3e50e4147978900e1024609080670d12246c118812510d6227c7c78e8128722a8c20d817102d6024403887d32aba559c12b9294824b048448d93b31cba237c7028125067e1bcc3839295057637a4094841b08461094792931b1be2256c1dcd56117890cfe03381210d123a04b6a428d9cba0a1cab088f928f6493c4998a4b01a218545ce8b5d18fe10f499642879916320c5f08f391b0508c609080670d123f043ee90df009e5d7407787070e124cbc305871f287212fc20d830b05ba5a5a077c6890fba3f047409439154603bc20d816b09fe2c840388cbb22ad0486033868902421f8c30888f711be0a1c118966f2e2e1c1c5b74287882a1c2438a4231867e019c34481210fc6237c47b93070c220a1c57c87070e124cbc11887e31f2a0a343a788c911960c5c5ab42878fc65bf43838709050e218443695a702d635540cd841c867f019c09087e311be18441dc833f15f21c2420acae1168e125a19fc7e32dfa1c2419f43b980ce1a2409087e311be23dc9838611024a0cfc57c8707265e0ee4118c3f7028a3554369823087731f8c7ca828d0e9e2254464433fac56212c1434121824254bc36a844d1241097639e880e842b0fac47b41d7a95a0dda090c1212a5e1b54490891d286a1054687412180ce075ca978215011e237c09080670d121b54490891d26123e542279435113e5cdc19f860b0b96105c18f825d0036151c2ba8797056e0ee4616844b18650ee649d976e856f2ffc49d8c0e842b019c10a81d783ae54ba12bc6050a5e54dcade421591be0484033952f26824c247ca87070e1244749b4801300224d1488a879f0771075e34486d512421144a1a860b037d04f661793a317fd0496384979a824354bc36a821481df3b043b7406791d2019c077846102ea25b412f86f30e0e1c241f38e5515e2306c6108c19182e500c60f879d0e6a409cb41934e81df019c07781211eba11041f38377024a121409e825700a252b42108caf0fca075a12bd0df23861f94029413d87ce0494242848908823d74aa1821f044e52b4ad391590d6e560cadd4125888232d425e81e5295904860778067260e1004090846d091212142438125048e014cbc18ab715b6095c5938609027a224c6da8543055d04f619394f7027a4f6478f8c67181a01a45df41258fae550c02881d7024a1c1c15785f3056e3e14430886d2b4e078c96f4125824a5a72157c6090e0e232419a84af2b4e1cba092ca9d290a5d0c9b4911d25f6445408180d1075201141a0823d252d0486033930701de0494047808b273204841238e1b11be2c9c1578877112a53dc09e83279c663f34622413d9e5e04f470495ff29fe29c46978ae722a10abe03380ef024a0484123808f01164e6498388df164e386c19784630f2e344ca7b832710562bec25d83a319a23c7c24a82af04660a7418f4f1fa9ea2204aff4afb90561094a1c85e30b82105c18f82330d5e1bcc24a94f51e3e4f6224ac13d1e5e125470495ff15f653fa704cc630c2a382278fd5ff110257aa704cc6318f62fc47048c08892b3214633939118f9105e20b86b6864f0cbc463860f064d118e1978fad11920c9ea1c937d0e3e1c949da841a82430cbc3eb81211bba0c5cb19412580ce4c1c0778401024a21dc193824700a6237cbc18ab704ae125456d86090be6224ca7b84630f2e22b445a813b2d9e50e425d83a319a2106c14e82af164f300c5f58341164d0abe79782af027a2a3c4078f2f1ffe20c46318c7b17e21854704c3410371118e0339307024a03bc193824711be014c55b8257092a2b6c44994f71e5e17cc200978310ee0adc7c2882b08c612ec1d18cd11c122a3ca444e099e5e25746a58e3320020abe797895d1a9638cc157813c9a97318c6228c7b1812589c5eb4cd1a5da31f209ec13d17d1118e2f186ae864f237c3eb90df00a2075c8a088a50e0e17cc15b8ddd1f0a50e47ce886c856f0cd4aba412580ce4c1c0778121048e014c15b88df08c62adc12b8f8f024a3dcc56d854324963c7c1939632964f314462b8c3f2b2a315209ecc4718023124622813d179d0c9e03786d3064d150e30491e70276569ca93872f0a86078c6a58070956f591c3848ae888c75b8cb6a42b78242091c98390df11be095c7c782b7024a3dcc56d86091192230419a95a710e60c9ea93858f1c110ade12b979b15b618246da88c084af1c1c3848ada848f1f947d7955100a1048646f87d721be01440eb81210c1e50e41238ec12091091e307943910c221b445e95a703c605ac94281a482432324460833510be21b4ad3943903c605ac0d2872f0e6612f4b1f80f102421c1c9a841d787e2590c97340ef80ce4c1c15b824701de2adc0eb8895062e0c741888f2f08364c6430786d31e8a1bcc12b879729cd095e465882b1fe20c9a0ebc067056e091c55b88df01de4c1c0eb830f062a095c3cb975708c6183c45c931927ba56ac1008b271e5e39346f595d51a5629c46979451126a249c61a8ae7185d2c9e7978c5f1916304c5f0823d2ef1118e033930701de2adc15b824703ae0c5418782572eae1e5ca49882b24960c9c23186f328a1118e18a846326aa03b48c082ed2b4e1ca4397868d2d71118e98c84150bc63f2a193d55519a1095e7d688c326324f749aa806b08c5075e19393190c1e095c37981d70f2e)) (q (ReplayFast.packedGroup 6 0x1340ec81c91f9203943c9856127a11e4e0e394b50f2602ec27d860b0aed248e22b89228f27071ca5a81c90fc2006c3c94b9f8c2e185463047938c1615dc724872a873f085c22b94e2807f044434583ef009a00fc0468119022e07648a98b9f073e006c9bb439f8d160fbc01f81d91f92044408b804d038e48ec1b984bc807f00fc088868b07de013407480db01ca04e41cf80bb0f2615ec297853123fa04a4195978c873f006c10b93171c32004c1cf853526e91e4e05d84fb28ae01c419894a482231a2c1f7804d0faa52ac08891fd0a6e1e4c06d88e311c204a2088c7d507de0134a58868b0222071c0ec80851f9214cc072857d0af6170ca5ad45729e201c2a55c24f06560a62300c5370c0215e2a52cf91053212e41cc82609f23023c045832b0532371c25c479387de01347e4857d0af6077c2e18665a8ae5294038439f807a04a410b8249052d00fe1f78377009a00fc7c88298807f0fbc1bc821706ee1104a98804d04fe07940a3839f0cca093c3c994b5007e559c24c84c0a7770064094466587de01349dd81471f9219941cf88e69f2312d4a55403f87de013401e803f1f2212d414c5569838e1262ab3c11103b23e42ab0c5ed0bf21cc297ad2f51ae656a2aaec0ab0316330aaadc7dd27e71a0c9f9541f81d60fb4343941f02a1551648f891d2a871ba491e553d95be18d2a9bd2510ee2089c10f94050b7e01c271ec19f1b2929a637994e11c7a323c6088c93120221ec49d8c3b0e0a1c1c3848e590daa423c6359113190236ac62e86150e6e2fe41a08a171d6629445698bdf1d5e24bc1958bc308da07945344e3da9c21bccad48e3d0e0a1b548478dab126e32346078c7f2a1a31a462d8bf712021cdc1d58341233225fc50b80c301a22ac45288bc111da196c0f287b50f6603dc5ee8c4b07de3e42a93c2330f29423e36a908ea82f1f24a0b53b5a76a3172a28cbff18662ec41a4945096a721445a988c29f0718147c154ff802a556aa7ec7c9235153e65d78eab17c92a9600a801100262a92a73c801081153563458728a99f1cdc619548983b229a2a41c7970f2951564f28efaa30356448c05451985e30dc6758737247150664ea865ca7af2184462487f90fe4f5a0fec1fd04b1500e11e827aa7db4dcc0fc8260a7d7303c1d58bf6a46f25bc746894d246e041c18153dd9992253474689a1054210bc0b0840ea7b70b7c16043e9844a0fa41ba5029a05205829ebc241169d4b0601c803525822d2291bc9771992041c3a551df9b32324c91b8c7e9b3336648ef8bde9c1337f46498c7f0f66312a6fece091bfa31329dacc4d09e23202704c7ad1c114ec669293a3844601c2214c429199d4e664848737150525f601a897ca72712ec260943928ae0bbc0cd8468a6ab30544b58be6a6a33d3c623934d8f6631ea9a0ce451785344e6048be31a262f2299fc7d519a139564908e551239499e6288c5b187e499c62b532d866a230a984c32911854bb66ad973e827f12fc09f84baa57f013414a52b990da251a1eec3dd009a5e3a94acb7123462db292bce57183d493e026932ea46f1ed45ee5223990644645f051c38bc650628d9cc831b9e322a8d0cc6d178a2fec60983c32b9132761fd829296972d2c64e8bf8a2c758349eb8baaa283088c1494fe187de3f82886c21f0ee1426e64a8bf708663092740ce811841204eb29841c90232044409502799221cdc64150238a66137a800c04f0af13fc61d38c109b9b313c6368dcd19053f5e113909a81eb1cfc07a4fcd80e23f2e43688c505ca34927e3c3311f8d3ebe199822105353e3e02882949ee708743b54f4f8f361e9c6224f45a8ae2e2a79cc33305360bb44624f1f990a319c624962717b535466a885589d032fcc2198c8a9cab3d3c8e04e1ba46e2482466d4390839204646688109c131ee46224dfd8f5e32026f4cc950f5a320a3b0c761027536de6478c811062325a6dac7b30f6a2f3a689cb2b1ac246e2687c5330ae93346127879496df1cd41a093ef041a5c725abcc1b2b362ff25a3c0dd0c912c9e2f182ed1bf92c568b5882895f70facb8c4af98ede235c2504af1986a2ec46178c2b179a1dbc5ff426984d2322a55bd59f18412a8e91a972a94e71b6c99f8921246a4afc325496d8ede148c4698ea48edf148c11e83b3020636dc9f7474f9a464194114806f0a1d04f609e8c2c8e2b22744144415882a2fc22a1cd092699145e38f937c892b5a6c211446391b60242230c145009d112e2788c411d0a2eca20bd0df0d1215f47e0804e882b315412b9752851b0ad44288822850f1e44462425f8562108212bcbf106823022118d7092d5d05d629191aa824b50e425e4121add6311a077c7e52aa1024646e806791d2019c048846102ea25b412f870707ce468453991d315e2145a048c0670d1204840488b152e921f8c30883e72eaa1c1c9c9959301dd024609080670d123f040488f5d08820f9cb36947723a6130c1bb8caf03ca52b4210409182423f5c033868911be3f040488489090e049494a87070c0a1ca439895930d76569c0f288f70f2e08c441595b32a5508c670293b306820a3414383a92ac1049624384890d1238f48e981250e0e551495c4125890e1224ac986052529024609080670d123f0448d8231024a21ac04887070e124a5412b833f027623c4b3194390da6173c399910d06a5) (q (ReplayFast.packedGroup 6 0x1f2c0488b8f0c2e2b6c53593690e6a237c97d87e5222a19ec9b389032aee2aa485186bb260656c452e50a39206185c00a801300224e741a4962a9af30054009801115b629ac5578d7908c62e3c46d93690e6a1e7446f803b214644741f588dd2476521410093470125428e2318b8f12060054009801115b629ac55788db26d2237c97d83411d1e589a6bcc015002600446bc846314b535e60098015002244546bc8aa9260e29748518d732239428e46f92fb069219ec9b383ad002a004c0088adb14d62abc21390e92cd135e6009801500222abc30b8adb14d644543db867b26ce237c97d83ad09e21afc3188a49149a33b44f58d79223a083421c93009af3292470b8a431a5e0054009801115b629ac88a87b7155e13c433d88df25f6236cb8b9369153a08f45a7909910ee17f4a464adb8a9219ec9b388df25f6236c3eb936915b64474ae791151af256ec552873d2e2e2a7457c96269af3005433d8adb223a1f5cae7850f0b8632e62e5806f2f0d2b6e00980150022236c0488b8f155e2b6c35d86bf28c12b6e009801500222abc46d8091171e185c46f92fb26d21f5c56c8aa910ba2b6c65c8907123a2a9472795ba99730d0499b934895b7217400a873d0ed22a9472783d495b355dc33dd0a3002a004c008803b0e9e445446f92fb0cf6447446d8ad90fc61f5cba18a6b2c4e4da439a8797047a005400980110a46372c54289d50126296c0488cb9153a1dbc46b8ea495b3428c00a8013002200ec3a7867b223a0f9c46d9369222a23dc46e94852cee2b6433f809095b35d0c29187ab11be4bec11e8b8f0126295467f8dcb1e461e0c9a28aa510ee212cadd882115b2560a3a7c7e51af119ee1aa8013002a59c4b3b867b15b61d3c9a24adb8026005400888df06aa00ec3a38ae915b519eeb3b9743002600540089671155e118c5c78617222a0d5401d91fd2cf629ac9758a9d07e619eca88567b802600543a7c7d70e9d59de00980150022010401d9230ace3237c97d9115074e004c00a8011008200ec46d88dd26d2521411e96712e861f8cba486830af6556c54e84e114d608343cf812d223159c646f92fb074e1eac291896d153a0fcc34388f716de1f5c9a2496d847a0e9c1a0810312da59be76e8b96a4631a24918566991b64da2b29c6e507a948c63f19230ac93039c0f081489f27182c7c95643a98e190ab19c6110aed589e46e9484ab97437c89894ff87ce23daa30cd4115513d9e0088015002601048518937127224c4a7f93671552589c9838d7315fa38fc72c8aaf14ba403c88e8aa5171e29ac30b83430e6e285c5598f6710ee22049b488e30f2a4bec3cb94609ecf24dca7f8013002a00444988aa91ae624e49b396271c7e2e3c5578617223a4c1c52e8343201e2bf45528e5914d61cdc50b8ab313062b547b38aab11ca238ca4293690dee5cfc497846d2b953d9e0088015002601048fe84790dda24bcba186f30dee3d9ca42562ba60e2972b13c0150026004449b893129fe363455456158c3e1d0c50b561183461bc2affc5c30b921cbaafdc68121e157d60678632abe3235c1e18364abd7237446f90df03ca591c574808d2cf5575656a892e83cf4cbc04690090e521cc40ce81e6ab87237446d86890fba1844b3791d3011e0f9c987948d2b7b17dc2be55b38b0a220c40655a38d123f0226dc5e30346136aaafc5e303461dc426dc5c909b6557c038559f87c65c62acdc8fd000a02a4a2c91e90bb6162aacbc5cb1ae91d863b0970eab2b07240a755878fae4132abfc67f237955e61518408885310ac21455758dee4532a67d61508e6533a570c4210836070c5704f6988da106c7f54b9f9ed22e7c6284feb9fd657c2ab9cfff1825559e806959d072154d66378c79106231ca5afcb5f18c153c685c863529c7313c2788c82a96b13c473c54b1980e11cc6184f69973e3da2a52cc3d0d7e30b2a44d361026d51ae38386050e514fb63728e1aa6ef24044818c72968f1a1c5a3485b9242216c7a45375847a2e5a99ac22700e13f76100836a9eb714742908cb2825b0d045388a7b197e257c4f58b9704f204b41b34a67898e14aa2b2c56500a51fa6385946a8ddb0eac1a087b32525169648f891d089e3d222b0c745142d157683e897a89f749343769332873f1574287853f0c7e494a144c53309fe15e2143c0711b2a3d6a09cc04d07de52ac19b94c126e6428c0ec813905d6130a09cc04d022a0cdc1f794c126e6092c09c81d900e2522426181c7033e051a09cc06d00de1834117850910da0a1c2bc41158d1600fa089c3ef009a4fb414c403f807e01347154111926631d201fc3ef009a1a2c088803f0fc21fa4014811314ce045499a856108ae0e7c01e85311c4e0dd409c8221051201c425c84fb1fba16942bb4fdd8226046408a8111007e1fa4014868b266a05dc08d83ef009a3f74195831905225cb410b8071007a13ec2ca96109fbb47f424c85350882108415a82bd00e200f427d8fdca66b0fbc07281df1f911696a9a84df0b76179c2d24ccd992632246668c8e8f275cb40384561a6ea00fa089c3ef007e158408987931c32039409c933526eb1fa43f394e0a66b115cad18289073a12e28a9c52f0aed386634583ef03ca3f223c9c68b0f25158634585610f2703a432487f50b9254c22b0c68b07de01342b081e52669158601f868b07de) (ReplayFast.packedGroup 6 0x24c4b27873513061ae4b4b83f117f21a6c63b569796c633945e38bd50d371a6ca8c564f874630246408ce507e22f5a96fc8f91056593c96f8bf0ac9f0e8c47c88af105624c4b2783f117f210cc48c86bb1609593e43b882b2d2e1e7cb27569791f220ac5e392df88664b7ab27c7352d2e593c2198ac6ad2f29fc5438dc113ee33945b153858746307c5fe8be51262309c1f883f3270a2f2c5d7879f1de208f40965695916206f426183a3091223e40e588af08da37e41f3893117be3044582823d2816569c62e8c771902398430b8c272d1b0d2491c900c9d0306f40e581c3116231ecb43848909863084b468e8107ce24c46444e8191f220ac74092df92321aec96f568d87462b244f2893119120f9c1f88bf316762f62b43c421092555b6246956cad0b06f40e5967f8bc64b7ab3dc8230be6209ab3bc1cb002159c6898841cacd3039c0d18646ac571a1c1f680e90299589e6258933189d33a66258ce918fd573e210841b0386125aae4c67f28f2191c87880e181c20212abbc3412f2155368eb90aaaa633c944094aed8c2e42e43188081019e031c5765511857a1082837c73f20dd521e2549486a5471c349514ca98a2232a40425479a81651e2a55c76b0ed2089c2868070a90b03aca3ec6e70c8d51862e3886ea8030bb41154dd3a1721afc6e950238912106a44ec89b113a004218ad401062a35f624480108f1b408ca308d7d0f1a32daa30c45707c60cdc6ec8df9033a2cba95dc07106625c1a6bec3e31afa0894a25502388ae0f8c8118e2706ea037c1128cb71bb2512a811c45707c60ddc043947d1b5514f61db8bc0810f0f8c04485cb0b82171c2e692bb010e115c1ba924d042e021481184df00a214f43c594ab00224f1e0ee93c7097949ee43d8c92810f02242e585cd25760f8c043824b042e3f7c46d94e09fbf1f3c19b8292810f021c04485cb0b820f8c042902328c203a41b9805111b653843e7927a810f02242e585c107c60ddc1ba80e3042e021426f878b1fbd021604280869fbf236c04485cb07c649342e0902309be0144a55853d00225c0ca7049a5934a0752044c3e3200a515c7ef40878112021c008546187c60ddca9885e32883172c325478d80da48f43c6543ba8161ccaa10c84f0c1e2302a0dd439091212fa9b4c1e50d163f828d7c0d1041a0e9c1a08d771ac246ba9b3cc5d0d7e31da9a3c899112e00429a2c72f0e5a184434853258dee31e297fd12125fe32c2980c307110e25ea97dcd750979135647e8a0114be2b2420584090d3a24640fa84d50b5a0b3c81b52bf976e2f4c6208c5125d6318a64ed2bf19394b4616e833aa4ff006c03785cb2809495e60d8349180947f633e90f880771a2c026803aa383040c6758edd259d46460fc82588feb50843fa518d9e46340452d5181806a00dc5cb8b349b530fbc6d45179939a25240ae82a8a28718740dc511d8c2e1bdc78d51158b4a3654228c6eb08a22482874c6270122301c60587350c2e301429190e8a2271bdcaa650e9a60e2ff44858d731e661bdc541483bae2e5914074883b2815438642990c1923a1da42e48e0ea147303c604879918153d9e6258bc11f2a2f726bcce6d1d562ffa652c9210dd633825c7cc3122f22f5258ec91d01ce470258cc8dd173d2be64f889830e6a495a56dc08f092d2b662788bb2955f172c3214aab8c86191c2e588a0954b11344908aab154a1b6e36d84629557113448f89210b9a2a7400b8aa919c201c490e80bd28352aa60358b1c954b113448f89210b9a2a7493f82e31e9601c48c081a103f62c6216fc44d07da49341ba837708c6039406d8aa105be01c448f85cd12412a86226943b26492a76226891f124235246ca8869032e564410f915894130d9c1b1818b05b62822535c04509f1298e11e94de94bb212c4114a5b876a08f47904a5791aa0d141a3894d20da25ec446877c9473241c8c6436d90a6450a17ccab1197e08f41da8ab919fe1ea43be88d5071e0e2c0d9873f0f0645b468889c506da040c083923f1992464417c485b9ac64302020c85b0b4900aea6580d1005500ee30887e70af900c676a973e803b0cdc3f38f64802b1f3c550401180223d9c8894011802a004c0088031003a2374a4288db26d224ec499887d26ce2aa457e8aa50e7a00ecad197430f462b9c54289d50126296c84780908077004c00a8011222a01040098011002a00c400e88db26d21e944998aa912764d9c57e8aa514ae447446e948500760dfc791823d074e2ba45438a9d13ee572242dccd510b5283e3ef88530b4a5cea420c343288119ee42087828083237c5554031802600540088041007600c4918974280630054009801115b22a7401880ef14c500c65358ad9153a1a1c0088013002a2374a428aaf268a236c9b485230fae237c97d867b26ce11cc11e803129364fbc52e8a8713ee4b4488e8ca50a1a5b82018c23d0f560eb429180150026004451c8a0f0062234c46a87410e7a1cfc9438aa513e627d442589c519fe27543b587830cba4a6c10090c721c12b6646e8ad92909128657c88d309412abe46e9485155e2a7456cca6b0cf64d9c46f92fb002a004c0088ad9155233145c7861d0dee38c4b154aaf8022004c00a8a6b0d0e2374a4287470cf64d9c46f92fb0076236c9b4879d0a46134488a8b37075a2dbc88e4a6b802600540088aaf1af2)))) (q (q (ReplayFast.packedGroup 6 0x242c39a9238893b0e04a1780af0f961f94b77849d17ae307c6318c09186631ec291949b2ca63cba24ec381285e02bc3e587e5093a306c5f68c2f180a2f4cba38c64893b0e04a178f33015e1f2c66287e52dde12745f98c2118e230d455b94af0c3a242c21389e113fa284c4bf84091e5e0a741ea884d104e1aeca48449d870250bc0578cc50fca12745ff8be317922ff4603861d1216210224ed6ef015e1f946628381285e1274291873527de2f545e58bc70c3a242c0ba449d94fe370424e861d17de2e3c60e449d950a275473a4381a60e0e021d2c90b1cd90e067f580af0f961f8c3f296ef07022f5c60f8c091866461c63d8edd1e7d0e06b7780af0fca1f2c6628b9f201e438c3f18e6d1cc62be456a892f10ee28043cb890d21d20e945e38be517ce56b45f983ad07010e962788f33093a05d461a8bd9074a109c89c84f112ae34e44e48f2ea1c7318c60d8bed185e2f4c4208c649cdb31145f48c17179e30ac4208c469cc7315460c8bd118ae2fac4208c2c998b02bc3e58cc50121366e73186e51b36466a723cbe31792300c5d692eb1801387e6038c6f18862f545f78bb9235e314a6bcd2bf17d928466068c2317b641845df48f3811a022c45244a397960d0c5e3423197b62f3ca7d8bd2815f02bc7238dd92e2624840cd8ac508b65114981884d10565bbc118867f0c8d08c646f8f3311b63cbca9d88dd00ce549c5cf88d9142e25d44f589f714fe33b455b8d55064e1aa46a587591d1e49f2057ce471bb25c4c490819b1aaa5544723884d2e264c0ca9d944511be3cccb77886512422b1425188db1e5e23740338b9f11b227dc4f58dd908b6066c212817b29f25ce45cf8f33015e5bac1188d791761128e46d86470d06192c479868700a24af400d977a818303040424415a68e387c00840afaa763faca288f33105658b420a94f91cda260c46c89ad12ea28044fb89d519da1024b9c92c12e3208040f682cb015e2f8c6bc8bac815f260c5008409081623644fb8a1104c620acb46838d2bfa08cc0d780af23c60c8445e84a30e5e025c3799259274e484c98089bb28c939b687184150e6e30dc5df8e6d18b15c663ae8a77211953e65fe94f918315146a288c14aa4f2fb46288bd318c63194602938b18cd438e8718bf0823b1464a93403d823a00f2a29d4531846242c63957139c8e2194b779711909a3942b81c8db2ebe2fcab80c4792af9391e48e86e91c8d5bf63d883789c8f237446f88db123a247c0d196ef00e248f46ba943505c20bac1738feb1e66232c4618f8510ee1b9436a87210c222e7c47b83a3201e391c8f18af915aa24bc8f996f90e6a236450b89f714fe1aa4a5e9624adf3319437b8c70a3e747cc6374af99e66279457c8ab6a3c703bc7c74e47a3c60984452801b1c8d5bbe42e87d721815bae5d58be717de2f945f68be32dcb1bdc71851e386360c344614aa1889a478c21080bd03262a8251acbe9261a2faa03ec5db054e274c51a807d0dfa5b0ab71c7d92e9d5b862e682ed1f6a21b443956d1814624c449b8be11ae62f72b67c2e91e9151be5ed883117ad4f2628287709f7717342f18fba955b2ab419d5041a7923d22475c1e5245a51ba051cbc707862ea480981e520220e8c4758931126e2f845ee94c3014600443049041090a2f2c1a193c91e925b3c39753c988b24f22b67cd8d17a239645eb86090e0e17e45ea97411e925a745e791c5105621346938bdaa38b24942539650a0830e8c8089013178e0f0c5d4893717ba0794a61893117c2028c008860925f61ba443191ef2d3a1cbc33a8681179e1bcc2f885f917a647144108bdb26ba4102051c1e5091a4bec37480a2a9870cbca6156cd92fe29c45218d2b06c218d2b5cc1e507ca115c261940f066a37647a48922ad3b0794345873283e71d0450b81f30f012b6656c8bb4ad2f1b94492564f847209caaa1c41128321a8a8abc457204a593c6704cd999b2550c652506182060ecc7578edd2095216642c91569037006c830445f8fba5a7440d845f2d2d336e00d8d229177115c6ec88bb19b60ddab5bd6af08ba117c6ca95379e922472005ca9d10a633646a4800b034654dab57c91f124221a47a440df81be0212b4ec8692e6953762ad94dcad371bdc497569787da516ab4ac84b20915a1e25e84c3061e0ceab42c3eb06ed593e1f38b00a2af214c6a4891d034601c4175955f22ad216642c891d2adb34242e4836ca833277c50153e78bea4e160e48010a5bf50644d64dd78ed21dac3d88b211ab34adc2f9882295b7224c44a8010915b4f9c89a481b8fba0a1a34dc08d15b519ae1d38dd689d325242748cce8927212c7da884d105621dc44a881b1126224445688b10022070c0de96852ada1a6c6418c8b09265a1c5fd8c131916320c0de846d09860e8c6eb8be10cd60fc464b466b88da320c6458c1317f60e8c6eb8be107de2f141a0879b25be3eacada838b01f608cc6ac879b16ca2e940bd94231a524a2c270820118be0a54028866b16b54b7e6458c831d031e6c9304dd786823bc46eb8ce489271cd46098421092630a46fc8be10f3e338c67f84c307ce27cc52d8c9690333404671469b912221347da88511096206444a889300225a14ab681c310363a04b4388f9037a072c0e188b110ee20ac236848909860e8cb4a8f33270a4b7c5648ac313ca27c46ae89fd125e) (ReplayFast.packedGroup 6 0x528c094468f81d2559216fd16b05bd019609d8065257905d630e817485bf019495e8820807f453c16f803f18ea236c048955b18fe1fd45fb8c870d1e152409590bb1ece41de1a08735074e1e7c83b50bb85be00fc63a88db01221fd45fb83412ab631fc2a48c87025627bc53f8f67047a0e9c3cf90ba8feb0fcc3fa80e908a60dda8abc23d074e1e7c8d2403f91b6321c16f83f31f2e31fc39a803f0d1e23dc3cb88df181e04ac2a48f67074e08f41a088dd18d2240c30e8a1713de29fc85dc38b12522d3a01fc2df07e62fdc7cb803f1987455ca25403f91b6321c16f83f31f2e31fc39a868f11ee1e5c46e8c690dee187446f8c0f17ee00fc5ee823d12062e7458b8c9503ca20ec62d86bf19aa30941a484792a364e9c4f78a7f111a4ee46618dca99ab11046c0966d28ee130a661c0f70212041c98d923f01860d2c8e48ece92f3056c4bc44fb8d3e1a740bf84c919850b7e3c490bb192a30e42a488db190e04ac32782df17ee3354a86809118ea3e547b388df2706303c22fc23d17ee0d04481928713de285c51c8735191a216463f42df8c9e236c643845f18fe1cd416f8c2507da1a3c7ca88df2c6a27bc27d89052a35335646f955b18fe0d5461c854911b6321c0958c0f1f2a3d9c2b1879f2eda113e980844f19aa3d2c48e530192421bbc670527d81ee4b3a923cd69212512961a0820d12fe1292868c341041a43428f1d1e30fca118c33f88f708c60fd41f591cea3c7118c7bb886b23c5473eabf970f0da2473a8f1d52f0cfe5c3c1f8813b11ed43a69a387948ca319445d68be307762ffa7bbcf7708c5329e1f58ca69eef150c76b4a73a6ee53dc2a1953a8db7240461b45438db6118c55189210d0e50d42a18a729dc7109420f4869a8663d2c43493049d132f1c94f8bf49c8f2f9c1a08e469cdb02bc8a74e47979a4a7c61b4e1f8fbe529a6bcc93318ea2f045fb920b18493436a6684b32c22525a662d5f718792e1e5dc8bb3242a2eea51acbf7146a2fc2578cee319c92846a4c872c91772efcb178bbc8f97316c5e88c5918ae4a7c6014651ae1257945f3449d838e199a23bc585286102be46f80ae874b0d0c4d643818a46491c73a40af8ca2331405787e30fca014c3e596ef093a284445d942f11ba2cdc1c08c43074a305a1c0ca11117602bc3f296ef0fc6014c24e88dd166e0e043e5942f198a1e5c74486f708ed23ae37b8bd49177284447588bb015e1f8c3f296ef18aa30fc5e88c03185a1cd47bb852329364c1c60c4a1191d622ec3288cc5015e1f8c3e587e52dde23746c68c55187e2f446018c510e6a148c9f78a7f260e2bf46b98f33139123ae45d80af0f96315c6c688dd117602bc3e58c57093a33143f187e500a65bbc59b96f90701127645d80af0f961274475944318ad23ae24e9443093a2a9445d80af0fc61f94b778c55187e2f446018bb518321cd41a4876f1eed127645d80af0fc61f2c3f2879711d61274a178c3f17a2315c6018bb517d649f4b3a83bf008a0d045c388dd1f1112763288cc5015e1f2c5088bf318162374b7c849c94233ccc47588bb0ca2331405787e30fca1e5c39a8a11187e314c5e88bb517d6306493e9675077e01144858d0c942323ac39a8f330ca2331405787e30f961f9446e8a111792301c5fe8af117c5284605787e311ba23ac39a8f330ca233143f28a1117aa2f3c5e98ba91796148c081890b25bd284605787e311ba23ac39a8f330ca2331411e8a111886310460b8be91766040c48583a724720e3a508c8dd11d61cd47998a111756352e3b78bec942302bc3e587e311ba23ac39a8f330ca233143f28797041a0e9c5088bb9175e2bc648588411b1a2bc2508c23d008a1dbc13c8c1b120a257c46c48eb815e1f8c3e587e52dde2fc45eb8c4518f630245dd88dd12da318a45dc651198a02bc3f187cb0fca1e5cb7786271cda237c45d930715fa3ccc4e48a7f11d6387c46e90e91e5e189c6bc8d4b04621bdc5088f231c8d23ae46f8e6d015e1f8c3f2805311ba07941f98ae90d1a591c82081c911d522ee05788bb1cd943a663d90e9188d461e3748d74a27336e4261500d88de5a32736c0af0fc633148068c4312061f2c32887e52dde4c1c6b98e6ca01b35cc80650e997e62f649758bbca01b237c3288cc5015e1f2c3f287972dde0e0423b88dd260e403c37b90e288ef31bc5ea8c0718e230c45f78341047a0eb423b928691770f9c22b88bb123d19466628651163107de11b81f69e3f31c430b8c5696df31bc30b8c548ca3237ca178cc5015e1f8c3f280530f961e5cb778d8d1e3e1a1c46e8e89166e18741c08c6f18862f545f78c0718e219441d38b6e9e3f3634a178cc5015e1f8c3e587e50f2e5bbc73188dd1d1330bc6318c41180a2f4c6328c1b1e7e11dca218bec9cc7235c469861d18862f545dc8c070ede31c269ccc050c3a301a24ec3811b1a02bc3e58341093a0e0466287e30fca1e5cb77930715fa3cbca2989c912ea29fc5698ced26423c7cb808c4717b23a2462b4d01896a07645c7cadb118d27267979453142d12761c096ef17e23024b7780af0f2e1f2c63d87e517ae08f41d3930715fa307c63e8479201a340474b438191ba0e0223bc9f319fe27144f78dbb0e6a08f49f7820d08ee152c88c4381998a02bc3f187cb0fca5bbc1c0942f1e6612746228c41182e310c62386a90c3a)) (q (ReplayFast.packedGroup 6 0x4c0624d8aff27f624ec94ec0af184926f64de824489d343643ac8757040e13a2913c1b1036e55ea23ac349129a25244bd84752af14726340864721e203721c0c73507014636a448632a27724249ee44fb804613ea787c79d1e1d330e0578cc2a1372424b2f412d876604b27bec64f23913dbe011955c9ecf2404b804f4d8682489a70fc01b1c3d3b661a4913a9d8b1ea48c64e6d8e7a56ca43fc37f299d05ce4488ff481c71e6443f408581c602120b3c167010905b60b6808481b3036404240dd81ba021206dc0db010903ce0b98084817b02f404240a5814a021200cc01901e505de00c8176802f005c0bb4123802e048a094c017025138565ea86bf17a135e6a528c3094231b9c92981991421214e42a885310965382687c0e70dce3852556c6f9021242aa42ac84b10a649446878e2706da2ab446e87df10aa237caa8952f07e2078c6868e6d1af23e9a736c5ed08da0494aeb4d79a8f61afc4998bf717822c446074d0d98ea336e4998c7895e35e4c62f4aad86da4c0c3ef93f28323066c0c8951091eb00fc5e045e7818642e21b6c8df10a6343c713884b1ece0db42f387dd21be2374aad85ed28f624cc5fb8bc1181e316c98a8c748bdb2e7c63c8c132b6a2f1463689f502061bdc76c45e786da3d9c4298d0f2812389c928885510961ef498087ed0bce2fec6098be102de0d041d3823d19ca27cc4f88cff15aa1e0c497942d1e99179e499803f17ee2f745e08c0f18b631d423380d106822bc485c436d91ea426c1b6930508da3d9c7138d0f24a2214c42581e3155a57742f385e31a1a1e322f3c84b10a6343c713930521363d9c47a88dd08da0db492881e3155a215c42a8d791cda1bcc39786130bce17b44148e8b19b60afa736c8dd173e3e944998e6c9af3023c04586131d892ab642b8855109650e47be84bf20ca0cec94e830b2b0620a247ad09b06da4c142368f671c4e343c42b925110aa214c42588f528722ab47b784be91eb11b4aee88f503c65a1c686c3a31af2575a47ad61103364c8426088f51a1a1ccc2f5872ca6430cec047808b0c261ccc39786730e25426e1b6805308da3d9c92881df07e612f40cf92b486db3d9c3ee90df0fba4c142368f671c4e214c42588dd06da5774aeb893328f624ac5fb8bc1181e426c4ad53158d7e2c421b6d25110aa50e47be841d20ca059c1b65305aab64c0e7b3925110aa212c980c6e70cfe46c60f191b09ecf214c7b3528798ca1e945e9431f85760c7a91ad79d18794726b1896230cb639d40818bb2a34b1b9cae45149833606641bd5113843e07fa85dc6f7180a11cc6174f67909654ba77bd4d118ad389e928885510a6212c71393151dee585ca97945700c939b66148c1318da2f848308bc480cb130c03284bc9c4f214c4258d2d87ce54ba687c853109603c4a7048adab4e22b20b4c16901091c5698b82b981be0dda009c2b9002503c642b95a701e2005cae4846281e3494407888db012203acabf42b985721c52078d25111b60244ba2957f24a2066442b95a729ca215442580f1229219fca4b4ce98502523c6904b4789fe343a58ec1e50d161caa3f4c6710fd11fd658e87f517ed2c761a18341184a303c434c485088e379c3c6891e8feb53844348c0f27d2115c3fa486986920d046128bf7088e389c3facdab123e52041ba478d8b9a12f425d819d05d201c23c4c7b527951dfe22b878d123d117e1b386351a5a43d21fac0e527d10db627f808480cb0c3ca3b403f8d1a1dfc736877f00ca316c46d809118ea185c643803f11ee0e8c1fa83ed07e62f7422f8c38807f236c032809118ea240c3bf8c5b0c2e00fc6258c870f2e2374634852301261bdca778a5114b2358c50a89f70f12409435d8cc119d21a7427087df001616041b6478986fe321c0208c252c6a58843ef873518fd1dfe3bf88f707e654ba3bfd52f07e6236c032809118ea316c64a86bf007e312c64388dd18d2148c37b93971b0e31fc06187df00a64ad2032c7f500ca1e24343952f0dca4fb43238b1d232901961f9868711ee237463488690f12138401f8c4b11b6321c5a38c7502761dfc4158c7f10d6019443b938e968f237463487f517ee21a43c488df181e0d0446d8c870d0e00fc30e8b470e6a31fc782c7df1d33014c59b4b478f2e312c64388dd18d2148ca0381b9142e21dcae88a7f05be4fbc3ef8bdc90d30fcc3c488df181e1fd45fb83410d0e00fc62588db190e2374819923511ee31a45398c8d2ba231d43cb861d1d411e26343803f1896236c64387892a0a2d1c64a972b18ea21a446e903318d2323473ec52319531874653c73d222521a63c487f517ee237c46d8ca713de37044344ca79872303c5ee83a7190e08f41a0928690d32d1c64a87f517ee237c607878917ba0e9c1a086870c92030c1b283672b160834612886918fd2d1e01f878900a6237c343893518722cde1f988dd03ca2ba4aca95ea8f13237c60787f517ee0d04343803f1896236c643864316b62cdc63f879d0e6a237463486e5192a501c3c4970f281631d419891432e0e21dc58495d0966f1f7cbd0947f0ed11fd634380e90c9200fc46f81bb0fea03a41f686871d3249346538221010a1404b3480708feb1a1c00b8019168e39f499982250b9232a20ddc0e907da014ca0f81bb11ba2cdc286924d2a2e0de20ddd62b07da1a1c78281bb168e) (q (ReplayFast.packedGroup 6 0x2d9c33f92e7009e51bc46f9573286a31ec415944311ba0eb44b681bb0fc61844918833f0bee2302926c8dd23e542c6022918c89a323a45b3868d09a231ec4868db7249a0244a9a8f2f04a62d9ca7a8e4d2e9206ec193911d216149365b388df2862393286dc33528153ffe48688db0aa9332e6e088fb08660d0cb0a8ccb06c9388e9a392cd166533ee385870d16674d1c008832f118515861a585608d1f085c7ef439da68e231205fc0bf073a15564988db6881b1a2c91643ad98ce20c4631439d875a3ffca95974900a60c3646f826f8d1a2cda129cc59106231520ddcc491062311205fcbe1017e2fec1d383c1283d02fe5f083ad1ffe54ac05f9573076a36dcba481bb11b60c9c62f88dd04dd02fea9583a31ffe0eb446f8db7192220ac2aa80bf04a6045c9bc81e52985094e08d88e518da4c9c4718c8b074208cc74b8a7f1ac6094c04581d904b612f40fc945706f21a3c30680c318be388c767425382360e848c4937904a60c34599813f118e1834a2b411b8916123400840bf8aaa3ffc1d688df1b6e4c9c05f88e52a56436c67d40bfaa56155430394f71ffe0eb446f882b01ee046c86d8c6d038223041ce8c8b0052503ca9a80bf196a30a430e86f71b6e4c9c6418c91106a20cc8138b1f174a2d941d692cf194e29442938a17286610942064cfb98da54ac30394f70746237c8138c911056070446088c71916555401495350dee187467d8233074211b425393a7125e493456a8c5f148e4f7c711c6bb2d3933ee1d18e9714fe358c0f2969d0d16388c35d814b19f6317a86dc5f92d79155647188e5191654ac1d18fff1906237c3f88c4f1b6e4c9c5f09027192220ac636852304de317c34780e90402155488c84e121b632a4a9a4555989e31b42918a7114f234bc5158dcd15ce09ac43b93bf0aad09be6458c4f18da148c64194e304de3734132826b1b7a5dfa137ca7f150a36ec515911904de15521d6d44b17c20eb461e544ba8de512c1d68c32a89751bc4188c37075b0f1c1d6941ea8875e045f85433874612f40f28fffa86651bca1a83b307963ffc46f8db6a86b2efc4188bbaa8672f845e283cb0766507e6db941591be55ca9eed457097a12ec0f19361866a01c2206c351069e28544ff88d711a240dc4a486a510061614890840ca4b70d241da878883831f3430388c0817f02fc0e08016817f02fc0e081768ab71c5c321855b2aad13a619993cc80bf017c2dc85b109d2424cb8551239116355a82ac3d92e093c163e793289e0707946d44e99908a25ba6c4cecf0c6243b492d464da816193266bc76b2956089c10f91a487ff236c1ff4bcb9e0629ea5d7c0fd018e18d49b0813287ff0ffc981455f99ca235467143ff975e157c5e58f4107fd2ff61b68dd6975f2f2c6128baf2e924c0a5d7cbaf1b12024460e8c19015e30a435f855f17961f7434488dd11ee306c46f8bfd16222f941f595c297974c0c60b8d891832024460e86170abe308474c8c25015e1f5c46f8c2917fa1afc46e90df183656745d780510a4619745288a551ac633fc6608e8509c22f94add97711846335c5e54e998abe237c74c90df0d1a3c1274ccbfd1842305c46e8c1b0a46362460c8091183a185c2af8baf00a23a9474c8a510fbe387c1f897711b8248ec5f282012aed3a6660b8baf1796306c29187a3047a3a9452a887d2245362646f8d889bc31f746f04d89a83e2f2c6c48c1517fa4154610855f2ab6305c0dd8baf09424f726c4d0551842507c5e58d89184a1e945fe823d0abe3a64aad8c170cfe53fc46e8761183621f460e8e630a461bdc33d50559842507c5e58bfd1b1230945f2893b182a3a645d7855f2ab6305c4b693dc9d33507c2af86872ab63a626c4cd8917ca157c3eb8c21283e2f2c5fe823d11ba556c60d8c1703761eac2918baf2b3a0ecc0229415137e289413c90550aa936260578c290abe1f5c610941f17962ff46c488dd183650bc5d7896d2ab6305aa17c6872099507ea0f83f12605507e2af87df1d0719fc47b4aff8a4618745138a510cba1bd408084f88abf3a0c60f8c21283e02bc46e88df17fa2bfc33f92e7179650c4a178be529fe1f8c2af54318cfe4b9cba48e98a85f0e9c11e867f2b3a50ae5cb907713dd157e6108c1f1d0619fc46f8bfd11ba306c39a8c170a464fbc54289d5012630748de970f0da2157aa0fd42b18523a0c98193018dca19fc94ec6431242565c48e4e83acc230840488c1d201e507c1bf8baf1832307c9808c151d063094a15879918522bf4611882d253a2f94799938b1a4e2f2cad18c16a53b2bf41624e8386fe185c60f8735015e30a435f8e8311ba0f9c60d92e9253a305a741ce8317c950b652186329d073ccc741541f984230640489303183a185c60f900f283e305c94e93dca83f307c39a83f32e923094a15879910fa30a466188df1f2a2ff47998a8117954a7637b87350f3a3a6c9a786bf10fa4a74614526d8fc249b2a03c207119e48429fdc1e507b213029f9ca791ade3302756d5252a764fcc756900ea7e72bf460a884d2e994fb60cf8cb6a7d3185c47e869f0d3a566c0af807b0b154f7646e8c1aa7970f5c25d5383866e18443f3801d1196213442e88651bb23944999cb0503c617e414184bf063a0042990cddd10ba35d484b892504463d22982c34701960d9a467c8cf11a6235c3165303982a) (ReplayFast.packedGroup 6 0x51430581e711b6237c46e92870b4a551444f8e0f123a247c1ff8feb0ac63d2437586e5120a15ec1708b9f15f2334c8718ad510ee24ec49784618dee30c21f0cff91145079e0a081e70d1223dc1f097170746236c46e848f2a5e237401f889f10e201045398e1b08c1227e551809090e30ffc48288dd007e15ec6528cb70bc60784b34872d173e1bcc988457b9fd62374a298e1b173e344a247c141007e556c1b6809114e611865cf893b056e391c61a41e7828a182c344814103ce0fdcb7a952e87bf106c248848f0021079e2f1804f028a1814344814111b60fdc46e81e70af6151c1ef97a106da5abc43843df8036178c554940106f64c7c372952e83cf236c2f1860b07be079c44f8e27194a145459387ea87bf178c00d84ff09fa2aa4a00931f06f5079e46d81e729125adc72441e78c0a182c0f3955b06da0244ba586f083cf21ac3f595990b422c920a2c68903ce236c0a0952f0d1223dc0a287290e66118465c41458d1223dcb8b88dd028200fc1f083df0746178c7a486d50dca1bac67096af05c62e7ca298f691a26573c047808b0ace1c4c0a287309a273cbc53983ff21c65244689968d11d608f4b7c43df8d1223dc0a08e1d07be1ca439884610afe15f426c952f0dca383c72443df9c3a1a2447b8ff3009e4c3c0a2873307be236c0a0803f0de64a1c46e85a50daa1b948078b9f1c1e4c46a48893b21794a1e0a0952ea0cb3cb40084ff38d1232e270ec68911ee050470e857f009e051439986e92a5d3876036868911ee1724a638729037e051465cd0090acf1a2446d88dd265d05063f1861120ca32e48328141291e1a243f188f70c22159c6aa8729028a076c0f090092462004426c8e1d10da14522b3d06502821a243f188f7291e0f84b8b8611015e236c46e80912c221bc403581e12f0e1cc42b3884b29325234ab088a48acf01acbc394090a2a492c943801b1fe6023c7cf869b0acd4a1e3798b9f0e26022c796948d10ee5242920c06f0b9a5e1a832d3890c221a243f188f7291e49040a287310bea1bcc399814107c25c5c05788db11ba02447f69409173e1c4c00d808b03960714832948d10ee2294a489287109e4c42a48cfeb15f257520a0d48f0d121f8c47b8611292219240a09240a9231f8c46e88db291e1a2447b861109fa141ca48923102820514abf94750e62525ca4cc08f01161c4aa4bd48d2ac21684b6b88a511620b744135491a45e023c2fb948ca91f18443f1868903cf013c46d88dd03cd4a1e3088e1d0ace232a8a8c4632811395694391509c371b9498096cb1c363952a44c6e52d964654aa285cb2479520608080fd196551fe21083fea8ef023caab4ee5a29a3b9452854719486344496751d9a3b24b3aa37cc7510f631ca689cc0d1a262ffaa32cedd19d5514e46d95d082df05bc645545188663aaaa25c4eb0eb5030606f80c099e733cc07686b30d6e17c40084cf382e233ca8fac90110f647d2a21c7a914723b2a032c45700ca0dd26d1c3cb008a35321bcc379044e368c1bb4f4b8a46400a377c523185511767a5845d1e96089c1bd8f4b044e1bbc6ca86410ee150d66ca8924a8672f9c49d8bf6a6df088c14a45c380e2502c39485c30c853cfe53a898326de0d046064819987a304c6458be10e6a206479f541f863a56baa0ac61d2679503e077803e9a972f8c5f48bab1a962f1a9e6c1dd00214efe0578bc49ae31cd42788d71074921660058858a77b310c600890b26b1499e62b8c59187e1e8c93350e588ce2eac1d98be295db1afc5764ea7977203446294c0ba77a02fc6048c0d19e2236c33f8c0b25ce013c5e4879f1102439460086112462490428c84e11d4d439633f92e71792236c605879f009e439446d8c0b11024efc9c78a8509c22754b878093180d4efe4408ea31dfa14649188c00a77b237ca188cf0a6f356f445252eb8fc6184434488cb11ee4b6e9de81e68df3187437c81010cb53ffe2fb88a49c271e04182877a96cf01b430785c9037d02fe05f893528e1155619b84d18c224f321d6d1e7281502fe48680bf0aa9094ea05900a8377187465640bf92263ffc7978b67121a06ec129943511be19fc268957325ce20c4a3780bf190a1e7c11e890f28860f9c46e92e926f20eb2487c79f068208341b189e713c233fc65f8ce312523392129c1bb16ce237ca1841bb96ce06ecba4868d01de014c46f8b368377094c4868fff012254d430b8f2f16ce50d448787970fc61f940dd946f09a2237441884f1075a32149ca8a2725b5243e129890d1ffe0244a9a8617121e3cbc70984d1106221145ac8b99190a4baca2188df29fe2374ab98689075a06ec29193bea5d73ffc2688253121a0244a9a86171226243c7978b6706aa3674ab983db25d206ec12392eb28dd36761a08d9d1d554f7e0ee88b70c1e506a9a6c6bf1b0d4b363e782510f293d3e9a38dc70f292dbe7a7934c91f7230c7c288a489a3236c63e88fb121a3cbc2689435259a094c048953516de4f7ca2180d111be095c4bf8a4321714f7e966809116de2434a9a825309a250d463d8f2f16ce31f441c88fb17222c2c5a888dd07ce0eb497481bb0a4650549dfc6bf02063a9496f8a510696358c57652cd89a250d463d8f2f16ce243446f867f2ae64b9ca37823d259a23741f394ff075a4ba43cb9379820606ec3b7852311ae4922966c90d09a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c418515f83ca5a74399872f0d021c1c62e93b5173e4d9c318505d83ca4124b82498782220d0c47f84331b8229dc1b480c31d6e24c448694b700460e8c34189ff1b1636ec1aa8401066e261c5e180d1019a317482e914f0c123e14464882b16c6224c73089190eba11b46478a1729224ebca8c82a10d2e1b2a8a7c337023613045b181dd0aaa0044028978ea0bb36ec3cb92250f9e31dc6448735142e1d6c30e84e1258e31aa4c3c111296e3adc19b826306fe0d0c2198dc114ee0da44988b610936008c1d189ff1b7604ac7d381e52e0a0f34236811b13f227eca8c9049130e05fc05487970fce035c93c8d2b189941263048f8511923e7cb3f501f86aa0f0405183ab17fe3c0cb064fa7866e4fea78fcadb10453ade08895409c0b044448688a729c132ce8af8a168bcf23fc3a288390bcd2d8e25d94cd27252c9e6448687191e285c42587351901156e38d855a8d0f1a1c63b4b2596c22c6c6594b19951a27fc47f8b61163631dc6088c8920e2056c0ae903708ea20dc7364a978fb64ca24bcc11116362d8434189ff275e5464151815912f11a1e6358c890c3a3f622f3c9ff20e2200481b840e8a5b0b64a4591dc8603339411e9628822337046c588ff086624341a181110cfe0c0446f852d1a6a0d9410080c3237a179c46e86470d76246441589331a1a51ec3b5803f0c3a1bdc3ef8b248bcf044433f8dc108660d0c2968365018646f446f830113fe362c47f890d0c8e192470286bb08f224649d7882b017e0a74593452d91be0c044868e05075224cc47a4301822219fc49a8dc108660d0c180852d18661f5c47b83a31a6a0d9410080c313c514b608888db126a0c0461a8dc111fe10cc1a18735142e179c5e6852d1675179e33f835501de237c46e8651185e0d9430e80c3237a30c2180c11111b619fc34189ff1b8223fc219834306aa237c973943107b634d41b28201018646f42f38b3b13c631bc3438b5116c63d4423c8301275d278e33f87d728fa3492343d06f20e231ecb4a8c848603370446f867f25ce50c41ed8365015205fc10180c3040241746c590f5129a1b0c4e78919105620dc8f082fd06020e2c4f88ad5125e412433f91bd2499179e6e0843306860f6c1b28d3520ba1a0c4ff8d8b11fe2f245d48b2d17b22f547a88479018a41bc9d782cb03da40dc66486c3135e2464421821287b70d548728bc907522ea2088c46311b624d46e0868707b6314c6378c3102222ee4a28901e8223437c3eb811087b71a1c49a8dc106860f6c6168c5518ae3e9c3eb88df1806437c46e8bb5173e0ea451c8d3518b20804b4a43db926a370449983db11ea51448a743db8866185c35f8343152e30cc6e08d6306aa278c60483db25d2091c5eb805322aa2eec34685e723d9278e7558bbb07e65d24077805317ae4ad41d389e2952f362c21988ff123220ac6b187d7261d1a1e6c588ff086624343438b0f18ae2d546388ef71e3e2464418c8311086211434189ff1b8223fc2198343205a484439c874d206e0aa487793ce8d0f23fc1a187351632285a341c683126a2df2341ca97170a24c45d08095012e3704a4b92ad1a6a08043418b6d041a2e443eb88df11ba50bc5ba8b8916d2040c75b8ed88d074b9c3f283f1066e1a1c341964aa92f24cc5ce52ad91be2dd4a1883a916d1490e291888124852a5e54b8ae392622e8254bd2ad171a185c6c59497086623fc48c807700ea01cc02c805500ae0d0c49a893316fa2e7446d90791472285c39a8b91108e1f5c46f8a9711ba437c5ba8ae316222e22a4bc6270d7e2e344988463174147763a691dca18b142c33e86488997132c86254918b6e16d448c5099808a42642ea85b30b622462a47c32f03ca5c1426085e329255236037806b0de150064b18965133e333c2d685b724ba18da988ceb7172d4c3e99b8630a5875b743b652ad8c4e118a943c7c3005148963e78028a3a7121cb0785972da9454639d834f12fd136e323864909b61442871c9b5042542ee4a9896f13462534264925c9ff31b44bcf4ff3830e062c09b4fc582364ab27a0c01b03cd394e175819f00e1118661784610279389e8f98bbb181258646314cdb998654ba66acdf10dee336a661c7dd07ce237446d88df0122330c5cf856322a237c41ff8cd50dee343266ace05069211e466a89331906322c0b7922499ab00fc59247dd99aa1f741f391d299731a24a7f47dd88c61f7257fc8f518b631d4607931518d11f763ee8a73028a343446f88dd11b62e7c3f68cb9126651ec47a8c5b15fe303a65ccbe1192a2fec64892c318251f762318cd50fba32e257fd31517ed1f763ee83e7262e236c1b6876b0ed2089c28484ff28ae2bfc0384cb991b61f741b68cb89c3b42eca584dbd86e2037c928876a9ab3182c284857e9a273f146284cd5828a54ba65cc76b0ed22c8428484ff03cd2c9e6ac8826964b2f745e08c0f20c231a20a2c7dd1e82051221cc2f7108621144b7897313ba0c9421c92011d26253210ec21d00e10de6074837895ff037cae64aa98a46279c6e08cff1c262bfa551c7ab1b7a4462438c82b1231216672988588af70774a0d45638d120f9c7ae966d0882335465795cd0842408c0f294ad25de0044368946a891f437c1f981e5098212f4a6682e700e2068c0cf8733256a15cc02941e79046209c2f985a0828b050434488f70746) (ReplayFast.packedGroup 6 0x3c0448c455d98ba2d8497b8c6b1db2040c4fa8db313aa04d490181a919922692296cc5d041a32041048b61004a08046c590f5073631dc36592f7123231acb0a92f0873741bc8388c89213a323a128c11112622f0c1548251121a0d542008bdf0a5a30441d4839a8a5b0f5c8a7439b926204445e18dc108660d0c1b280d124023ea45b082a904a208bc012868313fe362c47f8c111ea211e49d781ed05960e6c48c852d12de1b2c4d9894d0d2e084c39c8a168a5b362c21988ff06861a0c088822f04a20aa44988dc117863ea4900836501a231744ff8c111ea211e49d781ed05960e6c48c86bb01862f7c19b820106aa10042d386c30a5a26844e78161034e01e491391fb002247844f88ad5125e3d9c43b8c891eca093c7c7452d96c200944d9894d042613143a3940c87372f7c19b8b61040220ac994855500a20a548c481a705ea210c3b58c8085eb00944a9896f0a5a268c4a68a170c460582154c9310f2e08bc01281110d0627fc6c58dbb11fe10cc1a18b611786261c63b82f517be1f6c3f387cf19023134644820f040e41bc39a8a171d8e41f481b89cf12de0aa43628ca285eb0444117898718ee1e5c3418dc11b1623fc2198343041a0efc6408fa924021f643e1855d189a3224a4886c3008a24642d985ad05ea148437d888b0bca28942a942f5822208bc4c38dc1068610cc1068c811b1623fc63b8683077e3ea4900855d0d86246441b8209004a2d8410187c3191241bc4a689cf13fe0aa40ad8cc9147625243ec8c4d008a52443cb8e05224241b459293af05ea09ec4e38a2b2131094611781111b1623fc21985d104a224c41cd891912f231dc4c3d287244a3f54640497982222d8411780250d0627fc47f843306861b143618871081657b4165904290e31b0c362811116c208bc34188ff06861a5c0ae855d17be1f6c3e78c811912083c894455d96c2009410690f519021f0c8378c8887371824128893102222f0c5b087970ba2023411780250d06370447f8433068620ac488839b18ee15740ad815d02b221c441b8843191e320456d87db0fb21f0c46391e717be31346448321077e4554022906f06ca317483680c3281609ec92989bf18d63444049455d845e00943418a1513fe23fc2198343081657b4495847d08f607b42ae869e90e308bc16c882b02222d840128e050d06410c4bc8c8f25e22b6c10688c7066e2f7a1cdc82b250e00a47b880be84a324c4304822f040204446e08d8b11fe10cc486834306aa10045e1839b18ba03448aa945106ca2f7c60883a3066e0a6c14988cb00a209444158b6312320e649b387e9013d0e6e0888bc30c12023411782010d0627fc6e08d8b11fe10cc1a18401073630447a884790752054c9d781ed0596261c4388c8116762f7c19b8e2d119623244158893268e246464786bb0d622c624c3cbc30de61c1c3858f9f18ee31ac19b861d20c22f7a1cdc60904020d541cd8bdf041a320443887070bf21c2c63b88c118d618744718b2690e318244c38f850eda0cd4286940b160a01c21cdc609121a0cdc1eb88cb05260e6c5b1422f82223704219890d06860d542008a7706d20e8c75b94b7126208bc4388bc3075203441df8c1118ba2f7c19b87db229e3e147cf8609130f2184436940b160921c61178111068623fc2198dc114ee0da40618eb712622d84a5b802307461a0c50a8d8b1ac607944c38bdf23ba0e9c60891d12986045c63580110ba2297462e8615142e179c94387c318ee4d9c64486870dee1a7448c873f0e8216b480c858a8bcf23fc6358c5d0c2a285c3048b611b16358c82e833514de313404088711fa61aecad3891918ee20ac2f388c11126323a438c6090e0e17e49b3887094df1824b5e969d0bf21aec438c87111812976304868123da4f4402985f50a161f642ba4987822252dc0f2822f068623fc2198dc114ee0da40618eb712622d8401183a30d0627fc6c583370fb636a482e846d275e54640bf80a903ea00446e3831d158245044618c8f10560a8415289190ad651d462e456b80461b1c3158cb312dd07d614e81e51b522d846c58d63034e072c0e396bd28ce3134340867518ba31ac30a8a17010207d42b5894d0e7e58546448c8f1063224452e456b934225bc0b082cf0d7e2462117c111068623fc2198dc114ee0da40618eb712622d84a5b802307461a0c4ff8d631b760d542008c81106230447a883a7075205fc0548bdf17860cdc0f284c12a9208bc0d381cb038e5af4a3386810cea31749da8c6b0c2a330450b92110d7e1ce4814422f9786079419b84c12e0a320406180111b8e0c749b8856b0e6e1cd41178c8f1912519c00a87cf16663f7c33a853f003629ba2b5cbc326e2313464080c3004615ac313868101ae26244c387970eb23b1c74c49878526230c53785e300364af4322456b989a320462e93b51a561d743cb856a845f320439a8c890f9e2ccc7ef88e105de04a41174831868623fc08884331b8229dc1b480c31d6e24c46408b61296e008c1d18d8b1ac636ec4c38bdf077e2f0c0f291d12986477408b80110c1246f48af87970d764d4c48c8c8f10562b6c8f395a7281620c28eec14702961a2c02951bd822237041a1843306d2030ca5b88ff14ee3adc4988c81130e2f7c1df8bc323a22d8401183a31b16358c304905d066a457c35d95a728162464418cc7718ba)) (q (ReplayFast.packedGroup 6 0x25404b88710f0e2df422b837507ca2da409b89971b66358c55d88ff172215c45c6845d170a23b430b879721ad1176075845d286923fe3da88ec90e30e8c1e3837508ae2df23e2c78716fa24c49528ba48f0f24fc5d289431ae62e722d9c5b3174a236c57145b38b662e7446d893717411d3646d8ba087eb0f2c1da83c116d22dd45b883f508ae3382343c3b50d0d1b2e2df88268b6716cc13183388d0f238c5ba4339912221344118821118623045a9830b0b760ce46ba8fbc8d070b847a445e792622e922f0c94316fa115c49e8ba48b6716cc3cb88db11c61e1c4708ba116ea2e242f08b810f9a179649b8b9c8bc30ed402b805900e601d403b80552f2a098c04a809b11da2ae455d89c51c2e36cc94a90cb0ab2080427084f1170a17841bd864b0bc6564441088230b7e0b8403845e1812e030c074800d16d116ce3cb87c50f861f1c5d08b8111c62dd41da8ba1012a026c4768ab9138a385c86585590402138489294e08b63025404d8d530aad16b637f86fb18c115aeaaa91b28abb5804b1f452da2da08dc6e585e10a55113e0ee8725171d0e6e1f2970485eb1a0432142af87c63602142c33100e10946a1c96aa845f19f46d7420980e2502c6d641f58ed21dac28682190446469403841ed8432088cae44183889e3b5a0b0c86d10c258ea0abc67d245902de08894b7045e00941008e0502221a0c4ff8d8b1ac623fc219890d06860d5420082511262324c0f2820917be0cdc1f78da92e0a11b4a6693af2a3207b416581f50306320410987db135e26d482e829326e6371c0e5815712e652440b080b702ba31dc1428c5d0d8e18da142c6d1201505860f28da9066e0fbc3ed829320ba371c0d3899f16c233241cd816082af2d840bd815702b221b46648c770eda131428786d127c5060e4ff81111c0a324c0f28bdf1b5211b4a8c815307de0cdcb82822f0402362c47f8433121a0d0c1aa84010e8e0abc142817b03060564234891918ee0bbc6db874d130e285c82e829311860e6408d8dc7283e2244a3381cb0f1e35ec5d342af93fe11b49d7829d2a32044411782011c0a324c19b88ff068602dc0ae8a1718ee1cdc7308987191e0abc41182931b8e0bbc456428583ea08bc4ff81111c0a324c0f28bdf1b5211b49d782cb03da54645b086831b16358c47f8433068610042968285034e072c17a89190d761cb480583992a7a317217ac84305e90e6634086752cb10a160f28bdf1b520c641f7833716c2371c24c905d26ca0e644c38285128a053c7378a170d022e7a0fac22f13fe04447028c9303ca2f7c6d4846d275e0b2c0f695190402009434188ff08660d0c20080c302fe02a40fa8c810a5a0c642ae83992ad115766408b611ac64da4a3386810cea31749da8c6b19821854363926f142d14b60888bdf07de08bc1008e0519260cdc5b086831b1636ec47f843306864dc41498fdf189a1e5c4c38c8918ee25140ad88711d8e0bd448c41f5815205fc06181e51b520fbc19b87db03ea41746e3829284130444702893116c2094411780250d0628544ff8dc11b16358c47f84330686083410482030aba0e8c1ec83651822030c7a8847902fe02a49d785ad189a14b4340867518ba31ac30a808112a625cc74690f51346274c66584cb23c216c403c86bf02c114b62198d8b142a1a0c0888e05045e08040128251126208341048dc1068615741d18365018627fc1ec8c111ea205fc23c93af0b5a313414e80a91926320410181e50256358c47f852d191e15ac31385b318ee4d9c48c85e525e116ce1068c811926212c4c388230b662b6a2f2c617010115ae4258b6101ae5afc4c28c7707363322296c0c3040608245b08d8b0a5a246435d856b21f914b66498b61106e20042969087142d16ce13180530292083464082011b16072439686bb0b6516c6101820919262d840128d632e3e14b22d6cc8103ca324c5b088ff0c225af434587d914de48b486286f30d76246441588cb065e0cd400895a70e1a31dc5cf869d1cce16b4978455d822208bc1288e051262324c131820d1902079434189ff1b82362c6b188ff08660d0c2ae8c111ea20e9c1b280c302fe02a48ee80f7209627d44ea85b10c225af434587d914de48b4a4793848b63098c8ee80f716c20094626805302a21a0433a8c5d18d61854901808121e91576088822f04a238144988c93121a098c1068c81040608240f28b61004a1a0c50a89ff1b1623fc219834306aa1004a61855d18d616c44c387d90f8631dc0298c890d0e187437b85e520de45e42e8912112f2546448c869d0b5a40da2d8c43311fe362c12881111c0a24c4649890d04c608bc1068c8103ca530c2ae80250d060d0c1aa84010b62014c2f2860920ba179c19a8681287517960f294c3023600449fd84bd022e0cd48fc81468b630794486868b14de48b408d93fb097a0cd48fb455d9cde014cb5e87d914de0aa6386801084a3044448694e1093608bc70281110d0623fc2198343055224c45e182510aba2f0c6c58201041a32046e0915518ba0efc1b280c3218a313402292011f5214b478089190d761b0c2d8925318ee31ac2f28c8f208a1a5e3d5873d2485179642596be8abb044421988ff1b1608bc100820d190237041a1915518ba0efc1b280c3218a313402292011f52080c0128e050d0627fc6088f510a5a157463b86c30b67) (ReplayFast.packedGroup 6 0x2e7449d8b7d15fa5e5c39e809916da568c5c087a310fa3ddc5c6911d26022e12339c095174202645b6893516fa24cc5ce92e7066e1f941f8807300ea015c03b805500b21d3483c95512b463a0c3398b69170201445c2809117120a6c5c693970a461afc37b8b911b0e08940688b708e9b02543a64871a32a08bc6ba47878c1e5172343c6091f3e1ca22f3d14104a50f46304801087931b8c8f7409b866e0f4204ac3c9013602522f2c7db29510256039807500ae01dc02a805916f202545ba85e5170224e45be8905126224dc5d28b9d15fa396471f8d8d1ae65e547978b8d170a1bb45b845e581322db449c8931126e2df45d28b9d0bc315549c185b190c635d204dc09516ea0f245bc834901322db403b807500e6016402a805711c22e244828479127224c449b8b7d174a2e7472c8d8d0bca2bf471f9795170a5e5c5c6809b0e6e1bdc5c093a710ee00721e8c3ef26e10f264988937174a4c1c5ce43c782ce01c204bc68128ea039ca3c4095812a24e45be40958bc20f445b883c9012a025c3438b690b620f1c4768abb1b6604dc06180d1218a2e121e3c07300ea015c03b805500b2238c83c83c70bcd16c647285b117111a1e4728b890bc202645b686870b632e0488183c90f4e148c2d8468783ca0f5c34587e126d201347e495a1022e3564038819f03423e44008860520122c721e3c5e101322db41e387a7173a2e0442e85548bcb187430a8b8d211e2e122f0c05700b201cc03a807700aa5e541e485e12e7e440a2f0c05700b201cc03a807700aa5e545598ab91c2e178488183d116e212145bc80b7174a02645b683d70ee61e6c49b8b9d066e17944318dd91aea3f3a2f2c09916da15544728b948bc32aec6d985e707a22dc41e485e501322db404a80971f4e2da409b80d11b1a2e1222ecab32e7d0f4622e88e507a1026e1e48095013613c43d98d5111d90f4604c8b6d07a221c43438b6901322db41e883c9012a01dc03a807300b2025c02a805711c641e4b9f8abb1b6604dc06183770bc21e1a438cb6911c621c249fc7b311d921c65c083c901322db404a807700ea01cc02c809700aa015c83c87a7172a28b470b899d157204dcb9f80c324d62e42343d46d17210fd622b8db91bf10f2604c8b6d07922dd41d583b707622dc45b48b7d0bca0cdc1fa839a87931a1c5b483c307922dc45be85e501322db443885e691571f6c6ee47878f0e2e72438c3370f4a115c11081d31e92078c6ec89228f0f24c46b98ba48d0f0e8c22e8b71077a2df40f2809916da24dc5ce83371e065c1408d860912622e946ba886320824714397445d8f0e2df40f285e50f0e2df404c8b6d1bf20fd622b85e6878f1e84881409990e22e2404c8ba10d0e0f2c5b483c716fa0e8c039807500ae01dc02a805908ba41e404a809b03ca0fd4bcb869717021a2c49b8931173a2e9443dd04124590fd604c8ba10d0e0f1c5be893107ea2e92438c09917421a1c1da91328d0f02645d088710d0e179a438c0990bca2e82343c6871ae62dc23d2c4572a0d1a1e04c8ba106aa01cc03a805700ee015402c845d20f21ea4131893916fa38fc57e9307171a5e5c5bc83431d8a2dd43438e5925291a1e039807500ae01dc02a805908ba41e44e08a390c3a44aa0a2c20d1a99026604c8ba5015e2e74343807300ea015c03b805500b2117483c8145170202645d2809501362bf446e97970d2e2e22343c93b16f9051604c8ba504c60514344911101322e9422e889f171a240c039807500ae01dc02a805920f25e5439a80af173a1e9430e893b16fa237c57e8b752f2e0b1441690d116e1026604c949688cf034471b4099926a2df4039807500ae01dc02a805908ba41e43438b7108ce2e043d5809911ba2e5204cc07300ea015c03b805500b2117483c893516fa1a1c5b8846717021eac516895f220a01cc03a805700ee015402c845d20f2026404a83a72805119e039807500ae01dc02a805908ba41e404a80972e92237446f8b6908ce2e245ba8103047a4c42343c07300ea015c03b805500b2117483c893516fa237c5ba87c5170208f4343807300ea015c03b805500b2117483c87ab0132025404d88dd17125c9c34b8a2d1732257cb4a820104ed1f163f18cb88d0f01cc03a805700ee015402c845d20f25e5439a879f11be2dd411e8b8111ba2e24b9385231c0628922d9c4fd0c85117602b807700b201d402a80730b665e5c04c809b08ba080434397950e6e236c5d087b50f8a2e744168cbd1b762a7c43d88aa8f8b015c02c807300ea01dc02a86872f2a236c5d087b50f8a2dc41e0893f23451f163e28ba500ae0164039807500ee0154343979511b62e843da845d040225143c38b7d07965ae45b447c580ae0164039807500ee0154343979511b62e843da845d040216ccbcb935314f6257c43846878e9a1a1c3e28b810f7e117410090cb138a2ae476949798dca2174a4a48718d0e432a3e2c8710f89250eb6e82288f8b1d345ce893d12861f145d2487191b62e8449893f71749117646d8ba10bce11745b888db174221c45ce83c100ae01dc02c807500aa01cc89f9795041a1ed44a2d0cb127f271455c88fe90e30f0402b807700b201d402a80730b665e5c3dd887100ee01d4039805900aa015cbca91a31b9246e2438c9430f8b39645be445d88ba1d322b8c4572ccd11762f387c50186))) (q (q (ReplayFast.packedGroup 6 0x15f21d8c3b10f2e00d45b087bf16821ed45a887bb16ba5b8c4988b6510ba35d4308892511960cd47a44663adc61716b9195de87632d1401a8b6107622d2430a85c5126e24c449c83cb07822d745b28b3d16525ae459843b1801643fa050c7b321b900d600588db16a9002e0058b4911ba2d8444f80a1166a00d459483b707620edc4c38b510fb6261c5a880370072198c4e94987806e00e43cd8dcb0cc72a1c4fb89b28763198c596403581422cd43b98037006a00e44c383b10f2e1e9c3d4879b16822cb45a8804d132a271c1c889f319fe274e6d88b5921c217724e3c46d08e63c0c59e4995966a0e8c1d5926d16610ec601b8035132a27cc9dc8b3913660e8c1d583b1076a2cc459e8b2d137311046bf49b3806a00dc4988b9716ca35cc5984995806e00cc01c89c519fe36c46e5878316b22d4443b884b118e230419087db165a0ed413d4987814217f43088b41130e2cd401b803513e64ee459c8931260e2d924c3c7a7006600e470b85569153224c80347a18e1a5a62331c7a9006e00cc01c88ed1572271470b8cff04f6198c6d88dcb0f060c845ae8b5916a221dc42588c3118e1f645a085fd0aad1d363ed822508aa3492331c03700721e84b0240a1a21e002e331800b16c21e843d3879b16ba2d045a8893127ee2d92005c039006e02845a6861d006a1bdc3308a5519fe36c45ac800b130e1e1439a874d11522d424c3c039006e02845a6861d006a1bdc3308a5519fe36c45ac86630016193c3b9887710fa2d744a28b510f3a1e7c5a08b2d0d1218440778fc111ee4b6c464494590aa56ec4608609256e20823a6c039006e02845a6861d006a1bdc3308a5519fe36c45ac8a5913ee002c3b988d50e6a2d4442a8933126a2d7459e90df11be2ca459a838f07520ecc5988df71659198e0508b4d0c3a002c3b98037006600d401c866316c21bdc3308a551c2e33fc6e587810f062d4439e887716b221543b484e110fa2d7446085fd0c22154c5a0466381422d3430e800b0c9e1d345a292c12782294439e87351ac62d645a88663115343845b24663927a1afc5ae866319811d360508b4d0c3a00dc01a80390dee24c449b866116ca2d7452a86e507aa33fc6d88b58814302845b0874d16ca24dc49c8b5d1c7e2cf244fc93716b91d36050893116c10286005877301422d74339893316c919ce048867f113d0286048957f01861b440578e8316ca0e8c46f8b350ce6591486f8b31167a46046c280a08ce7024446f8b351d060e8cabf80c3006e00cc01a803916524a5c09988d7149e2652306c0910da255fc33f86111aaa51ac0cc833f037d002e3b9803700721e5c0058b610e9a2d4439a8dcb14fe2a146dd89d50c1a2d143398b4d2d925c3a339c039006e1e5c3a68b511b962a144ea80350ce51d360058b610fae2d743cb8037006a00e443e8783150a27543068b450ec22d34339c61d0dee1982306c64f2581002e0058b310ee623a40148b4d0c3a1e5c01b8033006a00e48c992490b8a295439a83c11c2e33fc5a88b2d0f061f6c3f08b5d168222a42ab400b8ee623a40148b4d0c3a1e5c01b80350072492439e873516b22d4400585dd92622d922e2c8ed1daa464a19cc34b29b10b3e5fb8e8917e5099e15e82b502da058c2ca807083d7022c04683df2b9d027e42680af1a6e2fe413382cf03d6027c48f42cf909a247c448884d104234246ba4267909a34dc0578c81123a35248708d750fb655b20f5c0af109a313448f80af206631742788c890e6a213469b8bf9114e111c6138e3f0686074430b890b04ce07ac19b897f17be29c477742679aea171481241eb80aa02bc2238c27114e35d471f81d1121640cc62e8617109a34dc5fc83430b4e1094644879d09e21cd43fb8b1b16c2231c43b902d12fe236453f8a71140a448c3bd877d0eb614740f5820f206e45e4890840a813f35d442680af0c1a4fdc64082671912027c5ef87e725f1099e4488266813f02bc2238c27114e38fc0e8890b2066317430b8343067208343cf809f12fe379204fc20d06721524057903318ba229c6ba8e3f03a2185c2238c270686169c21287f7120a027c635897f13c20d8c7f88d750c1a02bc2238c27068610948198c5d109a45541b48bc3018619e4680907e813f01540578c27120a1e7c10687730686317458d88a7121a193c30a90a9013e25fc8168a0103a229c44f08a5114fe1bdc2ee875921de45541b496df2de641ec06582cf215610240d9897c8bbb015411e86f71206185c3cf8341074e083486889ad142e25fc6b789d513be27044f789e12c32455c13a8f2106c60d9c02482d5031618bca0044638fce4ca219cc0af1cc21cd439b8c89191e099e3e6884d26520ce204cd0ed020e51c204ac93b127218543138103075e58645868a5114b2364446888d506820d2c1a68dbb1ac628544fb8ad50c6236941c8892f006e025404c81d108c62fe46b98c9283a331d40578c768133015418280370d3a17742d484c9129a2524519897b1372162c0e888810ff64764122826704da01143ac9030812b24e464b846311b631e4645869d111622042d484c9203501de4998afe80eb4c94636407385320a6c125941c80b330145d68c03180e034437b934c80af1b1c80e402180aa00848b2804a80ab02545d0911100e601d402b807700aa01643a69079012a2e843398ba5015e) (ReplayFast.packedGroup 6 0x237c60085d71266303c02c8c0b15de00b4a108b5300e100b681c88df18121e7402c8933181e302c46e8c050a462be45f1867f10ee2b6c6e78a7f016e0ffc7fc8cf1180e34e482692e700592bbe33f88dd00da01ac3738b5b0c8e14448b5819f0326066400d81e91956501420e86cb03961cb22ebc8df15f22f8c4998c0f00b2243446e8c0520721e5c3f287d70fc65ccc6048c01180e34e401694310bad08b646f88db045a2b6a551d169051a10e6a0596ca805b015400586f70a461cd45e4820d11f22bbc1ed8bad008a2aa455183811506497c96a84ef09ca0d1c53889bf005a10e413e4af991be24cc60780590cfe23e446e8c052072521420b8c0918161cd47da8af90f2e1f8cb998c01180e34e437b80931e36294443b8a151fea45a42c08d3b2d952be646f80590cfe2434a7f85d6882f1f5c048c86d2955016646f88dd11b6024402c841718011f1607797490281105e48689330bae105c60787c517c5016646f88dd180a236c0488c070dee300c35f890d2072148c74d8ab71dca302406184e11266175c02c8c0f17c61f5c571d5cd0ed2217ca2b405991be300c46d8091121a2374602903900ee175c20b8c010a464e5c02c8c090d1a561a20bc90d0bae01dcba487e30c22016428c8416956f148c6c34a6f8f562b9a534cf331fd629bc2eb8a691bd529be49a8bcc94d35c343d583010a4642ca354cbe11826322c3548c4e8d975584389872c833b1f5c1fb822d11ba0674ab087130d950676392819d2482582c03846cb8fae0fdc11688f7015e55843988011115e0c5c3b4876b0d9652349b18e4e8d972a7c1d1805311ba21dca05864105d605245708f6901ee3ccc1ff84db17c2304c64586a9ad261eac18044db874657a408889ef071a175a116c68d00a62cdc46e80af10ee023447981db14de29a41d188f10d521cc439688af085a502411696950ed22c8495b8826885b1b44033422d815e1cb467388dd21662a7c39888af116e183c43b842d0d9608b426d4a9f9bd6313a26dcf37064e148ca5e8cff15ae175c356940b056a0bc426d80c3103224d42398075125d206639a8be71e4e2f32365cf3307fe375c1938819126a30c461a8c33185e30ac39a91428d53239c3468053166e076c3798709039607240e294090292204c7f583ff125e2b544f289f112ba58943548bfd156e52f472b442d803621dc47380af28120504398872d0c1e22bc2d08f410d964c74af0829d2d2a3ccc7f583ff28160c9c40c8b9f15f210b4a1e4a6983b61a340a78a6911ed29be0ed868d07da5c5c0a78a69916607243984a5d8882408a527cdb520ea2f5a365c1fb0d9528b69a98c8318be409ca71875a8d971b2c7a048199032320a4e9c68b2001271e30e96e48d5b42cc1938b9f0d5a24d46458be11906313c03a823d070126cea0592528d5b30d46198c3d0d5a30aa4c3c61d0dee418233cd61b184d03a63f38574806f00dc01cc8e9007102860f28679014248b201cc0390cf20f9407480a129c107660ec81190295227ea2d807090f702740a5483f8882598a3d0c30b25a10ec647488ed1b322f7447f8c7e806f00e4474803729c107fe63696db18bd00de1f287a10072227c30589b3076221ecb4e85bf0b9a1a2c0f294c70e6201bc01b88c10aea55849f38713029607fc4488fed0f23006ca0241ff86e6513c47985330f2207fc06d403787ca00e444f860b2d3a1b8c0f2868b0e621aec01b81150f2e1f644c380c3029607249dd8129107d26ce1f2887b0072227c30581e50d161cc4b4e85cd11d2110425e8489002217e40e088e6930f261cb6d89959262317a4c3c93118d9227e345945717161e840f2889f245a5234aef489f91d253823d0c68b03ca23a444f87a12d7a515c75d94e0913f0f9447487070e12004443d8a6915fa538243dc68b03ca1844a47922c80731a2c01c47a18c161b4c3954037806e0ed434580390bbb24c4609440d89860ba4b4343b18d16079491693d1097a0284aa482a983961c4a0a2c82b0b022092074c1e507ca1cb43d0969d0e16182c00894572455028630893d1291e019638582a88073079408a83e510f6019201bc1152da100d60f2840c80670a0c398400b806a2d842ee800b0142396459e400b80721b94019800b123900ce0198b2d01422cf45a8803516c21eb43d98b5d0bc22d02005c82b01422cf401c86e51bce2ce40058b310686423c5a6903316b22d4401b8ab301d205143218038828b028459e80390dca172c6ba892081d300e401a8b610d0223b41e18b28806f1cdc48380391b76285c7ed861d09c2483c5a4400b80662cb401c86e501422cf40058b55010e248a019c0a1167a00e437280e9165200cc6d58b30806700d45b083cb16a21ed401b8033028903a65a8803516c21ed40508b3d00721b946f38b3920662d6439b868101d22cc41e08343041a0ec477989c081d300e4372868101422cf40f287332066248c07496b907ca5044a3043b196a200d45b087b5234d028601a893916c100e601a8b61113e2d1401a8b6101422ca41d88b2d00162d5449b893116ba2d943e783370bc22d040288e5f166a0edc3c38b510f66354c01c4787866e1f3c99040a187622cb401a8b6100162d5449b893112722d745b28b3d066e5c1c6ba88630f0d00e601a8b61006600e405043b1806a2d841d8889f92722cf229cc5390ce2)) (q (ReplayFast.packedGroup 6 0x1fbc9fa930100ce343446d88dd1be21874078802d0fda08f413194090e6a07a416f887d11ea0ecc0f342dfabc62d3a0f4c02d2602236c3f6823d04c619fc4948479169e0ffc53f856320ee4eca0f3c8dd1be2019ca04802d267a5a341a083ff0ac64eca0c1d439097502f698082b70cfe23dc3cb93011f821f7c05e40f19be21bdc66a8c74817b236cb1388dd1be2019ca04802d1a1a1fb437b861d0a4602f4499887d190646cc39a8a8519fe275456b8661125e0e148a140bd91b6589c46e8df10fda148c0338d0d0c3a1bdca04802d18fe1cd478d9621235621dc1ff93b305be2bec21c406791ba236c03380bd030619fc078952f03ce0adc7e083f103d223da15bcbdd12662f820f4c8dd11b6019c05e818301e254bc21694e50cfe5c3c3b0973311e20b7c8b585cb10ea228c9cd82ef2cc5079e05e80f111ba236c033826303d2079c3b087ee83cf02f407888dd11b6019c0c187ed04c607a4a82842d2a5e0adc33f957f005a237c47b95cb29fe0e8c6bd92170de621547d281e7126621f479995d72d260c020f4c8db11ba019c21680bd01e2060ca978263056e1fb4016823d0cfe47f46f883b902060ecc0f48cb927662e5c1b8c9ef20ee4fd20f4c02d11b62374033842d017a03c40c1952f04c60adc8fe83b9076637c4081822f0fda08f4a72970f2e6623c4aec882b10ea1c2403582ef05d200440f484bb2cc64ecc23683ff172e19ac4f78c831c0a31fa15bc67f2e1e437c0f287610fde15a439940bd91ba236c21680bc8277040c1d98390817b3ddc53988dd11b6019c01688df017a0adca9790b32afe5c3c33f91e30186584c27094bf028210040b8916b064e1abc3798707002220648618b6711420ab4194813b26323da4415964d06df555449a9562827704ec47b837106de0bc240cc32729d637ac49a8e4d186a0ce629188188017002c19c405580aa2c925bec05525e12de600580552175017e005805500bd2aa602a800b15512dd6005805529012dc602a800b1b1111d6005805508e911de02a800b08ed28360058055141913ee005805509f5117e005805508bd01f6005805500f910a602a842896db015400592fe96d3015400590f496cb002c02a8f5a89ab002c02a84d495db002c02a8aec85f3002c02a82f896c7002c02a8f6e94af01540058a5696c3002c02a9258941301545044a6b801601545354b5d80aa002c89d4b5980aa58725aac00b00aa48da5a8c05525e525f602a897c969b002c7614b49801640c25a2c05520f520f602a883c8adb002c2b646cd80aa1b325a0c05500164a2a4ebc00b13ad260602a800b130113e602a800b09f12cf602a800b2e3d2ce60058055206d2cd600592789667002c02a919c9663002c02a908a965b002c02a902a9653002c83e4b2780aa002c92f402f801601540174adf8016015456f4b1d801601547a94b1980aa48fa57fc00b21052be602a914a95df002c86c4ae180aa002c87b4aab80160154890497b80aa002c821495180162542004c00b0011253e005894e9293002c4a4497780aa002c82b49738016015482f494d801625324b7c00b1991255600580551961254e005805512f523e602a800b12ed22b6005805512a9204e02a89528ce701544b9406180aa0182306c05512dd175e02a8cce8a870154746445180aa41b21f0c00b00aa399a162c05519f90ade46e88db00ce0adc3218647297e0b1409d95ca858b237446d8067056e190c3239613297e02f47bb88df10d62aac1768f5d286244c215bc8dd11b619fc033419380de419a05ecf7711ba236c033957f2e1e19fc3b094bf2b9602f40c9886d2a5d02f60c990f128f23dcc05e41e98b9601c417782ed1a5a0dd20f3c8db11ba10b4a7280671ff2004415d80f12afe19cc0f48f072a464c4c8e988230b2e204c72983e1017903c646e88db00ce19fcb87842d056e03c43b090f10a1a5a540fa8cd71642079a15bc8dd11b6019c33f82b701de1f94741860d07d6485a15bc8dd11b6019c33f970f056e445c3e2822d22d10ade46e88db00ce5c3c21694e5245e19fc0279231242e45aca42913500b32b6c7fa402d91be00b46098f7700b20ffc482903911be00b460980af181e21f446e8c0511b6301c69c82b726022bf472c8c03181a3cbc60490a3223a3004ad182c517922f8c7998eb280b3237c0168c1308a2237c0168c13154a2f8c81c80af181e21f446e8c0511b60adc48d8543088e11b46038d3919c25abc8ca89030dee30248518f2f180624bc9a78ad51802568c79f402d91be24cc607805911f22374602903911b619fc57c802d0bae556c436885502c230043738c0d239e148c323873d180e34e40cf81990dee1cb43998a83293218248328f328baf00b457c88df1266303c02c867f11ba302c7da88510dce2d6c32380e7033e066439687331aaa182445792bd242e1c4c58a801b29323cb415f402d91be24cc607805911ba236c2eb802d1bc218443e292eb18162304449833e805b175c46f8af917c624cc607805911ba301481c8c010a4600b43b4876b03ea1384286850516422f243d581e7181a220477e8a7f150a044451583ff0d9623042fe854e8d971da4286850503ce1dac33f88dd11b623cc2ae940b28f2191c90681990d95157646f88db05d60b94570841b090e23ea0f3c8dd11b6079c411842d15b615747b988ac805b) (q (ReplayFast.packedGroup 6 0x4f6437b87ab1e35105e33f80bd25ce00b423c83ff06da237ca18826902de04b4aad88dd082e2fd439e8d4a882f27dc4af867f017a4b9c46f943104d204b43eb8e830746556c01688dd082e31045d98bcf02064dd220bc67f017a4b9c016847907fe0db423688df286209a409687d71d060e8caad8067015e502446e88db06e22edc5e98045047a1eac13c827b04020c844f192851a490dc6731852306e225b4b40873d177d0dc62918ba917b6040c39e92de86db05bc05e812d0fae019c46d894506da5a5459086ca84d305bc05e812d0fae3a0c1d1955b00ce02bc33f802d11ba237c46d8c8b18ca31c4b7c8c470c3a5c0cb86943125ce2ef45ec8103008a4b3c8ec906114b2073c1ff899d13ee0f24a1c813319d6030c2368ec113c505be09680bd0cfe521420b412d817a02bc46d816f19165c3446d80bd025a09a40b78bd9005a20ec5de83b311ba3194081806718e219fca7f83710fc6573462380c3008a0f6e8eb92ce82df02f409682691076019c05794090cfe00b446e88df11b605bca7f83e70f2e1f8c1ed823d06e257341ba8201195e12846208c451766398c39a83b30ac609d419084bb098611b40de968d25de51fa2b1c8dd1882019c01688df138226fc9de8cbf07fe39ec09d44a1817a04b4134816f07ce0dc41ba8caf040200b41ed823d0cfe53fc3f187971076521405788dd0872318c6368bb70e6a01141d982791b8627044df84e11b7634bcb6593530efa5b8478e8c6686e319fca4280bd00ce2374a2b84530792170c1b881dd096a59443894439805a08f403388df11b6398c1f58bb917761bdc1c043eb8a4608f408183b31d4a492452c88d5255d0f6e05e812d0cfe09a40b794ff0fc61e5c41d948500ce02bca04802d11ba237c46d8bd317aa23ac5eb8bcf1cc61cd42918f1b2c42329c43b83ff15462f6a134c7e507d63a0a0b7c0bd015e09a405e8141025a20ec01688dd02de318c6198bbb094231120b7c02d11b602f40a088df025a20ec03380af11ba0f6c731816f1bd648d21edc0bd015e2374859416f8e6a398c291923527de2a144ea8ea51dd504b605e80af0cfe237446f88db025a03bca1887c519ce42cc54f8f372cae148c016816f04d32f3449a8be082df1cd483b9172825b05bc37386e3281602f40578067281219fc01688dd11b604b46458c6518f631c4b7c970317e62ef449a861d02060ea461a92e7066a013c5ec8339041a311c02292cf20c2476487d8a5107fe073c0618a17283619247978adb22d104b60b7940b017a02bc03394090cfe00b446f88db025a09a424d92e7066a10e402786f70c3a0ce4193838517d256b45d58bc70a4659aa1c2c34107b60e145d98bbb1752148c39a9680870b0d0408183850e6a236450b89f714a20e3c7a5823d179d0e165eb896d18890ce63f1861124623d942fb856684d319fc05e812d015e38e446f865102de502c35d80bd015e019ca04802d11b609a421c8be717621bdc30e8341267a260c2368feb14be3be49104269815e09a40818935178909a62398268825b02bc46e8c6317da2edc859802d07521cd446e80af18da4b9c5e9823d041a1e7c096890f12263bc20b7c0bd015e019ca04867f005a237446f88db0c8613840b7833918ca318c6178bed28624b9c5db8bd3047a08343cf812d22310ce646d88df11ba00b403380bd015e502433f864309c2191c061816f070a03bca1887c5186a30cc193833918550e1646d88df11ba00b403380bd015e502433f864309c2191c061816f087218748988385186a2f9c619865117620d0439a81030ac623621c2c67f0c8e44c446d88df11ba00b403380bd015e502432184e1018605bc21c861d070a4b9c027856917e62bacad68bf117562f1c08183b3047a1e7c33589f7071e0e441a5834d090211fc3b0cb19249119ae52c8a8711b21984b478519246115a630e802d11be236c1ed8569177a040c2b18a59259d15a646f83db005a0d040278067015e50242b4810317522eec106873523e115a6016834100ce02bca04856314b2236433087350a32148c9188c448ac700b41a089eb13ee0d941c6904b084a11b420e83fe887302f433f8067005a237446f88db18de31c46188bef28624b9c1ed8b5f17aa08f4a1543858de61bdc97e872d0e5230c40f281e30c1e2dfa0b7c0af1a1611cc057816f04d324d46458c8318f22fec39a861d068248e474f416f893602bc08189351916320c5e2873501de1f14a75840104d102f605e816f2a5d0dc6a058aaf00e105be0b7867f23365224372891d12424fb470d416f8cfe05bc8cd86e52d5e38f448e416faa5e02f646d9301017a0f9c1f883f302de1fb446d88dd00ce556c15b87bd005a10b40f3cc6d189e2f144b68bfa82df02f41f8930107ce4ecc33f83a3005a23746f883f30772040c016834111b61fb415b823d06e20e3a05ec0672602502433f802d11ba236c47b8797017a514c0b78f2f1be203c468687ed03ce187415b8fc12c4e148c5738a8519fe275456b8661125e0e140dc416f817a19fc47b879700ce4c0401688dd11be236caad87df00a62cdc0b7842d9a1a1fb40f482b682df01d4a8940bd8cfe23dc3cb930100ce00b446e88db017a34343f6823d03ce556c0f48c6d00ea05bcb49861d0cf507a611e947b12661bdc30e88f529da345c494867a83cf098c3cb930111b6) (ReplayFast.packedGroup 6 0x42e4637416f807e0f9c05e802d11be236c1198b9b2772098441f83fe82830f9c19b874f053607e43c782612e420c6c7d6412d817a00fc0208067281223745cf802d11b6315c6288d13187e148c04a9617133631541ff87352c41025646d80bd18ae00fc46e8067173e00b446f805304de07d2020c3e72b464ba466d403f817a00fc6169751017a00fc61680af207500fe03388e9007e30c4020893b03a1010603382a9186100fe01f8095017a019c01688dd11be240c09684731fd630bc0a08473173e02bc5528041222a30e45f3887f1c8e0d0450b8f9514a21182096c903007e025446e8067017a2e7c01688df11b605bc61786f7042a02bc09690bd17ce24bc1a08ad515a64e9c6c88a390e6a04f461b8c331f2a216210ac8dd02de30bc04a8067017a00b40a0cd7902822f9c5888bb10f8a33120a0c095028233120b7c09502de08a4a9781418d121f8c10a8140845305bc04a80bd00ce237446f952f0f8a08a20ccc96f0a8505be46e8067017a2e7c01680af025a24ec63488f517ee1bdca94412d815e240c46e8067017a2e7c01688db2d6e2a9466c83ff28a63cbc1a493a70dee5d6a01fc09511ba019c05e8b9f11b6315c61a812d177a1f1446d88dd00ce2e7c62b812d177a24ec01f412d91ba019c46d96f918ca05bc016409591ba019c05e8b9f005a236c096809518ca5be462b8c35177a05be5868e312e060ffc5528ea8812b04b446e8067017a2e7c01688df11b6066404a823d02de31046158c43176611cc37b813b1dba3df204ac8dd005a019c5cf81f511be236c5e68bd317aa2ea423988eb094238c41aa893507fe025454e979c82df237401680bd00ce2e7c096816f03da2ec449d88f5126a4efa0facbd1176a314461f81ed8f560faa0ccc12d11ba019c05e8b9f005a237c131819903da09a40fa8bb51a26369c718893506820ffc62f8aa517d507d601688dd00ce02f45cf81f517722eec5d989030dee148c74d91ab126a24ec35d8bab178a511447a41f5805a11cc46e8067017a2e7c46f82e506aa0d045bb8f9b0bda369c21280af0dee329463a946f03ea310a172c02d04c623740338b9f012a31bc5f7873500fe0ffc55282a9926a31e204ac3af020611cc48186f7259e2c345288a591b2224d449d88d5069636ec6b189f715aa02546d28391125e1af43608775055208b462580af189d0aa663f80af190508b62788d2b045a1d5a134cb9f08c22bdc6188c2b185a30cc5288a5512061bdc29184f10e6a1e741c08dbb1ac6385c74d91ab0eae1d6c11f91830d8208b616c8b5883db066409688dd00ce02f45cf802d11be585c0f6846118622ec46168be714a21bdc58883411472256c35d8d7926be30da0f6d617025a02f4033802d11ba237c23981ed045324d42f641edac2e066409688dd00ce02f45cf802d11be236c05791152d5e283c21281ed1a26540a0f6c4732dd63e6c49d88f4833323740b7d75b015e42ca096c8dd025a03bcbad812d01de00fc05e816f127630b20b7c12d01de459c09680ef007e05bc43e8067005a237446f87a303da11cc70e819918661cd49a741ed8a4603bc01f887d00ce07b4a97890d03ea240c37b8d472ae907d6583883d18dd07b63ef955082df04b4077803f11b64a3a096c68d017a019c01688dd11b604b41f6816f015e23dc3eb86ac833b23e42a1416f807e1ef4947887d12762e7c6178c31179a30ac37b823d0a4619ea096c067005a237446f88db025a00fc3de943302de4a3c1a0887d033224ec6178bcd1856148c1d3830083333fac88a952e82df05bc947873510fa0d0449d8c2f186230ac481914282df24ec619412d91ba019c05e802d11b602bc35680af00a61a3405e88dd11be236c3eb88f7074604b46918d252d2a1dac0cc8feb02dd06660f080af0d1a02f403388dd11be06640a481a12a621cb434d82a88333006c46e88df2776022c7d894d6825b1a343eb88f7074602bc05e88dd11be236c590812d10aa217c0cc8e531e4a3da4210816f9e6605bc1b78a68825b1f5c05e8769025a0b94bc382290c1e006c287419996421a343eb88f7074602bc02988dd11be236c42a886d10c20784114814901ee04a4a6b83ff1e663fac26d816faaaa1aa2096c7d71bba2c8434688f7074602bc05e88dd11be236c3b488c30a1e21dc116801b04520bac2ae8f691e6629a435440bd80ce237c46d867f017a04b4aad87d702de0db40cc80ef02c2025c3b4876b1ee6141417280dd11860674323419986da09a40b780bd025a1f5c74183a32ab602bc33f8067005a237446f88db00a20fdc0fa885510da1b9c32381ed033e0664399872d0c1222f43798713052a3cb411983ff1fd6559ca5c89ef13ea04444ea856286db09a40b7812d2ab602f433f8067005a237446f88db28624b9c20b84a1047a0db45f68bab17d2398c2918d1686db23740168067025a556c0b7826911be02f4a18867f25ce02bc0f3841709421f5c74183a32812236c1a08ce513de27cc4f8811119fe2b541ff836d0ace310462181212d3512865e988eb178e2ea45e78b831dba3d2a0f3c1e717c1105e46d88dd005a019c096955b02de09a446f80bd286219fc973847907fe0db425080af2812105c52c8a870ac6159c6208c491cc61cf446c456786e22f4cbc28c668ac72fb45f7809317d1128646a88d706822fb45f78be9178e))))) (q (q (q (ReplayFast.packedGroup 6 0x389c3d78bb280eb236c01f80411cb22bf479780af28a629cc46e8067017a2e7c01688df124224746f38dab084a20ac1ff8f33139211e446c93a714fe27ac37996f91a2647cca8a8cc726fe3aac5c3404191ba019c05e8b9f005a010403a807704c6025407780530282079c0888341024e1eac07886bf04d23182093cc4118864c545d9411197da2fa40f68baa81e3236c46f88dd005a019c020807500ee03bc1318053028202f4a04809503ce43940788111047a2e7c0938bb717660e1429183710fae19ec43b8944824f00b411e826311ba019c5cf88df11b603440938c41257e367c319820114865a546978566824f2c440f68c428223098c0f387bd085903c611e8263173e16b41378b0318c231045f68bb70d7e1bf41a080d1008a4a5c31980fb1662290a077c075005a01dc11e82630082019ca04803f11ba02f45cf868901de04ac1f990df03ca5d247cb88f50f2e03c49d9887d06824a7c08885732d3a1cc4a4694992d0e0cec3f59611098253342df846d08260b7c4138c7c822300fc077974903ca0fcc344807704c6010405e88dd11be2ba495a954f1e4a123c26087a1084503be04a8075005a01dc11e8263008200fc03388dd11be236c02790e501de03c49d98df10772040cb37961881df1a243f1861125d248c419c833f0bea12dc398409580ee098c03a804100ce502401f88dd017a2e7c01688df11b631446898beb012a0d041d380ef1f12013c9fc89ef13ea285c4ea87350cc2315428c92310fb903beba48e5c80ef01d4020803f11ba019c05e8b9f00ee31446898c5f17d62f44ad1899b187e0ffc291811114a2196203bc075008200fc46e8067017a2e7c01688df11b603bc6308c7917aa2fbc1f895a31886148c03b8e1f0fbe437c0288bb924763a941008a511b8255da03bd5a317de091c03b40ef808200fc05e8067005a237446f80ef2b462f1c5e98be11c2a2c445d4974900ed03be03a8041007e237446d80ef17da2fec5f48bc70dee1afc29193f1248a3a6c77288ef0d1a29545f884e100a233fc3b4893310aa2fdc5fa874f046636c2077c041007e02f401688dd11be236c0778c6d17a60fc40938e1f0fbe437c0288bb72476034410090b91ace55da093c2471be103be0168127189e2f3c35f8b11176603bcb1341278dee00b41a080750082019ca04803f11ba02f45cf88df11b6148c92291ab28be03d4528873d0e8237040938c8319222f8442a87df0ed6437c1008af0824f358c6d28a150dee1afc05b90b9010202640698009129e28dc4d193e880eb0104033803f017a00b446e88db18ca31c462b8ef72e062fcc5888bbd00ea2f6407787ec80eb0e9c1318c7118ae319477b8b11177a07941f9868d2df22c3ca048b9f013201d45218a4d1a22284c4f592cf1eea1a7407b931b029e030c02983670a92080c810407584c6437c1f98ef71916315c6388b9f217218c406184e1256a159402993890fd9010601f88dd00ce02f45cf802d11be236c020812d024e014c0a0807503a23df45288d6302de31c46458bd9177a42e483080c31d7a0ffa0b7c0bd007e01040938053028204b40e888dd00ce2e7c03a88db11be3df45288d631b4a29644fb8a15281200b40f48e3302de1eac11e8c43189e2ecc35f90b90d3a040c1d98631018e0e3c26485a906962d220b7c0bd007e010446d8127064e1e5c0298141025a074446e8067173e01d446f8f7d14a2358c0b78bd517c2385485c86310186138457141e9817a00fc020812700a6050409681d111ba019c5cf807511b6237c7be8a5519fe29446b1816f03d22f3c5f08e1504623a6c31881f517ad07a605e803f0082049c0298141025a074446e8067173e01d446d88df1efa29446b18da514b227dc52a8cff02de00b479181e917722ecc5e28bbf0d7e10e431881f589c256ea0f4c23d02060ecc09d838f090211fc46a834b069a1d820e8c07502de02f401f8041024e014c0a0812d00ce502446e8b9f005a236c5818c6118ca31045db8c6d17a61afc1d980450f5608f40e896ed03ea080413c89c11b76358c31890c909c207a20e8c7ab0d7e00fc46e8067017a2e7c01681d114be2b5434f892f02a611b423c8cb507fd01d605e803f0082049c0298141025a019c46e8b9f005a236cb7c807504de31045e987ab045109be37b88eb188609a60f68bb88453237403388db2df2014c0a0803f07ce00b46308c41176e2f4c1d98045047a24ac4938215148626fc85c8e7304f108566978cbf0abd07d601f88dd00ce02f45cf88df2d2a3d746319257273907a6add8c6283a308f402283b3148e270c4ae827904f63dfc1688aec82df23746f888db11ba019c09380bd007e01040298141056e1ef45cf802d0fda34340f48c4f03da2f120a0c30d007d049e09680bd007e010446e8067173e237c46d9617024e3194b7c8c4719163bdc63d84f11982290c6888f7d1266503a093d617025a02f401f804107ce019ca0488dd173e00b446d814125ce37c4b1380f10a4649145288d911b76358c56a812707fe3d74220820103a25dfa093c4792c4224bc39a81268283585c09680bd007e01041f38067281223745cf802d11be236c477868d00a205046f8962701e20ee47be810314a229646c88dbb1ac627dc56a816f052e0804bbf81d108820ffc23c8e4527721ddc49741d1ac2e019cb4297630186) (ReplayFast.packedGroup 6 0xcdc5ea88db18de22ec0f4885d1249236e0168c770f5a2fbc10687b5126231e40f489251056213463988ff0e6e3b2245dc93118f11eb60168c7712621eb205ec0bd11d9228e19b83e3097521d642185d690b352b46ed47ad805a31dc63c8afd08ae31cc72c8c6f10b21e9443a87ad1b56465469b86bb1e92314c1718aa1183a54ec4518c43261a13c453c8ced1ade2ae431c88ed018658f2451c02d18ee1eb4603803717724a9c1db83e311da2f5455c925b19fe2e7c650907290ff00b449b8c7690eb31e46b98c7490b331e472c885595fa34dc6d582ed1ca120ee04486e3015e20648f7872903ba20ec254883f0492239409183a0907f365c172483d86e6191a41dc089066e12ec08d8aaf2ca120660f2868107923d123f7c7c929511fb64a789aa896f12d425b837c8fd700b44988c768fcb08643e493aa8fc701b43348a108fbf224446247dd81ba0e1a3e9c7d300e11f5e19b84bb1bf24ca40de93468f971e9c77e47c58e6a372c709838e8f7b0d1c07e80c521f51ebe34f869d0152161c2c18b688adf241c2b747a190da479a0a2c90b11b226b44c18a0513be2b24204869d12320a740a2456f930625da19dc56f2759001662e861714710006002800106751e660d581328f271824307972128ae37e40de81e31b8e1e4a3c7c33717720f0c7538c530c22310c304860f1aea1ddca4a86bb0e4a12fc08d8c070f320d043c78ab28f330f0c47694cb0f6631c43c38c6e8f1f310c6298d631b8242d46bb8c6f040237ba3bbc82b109a21746398c6f0f661cdc9a188ec8eeb0f2c84f43d383ca0f4c220848509791d860168c888e9f155478186908e430cd4a0d430386820c0a285c7d90a1619f430886b50afe088c02746b58cfa502c87c428b8b061af434e40af879e183c304811b27b900a601491870d6a247a014c0af124a00a46ba40af8e42574405791071bb2116c6c686cb2d725ba4adc93d907820a2a390d5d10e4200a46ba892510ba53d441595b9190a02bc88396b925064f62014d5d103ca00a48f74721aba221dc19b83ef165e35d4431860f118d0a2eae880af220e21dc0f2802903de04847698ab3156236ec65f828b23de5254415885d29ea3cbc73f428b83ca574444086e91e9241046ba833507ca0f6425f93d9181a11b453141ef8c2248b40f4d7411e9100a6ae8887700523d243909740805319d434595d11b1a0794057910703d221dc3a785a710c6183c49293c51246231c3978425088e1e5c01493d9066e1bccb418b9f2b720d0c1e088ed15662ac46e0902d1a2229dc1b2908903de542c145874308711d3e34581212ba202bc8838d75292a20ac42e94f51e5e2dbcb5c93d90d9656e41e0820d25011b2e19b97068d6b57443758dd88d5b065c67a46a997ea03445df469b929a28ca346c00b147d029e053838c8d130684399467f83b6045c0a7467b80221824385967c8cd713c43db8fda8ca328d45fa45ed841a55da06ac15901aa174e4a7898a8b87284c8f4433b867613da2d6cbe901a22eca2bdc0a902fe057a2b9cd452c3115c61c68eb5026515a6482880d101e16142c3858305460a94150840512fe290c2b485d70d8257d22b4c9051556255437e93a6880b24141a88405129224bc37e89548acf34644bf880d101e0d3c2b2c5870b060a840cc4563929a273a2afc16d0839157627986bd198114ee5698a1515aa291c360863302fe1a7a26dcb330a8512860308a4086271bf449741fd862607f2247c1f904b511ce42f916e88c313c46b590be889727344aa44398196034c0cc442d92a226f220bd73d1631104e3d482f911d91036103836287ef14ec7b543f3927230aa1f8c8d5068a0d1c3ad80092d610986130918b21590fb633989dc87d714dc303857c87cf1cd41dcc3a7121d0ebe46386090c1e15ec008438f92a626ec121409591ae23446978d1101290e1e0ed93b702910e161d98ce4830b06144d2438185460a8423b4371a7ca02121b7c23900810db65108952867f023404585410036098219dc06114390ce60e593a4864f32bc414430d8dca36aa172c0850c8d0b7e1528b3885a300b464b42cf85d24dba15bc06b1f950ace2ec85d30aad0aa64c4860c852f4cd4a84426f81d63804038426980de01b4a3c42478fb24402118c50d0b9d08a607381a483eb19a46364141a8a605020f4cb0f11022c4a0f3c217055d074698c80ec82df323c5fa83ab1819050693d8c8e825b03cc35b41278cf225fa088c839106e150a078d01117be5a9460840ef843e481a05ecab11a222ae467f8095870e197203bcdf7044a21b4ac891490e5d01d60d3815e80cf0acc0384041929a254a01fc94f134500b6033802d11ba237c46d80bd173e00fc02080af15fa396453994531e5e01d4ad18cc3012a25d43e5807719fe23d445d8e5521be1e5c07793a72df2338c47540ef808200fc016846d08f2246c1ff4095808202bc05e803f00ea568c6618afd28a629cc72c8067005a237446f83412e06095c7998bed17de2f1c5fb879912361bdc11e846d05bd01de0958f2f135a236416789d513d6389cabb820d17a623acb0c407591b600fc0208e5915fa3cbc53980af11ba019c05e8b9f005a237c03a86bb1e92116448f882b05da0ba435a857116460d044d689751ade275467f9267012a389c03b844b01a218da04ac3f303ca5c1c2064077970e)) (q (ReplayFast.packedGroup 6 0x19e6016867880ab00b402a4399805a0e625c4c02d2c6d2e1e016913c970b00b491347f5805a1fd25c1c02d26892e060168c9c96ff00b47044b67805a33325afc02d27692d660168dfc967b00b46db4b37805a42a2597c02d29d12c960168fd2964700b4a794b1b805a55ea589c02d2add0fe601683f8961f00b49fe4b0d805a4ffa583c02d22f52bee016903e95d300b47304ae3805a2f7a552c02d16352a8e0168c3a954300b464743fb805a0fea1fec02d07f92a7e0168c10953b00b46494a73805a3132534c02d18d51a46016869094c700b462e4a35805a2fe2508c02d1785239e01688e6941f00b464047f1805a1fc24f1c02d1931273614a83ef00a102d634e86a3036202d2058d0150c3a02c487989ad13be1a7a4e4c7390e762d524e1c7e7249d26f63f3804d0d164cba4d2c9cb12de478496940bd8a4602f2414c02d182231ac9a08c2682eb00b46358c4d17f205d464044978c1615e2133c3470fd50166a7b8059281104b6133882280b35494096817100b203cc15e89a510523d5c64f939f0b3a23c4b488496934b00b4a92812d02e2269240fcadb051904b602c9525025a108415a95a719e504b60169525103e4ff4a1c85971a421b4c096481f805a54944de859d103e108c47893fc937b1ae4a9289bd19d2569c09649bd856a10841778826934b2b6ca704059803626942cf952502d605c402c89ab805a53824d2c9ab005a54949fe95a7134a23c491049ab805a549435b85972a3e33ca4d2c02d29ee5024047859d0d720234ac2498b9f6a2302352c9030d4926263188633019e2d824adc02d1636309c647815d02b21faa4a2c34924722e8a1d3c02d1d5e31aa1c0c80f0702203211ac3a706822e5c8fd8303046a01020fdc1fb27b5112e22582a6927b081c3f5493b91e245fa48dc5cd155d243e4108cab0b2a2d6c038490b8b7e208247bc61d2e2a196a47ac5cd0b7e2092474c5bd0c95237e4cf854291b73ecc03848cf8686056c4c196409177008c012836a87ff0ffc61347eb8b0e160c0cc40ab86660bc2053c0ab014d1eb61a3894c845711041bd837707c608aa3c7c1b3036e42aa3bbc66928f116ce47c92cb09f10b962d982e4894f18443ec88c8850f0a1c618802d127231da143c8e9094e0a1c3bb82c3915e22c44318dd91aea1bac99942878eee00b463b87ad17de0b0c621855517aa0f04308878f0e062494b4e8425088e116c5dc8d8d183a314c1a191551b822acc47688ff0f2e0a1c637478f805a31dc3d68bef0586310c2aa8bd50782184435d86e51e92314c22c833511961e5c3ec87cd18de31c447687350f5a2fbc106802d18ee0f04253887715662ae44678cff1a3a338c5dc9055180d0b0e3d68bef005a31dc46f8c6f0f661fac63c88db18e21cd447b82c317aa08343c786e518a634ac6838ed28f1f1eb45f788df18de0b0c5ea820d005a1fac63c88f718ee1ecc4928425088e22ec60e42c391be1fac63c88f718de236c6388735005a31dc3d984a710ee1eb45f782c3124a10942238c1d0f1e0d0c7818bb929962acc55c8dc119fe0d9457380c31d4e4db4630478f91be1fac63c8c6f11b631c41618925088e129c18e890b11ea23bc0e5849885871eb45f7802d18ee1aec372878f18a60b0c5dc48f5894e237c3f58c7911ee31bc3d68bef03ba12a456d892518e64ddc47a490b91be1fac63c88f718de129c3d68bef0236121444985f9201e31cc47a8925095223ba47bc7ad17de00b463b83ab07820f0c6038bd517723e9c0f2878f0236471447748db894e1eb45f7802d18ee4d1c46d83ab07820f0c6038bd5177212347d348db894e2244639937711be1fac63c802d18ee31bc3d987ad17de23d44929495084a111c3078c1d28ba236c5ea48f5805a31dc3d98b070d761b947a48c53059213c44768ab31b76358ca038e43167923be7db949491bf1fac46f48ab866e22aa07dd04b23f603ec16248dd8c221f64460487f99f201c2133c2671041129e25387778fd631e2253c8ef094e21fc63a83c711ba23d43bb871f117a12fa47ac8dd10fe31d4253802d18ee1eb45f781e9124a20ac4268dd918e6078c39b84bd097e0e8c19b8bd511d723fc3da820d1d91237643f8c75005a31dc3d68bef084a111c6ba8c1d0c1e218c46088c70f2e0cdc5ea83c111b7083445dcf2911d90f1e1e38d750dd2183c431872f096a231a1e3c3c70eee376445e8f9c8eef183c9e29495117e050a1e3c1e9124a2c146ec426785760ad413380110b224c2c1e342859aea4bec25d81e30509129e0168c770f5a2fbc25387eb07560f041e18c79180e2f545dc811b0eee23723c7c6eb1e921ba422c92ba8eef0cdc30488c70b6316c436544a7805a31dc45d84a708da00b463b877710fe31d446388c903d2213442e88631bb21e5c639937718de35d458286f311b623b45ea8ab10f9e3574abe8c708eef11b40168c7711d6046c60387771aea183c46e477790fe31d46c68c530f5a2fbc1a0802d18ee18446218777278a24943cb86bb11da2acc5588dbb1ac632fc47a8c7119ca2f54365878e91eb1f0c3e78c6f17aa083486448f1890e35f2477ce5918dd23ae0168c770c122372253c4a7005a31dc47488bf117a4f1445d48e9805a31dc46ec93718e9129e253802d18ee237463a88e9127a31e2474c9212d9e247a46fce5918f12376253802d18ee) (q (ReplayFast.packedGroup 6 0xcdc54b8bef11f60c747ce42758eca08043b0850d0a0a2a7c5508ae30f5608f47918a8712be09d446188fb063a12fc25d81e303ca52ac1fe427586420cd413a807107461c5407842838a1a14143e190971c46077414186e7281619045f794ab066a3dcc02984c3070e0ff2141ce2303ba022c3968733050633ec45b83370bd246443ca42df95423214286897905a220dc41c805919022a7c552882b084a50e41ff86790bce0b7c46987430e8a20043ff8b39081e280c4ef89110d45179e286897905a2515c51a943907fe02dc5698aa10da2191c72990970ec23d9c3798729201618248988e0d0d610b7e286897905a2515c51a943907fe02dc53f89ef0cf210945398a9f154a20ac16f86f30dee29a42f380f70cce238428c87611bda4fbc2fb8a9715c5179e51a8a9f2772412c11983a301e20ea43ed83370bce284216fc479106e20e416f89110d4132164158c84990320ac6408c85a32e2cf2640c2470a16357c1684c79adc65c8ca594b9b8f8643024e6c4791761231619b89cd1fbd22663e48899049e0cb43ca88c517361da263bc7db1e7531d63ed88fb11860c7418b841a98e70ccc9eb4419915a015451b841898e32a7c57183a3076603c450896e32d8931be23c8f3c98d752848c287c318c2238ca1c909718d612242439347232243a42f488c098d71f0c84b8f8b18c25a2c20e81672955112e11e967885ff0bfc2254c618a0a1da262ec8e5153d1b7e37086de98a711341bb8375187b52b461e4c4d91ca19e261dc7970f8630ea621d72f159d170e2e18a428dbf1b7c0384c3d884203b40fd4c3b9e461d8261cd38b153d1c46388870f002130c648f891d0dbe35d2613c615105d307630a8b068d43240444387fd0d425064608c40f081205644bd42df920224bc9d38ad30c4627fc20582df0811302e35790e7050d2ec64718a9e96f3238c3b04b0791ca29a2417c8e114d110a62048411085220ba350c901110e22243fd86a111a3056c441c159033920be0ad8954902b241c50a88150b0e1a72416c52709d63b9240aca15142e47a41a78b388d0b2a8454e882d141d142e550882f1539101e5468a1511ae23544688815080e1a8a163c73d1106355a055c7db06663dcc46182c7044602aa163c317058d091e12386852571091e28586b510c2091a05aca15120e158451c834d0fd602d2054c7450e86358c50a8ecf19820a2c8f480a9169127268b18f0301e125661f784c3033e052a377caa10ec200a46a143dd86865ca2001cb4b225e2d2c8098be707862ec4ad483a3000630ac34583dd161d07860f086d70e55000e5f383c3176256a45a58b95186a404c37789c90f4e2c3c00189030dee32a47ba8c3714a22954b298d63142a385c67f8c2d230607cc5bc86bb1e923b3c31890ed059213ea001cb4b19362f9c58383c3172a30d4ad4901317621bbc58789c90f4e229c36a8a2d185a2de452a8e7512b24a6c37981b5124e000c1798c0b03b61cbc2fe8c111a8230ca608d4bd1be64f82605c6d50022182439781e11bb22472001c5b312fa28940018d2f071e1e0a5bccb0f19fe3a8c1ea8c36945b1a046cd49c98c2a30b43408d9b161d1bbe28c88e500761bbc617445f8c2a117a02fc8d31391016e02d805e8f5f241c3d744d591aa1352296c79f0a591f5e3fb8a2c816b235c05a47c78f9e1f5a04ac8d501291c4e30b94f08cc71f1c331412d993e04b2145c90705151bc60358dd08d271a4c38946b78d261bc200bc693002d05de34981768b431a4c2d041798d2605e2143c6b7050d1ace359828681e703cc143416982d20a1a353c6a7050d16662cc82868db31b6414346dd8dba0a1a370c6e1050d1aae355828682cb0594143416b82d60a1a0b8c171050d164e2c982868dbf1b7c14347118e220a1a384c709050d1c1e38382868e0b1c1414346d78dae0a1a36ac6d5050d1b4e36982868da31b44143459d8b3a0a1a387c70f050d163e2c782868b3f167c14345978b2e0a1a4e4c8d513912d760118b7880bf16d402f4ae18d7e4fa23d7c0230f5d24261a18b5c88eb242423a48bb91762b821c0c907070114b6003852c945b1d1c51640b591a202d23ebc3e30fad104e1da8412980f1edc932483bac122a7229dc6170a7517ae1f1883a83ff07fc168455b8bd6156a5fec90924b52ebe30d8bae96db01b48d844d9920a2db21cfc4d9073d2fe68d082d0841319f41044bef8fb64ec2145c61705151dd63df877497bf0f2c71a4439804610e25bac3bd203d07ae81181ea93a7274c2ba4a6d94da2dd25b4c7bf1b451f560128b6882731f5409c4b61804e2d825ecc68b1f052d260138b4887d71f341f541c1912e07023c6c5e30f191a163428d0e968f1f1c5a34bd58b7a49fa5e1c9071cd919961f1866485131f1c1444bbd8cfa3e4a5dcc6812c910a3e037828e87e70fcc539485790ae5cd25b7c54916dd2e966ec96e0974737a41684ba1a38e0ffa5cfd5c7141d042e0858a62973b4c9c1684b9b89b253720dec1bd290d028e0518ae2973313fc8ff46af8d5e0a1a358c6b1050d2e564718b4a8d731ae414343dd8fce0f74026867f0c223d7c00885f70bea23048318f392e221ca25c8cbfb05a20ef461e402d805a52da5c6c02d220d0cee016833a8e9f00b43a74005805a00120b7c02d02dd2d2e0168b4a81e300b40784b8b805a477a093c02d024d) (ReplayFast.packedGroup 6 0x183c599807102f6044213ac27514d2238414144d78fb60cdc0ee8ddd28350a0e28580bf0fb601dc415802d066e15546ee88fb287259cc1c381e3274509d628580bf04d2298c5508907153e20ac37b827505061d8439e84d71bee28d226bc6f70d7e185c1a0893516224e9c5518a1108df11b478142838dee298c35f8617120e2a7c41594fd146a0d045888a1105061a743ff93a708da3c0c597428394c61afc41b88390c2e241c4158a5f148e42bc4c1874508720a0a13ac26914c61afc05f86171542241c54f882b171a1fe43fd94fd0d3a28d4a5d8a5e83633a1451a407795421d441688837107219e41ff953b04d2298c54f8aa508f201dc35f864d122618ea03bc75105a22cf413a846f0cf20ffca9d8269153e2a8403b81b109ae1d0c3a2880110561f0c711870903ba20dc41c8a630bbe28044888a470506030c21c8a352e461da4aff945700e21b5c0b281a48507298c141863689af11e446c8a050bbe1ff426b93a68bbf11e4489840889af260c56a88d9140a25fc521883710721ff4151891312223d44470895c836301dc1ff8a9f08f22a843a882d1106e20e459e827508de19e4a9d826914c620ac3b08b8d0e7a3f649d3897f12ea2364489891114fe2b4c5218a051ea210240d88803054a0a8c4ae864f1302177c3c2823d15c615542f28a73146a135c27184390c65135e31b84d7087125765318aa514d21bfc26c85d702fe18ca2ded4570c1e59f2205c1650d6101de1348a630c2a29a438288d307fe2a7c23c875105a22cf413a846f0cf254ec5508aa5105601dc4708761171a257435786b30b02054c2de840b02f6044457f82a508222a4c40b440b87fe4e0420545bd8c1e16f4b3e876914221e5c3ed8ae3076631ba205c479154201c426e8bef0cce2b8c33a840b070a28424aec4790da61b5c0388bef066a2b8c2058ce5070a0e8cb828a10881727bc4f980b719fe28d461d972280ef298c30a8a6907fe11e4a9d8aa1084a280c0a98195081628044ae8a630c2a29a438289790c1e1b4ca6696e300ee1abcac18ae318761da24bcc07117de0bac4bc4a038e0a0ffc1688aa10d661b4c0d1945708d228d417580b714fe2fbc4bccd2512db30ec57148b78752284226ec4dd228d1d46237882b123e1c9e22c953684eb11bc13a86848d471d1421c464d8c2e42bc4c1874510021ffc59c95428c77280456a864c88df2e24587882b08de149636a891c88df0ffc551863b146a109c5a58a9f08de19e4a9d826914c62a84552882b0c2e1a8c39387610e7a001409388cf07ba260cb468a7f13c2034c5008241047e3bec204820105b21ff445b88330ea210e42a1877b0a4a23e245bcdef141d1dbe16c8f670c9a1bec41988f92ee51c9e351826304d2298c30b83ff154618ec51a842716962a7c23786792a762a8455287730e4e40b44b589832d1a2b4c4f08a011df6102416c93d510661932393c3ff154618ec51a8427153e11bc33c953b15422e1c400913f08120804a2a8a008d4709a4531861707fe2a8c31d8a35084e2a7c23786792a762a8457184a50d461d8489f82011df627844fe94e712d51a8e39e95b0894b2b8c531861707fe2a8c213953b153e283c5c384a48c7718ec59e8d730d091936205840902b605643fe82a30a8624bc37d88f88c7718ec28596b705a118ee6b98b0e84d320ac13491970bd30b4416fc93515450a0e2708f1284d3321413482758a1639641684269990a0a0c13482831056321413a8c8105be1dc41758e530c990b7e7898aa10ec21cf45398a9f05be284440c86cb0ee21da451a8ae301e208043cb840f14d2148c8298d32881f0d0410081e520d640bca0580c32dba0d9c23689e1197e339216fcf130ec22a843248b5b018609bc51a834107521dc43b48bef04021e5c57183671a623c8a141c82b190a09d47898c8114e62a7c55086690d0229a450882832d2e0b4441b85e7081e0b7a2f3c7610a460b440f68ea515c629442f2943714690b7eb4b82d111ae187430f86210da2192c06182df04de28d216fc10314e60ea416f89e113d232fc6d98ceb026600342368045039e363c57142df9f520d9c10087d5212e0b7a141c681142219a453482830c3a30c416885e7081f235c4698681142219a453491850ec21dbc20742838d0228443348a69050646143b081ed081f22ac57142838d0228443348a6912f250e4a2b840f05a109d66428c81153e2a84415850d12f20b4441c8837050619a43408a69142209d42f3d43928ae103e1ff8a35016e0ea44f78ed884eb2a7c3408a110cd229a431f850d14e609d484b95810ec228d44b682df870e2b8a13ac681142219a4534863b0c7e143454f8aa50eca0b7c19b833515c601c41d9804502f6078c0d285d7134e05ec3b28a9f0206126c13a8e23034e05940ea91d885bf040c7c288c31196383438d8727097e130c478831d07460ffc0088ed9038627d435889d5259d0a0e6428c8110560b7c286897905061d8402c8a73153e2a845c68275070e2b8c3d5823d1e462a1c67f89f715ae1dac20785e900e20bc42f386412b0228d4078834119ca1a8623684bf097607941fe45e78bce07740f28a1107663c841ff82ad075e004445996510e5117a60f186e70bcf12fc396846d1d0d103e19a88bf28163fec0f18732870f1b2c3ed8337152e014447d831b052909d6286876504ea)))) (q (q (ReplayFast.packedGroup 6 0x28d4539920b016e298c528866914d2024c5bc41b5836a07740b292b2836b00443048b0500e23afc8f396390d5d02d603b8aa110561214b5d8b3d05a220e441b8283036a19343fc8ddb083605ac05a8071066a0ab43ff83ae816b02d451a96bb05a2126c1f68aa08c9b02d451a96bb05a2126c550943907db22ac5718a11077e229c55288e311ca5b8c3b08a6914e61cf429187ab008a29bc53f8a85150e3704515895f226e13843b8820125aa0fb48c741b590565aec03b8b3d154206d4a1c88e311ca5b8c3b08a6914e639f43cb87ab1bba0cdc57145df865e0c6c46343118f86388a134c32f062e231a0dac07710565aec59e80b505a20a0c2428aa1083609a419b81b484d3121425d83d7036b2c8447188e50ed61d8453487970fb21cf430e86f71e3629ca05ac485079e11046c084bb044e087c1978f8c80ef20ac54f826900ee02d42ef864d1cb20b442858283036a1104350863b10060c4231dc6d30dae4d84351431194221a8440b8e230c76184446e88cb06221ffe00887070be61aba31dcf4315c61d8411e8aa114e61eaca878a85150e36cc4af827b0642377431d46a19e862b8c2208aa10f2e1f0c3ec887f0ec229cc543823d12be1a843ff806d00de200c5088045076609e4100837b295a5cbc8ac4803888207941f2880111e212f213dc045076609ea3ffc7c30d422a8443f8a851b661f6431d8335065e01c440b81e31002004231dca731e862b8c220839b0c7628440e781e3008a0ecc0388137044e596a350c4410da61b5c0388335044e0e6cac09533295a4c7c1d79639114a594435c41b58bbe01dc05a864d1cb20b442858283153e2a844158a350682158c0da86d30dae50e403883350d461e5c3e187db0ec22b8c11e86a11a051a8e7c288cb11e2050a0daca9f146a0d0405a85df00ee193472c82d105062a8441c850b120210041348a63154a20ac0da846d0ffe200c5088eab13ce33fc54888170d46078c43f8e230ec21cf46ce861514d21c1435986af03e248146d885190cce19c44aed5832bf121fe3ed896c8d47205c40086a3002250e41978ddd09821f6c1fe481782e21c24359480392020794400880300221c243fc872f0c1e50e2401c03514e60794197937d0c1e47bc6ee912d073219d43cb87611d4229a2400c6090e0e1cba3ffc0b5153e06d4240847f08da28d42ef80770c9a3964168850b04d22a84552882b084a10f408888f90ba21a8c0f296730ffb00443fcc17108391a8e351801109ae0774356c3fd09791a8e19784bb07fa226463a41b5905601dc2ef864d016a3964168850b0ac62a7c51a8283154209a453189130369158e51a8a9f01e20ea43ed833714223e144788f02836b0d0472c82d1106e20e44808aa51056158c75583651422034c0f28035022229cc4c68655036a18541cc8a690e0a1cb20dac34106ca3aac4bf88d9274e290c4fb838b071a3a4c0da89110872456c2718cc08cab1d0c35145639202100455289e713c22a446ae8cbf125e0e2c1c686f301ee07c44bf873d0ec21f0c711817103ba12240e641f191a6186c30c86af0b02205c90f81f10ac519362ef80b500ee20ac59e86d52d75177e03b85df167a4c1c34245df80ee0b7c88a82d0854f0bcc15342dd8f8643a205ac077016a0b4416e91150d090b7603b80b5260e0b4213ac2dd0652573a0fdd673002102d61348a630c2e01dc2008a9f15422a9441580bf0a1620e435f827515c600b42ef8111133e19340fd81e303ba388c3b0823d016a29fc74b8db10f56146453986111196274c19a965483f72a8454f826900ee10045318617017e142c41c86bf04ea2b8c2ef8aa50222267c326802d0506241c41586551c46069c3fc8d63142a15840fd8a110d5a29a437b869f0d3a057c3ff8af48d5b388c4868cfb0d5907ee5318aa503f62bb453947f98bbe00b45508aa51072142c54f826900ee10045318617017e1afc13a8ae30222267c326882b0506195471181a7120e294456987f914e61ff441746ad891259f433a860f0e5a1ab435b47fd8c2e1bdc497929b0ff711fc47c47f9805a142c5508a9f04d201dc2008a630c2e02fc41c86bf04ea2b8c2ef8aa50222267c326882b050619540fdc61111960cd471181fb091250e443f465595422a7c20086170d7e2b8c3268aa50ec21fec11e80b5287229fcb398e971b621eac5398c7111ba22942fc95612d7a19c45088a690dee1952326caa50f8630ec3b080b514fd177e01682830a1609d4571826914c61afc5508839017e243430b890700ee2a7c552882b02f6177c3b0873d0ff201c4307864d0ff61e5c3ec8c3b150229cc53f8341069644746b18a3514d22bb42208a112ce60194b3e47fb8c1e2a843b0873d15c6185c4838aa51196230419788f3002217e42fb95ff13a629cc3d5911d15023c8c534834b14fe59f46b18aed142119363078ae314c6073c0ee81e51422013c1d980cf0c9a1f6428488dd1196125c19785f700211fe60bd8a630c2e01bc19a86b70c76073c0f28a110766033c32687518c22364a326ca1114c642c4539463ba6fa506c47d83af002222ccb28872e8bbf05ec285802d017e01dc41587c31c4607742ef872100e1177e016850b017e20ac03b81fb8f86388c24481dd0116425c78981fb2bfe071421142838a1602fc5508aa5105621dc5c687c31c46230c46081a7066a) (ReplayFast.packedGroup 6 0x1d8439e811114c6193480580b507fe01dc53481bd00220cbc25d871f079e28d20deca6903462a844158b3d023e077418887610e7a0444531864d201602d41ff8077011e1c7c51a83cf2a0e228c995848f043e0dc41d041a3954220ac59e811f03ba0c443b0873d0222298c32692fd14e612d40d187291196231c334879714d21a8c2f98e7d0d5d068e550882b167a047c0ee83110ec21cf403b860911ca1a8a08fc11114c6193480580b500ee2a84415872f0e5a23bc3048669167a0b44141874d0e5e182408d860f2016284425f832f02f1044632680771056189c0d18111124a0b440de872f015e183c3048a35023612fc25e8335065e0e8c1ec80710022284405a8b8307fe047c9058165039906f60d1882b0222249459e864d00ee078c0ee81e5142202d41ff8311037a122c08d84af095a23ec30488c70f2e1f6c3ec85f3078e28d41ba8763052d06f60f18627037a28d4057829711ca5b8c59241bd95421d8439e81e51422073c49282d10c4e02dc21989970d2e1ca437c8ae308ce29cc3938a690c2a06f237cc8e50e9d1a5e0f28a1103c6073c308860f14e601c4233833527962b8a088c1a3022236e40888f49066a1b5430b80770d76068c55084bf03a6130c242811b146a0f641ff87ff14221d84068873d12d650b20d8c8cb1f0a1c9434b411180ee238c1688b3d034601dc415811114e623940d843c795c60efc0688a73008a0b4402c80b70866265c71b8799078d06c655087610e7a1aec53486f90ed61e5c3ed8ae3106e21dc45a8a6f14fe358c0d8848507fe39f405b86d30dae0a5c51a41b1a7f612ec50883cf036120de8f38e7d10071b4c36b80708df3183c30487250236597425f8ae3066a1eac37c80708ed71d845348aa10e7a232c4608337065e21dc57187ab114a25b437cce7d0dad04463b08b3d0c9a2a8441586110fb22374465832f0e4e29a445296bd142221dc41585550c221cf416888371072016435d8aa50ba217dc4e9896d09c205ec36b8cc10222175c37b8a43133e35746888a13125e1be405891e91556057a393c7d90c22232c19785552d7a013c46e867126f11ad60288fc700e1068e03b88e5034510662aa80512f1e23ea1e3cae3068645544f38a9119fe2a843b0873d14e606f430b861b0c320b1ca648b8d083106f606883bf07b9068e313864d10561dac30481a30e4e2c943978b3d2d7a06f425a8d751bbe0f1caec85f30b9d068e415864d0c4e1dac30486b514d2068c3ff8761171a25b44019187167925b63048f8511820cdc19a85f715c601c436985c90dee274c53987ab269d200e30a87970fb61f645718a7314de447453f86d32872515c1ff902d14691ffe304882b112e07a446087c316791ad65508b870e7a1c9c35a87608ed701dc550874d8d461cf45bc46b583461f0c84b84732a2d1a8e53486b50c2a1a8a35aca690c9a01dc5508a630ed61ffc22b80af28ae114c59e86b50dc61d348c2850d14e61cbc571876103ba1eac3258e7d067a1aca3ffca630ed60ffc415807714d2046c51a87ff0dca502c59e871f05d6425a3ffca3514c61dac1ff882b00ee29a408d87ff292a238c38f47ffa32e53323fcc1dd268d1dae326943908861b8c12980b48e3f2e343b0807715422cf41688247016e29cc53f852315ce29bc6d8879715c608cc1eb83371e06014414c46a38c4e29a4326807710561a8c51a8457015e515c59e82d105061c7c393c72f164a12d46c9471f95421b4c2e486f71e2606d46ee88c1065e2292351ca69084a193403b8aa110561a8c1ff9439088e2cf416888ab05062b8c38f8a11016a03441df86bb0da6172474286f7149a06d44f58fdd0ed91c7e30788e303ca38a43b0872f14e61eac88e86d28d470d54534842500ee046c3268aa1105610041a1896b148627843518b3d0e3e28440f283d927f6530c19a801108d2045c7e181cc8e3f4d6c8aa87198fb62b8a351c627084a35d430786e90e5e1ca40f2874f14224554571464d80ee20ac3268b3d0e4e24947a487190e2e07a419a85f90d2f046c25f464d9cb201dc168864d0f2e1f643e187610fb61a8c57188e5050629cc03b848b065e4fec50880450116023c550873d0de620ac534869314de4d3c34b8fe314fe298c2fe80f70da2177c05a83a107fe0f3c05b8a348d472a84539806514d21a8c0088e7d0e0d1a8e73e87088c9b01dc55088e30ec2220403b882b0d42046c55082d111c61d8439e8837107201643798aa50c9a004419793fb1196284430880af0e2e1c7c5398a35016a5314a6184bf07fe2b8c1d18425016e1eac53f8ad32a1e29bc75182c7125e29a428e847d12f61c1422880cd0c4a0f72350c6090bf22302326caa10ec21c2438688f314d22a5c46e8ae307db29cc3d58e7c836b1e5c3e187d90ec241445394179924a0b441ff953b15422a940bc846d02361824582872f052e01c40e784af146a479c7c280b7112e1e5c3ed87d9132e29fc56987612a1e3a8c5718a73125e45b411d83bf008a38dcaa580c516c905e61ff8aa102f206d435943978c1217cc5829552836b249416881b5002218245828729052e01c451a833523ce02dc25d8f85112e29fc1d183d70fb21d849058ae314e61cf45378a630cd229a20dac1dd097a0e5c0e6417987fe06d41f6801102f2182458243ed924a0b440ee84bd0e5e1cb41d183cf0c22)) (q (ReplayFast.packedGroup 6 0x1aac7f344598b3a23c2195c1291356177451a834100c6184c0788b4b074620e46ba8459088e0ffc23c81e5230e0cac53185bb8d02590a195c3ff120a2a743b0887d14e61e8c34285bb0c060cac53485230c2a3bfca968aa0865707941ff89050cea504c37980650e0a0cac30b84c11da21bba342c1e50e5e1a143798675125e3bd4534483980c6247c4d54837825229cc2ee8a3506822e7c5ac8d268fff3dfc3be877b04822d92122c24521d61aba10cc21904963e623b5c6f7105d1c6e2ce86f10ed51a5e9728c9f104216742cf859711e2004432bd4390abd147e6308f3b01ba21ea089c89b0225118e37986ae8753079434583a8873b04e4046839c86635c1c49283311e910c6e410828d0b2e01c2122cc611e760c3a0a2c17115b604b204dc09b08c504a618d80f10c262d2c1d183372e0a17741d58613169627240f286a304a5018e30985dd01e22d2c03185b102520eac12941298a3e2d2c078861300c616c416885dd146a0d0402c83a3048a0cdc5cf81e51e065c1441c85e30d36042c0948399028a3ed42348b8711e24d24249c6bf1001051630983a3169603c41228b9f00c6177451a83410a3e0cdc14d85b11e065c1441c869b021604a433a8a690732178c212846d03ca0b445398aa500b2492c222819509260ffc05b89ef144e294434b872f0bfa22e456e8e8f00861d842a885190f2a08cc9dc86b30cae1afc0a28631148e135234bc6f30e36491446487cf0ec104a619b97050bc620e478181e5053629cc2d88059105647bc396873300e250e40e586091172256424c8dc70526507400d81290d2e1c143b086170e6a1e74909469b83ca1a041e4883700e1147e1d180f10c2609140318b4b066e0a6c2708b5f03ca5c1434088390792178c823807085db147c32f429b809a1f9c56e82ed0535184e2ee9163116e28d2031c2450d362dfc18d85dd146a0d045cf882b01e22d2c4d58063107207943098f490d020e645af9213204a2e1a370c109020e015234dc0f1063609145a5868b0b8e2bf459145c783ca171c43540d98d364ac2031c901120a240c55083ff196e018c0ef86e101b11f9651084d30cc1171e41c886f0b8e1a1206cc16b2a22069406c859f050d184e7a4868516da171c03843a9809a3f247f087e5017614cc5cc43939ec221b2122c5dd048a0eac18d885d04a724c45fd4245905617740788b4b146a0ea4508861310ba2184436805905a21b2c21285e3032a25b448c82450de6094c08586bf0d650916415861310ba0b441d18b4b01e21ffc51a85dd06820ea4436885f1096016419b8a1103be12e40b786cb084a25b448c8da911e20ffc05b8ad313de178c01a819502f61f6c5528263125e3d9c43b8b8d110e22244bc816102161afc12293af1402260c857874507261e5447091b5050d0e4e6d482331b8e0e4c0d3805511c2041c534424591120a8415288072a7e1afc3638543133e26dc88d8245072525e63098a350bba0ea45088161184e042a4b6c61310ba0b4451a87ff169603c42ee83a9142221b40ef83a30682217c4258059066e12e40b78da911e20ffc05b8ad30d96178c212817b10c22a945648ac3148e27f458d93af05420a94151896d125e221c403898312e60e640b0872d02161c1430a8a6892db28d405b8ad314a22d2c2ee83a9142203c436585e3006a29cc55286f3124e094c396810b0cea0e640408a692536175c26c46138c2626aa433c1650d65184e2ee8a35075228443ff80f116960e8c6ca886708b625b43759707065600449e381c726d2184a4b6cb4b0bba28d41d48a111b2a077c22d83a309791f8602687e11d7120e619882ef2e0d20de035963a8fff2d2c3ff8e59135520562ce86ae8fff17740788b4b07460cdc3ed87ff146a0ea482e8a108fff03c45a58337074641748b144b988da11e425c943907fd1e662c786ae8ed7200c3a6c59d0e4f1c1c357471f88861114a3c45dd953e0c6c54f9163074617745a58d7f01e1181e2cb86ae8bbb2a7c5f191631696181c6078b7503ca1a8c2ee46f992622a7a351cd7508b6111c6ec91870c1e5524a49967711dd1a5e047831d0f2a238429f4607926e2a7a18dc93727d5044e2ce88208137026c3f383370636044c44b8138873b1f9c19b808f0c0e0e7408946859e921cca326c16b050d0f061aa83c1014517ce53483c3176d17a6478841c85570214a429113055651e20dec6690379142e37b81b080ef01dc342850b05a239645c445c3929a28fa254c6c102b2170c318448f8daa1aba1e2c3c5077e2a8c4918a348917185c35743c78d764a6436a4371800218da03bc82b016a01dc48e85e8861f03cc3594231861e0c7446141a3923a2c3a03bc07711c6068c36a86e514c63d2455086bb016a2a8c03b8761171a08c4141c6f7160d08c639e82c9154a06c40dad30707fd06c630b890108e224bc5698a15051620520d1c0b5161d05e637b9244823f01bc03586b68223298c56a8ad3148e40b43198a35018648f4bcc40b580ee044453180b50dca0b4447282830222298c05a940b066a01dc3728b3d0dce1b44550882b14d2187437b81b503620bac69240b58222298c32680771056402c50880b5023e068c245811b095212bc3049697118e2cf443b85f3046205e20d1c11114c620ac8cb81a2837b39f453441a380ee23940d18aa110562cf408f81dd0622) (q (ReplayFast.packedGroup 6 0x9742c3930707fe11c40d882a50dfa0b3a179c79d1a4d074e7a488650b4a3d241ff8343022334f451a40ab92021d8444087f700ee1cf455285dd14220bcc53981d30d761b5437286e91e92461c53188650c2e39ac507930701560ffc57181110f5615a488e8a8f14d231344c141d38e0610142038dd910c6116c0f1842b146a379c33c81d3015e0f3c1978b05200a01940b7442b868606d2203c9232d7628d41a183fe880b39645398a0f0f3a240444087f700ee1cf41e28d8d14c62d7c90a93911fb629a453887051a32513424543c594e6283c3ce890111021fdc03b873d0372484c53484e1241e2d7a179c76105e61fdc03b85dd14220f1471d8dd8878b17845718923124a5aec72c83c5146a10941ff92d7141d0bce3b085dd0bc2013c5718611120222043fb80770e7a2a9435d86d50dca3d248c381e90dd6298c164833510ca23cc30b88cb1cb21e5c50784070e4610ac45282f3063a0c5c17882011a5229c46ae8d2f1a3225fc751916d101a09745e184cf080a4aa41ff442b941e298c30b890111021fdc03b873d154a17442fb857709c239247ed9213098a05dc5388d5d1a5e3464b6f8f2322da097454f8405157e0ffa203ca630c2e184448087f700ee2a9425f846d29260044ab0867114d210ac37b83ff125e4e9c1a8834f15a614ec3f584068bbb2404440873d0c2635d43658ae30bba29cc01a86111e92198419a88651dd1177639e89010c2635d43658ae31b1a298c0f288810f56198449285dd10ba22f43048a0f2d723f1461c8a348cc3363453181e50daa410430b83d907ca2a7c51a83411501177639785dd0e65184e6c68a6303ca218c30786e923de23bc491969d2d7619d43798a3514e60ffcaa38a688bbb1bcc33a934f14d116ce4098a648ac7247449082ef0d5e1acc68495da885729a4508861108da12144788b13153e11046fc810315c64b3c1d98a5913ee0e44119823d284a1d821c1c077154229cc5078a6316be4fcc33541918c123fdc69082bd032211142f892290e5d0cae00d8ff71a4201b42d042cf87fe2a8403b880f0546203455283810b0a256c215917100a90b0600d808f26460b02148c0eb29fa1f246b2850d0a0a01c4042824b059d05be03895df06ee1a4434441298da6200ca2b833510a2113c261411385220a4c3f380508217511c04240f18f62302c1be409b825a32d2031c44102264b9447887fc8033026c00c812914d20cac2ee8a350682018c30980f116960e8c0f285551afe3c0c21286a300b20b440b786bb10061b5c36882eb05c2042c30a838319824d245238ac9123201dc4138cd32b062ba481a8a0e8707138481a8b5e82df04a45a5832b074603c43098d7f03ca026c78186a305a228d4198943907fe02dc53f8a51144e018c2aa8a73003229a4453812b0bba098c0b78f0526522a5c3b08797173e148c6e587351c260e0c89185b30e02197a0b7c12916960cac1d180f10c2635fc0f2809b1e061a8c1688a35066250e41ff80b715a6552402c846d00c6155443b831d125e004437981c30e5a402c39786b1073222cc2c0958302de2ba43b48a0e82df21dc0948b4b06560e8c07886131afe079404d8f030d460b4451a833128720ffc05b8a7f00b2018c2aa8a73003229a42ee834113062a3c2b18761112205bc05a880c8ac7148c96f83830f090cc636994cd100223c204dc0f116960cac09486130746026c16881e50dde35fa04dc12901360ffc5a580f10c260cac19b83a306621d843e78f0320ba23c2198c12901360ffc5a580630656158c09485dd003223f45a580f100c60cac2aa8a690dee05d204dc129003229a45a580f100c6177451a832b11fa1bdc30e80b714a229fc5698479125e21dc00e8f0526522a5c53987610f2e2e7c29187350f020e0c3304019813603c45a5832b066e177409480630c260e8c198809f00b20b44470876103ca35fc7818675084a00645cf81d9118e183c304943900f21c1439688030dae2c2203cca730f3a1cd451a83ff016e29fc89189ef08da193c1a08aa50256147c4128a01130620dc03c888d0ffd20de311864f025620dc0d39521002120de1628953277226440864825946a0ffc05b8a7f224627bc5528b1b275e056c14e87ff104a22342d08953098a2644162810d2771147e312815d1be9076633a8f031afe0cdc56d8893283e1c3424481d90cce59f4a668e53067e22cc14940198cea3c0c0f288e1066e1f6c54b851f1582417456d941f00ca07643338959003215023d1c59f10411aae422820f0eb1147e3ed851e866323840b7890102520cac5a580b50c9e177451a83410c261d845c6873d0d560ffc19880b708662b4c0f286751ece1bcc39686bb12322a2c5658ac3152227f4406880f170a176e2ed82a313010cc6195812900c6184c0788b4b05a2079419886ef8d463c0a355c0f116960cac19b80630c260794781867511e2121c342d561075d026e0788b4b0656018c04d8612865704a45918b4b01e2184c031832b0a270cc48c3969d0c1635d2195c129153a018c30980f1169626ac19581e50662461c6ba84470d0a16ec08586ab0a2605bc03b949f106d144e78a8bd50a251aae5a580f10c26018c198868503ca461c6ba85bb02162bf4094806301e205bc03b8a53106d1a165a580631861004e0898597280a0a1c35781c50025180e15a95c511e2) (ReplayFast.packedGroup 6 0x1f9c460419d909a22441ea882280ff017c5c48aa10222350402f8aa1153e06545318aa317122e1c0ce8761171a23f41ff867900fe29a41758617000a2b4c0e9407f8cf20ffc4808111153e185403f8405078a2844379861129a9067602f8a0f170e2a84597819514c62a8c5c4877311fa20bc33c83ff12022a7c30a8a1712fe23644d689ef13c228144ef819d1ae628d400c84271d3e39dc8538b2b1c0e1024749911b05462b944d0419d8c2a19e41ff8901154a1bdc202828b110e222421482a110120f8435286c102b6136a02fcb8900be067417582e1033735cc42693071a9224741ea8f4703363d22170cb8900be0b841758903033a35cc00c884d032a24e46168c3317fe30d45f386170e6a0d043768a17185627bc30893071fd633945e687e709d251a47a480652d690f561ea8683194906761f98b89033a241402f82e105d623f4a9d8feb032a24e457b8c2d186e305461a86171ae65abc1a48ec511021cf451c935517ce109446c89832d1a2b4c4f090a7119e0d8c7498a05151e09043b78380833b06741f9c93917fd06761708f2f00be0bac47e953b1fd6065433080191e6624e457b8c2d186e30cc60a8be7186a185c4b588810f365a3453889e1274e34fc7218241214e1bec37e819c85d71b54382856285c3238402f413d8e6e5aca02fcb89027a21346b9805f260e352448e8f471e921b54170819b85d659ec413955f0b41017e5c4813d1ae623f47998feb0032065449c930310d62bdc6168c33185e2ffc5f3805f2b82066a02fcb89109a2244411829d0346017c47687970f66230430883f280bf18545598ab11ac637044ff8a17197e34442ae90a708122ab4217805e83471b541ea413d8db62e2409e93072a763fac42e819512722c349818c2d185e2ffc61a873d069218540d18881274e1bdc36a49059ae6006236dcb89027a21745cd44158d7a10e209ecb89027a3cbc47e953b0337065449c9303185a30cc6178bff186a0d2430a8d730f36285c00c8eca827b2e2436d88fd0f9a18440ca8939161a4c0c6168c33185e2ffc30a8d7317fa00645f38bcd033624e45868903185a30cc6178bff0c2e1cdc37b8341135a2a0c3c489d50a322f3401d813c83371b54490891d1bb2066c400872f0e12105236dc1950cc20fcc00c8939161a30b436d8c33185e2ffc5f386150f661cdc1a08cac91fb4c1c5c448ef8c2e2ff245ccc010f6630222ecc9030df6176434e48b791c60062381ca6314d21854381444d91ca00620f5c739087105de2268f490daa470c0f5817701b606fa450cdbb1ac6285c1af8d2a913710e436690d290f71c24008486f802205c4359486b920a3ab241cc61709e645f215ec2bd0abd1c9e54680051fd21604247c705091d1c0e5b98a108dd3138c2c3851b12e106feb9794ad243906560ca9653171106560ca8b89145a06fa0cacb890dca35045c493072a760fcc3748f2f0e4e1d845c691970cc228d498383ff0686283c3ce8dd9032a450c3818a688e4f465c49c86e90cc22e2400183f316de3cbc3938dd88dd319845c493072a760fcc41c8aa3146a283c03b83ff170e39941a18ae3232e4c1c1ff84711bb206546cd86810cd229a437486f70c3a4e9c54188770a324b3241cd1970cc22e241f98dd912722e546198c370f661cdc393c66117ce4c1c60a83432a761b948ca872704be4db40dd8c2e832b1b940ca91948f5b0d143d648378bde1682412c5190f89204e0a982808fff165c0a282868ffb2fd45f48bed17e6187437b935c837f1b9433e81be8f932f4c25181ba8e4f1b944908ac5232d06560cf81950c9645ac14343bd877a000a391c10708e906fe308919f037d1c0e3348d9a84bf067c0ca825f0c951ba654f8a1107fe271c53446a995b62082351d53b18fe30946468bc1181e31a41a487372829097e14390910d6507ae158825f03d6005a0bbc01b243a05dc0458fb103d516662cc87268d1320fc03846619ae62e22309c59301090bb637f82ec8bbb2e34a5e87608b4b24c44768bfb07862f122b2c1e50d020f22285c48503ca4fec34091ed07920cd44509254836f00d486d93fa810706dc04144a586820d9a245cbbf0d520f0c766863488b72a944a9805508a228848b687850f5614aa215c9070fee01dc552880d0aca203a203ca630c2e241c3fb8077154a25d44c193a71522297c23e880f07021b041f04405953e0ffc33c93a883a704441e28f670de65ad20d8c471120224bc0d88ad305422a3412e41118fee01dc35d86d50dca298c30b81d30ec2101c50781110f9e1f345718a7316be39a433541118fee101c5c38111080a0ffc36a86e514c6185c7a488650d7601dc552845b0c2210ac5af8ae311ca0ccc53488c30dee21dc5968a430c61116e3fb8407170e044420283ff1e92219416486e514c61b5435d88cb11820cd443b8aa311ca2a942858a6888571b9435d861107062c1a203c1d30ec23d2443286e9080d04460e987611e9221943748111080f1f0c7074111880a074c3b086d50dca3d2443289010222298c30b86790fee2e1c4bf89e113062a3c5078a9f07fe01dc5528355059e0064853840710ee4d1c0d38380880f219446193c506661292202cf4910ca1692167c7970f9e434457141d38ee602ac55188810e7a1b543728a630c2e3d2416486bb12021fdc03b8aa503a6260c5008a8f101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0f285c70b765252208c6e5253a000a1d8c77f000501fe0018e5900fd0eae0d58af923590ea61f783a886070d0c37b8d631b8227fc50a902d2c2a10a4844828b0e8a2c742eb8b390b0a202c5558410841720144038b1d085e10220cac3ab0dee11e41a08ab31562358c4ff8a150ac258546ae8cbf1a2210a4145892f155a159c5aa8887085e11d203fc00315fa0654472807e83e3063c3664195926e0ec4ae88f2f13c601fc1818003162e316c63f8c0f190e3234480819500322fdcb9f834115662ae4316820b1b7637045468af5280e33fc10786170c32390c4b796a30872150c36a870503e210c441d4195991a303c1818c5b0006115c36d81770c2e30940ca8bfd15662f74b9f83e3076e378c5e0803718950ec6470807e841731fc39b89010af61a8a0bbc00302ee379a03fc00315fa082c181807f08e224dcae88f2f13c6000c63f950d18d22fdc6438c8d12020ec41d183c107861fd45e081b918961a2c2e3851288e301fc09ec55d000501fe10589e3060601fc00c88ed156624dc09e8bf680ff082c4f1830300061b6c03f8937181e11c41db8037178101fe4f188ed156636ec579893700fd1b6e00186d51b5501fe5588d11157233fcae88c5b181e54346348c872ba6323401b890117822dcc03f43b18006316c5fb8c8d0e6e0ec435186bb0af61fd41ec83d717822e2c68e420b91c6082a1d8c00312021cdc351857b0fea0d0c1eb8c2517160ec45ee8447156608344928dbb2da51a8e5bf8c4b11da13c4341c8a1156519864158755207a2492328cafd0005105e30b8fb8841724dc20b820b00320c0c0018c5b18fe303ca868bf7068215ec57e8c8c8af724043c4873717ba466406180d11c322f0220bc00315fa105a2b3c107259d158e46a83410eae42345f5453da36a1aba20bc303041600645bf88ed156636ec3288937027b31fc6468c0f2a1a240409e420b91c614f40018afd060600dc20b86d502ee24dc105453d800614f42aec8550f4914f60018afd08ae0c0c20b86d502ee24dc5bf8c5b18fe3234a86820b18961cdc1f28de282ef1bac0018afd02ee3bb2181c0031cb20c0a273c04517be04cc0ea80fd0fd90c0e18188e5126e000c81984e713c6074c438847089cf238c1814471991a31a46258e7d190d0c0e3728003060619a432184711abe14343f18d95292911c61818283126e000c3728de71e660064334864309c24db40618c7f11c2278c64388ed156636ec6e09423107620ac82d44179b56000a181c3c50606074c00190330dca379ca9d89e31e5e0a0c00c8f3311da2acc50b861d126e31a2105cc0f0a7a082a181c303078b3964001430da8ca3aba181c1d300061b946f39033050624dc79980192a7631fc6468c0f184a31a45fb873708f21bdc30e939912d65a349d38519156208cc43b948311d90a0e18680028417303c61284790d45074e00186e51bce40cc6188e59232a0bbcb9b8d75181651020d8d571101d00fe30b8d630c6618c48768a15120e00fc2738b5c807f241c30b8d63142a43b4319894d0fd6268492e40279ac6009c876803e834725244c78955021a0c0a0cec51913a5066e5e5875880ff1cf403f4195991a303c39b9358820b235c720800a804f185c6b18026812b149c58c894d054622145198e9080ff2acc50b8ab919fe2ac404a8af50ac2105a012c737106a0092013ca150c6615ec8f4402584161d62011c027004600949988aea80bf041447c4003832a2e2402f80031546298c03f819b141e067447e88e51ae628d41ff834308e221ac3b08735109a29a459b861515aa40b44208a5115c6074c0d1407f832a000c5318aa300be2e2403f8761171a0f1447e83ff050606c21e2c19514c62a8c1e281b48857185c39e879d05e613c4735875706a21b042b38a708363185c550873d08e2240403b8aa503624e9c49786c1069e0d445698a8d08550f165508b8d022201dc6b98a3511ca0d0c3b0873d08e224045348b370c2a280454793a71c0e203437981530b021ac21afcdbb1ac6285c1af875c80072e2402f83c50aba066c6b98563260e24e46198c35182a2f9c00187352e7e2acc8168615225d158e5c4819d078915760ca89391859066e426819a8a4b20ac6ec875702f62d82268c20d120e185c39b88ed0f122acc1a283471b76358c69f875b08522d821e2c93917120f14983885d0a4a0654616861700be238c61a8c370e7a35cc9aa8ab1182a2f9c1a1800311da510c3d38bcd18561344199832d0c2223747a488a5124a17e4b7f8f3489d323b4ac48ab30d7637048db892489b722043cd8617120623b45598ab91b76358c5468a17280e33fc69f842909b60d1c74b87eb1396487c68a44db885220e469f85428853185c36094da884f1aec7a483c70c620b24275843887e720ac6ec87590eae05ec56f43d598b2315462b8c51187e1e6c73e43c580be23945c48d7300fe3cbc0ca88fd2a7624e46168c33186a2f9c60a8003185e1e6c1a188ed0c2a4aaa19dc0cf094101fe471805f9712017c597807f109a0cec0cdc91d03361b5219dca9f1ae628d41a08019109a1fdc0ca8a631546283c0ce87610e6a4c1c1ff886b084e0cec57181a30c2e0e944c188d9201a25146ce88cf13aa280456a89eb04822c6c20481d314ee057408691e113a2264a170c7091e3d074e48186f702f224bc53988770c22) (ReplayFast.packedGroup 6 0x2ae44e28dc10e6e000c24d820d09a20c4c3ad8c3f1d2a13bc04143138f6a23fc5598dbb004a2ae44e28dc10e6e000c24d890d09a208343ad8c3f0eb22da47fe84ef09ca0bdc1928a090f5a276a055c0ab15410a1630b8d631b82158483886350c62422420a4121a8523cbc65640b38f6a1342055c761171a1cf4203409f8e7a1ea4a2188ed0c4a188c55c8ab119fe35748b6877b29920b1c4a48b6515560c4a041c673008a27748c7407d81062832014c0031cb20a149838029050a000c2f0836d1ae6006403e8651013e54ec79980ab1606318c6028c67183642dc5f68c41176e1ecc4768ab31562370450b8cbf1d2a412c8fd80b31b1a105a059c0b313fe36ec0018d8d1f12390ca038619121102ae05586f70c3a1944a9d82850006178403e802906da027c19b8f33078e1f3c1c78a8302421464119879521d221dc16181dd274e5174236860f1aea12fa1c7cf3300320e3cab58c1e871f0f5439b8c09071e2eea1eacc0d071e2efa090cf33003218740a18a1702422d5a1e3cf2f2e2a3df21b6c4db000504864f78ab31e4222e447640ab87620a12014c09f00060a1419b807d07ae0fd405586512a76111c79785e126a20ec420b83d5024231ec6328c21188e1bdc1b687fd08e20d0c01483c686db115c001412187ea027c3288285088e01f400185e107620f5420b93511e5e0f5c21394f500522204090845706d9109e1fa809f0ca20a14223807d000617841d883d5082e4d4479780ab2a760f5c2458b0318c6319c60d8c41085620ac2138bed08af115c6f1442792d6109c6b88a712199122e1fa809f0ca20a14223807d000617841d883d526a23cbc055953b07ae1bdc88e8c171ae611c61ea84171e5e0cdc3fe8343078e11bc9d3444780060f5c19b87cf0006111c6ba886324ea2472223d13900050ec624580028157000c1eb8447090a388204fc003050a01f4534809f15422e1c48083f514c618542388a9f01561d842f083b116be28d41a089ad1ade368450884db83ca1bbc365447196f202ae0018285013e1dcc05543f5850a0f166c68002850b0f14142438f88f20c32142c07f09b60a1400183f507ae0dfc50784710ec21cd44f1807d14d2098c0e9861d0dee21a41ff838f050628d21c7caa1120201dc54e876110fa0d0c8168eff03624e9c53f8529054a0a8c23e838e89b71dfc142c07f00fa29a45318a0f153a11c43b0887d0ca201dc9c88a731542240430a800307ea0f5c1bf873513c6098c142886907fe136c36a86db2d3a28d41a1902d213606c45288a7f0a520a941518703071f0e3c5b344db80fa29a400186f7080e0d0c2ae8a3487eb01fc23887610ca22a84507807d14d2136c480807f153a21e439a83f50005136e03f807d14d2194403b8a0f153a11c43b08aa110f2298c9c88a730e6a144c5508077153e01f453480031422040c26d83e30db6314c33c814289b72a7c51a801905d5050e481814288e3238c26d84710a271a2c289447189b601fc1d88a35153e0d0403e8a6916fe194403b8aa1170e24042b1868108e1158e5078a6316be57ca26dc07f153e0ec400c8003146a283c03e8a690ca201dc5508b870282240417583f583a61b9430e86f71bce1012175c90114d22844081834114c6034430a8a1711b24cf40d88a5113d6020c23c874b003e0d9416682fe82871bdc47b407d80fa0fd417580030fb6438442e8a970f0e050a1fac3f50005127e22688ec85d7000c03e849f1b1a0baa24fc00303ca16c41f78675208247bca4a42eb91ca0baa213c8ed1566358c41c8ab10c2e240c001940712d6109c26d96bb18410db65fa836d18910f1e30b890326a23cbc50b897f144e29fc5598a71148623b457983c7093e31ec5dd8bf12996311224fc8a704c6127c5f48bf31a563a5c10082330225127e41c8d3f08520f0c2eb8bb315b228f21e3c60b17e90bae470807d0006178432880ab26a23cbc1758019120623b45598ab11b76358c6ae8cbf15e616b430b83c7142e20ac12b8563093d16b6481801913363164aee8c0318ae2ed460c8f3320e20e2c6e280fa878f358c0018617142e095c79996bb0d760f1c31884f10b59050e0018337058623ec97c831d0c1e35d40a194948157000c0558aa08dbf077424684c0891730c44328dd90dbe38ea208c8f1097d038e3e78a43149a32fc4f58f212aee08cc071436d89e2122a179c7cf12ea5a3467682330eba038e10088c480fb000c2088e5900fa0ec44f1807f19b22e1c50787610db6240c0a08aa100ee2a743278a6302ee185c1ff80e30a92239433c8405242606c49bd86fb0dfa299c151836c81c7298c5398c4d05e501f60018e5900062bf447088e500fe104453189e30ec22a844808b87028201dc5078a35153a2a9400c8a9f06821c9c4f78a7f01c63d547bf87f514e619c42898a1123f60bac30b81b11306484c6ce8a8f09d60b345e18fe901f601f417f93a68feb4c341798a71091e3464aac44118cd210423f6c67d0afd077e1f281df01ca05423f1c50502d11e963a289088de30f0c8ed46038c061674378477fa066000a3b7c4dd0c991a8e00184852551182e1e18bbe8b8f1c442e346058d761aca2e3c81510dd127e6018c0917c62eb460080d1093d16ee35786b30e9256da289c0030a262bf42e3428580060f5c302860b050915ee5a180a2850b046c14244718dca)) (q (ReplayFast.packedGroup 6 0x1dc5318615141e1edc8688bb082730004168868b033a01341f5893502722a8a0cec001000618443e68a690c2a0b44571820d11c62a7c1a0893512ea2a8c67696bd0eba1bcc270819d1505016e000899511c224c402d41778d161f3444881d280b7000400180c9116e03e40958c6d190656944718c13068205dc62794e30f6624fcac48ab3157236ec6b18dc12422285c70b86350e72034c065805b0872083c90c82db0ebd05de0008177019222dc4718c13112203e409585490f9a1a2c30881b503a7013401d857f0a6611947b18514836b0004001834119062c7c5ce8be11f4623b45598ab91b82285c4e29305166a258c024827d064223220bbc8e11262000406480f918da324481395a5116e00040018c83027a05dca718c4f0f661a0c49f4177800200ec29b8139161d04f6000800319062c7c5ce8be11f4623b426888eb0f122acc4198835068a36ec6b18dc116e21d6c366862f031e3b6a07cc8e101f1048600191ca81f30004471801901f20b445078a3514c628445348a9f16ee2a8c0908891027a2b8c19b87cf1e0a00744648fb516be18240f181411d620ffa0a0c445082104f6000834105a208348d78ee114e61afc088412180060d045318a690c2a2844507807715422e1c1758a17267a24b499d40f98002265400080f901fb24c464140f98192238c07c8891126203f2088c8910f9a18447b2942116a60cbc038880303c62c14400887a81fb000400c8c1302222c3c00e80fc82230004a718c4f2c0e384449f40fd80022f145ce8be10b4a34142f640f9800203244ca8019126200040018c131906409c5e295a50682020a064c00104a501fe3648b6080b30004587402982e2205c910880280070164000c0031cb20004141807f01f2000466c814100522e2c36d8aa1120e2e1c03b8a0f154a05dc53183ff0c2e03f433c840512fe260c90981b10dfa1bec5218a8f09d60a94151838100aa1b04064863281fb04f400040f99ae6000203fc0011ae601fa000c0030052000437290331bce54ec07c8ae3146a283c57d83ff041a0d0c1e28a9d03a646e47598a7114f618746ae8d1913d629a4929814123ea030c68f869906d2100c49740f9800600046c6807e8003000c57e800100fe283c5318a3500522e2c5c3807f153a00a45718aa1237229c468c8077120205048fa8d1f0b020a7407c86150c2e123c53440f980522b8c8dc8a7121a225ac54f86a307fd00060018afd000102ce304811a8047113c25f40018002283c5c383b1154201dc5318a3500522b8c00186170222008c1df8a11006a29cc3db8d2706b652d2011caa10c2e00a45718003022206d4106834312d629c44f090811aee29cc01a8a1080030ec400180291206008c1bf801900022f5c5ed8bc717a21cdc1a086170dda2f3c30880831752079401a868b0166461c3758f4903d2376419a9561114a524c25f408381a24662000c02306fe00640418bf118fa095c62a8001260e307a02fc8f10022077425e4001961600a423c8ec518f600040598a4f188a240c94987450e8611e44768ab31562358c6e082851aba32fc214908909da3714790904b0c1a150c11c805f129902ce34580fc80032c2c00180290936013c5dd80010f2e293c30880690a72318a041d30700460dfc00c8f33010631645fa8c23041a185c3da890311fe2acc6b18dc1280e40b441c908903d60d9a041c37f1e66006404180b318323b1407c8c56815b083439b8dbb1b8200943ad8a7706ce13bc21882a9015903f600181e5006a18443e681ef1e920b0c88440f992061e24470841681072fac4778be48047240c0148003004607940418bd717b62f240518bc717a21cdc1ec9041006a014c5278bcf1cde24fc94987c915660d1cb5d8dbb07e5020e001802303ca00a40418bf118120f041ec9041006a014c6228e6f1da6318c55886f71a22238c8524083a60e1ed4001802303ca240c014808318b22fd46068c23078208341ec8343208200d40298c491cde13c449f9293216e13a4559882b1b765992041c00300460794481802901060e8c00c83c1208200d40298e6f11c61ff205cc3d90141020e39b87b50006079447f8ab31b763704041820d09a21d6c3ac8c0318320f641a190410cc1020e47f8ab31ac636ec55d87370f6a000c0f2802917c62fac5f283d90c2e390c8208789006a0d440298be91cde13c48408bed0c621ba4360802e8047240c014857b00462f5c5ed8bc717a22ea439b861701a2466498384a2804700a42bd9307004631f462c8bf518462efc3da820d068623b46828d76804700a42bd8023176a2eac0598bba80474c1c014857b009e240c001849b00462c2c5f88c55183e185c06883430242000452788e118c61bdc1818a511eea405428c80fd14fa138431a84a914862934509896b13d60a2c3a187d506cd00061a180d10c2e347447686c10d7a2acc55d8d631b8241c46d9863521120d9c57c87d5134e02e400080f903aa119a011c0290af6229c04185490e6e1ed448188ff15662ac46dd8d631b820094011831317d62f9430b878922a20d442928e7113110c4e3da88ff156636ec0128dc10e6e0834268875b0eb2306441983431d2a41c450d860c81071ed4014857b11fe2acc55c8dbb1ac6370470b80250046020c5f58be90c2e390c27880450baa0cec31a40838f6a23fc5598dbb004a) (ReplayFast.packedGroup 6 0x1fc4158555161d01fe001807f159224643648b610cd901fe53a8a470eba01fc319405d80020d0c1ff835b06b20d1c1a288d70e6a298c1688aa51ada13ac27987ad146601745b08845168229c453c8d2f1a3234446b78633217200b435d8035102e23942f98a110e065bcc1df81d30b122b8c4468d1b003a2b6c550405d8002000c552873511ae0d641ad8d6d09d61eb451984f306860ffc16886c90c66290c5248d2f142633b4694935310562c3c2aa848515c623941df8a6914225bccb5e803527f6162c37983350d3a200a010c001000600540238a0f0ec21cd45318a3505a206d401088450876083c1b189e713c22794676897f15921d743148918804300040da8047002a1d845078a6300ba1e7c57186110a921cd451a82d1154a2c3c49a8555003a21dc0f78a1101a2095c338825304e6185c38296b50e621aec40181cf10a22a8414189e713d22a446b78db31a3618e409b85a900410a0e0688d77003e1d4c57f863912c62934025927684e7000c068897f024227843a98d7684af00040018a63142203441688aa514d2185450b897f03d6265c5288a4300ae175c01089a70e065a7a0f7c33707de0a6a0dac001008e00543b08a0f14c601743cf8ae30f2e1cd451a82d111ae0d0c1a083ff153e2c3c2aa8337090a0f5c14d939309761304508806f084a073c0688add0086463409b86c9132e06d46e092d8836b00040018345068e2d841a08a9f06860ffc46b8ae30a92155419b848507ae20ac9fd939309820d7c50885a7039e265c0688021026d01760008761146a283c168805d03de2c3c12981b5108a10ec10783631ac234a2129c001000619c430882d1087a1b2406981eb06ca185c4f2870515925ad43988919100620ac03b8335089d06d600080030ce2193c30885490e6a0b4455281b50c2e1c14b5e96b50e62284435d81cf01a207c4a03801f132e29fc4f3813719da5b1c2eb8021143e14b20f8c61b15fe2d842a186391ad25b1a0f7ca0f146a017451a81e98682317202ec00100061d8439a82d114d21854587805d12fe29c452189e103d207ac5a08845036907ae21e86c901a648220dac0030e6a25fc52189e103d229c45a081b5122610320f4c0cb21da24541b241b580061cd44bf8a7116822d84488934880bb0004001873505a22a941a18341068a0d1c1ff8a9f090a06d427587ad03d20174422843b041e2d0490d8a7b159227acb53891883d3000c27984eb0c1a10e40f4843d0d92293452389eb15920dac3aa891883d3183421c92c483a7185439a8aa506820d141a38b1900aa19743e284eb12fa08344a08da0836b18540da8a11006a3c0c35d926315c506d630a80d11b4239e4524882b19da15543ad820d15c5011e023814482f701842a18a4112de17fc272851d0a9d05160008994808f000402380fc810705ac7da8144808f032400a808302f624c40009351189e538c587849f0002322c39a8b1f15662ae46dd8dc1023a385cbbf8e7f0c2e186c30c820d040e083c382896f12c606d45e280472cfa17f42ac41b58002185c58f80d11c1657c42dc81f082f74d4449880012b4a313ca718c8b18da1cd408e8a5114fe39d449394bc823b000c4504083802a0324041811d12620004001861119161e6c39a8b0f2d7a028405c870500ca0fbc6098617065e2f841a090d11e122a0209ec34120d1047649880010106032408e83a317220f046bf80350bc6155208ec0030002005464587350f3631b4ad2808301925cfc5598ab9156236eca038a1719fe34441a096f31826047409e81a70e022b6c58790ab03ca00d41ec801d01ee477435d80c303fd04f61a0813d04c6209401d413d80021cd458f8be11f46512c52b411d800215ac6488519007604f2041c5490192005408e88e500321524498800100062c7c5e28c8b182603443cd873528c60d045598abb010618b46dd8d631b82501c57a8db30c3257c457f820d041e25344b1804b1fe6183456f95bf0c7104e633886112d6a1ccc66f8064823b24c40008003163e2f14ad28c8b18da0f0c068879b0e6a5cfc04196db15662ae45588abb068a0d1c6b18cff1a2236ccb0396f316e613ac52b87ad129226a44b28939009646ec09b40f9866e0f5c36f811315b609341e888c680e71b7c56d401591c2005202dc433167611e44f284d4802b000402d8a69146a0b4407c8139023a29cc5af88e300322a7c1a0817b15c60b7c00087cf146a0d0444882d103ca0cdc1f78f030d96508482e84b9119223c403985fd07fe010c05b89ef144e0e2c2a882330a3200520bdc00116be29cc5318615141e0b443db92dd02f61cec39c81b50872210c9238056836b0834422843b24e105ee000800314e6283c3db8a630c2a0b446038957122e158a0bbc6bb0925047609c805b146a283c07c88e302ee006408e8ae282ef18440bb411d80022a7c5348a6305a22a9416f8001041a0d04308868b0f9a152444887f7025600d4b5e81111eca508435d86f301320c8435b817b033a1cec39c8b350012253c4b18a37134601240da89c114a209cc08e8f74836b18546b18a15016e015c5708ece833b000c30a945f26d64d2209cc8b70002000c02d8b8700ee298c5348615146a283c16880f902722d7c0ce8ae311c62a7c1a0893526922a8c35f81e5066e0fbc78186cb066212e4a1c82f307fd06760018a73170e))) (q (q (ReplayFast.packedGroup 6 0x304c242973f15722ac467f8d1101f202b44939386830f00043fb8be1030e117214dc139289207de30883ad0271074eb5e8035036e502c08d8851066a59420c3c001163e36ec6e08ef12232422453b85b708622d1206bc00112723e8c0258bfb2852005406b818703a629fcb6041d38002035c0c38c9117c2322c58f8dbb1b823bc4419813d827a28220c3c001192255545f08c8b285231b422e8001163e189c6dd8dc11de220cc50492ed01f31cd4537838907e1035e0008c9119162f847628c1311ca00046488c8b163e31b422e800306861cd46dd8dc12c2a40b47788ad114ee188441984310c1a07dc4a640ad800231b41a08c1309c22c7c31385490cfa06dc1f8804f098a131cb198f750a8e3fb436888148097000407e800101f200544d58b0f1122012c47187cf066e3c1400e88c91f6a214449888e10c12078c0a08c4f2bae1ecc4768ab1197e1a6cada404b9262000407c801517f63e8c0008b9d17c226ac587803300a623840008c4f093622443fb862718da23fc5598ab9156236ec6e089c51a224b4c0c38c29051a502c05688d524320d9c21280c301ae012c7da816b24d1035e000818b11a64a6c39d8b1f0dee4b3c8858b35130a281c06b843f1ffa0c8c53640ad91fe2ac46888ab9138a2acc6dd88eb0eb602b441582d5009609f42a58f74830f00046278c6d11fe2ac46888ab9138a2acc6e0849b114e2c7c3b9834321120d9c06181870da202b446981d3178a1a040f28565201647b432281490e1207be9dd851083a74a6c5b48ffd16e60bdc4eb40ad91fe2acc6dd88eb0eb616dc0564187800623fc5588d111aba2ae44e286f70c3a06ec885929b15de2aac54d892f218e223a019c67d006503e64988001161e26ac00a8bfb204e324407c88e318260d040c387b3189e23840a6805d18da1b445e2818f8206050a0c3c00113562c3c4718bfb002a061c41588ed0002000c5fd8c1306821f3c5598ab11b76285c65f87590402063c462823311c209ca0c7c00111c20534636861d0da1061e0008c1306820cdc3e79329119621dc9a393df1852575c476800300022acc5588a171aba32fc497904b0ca6425207cc00117f62c3c4d5801517c23e8c5ce818711d500ce3e6861101f2074ca0582ef05d223249a381dd0065061e0008be1105620cc41a81d3189e014c47680ad80022c7c24d88a70c4e2acc55c8ab1157637044e28db3031e02b414d8c13030e07ba14dc341094a062c1b1428591e232ea141c6f71e1509de448807a84e700046098bf908de0e2a12bc82b009602fa0f7c0010da204340f78bc51db601147f942538f9e20ac05f8891265107c62af8010836b5b9c032418f80022c7c0c781b4830f000c0008abb1b662acc50a8dc103de0dac1b38181030e235c34f8bdf0dee47920f7c001018603345e2868123d9074e3e680f90c224424a0540ad8002000c64a8dc11b76189c5a286730c1a1cdc4ee875b231e138402181d3189e4b4c02287ad141202b44bf41d38f9a18443f6418f831a063c1b541b58b661b3a0d9c70910cd05360ab87f900390486304811d83c60502086c3d903ca1a04a6188010cfe004207cc7cd0cfa00d4af3804f268e0fac7b2807f865e004203dc6110f9a230200ac001002a26aa02ec8e303de0e72025c8910d2d011e0009176805b000c1b28dd5123100860f78554802b011c50780150ec21cd45318a35004229cc5af879d005a012c00c8c1d00065b32025c0010ec21e7439a82d1154a229c025861b0c32017403d8207129a01fc10781f10d8e183203fc43d0d9249ca03dd0851a5501760008003114e2a94168804b0c2e185453487050c32186c3ce873501a218ac508839911ca2a7c02e8757161e33b4b3e81e515961824396891910061094219833508220ffa02ec00301a2034c42288430bae10e44c79407047e27bc5cb838b03660432025c0030f3a1cd408e939d03d625fc9098121144e29fc3638a71108a032c8918d2b040e05ea016c79d0e6a298c01688d706b20d6c6b6402d80021e7439a8a6311ae0d0454f834307fe0b4401692dd296a35b4571882b00ee080449a8aa3090a3c0c07c402d80020d0454f8a6305a2030c0688a11005a4e5c8e88a6880430054023876114c628d450780210032012c60e8001000600641d1873514c628d4168897f14e201ec355805c80f70004001873512fe2784168879f15c601ec0908753126a0da4551842508660cdc25d848507fd01ee00180c301a22844345804d007623940a6851914d203dc96f405d8002000c1688a630e6a25fc521805714e2285c53f89c100320dfc2a48a35114e017431986bb005a0e8c39a803514220efc57187e70aaa007419b882b10ee1d647c38b4e80bb000439a82d1154a034c06880cb06c2175c3ad896513b227ec5b08049126a0f34b6f8237064a09da025c0010c2215243b0873514c60b4455288d706860d141a3835906b60d5c02e87970f3e2b8c03f88450cda13ac3d6896f141628cc4b189f9025e1384025807b15460eec508868b11ca2f644e1407b80020b244018ae307fe0dfc1d182d1093612142aa801d066e205c1e6939309822b6c2e081cf00f62a82097c0031ba501ee43b849b06fe01ec4cc812f01ee2cfc8c485f90d5d01ee0018845151e2b5468d825d25625b0c14f807b090624ba03fc0010ec21e7c571873505a2) (ReplayFast.packedGroup 6 0x3d2c5a880f7142213943408e2b0086154a2f9c33707ae046c9fd8113074212ec36f85ed824650722f3d0cf0805178636888170e9a227400888f11e19048644883370f9e3c1446481211f69175636882c48047502c19a8443004516ee0038a690c3a283c39a83370aaa29cc78d817510ee2a7c24280e88b7319f497e861102ae579c01a8fed03c62b6c0278bbd2aa516de47082d4813f29d476387590eae183410384e516521eb41f940038006027a2b1c0030ac516ce0018dc48607000c181420b8006082a0cac003032906c600181b0804f000c013409580060252202c0030809000600085e68b63000c60844a9800612a228fc0030a3d047e000811e80f3000c03c45a5800216920ecc00103b10b3e00182ce8153000c05445ad80021ada058c003016102f600180bc8b53000c4144175800605d229dc0030a7515ee00194148ac3000c2b0456d80062a02093c003024d07d600081f48ad7000c8a844cb8006132a2afc0012d2507fe00081fe8abb00043eb455980064cf20ddc003037515460018b8489f7000c27d454f800643421d2c0030749152e0008af08a8f000c837453980065a32299c003274d14b600192de83e7000c0f9452b80021c4a292c0032739145600094e28a270004ad2451180065852278c001272513be000902689d3000491144db8002373207ac00301e90976001825c89a30004bbf44c580022e8a25cc00116791296000974a8947000c9a4449f8002360a0dcc0030371124e001856c891f000c59b448b80063a42241c0012aa911c600089aa88df000c58d446b80024e1a234c0012b1d119600095d688bb0004a5c44598002581a22bc00328bd111e0018b30887f00045ce442b80064a4a213c00315e9105600192148823000c8f4440d8006484a204c0012495101e00190ae8807000c4ba43f5800626b21f9c00313050fc600188d887d7000c4bf43d58006285a1e8c00315050f360008b1e878f000c34f43c580061a721d8c00119210eb6001892e873b000460942d180020b421ccc00117f50e3e0008bc486db000462f436b800232521b4c00119150d860008c4e86bf0004636435b800211a21acc00308110d5e000846a8677000443943318002320a191c003101d0c4e001880c85e7000c48c42ef80022f82175c001185103f64228874800f000400380fc85d31554a248186858b020c1628459050d0b6e0009068858b020c46682c38db2213c3ff42a98106107407688f10e22167435c42438e221ae20c5c6bb006903a646383af0c1e3db2056c6691f6a1b9c0f18445036a1cb2053c611003a28a407440079262001a025c6cb0aca50e200fc001002a19f4308801d0aaa008407486450bee492c5bd8546800f0004056804b002a2fec64589ab161e007c053866903ee313c0038a7f150e33fc6e089f71572532c5e288e50d963c0c609842508da0d047d5836501ee030ca3340078002005402580a705aa322c3cd8007111a2d3c1209068800f000400a80a703ee313c0258c8b0f361cd489187f7126e2fec13182a913fe062c56a89f1156a090ca658b4f178a001c47286cb0aca3c0c6098425287211b47d58c29035e3d42154c001000619a439a8b1f13de2acca658bc511ca1b2c2b28f0318261094a1c846d06823eac614838b01ee08fca3380c306ca27844fe82a912fd062e0008003002a029c0fb8c4f0096322c3cd873522461fdc49b8bfb163e37044ff818b048627dc55e94cb178a2394365856518261094a1c834106c630a450b8207055325cc7a8418b8f36098c5a7818b000d090e0008dc1002a029c0fb8c4f0096322c3cd8735224619a43fb893717f6098c49482c31b96001c4728c13068247ec7d58bc501ee1b2c4f69466800f000c4a982a91376001c837834104850b0e000877911ca537c60942a98002000c6e08dbb0e6a1e6c58f88ad12a62a643d68a17284e2ca410388491a51029e000804b19161cd43cd8b1f002a31b4154973f15722ac467f8cbf1a2246ccb798dcb1eea249c49482330da2197c32c80f711ae187c5a88c13001e1d3408d401f8002012c64592ed000232440259555161e26ac645879b17f602b400a856b05520b54053801f15aa2ad4b9f40a780025cf4834401f8f36062c28c86690586007c4f78ab3014d0b0e000879b058e313c308855501d220ac270942316d62f0a053c0010c9e1e6c5a78735163e22b44a98a230586313ca65851d178a239436585651e06304c212943908da3dfc1628c291652029c1ee42c3800615242aa82c30a5620ac5388587154d0b5633486d10e0a402c97e88e50b75007e0008a8d0c9e2d3c0c5801f17860b1c4158555189d062e00180010dfa24bc2409068803f00040018dbb1a7e370439a8b1f115a254c4aa8a230586313c28e87ad142e2ca400f8b931d2620cc0c585d6858715242aa8a671dcd0aa600085190096322c39a879b002a5a4c33e86110aaa03a441584e10eae341cb9f41f7827251242aa41878cfa0074af38ada81f31fc406bcadb1182230c304807e815b24c4000804b285200545fd8c8b1f4626ac5878939126e035c0c380ad01f2117209ec13928161b8c428833503ee113ca0d8ada81f300045f08c8b163e36ec6e08ef1223216dc09e40ad8002322c22e800118da322c49b8187185224e45f08b1f0c4e36ec6e08ef1223216dc50488d70682)) (q (ReplayFast.packedGroup 6 0xcc0ba805300b62cd45dc86c30d8a01c4164854280bb001c1688a35016e27bc76c8a11002a01741284023800e11c4021849b146a283c1688761004601dc5508b8d013e2b8c10696a914e229ec6ae8d2f1a3234444f58f2329922f0c69a8a9f11ca29a437b861d00fa0eb204fc00700462e345508077141e1d8439a8471008628d400a8337013e29a437b861d014e0ffc07d8a9f090a0f5c78d84bb14e608bca1c40a7800e29a430e86f7171a2a8403b8a0f0ec21cd451a8aa5068608dc1d281b10d76277c1f0409f800e008c5c68aa100ee283c3b0873508e2010c51a82d1154a005433480a707fe012c50888e5153e0d040bd86bb28161b9c164818714e6027c5478ac91786097418982f30b0610f42a189cb243e340c24087fa813f27947d4809e830f0cdc30885550fce2e9465d846d11e2340c38582332b260a4a0bdc0150cd2389447880150cd2001c51a88e5153e0d0419b8aa1141e0b440bd80650346061c65d8aaf0675068e3078516830f19a4025817b00ca1ccc13485df08360cdc21284b302260804795935282f73894396872903c6077430795010021055e3f9807082ab19a419b801d0aaa1f9cb5a868700ca23c418b841b123650e207dc3410e6a179c29981b10806083c103848105fe2a445e140a7802a19a40038a0f0e6a28d416880b7086629fc56980fb014e01e427086bb1fb6252c17940fb800e0b4451a80b714fe3a8c56989ef0686193c5078735154a29cc163851d11ca2a7c23c80fb1efe3d9c28f86fd034501e6b5a86f31ece3172011c007141e1d8439a847100860b444998a35002a01e4571815514d218740ba83ff030e2a7c242817b02ae3eec011417b85a21cd45718a690c3a05d41ff80530a1605ea0c3c73507ce244c2a7417b94d229cc291861d0dee083439a82d1154a28440228f1b164e0f4455487bd111629c4512834525aa447c763817a82af19f430881572bce00d497e81e3009e1a4c2fa8fb51e6216e20bac343167627ac1f841558cd205541ff80ad027a1fc406b81dd0e1a1224011872c82ab2b8c50787610e6a0b4421983b918b901e6003876108e2010c1688015066e01e453486f702aa16ec7da86e703c611140c384c307ae05d437c41558086001c534861d0dee1fdc5078735146a0b44552801507fe0d0c05b8433074a0fac1f98a7f13be29c456189e114025bcc69a820f040e055435d940b05e60f1c1e28851108605640ae8b39099e15542d885431c2626945394155800e0b4451a83ff016e29445348043002a061c0498a7280f311c419b80150cd201e4056814911e203a456d93df00464a8a0a4c08f11260eba03cc007002a11c40fb8a73066e1d840218a35141e0b4455283ff0866239454f80fb142215941f797071e0605240ec95490bc601e207dc0b713de3c84120873514fe448c1a191fb01f6255431184e507d610344f08fa901f9052600383ff05a228d405b89ef153e412c07b8433002a07dc33483370ec2283c0f2856507de402c781895903b21c2c7da80788087001c51a8a0f05a22a9400a86d1008601dc5508b8702aa29a4126814d15c600cc10696a914e6014c5388a7b197e34444f58d3507fe205c4718a9f0682153c1b3861f0c42030c0a48a1102060bb411a41498d0207942b2814903de19120a6c00702aa29a400a86d1146a0cdc3e788e3029a2a7c12883ff102e4d1c7118fad11920cec30482e311e24a44008425186821f3c19b82d1016e11e44f7838b071a33ac11980f71422231434085652e0e394ca33424d800e05545348043154201dc00a86d1146a283c1688761171a0934571820d1de229c453d8d2f1a3227ac2ee8ea31e46097469a8a730a322a7c14e83ff02ae4bf41a9850704a109360218007171a1d840aa8a69154200543688a35141e2a9411b83ff009628441248a9f0682040c126861f003e29cc2ee8fe3150e24ac37f89f716a1007e0aa80150da2055c97e8555003e078c3838507050a01c2126c0070ec229a45c38077141e10340dc84e1003e29ca124c01500961b4440b833702aa12141eb84bb04922cfc2f681128493205c1268249002212542cc80f2846f0cdc003876114d22a8451a8a0f05a2005405b89ef14fe177474b8a73046619f401a87e70d0e28442f98ed9153d05562db8014808700543688007146a283c16885b70baa1d3453483ff016e270452880430ec204445398155046e2b8c1068b3b13ce33b43ac909325a6234c39d84e105ea29cc5348a11008a4a6c5b9827904fa1ef417b8054846f224400382d1146a02dc4f780150f9e238c5a98a9f1db208da0aac891141e0b44415825310462b8c14e8b3b13c227f44e693ae8087001c1688a3507fe02dc53f8a5108660d0c5348a0f002a1cd40aa8ac715c6061c0218a7310a2148ca5e8781124e08cc2f98a9f1e9608de34d8a1082ab001c507873505a228d41ff80b714fe29a4b7989c1068624cc24d8aa5002a189c415884300862b8c1068b3b099a279c4f08ced13fa0fac88c861f0c420c940aa8a19129213d411b867682ab0b4451a83ff08662aac4aa815508dd0c9659d89e113fa08344218845016e270407e897b0a8627649d78b4d064a4752021c007141e1cd41688a35016e29fc53496f314a2289c4f78343154a005419b818714e6148ca5e878110ee24a44938233118e17f42f98a9f2096) (q (ReplayFast.packedGroup 6 0x43e06e800702f60b445528a350ec2298c1ff8343016e294453f8ad300b2062c539810f14d21854291929b03d605f455080b5171a1cf46d881b107d60bf41508a4309b202042eb417d94c629a430a82d1146a02dc5288007031629cc3b085230cba03dc92286f3253629fc4f7899708660d0c495892702fa28443488a4b0d761cb40e781dd08ce1c64090417d94c629cc30a8aa502fa2a7c6728b5115c61cfc27187db1e06128c09081c30c0905f60f2852305a20f640988ae323ba1eac061878321a608cc0bb811b074104c63ed83370dbe0482087c2d1146a0ffc05b8ad314fe27bc219834314c61d84003864f021e2a8405a8b8d0e7a06b41d68131142203441b289e713c22a444fe8323062615442ed41318e0a079433a88e50e5a2a7c4018ce51e4221fc19a8ae304660fbc8a0410f94c61c143278007146a0ffc0c58a7305a202dc53f89ef132e10cc1a18761154a1d1c45387f7109606b40d18a1101a20d944f089e913ca27f46b78ac908de4ebc0a9829d0d66208c35d880310ee482431c82f30592234c30c84ed16fa211c0be8a95026e04c44c684930a9a3dfc08741a3800e212c3b088e503462a7a0d6c47918b9068e6728ae30fb64ca41f781d883170b4421983430ec205540c78a69154202d430a873d091e0f7456480d105e6062c508417b81ba05ec0d18931079a0e641b4836d06c20d7c28982eb0abe1e9c4768ab315722ac46b18dc113fe40b470b8d112306429c39f8741248a24ac0d6842f0d9a10e40ff41ada14e0d0c1e68a7711360b2c1ac41a382f6037402c800712620f341cc836906da144c1758343031e120c1d8873d12d6100c52189e115622a4485388ed0f520bbc2aa882b10da0c8c18986d7054200d424f85ab0d99063e3ec8611109604843a881dd0e120cd4401872e82f70164064800702aa05ec06e8931079a0da41b6836105d6120c1d8873d0f4e0d0c4768ab315722ac455d8dc1205a33fc6ae8db30c32186c3be91230466063c02982ef08d21144737847d071e0eb40d68466831f055438287db066e063c0f2867507de1cb48a08802831f01441c78295030f08046bb41558e0a5ad40aa86d710d905ee003884b02aa0374498836906c20bac3d388ed156232fc0bd82ef030b296c16d417b8fb605d642590592289055638296b50ea20cd440140dd81ba01620a6c36906c20d7c24187cb076104360b08c77239103763688007048e0b540ba810d07fe0b4451a876114e629a405b852313de289c53f8ad3029a2b8c3d58ea31542212c3a680dd10962b8c1238a730da2284489b84e10c961dc48988b2105c21aca0a6c6d1029a055454f8aa11ece3b64379900b14210436003817505aa1b4412388a712620f341cc836906c20d7c175855f0f4e23b45598ab91562370470b8cff197e3a8c1d8815505de014c52d9089073a04341c78045164e3a5489b85570dfe16bc25085fe82eb1b441628141048e014c16a88e702ea1b4440b8011065e0474086848510da05ec307850d04d2587c325417ba87201c415683de82eb1b443048707160a1abc436858f072d0376340900b2bf6191c38495ef01b9050619b88ab287231d443681e3100205020aac7db11561b4409081b317dd053619b87db11561b4412383d7024a07940f186b4824b200408d84c08243212c06b40cd90622c8484e40c58106031422294390636165c44a8242818b031403c832f0e21031604180792a221c3c388826111e2225418f40a781060a04411882106361e8c15d859d088a07c203cc0830d7216742f440238046239a02ec6dd00e100b63378b5b2ee9008e3ed884b228a3cec630850d17de059c92a401f95860bca003c023000e28d45078015003e016401088e3153e0d0401683ff0242012c4708b87029a28440c78a68805b001c4718a9f00ba20ba010cae300661edc539401f80461e5c0038a35141e0b4455280150ec21cd43ce879f14e62b8c02c801d0aaa008443b882b142201e454f8341014e0ffc1748aa1003e23cc09286bb28160b24016843d018a29a437b861d0af60fcc240847f14be11dc1e240c5a8160b8c2f18cbb11e21fa49028420805b0bcc0168ac91596031406689e515220d8c49e8d1a824b0cdc308867d02aa1ca43438692814f28d41a085551056007443b82d1016e10cc23c89ef15a60eb467586f314d24bf416a81f70d762a2c55040798aaa20ac00e8877066e001c5078735146a0b4400a83d700b61b7c1ff8adb068602dc2198aa115a601e435d86d10f1a2a2c23683ac80f3001c1688a35002a016c1ff80b715a600741eb83370dbe2b6c550867d00f21a1c04fd1890be5016e2aa833707ae121411784f08047008c02c4043851a236a011c007146a283c00a849b08e2010c01188e114d2187402d83ff013e2a7c0538ae30066014c09281e50aca03eca1c806b066a0a3c25f941b11e24d1c30483af119220ac7da8b87059d0496539820d068229a430e86f7154a28440228103061a1ef40a191d921f6120459a818481f7502c0f28565287201c45dc94d30451029e1a083ff0c3a283c16882530242012c5508b87142215ec2f3840312521204107820715220c8c17f85851a35027e471802280fb12140f2856507b2049202dc00711c229a430e86f7146a283c1688aa5002a02dc4f788e3153e3b648258a1101ee041c2b2805d15c6) (ReplayFast.packedGroup 6 0x1a63388611245a1ca40f1806510da0cbc3a8404d800e029c02682d100d206cc16f4069809a28d41688007014e0ffc1a1843302d6069c0348a7301ba1aec3688a6311c229a486986150196034c02c82d107fe10cc1a18aa5018a02d455082f315922b0c523840707e627f404087a481bb029c02682d1146a0ffc05b89ef01ba076450840dd809a001c0538a3502d601a402c80070f8623840ed80dd0e120b4451a83ff016e27bc4718b25153e183c7908233021e22bc35986af02ca070cac192c300e1043e3e1853d0f2901a616883ff08660d0c47094a114d2298c03486bb1496043a034d4a111c21c241688069126a2a8c0ee8b8282d7013451a83ff000e029c3e1816b02e21b5c4368e2300b105c6053804d02e228441688a35016e27bc0ecc8e114d23b645d84171809a029c1688a35016e29444f780070f86238406e8a6914c618544718a9f1e4208cc8748519236a118c32c416b85a20ffc05b89ef11c229a44718a9f1db2043e5088069821e0162026c007014e1f0c034804d02d61c240b881d9102e1ae436881f683b305c4384808d000e184440b86d30dae200c43686b903b2013c13b82890b4507663e1833304461f7c706876c82d701343e1934703b205ac36886d7100621b40fd9309002105ae0ec8051268e06cc3e181e1002207bc47183fb03e203340ff816b04be03b20f8c24f2ef907863e186090e0e07c4359918502d63f320ecd3470f8618440fc8611268e1f0c0f0804f05125b8c06682b700e205ac32681d90d650786a50934703c2004444c933f109621b442f876e83c35094383859904960c3a026c1b30f860374026870902e2078440b86b903ef1b5c4ae41e183b605c4384808d0f8618443458b4703c21cac43686d31006488424881f70fbe168c35c404d81ba1f0c9a3804d03f600440f786d7100621b498441efa68e1f0c00888e303de06cc47081ff02d619348da87951e9e07f421141ff8f8621b4461823106520c2c1ab841a83f71f0c304870703e207e615b880283ef0b9c13a41f18d661abc0b5895c83df4d1c47087c303de0044127889921d221b48da86d70c9907be3e186090e0e07bc639880283df1f0c12286b302d621b2026d34701ba06cc3e186110d162d1c02696e3056e0334401807103c219340ecc7070b45013634586110f86238c01d804d0a6e15fc008824f11320cb43b38b80836706b4014c489005106b63e193470366078c0d641b38f864d1c0c381ad90da2304461860f26c1061e36b8445028320040fd40e3915650e436540698192029c034805881bb4614368868102c2191c84b91c901ce0872034c007093603144708931079a0d7c17583b101ba0db4289806906c205041c7818705de238c1ce846501c63e6c24f8459086210bc27686cc830f03441a18edf0f7e2acc5588abb1a3a37042888d111b663e848938b7309cd0506498800711c20d7c06282eb01ba0db403483610a260d0c1d883cd026e0bbc7698ab31562358c6e08511205a32fc68890a721121d1494d81410d9a13b44718635073a032c8258f211292042411c895482833b3c66084ed0ca904de1b082eb0686001c06283b106be0f343e1874704c6238c365839d08ca10947a6813713de2944139904b253608cc08488c5040229dc4f089fd12d61d0c3a28474826f0d0c6e089ff0a22158453b835912a20b2c87140698c22043c1c788e3073a1194034410f8c225af401a87090dae200c9a387a081bb0d7c00387c3230a5284368836101ba0e3c0878edf05de238c5f7839d03c63b6440089f513aa04dc379870920064d1c008851919a104de368918517de078c40083370f86097c35986af097e059426e8f4e821f001c06e838f06be2ac465f8ed9008d037636894a10f86079480581612bf647244008709212e14fc0fc90e8818b1f0c418884b15823a2c84b40a780b203740628a630ec228d40878007014e2a8405a8b8d02821cf4571818714d2185409b8a7300a6148c53787ab1e3229fc54281b90de62a344ea834104ba197454f829d01ee5aac0cf844328721a44401860f0e5104de5318ae3030e29a430a80a715421cf405a82d10e8e152430887d90316284402780d1035a265c4f78a5114fe06cc54f81d90af2146432c86f3026e3a8a0ecc50909fe50e492a96ab02d63e040794137890a062c3ec878504da04dc0e796e3170650e47dd863a83670d0422541ad8c2a1cf46b18a8d1fb236847428313068a0d1c2da81a389922d220c3c0a7016a2a84531870502aa05ec5398a110f56061c53f8f2318b9061e068873d1ac63704546825d06260a742c086af0d761b5c401863310da1f4446b8186818b03240628058828b18444de40c5818a24c41b440c5800e043c05380c5028a24c41b0814d1ab636fa0cfc48503ca0f64a4e94c3028e12f412d819f174d051606e810f000e029c0a08145018a1d1c2a4818b12620e3c1af851305de120c1d880d10f521cf40ff88ed15662ae46b18dc107aa33fc22c9127068e0e242da8b4883175af40f280350e0e1c24401828f0021029e425871b11e2029c56d88170da6180c40140c5821e001c0aa80c502f60504498838f05de0d84a6587a902fb2ae467f88e508d1050645587db028250e436b886d0c7505ee38281e52cfa19d4396860f0c12200ca1c88f123d50316382884b0106031492a86d30d65))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce0ea80b30f5a26a205cc7db066e04841d88a391d2e0d04119839d07ae0a62047c8e501c619ec234808f01e9029e1b483610f4e193c0fa80a70e3e032c05c940b066a034c1c7817d299503d656d801111e20cbc08e886d01d1037626184bf090a0ff2069c1e52e0a59cc25f801100ca46fa065c6690e3e3894323801111e20cbc09f84bb11ca0ff205cc669109606d409080dd15b64a2439488bf075d029e334871f0fb6012c0168e250c8e23c4b38408d8006100402680070c221f641238931079a0da41b6806906be1bdc046884b0242155446e81a705de21dc3d488ed15662ae45588d6319fe45d48b683890a32009c4e986bb09c200d422c408d800e01a41af86f7048e0db430b8369079a120c1d8808d05de1ea4a2188ed19522ae455885290a4e33fc6ae8d1114ae1e3c1d6408d915615540718337287221b40f184c3097e0f5c236845c80d300ec3ec8069011a029c02780a1013a50e42589274814f01a433882470fb218442be8d590a6a16b4008832f02390276b5e81e52ce60192046c0690ce2091c4558337003a16b40f195610239000e02c809d07fe0b4451a80b714a21d84001804d000e0234539810d03ba0b4405b89ef06861d8438680a702ba19d4b3e8119030a1cb4307833712b216b2053c70d03ba1d8433488e507921cb454f86e7209e2fbc571408d83ba0ffc1688a35016e27bc21983430ec2023400382470076298c53486bf1496284401a96bd028a047c0e481cb15c6413c54f83d923ba12f40d0835a813b016404e80c880770774308803a813b000c0ee849b034e023402680070e8e032c1a1809d12620f341b4836d0c2e029c1b087a7021e36fc215835f15661d0439e870d1ac60ec4214884b01660e3c33a81190e5a199c08f87490f221502059cdbf157636cc5598dc101a200ac6bb836509da0b5c2eb8673134e26d40ea84670425029e04e893106da185c1b483cd03ba18443ec803b06be1bdc05386bb0172212c2aa88dd05de21dc3d484132db634741ce80c3071e045c1ec91dc814f0d0c053842f08620774308803b06be0da407a836d079a00d4916872f01a60e3c0e587f7109603443a782ef0f525b6c47686bd15662ac42a18dc1142a34445179127163a1bd42c540a783ba184401d835f0fb20db41b483cd014e1aec05c90d31496212c061838f0aaa237434596bd05de21dc0e4841302960f641ce40a783ba184401d835f0fb20db401a80d3071e212c99b9232813b07740468627048e24c41b48361021e0d7c0fa870d07922394396839d0dce502c436833517de0bbc04e8ec5084a0ec471786670e9215043d893c8813b0d84087835f00a60bbc04e8a5b071e27dc55e94ca80771c3433887308007000c1ff8059000e013451a80a714e60b4405b8a5113de10cc1a187610166298c35f817914d205740c287db007506165718053209e39bc54f415d94c60b449058a108167001c0268a35014e29cc16880b714a21d84059810d812629a2059c007009a28d40538a7305a202dc5698a7f08660d0c3b0864f01661aec01687970fb62b8c06e8aa100ee2e3439e94c9058e3a8c54582f30a3a0eb4564847d07e6189422d40dd8dce21b4a058adb23ce1824b018010816719a4168843306861d84929864321e23894061850d0b420d9406e89e713c227945508077171a2a44564873d12d60c4c34a82f2814f0b4421983430ec21f641238a630d7e016401dc121154201dc5c680ab0e7a2a2a001c04d000e029c35d803b12620e641b482eb06c20d0c3d38059021e0d7c001836d0c2e36fc2158ab30e7e1d0439e8d631b820ec4318863310962b6c2768a97087242241774003800e0134053803b12620e6402c940b066a1b9c43682eb06860d841b483cd005a1f6c02982ef021a10940ae838f29962ac465f8a5b073a02cc2418003076102ce19a8adb089e479c05984be82bb079473784bf073a1264ad58765081d04363ed82ef0c4e0bac04e838f29962ac465f8184813b0d0c1e6812b1cde0e7452d89ef1b8227fc2a38a7706ca3d44101815d0ba64732016c66928160cd4373886d0242232c4618f8511f600b43929189063a014447284c12dba0a541fe402da81600b47b98c6111963e1404e87171bda199a01dc0a70d76013400386110fb2091c01d8931073202e4090805881730bac1a1835f0dee0db41b480d307621a2c39e819c8077001c05386bb009a24c41cc82eb00b2091c1b6861706860da43ec861102420ec439e8a3912d629fc521803b0f52128c31982ef09c203443f0838e80770ec41b48d1d1d460e3c28c80b9007611a2053c04d014e04340b8c93102d70da41af8361021f1e9c6a78092821b0164064849b014e01340038931079a0da4175836106861e9c086836d0c2e36fc2158ab315622aec39e8d631b8232fc6d983b1085204843ed805305de296c1ce8e6f071e0344015804517be13b41d586f0821b0da41b087a706860f3433492530c8643c471280c30a1a168400880dd065e120c1d8810d00a20e3ca658ab31572000c6e08cff05de0d9c74b87db2eed04361b488e5021a0e7476282ee81bb0044425960e814f01640538007048e1f640268121006a0324069c41701960d0c49883cd06d20d7c1c7836d09060ec437b80d10e7a115c1ee83f30a6614a4218842f14be0a2c4bd40cb92620baa053c00700b2) (ReplayFast.packedGroup 6 0x362c50a856107aa0bcc14583c5087a10ec32a83710fd5025e20b80070f861dcc3a38931079a0e641af836d073a0bbc1d883410dee025c1b087bf1da610ac5598ab915621d0c3a28d631b82285465f8d1108520a2c55685672536117c32a894912aa0c1c11c847f1ef20a7c18440978dee0d042a486110d1600d435d819d01321d0c3a280a9001229445118f7509a614642ec89d314be13849e1408d809600ac013804d011a025c02c408d816602341684097800e000c062804b009a009c01587c3012e3ccc20b80b901960b445528a3514e62b8c1ff8a6314d22a7c550843308f21afc37b89771e9a07ac52389e5080e020445d40cb882e24c41e6839905d60d841af836d05de0e741d881951da502e679984170c225af434580350de61aec05c82d1154a28d41ff8a63153e02d45508433016e11e4179897715a615bc5618407075a1d144fe8a13041502e6799841712620f341cc82eb06be0db41778465073a0ec41818099033a27bc5288ad30e861d147908aad0b660dba04bc00300960134013802b000e3c0c23686cb084a0ea413180c51e66105c3b9809705a22a9451a8a7307fe298c5348a9f0ed62a8405b86bf1e9a27bc5288ad30ade3c848ae83ad0e8a0c142164097800e0ea4498836d026e0e62046c3ff146a28449058a62805700ac02c404b91c6000a015c003000e461401581dd011a238c02584d7091250e4356404b800e013400180270056238c046804b0172001c0268003004e00ac04688e30165012e0038003004e00ac471808d2942012c7998027014a0132046d1850d020234365966917dd023634094a10f86014c0b0809718c23dcc3ee402b800e000c8c28027009a00ac04680cb287231ac43686e703c659cc06e8011117a2c1437985f505ba238c0fe841b08da00b451a8a1114d22a7c30e8341061900b6016893107320d041ce40cb811a001c0018027009a00ac47180b301732b8c50883ff14d2261c54f40b39e660296498808f88ca00b2046c00700065284013804d00564d1c8c287c311c60cdc5f788c90dce078c30480110d260474127872d1e6643a41cf864b250a11b4016804b946a0ffc5348251153d00b6498835f071e47041ce402ba68e1f0c04b81612659009e470800380060162011c821142616041e2400380561d8451a8aa505a2000c200804d000e00b453486f70c3a008c53186bf000a29cc2919245156e3b945288a5501a2138c50a8cff14220f14071858115c61eac73e81f31542009c42581a70d5100161688a630d7e29a437b8a350fb2001450880d11d0a0384521884b0242284c2aa81dd0822054c04640058fb21844534861d0ec228d401a96bd03ca038c0028489038a02345508077171a23cc39e88c10bc6012a046c4890fb2212c14089430eda142427f8656800b5af401a868b0fb21844534861d0dee1d840908693154201dc5c686a10bea1cf443685e30aea065c270800515a60eb4236804b8f1a107c1ec829d153e0d040d8400585a2298c35f8d631b16001431b835d05e5008e026802b005a29a430e86f70ec2000c00388a7048e29cc291804b1422024c5288a55142a271470b8cff0046069c26b848915c61eac0228e7d226e023455084e10566212c3b886a510265a2a011c24714e61d84534804b0126295470b8a110a4618740118ae30f5607b473e9137153e2a842708485109603d43b888a92d15012e123804b011e014c059402d80561d8451a82d10006013400388a700d229cc0168a630d7e02e450880d12172290c5248a4d1a5e284c4e28e17133a03844259289014a01940d381dd09ae1224065872f15c6047c3d58045026603dc0e6815302c61044a2c80710df61604aff808d263a146426f816c81c30b4485c8a431a32185c3b08aa5154201dc5c6873d025e0fac189843b087a0d1413340a59426185c55282d11096048407a8adb0fb617440218191025a208457184451bb616042cd8467153e516405281a90682111a05cc1e901c20014550884b251219ec24480b881c329fc4f7806914e607a447280e3153e2b8c67287ab1e4611b455080b910964a2433d402d800e0134001806900561d8451a8aa505a219a4053871f01c22a8403b8b8d01f61aec373940b005a21b419a810d14fe21fc62e410d85921cf46c58dc1151a0bcc12e8313087a0a742c1858705e218343d682010eca414c1b340fb8cd21c7c0538e250c860044478850d065e04740ab402b80560162070c66910962b6c40f8c9f136651e448780e081a7131c6d8408d94d6011411d82fb0f0500ae064804d011a00ac0b840b383ba01f42b2872101f5008e4558023066e50e406986e703c64df405940d3915621b40388223070d02ce19b87db115600445f786091f3e2c12047c68100fa012c0f2856500a650e407d967310c20cd434280108057023424d8003009a001c3a3808f034e135c24480a7017224c41c783cd06d20d84177836d299603443d3861715662aec68e802b1b8236cc36084e3224e02cc23340cb8912077430793df287204b425e925507f902e638681dd0cea0464b3e872d039a183c0cb85ac814f1c340ee866907921cb486d941a811f023424d8003009a001c3a38931079a0da41b087a7014e0db430b8dbf15662ae455d8d631b8233fc6d98429011e01441c780d10056138c05c82ef08ce011489386f10356)) (q (ReplayFast.packedGroup 6 0x32a01fc0d7012221b406e80030a1a14143b2803e81bb000c36887710c9609bc042860f0b261d8a06bc0030da2078c22a80eb034a192c56787e28123024400140d180060f3c03681e30dae4f74400811a8197000c2f280c9009e032c3ec80af10da0a5c3a888dd0da6142419784970b9e17bc45240cd800602bc1e790050da221b414b850d221a173c309864a816b000c05a82968197000c1e787d9262e215c8a296e300e213fca2b82b88193000c1e787d918f102fe00180bd00e2089c7eb850f263e560205ec7d90076048205cc6b30b3e05a205bc003043e2b3cac894ad0d6502d603792510b2e5012059c06b2bbd028e001806f0b2e583ca0287110036443472786ae81330dd40014065800619a4a42947900de0a5c229822710da0cd49e482f123165604155826f00ca190471293cd0e5900fe0429580800f0164001803f12620da4175833106be1cd43cd8099073a24dc1b5809f071e206401b8513000e0d8204fd2611db10266001893106620da43cd8735007e0d7c17583cd079e02641b6851311da2acc55c8ab11ac6285454683d519fe3574688856b06a25bcc23880af013e00244a68949146e2aac05186f710720eb4446888112a6162c0ad86a48147000c1b4835f0e6a5bcc1e689491556002451b894d0a2602cc09480a3012e11aa059c48307621364151848a81471cd4b7983cd006a0e3c5b98953111a5b7c70983ad05de0254379855507622c147da409f8a4e0e24493914c8133000c498833106d21e6c39a803f06be0bac2388819071e23b455c8ab119fe3444b79809902d618747ba92cf0cfa15ac2938a6d0bd65b7c177409980060f3c80286d100c2053433e8209011a191c037951c812f1bcc592408d800619f4172407d8cfa17aa030c0030da21d3408d83cf200a3ed49ee80030db2165c60596fc807f00fc472805908e224c41b482eb06620db41ce873506925cfc5598061003e0e741a4833106d21cd41b683cd15662ac46dd83d5197e3c8452d823f05de2bfc4d7807d06c2134473f82d927a501f600183e30e0a5ad42aa81931005018630b83d480b7081496485c325c50136001870503ca0f9433a81290e59012e00180af079e1b7c024c82b171e02fa01fc03f12620da4175833105de23941ce8e8114b500fe0018669290a00b4472805908e20f8c40c83370056552408983191b8e019401d833f093900b60018221042e502c344402b80060cdc40c83e30cd25c844518dfb0c1e1b8c48d883d03ba389446391890225009e02c82d508e1007e1aa800280330ac420f4003800611c200ac005056a200a002c8170e9a0042001c0030032238c0018019074600fc51a800514220efc1dd8ae315460cdc00a813111561f6c20c886d09e2078c08d90490985005601f8a350006001450883bb15460efc571802714d21d841688019141e1cd400f8a730f3a005455085dd1cfa29fc12480b71741005650780030746006419b86df14d228d41688adb002a02dc1ff8485005a213c07440158a461e7400a80030032294453f80931b961b44119874d0be5007e00a8a35000628441dd8aa3077e2b8c19b8a69154a0b4400c83a305d200742aa867d0fce016c5508ba1068610cc00f86870d761b443c6861d0dee11b42b7401f80060e8c00c83370dbe027a002c059004e00fc5348761146a0b4400180190746229c01581e50146530c024800514e6014c00f8a63009a362c05b83ff090a067c1c984bd022e012c212801100ee05dc179404d8c2a1eac2918a2714a229fc8a6929b0e02249c3c1823b04d613e2025c003074600640f294c3005612140cf84bd022e11140088adb0085007e0f294c30d02159433f81510022039c304956110da554a002c00300320e8c0248027007e29a43b08a3505a2091c01a8a630d76185400283ff0866012c55080770e7a25ac00f404b8fb21a2c01a824703ca04840c78117023e052cb7196fa800b0124123803f004e00140c5404983ca00ac013803f14d228d4168800300320e8c00a8a0f0d0201f41ff80b714fe2b4c0248a7300a61fc42ee867f02a2035c0738fb4809306dcb5e81d308da1bcc5c683ac807f032400183c307820ef40158931071d00b6242818280570cdc00180191e061b2c0f2811b209218243ed80150d02558439985e3118d009e2268002800f1e9c05e400380b2012c0158027009a001c3a38003005a0b4451a8a1114c629a498a8a9e805b00b4498892b07320d7c1b6838f073a0d0408180d116225864aa686bd14a227546b18dc1157611642a585a5099609c42a6896880070234200804b009a009c015841700061dcc003874701c6033404b82d1154a28d45318a69153e02d45718aa106821afc37b804903d6026401f89ef14a22b4c967929b22ba042403087450dc20c1c23f83ac80c31afc1f984a314be2b2427683c705e6057c21d88de807f1afc6c58561007e10ec179404985a20d0453486f70d7e2a94095849b114e29ccb5e80b3138227bc5288ad300921d0c3a28061075a0e342d988890dc101863a2874314d21bdc168846d1252120423f80610ba2161434983c5038a29844ef8a91159a2044179829d1dc5018637087e512a5012616886bf154a0fcc1fa8a5f159235bc14583c505e6161c21e843b0ce6018430689dd151228744b387c109ee012431b87af231d02ce35f83411ac6) (q (ReplayFast.packedGroup 6 0xbbc1e5838e80730164001801f000e0e8c49883cd06d20bac01c838f07960edc177839d0bca0cc43cd873500e60d84044836d0a2a23941af85130abe023404986f714a23a6c22b84a91b761af41a7822c811b000c289835f06da0cdc36f80af071e0d841b485e506621cd43cd83cd01a202c41d88483029a02349ae81b914fe20d43798351069e358c59286bb131102c656d8e4a8113000c19b86df015e2394044835f012a39f41d88adb109e231a04ac00301121b8c2f588e5066e1b7c092871d012a4a343cc8010812b048c97093e5017623a43584073800624c41b4800700720e3c1e582ef0bca0cc439a879b076e0e7419b82eb079a0e8c36f8555003a20ac43b8adb0762102401e836d11ca0d7c289808d19521bdc293819300e2169c04a8a5114fe2b4c03992ce812b2a3451c825d0ad20d441a782a10a760662046c73500fa1bfc380806b14fe373c5a78233022608042f38d2906a20d3c5388d19012901ae6dd8cef00d501f639a8f190a52149c0358a5114fe2b4c32d8073969e3d641d6406b9b762a341ea875706260d441a780d8807b01f40014039800624c41758369000e0e8c01c83610f4e00f41ce83b506920bbc2f283310e6a206404f835f0a26157c1e88927037100f6001893106d2001c1d182eb00720d843d3881903ca02bc47280df06da530c1af85130abe024c73e86f714a229541d88dbb1ac6385c67f918303e6023417780b110a601ac14b806f01924514886803d057e23d445a80728193000c27085030c6a030c8ee947319ed00f6001910d007902c61b0836909a2099426d408d8006007c1b08369079a098c2f283310a2a1cd4254822c8073000c0958369079a00dc08a80c906fe0bbc19887351032079401c96bd006a037c1b6835f0a261bcc35d882d011a294453f86f501624b3cb6f80f712fa47740d780c3202e0f1a046c01f1ac628541ea8ecf08220d441a780d48037000c057867d0036502c371845327ba5424995811b043619048a980848037000c97e808d00363fb45de94572a3a4caa0a7c03503ca38a4a6186df2e0a00442f196508213000c40c945727ba16b408d80e52cf632bc1be4107800620641978335016a200c0a296ad164903d600180df01a20cbc19a80b5100601c45c1810d096a00442c781d70d6103c600186d10cfa023432186470a0e547206fc003015e0794a6180b50e5e1b4c4019457066a0e6a05ac70710f5029600194572e4237e4aa4831d2799023e068808e8057000c04f83370cd25214016802b022655246e381dd0792022204fc0030cea07947818d7f013e072c24c94570c1e523c8f7409f800616f46bf408f8006515cac680708117000c42580b508aa2c041bb808b01bd01063ec8f7a800f000c49882eb079a001c238805901e20d7c0478361020e053c0a883b105de1efc07a839d08ca0d2404f80a50dee20641b688ed03762ac43a287431aba32fc68885b3075a159c55683070081027e1a4836102a20bbc3df80530f8604bc1af83cd007e200c28988ed013e2acc558838f13fe14442b08cbf1a220514825929b084a042439141078006007c1af8361079a0cc43d988ed15662ac46b18cbf11c60e741a4809f20960e3c083881906da144c28a83d5198218d459a818d1cb5051e001881903ca0db40a380c30a55023e001893101e20d7c02c847105d6001c04781510cc6238c177838f0242261c1ce408f800624c4078847100b2001c019851306be0bac471839d08ca00dc1a4838f011e156408884ee82bf577c001415d8fde000a0abc00307ca1a041bc412d8f861da4ac187c30ed204bc188870903ba04b4aff807082a3000c3e194a8807f000c8c294570f8604bc03880eb159e00fa0a7c7c3025e2244418909d228a435474588e128ee1e5206ec6c501b9052e0448002828b000c1f2839b03ca0cbc19a8801097a00440e38709028e2c9407296a0827f224478240678006224409f8013109e3ed4428945701d61b743a6864b281a078c58a801b057e0c549d040138006004c41187a3195e56040758067010904fe0018891010e3c1209bcc43000504c600186b30d5e52b40b285970cc9004e03786d9002504beb918002825b200c384840a8243000c3e697232dc601c436b80030f9a5c8cb71807103c62384019810d10024d1c008832f094d04763e693471c463d94204832f066a01c400885cb0c0104360ee8709170503ee001801d0ff237e2019c0030066021c2aa40f591c6001a078c8e1000d03a600180c9006d037621b82f2800f0164238800312620bac1b480070bca0bbc3d480dd073a498452d40dd9262037400388e501ae05aa073c61d03d90376238800312620bac1b480070bca0bbc06e839d14b63b144fb83b1157a063c6df836081bb000c003893101c20da405780d701a223941b0829706be144c06e40e1819a0382071c00303ca0f9433a814e81c3019447340dd9b7e1b4c558934b1649022e001859f01e101ae001806d00d6078c22a816e807b000c05783cf164a173c2ca85f102361a4c045803d2de1035e00180af079e17943ec80c9009e035c03684550e2a4f7427f811b0a5e15e206bc0030bca032402787d9015e21b414b88dd0ea214241978579228a3ffa03fc003079e02bc802886d052e1434371910d0c96173c042858d0ee2046c1b984bd0976077403f40cb81a2) (ReplayFast.packedGroup 6 0x451403188210f2a3efc6558836808f1b642c986ae805b19a40ec8776804b001c0b0803710b2080a00ac0830176376c473400f819a239a006c00d00b100160028165002900362388931005a035401b8331001a003c177807311fe2ac46888047126200dc013838e801f003c10d400d926213bc1d88037001e0db419888e304360e7406482ef11da2acc55d8dbb084e36cc721802511c2358c01b838f06da0f341af85130ac226243668189019e0032016c47101aa001c0b08931006e0e3c0078331002a021402e82ef00e60e7401688fe81ab003c238805d12620da423880d50762120c0078331006e0324b9f8ab3157236ec67f8b4f08d208cc0918337022608042ae8d291056155206ac00712620cc439a8161001e0db401b838f079a005430b805d073a0324b9f8ab315722ac41ea842719fe32fc688834b05060d7c0da808505de5b7c11e8ce31b9624a428c839101ee03fc3338b650ce20d82042c22f02c2048c118405d800e05840ef84850441005e0f3814b0dc6088a007c47100b2005c0078931006e0e3c0f482ef11c60e7401983611dbe00b65588d11004f2384141835e802f08a401b8931071e003c470835f000e0cc40b081e911c60bbc039839d11fe040c55d8db30da200cc40b8361008a04d40e78140801f01640038161004e24c41b4800f066200dc1c7802d05de013c02e839d08d229fc5428cff1b76275455c82831dbe0d7c0fa836103b2082400b833509c213f42749423040220ac0b882f10562021202ec03706d200b4039804f11ca060c00d816a805b001c0b080370246074c0f78221033e0824242802d06c2032408781f4804f0164498800f0906001c1b48331006e0f34013835f00620bbc03981eb11fe0be41ce403182c21b4407681e7044203cc2cc88f0801f00dc498838f00ba003c47188e1073a03241af8d4f0505003e02c893106d201740038331006e0e3c007807303d60e74056835f00620a0a007c1c5001d0176003805d01f203541628161037601e436e86a702e5086e0038161006e1f3c10d8123066e10240df966300be074444b8fac80330a3400c821d01d63ed20c8c191065503b607680b50d65077e01b80071bb65aac0c194ad195e05b2085c1610246079c0a581df0db2088c085863f0b26173c26f855b0d5d03e600380d501f107a60038161014f021c10d4019851a026c64f88f1043a03ac021401783b2082405381612c6619242988535010a23c400b8018837707ac47340f98586020c0d78421083a32bc0dd8395013101761618083035e03b421085c7056a0172056c0ad01f104f60b081e909120af207cc0a7027a03e20f5c1612d5632bc0f54235a95a05a2118c185066e017c0f18fb5029108be24382bb040d003e4738007024607bc0b08037090a376c970800f04fe12ea0efc1d30439071600381c502c2048c0f3814b043a042c28083f711e2088206ac0d5000d000e0ef800282df05bc001422da21a000a031c063000504a609480028137026c001410b8216000a115c291000508a697a8002844f37fc0014225896e000a111c83f000508864518002843f1e4c001421d8456000a10dc7c70005085ea0b8002815f02bc001421387a6000a108c5eb0005083e40c800283cf079c001420d9fae000a105c2970005081e950800284074cac00141ff959e000a0fdc89f000507e638a800283ef179400141f38736000a0f8c663000507be157800283d7541c00141e994ba000a0f0c8570005076e6de8002810b021400140db81b6000a0ecd4850005075e40d8002810f021c00141d5a9fa000a0e9d59f0005045608a800283a3199400141938326000a0e6cfaf0005072e5808002838f5cb400141c5adee000a0e1d539000506ee1fc80028373515c00141b79e22000a0d7d319000506ae9ab8002834f46a4001419fa00a000a0cccf43000506566b28002831b360400141859bf2000a0c1c3cf000505f622a800281d703ac00140e581ca000a0bbccb50005007e00f821082e30dec001416d86fa000a0b4c37700050596224800282c31104001414d88a6000a0a3c21b000504ae10f8002824b0894001412387c6000a077c3e5000503a6b448002800b200c0024037806e0162002c0050005005604180ed002a1082002c0830009035600196f70106200c002c287000a165c0e8406f8e0a1aba01bc471000624c4003803707ca5b14220837701de036c28183e910be03a4789806f03ca0f4c25e967301aa122433d816a80df000c01b8007088203a41f296c506ee03bc06d850310be3c4c037817b11cd01be00180ef07ca11041bb96c500de036c281859309be2394b5582c10a89022605d88e6806f11c40018007006e048c49883d301a900de001800707ca11040918931066200dc0298361127e07941cd9673097a122433d835f0112041a01bc003000e0f4c01b41238006001c1f289b88177000c22082a88167000c0598296800f11c40038058811b000c0f293dd00e2507c07291dc80731f0c01c860f10be230201cc0030f861712003c039011a001c49880d4807302ec0468039000e0e8c06c89310191036600183370f9e045440c8f031afe515c3078fad24ea4d1c0e58b248183030400140d585de0ed41ce40c9873a0edc1c740bb91c200e2049c00304961a3a046c8e3007102265598ab11ac6344493e814680e7)))) (q (q (ReplayFast.packedGroup 6 0x3ed43c685e301ca046c0b685f1064d016e0c1890b0211015e003803115c6002400f8a630c2e0ffc3b08a0f0e6a239454f867908f208f41ea853913de0e8c1d993b9142203dc050805301c5012e70b805a8063001c012800d0012007c53186170d7e0ffc3b08a0f0e6a048c19b806114d21bdc74d803114e6012c36f801d10ee2b6c4168aa101562cb41a8834f14862b0c4a6805705e6037421a860c80c300340038a630c2e1afc50788e50cf200c4379803d003a1554b5a85cd014900f60038a630a4a29ca018c007001a009430b8a0f0e6a19e41f98a5f0d7e0ffc202841110ee222c446815902b600744aa8a7301fa1e7420a402b9cd629ca00fc00707fe00243b08a0f0e6a083c508801f14d2187437b802b15c6006c54f867908f20ecc2ac401b800e1d845078ae30f3e083c0278a690e6a060c057819f003629cc3f88f1b10ee262c5c6402b800e002400f8a690dee18741078761141e1cd42d48007066e048c05782110dbe00f40cf8a7301621e740de8aa0803f001c1078a1107fe1d84507873511ca19a454f867903b211e400f8ae30f3e08f41c289f3138a33fc7918ce3154221dc7da829b14e61fc413d83211185007e472812300550026003800d004a1d8450787350062298c00f8005154201dc5c68063153e0184571879f1e4629fc67f8dbb151a109c56b943f1fca0c4c191820509d60a740048207146e11b4b6183ac80c3001c0028b8d00ee2a840b08a63141e1d840918337030a1b2c110966303c623c405a806114d24e4453987e70aaa38b40df86af0da60742030c007001a1d84507873500c229cc5af80510f3a3f945388d2f1a323a5c18982330b02071c035c80300dd0186091855500c25ad2031c1610306376c06f8234803f001c0188a630ec2283c39a83ff00c62a7c33c8479003e2b8c3cf823d00d629a430a83d50ada14e453f8b8d07460ecc3c081291422148c01a8a7280d7001c3b0823d141e1e7c23c8a6300d62a8403b8b8d1e46340c53f83a3076636ec508866b014229ca035c007141e1e7c23c8735009a28441c289f319fe338c43b806b14e62d7c787406b8c2204e4b6c8802803f001c1ff8063153e11e433c803114c61d84507873504c601ac5508077171a01e4534848f0c2a2a3c56a8127036214cc1898a7105420a9415186ff09b226c4518801f25621d7203cc007001a00940358b8d00ee2a8409180630cf22a7c0188a630ec2283c39a809f0e0a01e45398b5f00a21e749c6821f081a3f94290851d0c3629c46978d191d2e3dfc1898233129a071c51988030b122c1485040798e0a0074b5a86d3014901ae003812300c619e454f803114c61d845078735025201ac534861500f22844086810315b614b400e852314e501e6003800d022a4e5c539406b824604a404f87050d66181c098833d037205a2031c025000e00341ff803114c61d845078735030600dc5508077171a018c571879f11ca29a430a807d0e021bfc0358a7f15a65b7c74b838909b211445188351091e103454796c31a35018e003818301be298c50788e514d24e44539855500c6023c2e08079251a4b841434079816a1aba031c555030601860c98802806f060c06f80af01a204a4472810d01ea02c2018c007141e1d8410782d5142229a401b800500622a8403b8b8d15c607ac3cf8a9f047a3c8c53f8a87151a27dc12e813b053a11b4103403785aa239c003800d07fe0b54534820f1422283c3b08183012a03c45718a731c6601140308aa100ee2e342ee938f14fe2a1467f8a8d1456097468d82a305664ac45188ad709b100960038aa4801b0b44003c007006e00343cb80251262018c1b584c50f761ee41778361034e04940ca80830b96024c0e1406380b202440068797004a01e40978931000e066417787bf06c25b8c03894a1006e238c02e81e311c205840318b830342065c0ff921c80c701e40068797004a04bc498800703320bbc3df83612dc601c40b08037009e018c4718611051207e40f1967311c23cb434994251f3e12ac99c409180f200343cb8025025e24c4003819905de1efc1b096e300e2058401b804f0c220a240fc90970ea204ac255816701d101e64988007004a0584006843f06621ecc07d836080c700940318007004a0584498800d087e024407d8078812706bc27f8093094a06fa049c007024a00940ea81950b96070c10b800d0f2e08640ed4083800e049401281d5032a172c0e180372942014411540798246032401b8123000e009402894c10126238c0b080bb010604fc03c817708423ed4bb4881d1fde0ce426f80c08193001c0b08037031a30f40b4409183d20096012800d000e24c41b487a905de066402c4089805201cc4368137008218ec07980ec80e7078c0c3402781d60242012c931001a0cc43cd8368801b11c4006893100e6009401b80c911da2ac46888059006e0e741c7802700c501ce2388059006e24c41c78025019223b45588d11157233fc4e2839d06d20034003816103320bbc234823d10a608bc044828306be01a41b0877506420ebc0a4893b15b50096039802500b101ce02c800d00e611c4003819902c21f0c8c2812f00e223840758c6b02e21d9c373864a80e701644988369006e0e3c006800703320bbc238807f048e01941ce836106be039c00740638366001a02ec15d10621f0c425889103fa) (ReplayFast.packedGroup 6 0x1d44479832f002217e42fb96bd13a62844270961919ba4582001c007001a00040078077171a1d84550873d001207dc571800b14c61afc30b800300d229cc3d588e5153e15b4791834b14fe358c6c58a8d05e60c8c18982cd0b06161c5b190b8801f000c0b0800b0012212c117800f002a2b6c449813d03ba4f7c796805f00821cc40778690802b08bc425816110420a3404d83af11ba23c425784ab0c1216440b7400f80120004001800b109605840da800f15b612240ee93df02ee12fc3978163116a11cc2d6400f845e026c1d788f1095e12ac304804303961cba001c059000e002c1ff800100121d840fb8ae3000629a437b800f154202ac33c80d707d9003e00680070002000c53486f70012002c53186bf0c2e1d84425800f14e605e42918a511dca285427083c5041a08b42c09404801f001c00480010016000c4258a690dee298c30b83ff0fb2035cb71804103c22a7c33c81b900e211e40fc815f07460c345084003800e003401280010016298c30b83ff0ec2000c5508077171a1cf44728679024e10141f98ac30dfa2a3c06e838080070034003800903ee2b8c000800b14c61afc30b83ff0ec2212c00a88e5017a2a7c33c8a7300a611e411e87ab0006284402283b3070a08544f789bf0c7a216a001c007001a298c35f861703ca19d4001800f0de61cb4b3e860f0b5900560038025001a00240fb8ae30002002c53186bf0c2e0ffc3b088e5017a2a7c33c8a7300a611e411e8927001e28441d983850a7227bc4f8874109aa358c21a8aec801f0034012847901de079407180f702324ee433d89ef13e20cbc1ea84c3084a1352005c059000e0004004876103ee002c0078ae314d22a8412383ec801f001c00480010ec2002c534861d000e212c4a38a73044e2b8c0ab807f142207b454f400b80ca0022000c059000e002c534800f14c6185400b800903ee058400a8aa100c62a7c00d8a7300a60004508810703e5006e0b087d90316022200ac01702c20052007c00b0012003c02c401780b2001c1ff800b14d200243b081f715c6006c5508b8d0e7a005c5318615003e2a7c33c840508f208f429c856d0de60ecc3d58a112d7a29ca00fc007001629a45318615001207dc571876101a2032c057820b14e61b4c3d580971e35006e003800903ee2b8c1ff800b14d21d8400b801b10ee2b6c0c780370e1229cc0ba8a9f0cf21eac29188b308f20c0459283a30251006e00b80091096002c41088e70b2e060c04580b3036d005e07080088017016400380090ec207dc57182d502aa29cc3d5800b0176018c0bd8aa100ee2e3454f8a1100521cf4791823d076601140398a7f150e21b4546895f06460c4c13c829d0b0208043e8806a8017001c3b0800903ee2b8c0aa8a730f56014c16a83ff11ca2a7c33c823d08f2002c5508b8d1e46340c54383b313ee28449dc80f701c5002e0aa87051096013405181b9017e1b5c05b80b900dd002602c8007141e1d84004801f002e2b8c3cf801b14c6002c53486f700622a845c6803b142200ac54f8f231e2e586201dc00715c6058407781e5042612f454f846d01063c8a018c007001a29a437b8a630d7e283c74d8a730c2e2b8c3cf873500562a7c0188a112c32040c0a18a5106960d346dd8d63142a4e5488f96c709f618ca018c22f0c220584077969d2d7a017c08f85f90be23fd403681fa805705840c1848504265aac6ed84bb097a32bca5682248017001c004801b14c61d84507801f002e2b8c3cf800b14e600ac55080770cd629c44728d2f1e462a7a015c007001a00945af8a7314c6185c35f8761141e2b8c3cf8735114e239454f8031142200ac01e8a4522c2210c1a6804b149100c60b081b5045e03bcb3e860900bd002e003800d004a298c30b8761141e2b8c3cf816108021cd4308803b013a19c40278031154201dc5c688e5153e3c8c2b68a7f069636ec546911f1fca0c8c27084eb0aee002c29a89cf054e0042018c671007618440b0822f036a04e40088731023e14d40f180710b9258ca00dc007141e002400f8017006229a430e86f70036239a018c007001a1d845078ae30f3e058439a80ad11ca19a45508077171a2a7c7918a7f1b762a34a1f8fe506460804270829d0132190ca0587d1197623c425686091fa1005e006800702c21d8404281850d9608845508077171a078c508846d090a23c454f801714c61afc30b802b006229a437b8573075900ae003802b14c500c638581230aaa1fa4b5a8ba50355005e00381d3002e08243348a7314d21e7473e401f800e003401280090ec2283c39a83ff003e298c35f861700622b8c3cf805714d21bdc74d8a7300c201e402d8679024e10142478a711116223452f911f2d8e23442084079801a001c53486f70ec2283c3cf8a630c2e1afc39a8a11105a01f478c8529011e01e4201814319fe45b4536408f88f65b7c041c961075901f6003800d004a1d8453486f7141e1afc41686170e6a222c4468079091e0fac0a184a314be29c408084f30822447c4414079801a001c37b86bf06a20d3c5368055259e056c5288a150821016e0c186112d3a053cb5e811f00b501860038025001a1d84507879f14c6185c35f8735154201dc0558b8d165a0d441a78a711586447c7f280dd16c1016e0c1805b15b6224c4588117091a02341d085bf21aa209a02dc18300b6)) (q (ReplayFast.packedGroup 5 0xd4345811f291e067472886790382058402f4013801a001c00087cd000a002c53486f700062a7c0048a630d7e185c448801d1eca2b8c1978013142258644c38a5107fe28540c883c704b2054ca1288f102ed004e000889100f621443e6942102bd004600087cf02460cdc6bf818500a2077410f93471191003e00680070012298c00286bf0c2e000441584b9112201ec5af800b14d21bdc8b080231485001602c8007001a0094507800914c600044538003153e002c534800f1422040c0088a7316be01440098ae30f6e0054002825715422e1c1c1866b0ac61b1c5388a791a2228ac901868d25c500560038025001a00245318a9f076601145d787b70c2a229c1ff867908f23b642ac89ef13e62cd46dd8d631c2e28ecb9292e28027002400087cf02460cdc10f81cd1192200c08693468023001c0078a110012298c0058a690c2a000c54f800102222e1c0088ae3009e0ecc08e802907fe19e423c855880230004088800f0016002407d801d0aaa05349a38e510219003e0068007001629a40018a0f0012000407780d915c6003c53980530f6e041c0f9816102fa06e433c860f0da62c94384804901622e1c2b1400f81de1844b5e8035291e02d2004c059000e000400491850f8604bc038802702a200fc0dc8ae303fe080c54f8157005a502c0f18a1114d2192c0d289870a0a059c1ff400980b200340038009001e28445078001006605845398011001629a437b861d00062a7c0818eaf14a229646dd899d00262b8c01083b3008a04cc061817104024d4c550889103220062009c0a7000100460068007000200cc5398009001e284450785e111c21b4412b88e300262e1c40b8a9f15c600849a38073076601140088015040232bc0a3819b040e01c419088f10c1e3eb42c787070f1617ea00ac81700e600040c682550e0e200435784ad0b1e1f4a008c6d1102e01cc0b080ed01e616644788011083659cc1568071008e1c741114013810e042a004c059000e004c57183ff001e2844507800100660084539804500062a7c33c84790766002c534810319d6261c2b889ef00121b4403380c31b762a8432584e11fb5004e02c80010f9e0cdc47180872652232c30780a4801f083c02c400b91c20002004c007000220ac25c88910025000e471800180b2001c00080090ec207dc571800f1542000c53483ed001a001c000800314d21bdc007876115421cf400481f715c6002c53186bf0c2e1d1c2a480d7153e08f400a885f10c2057c508961914a229546b18a150ac2109c67f86310516034c5a44015801a001c000800f0012035c54f86110fb2000c53486f703ee002c53186bf11ba) (q (ReplayFast.packedGroup 4 0x1c001800f00ee2a8454f800914c6002c5348615000200140a88ae30f86004435f86f7002629cc0eb801514220114b0c810320c20ecc1ed91d914a229541ff80c3018e358c6c58a150ac227140b081711982020417983c7078a13ec10084c903521614169964f00a90056000800502a21f0c09780ef03ca00e444b9347011a217c239860f1e261cbc28181c901b64772009c00d000e002c53480110dee002453186bf0006003c5508a9f0c2a00143a380010a9207c4508961914a2358c50a80a90ac2109c660828b03460f12008c00700062a7c0048a63001629a430a8001000a054457187c3025e200c0088053025a21b40be81e3028a2e0c508810d0de641840d683fe8023001400081f10241003e002800100ba0312002c059001a001c001800b14d2003c54f800914c6001435f8617141e1bdc0098a7316be45847728a43148e146c6888a1315920e9c8558567078e0bcc50880f7084a060407781e500225c148ee8ae3066a030c07287b708c201c42d3802e8027001c012800d000a002c53486f700062a7c0048a630d7e185c507800100262a845c38015142216a4b0c81031d3a0584528814301f6358c50a8427009e42e408283c7023a05fc4d08074802b00340038013170e184400087cd000a002c53486f70006002453186bf01de) (ReplayFast.packedGroup 0 0x2388059001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h63 h64 h112 h123 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3593,Z845,Z845⟩,⟨Z1428,Z4065,Z1428,Z1428⟩,Z2038⟩,⟨⟨(R u71 Z302 71),(R u63 Z2817 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3787,Z981,Z981⟩,⟨(R u63 Z1553 63),Z4150,(R u63 Z1553 63),(R u63 Z1553 63)⟩,(R u112 Z2262 112)⟩,⟨⟨Z481,(R u63 (R u57 Z3116 57) 63),Z481,Z481⟩,⟨(R u7 Z1126 7),Z3918,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z641 6),Z3390,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1328,Z3991,Z1328,Z1328⟩,Z1852,(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2747 u113 113) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3645,Z882,Z882⟩,⟨(R (R Z1479 u89 89) u125 125),Z4084,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2854 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3830,Z1013,Z1013⟩,Z1595,Z2300⟩,⟨⟨Z521,(R (R (R Z3207 u122 122) u125 125) u128 128),Z521,Z521⟩,⟨Z1163,Z3936,Z1163,Z1163⟩,Z1752,(R u112 Z2472 112)⟩,⟨⟨(R u70 Z677 70),Z3445,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1369 u89 89),Z4009,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z1900 u69 69),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2768,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3696,Z916,Z916⟩,⟨Z1508,Z4103,Z1508,Z1508⟩,Z2161⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z2906 u128 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z3868,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2336⟩,⟨⟨Z567,(R u64 Z3279 64),Z567,Z567⟩,⟨(R u57 Z1220 57),Z3955,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1795,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3509,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4028,Z1390,Z1390⟩,(R u70 Z1941 70),Z2668⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2792,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3738,Z950,Z950⟩,⟨Z1528,Z4123,Z1528,Z1528⟩,(R Z2196 u59 59)⟩,⟨⟨Z454,(R u123 (R u121 Z3039 121) 123),Z454,Z454⟩,⟨(R u70 Z1091 70),Z3902,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2365⟩,⟨⟨(R Z602 u5 5),Z3341,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1283,Z3973,Z1283,Z1283⟩,Z1831,Z2579⟩,⟨⟨(R u112 Z778 112),Z3563,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1411,Z4046,Z1411,Z1411⟩,(R u7 Z1977 7),Z2689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3602,Z856,Z856⟩,⟨Z1450,Z4070,Z1450,Z1450⟩,(R u112 Z2045 112)⟩,⟨⟨(R u71 Z310 71),(R u63 Z2821 63),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z3799,Z990,Z990⟩,⟨Z1563,Z4155,Z1563,Z1563⟩,(R u112 Z2266 112)⟩,⟨⟨Z493,(R u57 Z3123 57),Z493,Z493⟩,⟨Z1132,Z3922,Z1132,Z1132⟩,Z1731,(R u112 Z2412 112)⟩,⟨⟨(R u6 Z648 6),Z3415,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1339,Z3995,Z1339,Z1339⟩,(R Z1874 u5 5),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2752 u113 113) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3656,Z892,Z892⟩,⟨Z1483,Z4088,Z1483,Z1483⟩,Z2122⟩,⟨⟨(R u1 Z373 1),(R u64 Z2867 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3839,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2306⟩,⟨⟨Z526,(R u64 (R u63 Z3220 63) 64),Z526,Z526⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1763,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u7 Z688 7),Z3471,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1378,Z4015,Z1378,Z1378⟩,(R u6 Z1912 6),Z2656⟩⟩,⟨⟨⟨Z163,Z2777,Z163,Z163⟩,⟨Z926,Z3712,Z926,Z926⟩,⟨Z1512,Z4108,Z1512,Z1512⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z428,(R Z2910 u128 128),Z428,Z428⟩,⟨Z1057,Z3876,Z1057,Z1057⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z575,Z3319,Z575,Z575⟩,⟨(R u57 Z1229 57),Z3959,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1799,Z2545⟩,⟨⟨(R u71 Z730 71),Z3515,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1394,Z4033,Z1394,Z1394⟩,(R u70 Z1949 70),Z2677⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2797,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z955,Z3754,Z955,Z955⟩,⟨Z1532,Z4128,Z1532,Z1532⟩,(R u112 Z2250 112)⟩,⟨⟨Z463,Z3052,Z463,Z463⟩,⟨(R u70 Z1099 70),Z3906,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,(R u112 Z2369 112)⟩,⟨⟨Z613,Z3359,Z613,Z613⟩,⟨(R Z1294 u58 58),Z3979,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1837,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z792,Z3569,Z792,Z792⟩,⟨Z1415,Z4051,Z1415,Z1415⟩,(R u71 Z1991 71),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2723,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3616,Z866,Z866⟩,⟨Z1454,Z4074,Z1454,Z1454⟩,(R u112 Z2054 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2833,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3806,Z998,Z998⟩,⟨Z1572,Z4160,Z1572,Z1572⟩,Z2273⟩,⟨⟨Z501,(R u64 Z3172 64),Z501,Z501⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2421⟩,⟨⟨(R u70 Z661 70),Z3425,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z4001,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1881,Z2639⟩⟩,⟨⟨⟨Z88,Z2758,Z88,Z88⟩,⟨Z897,Z3663,Z897,Z897⟩,⟨Z1487,Z4093,Z1487,Z1487⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z382 1),Z2889,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1035,Z3858,Z1035,Z1035⟩,Z1624,(R Z2324 u105 105)⟩,⟨⟨(R Z550 u44 44),(R u64 (R u63 Z3265 63) 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1200,Z3947,Z1200,Z1200⟩,Z1774,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u7 Z701 7),Z3489,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1382,Z4019,Z1382,Z1382⟩,(R u6 Z1920 6),Z2660⟩⟩,⟨⟨⟨Z189,Z2783,Z189,Z189⟩,⟨Z933,Z3718,Z933,Z933⟩,⟨Z1517,Z4113,Z1517,Z1517⟩,Z2181⟩,⟨⟨Z437,(R u57 Z2925 57),Z437,Z437⟩,⟨(R u6 Z1069 6),Z3881,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),(R u112 Z2356 112)⟩,⟨⟨Z579,Z3325,Z579,Z579⟩,⟨(R u57 Z1235 57),Z3965,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1821 u44 44),Z2554⟩,⟨⟨Z745,Z3522,Z745,Z745⟩,⟨Z1403,Z4037,Z1403,Z1403⟩,Z1958,Z2681⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2803,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z967,Z3775,Z967,Z967⟩,⟨(R u63 Z1538 63),Z4134,(R u63 Z1538 63),(R u63 Z1538 63)⟩,(R u112 Z2254 112)⟩,⟨⟨Z471,(R u123 Z3087 123),Z471,Z471⟩,⟨Z1105,Z3910,Z1105,Z1105⟩,Z1707,Z2380⟩,⟨⟨Z622,Z3376,Z622,Z622⟩,⟨Z1309,Z3983,Z1309,Z1309⟩,Z1842,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3575,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1419,Z4056,Z1419,Z1419⟩,(R u71 Z1999 71),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3633,Z875,Z875⟩,⟨Z1468,Z4079,Z1468,Z1468⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2839,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3817,Z1002,Z1002⟩,(R Z1586 u127 127),Z2287⟩,⟨⟨Z507,(R Z3183 u58 58),Z507,Z507⟩,⟨(R u71 Z1153 71),Z3932,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z670 70),Z3434,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4005,Z1365,Z1365⟩,Z1889,Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3680,Z903,Z903⟩,⟨Z1494,Z4098,Z1494,Z1494⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z391,Z2897,Z391,Z391⟩,⟨Z1043,Z3862,Z1043,Z1043⟩,Z1634,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z554,(R u64 (R u63 Z3271 63) 64),Z554,Z554⟩,⟨Z1210,Z3951,Z1210,Z1210⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3500,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4023,Z1386,Z1386⟩,(R u6 Z1925 6),Z2664⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2787,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3724,Z945,Z945⟩,⟨Z1522,Z4118,Z1522,Z1522⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z448,(R (R (R u57 Z2929 57) u58 58) u59 59),Z448,Z448⟩,⟨(R u6 Z1076 6),Z3896,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z590,Z3333,Z590,Z590⟩,⟨Z1271,Z3969,Z1271,Z1271⟩,(R Z1825 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z771,Z3546,Z771,Z771⟩,⟨Z1407,Z4042,Z1407,Z1407⟩,(R u7 Z1971 7),Z2685⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2807,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3782,Z975,Z975⟩,⟨(R u63 Z1547 63),Z4138,(R u63 Z1547 63),(R u63 Z1547 63)⟩,Z2258⟩,⟨⟨Z475,(R u63 (R u57 Z3106 57) 63),Z475,Z475⟩,⟨(R u7 Z1118 7),Z3914,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1718,Z2395⟩,⟨⟨(R Z630 u69 69),Z3384,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3987,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1848,Z2613⟩,⟨⟨(R u65 Z821 65),Z3581,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1423,Z4060,Z1423,Z1423⟩,(R u71 Z2004 71),Z2701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3595,Z847,Z847⟩,⟨Z1430,Z4066,Z1430,Z1430⟩,(R u112 Z2039 112)⟩,⟨⟨(R u71 Z303 71),Z2818,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3789,Z986,Z986⟩,⟨Z1555,Z4151,Z1555,Z1555⟩,Z2263⟩,⟨⟨Z484,(R u63 (R u57 Z3117 57) 63),Z484,Z484⟩,⟨(R u7 Z1127 7),Z3919,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨(R u6 Z642 6),Z3408,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z3992,Z1330,Z1330⟩,Z1860,(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2748 u113 113) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3651,Z884,Z884⟩,⟨(R (R Z1480 u89 89) u125 125),Z4085,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2857 u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3833,Z1019,Z1019⟩,Z1608,Z2301⟩,⟨⟨Z522,(R (R Z3209 u122 122) u125 125),Z522,Z522⟩,⟨Z1164,Z3940,Z1164,Z1164⟩,Z1754,(R u112 Z2474 112)⟩,⟨⟨(R u70 Z679 70),Z3446,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4010,Z1375,Z1375⟩,(R Z1901 u69 69),Z2653⟩⟩,⟨⟨⟨Z141,Z2770,Z141,Z141⟩,⟨Z919,Z3707,Z919,Z919⟩,⟨Z1509,Z4104,Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z421,(R Z2907 u128 128),Z421,Z421⟩,⟨(R Z1054 u69 69),Z3873,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1639 u128 128),Z2337⟩,⟨⟨Z569,(R u64 Z3282 64),Z569,Z569⟩,⟨(R u57 Z1223 57),Z3956,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1796,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3510,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4029,Z1391,Z1391⟩,(R u70 Z1944 70),Z2674⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2793,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨Z1529,Z4125,Z1529,Z1529⟩,(R u123 Z2202 123)⟩,⟨⟨Z457,(R u123 (R u121 Z3040 121) 123),Z457,Z457⟩,⟨(R u70 Z1093 70),Z3903,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,(R u112 Z2366 112)⟩,⟨⟨Z609,Z3351,Z609,Z609⟩,⟨(R Z1291 u58 58),Z3974,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1833,Z2580⟩,⟨⟨(R u112 Z781 112),Z3564,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1412,Z4048,Z1412,Z1412⟩,(R u7 Z1978 7),Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3609,Z858,Z858⟩,⟨Z1451,Z4071,Z1451,Z1451⟩,(R u112 Z2048 112)⟩,⟨⟨(R u71 Z311 71),(R u63 Z2823 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3801,Z992,Z992⟩,⟨Z1565,Z4156,Z1565,Z1565⟩,(R u112 Z2267 112)⟩,⟨⟨Z495,(R u57 Z3124 57),Z495,Z495⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,(R u112 Z2413 112)⟩,⟨⟨(R u6 Z650 6),Z3417,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z3996,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1875 u5 5),(R u123 Z2628 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2753,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3658,Z894,Z894⟩,⟨Z1484,Z4090,Z1484,Z1484⟩,Z2124⟩,⟨⟨(R u1 Z376 1),Z2882,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1031,Z3840,Z1031,Z1031⟩,Z1618,Z2311⟩,⟨⟨Z527,(R u64 (R u63 Z3221 63) 64),Z527,Z527⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1768,(R u112 Z2483 112)⟩,⟨⟨(R u7 Z691 7),Z3472,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1379,Z4016,Z1379,Z1379⟩,(R u6 Z1914 6),Z2657⟩⟩,⟨⟨⟨Z164,Z2780,Z164,Z164⟩,⟨Z928,Z3713,Z928,Z928⟩,⟨Z1513,Z4109,Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z431,(R Z2911 u128 128),Z431,Z431⟩,⟨(R u6 Z1063 6),Z3877,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R Z2351 u48 48)⟩,⟨⟨Z576,Z3320,Z576,Z576⟩,⟨(R u57 Z1231 57),Z3960,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1803,Z2547⟩,⟨⟨(R u71 Z732 71),Z3517,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,Z4034,Z1395,Z1395⟩,(R u70 Z1950 70),Z2678⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2800,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z3756,Z959,Z959⟩,⟨Z1533,Z4129,Z1533,Z1533⟩,Z2251⟩,⟨⟨Z466,(R u64 Z3070 64),Z466,Z466⟩,⟨(R u70 Z1100 70),Z3907,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R u112 Z2371 112)⟩,⟨⟨Z616,Z3372,Z616,Z616⟩,⟨(R Z1295 u58 58),Z3980,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1838,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3570,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,(R u71 Z1993 71),Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3620,Z868,Z868⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,Z2060⟩,⟨⟨Z315,Z2835,Z315,Z315⟩,⟨Z999,Z3809,Z999,Z999⟩,⟨(R Z1582 u127 127),Z4162,(R Z1582 u127 127),(R Z1582 u127 127)⟩,Z2276⟩,⟨⟨Z503,(R u64 Z3173 64),Z503,Z503⟩,⟨(R u71 Z1148 71),Z3929,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3427,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),Z4002,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1883,(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3665,Z898,Z898⟩,⟨Z1488,Z4095,Z1488,Z1488⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z383 1),Z2891,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,Z3859,Z1037,Z1037⟩,Z1625,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z551 u44 44),(R u64 (R u63 Z3266 63) 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z3948,Z1202,Z1202⟩,Z1775,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u7 Z703 7),Z3491,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1383,Z4020,Z1383,Z1383⟩,(R u6 Z1921 6),Z2661⟩⟩,⟨⟨⟨Z190,Z2784,Z190,Z190⟩,⟨Z935,Z3719,Z935,Z935⟩,⟨Z1518,Z4114,Z1518,Z1518⟩,Z2183⟩,⟨⟨Z440,(R u57 Z2926 57),Z440,Z440⟩,⟨(R u6 Z1071 6),Z3882,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1656 1),(R u112 Z2357 112)⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨Z1237,Z3966,Z1237,Z1237⟩,Z1822,Z2557⟩,⟨⟨Z751,Z3524,Z751,Z751⟩,⟨Z1404,Z4038,Z1404,Z1404⟩,(R u7 Z1962 7),Z2682⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2804,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3776,Z972,Z972⟩,⟨(R u63 Z1541 63),Z4135,(R u63 Z1541 63),(R u63 Z1541 63)⟩,(R u112 Z2255 112)⟩,⟨⟨Z472,(R u123 Z3088 123),Z472,Z472⟩,⟨Z1110,Z3911,Z1110,Z1110⟩,Z1710,Z2382⟩,⟨⟨Z625,Z3378,Z625,Z625⟩,⟨Z1312,Z3984,Z1312,Z1312⟩,Z1844,Z2594⟩,⟨⟨(R u1 Z806 1),Z3577,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1420,Z4057,Z1420,Z1420⟩,(R u71 Z2000 71),Z2698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3635,Z876,Z876⟩,⟨(R (R Z1476 u89 89) u125 125),Z4080,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2844,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3820,Z1003,Z1003⟩,Z1587,Z2289⟩,⟨⟨Z510,Z3204,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3933,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z673 70),Z3437,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1366 123),Z4006,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1890,Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2764,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3689,Z905,Z905⟩,⟨Z1499,Z4099,Z1499,Z1499⟩,Z2154⟩,⟨⟨(R u65 Z396 65),Z2898,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3863,Z1045,Z1045⟩,(R Z1635 u128 128),Z2329⟩,⟨⟨Z556,(R u64 (R u63 Z3273 63) 64),Z556,Z556⟩,⟨Z1212,Z3952,Z1212,Z1212⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3501,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4025,Z1387,Z1387⟩,(R u70 Z1935 70),Z2665⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2788,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3733,Z947,Z947⟩,⟨Z1523,Z4119,Z1523,Z1523⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z450,(R u123 (R u121 Z3027 121) 123),Z450,Z450⟩,⟨(R u6 Z1077 6),Z3897,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z596,Z3335,Z596,Z596⟩,⟨Z1272,Z3970,Z1272,Z1272⟩,Z1826,(R Z2565 u58 58)⟩,⟨⟨(R u112 Z772 112),Z3547,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1408,Z4043,Z1408,Z1408⟩,(R u7 Z1973 7),Z2686⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u63 Z2808 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3783,Z976,Z976⟩,⟨(R u63 Z1549 63),Z4147,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2259⟩,⟨⟨Z477,(R u57 Z3110 57),Z477,Z477⟩,⟨(R u7 Z1120 7),Z3915,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1720,(R u63 Z2396 63)⟩,⟨⟨Z633,Z3385,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z3988,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1849,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3582,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1424,Z4061,Z1424,Z1424⟩,Z2005,Z2703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3596,Z849,Z849⟩,⟨Z1439,Z4067,Z1439,Z1439⟩,(R u112 Z2042 112)⟩,⟨⟨(R u71 Z308 71),Z2819,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z987,Z3791,Z987,Z987⟩,⟨Z1561,Z4153,Z1561,Z1561⟩,Z2264⟩,⟨⟨Z486,(R u63 (R u57 Z3118 57) 63),Z486,Z486⟩,⟨(R u7 Z1129 7),Z3920,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,(R u112 Z2409 112)⟩,⟨⟨(R u6 Z644 6),Z3412,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1334,Z3993,Z1334,Z1334⟩,Z1866,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2750 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3652,Z886,Z886⟩,⟨Z1481,Z4086,Z1481,Z1481⟩,(R u57 Z2083 57)⟩,⟨⟨Z368,(R Z2858 u127 127),Z368,Z368⟩,⟨Z1022,Z3835,Z1022,Z1022⟩,Z1614,Z2302⟩,⟨⟨Z524,(R (R Z3210 u122 122) u128 128),Z524,Z524⟩,⟨Z1187,Z3941,Z1187,Z1187⟩,Z1758,(R u112 Z2476 112)⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨Z1376,Z4011,Z1376,Z1376⟩,(R Z1902 u69 69),Z2654⟩⟩,⟨⟨⟨Z161,Z2771,Z161,Z161⟩,⟨Z921,Z3708,Z921,Z921⟩,⟨Z1510,Z4106,Z1510,Z1510⟩,(R Z2165 u105 105)⟩,⟨⟨Z424,Z2908,Z424,Z424⟩,⟨(R Z1055 u69 69),Z3874,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,Z2339⟩,⟨⟨Z570,Z3317,Z570,Z570⟩,⟨(R u57 Z1225 57),Z3957,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1797,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z727 71),Z3512,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1392,Z4030,Z1392,Z1392⟩,(R u70 Z1946 70),Z2675⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2794,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3746,Z953,Z953⟩,⟨Z1530,Z4126,Z1530,Z1530⟩,(R u123 Z2206 123)⟩,⟨⟨Z459,(R u123 (R u121 Z3041 121) 123),Z459,Z459⟩,⟨(R u70 Z1095 70),Z3904,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R u112 Z2367 112)⟩,⟨⟨Z610,Z3352,Z610,Z610⟩,⟨(R Z1292 u58 58),Z3975,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1835,Z2583⟩,⟨⟨(R u112 Z784 112),Z3566,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1413,Z4049,Z1413,Z1413⟩,Z1979,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3610,Z860,Z860⟩,⟨Z1452,Z4072,Z1452,Z1452⟩,Z2049⟩,⟨⟨(R u71 Z312 71),(R u63 Z2824 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3803,Z994,Z994⟩,⟨Z1566,Z4158,Z1566,Z1566⟩,(R u112 Z2268 112)⟩,⟨⟨Z496,Z3158,Z496,Z496⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R u112 Z2415 112)⟩,⟨⟨(R u6 Z651 6),Z3422,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z3997,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1879,(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2754,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3660,Z895,Z895⟩,⟨Z1485,Z4091,Z1485,Z1485⟩,Z2126⟩,⟨⟨(R u1 Z377 1),Z2886,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z3841,Z1032,Z1032⟩,Z1619,Z2317⟩,⟨⟨Z529,(R u63 Z3231 63),Z529,Z529⟩,⟨Z1196,Z3945,Z1196,Z1196⟩,Z1769,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u7 Z695 7),Z3479,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4017,Z1380,Z1380⟩,(R u6 Z1915 6),Z2658⟩⟩,⟨⟨⟨Z187,Z2781,Z187,Z187⟩,⟨Z929,Z3715,Z929,Z929⟩,⟨Z1514,Z4110,Z1514,Z1514⟩,(R Z2169 u122 122)⟩,⟨⟨Z433,(R u57 Z2923 57),Z433,Z433⟩,⟨(R u6 Z1065 6),Z3878,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1650 1),(R Z2353 u48 48)⟩,⟨⟨Z577,Z3321,Z577,Z577⟩,⟨(R u57 Z1232 57),Z3961,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1815,Z2548⟩,⟨⟨Z735,Z3519,Z735,Z735⟩,⟨Z1400,Z4035,Z1400,Z1400⟩,(R u70 Z1951 70),Z2679⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2801,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z961,Z3757,Z961,Z961⟩,⟨Z1534,Z4130,Z1534,Z1534⟩,Z2252⟩,⟨⟨Z468,(R (R (R Z3076 u44 44) u58 58) u59 59),Z468,Z468⟩,⟨(R u70 Z1102 70),Z3908,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2372⟩,⟨⟨Z618,Z3373,Z618,Z618⟩,⟨Z1306,Z3981,Z1306,Z1306⟩,Z1839,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z798 1),Z3572,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1417,Z4053,Z1417,Z1417⟩,(R u71 Z1994 71),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3627,Z872,Z872⟩,⟨Z1457,Z4077,Z1457,Z1457⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2836,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3810,Z1000,Z1000⟩,⟨(R Z1583 u127 127),Z4163,(R Z1583 u127 127),(R Z1583 u127 127)⟩,Z2281⟩,⟨⟨Z504,(R u64 Z3174 64),Z504,Z504⟩,⟨(R u71 Z1150 71),Z3930,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R u112 Z2462 112)⟩,⟨⟨(R u70 Z667 70),Z3432,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1355 123),Z4003,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1884,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3668,Z900,Z900⟩,⟨Z1490,Z4096,Z1490,Z1490⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),Z2892,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3860,Z1039,Z1039⟩,Z1627,(R Z2326 u125 125)⟩,⟨⟨(R Z552 u44 44),(R u64 (R u63 Z3268 63) 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1204,Z3949,Z1204,Z1204⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z704 7),Z3495,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1384,Z4021,Z1384,Z1384⟩,(R u6 Z1923 6),Z2662⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2785,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3721,Z937,Z937⟩,⟨Z1519,Z4116,Z1519,Z1519⟩,Z2185⟩,⟨⟨Z442,(R u57 Z2927 57),Z442,Z442⟩,⟨(R u6 Z1073 6),Z3883,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),(R u112 Z2358 112)⟩,⟨⟨Z583,Z3328,Z583,Z583⟩,⟨Z1269,Z3967,Z1269,Z1269⟩,(R Z1823 u44 44),Z2560⟩,⟨⟨(R Z763 u48 48),Z3540,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1405,Z4039,Z1405,Z1405⟩,(R u7 Z1965 7),Z2683⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2805,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z973,Z3778,Z973,Z973⟩,⟨Z1545,Z4136,Z1545,Z1545⟩,(R u112 Z2256 112)⟩,⟨⟨Z473,Z3098,Z473,Z473⟩,⟨(R u7 Z1113 7),Z3912,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2393⟩,⟨⟨(R Z627 u69 69),Z3380,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3985,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1846,Z2601⟩,⟨⟨(R u1 Z811 1),Z3578,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1421,Z4058,Z1421,Z1421⟩,(R u71 Z2002 71),Z2699⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2736,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3641,Z878,Z878⟩,⟨(R (R Z1477 u89 89) u125 125),Z4081,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2845,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3823,Z1004,Z1004⟩,Z1589,Z2297⟩,⟨⟨Z512,(R (R (R Z3205 u122 122) u125 125) u128 128),Z512,Z512⟩,⟨(R u71 Z1156 71),Z3934,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z674 70),Z3439,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u123 Z1367 123),Z4007,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1892,Z2650⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2765,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3690,Z907,Z907⟩,⟨Z1500,Z4100,Z1500,Z1500⟩,Z2156⟩,⟨⟨(R u65 Z399 65),Z2901,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3864,Z1048,Z1048⟩,(R Z1636 u128 128),Z2334⟩,⟨⟨Z558,(R u64 Z3275 64),Z558,Z558⟩,⟨Z1214,Z3953,Z1214,Z1214⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3505,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1388,Z4026,Z1388,Z1388⟩,(R u70 Z1938 70),Z2666⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2790,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z3735,Z948,Z948⟩,⟨Z1525,Z4120,Z1525,Z1525⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z451,(R u123 (R u121 Z3028 121) 123),Z451,Z451⟩,⟨(R u70 Z1086 70),Z3900,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z599,Z3337,Z599,Z599⟩,⟨Z1275,Z3971,Z1275,Z1275⟩,Z1827,(R Z2566 u58 58)⟩,⟨⟨(R u112 Z775 112),Z3550,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1409,Z4044,Z1409,Z1409⟩,(R u7 Z1974 7),Z2687⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z2811 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3784,Z977,Z977⟩,⟨(R u63 Z1550 63),Z4148,(R u63 Z1550 63),(R u63 Z1550 63)⟩,(R u112 Z2260 112)⟩,⟨⟨Z478,(R u57 Z3111 57),Z478,Z478⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1721,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z635 6),Z3386,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z3989,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1425,Z4063,Z1425,Z1425⟩,Z2011,Z2704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3598,Z854,Z854⟩,⟨Z1445,Z4068,Z1445,Z1445⟩,Z2043⟩,⟨⟨(R u71 Z309 71),(R u63 Z2820 63),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,Z3792,Z988,Z988⟩,⟨Z1562,Z4154,Z1562,Z1562⟩,Z2265⟩,⟨⟨Z490,(R u57 Z3122 57),Z490,Z490⟩,⟨(R u7 Z1130 7),Z3921,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1730,(R u112 Z2410 112)⟩,⟨⟨(R u6 Z647 6),Z3413,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1336,Z3994,Z1336,Z1336⟩,Z1869,(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2751 u113 113) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3653,Z889,Z889⟩,⟨Z1482,Z4087,Z1482,Z1482⟩,Z2117⟩,⟨⟨(R u1 Z370 1),Z2859,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3837,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2304⟩,⟨⟨Z525,(R u64 (R u63 Z3219 63) 64),Z525,Z525⟩,⟨Z1191,Z3942,Z1191,Z1191⟩,Z1760,(R u112 Z2479 112)⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨Z1377,Z4012,Z1377,Z1377⟩,Z1905,Z2655⟩⟩,⟨⟨⟨Z162,Z2776,Z162,Z162⟩,⟨Z925,Z3710,Z925,Z925⟩,⟨Z1511,Z4107,Z1511,Z1511⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z425,(R Z2909 u128 128),Z425,Z425⟩,⟨(R Z1056 u69 69),Z3875,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z574,Z3318,Z574,Z574⟩,⟨(R u57 Z1226 57),Z3958,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1798,Z2541⟩,⟨⟨(R u71 Z729 71),Z3514,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1393,Z4032,Z1393,Z1393⟩,(R u70 Z1947 70),Z2676⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2796,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3749,Z954,Z954⟩,⟨Z1531,Z4127,Z1531,Z1531⟩,(R Z2218 u105 105)⟩,⟨⟨Z460,(R (R u123 Z3050 123) u127 127),Z460,Z460⟩,⟨(R u70 Z1097 70),Z3905,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,(R u112 Z2368 112)⟩,⟨⟨Z612,Z3353,Z612,Z612⟩,⟨(R Z1293 u58 58),Z3976,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1836,Z2586⟩,⟨⟨Z786,Z3568,Z786,Z786⟩,⟨Z1414,Z4050,Z1414,Z1414⟩,(R u71 Z1988 71),Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3613,Z863,Z863⟩,⟨Z1453,Z4073,Z1453,Z1453⟩,(R u112 Z2051 112)⟩,⟨⟨(R u71 Z313 71),Z2829,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z996,Z3805,Z996,Z996⟩,⟨Z1571,Z4159,Z1571,Z1571⟩,Z2269⟩,⟨⟨Z500,(R u64 Z3160 64),Z500,Z500⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2419⟩,⟨⟨(R u6 Z653 6),Z3424,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z3998,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1880,Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2755,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3661,Z896,Z896⟩,⟨Z1486,Z4092,Z1486,Z1486⟩,Z2135⟩,⟨⟨(R u1 Z379 1),Z2888,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3854,Z1034,Z1034⟩,Z1621,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z549 u44 44),(R u63 (R Z3237 u59 59) 63),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1198,Z3946,Z1198,Z1198⟩,Z1773,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u7 Z697 7),Z3488,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4018,Z1381,Z1381⟩,(R u6 Z1918 6),Z2659⟩⟩,⟨⟨⟨Z188,Z2782,Z188,Z188⟩,⟨Z931,Z3716,Z931,Z931⟩,⟨Z1516,Z4111,Z1516,Z1516⟩,Z2170⟩,⟨⟨Z434,(R u57 Z2924 57),Z434,Z434⟩,⟨(R u6 Z1067 6),Z3880,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),(R Z2355 u48 48)⟩,⟨⟨Z578,Z3323,Z578,Z578⟩,⟨(R u57 Z1234 57),Z3962,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1820 u44 44),Z2551⟩,⟨⟨Z739,Z3521,Z739,Z739⟩,⟨Z1402,Z4036,Z1402,Z1402⟩,Z1952,Z2680⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2802,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z965,Z3763,Z965,Z965⟩,⟨Z1535,Z4133,Z1535,Z1535⟩,Z2253⟩,⟨⟨Z469,(R u123 Z3086 123),Z469,Z469⟩,⟨(R u70 Z1103 70),Z3909,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2374⟩,⟨⟨Z619,Z3375,Z619,Z619⟩,⟨Z1307,Z3982,Z1307,Z1307⟩,Z1841,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z802 1),Z3574,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1418,Z4054,Z1418,Z1418⟩,(R u71 Z1997 71),Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3629,Z873,Z873⟩,⟨Z1462,Z4078,Z1462,Z1462⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2838,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3816,Z1001,Z1001⟩,⟨(R Z1585 u127 127),Z4165,(R Z1585 u127 127),(R Z1585 u127 127)⟩,Z2283⟩,⟨⟨Z506,Z3178,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3931,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z668 70),Z3433,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1358 123),Z4004,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z1886,Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2761,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3670,Z902,Z902⟩,⟨Z1491,Z4097,Z1491,Z1491⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z386 1),Z2895,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3861,Z1041,Z1041⟩,Z1630,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z553 u44 44),(R u64 (R u63 Z3269 63) 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1207,Z3950,Z1207,Z1207⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z706 7),Z3498,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1385,Z4022,Z1385,Z1385⟩,(R u6 Z1924 6),Z2663⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2786,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3722,Z939,Z939⟩,⟨Z1520,Z4117,Z1520,Z1520⟩,Z2188⟩,⟨⟨Z443,(R u57 Z2928 57),Z443,Z443⟩,⟨(R u6 Z1074 6),Z3884,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1661,(R u112 Z2359 112)⟩,⟨⟨Z586,Z3331,Z586,Z586⟩,⟨Z1270,Z3968,Z1270,Z1270⟩,(R Z1824 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R u112 Z769 112),Z3545,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1406,Z4041,Z1406,Z1406⟩,(R u7 Z1967 7),Z2684⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2806,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z974,Z3780,Z974,Z974⟩,⟨Z1546,Z4137,Z1546,Z1546⟩,Z2257⟩,⟨⟨Z474,(R (R Z3104 u122 122) u128 128),Z474,Z474⟩,⟨(R u7 Z1116 7),Z3913,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,(R u63 Z2394 63)⟩,⟨⟨(R Z628 u69 69),Z3382,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3986,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1847,Z2607⟩,⟨⟨Z814,Z3579,Z814,Z814⟩,⟨Z1422,Z4059,Z1422,Z1422⟩,(R u71 Z2003 71),Z2700⟩⟩⟩,⟨⟨⟨⟨Z35,Z2742,Z35,Z35⟩,⟨Z880,Z3644,Z880,Z880⟩,⟨(R Z1478 u125 125),Z4083,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2853 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1008,Z3827,Z1008,Z1008⟩,Z1590,Z2299⟩,⟨⟨Z519,(R (R (R Z3206 u122 122) u125 125) u128 128),Z519,Z519⟩,⟨Z1158,Z3935,Z1158,Z1158⟩,Z1751,(R u112 Z2470 112)⟩,⟨⟨(R u70 Z676 70),Z3441,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u123 Z1368 123),Z4008,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z1895,Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2766,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3691,Z913,Z913⟩,⟨Z1505,Z4102,Z1505,Z1505⟩,Z2158⟩,⟨⟨(R u65 Z405 65),Z2904,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),Z2335⟩,⟨⟨Z565,(R u64 Z3277 64),Z565,Z565⟩,⟨Z1215,Z3954,Z1215,Z1215⟩,Z1794,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3508,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4027,Z1389,Z1389⟩,(R u70 Z1940 70),Z2667⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2791,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,Z3737,Z949,Z949⟩,⟨Z1526,Z4121,Z1526,Z1526⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z453,(R u123 (R u121 Z3029 121) 123),Z453,Z453⟩,⟨(R u70 Z1089 70),Z3901,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),Z2363⟩,⟨⟨(R Z601 u5 5),Z3339,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z3972,Z1277,Z1277⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨Z777,Z3555,Z777,Z777⟩,⟨Z1410,Z4045,Z1410,Z1410⟩,(R u7 Z1976 7),Z2688⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2813,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z3786,Z978,Z978⟩,⟨(R u63 Z1552 63),Z4149,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R u112 Z2261 112)⟩,⟨⟨Z480,(R u57 Z3112 57),Z480,Z480⟩,⟨(R u7 Z1124 7),Z3917,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1722,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z638 6),Z3388,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z3990,Z1322,Z1322⟩,Z1851,Z2617⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3591,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1426,Z4064,Z1426,Z1426⟩,(R Z2035 u48 48),Z2706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
