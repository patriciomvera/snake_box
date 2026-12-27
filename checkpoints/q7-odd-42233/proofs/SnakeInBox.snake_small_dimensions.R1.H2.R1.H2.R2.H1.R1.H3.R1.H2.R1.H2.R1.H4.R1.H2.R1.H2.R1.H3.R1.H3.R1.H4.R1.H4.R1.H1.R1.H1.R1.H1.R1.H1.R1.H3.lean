import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1791722 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 105015777091763) (lf 1826911) (lf 3211569)) (node (lf 101715631349911) (lf 1564735) (lf 128108474179749) (lf 92369177608216)) (node (lf 55528894308389) (lf 13758980293) (lf 8855504637150434525356) (lf 1753174)) (node (lf 12684992677) (lf 122610110881991) (lf 7986667575) (lf 12684992677))) (node (node (lf 1695903) (lf 31339772715033) (lf 140202699612375) (lf 3522875)) (node (lf 120409073901723) (lf 1144019320927797406) (lf 1044962122311188646) (lf 100066832859176)) (node (lf 56628540137507) (lf 16040714443) (lf 140203907735759) (lf 138552693194836)) (node (lf 12819226791) (lf 14564384921) (lf 140203773386943) (lf 12819226791))) (node (node (lf 46732801122323) (lf 11584834534455804051482) (lf 123709890961617) (lf 3318163)) (node (lf 1302559) (lf 55531042086981) (lf 1080992019110461608) (lf 116560312827956)) (node (lf 89464347826477860678582308) (lf 5839151123) (lf 132507192074449) (lf 125359358771296)) (node (lf 12550840499) (lf 999920078253867162) (lf 3162371) (lf 12550840499))) (node (node (lf 47832447049751) (lf 33539064504349) (lf 15772475619) (lf 3424627)) (node (lf 88521290514584) (lf 126457663250626) (lf 132507057873125) (lf 125356540198966)) (node (lf 129205167038635) (lf 119311307530437) (lf 13651122103079349665842) (lf 138554169589866)) (node (lf 101716973740197) (lf 123709890977949) (lf 3162383) (lf 101716973740197)))) (node (node (node (lf 13020446866) (lf 105015642841239) (lf 52232909938767) (lf 3473717)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 1062975421309026468) (lf 1245208)) (node (lf 125905692565667) (lf 14832771277) (lf 62129856929895) (lf 1884262)) (node (lf 1433647) (lf 122609976533143) (lf 1769656) (lf 1433647))) (node (node (lf 82814444134824463330082835) (lf 3825541145) (lf 140202699579599) (lf 3375445)) (node (lf 1286173) (lf 13356277955) (lf 57731273498665) (lf 117659019165736)) (node (lf 100616656707747) (lf 8781650092566125297862) (lf 140203773485231) (lf 125358687682646)) (node (lf 132503030849709) (lf 15101272217) (lf 140203706269886) (lf 132503030849709))) (node (node (lf 10182981046451145187346) (lf 105015911276715) (lf 1013431976714698912) (lf 3424613)) (node (lf 12819112095) (lf 125358017388738) (lf 131407546245323) (lf 125356405981236)) (node (lf 128105521160357) (lf 14295916691) (lf 1085498367919587536) (lf 138553498501216)) (node (lf 12282388643) (lf 1810525) (lf 3416479) (lf 12282388643))) (node (node (lf 118209782161559) (lf 8389107765) (lf 15772442787) (lf 3252619)) (node (lf 2886000675) (lf 58829979623499) (lf 139104127639781) (lf 138550679928886)) (node (lf 129205167022243) (lf 990910679573217428) (lf 15168323762) (lf 139654889193596)) (node (lf 103916265447573) (lf 139103053766861) (lf 3178773) (lf 103916265447573)))) (node (node (node (lf 1376393) (lf 855785096552431766) (lf 140202833862875) (lf 3408183)) (node (lf 1269787) (lf 140200551866543) (lf 108203214782563847118798918) (lf 123155503644696)) (node (lf 125906229502117) (lf 15906611405) (lf 69826438324303) (lf 2080894)) (node (lf 7449600047) (lf 999917878962077846) (lf 14020088509751603462204) (lf 7449600047))) (node (node (lf 14161191059) (lf 12416639145) (lf 9371954918371161194654) (lf 3539285)) (node (lf 14832345243) (lf 14161600707) (lf 15638257893) (lf 126455112319016)) (node (lf 100617059360931) (lf 131955422773452) (lf 9372026984762366017710) (lf 138552827412566)) (node (lf 131953275027628) (lf 12765570287955625001034) (lf 1040509) (lf 131953275027628))) (node (node (lf 117110136348821) (lf 855787295844221082) (lf 6913040483) (lf 3408231)) (node (lf 14966579355) (lf 1630279) (lf 1071986469458493610) (lf 138550545711156)) (node (lf 58827831877675) (lf 14698569923) (lf 1085498367650955440) (lf 131956697071716)) (node (lf 6863008549520194945170) (lf 68725718605909) (lf 3547567) (lf 6863008549520194945170))) (node (node (lf 963857191877664914) (lf 139100906021037) (lf 107598678058756990325784612) (lf 3375485)) (node (lf 12013854883) (lf 129207314784459) (lf 139104127639725) (lf 117660227125306)) (node (lf 3020251173) (lf 1761367) (lf 7852564565) (lf 3020251173)) (node (lf 828761849185206420) (lf 139103322218653) (lf 3522841) (lf 828761849185206420)))) (node (node (node (lf 1679533) (lf 31339772813353) (lf 123710025162911) (lf 3522871)) (node (lf 10404368998033204142098) (lf 860289795624386718) (lf 131407277777063) (lf 131951596797976)) (node (lf 1026919682631073957) (lf 14966989007) (lf 132507192090799) (lf 125358553464916)) (node (lf 16040468655) (lf 48934106603545) (lf 16980345020) (lf 16040468655))) (node (node (lf 12013756563) (lf 12416524441) (lf 6510338141) (lf 3490135)) (node (lf 12684861589) (lf 8338874188302428700867) (lf 16175145189) (lf 139649252048936)) (node (lf 819750800968704162) (lf 5704933443) (lf 1974385) (lf 128657491050586)) (node (lf 3557187619) (lf 122610379350171) (lf 8389533793) (lf 3557187619))) (node (node (lf 954862087519248530) (lf 1548349) (lf 15504023779) (lf 3457387)) (node (lf 8191210140627843104918) (lf 127007486173379) (lf 62129722712165) (lf 116560447045686)) (node (lf 102816082665643) (lf 51132995510293) (lf 958515) (lf 131956831289446)) (node (lf 93091568025198314593337364) (lf 105181121531399715726917660) (lf 3178765) (lf 93091568025198314593337364))) (node (node (lf 84628054252200188107210772) (lf 851282596235411612) (lf 128108474425509) (lf 3359103)) (node (lf 1351717) (lf 1053955576194228418) (lf 139104396091597) (lf 131953878499386)) (node (lf 15906218155) (lf 103367511405016791359471638) (lf 8523800663) (lf 15906218155)) (node (lf 93696104730989123407855654) (lf 8265136760400524181660) (lf 3227943) (lf 93696104730989123407855654))))) (node (node (node (node (lf 1335443) (lf 101717107957911) (lf 53332690034775) (lf 3375413)) (node (lf 119309428007063) (lf 4228341815) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 55528894341157) (lf 14832738507) (lf 9298240007368015970476) (lf 1785946)) (node (lf 15906218149) (lf 122609976631495) (lf 15638143161) (lf 15906218149))) (node (node (lf 1695919) (lf 3825639465) (lf 122610245099679) (lf 3350935)) (node (lf 120409073868947) (lf 9371806279240076607646) (lf 1071984270166769830) (lf 102265856147496)) (node (lf 56628540203047) (lf 14966972615) (lf 140203907735727) (lf 139652204838996)) (node (lf 16040452263) (lf 15101272277) (lf 17114710238) (lf 16040452263))) (node (node (lf 29139004497941) (lf 105016045559987) (lf 123709890961569) (lf 3514795)) (node (lf 2080595991) (lf 125907840311491) (lf 1925227) (lf 117659824472116)) (node (lf 89464347826474012186542088) (lf 14430150867) (lf 132507057856721) (lf 126458870415456)) (node (lf 12148170915) (lf 999920078253801626) (lf 3187075) (lf 12148170915))) (node (node (lf 10256777031044749778962) (lf 68723570860085) (lf 15504007363) (lf 3473779)) (node (lf 123156108132508) (lf 126458200121538) (lf 139104396091627) (lf 126456051843126)) (node (lf 102816082649251) (lf 121510599237829) (lf 1859795) (lf 139653681234026)) (node (lf 103915996995749) (lf 121510733455565) (lf 3211535) (lf 103915996995749)))) (node (node (node (lf 17716936713) (lf 855785096552530086) (lf 69825364451415) (lf 3506485)) (node (lf 7969822186296669536392) (lf 105015911309487) (lf 1062977070777794724) (lf 116558433779736)) (node (lf 125906229436579) (lf 15906513101) (lf 69826572574827) (lf 1917034)) (node (lf 3154468903) (lf 999917878962176198) (lf 15571026104) (lf 3154468903))) (node (node (lf 10134659219) (lf 101717107974313) (lf 140202699579551) (lf 3391829)) (node (lf 10805813403) (lf 13624713411) (lf 62129454243881) (lf 119858042454056)) (node (lf 127004935774371) (lf 132506252353743) (lf 140203773452495) (lf 126458199326806)) (node (lf 132503030849705) (lf 1008925627905638552) (lf 140203706269886) (lf 132503030849705))) (node (node (lf 117110136283283) (lf 105015911276699) (lf 1013431976446263456) (lf 3457381)) (node (lf 14966595743) (lf 125358554259650) (lf 131407411962059) (lf 126455917625396)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 1085498367919587504) (lf 139653010145376)) (node (lf 12282388627) (lf 53332555817045) (lf 3449251) (lf 12282388627))) (node (node (lf 118209782145171) (lf 103916399665325) (lf 8634112179769926238370) (lf 3449251)) (node (lf 11208532131) (lf 58829979607107) (lf 130307900350669) (lf 139650191573046)) (node (lf 837765199746654370) (lf 972894631594852500) (lf 8389566565) (lf 837765199746654370)) (node (lf 101716973625493) (lf 139103053766813) (lf 3293463) (lf 101716973625493)))) (node (node (node (lf 147339658756124) (lf 855784546461073558) (lf 123710025195679) (lf 3424567)) (node (lf 50031738724379) (lf 140200551866527) (lf 108203214782563847118798886) (lf 125354526933016)) (node (lf 810742502202319010) (lf 7449731147) (lf 132507192090855) (lf 117661971955796)) (node (lf 11879702699) (lf 999917328870719638) (lf 139104127525053) (lf 11879702699))) (node (node (lf 10403111059) (lf 12416639129) (lf 9371954918370892693662) (lf 3359063)) (node (lf 10805813397) (lf 15235342531) (lf 16175145191) (lf 128654135607336)) (node (lf 127005338427555) (lf 1728595) (lf 8855513644349823500462) (lf 139652339056726)) (node (lf 1466419) (lf 12765570287955625000986) (lf 8523751521) (lf 1466419))) (node (node (lf 810733705035423890) (lf 855787295844155546) (lf 7181475939) (lf 3457383)) (node (lf 12819095703) (lf 56630687883331) (lf 1062978719843958954) (lf 139650057355316)) (node (lf 58827831894059) (lf 14698569875) (lf 1085497268139327664) (lf 138553766936676)) (node (lf 1482805) (lf 53332555767885) (lf 3383707) (lf 1482805))) (node (node (lf 963870386017198226) (lf 139100906021021) (lf 107598678076771388835266596) (lf 3416479)) (node (lf 12013887651) (lf 129207314800843) (lf 139104396091621) (lf 123157785346106)) (node (lf 11879686315) (lf 52232641372183) (lf 7852564533) (lf 11879686315)) (node (lf 846776247694688404) (lf 139103053717709) (lf 3195163) (lf 846776247694688404)))) (node (node (node (lf 13691617436) (lf 31339772813337) (lf 140202833862863) (lf 3359035)) (node (lf 120407194837147) (lf 1144019321196298414) (lf 128108608413863) (lf 138548666662936)) (node (lf 1368103) (lf 16040730831) (lf 140203907735783) (lf 126458065109076)) (node (lf 11745452199) (lf 53332287332377) (lf 139104060407996) (lf 11745452199))) (node (node (lf 14161240211) (lf 833265998702641304) (lf 123710025212121) (lf 3391835)) (node (lf 14832345237) (lf 1613893) (lf 132506789388457) (lf 100067638165556)) (node (lf 1035923583082487970) (lf 5704933395) (lf 132507192107241) (lf 131956025983066)) (node (lf 3557187603) (lf 122610245066907) (lf 1024113) (lf 3557187603))) (node (node (lf 1237015) (lf 4094124085) (lf 15772459235) (lf 3482023)) (node (lf 1318945) (lf 127008023044291) (lf 68727060930667) (lf 117659958689846)) (node (lf 129204361732267) (lf 102762974726248130400632900) (lf 974899) (lf 138553901154406)) (node (lf 93091568007182266614972436) (lf 123709890978005) (lf 3195149) (lf 93091568007182266614972436))) (node (node (lf 84628054252200188107194376) (lf 1135011022429913260) (lf 130307497681093) (lf 3383707)) (node (lf 29139809902627) (lf 1053962173398221003) (lf 139104396091565) (lf 138550948364346)) (node (lf 11879686309) (lf 122610110882003) (lf 8523800631) (lf 11879686309)) (node (lf 93696104730989123407855638) (lf 9298167940976811344028) (lf 3309863) (lf 93696104730989123407855638))))) (node (node (node (node (lf 1597587) (lf 105015777091751) (lf 69825498701915) (lf 3391797)) (node (lf 119309428007061) (lf 8523341883) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 10773132750418941878306) (lf 15906480331) (lf 9298226494919463764140) (lf 1835104)) (node (lf 15906349229) (lf 122609976631447) (lf 1900760) (lf 15906349229))) (node (node (lf 13825851550) (lf 3825639449) (lf 140202699612367) (lf 3408193)) (node (lf 837756402579759250) (lf 4228358193) (lf 1071983720075411622) (lf 1376296)) (node (lf 10847144907794660253730) (lf 16040714439) (lf 140203773485287) (lf 119861129461846)) (node (lf 16040583343) (lf 123709622493337) (lf 17114710206) (lf 16040583343))) (node (node (lf 46732801155093) (lf 105016045559963) (lf 1013431976714764496) (lf 3375461)) (node (lf 10805829787) (lf 125908377182403) (lf 13355938164705535475786) (lf 119858847760436)) (node (lf 101716168335525) (lf 14698586323) (lf 132507057660081) (lf 128657893703776)) (node (lf 12148170899) (lf 990912328639266970) (lf 3195139) (lf 12148170899))) (node (node (lf 100615985504407) (lf 4094074925) (lf 15504007331) (lf 3506547)) (node (lf 123156108116120) (lf 126458200178887) (lf 132507057873101) (lf 128655075131446)) (node (lf 129204361715875) (lf 121510330671253) (lf 1859763) (lf 138554572243056)) (node (lf 103915996995733) (lf 139103053766869) (lf 3244303) (lf 103915996995733)))) (node (node (node (lf 17717067785) (lf 855785096552530070) (lf 123710025195735) (lf 3522869)) (node (lf 7969822190145161576584) (lf 105015911309471) (lf 1892455) (lf 117657945423896)) (node (lf 125905692598437) (lf 14832738501) (lf 69826572574823) (lf 1966192)) (node (lf 7449468971) (lf 999917878962176150) (lf 15571026104) (lf 7449468971))) (node (node (lf 10403094675) (lf 101717107974297) (lf 9371954918371161194702) (lf 3473749)) (node (lf 10537361557) (lf 15235326147) (lf 62129454227497) (lf 123156577386536)) (node (lf 127005338443943) (lf 132506252353741) (lf 140203773452463) (lf 128657222615126)) (node (lf 132503030833321) (lf 1794139) (lf 8523849841) (lf 132503030833321))) (node (node (lf 99516339658901) (lf 105015911211163) (lf 1013430876934635680) (lf 3539301)) (node (lf 10671579287) (lf 1026937276964839618) (lf 1071986469458690250) (lf 128654940913716)) (node (lf 8560118005452542083208) (lf 14430134467) (lf 8892402629997261095088) (lf 126459138850916)) (node (lf 12550824099) (lf 68725987057755) (lf 3482023) (lf 12550824099))) (node (node (lf 118209782210711) (lf 103916399665309) (lf 107598678076773038304280644) (lf 3187075)) (node (lf 11476967587) (lf 120410416455883) (lf 130307900350637) (lf 1523770)) (node (lf 1053937981860438178) (lf 990909030104334484) (lf 8389566549) (lf 1053937981860438178)) (node (lf 846777897163571364) (lf 139103322218709) (lf 3375385) (lf 846777897163571364)))) (node (node (node (lf 1417373) (lf 1515577) (lf 123710025162959) (lf 3473719)) (node (lf 50031738740763) (lf 140200551833775) (lf 131407277777123) (lf 126454038577176)) (node (lf 1026915284316102818) (lf 14027448523) (lf 140203907735787) (lf 119860995244116)) (node (lf 11879702695) (lf 1777753) (lf 16980476124) (lf 11879702695))) (node (node (lf 12013723795) (lf 12416622761) (lf 9371950412022486253726) (lf 3408215)) (node (lf 12684894365) (lf 14161633475) (lf 132506789404841) (lf 131952670539816)) (node (lf 127005875298467) (lf 5839167571) (lf 9372026984762365821102) (lf 123159932829786)) (node (lf 3691421747) (lf 122610379350227) (lf 1040497) (lf 3691421747))) (node (node (lf 954848893111279762) (lf 846779546229620890) (lf 7181492323) (lf 3539303)) (node (lf 14966579351) (lf 56630687948871) (lf 1071985919098699946) (lf 102266795671606)) (node (lf 58827831861283) (lf 8043744303020015894674) (lf 974965) (lf 139653278580836)) (node (lf 93089501971846011145191444) (lf 68725987057749) (lf 3211529) (lf 93089501971846011145191444))) (node (node (lf 963870386419851410) (lf 139100905971885) (lf 130307766132963) (lf 3441021)) (node (lf 15235113123) (lf 129207314768067) (lf 132507057823949) (lf 125356808634426)) (node (lf 11611234469) (lf 103367511432038939215151174) (lf 7852433461) (lf 11611234469)) (node (lf 846777897163456660) (lf 139103053717661) (lf 3195173) (lf 846777897163456660)))) (node (node (node (lf 148439304618014) (lf 3825655849) (lf 140202833862815) (lf 3391803)) (node (lf 120409073885339) (lf 1144019321196298398) (lf 1071984270166999238) (lf 139648178307096)) (node (lf 56627600613411) (lf 13893198023) (lf 132507192058063) (lf 128657088397396)) (node (lf 12819226795) (lf 14564384981) (lf 2089087) (lf 12819226795))) (node (node (lf 7748434236364146507923) (lf 1531963) (lf 123710025179345) (lf 3440987)) (node (lf 14832607389) (lf 46734412128323) (lf 15638241449) (lf 102266661453876)) (node (lf 1035927981531660455) (lf 6107619411) (lf 132507192107217) (lf 138553095848026)) (node (lf 3959873587) (lf 122610245001371) (lf 1024097) (lf 3959873587))) (node (node (lf 47832447000599) (lf 4094124077) (lf 15369789635) (lf 3359091)) (node (lf 6509830169) (lf 127008023109831) (lf 68726792478821) (lf 119858981978166)) (node (lf 102815948431523) (lf 102762974726248130400632852) (lf 811091) (lf 139653412798566)) (node (lf 93091568025198314593222676) (lf 123709890977997) (lf 3244301) (lf 93091568025198314593222676))) (node (node (lf 101715094462613) (lf 1135011022429913244) (lf 130307766132933) (lf 3408255)) (node (lf 55528894275619) (lf 6241755205) (lf 139104127590605) (lf 139650460008506)) (node (lf 12685025453) (lf 119311441748167) (lf 7986798679) (lf 12685025453)) (node (lf 93696104703966975552176150) (lf 9298154428528259072156) (lf 3408169) (lf 93696104703966975552176150))))) (node (node (node (node (lf 1597603) (lf 105015777091735) (lf 69825498701911) (lf 3424565)) (node (lf 6789122479188201341064) (lf 8523341879) (lf 1044961022799544484) (lf 102264782405656)) (node (lf 125905424130211) (lf 14027432133) (lf 1957999) (lf 1867876)) (node (lf 8707709976289488486564) (lf 118211661586583) (lf 1900728) (lf 8707709976289488486564))) (node (node (lf 1812127763) (lf 31339638497305) (lf 140202699612319) (lf 3547567)) (node (lf 981871590655615122) (lf 11806195463340117327904) (lf 1908841) (lf 116559507521576)) (node (lf 96218610196643) (lf 16040845519) (lf 140203773485263) (lf 123159664394326)) (node (lf 11216124826914795126824) (lf 14564368537) (lf 17114579134) (lf 11216124826914795126824))) (node (node (lf 46732801187861) (lf 103916399648923) (lf 1013431976714764448) (lf 3391845)) (node (lf 10805829783) (lf 116561924366530) (lf 13355938164705535475754) (lf 123157382692916)) (node (lf 101716705222821) (lf 14295916739) (lf 132506789224625) (lf 131956428636256)) (node (lf 12550856883) (lf 999919527894007962) (lf 3219847) (lf 12550856883))) (node (node (lf 118208171548823) (lf 4094074909) (lf 15772442819) (lf 3539315)) (node (lf 2885984291) (lf 1663051) (lf 132507057873069) (lf 131953610063926)) (node (lf 129205167055019) (lf 990910679573217476) (lf 1728691) (lf 139654083887216)) (node (lf 103916265447589) (lf 121510733455517) (lf 3490067) (lf 103916265447589)))) (node (node (node (lf 1245321) (lf 828762948696850582) (lf 123710025195727) (lf 3359031)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 61029942616103) (lf 119856968712216)) (node (lf 125906229469349) (lf 15906480325) (lf 69826438324327) (lf 2064508)) (node (lf 7449468967) (lf 972895731106496662) (lf 2072701) (lf 7449468967))) (node (node (lf 12013707411) (lf 12416639157) (lf 8265145767599913156766) (lf 3490133)) (node (lf 12684861595) (lf 13624729795) (lf 132506789404901) (lf 125355600674856)) (node (lf 127005875314855) (lf 123159329751244) (lf 9372026984762366017742) (lf 131955757547606)) (node (lf 97318457409704) (lf 52232909840411) (lf 8523849825) (lf 97318457409704))) (node (node (lf 117110136316053) (lf 855787295844221098) (lf 1859683) (lf 3359079)) (node (lf 12819095707) (lf 125358554316997) (lf 1071986469458690218) (lf 131953475846196)) (node (lf 8560118009301034107016) (lf 14430134419) (lf 1085498367919390896) (lf 128658162139236)) (node (lf 12550824083) (lf 51133398294605) (lf 3514795) (lf 12550824083))) (node (node (lf 819742003801809042) (lf 139100906021045) (lf 107598678076773038304280612) (lf 3219847)) (node (lf 11476983971) (lf 120410282221763) (lf 139104127639757) (lf 116560715481146)) (node (lf 1053944579064430763) (lf 990910679573102740) (lf 8389566517) (lf 1053944579064430763)) (node (lf 846777897163571348) (lf 139103322218701) (lf 3490073) (lf 846777897163571348)))) (node (node (node (lf 1679517) (lf 3825655861) (lf 140202833862871) (lf 3506487)) (node (lf 50031738707987) (lf 140200551833759) (lf 131407277777095) (lf 128653061865496)) (node (lf 1026919682362613922) (lf 14027448519) (lf 132507192090831) (lf 123159530176596)) (node (lf 12819243183) (lf 53332287348821) (lf 16980476092) (lf 12819243183))) (node (node (lf 14161207443) (lf 12416622745) (lf 1843297) (lf 3424599)) (node (lf 14832378013) (lf 15235375299) (lf 15638257833) (lf 138549740404776)) (node (lf 127005875364007) (lf 6107603027) (lf 9372026984762097385646) (lf 125358956118106)) (node (lf 3959857203) (lf 122610379350219) (lf 1040481) (lf 3959857203))) (node (node (lf 954862087250813074) (lf 855786745484361882) (lf 7181459523) (lf 3441003)) (node (lf 14966841503) (lf 118211393151171) (lf 1941613) (lf 1490998)) (node (lf 96218878664867) (lf 1744981) (lf 958547) (lf 128658296356966)) (node (lf 93091568025198314593337380) (lf 53332555767837) (lf 3227913) (lf 93091568025198314593337380))) (node (node (lf 1253401) (lf 139100905971869) (lf 128108474425541) (lf 3506557)) (node (lf 8338730055520019054755) (lf 981897982156300482) (lf 132507057823917) (lf 126456320278586)) (node (lf 12684992683) (lf 103367511432038939215151126) (lf 8523800679) (lf 12684992683)) (node (lf 1499191) (lf 9298167940976811344076) (lf 3211559) (lf 1499191)))) (node (node (node (lf 1433759) (lf 3825655833) (lf 122610245099727) (lf 3440955)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 1071984270166999206) (lf 98967321215016)) (node (lf 56628540153895) (lf 14966972619) (lf 132507192058031) (lf 131955623329876)) (node (lf 16040452267) (lf 15101272279) (lf 14093884494345342271550) (lf 16040452267))) (node (node (lf 1220629) (lf 11584834534455804051498) (lf 123710025179297) (lf 3342685)) (node (lf 8117414157133615939732) (lf 55531042021443) (lf 16175145129) (lf 1474612)) (node (lf 1384489) (lf 5839151171) (lf 132507192107185) (lf 139652607492186)) (node (lf 12282405043) (lf 999920078253867210) (lf 925793) (lf 12282405043))) (node (node (lf 47832446984211) (lf 8389107771) (lf 15369789603) (lf 3391859)) (node (lf 123705863954585) (lf 117661570228418) (lf 68727060930661) (lf 123157516910646)) (node (lf 129204227498147) (lf 102762974708232082422267924) (lf 679987) (lf 131957099724906)) (node (lf 103916265447603) (lf 139103322218715) (lf 3326221) (lf 103916265447603))) (node (node (lf 119307280507029) (lf 1135011022027194524) (lf 130307766132901) (lf 3441023)) (node (lf 29140078370853) (lf 14027432139) (lf 139104127590573) (lf 1736788)) (node (lf 15906250925) (lf 119311441748119) (lf 7986798647) (lf 15906250925)) (node (lf 93696104730989123407757334) (lf 9298167940976408625308) (lf 3522857) (lf 93696104730989123407757334))))))
set_option maxRecDepth 524288 in
private def p1791722 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8439b86af0afe047c22a87b3042e2122443c6a5044621843844877868621da441c54311030cbc184859490eb21d4358c0250f421ac243ac6d5004a0a5c358c42b0b4d18361ca859509f215d412c85230a42145440a86890fca011405781d90d6218343818627066e0f2c318835c82a7054c37f85950a7616141ce870090c3040444187fc908f21841c94361800a001c42f41538a361454383877b10ea148c290850706c21c7438d80250afa165406084d70a7613e43f28585015209cc05783950dde06dc3588715067a054a358c791056b0f041e182b505f10d8628d85150ef614841b086b10b291dee22884530ead1ac643e84f9068a0db443f87e50c9702bc1e243618a0e146c28a852110ea1654440887d0a76148c1b0836d06de158c2b383470692192c384466d8b0220ac42388428c97161c1d183a7072a061426b87e504e605bc381857d110a15f4331865f0cb619cc32586530c6a19b4249811b00121dec3db466d90161a2438282310806210c36b41538ac2198c32f865b0ce6196431a84c5098e1024174815102a50d8628d85150a4221d42ca888109f214ec26b82590fca09cc358857d06c216120a9c1530bb5178633685e086c30aec0e98361110a198c32d864b08da0b244058587000a001c156823110bd221637681b70ac11ac615d81d30dee16142c381b706c208541648005000e0ab42b481d104621ac4405810108da220e30481d6910321f427c8333067a0db43f2887f015e0f14381487f85560be243ec0b90fc921ee2b0884706e921d638788750ae61c1a43cc7f90d9121d62ca85990ff21afa439c5950b3221cc43a87e5068602e443bc39d06d121d63fc86c290e71fe43604871836e075a316c35b0c5a11c2437c79b03f121b60da879490d7071c2b445cb8b9611ba30cc6270c3121a601c80a490cf1164432c1bf0ad1218e28d85a290c30b8400280070566217e0e8856890bb07142b4462f86860e2a305c62f0c16076242bc4d910ad216e02e821f10860a1c42581fa86ab000c003835490b309642cb485788a611ba030c1fb00c207e22f2c5e5003920be00280a3105d21560e0825090a706d40eb446b88d615a23fec57302021eda307c7fd0c1d200e1d0880290a301140ed484f823e1584426c4930b93172432f46138cd6184a425c6390c86185a042c085010600f2424c1f90cbe19cc308446b8006001423548478c6a19cc32f48438b02210a422c5751049210e02e83768c6718cc0ec484184b2075a41fc33506b518ce3198602907b0d4c052483b8462083a41cc2350b0d20de19a835c906b04d42524833826a1282418c3df0b3120be17c83c68c9306f40fd45cb8b961922416c50f092517b6307867b0bd920ae0de85608b8b19bc2e245db8bb60072414c1b503f5010e02181d88fc701143f145d98bb2004a413c4010891209619a85c3808a0d722e0c5c30b810bae02281d882ab05440aa83b30762024e049809705d60ba43bb427d85560c04166427b84fa005413d4823868a0f02410c5990b2e0fd43f2481f86160c1c241481d8a3e04cc24f480785ba201a282c31100360fc4282481b861a0b1a40cc49d102f128428f8138902b1c14409c39f0e01204618682cc901f147c2a8480d88b2121a405c70909521a923c4c3eb0f111ea628f87a8901306ac2a841298252083a403c51d093920160c0801a900708dc2c44801846e161a3ffc5150b451ff633d86448c6f19ac31b46338cf618ca3fcc27704ea1fe23fdc45b0ad11fe627c801a8fef0aa417047f5845e162a2ffc0a304ad17462e885fe8fcb13e43f247f3864a15423f8c4290fdf14ac2d147cd8b4a1f342d347ed834200923f5c4b30b091fa62ba87b28fcf08bc2c446058ce61812323c6730c8d1f9627d801a8bdf190c2f745f38cde17ca3f1c33506bd1f860df822f04191f7e2b087dd8c0619ec32e47db89fe006a3ecc51b0b491f5e1cf85848fab0e7c20b844b071a0e441a6831705c119463b986028b93172432847d3882e0e323e8c34507b60f023e7c5d10c191f3621587cb8a4600922e7c5cf0c5d18b6325865b0c5919e6317860b8c86182a315c6730c5518262e686088c3719ec33c45f988420e4a0eec6690bf107560ea855903b9174e2e9861a8f9312c42c247c789d2165a3e2c3750b3e1f0e31b866b0cfd1f0620c844a881315f419e840905aa0dd23dfc2970f7b0a5401247bb836e098c0eb464f8cf6193a3dcc30d00351ede228846e8f6b0ea42c447b3866e15823d2c3030f491ec61a1839d071913de2438485061e13dc00d47af890e121418782c68f5b0c943d347ab825612dc25047a98a3a00923d3c1a500491e9618285948f47056412947a185260a44012479f88be15a23b8c5210b450186030805f0ee11e760fc84930f3718543ccc65b0ca51dc609081230ee200023cbc0a3078117362e6864a8f2b01740fd4793823e07e23c8c4270f1f109401247758002040c3ba478d86a61e2e1a880088f130fa400d478784e613c23c2c27304e2006a3c1c1cd0f03073c004477f899e13540c2877d860a006a3bdc0f901ed178e178801a8bb7178c2e3c0130b8e176a3bcc509092517062e080008eef00043bac0130b8219b42ec47738cf6183a278c4f109de006a3b8c01d0b8a19bc2f1476f8bc600722e5c5cb0ce91db615682ab09991dae1a6834f0011) (ReplayFast.packedGroup 6 0x1906011831f09aa19040b5482d88aa15dc416485b90b621ce3b184dd0ea921be06880a490b71d8c42d875490c31dec26e846c90b7114c23644db89b61d7c26e87508a6f0c9c29b87bb803e10ca218c469038615a2216c431004210b233dc0d500e1137e26f86a1043e1a0226fc229043a1a1226dc4db09be1d3a339c68f00ba1b72337c36b01760d9a335c1c5069215a2025c003038a012a334c017014918b6076862c8ccf04043dd46658dc208cc349404b8096198e0f881ef0302045232ec1b7044604040eb46438392072c0044641899a05e426a462d82ea044a311c4a90c59004e31180128bd719042f545d78cd2175a2fac66f0be9189e335865c85d319cc174461d8ce618722f3c67b0bcd188631386208be3189c2f840298c8600a231cc6430c71158633385608cc319942b0465d8cc215822f3c65d0ac1177e33185608053179c01440138bbe004a2eec5dd002501862bf8060909b160442d462d8ae6218201dc5710c5900e601c803a905f0d4c41746538392194a3fec4a90ff92076232881c8f7715bc3dd47ab88ca1eaa423c30110fd20fe05e83ff1067006413f482b85e60efa3f4c3270632154232dc54b0636154a32cc2a90941181e32d86588bc319ac30344e589ca139c00d401d8bc200723eec17902d9064620b85a6831f06440c781f8879b0f3438a45c58a960c2c2a840018b8a00023eac05d0d151f360ba824e8f7b128408d81fc8f670d2c2b4479d897a161a3bfc33d0e2911ae12b824f015e1dfa01dc03b08d51c6e0de828904811ac6358857b0b021cca358c6db0af21baa32fc75d0af21caa329c135042518ee00b80150a01176e1a283e50b32208c14ec3bf030a02bc3d2801a85370a7400f829a8b93119441943f587ea0fcc00d449187de0fc400d43b3802e006413c43b1872e20fa189c1f103da02e402a425d86160cba0efc21d037a0a0c0fc4153897e20e204ac8850f9a22140ef8523032e168c20b888f097e1f7438481df052a02542bf86d6812b077c14a86d7110a1e8437688850fba054c35882810f42077c0c48523032e0a542d18401082e223c04a81bd04ba1a92174c65f0ac1097610e811f0fba077c0cb85230b46105c442888f1106153c271877b05021ac40a9837103f21844339865f04ba21cc3f280bd10421bfa12ec5710f661c0a04ac4a70972220c39b86e10e9a1bd4357854f0fca06f410e857f023e138c43c80a903f21d3c2cc88210c22185422a83c90e3219cc32d83370c3a18ec32983b302aa0ec42498095047e0c4c174825d0bb5077e44287a10502054c3ee802508560a5c06480d30b461ffc3ea85071102077c1a682e107220e842e4871b0922129c25c86e10e9a1d3c37a86930d5e08a40de857f023e11543ce449182a61c6c2c3823b092213cc383471b8ac612fc2c382350d921dac2798107090917260a985c9097e161c11a86be8b932214012842b0ffe1f743bd80d303be0d3417083910742168c28387b1052e1e84140880b0b921bbc38d86d90d161a9c11481bd0afe047c3ce45c98fba2214012842b0b461ffc405877b0666141c2b887090dda1a9436b857f023e213441544918b2e154c13a81ae83bf10ac2d1850701a61ec43ff8297110a1e8414086b10fba211c1c6839307420b443fb82e1056615a40d987e90b2e078c0ef860d0b0e129c25f87070ef61c243de86a10d561a9c2bf8571092217243d947bd90de1b5c11487bc90df1a1410e87bc8fd3141c279853b0b0e085411a87070ef6202c35286d70e121ef62bf811f10de1242358c88508420d2c2d385a30ffe148c01280cf01a60f041e3839307d222520a9c7dd110a074c0a984210696169c2d187a10a46009414b80d3108d054e44287cd0fba1ef435888850f42224c0a98395073a0e842cc8597079213cc3a687370e9e1bd444487190d260cdc22a81b7008a0d74314867b0cba1fa42bf87bf0dc11f76442851b10c61fac25985a508560e043f684a28f7b221427185150b2e16943d087bc8d6322143ee839d0d62224a3eec8850fba1ac635888878a46212614885a48fbb15cc4498849074212fc2c3821504621f72442c4290ee11f7637f877b11161c2437687030dae1a2419b825b0afe01143ee888490eb06ac29185509093224c1ce81530b2e13cc27184d71092146c43184b30b4a0e042c3849d094611940d0820502712126444880b1092225c3b888751016221a424c5231092169244bc42b08520092449c1530b2e13cc27184d70fd6161425384bf0a76168c2d28421085210ac410802510932224140829511162124443c88704b61bb2424c8890dea096c0db884882a71ef429185210a2a054c449842106960fa42d38025019e034c1e38393112b0abc17c489382a602f43de85210a46146c4498019004a10ac2d380c901a61f543d883f89127054c05e81d304f1224621580248c1b12e424541538f7a148429188750b1e0dc42ca84f30a76054c2c38585042a0e84306488d852e169a43ac1b7036a21d23eec7dd03b1220629e88808f7b168c2d28417085210ac44685870b0a0e843de82310532065c447c54b0aa213e419747bd83a61ef411d488d8b4a168c214842b082e108425384b3097212fc44187bd0502096414c81970a9e135c2c984e310fa21dc4448849111706dc0da86d4911315d42b987189093221c3a6874f0e32)) (q (ReplayFast.packedGroup 6 0x158416a82d30c3201824a8c2950bdd253e214893d8a4e168a2f7c5290b490d760d2853280f306d419a805d008a0e6410d87770c22185c31585ef0c720d741e480788cf319e43bb48bd81a61eb2436c1a300492186036838c8a1312ac2844633836a18ca261c4c310c114c610d886c8a5f15cc45e43fb8a5e008c29843f787ee005c1fd45098afe14222e6c1b70b99182e2ba860a86bf15d41af4633843618ca430c56b10c121462ba8850836315ec0d8486d8b0221b2481c223120503fe11180fe8b8715d42e142278aea089a320c3270c8104b628f812c91f315b447c49018af224020dcc573037100762ba801c915f15d4457413388ca04ca32ec5730cb92496234892492570c7449e447b88f624aa484c0ed1211233e01988ce920b00cc4824853842e214a32cc659058d0df61be8584929b20041d5494b81d612824a4c1c7051e082a4a3c1bf062624cc001820e928b011410d81d881e303c409c494381da0452324c26f0b3517e61a585f88c030a0c32441a78c02069a468c1bf11a125061a5886a927f03ac08a493d855e0b8249dc4e30b2924e62588586926f0a8407782568f2b087c2b6804504d206d433c87948f2f0d4c3cb4795850e1e5249ac2f5077d24ce0f8802b06250ace15982e09263137423742cd855a0b32497c0a3078924b615682c892570ab4487492985d218443ca4927809e0da2413c4bf0462161a32dc76d0cb5083e1078827041924960b484d2924307c40f680b9124109b6135826d0035248e0e1845f03e207b4242848701720c3c490c185003521161cc8844923f117c244491d862202f400d491b92320fc424887e504e2165a48cc5990b2a09cc3f244b589e209dc2cc412d896a04b424f491788ba117c0044915838a002221fc345087e208a33dc349068e002201bc0370cf5244e0da821703f1015e2b3820b041e034c03840318062015a451c0b900a5175603d858103f207ec08f805d0d29050e36785bf0d8d01ee39586f10afe228a006c04501ba06e4081807b028617540064911817a02c4129490f861e0b22486c0af0149242e13a83f4921305d40b547758162029a15fc1ef03e608d408a40db85820afc3ba407986ee036c03c41b981fa06e40ed490780ba01e2482c0cd00e114f629e84488207099408181d49207096c0db862292030cf4205837691ff0cf4201837691fb149c21285aa904f068409d40db81b6209a47dc399108523e619b83d106b903fe13280ff03ad23de25a849e91eb069415048f382ce0a4412b48f182da095207dc0ff01f522b62ba8267115923be063807491db11543304825897e08ea305c0450732182c41248eb8b12161425e823a91d30d141b6484f83f619e632881d88b9b0cdc33c44ad895a173233cc0450cf114262848455109d239e20885a683630a1c0fc414f88361dc20a6c14d029e06540d848e58742238e11c85888c6715d419a8399008a18cc42148e1873221323bbc5810f2913b616082bf0eed10fe18f83c481cb033c14c40e381ca038421f80c90b4d032e06580e289d713b4275801a91bf09d413b801a8f73165c2ca827504ee1ee2402c5970b2a121405e880491bb18642b048db8b8e0f942cc859504e209cc187801a86bf0cd41cc80450c160d7a46cc25102ee095a3eec85504aa06743ee4857821e12122e6c57308a6173442b48c787da16542cc8185118e006c18588d7888a113406580e0918f02d405c88c691ab173423648d38606006a3bac0fd0ee90f5e23083d691a308bc10546798aea098c1e881d90cf20d72467c0cd00dd2336231846500111de622a877891970e3c19187f69193173c33042eb844a0baa463c3ed06de11342238319060e0cc2462c18504f1230e223844b06120c5c19848c185520b2245fc34507b60da245ec4ad10af040442b47db866a1bfa2e6c5cd0bbd025e27e87da80530cdc0db8041012e00a245dc45505d1228e08f88808edf0aac32dc301059118b61638488844f089c175426184c20efa2ecc48907ab18b4269426181a20f12021c1b704c2010a1e6c3d507990266061802701310bfe17f832e81f703ec3bb433b86960e84451401d867601041ae4001803a00043b745d788a61b321e9c7e50b2d0ce632d832e857b16642cb84ff0f1100062ec82bd0001050e1e985c3023b0ce419d80008017175c08e800b028522e619a8732916f0a0c37548b58bce191423742bd86720af41ad48b388a61c2a458c4530e5922be0db8261115b011c0ec48ab88b613b424448a988b212bc242429d8b32165414e83c08bb713c42cb45c787ca16642ca8185068a176c2e384e909fa006c05780b9078a0db4325c31f108d171e1f285990b2a06141a285db0b8e02e400d87a5078a00b443745c7830a0d141f2836d061e0b2400d82ab0c950f5e289849c87a70f5c1e985c6914f0cdc37f45c38736170a452c39d0b09228e034838c9143207c197489f823e20b244ec61f0c7a055411f43f9817a0fe244dc705072e1bfa44cc32505bd225e22c84b10939223e0de888e8bd30e9c2e0c2330b11012602485c10bd122563a0872908061cda449c2330b0d223e174867c91071b1420186c28cbb096c32e44059106101439a840b0e4d101620284070e49220e3a5873308061cfa440c1bd03f1056e0ad84d088d705a4235487f833e068c07b41338266129243cc4e50999) (ReplayFast.packedGroup 6 0x24bc004431f804a0c7c497c353125d15be2b787210aea1b422b7c56f0ada1b024f0c39307160e8446749df86020aac16349db8db601ec35449bd8e8e1d0c3a286df0ef21ab2125c24b0b2a27324d7c1b704b6090243bc0230531092e4d78877016612ec051824b13792766287859e93af0d142b449bd868a26f243bc59510ed273e0df81f090ef273c4d78823068a21dc3bd83a313b121de4d78823139e0a7c4eb8197034a008c1a2887713b627664ec836893bb16c43aa49db887a153a43bc43310ee276615184ba93af26bc1a2802313ab211c1df49d385520b7a4e7c9af0976033c4e784250b4210444e88025032e153c4e549d1860e0cba4e7c9af138b0d143b783be9387092c2b44779823e1de24d7c9af04fa02cc3c683c50146092c4dec009055a15a24d7c27d0932091413e83c506a20b2a334c70f0b5e1c12151c02d0545197e3108560887f16ec4dc424585960b3c0028668816702cc32f8823004a10fc4d789c5048926be22f84811385091621f80b30cbe208c0128291097609142cd8197034a001c4d7887390e61da42da876490e726f42dd87668c471d5436986eb0d721d7443981b5043209a431149ad935a1bac2bf875c935f153c18382c8887f02cc32f8823004a06740d289af08be12042678847097610fc057859b139b12e44e5c70f139316ec38649c787020b7a411c0d7019e208a26dc2070b11136626d84d90ea524c62b58930935f26bc4e2c469137526be00f865f000e000c25d80a5002e0b2232fc0b3000e197c4d7845f0902270c01280a101ae0f0c42382f1058d270e0e681a11383058c07b49bf852600924dec5ad136513663b084d90ec9197e059865e937706940ce84ce935b15dc2bd86e292fb26b43a985710e41197e00382cb058e117c2408017060210fe21f849981ae033c1e1443f800600943f680a5033a0f142b380f6854702b405240b38932197c05982a3087d05be00a816e85470d1401080230546216e22f81c90ad110fe01084990166001c00182c9002e029421f447192fa216c23885af0e81197e0598345084a0efc176c3210b4502ce00389af08be120432f82ed0c590236045808d01660162249c455092526e638f83350e5d25ce4b986ac8cbf26bc240845f0932008400380030cbe18b400b80a50786103c2ca89b189721dea3cfc6f1066a1bba32fc9af0902117c24c8021000e000c26180a5002e18b2261c425078512660e689b1068a1e7c4d88499000e0b2400c8301060e0d141df8327097e008c0d7854e88e31d344be847109861b3408086b28937126c32f87329363126400384b9059512660e68499068a1e7c24c843f048a166c4d889b9081e1dea4dcc499068a001c1df82ed059126de3a9875b0d6e1ba43688141836a05024dac4650ad112664d889af0932103c2ca877b936a1c3a3a7c05d0d11197e2bb865e8e9b1dec3a784550e9926d64da87670b5e1d1a4dac5ad0b721d2a4d9c5b10ecd126e2be865e893326cc240845f1362073400382c709360c0449283c307f6093424c80f69367001c1a583bf05da0b1a4d8c1cd0046001c14784251362117c24084b1097a15a409e834501ee0b1c1268301078526c621281cd135e0d141df856905da24b24d7c007059526b62b5856d0e3126ae4d585810afe1caa4d5c6db0afa1b8a24dc48108be073400382c706020c1c1e18329049a0b8c24d80f693530c1c163493586a224d24d3c307061a11324d2c27509f6165a25dc345087e211c1e240b987ca0d1415e859509d2025c05780b9087e0f14423836c82e7153c2a4819302e612ec0d749a3820e1eba2d5c1cb004a04dc2d549a18796170a4cfc5230b4919be14b802480a70dac3378052933b106c2d148f78a3623da4cdc2db00110a36145828d0049266622684150661265e0cb854e932b0c9c06b87a6932715442a4817f035d264605a80e0931f02ec02a498d8626015400a8114891f0c5c16f418d831a03a4247812483df221c2d28521004901362c981ef009a1f922f1c3c1077e02742f1498b86a600224c4c4c11001261e1ce862e92170fb42cc436f812e11f405c836e8ff320843fc859712161652333c52f0c12199a4c2c5990ff216524c1c65d0ae611443ef4899893e2264250416582ca00924c0c3ed0b2925fe29685a492fb15ac2b786c892f70c9c01245198a2e1464012477584aa093c067877492f3138c26843e387ce0f8c00d493188a624c24bbc8df0b2e060c0f949758b4a21b41094857821e215c2438921861e24824b9c6df023e1d0a4b8c44708960c24198464d882e06442d182930f5a0e2c1c8834f00dd17e60c2818303e91746190834b078e17e41df8033816200ca152c02b00dd050610c811f0afe12a42288573020211c4322864d0ee617443e781f902820a940eb496f834604e23e9c39f0fa525b61f183c492d7134c266819f02d525a6266896909a121e628a887909a216944b4c469033a05aa4b3c3e907d6237c2ed44b5896a16524b2c31d055e0bda2d5c06b0425033629685aa806703340194963816603824b0c3310889257e213802492bb0cd419b86c308421b124adc39f07152566174867d0b3d255e207802492ab1b3c2d686d292a71af40de86ba917b0c0c17c487b81a60a621e6c01507fd00ce01980a485ab169c45e85a285a70f3438b83d10e69018619a839710f6))) (q (q (ReplayFast.packedGroup 6 0x158c2d385a5084a21fc299436589620b2a125c5670ac6092a0b4c16904ad0936059807503821254126830d06ca0f8c13687cd0411093605984950c920d142f783a500ea09343b787bb0cd319a4388481b838215a23ddc34504c21094324808913950e9624a83a3117e01441a283a5016617bc164830711ad17be0e085b8892b206c24a424b804a049c1254495892a0b2a098c0250262092a29bc0a108260f0a24ac0b30c922732125c9c1004905ae4928008816702e4059824b0b2902ce24a80b302d6145e259877a82d702cc2f783450172125429b88230ede005c00c830d10d20e741df83c504c221bc21980030072008c28b816a8f1f008c3dd4537816617bc05c84950ede0b2400b8019061a0d14434839d077e0f14130853710de10cc001878f007105ae0b584d090d30d141668368816717bc1d188bf017202cc1a2876f05992046194820e8bdf0b2c05cc5ef017217bc40d85948bdf12e424a88728b7311dc2b4449580ea17bc2dc84b10ede0b241658017061a0d144348569092a16922f7c5c70b2a165c18688110f12060423b862c8b7301d447785b9068a1dbc164824d002e25b4213842510de00942f780389387169421384250f9516e603a88e709721c3c38685b90e0926c636b88f18e161de435248ef859601d423b8481097218b440d89df002e21a42b485a70b4a109c21288f111de14ca44dc89b0e01265e0f981ed046e0152434c567078a0984434492785c20e420efc11f03bd0e961d2892692f70c8c170496986a6084a45bc8b70df922e645c872292af104c4ab83c282e705cc2674957818a1122115c1bf045607b24a9c0af10d124d639588430d29245639688430d2d084e012821300111f8e38b87270d8e1f8c34842138ace04c410948f18ace21fc3c648ef93be133401248b1804a04cc00444cd899a067c269478f89a2008c0b5465b8e621c8436887e30d35027e04f80088117271425d808b06d1190e209895688630a1c36a4329805600220afc46902be134a166c3bf01160f12047c88b12a5022e06882a28097023c02588ef011509363b782c9061a0efa125c3e5102102ce1ed88108113267c012407581660c3403a82cd06a20aac156824d04fa022424084b910d60ca412584310541143638685ad0e1d142e321850d0a161d5a321c7590a1e1d7a218c78f04e221ca125c78900360f843bd408980ea0b34126835104fa0ab415580b304960f6c1f280890ef60ca61a8865b0c85022603a82cd06a20ab4059824b10d60f8c126827d05520aac19482a1097e065c2b4811701110ca614884310cb6168c18d802485db103c19442cd81660c3403a82cd08ee1204316834505d9045e0e08116904712e4164478f833a065c0c3476d8516071c478474b878e02c41ff424d855a0aac1a884d313761db412683c701ae25ea32dc2910f1d190e4e183c68c830584269443185220a4c01284250a420ca213ec0d704f90bb63c18568849322c43944117839a045a121c7310da21ba4298869a8413070449a40898492090c0c3407581660c341048477090201d44dd808905da12e431683db07ca1dea176c0070cb60292044c075041211dc4dd848101660c341f380a5097a18b4008834506ca0d8c2b4864305da0a6443d80c9011223aa1f3c3b70b421332052c35101490bb62b484311229029600282f5014901d6104848101660c3417680d700ea0f9c320840f07c20f7c21d8025003606740cb818704f61f9c14d464181ae265a1f3c4b9081a0ed61da85b70b6a1d1a1dac74b0b7e1d9a100c3e10035032e06b841f0fda00940d284a480eb082403a8007000a0bb406b80b3076a11dc20884250ad21efc01289d103a225a43dc89ca80eb02cc104882307b60f944d880b310460d8c1b283e704120f6c17683b508ee108425e8589002215a410080d7019601d2176c0b305da00141a8864093d31bfc2b6870e93cf02ec05e81f285db0824059882307b60f944d880b310460f9c104834508ee09f42b48869078e0bb442349e58de2017434349d7834a168a411c81b016519ae12f8720841302cc12583db0cd6208c06b8209132f10cc14fc023053d0826059830d1182092c1a28363071e19ac49689d704120a6a4b4c1a5132d19ae059824b06c60f6c1a2830d1046035c2d08421084a274c3f689d1004a16240cb82950a9e0b240028007055a15a425281d1046a130203ac56900ea19ac01a882a80eb002403a81c31057022411d482384960d1405982cd000a190615580a4859b02cc18682c8814b02941e3427d8042033c42383c6849702cc18682ce82b7237c42f40a58162033c05240b38166092c0ad882b08ee26ec13e82c510460b3418f800884fb19040ad824b13be09f249ac26d03e520ae0ad864104961dbc13e464182b6092c0598935059b1e5c004427d932a13342688563049a0f120adc15b04fa0b140598823049611dc4dd864113760b34004427d8496056c23b89bb016609f432dc0d70c831904012427d8496056c23b80b3126a09f2166c3531056009213ec9df13ca0b1a0adc15b0166092c13e8823138a196c0028025064e0b3232dc0b3049609f441183450ede0f140528017002a24b44b542cd8cb625a4164415b8496069432d815a84fb09f424c815b004a1e341df8641064e0b344b4c01912d1279600c896a82b706940ad896893c7) (ReplayFast.packedGroup 6 0x27144e6c7110b661c124e2c9c5097e1c324e2c04f0982270441883df08d616524e1c6a512061afa3aac7550b6e1d024e0c71112af16dc38247a38e4616dc38b45f9809e0f344db83b4879b0f7c418859511be0c141858957079907b624c87a2805f060c2fc802f03d926de4d28789130900be0178054892b26ac24a879b13b51a66305868884c3098433a417b869605ea328c6510cb917462be870085e30bc434d44798e5e1c7c305869888eb17442d341f188f211d40f8498b8b4e168c411c9510a4e19ba3d3c34507b60e8c1b345d18b4621dc1ae417b8b4e17442d18823129e1e9a03ac17b02fa07ca027c70f139201d43ff83648097013c11b83a7009517061d485c0905b03ac004407580ea0d92287c70b0a1e1c423edc71d0a1e1c8a03ac0750a771c3c062c5bd0e0901d62d1853b00ea03143c3882d097225f43a684bf0e021f6c3768979837a1b5a3edc9ab0fb625ce2b0896d8c3209324b3c34507ca0a722e8c5a30ba2169a31fc4fd07d21652062c5a30a8203122e8c5d106b900ce1df8033078d011e023863e909f017c020884e92ab0c8417c47578dce077c35a46b38eae1b940ef86b292871cb43bb869690bf001c22e885e92630f7c2d1815f12620d4c41885a7121a250c1ae49318b460f7c498494386420f0a498c3bf06420d742d34877804221da492c2830eed23be36f86d90d76170c34248e98d92114436543e184b61b3a0afc021003e14ca04dc4eb09920f8404d409f878e057c04f409b81360f0a2e8c3250ba11f462d387b7834a19ba1e6c01706221e8a178c7210e62211436842a386a60f320b9c45b0a2a138417887b702e503161ed87d111d2112406282a291af032414c48bf86060f1a1dbc19d12f20edc49d489f837a0ba243cc6ff0e021afc19a87cc90df00840118521053216a2434c5a30a7616523c3c34b08421e1c28b85a70a46208c012482d8a2e20b242ac1bd048120f614a85a4905b168c2d385230cdd208e210839381a6033c1c983c690230a4423480088f6f1ffc212832e85e3005c00c82f080a3005402847878842168a178c01b05e221e231fc04101b50b361f283450b32165413788df061e0c1416688e888db114423644d189e20fac3c3859888db1edc06d846c87b3259c25a4013802618fc1ec42ff8a9e0bfc268446b8a8611ac3f247fb833a09423e6c1b70bcd1eee31488448f470efc41e83c28f0318440fc44bb87ca208449d85950fca21f405784bb11d11dee0e785688ef30d141b3474b8de606dc363446b816a1122234c469039a11aa1e6c1cf079905d60ba89428bdf0314055c0ab01c116e6080893087ff008420982b483e306fc24481f108ba117c4084051868a01441ff426384c606dc11f40b988fa02e22d6c2f9125d145e21287708a1b09c43c44481823e227c0da879b03610ffe1f1836c813b0d441e083bf013a0bbc00d43cd81461e5c46c8251078e0f8c10080bd06060ffa100c3dd04010e4e495839285af00641e6415d90aa09540ce816c82b316c43b0408b86960f1c051815d02b2002416b82ce80eb16e403a85a70172022c186864907b60f9428b42cf86a2009405083c681731434045830d059e16e403a85a7011602e41ef850d061a17bc1da40b9890202e415583510a1a16e4045830d00ea16b4473874a8c830084063c0c712e116b6045830d0a1a17bc4394509850a22da24ac6a90e561cb436d811f092512062dc80750b4e12e424084770a1a16e4045830d097a18b44ef800506a20aa443583c70162006c3208779092a0f7c1da449581620ffc4ad856f0e1a1c3c2d684950ec61b4c45c85088ef309b40e089968a1b16e403a85a70a19192625882ce8b73192403a808b11ce0c342dc85ef0c9f1c34325c5bf0e091926045830d0b7217bc1da83df10e517be25c82ce8b73022c1f280750a1a270c4e5450d81160f6c1f2866888e305dc26943fb935a1d7435c87630dd61bf43bc879b03bd0ab615686be874b222436085710d910ab62ba86fe84c3184c126c6ed0d4a1c240ef86d6848b067c0cd84a4816709c43d1408b816600141a882ab055a061c04583be830f166c1e282610ad2091c486408b939616540458075138619a208bc247022e061a045c59501660aac1568413081e0094266824d05560d4420984b9011609141e2408b89720e8c045424d816601d412643658e2216c438742ed87321a2213fc5b10e2109361a888e7096612fc25c82ad057621ac2b48711038216c44db416b85061bd207ac26d049d02ce03a816b0b2a02cc1df85a70602208c43940b3816616540b5824d00ea0bb4325892f078a098404e80f5084a00240e680250b72058c1b2824e81eb165443980b302d60aec126859505da192c4978009039a26d41e2809d04c201d425384b9097e208c00c80f504fe093a07ac16301ea0094435840f136e11c4322864f0e2216bc3a28973105a1d0a1b2c83305910c1e26e870a85db01d405982ed13c61dbc03a80b305da05ac3c087fa85db24941de8169839a05a2171c0a104ad0b2e1918327094905ae1a282cb068a0d4c05989df02d616542b18345090218b4183834b06ca0b8c4ef84bd0972159c19980b3049a01d44c583a507f61dec4ab82ed02621c3c286875f0b5a1d8a286c56f12aa125428685098ece1ae437581b50a1112563ac85ad0eb90e9625c84810ace)) (q (ReplayFast.packedGroup 6 0x21c04f83d9045e11d204fc09f131600c404f803311261614043817b12620eaa04fc03100661614043817b0b0e168c2d381a5135610e414c80cf09920fa41f5878907be02942ed84f102ee027c2658805075608e43258650887311d4043c0310b46169c0d285170f7e0a6404380c907be14f42ca43e18f9a180a043c031136e1ffc04a80330b0a161c2d185a7034a0a6406780870ac60ccc26683e10755036e1d2874d1356036c36c86bb0d0a0ade12d83b081b70e943a682b701b61b0c494868281b71d3412d84390172036c34a443984b61a341d8c7cd0c060baa06dc0b9109e1a4434987cd00c218a43018439115e21c406d83b0856f1c4c36082b70d150f861d2823907c1133631f84f310090f863a6808f07ab26ac4b942b791ba14c20adc7d50e25021e28b87ff053a0f1c33883e907d6021c17c87e5000e0adc0ad8596806300cc2c2803107aa0dc438787110b5e20521eac17b0627168c2d385170a460c4a17ec57f03f507b638684ab0d4904361828482820f042c491401385fa004a05cc045043619e2018c0310e1d02ae08383d481370ea40f64031817200c4055809b04fd02fe1d482370b19026e01988e70b4613740d2809b017e0a62055c10d10e600c405c80330b0e043404d82310b0a239c1d480aa84f716ec37c40ab852e168c411835d06360c8405583c90b760f82055c44901560f0a0acc5bb0e3d026e01988e70b46069423a829908b6026c241848513be09ea086c56f006202e4019810d099a224c41383d50ada19dc24d86ed0ade056437f43d588b61384241848513be0f520acc33504be13d435f81b705d6180c2f3845502b21d8a266c033021a126c2b684cd0cef16c43ae456d8b621cca27bc217043e1a0a266c5870b0a0ea411d8107011e133437786fd0d7a1b543ca8686899b097c26684f70b621baa27bc33509ea0d64308860511760bac36644f58b621a72266c5b10e45043601988e70ffe168c2c285870a2e148c1d487bf053208ec06786710ac60d4c1a889a3001100c63878709006219a2083c45b09c2120c24289df021a041c4b54031806600c4084c58511260eaa018c6ed0212272c01988010061042637689ab0dfe15b405c84cd0212272a269c4550e15042612f808f00661ffc2d185230a42169c2c382990472033c338856306660d4c1a888a100121ebc08481af0aa6135c27a82b50792164433a86130c4e115435944cd81720eac475430382161eba13ec9df099a09ee48484d282df08e42c3413d85061a12018c5a70b4614843df85a7017200cc2c38585072a168c29085230ffe0a6406480cf0cca02fc2b68030817f169c01985870b46148429187ff02a604f405f85630ace0d4c1a88009021613dc0b780f6817f033c13e83c1078e0c0c17c845d0ad20784243403184f6097c11d86710ac60d4c1a880310012041c27b8485090e02fc26b82bb0792164433b85cf06660d6a338c3c1078e0c0c17c898910bd19962de8716817302e438745f986960b561cf838d05aa256a26ec22f0b0d02e605c89c886b306f410f892481730d6401987d70dda1c2405c85f9045e097c11881f712fa1bfc26e86650e521b24357857d066a06dc11386030bce1d343ff89dc89bb00cc2c28359086e205405c85f9045e08cc4be86ff042a15f426e86be8bf31bb438487070bf200cc2c245f993560d6405c86ff086e20544be83a90d1208543388711050a17e2338c21512fa239c14085f992f20cd422882e90c221ddc36b44dd84be11440db8689008a076443c860286b30d644e544c3836e1afa1acc70f0cd2169c28b85a30a4600cc18985870ffe1d344be8359045e08d44d585bd0e2e1bcc3a187270dbe1ab419a8393837a23740ef43598cd2169c28b85a30a4600cc2c28313072a161c10a87ff0e9a25f42de87410e2e1bcc3a187450e961c9c363825f09ba15f419a89030bce1ab431486710c0608e43f1859106b20762189c34b07260092056c3a10b15015e0df835306a2015c416831280ab00b4056805488d70e840f6c2390b1501661888058817300cc2c340598612154a027c80b0e0d00ce02785c7009e17e402c84b901720f7c01940b98c7e0af42d385a3053a16541a884e9012e25541ae80af098500ce02c84b90bf205ec02782bd04b2271425e80b90b4e168c1e487890b260604455891f09120d7423a878d0aca0c84019820f042a08cc1f086bf0dfe16fc3798727036e1a6202cc04f0bf207b402c83df106216540c2846b04f224c405784c880b3016425f864e80b3016426044c98b46165426483c2813f027c2b184d28ca31ad437c87590ea21b3c328875688f316fc3a143e18d6a1be436783e1044606dc23c40878072262202cc1ed009e17e42d185a7034a02543ff8771002221a41f483eb0f7e0a6443d80c9019e262402c80870b0620aa043c589010e0eaa4c4c00506a625541e341ed8bf2013c2d385a3136e0f641ae832103da0fa44e888df131208ac23a4989809e17e44db83d90b46169c1ae832103da27444c48475045e251a0f6c5a70b2a18ec0f649d187d21e2446f81830b2d17e602785f913a20f7c418863f0b2a13a404b89db815e02d415a83c3062a11224e8c5f909720ed2035c06b041d271615e863f11bd17e602785f9138a0f7c418859508d606141d982790a020bce05780b5078611241798330938b) (q (ReplayFast.packedGroup 6 0x168c1f085a705ea0a3c1ae87ad06421342281c3110a05143610d885083bf1bcc36f81df0d59142e37d86b703be1ba2284c7fb04a913d62a98549033206ba268c34b13c20f1a1f4c34b07160e3449583e8815b08dc056449b8de61c5c34886c704b60baa240c2310f390e6e1e388bd078100361cd800c843b085c10e869e88f3085c414446d83da1c2222ec8f10e110fae240875e830f061c2cd82ef0f090fa646783c687cf0d2c1c5892b077d04a6034812887c313440b3433b87420d2c19d80691282107c159838e87b323242e143d38cca1c821dbc017002a140a0a1c4bd046a215a055c0ab0f42109449e40ab815623f40a143b191b205b21a0c5b70e210bd621382930b4d050e0a1802482f71e8401284270b4d05de0e3883a80c3018432741678b2a14342cb40ab8156073c05188f28287007c21380a1054605a400482f5059d02ae294816708ba119c17a84d480c3018405580fd92320fa41f5878507a502ae0558668808f011c0eb40dd8b6e1c8a055c06100af221c28b895f110e26fc2d340398dda1afc01c89c501b900e635f80310822126c20086ff01ba26dc1ef84b50e9a1c44285803901560d0201cc3df0b32237c3d284b50062104c11785c100ae00e2055c335034e08f4055859e81bb0ec401840db81ba087c1ac85ed120d02ae44786d680c3012403086cb015611e43ac40ab8e8626dc2de875a80c31bb403080490156050c4e583d9138a1d32055c0ab01b626dc33440db8cd205ec47440ab88aa00c42008425084e03f41f080ab08aa113c0bb80db076e1cb20bbc45102ed036e25c858510020e542ae844f004a036c372809f0d2d0f8622788e90d9a0ede06d802480c31c2403086ec874b109421380aa80c3012437f80610c9d0e5e2df870c83a71a4c04f86e0834f15c4383409f9086212c1ac406180c219a44db809e80c300c42008425084e14ec4db817b0d861b1c4ae8025074a0e5c4cf807b0502023c35d866d00c21a0c10e816f0d3d02ae012807b852a267a024c03100f6012420880ab07be16540e981a70eb216d43ae41a788aa069c274870a83a705ec49d874c81571044055875d0b621d6a055c41103a6114422a88730e0e12e4055870a80931c24376803100f6104420083b700920cfa1a0c5b50e5d0cfe38682858b6a1c42024c3df0b32074c2ca818504f202a412c84d7036e126c0bd84e311120124380833505d219f4388850f050a167a024c889036e1c4c39187190fb6240c14286a70b3e209c33f86d90bc2184c31382170eee0cfc1a08048876f00c403d83b188220d92153c5b10e6106261758692823b16c4390407b806201ec384811d076a0474228866902f61d5208ec427084a047422a844f004a069c0c4870a834f1144383418989d214a44dd85a4823b272c213842501fa11440128523133e065c08e81778ea616f43a0411d8972097207ec44f02f61d3428a893b09c60f9c2d240db8a12267a03dc07b0e1100e61e28039121901ee2e8807b0c9d012610b885303b203f4024407b8dda01ec4e040c582ee1cca044c6910b6e1a7203dc031018a1c3c03d816f084e10940bd84f480f700c406281b70dfe1094213870f02f614e40e980890e4e0094346825b0312148c4cf822501ba0bac1408295076e180c30286db01b61cb43b985d30c4a01ec489823f054e04840a8811d034d0226213842502f6022425f84f481130cd40db81d30112096c0bd8575036e0f841d8869287c315d40d6c3e108d902262c3821502f6209c0d680db05020222284c4e1137513d638384f507d20fac3c4832f0fca165c0be87cb0a9d13d60e9859509ae270a236c25b036e0bac32e8680835b24ec27185150f1206b42a5417b897205ea0b7c4bf02dd007600e846c83a3001400381d084bb152c12e855088ef16f434842db8aea2512006c575001901e62ba8078817306d405c40578696015a035c00300d507c623b81f081970b6c06544f1934a12444c244cd8a4a168c20884610836169406b87ed094a00940ce84d513760c144b2400d844a0032030c58100c111b62b9846c80f3160403c44cb8ade196a0e5c3a3118d02e62ba80b880d7072c03541f188b207c2240c223090105760e0815c89930cd447044ab803225da23ac1c10fb90bae2ba82ea8197118c06541c986a225a2098c1c902610dbe2c9836e88bb14a4408431f863e1e5a0efc57f03bd0f3619b89a0870b119441a423d847a1422179c40d0bf1091e1f2877882130c8c4e34087848e254a01bc385006d00ce0c2891c806300c4043810900660ed41ef83cd106216541d982f309e109f622d84e9090609f4242443984b6214a1fdc75d07f612ac35c4315926a1b8a15ec7130d160d6436c41098062042414ec3df079a20c42ca81850766276c13c42398b661c32084c087076a00ce0188033021224ec1ef8438821300c44db810907be20c42ca83b30fca02d4057844906560ad2084c031006604241a58439053905ee15e84f3099a165422e8789030205f430689a90aa504260198109006200cc0bd84390b2a0a742cc87e509f20d44057858707860ad411c895500460c544c9443987d20fac3c487e50b2e05f419c417b806226dc019817b0696161c14e823b07d20fac3c481ad0fca0ce619c855282f700cc05241778b6e1c9a052c3ab0b09027e36385b70da5021e01880330b0e) (ReplayFast.packedGroup 6 0x5de24183130a0501960df806502ed04ae232812b00c105fe340809f0d4105ee2c086e6821b1664086859481df03bc364416b8ec2114c3a940ef8dc205ac0774177845a08320a5c00f0295043631d88c481571164086884709060edc26840a18cba18242974051815601440508177021312cc28d858502c6168c2d2842705320684084838c82ef05dc050c0a100a203f43c841098946118c08440a180a202840b1817a82e712dc2c340ab80a202ac213842501b7009414a897e815701440b187d10b45015e111868080a305fc02883e1015501460bb817f0a2e14543ff84270822014425f825d03560092028c05702fe1ffc1d2817f0ffe10440b985150b4a1e1c28b8345031206740cb82ff09ae139c27283e3030e01441b3836d072a00fc1d3819301b6270c37641878ede11ec26a417f82fe10944b38517139505fe0bf81870a66257c2d141878976061c29d41898b461694213829882ff061c0c4817e81b71d0434986e10dea036c39441938d2a1d0c39586f701b61b8a0c4c4bb0a75061e1a283db0f4e10444ea417f82fe1694148817682ff05fc1d389cb11b6091a0bfc1a5033e05fc4e5834507ca0b342cc88db11460db20bfc33f02ef171c4e54163884a1fba09bc2df056504d61ac869a82672634331412f8de21bbc3cf86d511f61a1a066c01305ea033204ec09d0d91033600980cd084a00c401280fd8a5a2122066c03100260284051c7ef0049028614880cc810f1fbc3d040138062004c043846308ca118405180a101ae04ca051c137026a058c07e80310966021c230846508c6159400980a3083e2334012828b0b55028e219878f00120c8c18c832701460c7c251816705ae04bc0d7876d0066153209bc1350062058c259808708c6004c206840f0c860b7c28f8137094504d60bb816301fa00c4259808708c2119423185650ac6004c46680a302d2008c28f878f0a1205fc0c384a30fda04d20c3c389070200f40f4858a82ff0f9c41f85ac82ef00c40098163096610f420781c902ee009419f8193101d05de01888cd010d058e0b183b482d30a840b341638026103c01880870aca233405180250a1221cc1ef87850f4a24ba09ac19b067d04ce00f8176822f05d412a4087802600c404384b30196045c00381cd103a009421180a101ae0c8208bc0310026021c08b80fd082619a208bc4b301960e3408b8009004a04d419f41178966032c002802502fe147c0b0856c81970c8c193849c810f004c018811706a6021c00381cd136a1ecc1dd8133003e035c0b4853505be0ad2043c3530f1621cc08b8013010e104c1da40878062004c1a9856902c6002401280870866266c0658245030e02cc129878903121e120c3c03106a60ee41de818705720c3c324408787be20c43c2808703130bbc1e24163801205fc15983df055e20c404383c4826700940b18257034a0b7c099417f8866266c15941778f06059e1d8825682c306640ca849e826b066c0cf849e822f004c018802305960c8c193849d096e045c2b4886b01e1045e01180210ace1e341dd8135126d004e018833b00260c2c259858708c211942318563022e12cc0b380210046002428e832b0546264c1508205040e05da08bc3c11199004e19d803100260c2c259851d065604342a8854902fe0804224844507860ea42f740ef8e521b84298869281731ccc36986eb0a621a7204ec71905e20622009c33b00620c2c25981610026000c00381cd103a0094050839b0696161c2c283a907fe045c16f84a10b9203bc12a8257019208ec22483dd04d9004e19d8031061612cc0b0878d0782002404e831d01720b3c1578012817312cc0d4856f101d004e018830b09661e3419d816107820c741f48167103610dc1d6849d0566128428f80a10ad2071c07885850116110c009807301b20a042d880b882c312cc28983d702c2108404e834b05bd05860b084e7099d0fa64cd895a80271da4374828700250c2e185833a8783028c1e0879687cf005c41943c1917e20ba1c6c2b30fda1eb424f435386a61dea19dc3b501fa19a2190c25701de0b7c250431d877e0f0405082b3055e0022180c1cd13690bc636481b50dc10b8e0da86d6856b129445880ef05c50ace250886d0939045e16f87ab00110436190831d0939018624f8325094100e61e182b506020432018c06100721044018805700c200e4208803102ce272a04dc2370f69022e25f809a8073018401c840d00620bc4206834b073e0e344ad85850b120f9c49584b9097e08041e3808b06760fa4040844b0656150c2a382b3022e15a219dc40d0696256c49583c7073e250419d82b30bde0cac22542f180c200e4206830b00610996064844a839323d40e482a081731c8c39986eb0da61a7413480b880271cc439087690dd21b4434d855d0a620e6413382650c2218ac178801309951576143855c867f073c2ff403980c20cfc01c458d920a095a2b7c4410b090cfe19f806112360d922b6c551087b10f42c2409d840202721ffc32d08820ffa2aec7310e421b4405c869a8393065c2a84049806e072201cc049007114de1d488e309821612287c5b50e191346189877d09050b6e0da82da884308042f14313890e060c241430b90e6059e1ef883102ce09cc3c2830b0f4a1124222853707520382030c0611382108418980611382108401889cb0842))))) (q (q (q (ReplayFast.packedGroup 6 0x50e27785950f4a0c340a141c9883a00920ddc2df091e1fca0ccc1990cc106e600384651131040e2b8810303b606e40ea81bb04ce13b2005c4a90bba002c27640138042004a0e0c1b50ffa183c3c941a1837a2374440419d8ac60d341a584cf09aa0c1417b413b86ea0de4201867281c71e141f98918819b008414f402f81ca0ea42d185a70f6e149c18d863b01c6112401983ef005d029606683f70c9e011c25f80a502de193a023c095138100762ba862b003a20dc26b8859008d0076323862b0039034e3f880d2820f1fc43d080d38b4e25fc448407f8d0a1a5434b81b50afe23b2038c1b50a19007e1178107021e007c0df820f0fea01c41bf8864803f06fc117820f003e034c09d88d08057041c0df89cf033a083c03f802b065224cc48b82c5090d067622c880d12421212017c63b005e14020cdc3a90fd5063e0c785110bc906562ce888b080a03143d182450b3a13240444193882e16a2068c0d10889060e012841b127905e60b48191082e072443b817591ae25c20b4c1cd012e0fc4139859881db1214241814506c60c3432c40bb8ee60932016c72903a61bd2011c8770b4a0c9c2d3401380460a82001c26f0b32000c076803907ca004a001c26f0b2e1664188815d0382000c05d85db003611d401684aa8177005405d82be81db09bc2cb8599062205740e0877502f20fd400d819d017603b415f415d838209bc2cb85990f8e025c27f80b113ce042c0ae41678dda03d638086890dfe03d436b415b882e07220a1c4e908b6176209cc4bd09d2073413e4135836e260a099c48b0b0e079c2cb411d88b2225c08bc96f0941045637587330e461a7437e80f58732027a075c4450896034605b80e0819f00cc05e846709120c341558471003502fe4c9825d065e00640d7409181d6198c015813280c301843f583710682205203ac1c1123209bc2cb87e513ce02c408b40618966200401e84b3014900f627884b309ba20e401e800708c60d94259851b093e04e40d08161087a16a202ac8b90072056201fc4530dc900f625988390fae00fc01e805508ca252a02ac4b300c2137441c87d70b0a00fc01e80550a36141c2c381eb03c2079c0ba83d707460e5405f81151032006403a8183089e158c4aa855309e210f4220897d077e03d4067809101a2047437640cf84aa093c06788f481eb0a04127823c80ab12742518465027224fc0ca81830a9500fe16f848f0046095a01ec4b30b0a0e8c1ca883909ba1f5c05f83d7028620642b1856509e204d406681ff0d6203d4283851d0a3e01540b381690502034c004803d007e034438182090c52186c135871081a31ac436c87130e46056c38a89010f8609aa02ac0550bde07cc0c980330a7a034421a40f5894604e40ca81a10336171407a41ff8966146c4438139094504d625984dd09e204d428d85a30b4a128c20e81a1053104d625984dd1072050c40c844f0b0a0e8c3eb80bf00c225f404886ed0cd6047612f86e90ed21cc419a813481231bb403084b30fae20e42c283a307ae137436b8711017e161c10a81ff012225f440c8563089e04d408e84a30272008c0ca880f087a0e6c0acc25302b21c4a08ec51d0a3e04740ac802508260e6a09ac6b1037a158430c8135054d07fe36b823d0d6207fc08d84a1089e1c444be86b104f61844153826d057a1c6c0de83350cbd04d62d8813484f7187438d827a828712cc2328143093908f645b823d086107fe0ff86110c3a215413dc6fd04db16c437d41ff910227940ff426b8b3e102c15342698ce61c92104c8f90e1d064e0f9820904d60cb427a41438a3613c41b24061896611640308007021616140a183a30f5d050e0a181930a36018408588a909e619a20a1c4590966018408581c30286207400387af114a123c16f82578a3a264a129c1590efd018603084590966137441c858704a60aa4158880d048f07842b4406188b212cc00481c50286091c26e8253091e0b7c0b0813900c105860b0880e84a7116440b8192848f1164004834f10b909162db86de84470e740298223045b0e741a188cb0f61088e1ce83430446008406a87f7130d088e152806f06d200141f982c8811b12fc452405386860dac029802b000a1ec44bd838e80d301a4046420185a61cf43a483cb0e4107362cb859504e212420bdc5650ace0ae20b1c42f007210ca0acc337066a1c92088c31b064e112a084c3370e7d03962cb859507de237a06dc22504d20f4430540ab8a4e1494170405188b613ac24481110216234c4b5403980a2036c208803102c6168c3e880510062036c0b184110212218c06684cd053a239c07280ab096200e2055c05101b61044018886301560564179843f11ce03340848299099a0a7410085a30a0e25f426c822302f61d7c373875104be06f422981cd0c4e0b9c33a849907921642111c5bb0155080613d86fa8157036c208805100620334266829d0e1d00e622c80ab00720f1c1ee820106a20b1c189420591761e020f4c68705b61af20efc28f0b4d07264eb8190821314b42d140db80a204240e4803102c6036a0e4c4271119042602880310392042432741cd93721d7c3a8857108a6189c32b84c482f705ec39741c980a203320d5c5bd0de506a625b8838833b279c4cb41998c720de20c9c459095e12720c4c1df0e85011e3158605008e0d6a0c3c44f05d1) (ReplayFast.packedGroup 6 0x114c34b82eb0e390036007808f0ac21f3c04e800d091a003c11e808f0c4e1584330861f0f9e18642e780930936013c0fd81f9048208fc01380c301d2062c09285f70bf617cc2fa85eb0132018c06e808d079a05c4082400d801e023c4d685610cc217c43e785cf0936037435f800d0d11024e12286ea811b21c435f407380321f9400385991232209c015823d0536138c2c283950b0e08540b78985011e02d4057887d09f2016425d808d019e045c202842d0ac60d1c1a4802d001201cc2b980d901621d3436b80930dd902c6095813681271ac431385610cc2068433f86190c72046c05c8943037202f418a402b8b0a0e542c3821502de001c4c28919104e00643f28599016a21f412c84f909c6135c02c8039012a008c058803300560214283851b0e9a26ac06783330dae1bb41418092819f0db4487892d06c1024e0478093017615cc06740bb8d861b1c441809f0d05024e31385610342187c32b86190c02090411f894304d203a42628151012502c6058853d0b4502c60ba843d10e902964cf808382ea169a015c59d012a015400780390046023c02c8033010a141c28d874d1356158433087cf0c3218e402782bd00560a0409e85a705d6100436188430d7500ae047800f0ac21f3c24d861900560f2c36286dd04d211e2027c6d503d21bba015c08f001e15843e7849b0cc218e42e786190c4e195c31e802b11de04ec0fd83730161001e00c84fb09c6016428283f5000e14fc04180950b4a168c042819702c606bc05288270045011e2eb86c88057003c36187130e4e1a3412483d8800f006427d83f50f12016427185050b0e16141ca804f000e05bc05282310056011c0ac8405022e065408a402b8032138c27d878907ea01642828007014a013c2c38231011e05bc2c28395042a003c1e484d70b3a025405d805500660214283851b0e9a26ac17485610bbe189c33086110c6a1f3c31086070c7a173c24d88ef0162100401585a7050207ec4a1826913ca13141d789ae816304bc48a8601098e055413440858b4a035c2d14033804a058c29185a2800f020c05d8095000e013c2c28587003213ec1fa805909c6141401987e5075608cc12e8523004a1b5c04a805907ea1afc0da859d00aa02142d382930161021606b8085016102ee3f48770816326ac08e40858162244412880f302d9020e00c84e300b213ec28289c0800f006427184fb000e224c2c283f500b214141d584fb00b2138c2828046800f013c2c380190fca02dc05884fb07ea1e2402c84e30a0a001c11d406188a6250a003c585072a161c00783a10106056400385650ace06cc0308301039e042c00482d105b20974283851b0f521014358842d01b20a0438889590f8a0922003c085000e118c2b482b1021502160dd80bb0ac611940428008817715a41aa810a80c315940e881bb113212740d180f0809f16142c3801909f60fd43c4805909c614143f284d7045e000c0a988010392018408481330366279c07c804f135a1d34007870708de02ec322410982121e8c19b85b70e6904260848722826726b408ec74d001e25ca05ec28913b1022e045814a80371aec37086a1020215cc0eb40198b2a165c05e85850032006c0be855308820ce200cc0bd00320fbc1f9830909ea02940a9827880b312e427980590b0e16542cb80bd02fa006c18683090c1a051c27a41178da61a0c36286bd0d861aec205809e80b313cc25c85530b0a165422080590671043e20b85a3092e0e4200bc971002e02dc4b0410b822e1272067c8950059003e37f8571001e1c1a056c175005d01ae1cf81d302f100ae3618883080e00e4369401f8286033a007c2ad13d2075400788030215003e0ea81330a7202b4007811d045e007c087822b04ea053200fc189023a1fd411781d5015a00ac0358917003d062608e81d503861dac433414d821e053208ec1d5015a161c11a81d502161f5c00181330a721554028811d08b211b40c4411d83aa042c0e1876b048e042c0e18051046a000c3d784870552047436b81330a7211b42aa81eb0c2a1e6422e41c3800e117c181410b838a117c0e1810b03c209dc04b87b90911071625884bd094e000c09985390aaa0714117805102ba06261cb81890f3626f20e2c4b1097a129c0e2845b03e2000c2aa81e312da19520f1c709026615544d841c583aa1dac2b481c5001207140f181f303ca263c2cc41f383ea07cc13b80970b29078e23f81e30b2d07ce0fa88df00660b0c24441eb8aaa09320eac1d50b3a05744e6813283ab1c040ea84b10f9205744a641d582ba000c099853903d6014438881d500460d742d180d702c507ae240815d113606fc1178031000604cc29c805109ba07c438881d510ca0784140835504b209dc107809700b616541e485590aae155437687050e061c2c20188ff0c6e22720d3c4bd107104ce3868133034e1bfa099c9e902660ab20f3c59507f2165a099c4f309721ee409941e18b2e166404b847f13cd05760f0827504ee025c248859480a3057427484b50f8e1ee405e805083c3165c2cc84ff0921072604a83aa82eb106c0e4410783220e7c20b815b020e1fc40e9817483ab169c2d2815f064e058a072c5c1045e1374072894708fe13020e9c191073e105c14b85890b46081c3d68390819f116c27487c70b2a02f400d8181019e18b20e6c4b708d5)) (q (ReplayFast.packedGroup 6 0x16141a6803b072201b4025801709721c441a5876b0ac6014c00a8119026200ae015870880a70384223844b065a0ff200bc971002e0382025c39f0032012c2228447065626442cc887280970e7c2c2801906860d2c02580e108960cac18484c1005a0ff2025c3f1016e112c195887280770b8418b802101d500661a6803b009600641cf841702b6168c02987bf064a0142029c4170c9a21ec43b892680a3136c1c840198032001c327401986661dac1a6834b068600ec02589cb110a1efc3d0804f072a0dec3ff8053097e00642c3874d042a080400783d300a21d6c04780510d361ba436887490afe0f62028c4770b7a06ac028873480a7013c1ca87030e1e199423b81ab09be16f4028c5cd0d8d013e2c288250b11012e02584290b4d012e2d3804b0ed6159c2b1837b085600942d285850b1221fc0a4823a809b1dac0b2819c80970d3c1a685a7085610a401b82128077034c3f887bf007608ec2c4837b007608ec2c4839f10c6193a01dc76b096e0df43d5402d807613fc04b84fd005a001c2488599016a2664223403b8ac60d0c1a6802d0b2a165c1f78491030218b2016c00707690076028801e8033117c4d1400d8d0a1a0c21c86868017072c003c0190016007400387e7073a1bfa003c01d012a002c0068007096612fc02c87090dfe1c44016802b8aee00c200ec00b003a002c0068007096612fc02c87090dfe1c042be87f9006100660068007097e00442598059003200ac016803b1356012c018403b80320d0c030401980321fe4015c00b0dfd00660058019003b00b437f4019800e12cc384800b0dfe1b5c00384bf0d4a001c2598059044626ac00e8451011e003408f87010d7e1a2402e8573043223740fe400b803202541ab800f001a001c25984bf00b21c1c35287090e0211442be803b00161bb4018802b07261b5a019c283034100ae4d28985046e026c04a802b000e12fc0df807b009a06bc0f383090a9e148401987b700c9002e00380950e0200ac38184bf00b2246c03a87050806002c0ef8233038e0a3c10680d503dd00ee00380590e0e12cc384845100320254380802b0e0612fc3528357001a129c34482ed0452013c48d807512321c1435f83c902020f34022803b0c621f3c081404f800e12cc38487010afa00ac381800d097e016401884f10e0a0eac20187e702cd00663888957000e12fc38884b30e1215dc02c800d123613c4018400d8056003400c804f073a0ccc02c8007096617a43f38053005a16241168203104215a41d9892c80330ccc0158019008201861d380591006162400584010f6218bc03e836906d60fcc4604019800e12cc02c802b00321c043fc8222809f00ac020c0190e01009e3a682e8803b0164383400b80b2001c25f84b3001602544d687070d7e1a9436b87090e2215cc0da81010432047c14381b10382184426b86051082165a005c02b000e12cc25f80591356002c016808f0e0e1afc38087030e1209342b9833d08a22372005c6ff009e24641e480071236226c0158159001e009c03b84b3135612fc25380590e0e1afc38086a50dae1c240da8219028211443ef82c1020203fc45681db003a01042fe800a809f00ac00384b3097e01640ac8049935600c638386bf0dda1a9409a87088057001c25984bb0061009e00384bf0476162401383ab02b2246c0b34027800e0e5425984bf094e01641d1802d0056008c01980850a0e145438186d7004e1bb426f8283092a26ac19e817f0176027c09a869480570e540158702805b038c410402b8e22024c04780c5067a213404440278e5200b419e873680330cf4381400d914e1c0a003c0270b0a161c0068019000e261448c84e3005601241d483a104660154388808f001e01640118033010a146c3a683d4809308ec02483ab0e22053c052807b0cdd012604a871080571614015839f12ad00ae2ce858500560ea44e0402b800e2614006801909c6016401389190e1600ac3838159001e114c35f87010dfe1bb42bc81ac8057009c2c283ab001a001c4c28587003208ec48c84e3053a00c40158643087a065c407403f8d4606dc34f402b9126009c00c87e5000e1664057891909f2138c14e84130062190c21e840f009205841e2846305f1009e2c283a312ae003400389850b0e00642cc8585074e08ec1d1821510fa138c26b80590e0e009c35289850d7e246437681010ae6166412c88710c1200aa013c44f0e9a114c3b1807b0a36009c431402b920604042b9847305761c44384836d00f6146c4318563004f032c05f400d805627040068585000e246400c84e3073e0e8c0ac829d082600c4207843d0f522024012400d80321f9400385991232209c015823d09c616142c3821502de261404780b504b202a402c800d073e0e8c358800f004e180c3b985e700c200fc0774027847a003c358808f013a013c03186270ac2187c30c823f01720af404680f901ce05c401386bb05d61a12013c6270c3e08fc12085610c3204fc26b81a103f6250c08d80c3004e022c2a28449080213b44ac88d5031e07740c64061811e1dcc2f3806101dd003600c87e5000e166448c8827005608f414d84e30b0a161c10a816f130a023c09f80b5015e0964054805900e60eac1b88711048a15ec006844f0e9a201c096802500c6180c3b981fb03f2016c08d80d907021282031c047013a) (ReplayFast.packedGroup 6 0x1541d483950072017c03586110c6a00d4200801d0dae01bc0d384f70012090a037c6a50dda06f42ea82210d11007600180010746001c2d18023003a0d72035c06b0dad007609c801c80d71c2402f80030dda00042ce839f0746015400783a9072a00e4035804f08b626ec3448175043e1ffc386806f034e04e4004870e80df16ec00e870e80d706f44d584d305d1017e383839f1356000c376859d0746015400783a90e12114402f889f0dad017e308868906b21b5a025c2210d49000e025800105260a4401281750b460c6c147828107460ea4409870f00061afc37f868900f21b5a025c00105260a4401281750b4614844e44001873e0e8c1d48395009a204c00080130b4a01dc2d3815f02ea106c21d819f008a00fc00189ca807f167402a85a7080200d431c86ff001e00fc35f870f00fe166412c86330dad00fe2ce8055006a18d431586390dfe003c01c86bf00fe00fc4224045838e16344ba403f87a21c0a01bc6ed072a00e410a80098e061afc37f85cd0d11000600485bb000100263878813007e01d4000804d0b3a0e7c1d18055075216942d3840102ea106c21d81a302ce16642ca818504b20b942d384010a7216940af857d0dda167402a800f072a00e4468810d076601ac24082fb0226012c00485830d7e01140db897500b600dc1bb8569030e18d2022c5650366121c15d868906be1bfa004c5870416084423e817b001100fe03a8708806706a40e1810a801b16042b081990c320b443de40018e1a013438580010fb21c22000c0070dda204c2ce839f0746015400783a9007215f422a8001001a085411786bf036e1f3412d860303b200fc019870e807f1a3c022871480671bfc06d8688801b1234409857d08aa0e7c1d183a90002003409f80070dda167402a8587094e12e401986bf11a206fc3f08091128d00ce22a857d001e1f3438786450b721c1a006c0070dda204c1d4859d073e0e8c02a8039001a209c003800f0d6e1a9c340806f00661f343dd40338d3e161c4a388d1037e1f8425c8090801b08bc118869f0d6e00fc35586a701b61a02000c4550afa123400386ed0b3a015400783950072020c04485e70cc2158404386290c0618e430c8621042a160c01a84010b52148c29080250182022c352857d000e1bb40078839057a00cc14183590c02048c09082430d061a3c006805f04c622bc1e8840902e20002045c6e90d0a1b7436c86a10b9a20e435d40898dda023c0de81530d41021e2c384bf0d49020e22a857d091a1bb42ce8055001e020c36b811f037a19842ef86390f3200d420085a90a0e161c253849281071bb42ce8055042a11542be800f0dae01ee08f803280ef221c041407592fe020a009c01301fa05d2039c41910c101a6183870680cf019c026401f8ae6007a01ac37100d1002601a8008800b0014053406f8d560f44353406d8da21c8439886e900f21a6a035c35510b501a64d586d70e9e0dda033c951052e060a02cc04d05260a440c1404f89d213844e5404d8b4e16942948174807726ac12f82610b2100b6223844d08360cc2015c949051e169c2d2841d083621b200fc1b5020222d200cc0d70719004e04385a6802300641d088e3005a013c015848d00320e841a18011000e1d1c36781ed0d6a00ec00f83eb0ecd0046015802d0afe013c00c83a10686003c1a683330e0a004436787650d6a06d410b85b1023e1d9c20b87b50322168c1408059040a1d7a008c48d002200641d087d70972162403480130d7216c435b4013891a01a400986d10b621b4a009c48d00d208541a18333036a01ac00985190a82037c3e0401386660d0c10a848d00d206d4035834d00260b84026806708320e42009c333068608542468069036a01ac2bf876b002611a4018406b823e15fc246800f0e9a0ba430881b10c461c3a034c34d029e105c0ad82e1004a019c1c8405189721612016c6d7002300643b58567046600b40948010809f006402788e5002200b436b404f80320e84471804f03ee0d0c29c802b091a00641d08705007614dc00f81690b6a0fea00fc585003e1302027c02b0e0a14e4246801907420d342c4804f082e169c2d1805906ba0444192805080b3105c4a780ab12e201460408390809f14e4439402b803200ac0e6870880571c1401580070e1a0a1401dc7d7000e041c03584c080571c1400c804f00760144015887280a316ec3ad404f83361c2201dc7590eca00ac4d9402d87420d0c1a7823300d100ae0cd83a10b0a105c3da810f0fe202044b8401980561c1400c8711047200ac00380190cd100ae3eb803b082a1064012839f0ed6159c2b1802b097a12fc09380730b12052407b824b02ca055c248810c805700ec20a8419006e0e7c00c834f069a0ccc01684b309721c440278213051a00aa016c39f00320144260802d00e5014601d8415083200dc1c1834f069a1dac45889950ca6016201dc39f002a01443eb806d002a0e7c1a7834d097e00ec1c8864100dd01ce00c887280db1f5c1cf8015096e014202cc39f00a308ec2c44015873e006400a87d700da016414682dd00a101b6259876b073e194c1c3806d070a019600b806182220c6c068405989660e7c0668057802e014e06489708097012c02b868280970894114869e802b0e7c1a68589046200ec1c8806d0096005c003833300320d0c1cf85890462))) (q (q (ReplayFast.packedGroup 5 0x74009800d003e00e400d84bf0a6e009c20b80410dda1b5c22885730002162410a82830e0200dc34440278b5221dc02b401b8e0e00042c482150b0a0074009800d003e1bb421b84c10476001c0148049082e00440c987d30ffe0a0402d857304b6006c308850b00d2240c17e86a080371814013857f003500a601c801f0e0600042c48333066e0cf438084170fa60e2c437807d0fee0dac37f4013803e004c047401f8b4a168c14881748027156c2af800d000200242c482310061003600986ed0986003400ec99d010a20f4012400d8dae00340008585096e1a92006c707001a007400986ed099a00043f580190e5a0284397401d8d86006620b85a2801b04fc10e86bf0b020dc400984cd0e0e16740068007021a1c341f68055095a1c2a006c58100261bb42668707000200e42c287eb094e1364006833d003e05ac22985bb0ebd003639e873b0cce1ce2004c28f0056077c2d28191046610740ba841b033e0112001c17500ad000600c800100061c1a000c01d00320024006803d00020e8c14a822f0159000e1cf83a300020a0400186ed0012133400681a90b3a015400780350e021b5c0de88b3009600da00ec009001a00f44e540198012003401e84cd000600041d1839f127212c422c815d045e00cc43b838d003200744e980c902ee1122006c0090002003414a829702ea028a006c00300020a042ce839f074601541d4800d089e00d436b808f001e13dc01b8700801b00bc001808f001213343768001050216741cf83a300aa00e400681730e0600d436b80290442086c34f40298e020174007870b0eee00dc3088617008e114c22b862b0c0a1c643578845008601c401483cf01f500de2c08928801b00bc0018009099a00041cf83a3075200d43808395042a160c00686ec806b0ea4344400d8dae023c140859d00aa003c02e8777001a1844023860504b6018a017c00900060004140839f07460ea449c84b108b200bc43b823b006a007401b806c806b1164258851b11ee225c0a289d3101900be0048459096224e400180010752001c43b823b071a0064064801d0892124427f80ec803b207c1984009873e1c0400186ed00020e8c1d4800900ce0a540ba801d000e00d42408231005e043437f83c90d121afc0db825b044a182a01ac009003a001c03380030dda16741cf83a300aa003c1d480e50dfe1c242be86890e161afc22a81b7056d00760008009052a0a5c012806700061bb41d183a9007200744e5832b0a42264c25384b90b061c3c37f80690e9a003c38187090e0e1a941e889030d7e097c4a3859101f2172a00ec8271395002600186ed00020a042ce839f0746) (ReplayFast.packedGroup 4 0x5d4012844508960f2406480770dda1c3c034856b007500160068001000a146c296852b00ea004e0ba80250042014a002c00d0002161400285a7034a004c290854104ca0092009c001001a14dc02b802100c100160008019001a10740ba85a10a52148c0d1819f0a6e001400d86bf000216242c284c1046214dc00c80130dfe1a243808399007d004e00085890b0a13040a482310a6e1d3425380190e0e002c26c801d05760d9c2b18567002500762b989ab05c6235200dc039066605641b4836712c6269c0164005801a05d42918537083a00042c48585098208c42d08401139600340cf80190072163c00583f1092200ac07a86ed04e202cc12780050f050066000800d0fae006420b801b0a5a14ac08780c70049006e000800d0fae00642c48417086e130411a801105a9006620b85230a421504012844b01920642006c019001a00043f386d70e02003404d80290056007c37680010e0e16142c482350072085400d8709099a1c3c005800f003a1a22015c03902b2002c398833d0e7900a6000801f001a026c38385850b1208d401c821500361c2401e89c8803b0a0c0de88b3006d006e37681bd091a1144260800705061c3c2b5801b0d561a04354833d006d006e2b5857f08a2010403d401381ee19ea006c00d0e121afc38380010b0a)) (q (ReplayFast.packedGroup 3 0x1c2c00280030b8200040288059009a013c22d80231376004a004c41711860e2a001c005000201440048059009a019c027845b10ee26ec0014009800a00043e480510016105c004800d004e057c032400d882e0014000858900a208bc00a807312b6005c18b80ea80130004004864c8017000400287c90e1200140008585097a1a94380800d000a000402880390afa1c0c344870d067a16ec387816902ba002c37686bf001e1bfc0db825b0ac21f3c113400d800200143e484d30e110016000800d000a026c00c803d0a5a14ac0ba80570b4d006600280010b1208d42c287e70032003438384c1000e148c29085150a82) (q (ReplayFast.packedGroup 2 0xe32780018006000413f400380021c3c38880070a1d000621b8001000a01442c480030136002c00887d301020022005c0050006170400080510e1a026c2c284bd0f92002c0098709011e167422a800f002a0032007c9ab001e01544b9401593020dbc4854013800200140288169139500362dd870e8017) (ReplayFast.packedGroup 0 0x400180070a75))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1791722 : (runProg 6 (evenMask 217) (s1791722,get4 s1791722 0) p1791722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h36 h60 h61 h64 h96 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u32 := (R (R (R Z4090 u36 36) u96 96) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1791722 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1349,Z2382,Z3546⟩,⟨Z559,Z1534,Z2583,Z4015⟩,⟨Z860,(R u70 Z1938 70),Z2802,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u70 Z1100 70),Z2201,(R u57 Z3015 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1383,Z2420,Z3596⟩,⟨Z622,(R Z1585 u96 96),(R Z2644 u123 123),Z4033⟩,⟨Z913,(R u71 Z2000 71),Z2840,Z4121⟩,⟨(R u71 Z1153 71),(R u124 Z2259 124),Z3257,(R u71 Z1153 71)⟩⟩,⟨⟨Z431,(R Z1451 u61 61),Z2472,Z3756⟩,⟨Z686,Z1710,(R Z2696 u100 100),Z4052⟩,⟨Z973,(R u57 Z2080 57),Z2891,Z4140⟩,⟨(R u121 Z1249 121),(R Z2325 u125 125),Z3317,(R u121 Z1249 121)⟩⟩,⟨⟨Z493,Z1487,(R u121 Z2525 121),Z3837⟩,⟨(R (R Z786 u72 72) u96 96),(R (R Z1795 u67 67) u100 100),Z2780,Z4070⟩,⟨Z1039,Z2145,(R (R u57 Z2929 57) u61 61),Z4160⟩,⟨Z1297,Z2359,Z3382,Z1297⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1360,Z2393,Z3568⟩,⟨Z575,Z1547,(R Z2592 u122 122),(R (R Z4020 u36 36) u100 100)⟩,⟨Z878,(R u70 Z1946 70),Z2807,(R (R Z4107 u36 36) u100 100)⟩,⟨Z1110,Z2214,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1110⟩⟩,⟨⟨Z391,(R u32 Z1392 32),Z2425,Z3707⟩,⟨Z633,(R u65 Z1670 65),Z2651,Z4038⟩,⟨Z926,Z2005,Z2847,Z4125⟩,⟨Z1193,(R u124 Z2268 124),(R (R Z3262 u123 123) u128 128),Z1193⟩⟩,⟨⟨(R Z443 u2 2),Z1465,(R Z2485 u128 128),Z3778⟩,⟨(R u71 Z720 71),(R (R Z1742 u66 66) u100 100),Z2729,Z4056⟩,⟨Z992,(R u121 Z2100 121),(R Z2906 u128 128),Z4145⟩,⟨(R u121 Z1257 121),Z2329,Z3331,(R u121 Z1257 121)⟩⟩,⟨⟨Z510,(R u32 Z1494 32),(R u121 Z2532 121),Z3854⟩,⟨(R u1 Z804 1),Z1860,Z2784,Z4075⟩,⟨Z1048,(R Z2166 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4167⟩,⟨Z1307,Z2363,Z3412,Z1307⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1373 u123 123),Z2411,Z3574⟩,⟨Z580,Z1575,Z2615,Z4024⟩,⟨Z889,(R u70 Z1951 70),Z2820,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u7 Z1130 7),(R Z2221 u123 123),(R Z3183 u61 61),(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z403 65),(R u124 Z1410 124),Z2431,Z3715⟩,⟨(R u70 Z668 70),(R u65 Z1681 65),(R u124 Z2675 124),Z4042⟩,⟨Z935,(R (R Z2060 u72 72) u100 100),Z2854,Z4130⟩,⟨(R (R Z1213 u72 72) u96 96),(R Z2297 u61 61),(R u64 (R u32 Z3268 32) 64),(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z466,(R Z1477 u125 125),(R u57 Z2490 57),Z3786⟩,⟨(R u71 Z727 71),Z1746,(R Z2750 u125 125),Z4061⟩,⟨Z1013,(R u121 Z2107 121),(R Z2910 u128 128),Z4149⟩,⟨Z1263,Z2335,Z3339,Z1263⟩⟩,⟨⟨(R Z522 u67 67),Z1516,Z2565,Z3873⟩,⟨(R u65 Z832 65),Z1886,Z2788,Z4080⟩,⟨(R u6 Z1063 6),Z2170,(R u57 Z2954 57),(R u6 Z1063 6)⟩,⟨(R Z1319 u122 122),Z2371,Z3439,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1377,Z2415,Z3579⟩,⟨(R Z602 u5 5),(R Z1581 u96 96),Z2627,Z4028⟩,⟨(R Z897 u66 66),(R u71 Z1993 71),Z2836,Z4116⟩,⟨(R u71 Z1146 71),Z2227,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z411 65),(R u124 Z1421 124),(R u64 Z2438 64),Z3722⟩,⟨(R u70 Z676 70),Z1687,(R u124 Z2684 124),Z4047⟩,⟨(R Z945 u67 67),(R u57 Z2072 57),Z2859,Z4135⟩,⟨(R u57 Z1225 57),Z2306,(R u64 Z3278 64),(R u57 Z1225 57)⟩⟩,⟨⟨(R Z472 u66 66),Z1481,(R u121 Z2516 121),Z3806⟩,⟨Z735,Z1784,Z2754,Z4066⟩,⟨Z1032,Z2135,(R u57 Z2918 57),Z4154⟩,⟨Z1292,Z2353,Z3372,Z1292⟩⟩,⟨⟨Z550,(R Z1528 u96 96),Z2571,Z3880⟩,⟨Z845,(R Z1901 u69 69),Z2793,Z4086⟩,⟨(R u70 Z1093 70),Z2194,(R u57 Z3011 57),(R u70 Z1093 70)⟩,⟨Z1344,Z2377,Z3501,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1351,Z2383,Z3563⟩,⟨Z563,(R u32 Z1535 32),(R Z2588 u122 122),Z4016⟩,⟨Z863,(R u70 Z1940 70),Z2803,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u70 Z1102 70),Z2207,(R u124 Z3098 124),(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1386 32),Z2421,Z3613⟩,⟨Z625,Z1586,(R Z2645 u123 123),Z4034⟩,⟨Z916,(R u71 Z2002 71),Z2841,Z4122⟩,⟨(R u71 Z1155 71),(R u124 Z2261 124),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨Z433,Z1455,Z2474,Z3763⟩,⟨(R u7 Z697 7),Z1725,Z2700,Z4053⟩,⟨Z975,(R u121 Z2093 121),Z2897,Z4141⟩,⟨(R u121 Z1251 121),(R Z2326 u125 125),Z3318,(R u121 Z1251 121)⟩⟩,⟨⟨(R Z496 u3 3),Z1488,(R u121 Z2528 121),Z3839⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1796 u67 67) u100 100),Z2781,Z4071⟩,⟨Z1041,Z2154,(R u121 Z2942 121),Z4161⟩,⟨Z1300,Z2360,Z3384,Z1300⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z1370 u123 123),Z2394,Z3569⟩,⟨Z577,Z1571,(R Z2593 u122 122),Z4021⟩,⟨Z880,(R u70 Z1947 70),Z2808,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u7 Z1122 7),(R Z2217 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z1122 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1403,Z2427,Z3708⟩,⟨(R u70 Z661 70),(R u65 Z1673 65),Z2654,Z4039⟩,⟨Z928,Z2045,Z2849,Z4126⟩,⟨Z1196,(R Z2271 u100 100),(R (R Z3263 u123 123) u125 125),Z1196⟩⟩,⟨⟨Z457,Z1466,(R Z2486 u128 128),Z3780⟩,⟨(R u71 Z721 71),(R (R Z1743 u66 66) u100 100),Z2738,Z4057⟩,⟨Z1000,(R u121 Z2102 121),(R Z2907 u128 128),Z4146⟩,⟨(R u121 Z1258 121),Z2330,Z3333,(R u121 Z1258 121)⟩⟩,⟨⟨Z516,Z1512,Z2537,Z3861⟩,⟨(R u65 Z821 65),Z1869,Z2785,Z4076⟩,⟨(R Z1051 u69 69),(R Z2167 u122 122),(R u57 Z2951 57),(R Z1051 u69 69)⟩,⟨Z1309,Z2365,Z3428,Z1309⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1374 u123 123),Z2412,Z3575⟩,⟨Z590,Z1576,Z2616,Z4025⟩,⟨(R Z892 u66 66),(R u7 Z1974 7),Z2833,Z4113⟩,⟨(R u71 Z1139 71),(R Z2222 u123 123),Z3204,(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u124 Z1411 124),Z2433,Z3716⟩,⟨(R u70 Z670 70),(R u65 Z1682 65),(R u124 Z2678 124),Z4043⟩,⟨Z937,Z2064,Z2855,Z4131⟩,⟨Z1216,(R Z2299 u61 61),(R u64 Z3272 64),Z1216⟩⟩,⟨⟨(R Z468 u66 66),(R Z1478 u125 125),(R u57 Z2493 57),Z3789⟩,⟨(R u71 Z729 71),Z1760,(R Z2751 u125 125),Z4062⟩,⟨Z1019,(R u121 Z2109 121),(R Z2911 u128 128),Z4151⟩,⟨Z1269,Z2340,Z3341,Z1269⟩⟩,⟨⟨(R Z524 u67 67),Z1517,Z2566,Z3875⟩,⟨(R u65 Z835 65),Z1892,Z2790,Z4082⟩,⟨(R u70 Z1086 70),Z2188,(R u57 Z2955 57),(R u70 Z1086 70)⟩,⟨(R Z1320 u122 122),Z2372,Z3443,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1378,Z2416,Z3589⟩,⟨Z610,(R Z1582 u96 96),Z2630,Z4030⟩,⟨Z898,(R u71 Z1994 71),Z2837,Z4117⟩,⟨(R u71 Z1148 71),Z2236,(R (R Z3209 u122 122) u125 125),(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1422 u96 96),Z2462,Z3735⟩,⟨(R u70 Z677 70),Z1693,Z2686,Z4048⟩,⟨(R Z947 u67 67),(R u57 Z2074 57),Z2886,Z4136⟩,⟨(R u57 Z1226 57),Z2315,(R u64 (R u32 Z3279 32) 64),(R u57 Z1226 57)⟩⟩,⟨⟨Z474,(R u32 Z1482 32),(R u121 Z2519 121),Z3830⟩,⟨Z739,Z1786,Z2755,Z4067⟩,⟨Z1034,Z2138,(R u57 Z2922 57),Z4156⟩,⟨Z1293,Z2356,Z3373,Z1293⟩⟩,⟨⟨Z553,(R Z1529 u96 96),Z2573,Z3881⟩,⟨Z847,(R Z1902 u69 69),Z2794,Z4088⟩,⟨(R u70 Z1095 70),Z2197,(R u57 Z3012 57),(R u70 Z1095 70)⟩,⟨Z1345,Z2378,Z3505,Z1345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1353,Z2385,Z3564⟩,⟨Z569,(R u32 Z1538 32),(R Z2589 u122 122),Z4017⟩,⟨(R Z866 u2 2),(R u70 Z1941 70),Z2804,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u70 Z1103 70),Z2209,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z1103 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1387 32),Z2422,Z3615⟩,⟨(R Z627 u69 69),(R u32 Z1589 32),(R Z2646 u123 123),(R (R Z4036 u36 36) u100 100)⟩,⟨(R Z921 u3 3),(R u71 Z2003 71),Z2843,Z4123⟩,⟨(R u71 Z1156 71),Z2262,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z1156 71)⟩⟩,⟨⟨Z437,Z1457,(R Z2482 u128 128),Z3775⟩,⟨(R u71 Z714 71),Z1727,(R Z2721 u61 61),Z4054⟩,⟨Z979,(R u121 Z2096 121),Z2901,Z4142⟩,⟨(R u121 Z1252 121),(R Z2327 u125 125),Z3319,(R u121 Z1252 121)⟩⟩,⟨⟨Z506,(R u32 Z1492 32),(R u121 Z2529 121),Z3840⟩,⟨(R (R Z791 u72 72) u96 96),(R (R Z1797 u67 67) u100 100),Z2782,Z4072⟩,⟨Z1043,Z2161,(R u121 Z2943 121),Z4163⟩,⟨Z1301,Z2361,Z3385,Z1301⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R Z1371 u123 123),Z2409,Z3570⟩,⟨Z578,Z1572,Z2594,Z4022⟩,⟨Z884,(R u70 Z1949 70),Z2811,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u7 Z1126 7),(R Z2219 u123 123),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1404,Z2429,Z3712⟩,⟨(R u70 Z664 70),(R u65 Z1676 65),Z2660,Z4040⟩,⟨Z931,Z2051,Z2850,Z4127⟩,⟨Z1202,Z2276,(R u64 Z3266 64),Z1202⟩⟩,⟨⟨Z459,Z1468,(R Z2487 u128 128),Z3783⟩,⟨(R u71 Z723 71),(R Z1744 u66 66),(R Z2747 u125 125),Z4058⟩,⟨Z1001,(R u121 Z2104 121),Z2908,Z4147⟩,⟨(R u121 Z1260 121),Z2332,Z3335,(R u121 Z1260 121)⟩⟩,⟨⟨Z519,Z1513,Z2562,Z3866⟩,⟨(R u65 Z824 65),Z1880,Z2786,(R (R Z4078 u36 36) u100 100)⟩,⟨(R Z1053 u69 69),(R Z2168 u122 122),(R u57 Z2952 57),(R Z1053 u69 69)⟩,⟨(R Z1317 u122 122),Z2367,Z3432,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1375,Z2413,Z3577⟩,⟨Z596,Z1578,Z2621,Z4026⟩,⟨(R Z894 u66 66),(R u71 Z1988 71),Z2834,Z4114⟩,⟨(R u71 Z1142 71),Z2223,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z408 65),(R u124 Z1416 124),Z2434,Z3718⟩,⟨(R u70 Z673 70),(R u65 Z1684 65),Z2680,Z4044⟩,⟨Z939,(R u57 Z2067 57),Z2856,Z4132⟩,⟨(R u57 Z1220 57),Z2303,(R u64 (R u32 Z3273 32) 64),(R u57 Z1220 57)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1479 u125 125),(R u57 Z2499 57),Z3792⟩,⟨(R u71 Z730 71),Z1763,(R Z2752 u125 125),Z4063⟩,⟨Z1022,Z2112,(R u57 Z2914 57),Z4152⟩,⟨Z1290,Z2341,Z3352,Z1290⟩⟩,⟨⟨(R Z526 u67 67),Z1525,Z2568,Z3876⟩,⟨(R u65 Z837 65),Z1895,Z2791,Z4083⟩,⟨(R u70 Z1089 70),Z2191,(R u57 Z2956 57),(R u70 Z1089 70)⟩,⟨(R Z1321 u122 122),Z2374,Z3489,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u32 Z1380 32),Z2418,Z3591⟩,⟨Z616,(R Z1583 u96 96),(R Z2641 u123 123),Z4031⟩,⟨Z902,(R u71 Z1997 71),Z2838,Z4118⟩,⟨(R u71 Z1150 71),(R u124 Z2252 124),Z3211,(R u71 Z1150 71)⟩⟩,⟨⟨Z417,Z1428,Z2466,Z3737⟩,⟨(R u70 Z679 70),Z1698,(R u124 Z2688 124),Z4049⟩,⟨(R Z949 u67 67),(R u57 Z2076 57),Z2888,Z4138⟩,⟨(R u57 Z1229 57),Z2317,(R u64 (R u32 Z3280 32) 64),(R u57 Z1229 57)⟩⟩,⟨⟨Z484,(R u32 Z1483 32),(R u121 Z2522 121),Z3833⟩,⟨(R u32 Z758 32),Z1789,Z2758,Z4068⟩,⟨Z1035,Z2140,(R u57 Z2926 57),Z4157⟩,⟨Z1295,Z2357,Z3375,Z1295⟩⟩,⟨⟨Z556,(R Z1530 u96 96),Z2579,Z3882⟩,⟨Z854,(R u6 Z1923 6),Z2796,Z4089⟩,⟨(R u70 Z1097 70),Z2198,(R u57 Z3013 57),(R u70 Z1097 70)⟩,⟨Z1346,Z2380,Z3509,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1354,Z2388,Z3566⟩,⟨Z574,(R u32 Z1541 32),(R Z2591 u122 122),Z4018⟩,⟨Z875,(R u70 Z1944 70),Z2806,(R (R Z4106 u36 36) u100 100)⟩,⟨Z1105,Z2211,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1105⟩⟩,⟨⟨(R u1 Z379 1),Z1389,Z2424,Z3620⟩,⟨(R Z628 u69 69),(R u32 Z1608 32),Z2647,Z4037⟩,⟨Z925,(R u71 Z2004 71),Z2846,Z4124⟩,⟨(R Z1186 u8 8),(R u124 Z2265 124),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1186 u8 8)⟩⟩,⟨⟨Z440,Z1460,(R Z2484 u128 128),Z3776⟩,⟨(R u71 Z717 71),(R (R Z1741 u66 66) u100 100),(R Z2722 u61 61),Z4055⟩,⟨Z988,(R u121 Z2098 121),Z2904,Z4143⟩,⟨(R u121 Z1255 121),(R Z2328 u125 125),Z3320,(R u121 Z1255 121)⟩⟩,⟨⟨Z507,(R u32 Z1493 32),(R u121 Z2531 121),Z3841⟩,⟨(R u1 Z798 1),Z1852,Z2783,Z4073⟩,⟨Z1045,(R Z2164 u122 122),(R u121 Z2944 121),Z4164⟩,⟨Z1306,Z2362,Z3408,Z1306⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1372 u123 123),Z2410,Z3572⟩,⟨Z579,Z1573,Z2601,Z4023⟩,⟨Z886,(R u70 Z1950 70),Z2817,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u7 Z1129 7),(R Z2220 u123 123),Z3158,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z402 65),(R u124 Z1405 124),Z2430,Z3713⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),Z2674,Z4041⟩,⟨Z933,(R (R Z2059 u72 72) u100 100),Z2853,Z4128⟩,⟨(R (R Z1210 u72 72) u96 96),Z2291,(R u64 Z3267 64),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z463,(R Z1476 u125 125),Z2488,Z3784⟩,⟨(R u71 Z726 71),(R (R Z1745 u66 66) u100 100),(R Z2748 u125 125),Z4059⟩,⟨Z1003,(R u121 Z2106 121),(R Z2909 u128 128),Z4148⟩,⟨(R u121 Z1261 121),Z2334,Z3337,(R u121 Z1261 121)⟩⟩,⟨⟨(R Z521 u67 67),Z1514,Z2563,Z3868⟩,⟨(R u65 Z830 65),Z1883,Z2787,Z4079⟩,⟨(R Z1054 u69 69),(R Z2169 u122 122),(R u57 Z2953 57),(R Z1054 u69 69)⟩,⟨(R Z1318 u122 122),Z2369,Z3437,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 Z1376 32),Z2414,Z3578⟩,⟨Z599,Z1579,Z2626,Z4027⟩,⟨(R Z895 u66 66),(R u71 Z1991 71),Z2835,Z4115⟩,⟨(R u71 Z1144 71),Z2224,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z409 65),(R u124 Z1417 124),Z2435,Z3719⟩,⟨(R u70 Z674 70),(R u65 Z1685 65),(R u124 Z2682 124),Z4046⟩,⟨Z942,(R u57 Z2070 57),Z2857,Z4133⟩,⟨(R u57 Z1223 57),Z2304,(R u64 (R u32 Z3274 32) 64),(R u57 Z1223 57)⟩⟩,⟨⟨(R Z471 u66 66),(R Z1480 u125 125),(R u57 Z2505 57),Z3805⟩,⟨(R u71 Z732 71),Z1783,Z2753,(R (R Z4065 u36 36) u100 100)⟩,⟨Z1031,Z2117,(R u57 Z2917 57),Z4153⟩,⟨Z1291,Z2342,Z3353,Z1291⟩⟩,⟨⟨Z527,Z1526,Z2570,Z3878⟩,⟨Z840,(R Z1900 u69 69),Z2792,Z4084⟩,⟨(R u70 Z1091 70),Z2193,(R u57 Z3010 57),(R u70 Z1091 70)⟩,⟨Z1322,Z2376,Z3500,Z1322⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u32 Z1381 32),Z2419,Z3593⟩,⟨Z619,(R Z1584 u96 96),(R Z2642 u123 123),Z4032⟩,⟨Z907,(R u71 Z1999 71),Z2839,Z4119⟩,⟨(R u71 Z1152 71),(R u124 Z2255 124),(R Z3237 u61 61),(R u71 Z1152 71)⟩⟩,⟨⟨Z421,(R Z1450 u61 61),Z2468,Z3749⟩,⟨Z682,Z1701,(R u124 Z2691 124),(R (R Z4051 u36 36) u100 100)⟩,⟨Z951,(R u57 Z2078 57),Z2889,Z4139⟩,⟨(R u121 Z1246 121),(R Z2323 u125 125),(R u64 (R u32 Z3284 32) 64),(R u121 Z1246 121)⟩⟩,⟨⟨Z490,(R u32 Z1485 32),(R u121 Z2523 121),Z3835⟩,⟨Z772,(R (R Z1794 u67 67) u100 100),Z2764,Z4069⟩,⟨Z1037,Z2141,(R u57 Z2928 57),Z4158⟩,⟨Z1296,Z2358,Z3380,Z1296⟩⟩,⟨⟨Z557,(R Z1533 u96 96),Z2580,Z3883⟩,⟨Z856,(R u70 Z1935 70),Z2797,(R (R Z4102 u36 36) u100 100)⟩,⟨(R u70 Z1099 70),Z2200,(R u57 Z3014 57),(R u70 Z1099 70)⟩,⟨Z1347,Z2381,Z3515,Z1347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1791722 ok1791722)
