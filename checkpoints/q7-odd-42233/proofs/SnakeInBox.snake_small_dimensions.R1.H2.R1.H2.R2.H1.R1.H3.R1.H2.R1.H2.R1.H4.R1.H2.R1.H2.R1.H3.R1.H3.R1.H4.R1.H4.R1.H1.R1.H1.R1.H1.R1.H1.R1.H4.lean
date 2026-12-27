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
private def s1825498 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 125356540198966) (lf 141841429446674) (lf 141841429446674)) (lf 3557187619) (lf 102762974726248130400632900) (lf 9298240007368016167084)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (lf 12416524441) (lf 999920078253867162) (lf 7852564565)) (node (lf 14966841503) (lf 140200551866551) (lf 140202699579551) (lf 3375401)) (node (lf 128104984289417) (lf 129207314784459) (lf 131407277777063) (lf 3473779))) (node (node (node (lf 1695919) (lf 1736788) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 52232641372183) (lf 132507192090799)) (node (lf 119307280490633) (lf 102816351084699) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 15235080355) (lf 104466222612656) (lf 8302034753247350751392) (lf 3522871)) (node (lf 102816082649251) (lf 14832771277) (lf 16175145189) (lf 92369177608216))) (node (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 999917328870719638) (lf 9372026984762365821102)) (node (lf 120407060603027) (lf 12685107357) (lf 139103053717661) (lf 140203706269886)) (node (lf 125906229502117) (lf 1613893) (lf 15369789603) (lf 3359063)) (node (lf 12684992677) (lf 16040714443) (lf 1071986469458690218) (lf 100066832859176))) (node (node (node (lf 117110136316053) (lf 138553095848026) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 1794139) (lf 1085497268139327664)) (node (lf 14832378013) (lf 34638576148511) (lf 69825364418591) (lf 3547567)) (node (lf 100617059360931) (lf 118211393151171) (lf 130307766132901) (lf 3506533)) (node (lf 12819226791) (lf 5839151171) (lf 139104396091627) (lf 116560312827956)))) (node (node (node (node (lf 13020446866) (lf 138550679928886) (lf 13020446866) (lf 13020446866)) (lf 3959840803) (lf 119311307530437) (lf 1957999)) (node (node (lf 819742003801809042) (lf 138554572243056) (lf 819742003801809042) (lf 819742003801809042)) (lf 1531963) (lf 1810525) (lf 8523800663)) (node (lf 15100813471) (lf 140200551833759) (lf 9371954918371161129118) (lf 3178801)) (node (lf 8560118009301034107016) (lf 129207314768067) (lf 1071984270166999206) (lf 3449251))) (node (node (node (lf 1812111379) (lf 1867876) (lf 1812111379) (lf 1812111379)) (lf 93091568025198314593337380) (lf 103367511432038939215052822) (lf 140203907735759)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 123709890977949) (lf 16980476124)) (node (lf 29139809902627) (lf 103366442483872) (lf 1013430876934635680) (lf 3178813)) (node (lf 837765199746654370) (lf 15906611405) (lf 1925227) (lf 1245208))) (node (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680279) (lf 53332287348761) (lf 132507192107241)) (node (lf 120409073901723) (lf 139100906021045) (lf 9298167940976811278492) (lf 8523751521)) (node (lf 1026919682631049378) (lf 117111747289283) (lf 15772442819) (lf 3490135)) (node (lf 7449485359) (lf 8781650092566125297862) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339638497305) (lf 12765570287955625000986) (lf 974947)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 123710025195679) (lf 3195149)) (node (lf 819750800968704162) (lf 117661570228418) (lf 1044961022799544484) (lf 3424615)) (node (lf 1369155862660497452) (lf 14430150867) (lf 130307900350669) (lf 125356405981236)))) (node (node (node (node (lf 147339658756124) (lf 117660227125306) (lf 147339658756124) (lf 147339658756124)) (lf 12148170915) (lf 121510330671253) (lf 62129856897103)) (node (lf 963870386419851410) (lf 11584834534455804051482) (lf 68725718605909) (lf 7986667575)) (node (lf 1008894837821505688) (lf 12819341473) (lf 123710025212065) (lf 3473717)) (node (lf 58827831861283) (lf 1679437) (lf 1908841) (lf 3391869))) (node (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (lf 93091568025198314593222676) (lf 122610110881943) (lf 131407411994799)) (node (lf 1269787) (lf 33539064504349) (lf 139103053766861) (lf 139104060407996)) (node (lf 55528357437477) (lf 13624713411) (lf 6778806307) (lf 3342661)) (node (lf 7315267629) (lf 7449731143) (lf 131407546245323) (lf 123155503644696))) (node (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730988573316399126) (lf 15101272279) (lf 132507192074417)) (node (lf 1946378261) (lf 12685058205) (lf 53332690034775) (lf 3195139)) (node (lf 30239724216359) (lf 116561924366530) (lf 107598678076773038304280644) (lf 3440987)) (node (lf 7449468967) (lf 123159329751244) (lf 59930565189677) (lf 126455112319016))) (node (node (node (lf 30238650343447) (lf 126459138850916) (lf 30238650343447) (lf 30238650343447)) (lf 12416639129) (lf 122610379350171) (lf 13651122103079349665842)) (node (lf 10805829783) (lf 12819325087) (lf 140202833862863) (lf 3162383)) (node (lf 1035927981531652258) (lf 1663051) (lf 108203214782563847118798918) (lf 3391851)) (node (lf 16174686383) (lf 14698602707) (lf 139104396091621) (lf 138550545711156)))) (node (node (node (node (lf 13691617436) (lf 128655343566906) (lf 13691617436) (lf 13691617436)) (lf 12282388627) (lf 990909030104334484) (lf 69826438291503)) (node (lf 101715094462613) (lf 103916399648923) (lf 53332555767885) (lf 1769656)) (node (lf 11476967587) (lf 12685090993) (lf 123709890961617) (lf 3408183)) (node (lf 129204361732267) (lf 13758980293) (lf 62129454227497) (lf 3359103))) (node (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 999917878962176198) (lf 140203773452463)) (node (lf 10404224882845128286226) (lf 68723570810909) (lf 123709890928797) (lf 140203773386943)) (node (lf 125905424130211) (lf 15235342531) (lf 7181459523) (lf 3424597)) (node (lf 15906218155) (lf 14966989007) (lf 131407411962027) (lf 131951596797976))) (node (node (node (lf 117108525670547) (lf 125358956118106) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530070) (lf 123709622493337) (lf 1085498367919587536)) (node (lf 12684861595) (lf 139100905971885) (lf 69825364451415) (lf 3416479)) (node (lf 56628540203047) (lf 125358554316997) (lf 128108474425541) (lf 3375461)) (node (lf 16040468655) (lf 6107603027) (lf 68727060930605) (lf 139649252048936))) (node (node (node (lf 47832447049751) (lf 139653278580836) (lf 47832447049751) (lf 47832447049751)) (lf 12416622761) (lf 122610245066907) (lf 15168323762)) (node (lf 12819095707) (lf 17114325175) (lf 122610245099679) (lf 3178773)) (node (lf 89464347826477860678582280) (lf 12175328513094859710530) (lf 108203214782563297027211302) (lf 3482023)) (node (lf 1080961229026328744) (lf 14698569875) (lf 139104396091565) (lf 116560447045686))))) (node (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 102762974726248130400632852) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 131957099724906) (lf 118208171532435) (lf 118208171532435)) (lf 1515689) (lf 999920078253801626) (lf 7852564533)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 9371954918371161194702) (lf 3408169)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 13825851550) (lf 1753174) (lf 13825851550) (lf 13825851550)) (lf 33538661834789) (lf 103367511432038939215151174) (lf 140203907735783)) (node (lf 119309428007061) (lf 855787295844221098) (lf 123709890978005) (lf 8389369917)) (node (lf 15235113123) (lf 104466222612640) (lf 1013431976714764448) (lf 3359035)) (node (lf 129204361715875) (lf 15906513101) (lf 15638241449) (lf 98966247473176))) (node (node (node (lf 29138736029715) (lf 138552693194836) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 1777753) (lf 9372026984762097385646)) (node (lf 120409073885339) (lf 16980091067) (lf 9298167940976811344076) (lf 140203706269886)) (node (lf 810742502202319010) (lf 55531042021443) (lf 15772475619) (lf 3408215)) (node (lf 15906218149) (lf 14966972615) (lf 1071986469458493610) (lf 102265856147496))) (node (node (node (lf 117110136348821) (lf 139652607492186) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813353) (lf 52232909905995) (lf 974965)) (node (lf 12684861589) (lf 69823216705591) (lf 123710025195735) (lf 3383707)) (node (lf 127005338427555) (lf 127007486173379) (lf 128108474179749) (lf 3539301)) (node (lf 16040452263) (lf 5839151123) (lf 132507057873101) (lf 117659824472116)))) (node (node (node (node (lf 17717067785) (lf 139650191573046) (lf 17717067785) (lf 17717067785)) (lf 3959840787) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 963857191877664914) (lf 139654083887216) (lf 963857191877664914) (lf 963857191877664914)) (lf 33539064487979) (lf 53332555817045) (lf 8523800631)) (node (lf 10805813401) (lf 9371806279240076607646) (lf 9371954918370892693662) (lf 3375413)) (node (lf 1400875) (lf 981897982156300482) (lf 1044962122311188646) (lf 3187075))) (node (node (node (lf 82814444134824463330082835) (lf 1884262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593337364) (lf 122610110882003) (lf 140203907735727)) (node (lf 7969822186296669536392) (lf 855786745484361882) (lf 121510733455565) (lf 16980476092)) (node (lf 55528088969251) (lf 5033730115) (lf 1859683) (lf 3277119)) (node (lf 1053937981860438178) (lf 8707854109071898132676) (lf 13355938164705535475786) (lf 116558433779736))) (node (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407855654) (lf 53332287332377) (lf 132507192107217)) (node (lf 120409073868947) (lf 139100906021037) (lf 9298154428528259072156) (lf 8389533793)) (node (lf 1026919682631073957) (lf 125907840311491) (lf 15772442787) (lf 3539287)) (node (lf 3154468903) (lf 132505178595533) (lf 62129722712165) (lf 119858042454056))) (node (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639157) (lf 12765561280206010400794) (lf 974899)) (node (lf 6375596059) (lf 11732696719070832476190) (lf 123710025162959) (lf 3244301)) (node (lf 1035923583082487970) (lf 126457663250626) (lf 1062975421309026468) (lf 3457383)) (node (lf 11879702701) (lf 14698586323) (lf 130307900350637) (lf 126455917625396)))) (node (node (node (node (lf 1417373) (lf 123157785346106) (lf 1417373) (lf 1417373)) (lf 12148170899) (lf 990910679573217476) (lf 62129856897071)) (node (lf 1253401) (lf 105016045559987) (lf 51133398294557) (lf 15638143161)) (node (lf 1335331) (lf 12819308721) (lf 123710025179345) (lf 3506485)) (node (lf 10994736874783114616866) (lf 5167996997) (lf 62129454243941) (lf 3416479))) (node (node (node (lf 14161191059) (lf 2080894) (lf 14161191059) (lf 14161191059)) (lf 103915996995749) (lf 119311441649815) (lf 140203773485263)) (node (lf 32437539397651) (lf 68723570860085) (lf 139103053766813) (lf 2089087)) (node (lf 55528894308389) (lf 15235326147) (lf 7181492323) (lf 3195211)) (node (lf 11879686315) (lf 7449862223) (lf 131407546245291) (lf 125354526933016))) (node (node (node (lf 10182836931263069331474) (lf 138552827412566) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 105015777091735) (lf 123709622509721) (lf 132507057856689)) (node (lf 4093878293) (lf 16980091061) (lf 69825498701915) (lf 3219847)) (node (lf 56628003282983) (lf 125358017388738) (lf 107598678076773038304280612) (lf 3490139)) (node (lf 11879702699) (lf 131955422773452) (lf 68726792478797) (lf 128654135607336))) (node (node (node (lf 47830836387863) (lf 128658162139236) (lf 47830836387863) (lf 47830836387863)) (lf 1515703) (lf 121510733439179) (lf 1859795)) (node (lf 12819112095) (lf 17114325179) (lf 140202833862815) (lf 3211535)) (node (lf 1384489) (lf 58829979623499) (lf 108203214782563847118798886) (lf 3441003)) (node (lf 11879686313) (lf 14430134467) (lf 132507057823949) (lf 139650057355316)))) (node (node (node (node (lf 148439304618014) (lf 131953878499386) (lf 148439304618014) (lf 148439304618014)) (lf 12550824099) (lf 990910679573102740) (lf 132507192090855)) (node (lf 119307280507029) (lf 105015911276715) (lf 68725987057749) (lf 15571026104)) (node (lf 15235063971) (lf 12685090977) (lf 123709890961569) (lf 3424567)) (node (lf 102815948431523) (lf 14832738507) (lf 15638257893) (lf 3383707))) (node (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 999917878962176150) (lf 9372026984762366017742)) (node (lf 102815008792731) (lf 11658900734477227884572) (lf 139103322218701) (lf 17114710238)) (node (lf 125906229436579) (lf 14161633475) (lf 15504023779) (lf 3473749)) (node (lf 11879686309) (lf 16040730831) (lf 131407411765419) (lf 138548666662936))) (node (node (node (lf 117110136283283) (lf 126458467762266) (lf 117110136283283) (lf 117110136283283)) (lf 828762948696850582) (lf 14564368537) (lf 1085498367919587504)) (node (lf 14832345243) (lf 139100905971869) (lf 52232909938719) (lf 3449251)) (node (lf 100616656707747) (lf 1630279) (lf 128108474425509) (lf 3391845)) (node (lf 11745452199) (lf 5704933443) (lf 68726792429645) (lf 100067638165556))) (node (node (node (lf 100615582834835) (lf 128658296356966) (lf 100615582834835) (lf 100615582834835)) (lf 1515701) (lf 122610245001371) (lf 8389566565)) (node (lf 14966579355) (lf 17114325167) (lf 140202699612367) (lf 3408153)) (node (lf 128104447402149) (lf 120410416455883) (lf 131407277777123) (lf 3359091)) (node (lf 1466419) (lf 8043744303020015894674) (lf 139104127590605) (lf 117659958689846))))) (node (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 102762974708232082422267924) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 1515673) (lf 990912328639266970) (lf 7852433461)) (node (lf 10805829789) (lf 140200551866527) (lf 8265145767599913156766) (lf 3522857)) (node (lf 8560118009301034123428) (lf 129206509461699) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 1204243) (lf 1785946) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 103367511432038939215151126) (lf 132507192058063)) (node (lf 119307817394313) (lf 855787295844221082) (lf 123709890977997) (lf 14020088509751603462204)) (node (lf 8338730055520019054755) (lf 104466222547104) (lf 1013431976714698912) (lf 3391803)) (node (lf 129205167055019) (lf 14832738501) (lf 16175145129) (lf 100065759117336))) (node (node (node (lf 46730922074131) (lf 139652204838996) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 53332287348821) (lf 9372022478413690945710)) (node (lf 102815008776339) (lf 103916399665325) (lf 8265136760400524181660) (lf 8523849841)) (node (lf 1026915284316102818) (lf 55531042086981) (lf 15504007363) (lf 3424599)) (node (lf 15906349229) (lf 16040714439) (lf 1062978719843958954) (lf 1376296))) (node (node (node (lf 810733705035423890) (lf 125359358771296) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813337) (lf 52232909905947) (lf 958547)) (node (lf 14832345237) (lf 69823216705583) (lf 123710025195727) (lf 3178761)) (node (lf 127005875298467) (lf 127008023044291) (lf 1062977070778040516) (lf 3359079)) (node (lf 16040583343) (lf 6107586627) (lf 132507057873069) (lf 119858847760436)))) (node (node (node (node (lf 1245321) (lf 1523770) (lf 1245321) (lf 1245321)) (lf 12282405043) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 963870386017198226) (lf 139654889193596) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638576115755) (lf 68725987057755) (lf 7986798679)) (node (lf 15100813469) (lf 12819341497) (lf 1843297) (lf 3391797)) (node (lf 58827831877675) (lf 1053955576194228418) (lf 1071984270166769830) (lf 3219847))) (node (node (node (lf 10134659219) (lf 1917034) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 119311441748119) (lf 140203773485287)) (node (lf 7969822190145161576584) (lf 1548349) (lf 139103053766869) (lf 16980345020)) (node (lf 55528894275619) (lf 6644342851) (lf 6913040483) (lf 3350935)) (node (lf 3020251173) (lf 1695823) (lf 13355938164705535475754) (lf 117657945423896))) (node (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730989123407855638) (lf 14564384981) (lf 132507192107185)) (node (lf 837756402579759250) (lf 139100906021021) (lf 9298167940976408625308) (lf 3162371)) (node (lf 1368103) (lf 125908377182403) (lf 8634112179769926238370) (lf 3359067)) (node (lf 7449468971) (lf 132506252353743) (lf 68727060930667) (lf 123156577386536))) (node (node (node (lf 954862087519273109) (lf 138553498501216) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416639157) (lf 12765570287405265141786) (lf 811091)) (node (lf 4228112407) (lf 12819325111) (lf 140202833862871) (lf 3260685)) (node (lf 1035927981128999074) (lf 126458200121538) (lf 1062977070777794724) (lf 3539303)) (node (lf 132503030849709) (lf 14295916739) (lf 139104127639757) (lf 128654940913716)))) (node (node (node (node (lf 1679517) (lf 125356808634426) (lf 1679517) (lf 1679517)) (lf 12550856883) (lf 990910679573217428) (lf 69826438324327)) (node (lf 13745439023113) (lf 105016045559963) (lf 68725718605901) (lf 1900760)) (node (lf 2885984291) (lf 12819308705) (lf 123710025179297) (lf 3522869)) (node (lf 96218878664867) (lf 6241755205) (lf 57731273498665) (lf 3441021))) (node (node (node (lf 10403111059) (lf 117661971955796) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 122609976631495) (lf 140203773485231)) (node (lf 50031738724379) (lf 68723570860077) (lf 123709890928845) (lf 8523735103)) (node (lf 55528894341157) (lf 13624729795) (lf 6913024067) (lf 3375445)) (node (lf 11611234469) (lf 14027448523) (lf 130307900334251) (lf 126454038577176))) (node (node (node (lf 117108257235091) (lf 139652339056726) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 14564384921) (lf 132507057660081)) (node (lf 10805813403) (lf 16980091053) (lf 69825498701911) (lf 3227907)) (node (lf 56628540153895) (lf 125358554259650) (lf 107598678058756990325784612) (lf 3342685)) (node (lf 11879702695) (lf 1728595) (lf 68727060930661) (lf 131952670539816))) (node (node (node (lf 47832447000599) (lf 131956697071716) (lf 47832447000599) (lf 47832447000599)) (lf 12416639145) (lf 121510733439131) (lf 1859763)) (node (lf 14966595743) (lf 12819292335) (lf 122610245099727) (lf 3260687)) (node (lf 89464347826477860678582308) (lf 58829979639883) (lf 108203214755541699262988326) (lf 3457387)) (node (lf 16174686381) (lf 14430134419) (lf 132507057823917) (lf 102266795671606)))) (node (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 1761367) (lf 140203907735787)) (node (lf 119307817394327) (lf 105015911276699) (lf 53332555767837) (lf 15571026104)) (node (lf 11476983971) (lf 12416589985) (lf 123709622460577) (lf 3473719)) (node (lf 129204227498147) (lf 15906480331) (lf 16175145191) (lf 3408255))) (node (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 972895731106496662) (lf 9372026984762366017710)) (node (lf 120407194837147) (lf 12685107381) (lf 139103322218653) (lf 17114710206)) (node (lf 99517413531813) (lf 15235375299) (lf 15772459235) (lf 3490133)) (node (lf 12685025453) (lf 13893198023) (lf 129207851638955) (lf 139648178307096))) (node (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 15101272217) (lf 1085498367919390896)) (node (lf 10805813397) (lf 1564735) (lf 69825364451359) (lf 3482023)) (node (lf 127004935774371) (lf 56630687883331) (lf 130307497681093) (lf 3424613)) (node (lf 12819226795) (lf 5704933395) (lf 68726792429613) (lf 102266661453876))) (node (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 12416622761) (lf 120410684874907) (lf 8389566549)) (node (lf 12819095703) (lf 17114325151) (lf 140202699612319) (lf 3277083)) (node (lf 128104984289447) (lf 120410282221763) (lf 128108608643271) (lf 3391859)) (node (lf 3691421747) (lf 1744981) (lf 139104127590573) (lf 119858981978166))))) (node (node (node (node (node (lf 1597603) (lf 131953610063926) (lf 1597603) (lf 1597603)) (lf 3691405347) (lf 102762974726246480931749908) (lf 9298240007367613317292)) (node (node (lf 118209782210711) (lf 139653681234026) (lf 118209782210711) (lf 118209782210711)) (lf 12416524441) (lf 999919527894007962) (lf 8523800679)) (node (lf 10805829785) (lf 140200551833775) (lf 9371954918371161194654) (lf 3244331)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 1071984270166999238) (lf 3252619))) (node (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (lf 93089501971846011145191444) (lf 103367511405016791359471638) (lf 132507192058031)) (node (lf 6789122479188201341064) (lf 855787295844155546) (lf 139103322218715) (lf 139104127525053)) (node (lf 1351717) (lf 104465954111648) (lf 1013431976446263456) (lf 3440955)) (node (lf 129205167022243) (lf 15906480325) (lf 1080992019110461608) (lf 102264782405656))) (node (node (node (lf 46731190509587) (lf 119861129461846) (lf 46731190509587) (lf 46731190509587)) (lf 31339772698647) (lf 48934106603545) (lf 1974385)) (node (lf 120407194820755) (lf 103916399665309) (lf 9298167940976811344028) (lf 8523849825)) (node (lf 1026919682362613922) (lf 1459221259950268482) (lf 15504007331) (lf 3473751)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 1071985919098699946) (lf 116559507521576))) (node (node (node (lf 954848893111279762) (lf 126458870415456) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772715033) (lf 12765570287955625001034) (lf 958515)) (node (lf 14832607389) (lf 69823216705567) (lf 140202833862875) (lf 3178765)) (node (lf 127005875364007) (lf 127008023109831) (lf 1062977070778040484) (lf 3408231)) (node (lf 8781505959783715651750) (lf 6107586579) (lf 139104127639781) (lf 123157382692916)))) (node (node (node (node (lf 1376393) (lf 116560715481146) (lf 1376393) (lf 1376393)) (lf 12550840499) (lf 119311307415701) (lf 69826572574823)) (node (lf 963870386419859607) (lf 11584834534455804051498) (lf 53332555816989) (lf 7986798647)) (node (lf 15100813465) (lf 12819341489) (lf 123710025212121) (lf 3424565)) (node (lf 58827831894059) (lf 1053962173263995074) (lf 1071983720075411622) (lf 3375485))) (node (node (node (lf 10403094675) (lf 1966192) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 122610110881991) (lf 131407411994831)) (node (lf 7969822190145161560200) (lf 33539064504365) (lf 121510733455517) (lf 139104060407996)) (node (lf 29140078370853) (lf 13356277955) (lf 7181475939) (lf 3547567)) (node (lf 4094042157) (lf 6375989319) (lf 131407546245347) (lf 119856968712216))) (node (node (node (lf 46732801155093) (lf 128657222615126) (lf 46732801155093) (lf 46732801155093)) (lf 93696104703966975552176150) (lf 119311441764505) (lf 132507192074449)) (node (lf 981871590655615122) (lf 12685058221) (lf 1826911) (lf 3187075)) (node (lf 56627600613411) (lf 125908377247941) (lf 1876069) (lf 3391835)) (node (lf 4228243495) (lf 132506252353741) (lf 68726792478821) (lf 125355600674856))) (node (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 12416639145) (lf 122610379350219) (lf 679987)) (node (lf 10805829787) (lf 12819325103) (lf 123710025162911) (lf 3326221)) (node (lf 1035927981531660455) (lf 126458200178887) (lf 1892455) (lf 3359083)) (node (lf 11879702697) (lf 14295916691) (lf 139104127639725) (lf 131953475846196)))) (node (node (node (node (lf 1679533) (lf 126456320278586) (lf 1679533) (lf 1679533)) (lf 12282388643) (lf 972894631594852500) (lf 69826438291535)) (node (lf 84628054252196339615170568) (lf 103916399648939) (lf 68725718605853) (lf 1900728)) (node (lf 11208532131) (lf 12819243169) (lf 123710025113761) (lf 3359031)) (node (lf 102816082665643) (lf 14027432139) (lf 62129454243881) (lf 3473789))) (node (node (node (lf 12013723795) (lf 119860995244116) (lf 12013723795) (lf 12013723795)) (lf 103916265447589) (lf 122609976533143) (lf 140203773452495)) (node (lf 50031738707987) (lf 68723570810925) (lf 139103322218709) (lf 14093884494345342271550)) (node (lf 10773348923201055662114) (lf 14161600707) (lf 6913024035) (lf 3391829)) (node (lf 12684992683) (lf 14027448519) (lf 130307900137643) (lf 128653061865496))) (node (node (node (lf 99516339626131) (lf 123159932829786) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530086) (lf 15101272277) (lf 132506789224625)) (node (lf 10537361557) (lf 16980091037) (lf 53332690001951) (lf 3326211)) (node (lf 56628540137507) (lf 1026937276964839618) (lf 130307766132963) (lf 3514795)) (node (lf 12819243183) (lf 5839167571) (lf 68727060930637) (lf 138549740404776))) (node (node (node (lf 47832446984211) (lf 138553766936676) (lf 47832446984211) (lf 47832446984211)) (lf 12416639129) (lf 122610245066955) (lf 1728691)) (node (lf 10671579287) (lf 12819292319) (lf 140202699612375) (lf 3522835)) (node (lf 89464347826474012186542088) (lf 58829979607107) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 16174686377) (lf 14698569923) (lf 139104396091597) (lf 1490998)))) (node (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 6863008549520194945170) (lf 47834326425623) (lf 132507192090831)) (node (lf 119309428007063) (lf 105015911211163) (lf 68725718556749) (lf 15571026104)) (node (lf 12013854883) (lf 855787295642878112) (lf 1013431976714764496) (lf 3506487)) (node (lf 129205167038635) (lf 14027432133) (lf 15638257833) (lf 3441023))) (node (node (node (lf 7748434236364146507923) (lf 128657088397396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 999917878962077846) (lf 8855513644349823500462)) (node (lf 102814874558611) (lf 12685107373) (lf 139103053717709) (lf 17114579134)) (node (lf 125905692598437) (lf 8338874188302428700867) (lf 15369789635) (lf 3539285)) (node (lf 15906250925) (lf 14966972619) (lf 1071986469458690250) (lf 98967321215016))) (node (node (node (lf 117108525703317) (lf 131956025983066) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 1008925627905638552) (lf 1085498367650955440)) (node (lf 12684894365) (lf 34638576148527) (lf 69825364418639) (lf 3514795)) (node (lf 100617059377319) (lf 56630687948871) (lf 130307766132933) (lf 3457381)) (node (lf 16040452267) (lf 6107619411) (lf 132507057873125) (lf 1474612))) (node (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 12416622745) (lf 999920078253867210) (lf 8389566517)) (node (lf 14966579351) (lf 105015911309487) (lf 140202699579599) (lf 3178789)) (node (lf 128104984289445) (lf 129206375243971) (lf 128108608643239) (lf 3424627)) (node (lf 3959857203) (lf 46734814781461) (lf 9298240007368016167116) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p1825498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28ae28084ff0045289e513862b0c5228ac517c501004528b62d0856c945718a43158a298d7e0bf40114a278d761af427f8501144128960ff81fd0fe9288e34286831075283e1f48a0e94430bec0114a1f8742197250dc02311aa286a50ec0230612286e28086be922f04cc48b8968943303f4220433b8902120c19d838c942f14b4297887a93ab036424249bb8d221e2e4dd89d50e811bc63c586f0922f245c1144a1586620e32509c0e312a9284633889d50845283e2268414941b07fc1144a0b815a02bc016809094130acc3ca86a4940f07f44634a05842a097a39cc7890e71280e10a86788ebb1e243ae47218e5e1c82500c03b019927fe29d89fd841a19e239ec3e908711c4e39e8713045527ee2e589f687f7000c00383fa93f3228439a49f78a5e154a4fac24d00ee092a4f9c9db0499270e00280cb138527c633b838911460a8424349ef84e60c9a4f6c20f054927ae03080ae93d301041a0841693cf153433c49698d0604cc47b471792d21c5a4f2c5b90555278e22a896e93c3013c11649df82aa15ca4eec1550db319c42b986d90ef9276e3cf871b8f121c6a3b4c7890ed127662a185be8e3f1d243ab871e93af028c04f803e8a9b000c002854c93ab1d0c3c9877c8e831a443a049d38d0a26d23a0c07508491b8e39a869100ea1b8c3a08424939f273c11549d1891214924e7c72b0e1527361fc80cc939709f434b49c987ae100a4e3c1650b1d271625386ac93870e3424346db8db61a924e0c6150ae526fe0aa8574937b167434b49bb840a19c2368c78d0da11ba6374801a937301d412749b7809608aa202c04f080926d61eb86cf809e100a366c6cf0d9926ce027822a927b0fc449e466b831a06442348467016a02dc1bb83730dcd19a63348663026619ac48b85528cd719ac331804f026609a411649b186620e641ab49af87d61202498c9ad123a17dc49849ad8d5a1aac2608954935708b41178261055a0ca24abc3cf12ad26a601b8088923b0b5c48e49a787460e7c2b249a58c4e058c2c449a19342268e25d85fb0d51268649c86a90d5612f448e499f8d761afc17e88ec92ef0d9c4bb499d8752006425e860493370e941a8499987e60d944cb85870882189c31280870045265e00383650b0e162c3138168932b2194228884a9327209c4c8c4511045263e1d28356931b20bc3e285991051262e313865e930b26042fd85fd1309262629d8568930f26042fc85f7130b22dc00c898385ae1ab24c0c6a90d560b5445b497f905616543e2497d81e203f419248b7896622da3b7c3c1076a197a231c6a50f1e1b8c3b7877b0b56118c338497b85f21afa4bcc2d30479239631388e4928f03841d4894692ef18942c3497582ca096a4b9c1c1003125c6295814d0b1125be13f869892db09fc34b496b8c3a1aea4b4c79b0eb11d163c487448e571e6c3a046f58dea1ddc395496585b60b644b249678a7a19e2492c279124925962fb801892c7083c15e823a92c30acc148495f8cea17024a4c3f112912576197836a92b7032c15549598be60062382c2d30d591b86370870492af17cc33049558bee251a36dc6db0e71250e176894292a70f1432f495189fe253e31b86ba917f07840114799917e1e624a6c59d0d291ca6136869885771ca415d494b84f61a62386c7930e192526271843a8eb71e4c3ad49478bf200624a2c2d304d60c8a4a1c21504b110161eb8404928308341368258927f19c4385879b0ef524f627a893b870e121a49cc5fd003124de2cf893585061a5a499c6230d7924c625f86a88f231e4c3c8492f88a21a52496c6b7122a1c2a495c44d0d3124a6450870a924f0bcc44f46d98db21d9a492c1f7065124861f5892092470e2424349218946120238ac6e10e29247e3158022923b0b5400c46df8dbe1cf248dc22d12331cf4389c7570e251cde3c98736922f1b7438849158f361e62489c4f7088108c61398696844f089c33382308e471b8c391491184e61a62487c27b065124362cd86949217179c35543b386be108c1d985709213108c483c6b70e8a1e243cf490584f61a5a481c309060e008a480c20d04da096a47fc1ff056608a247ec1fd04c60554116857511f71c2c3b2c79b0ec923e61d2801891ef14b42a948f588ba1a62479c2cf0031235e1cd88d691e30fa4226843a91df15a42b383a706a123b61e288dc91d70f1401148e9834e171a473c52f0b9616b2472c6250045238e30d85c691c314bc2e785aa91bf1e6c3b748dd83ca008a46dc39d0372006246cc39d0909235e1ce86a891ab0c14181802291a7150433c48d18c521aea03bc07900ee232a467c24b0ae6233638e876b8ef21daa465c15702b2227644e80008ebf032c24046dd8dba1d7a464c1330f99231e03a824c918b055412548c3917e1d02460c4fb004522fe3718734917b121445dc3f911730fdc00448b78962006245ac2cd0bd922ce16682cb003122c610d88af843a0022456c5c10b8e07141ce80189157030c2f648a987020062453c6350de718cc01146e98de61b4e00886d30dd1229630585728d9b1b3400048a38a920e242e246e780020044366878b0dcd22863cd87168bdb17bc2f68018913f083c15e82a4913b006c368878d0de5226e379801a8db71b6c3ca489986660cc42df489787e622561fa80089127020421e4891869a105a447c0d70031) (q (ReplayFast.packedGroup 6 0x2d9e5628a4d16cb0b545224b638a661d3a5b0c5710cda108a5a4c21716912d7e0aa8aba96bb0cc45adc39906a52d66339841896af14b44404b5586a215aa4d9c26913652d4e1eb8422961f09a41738b0f0da52d365a6847e969f1dfc2e2448f891e2d3a5a8c54b0cf12d3e05a8468969b03ec2424b4b871200225a4c16104ad2d1e06b802f00c926de06b841885cf07fc15889b685cb0b9c172889a8bbb17743be4ad7840a2b5a53dc49b14f52d1622d87a8804f009c1f18424968716841184b41889a116c3d64b3f941a2c3c59ec1290dcd2cee1a6841287bb0f74024840296731dac3764b378a5e1fb259ac9550d552cce3f6860d0fdd2cc62448b2f855a1ab2596ca8507a12cae35686ab0bfa22da594c8670c2a21a2593c86b0c1a21a2592c11d03512c8e17a802296430f5c42a4b1f8dde1d642a94b1d88aa2b3a58dc44109ea008a0e8c367004507260e481d102e92c66297882c962f14bc4274b15850a09cc3d24b138966260a588c7b315fa212a587c2af025e2832586c5a10d2d2c2e1eb8424961307fc158805104552c1e07a832494971ab43548a4b09010d1e56284b109660d1a526c5ed0d55275625686ad0d5207141f58a4d13aa179c2fd801901b2038c2428419160b0efc50a49d5895a1ab435481c507d629344ea80e30032235c242802f155527560e283eb095a10641d3835300320cc44ea4b038c36161a580c9930d312bfe11683ff8cda0ffc2aa491b809e246c36743db87b60f743664afd88aa2b0257dc3d9104102a604080a88d9f112c3674af9809e1e8257bc6ab0d5a13042f64af589a62092579c44d0d2927a63ad870d0aaa27a41164af1810210ea29cc53915df0f943a7414f82a6053c44e4aed8ad215940e18142934f269c1e84aeb81020962574c15513812b9e13987f695cb1aac46b8ae381ce1312570c007022e23ba56fc827088a208256ec5a10acd2b6e17188c495b31a542cd882a8d3f0a1434f4ad785c6093256ac3c506d12b4e29d859b0b0d2b4622d8acf84ee1a6205bc0b70dcd2b3622d8ac0959720b4398cac5098212fc1a3c5ed123a1aaa000c34700021cc2564c1ff0e9d19ae39788df0cd616b2563c2770d2d2b1635486ad05ae17b2561c21702d52b061428698957f1d3c3ce449989321cce1a2840086f3226c3998378957b2af455f885709b2212255fc4d309aa211a55ec86f10aa13444314abb840a092a0ccc1990b852ae620b832f087925660d38958956f018c168823c956b03d40884ab383be078c0924ab182c6163a557c021077e171c3c081a8938314cc34389c0955b21a4246885c95532aa444385cf10f12aae07d80cc9553221c5528878954f285c2e78550954b14bc2a84a97952e220c2e78874937f21e43ec8881101614b434789be95470f1c3218aa1803a142a283c54b042219e2281c507003e140a54fc3ed0a9219e254ec0ff01152a6e2a28586953308f4121821102892a5e2e685d510e52a56432848d10b12a4e400878d0fb52a4654784c908252a3e20b80e5082526660428258932f06cc2e0491786620d243c947898006084c3c4479b802a033220fc41f049d1e4e2df87810c0d1dfe08c877e8f1b04cc47f478980b61e1e11f823d038205123c2c217043200223c1c389067d1e062df81b90b8d1dfe0da81428efb04c447b47778b2a245a3abc54513311cb62a2899680231cb400840018e5a000236bc7770dad1b563c386d48e671e3439946f78f121bda3a7c7930ef91d363c9874e8e4b1e4c39246ef8f361bba397c79b0e9900ae397802a8ea71d5c3a947498eae1d22338c7850ce11dee3c186708def1dfc33846ef8ef619c2376c7810ce100ae37b802a80231bbc00846eb8dd6004236bc6ed0021000636b80008dab1b5400048e98a9623a24fac68f13e923f634788fc85d7183c17549178d06245a1d9c68d0765279e01d89e693870fe44e14a578b26295a49ac5a31269294610b8a5092d316544b449a58a8e269247fc67f11fd238e2a188e292c709ec4b14a1587322852546c38708fd2a2e1618947928e0ca2544c5e10d552a1e1e383b90cbd2a1632d83bb0cc11de60df83288eeb1de43ba470f8f121c3a3b8c7930ee12a0e06a8322928f1aac4a386ac9503178c2f280188de30d9c1e4401b8de2006a53fc1b9035529f627686be94f7123441b4a798a3a198253bc65b0746197a53ac0f5064d29ce0fe869100ea0994127871f085129c6070801894df043419246d18da200024afc95f054529b6020822a94d70b0c3554a69805e035c03546f5823e04741514611836a0a8a0abc68f02ae14dc2b942eb8c22184c00d86f505d5299e0d382a294cb0fc433c4a6381de03540884a61821203240814a5f801a062252ec5a30d2d05f60be832694b70f7c41b4a5980de09724acc2ab0546036445644218842093a300c5f512b117fe2ff80170c01279e01e89e694af14b4343860f0ae50a4610282e30521295652a868b0d22215252ac7fb0d12202a529c8810d122132528c16504bd293e00a80130c0529361f584ad0d5a26bc525c47f038a036446b8018949303f408088f0948f130425f8018948b12ec25e8018948708fc11d80e300cd29061d183d0947f16944e5477d8efa19c2467c155119d28f621788bf0b1928ee3158a3986061af251bc5a5126928d627f88d0946718ac518c2fb0d79) (ReplayFast.packedGroup 6 0x326628b810d1502197264bc451087132563a7879d0d6d324e08082fb09e2008a648c4e50045323e1398256991b18e40114c8b8fde1b143f94c89870e0e241b44c878fba08143ed4c8587360e32641c81b102a1f0c40b82eb0fe9320640a81330f852a4e54987c098ff004c2664c7d806a03325f5c6bf17d61aea63dc593105d29ee53d88390922215a0afc15f04ad31e613a8c77855604740b54c7587ae1114508867106be0d7439089f498e703fc5b94c71860e31aa637c4ff18db18cc35d4c6b8c6a1af261ec1e50c7d2f7e5ef8bc0986b0bf45104beb81fa23b25ebc13312352dce0f1802285d717541754aa78b2e2f5a4e7c1fd139d281e2d48aa69333099450345d18b262faa09ac5d1026918f63418b728c7708644cc44c78c76008431e44c38986005426349e98d0627a25ebc68f17ad246e342891a973307fc5cc47138d0a1c4a5dbc685176d273e13289ce922f0ccc48b4aa78cf62a9a55cc3ed1571301e3448c3493c31a144f04a078d22281a5f5c67b180d04d6341813487ff1a041ff46cf8d0a1b3a4d9c68513652abe1e38aae8bbb16542ee4bcf8cfa2faa096c68302590f7634283dc96131a145844ab18a8e2ac2163c54b058d0ebe31683ae84df09bc5e74b2583b62c925b0c3bd187915762ae8b60972f00d45cb4bfb806a2fea634c2c30d59319e001813b1485319610d867898c725b422f4c618006019262fc20d148630c4001842298bb00140664c5b8b42241262cc04f04ca08aa62bc11f02d1107e20f874098ab04640a2491387e2244a0adc15b04ad314e17986bc98a307f41274c4f800e0da2626c41b082a0fb41a94c4b959a252c0324c49800a0192623c91115fa0222622c52d0ae5310e1068b9a9883045c0a24c3f8f3e1d145854c3d866a0daa61dc5e10d51245e1a6891695870964561825c9873166c34b4c3787ee19e261ac07309c210923afc3f90ebd30ce1c4847e986308fc0168a42985f032c1544c2d8b9e154a615c0a300d90d5e19983569853032c2424bf186660d4a175c68f05d52eee131877696c30ccc6054b39840a2ce2463c74f0e32231a01cc6f502d100de01c80370cf119be2d282750d2d107e348866f083d2d6e44c8b5a88531fd440f8ae91031108e12d8bf104b10b1e0d385c4858b0b14163801887c71d943958b61084610a430b866d07c20f8c5dd4b618eca1cac5b049d3888e274a613c3e9089a104a612c3a901ce0062611cc21097a29144aa82cb0d55308635686a9059a255260fc5ed05b61ab22eec67b0bb930760fa83209837008c2808c1985fa1afa518c639146127de1f589f7135d305e1f783ed00112f860fe86910d062f8260ac67704ae096c07e808a982700cc0344c1181c60192607cb5f0d22092c126815500ea1ed25afc84d10221a3c5af4c0d81ce036c15342eb84c60baa605c3a706a5302606c80cc980f175447b4c0585a603843564c0381ba0c923bec0e102211b9e06d80ce875f150c2c741b1847a090413e8144826314b4098812b039206c2100c427075e1092095c8f70efa04aa0d8c14f113605d40d886d28393054c0e48572826304c4095c12b0dcd04b60968201045930062d2869c97ff150c3188bcc97fb18b435e4bfb81ee022a325c64b0a490ae6043825e80970ae4025822697f307541934bf785ee022a5fac3df09a210925f9c47f078e16fa5f8c1e102d52fbe17c86bc97db111c3a04beb87b212442014be9834a0aaa59ec1a50b8d04be0978b3c97cf03c40484be58b3e1a6a4dac5330ef51c4e02784470e2626d2371c3d90d0a111c4da84d90dc52e8e0aa8ba285d305a42c740b9805202e2038c68b05d201c41264be387d610625f0c52d14212f7e494822a97bb08fc186824097330f645cc4bdb862a148a47ac28511e92f6603c842493f716644fd4b99809e2e625ebc60b13bb14cc4ee4bd583b207e25e9c1ef03cd2f4627386be979f057c17a825c979b06942e04bcb820203ec1534bc989e223425e3c45112952f1622a8bc3850e1a624e7c68507ae111c02789cf0e812f0634888c6977f0da42c74bbd85e61afa5ddc57500e6053a5dcc34506861b9a5dbc44507ae1d0446186ce93ef0efc2424135826a27da5dac5eb0bd200625d9c06104792ec600a80130c092ebe16c82db003123e635586a905b20b6c47c4bad8d561aa42b380e712e52eae1268ba98e4219c25d3c9d5095a1ab435482cb059a2e961d3801897471d9c2b94ba1854a06dc15542eb83fa164c296896902aa1d643b288a10ae6093c12580ed05d52dfe4f682a903ba29fa5b4c21b001127ee341852f16d227ea25bc4b70d521ab40e28b7f00320e8c18d852896ff037c0718b7e973f2da42a84b9d87360062581c54316052e6e136825697331a141598491123308ac48c8402972f03dc0444b958a8a2e4e2a38008839f09340e7824e9723010c101822a914b14cc4524b8f8c3616225c6c12711fd2e2e21e83c312b92e2622b8910970f13644254b8583ea0c925c1c3d908d109c60fa865c832704540d681928153043c13880a897031b7c3bd4b7f896e106c294852307720e7c1e94b7d801e02b25bdc3d70f8d2de65078417096a2dde197835296eb0fac251841496e716644fd4b71949a2dbe25e86ac96db148c29483b907a527ee09989fa96d7115c34c4b67958a12f45b34b698dba1bb249cc5fb1271))) (q (ReplayFast.packedGroup 6 0xd64002879a8b072ca42c18d131a8e351617780229a6f34e4405868f11012ca62c18d131a8e008c0eb81dd03ca34dc2a085630b82351450a8cf11652036406a8693065110be21783689a8f040407c89ae84a7094c34c4d4587d6000c67888c9082934f622b850a952f2a5c69e88769a871a2c3fb4c2d8cf630b269bcd370a9634ea69bc01d1a26001c0018cf1019a00541a94d138b06001c69b8d130a82158c6a18023019204042418a1507020d426a1c21b03c235060d081249a7f0c140114d3d910a172c4444d378b0634da69dc1e503ba170269cc6870d16200a688cd1110ee1a044214d37800e0d541a885410ac600541cc8b29965234ce08080f909052ca60018023117e03340ee84850cee0492464c0d70199160e2c18d33165223241f5801f00420c2c2a082170cf1232600f85831652001c0018353002a03344fb45558d8e15544648828955333245548d170d8e219269ac7e70d8e1fca699cb2907d613ec23f8d3187821aea697c1ff12c12ca60038d130a82158c594837b16a934b629985729a5721041eb8850996732cc3e64d2987e210e2594cd130ac615042c1801f000e000c5948b55002a033424184e50d52349e2d08d1c9a4b23cc68ac26b0475342e40883d7101d2ca668985630a82160c00f800700062ca4066801516a92ca627d84828b07086c68a83eb11a634544fb82950d5e0fac2c1800705ba0d042c8859d06a60e641638d0b08fe133c27a84e514a634940938833106215565948a170eba20a433d85549a4b0fac23f84f50b3a294c27284cf058e16944fb82950d5e0a2416e859105da258c06988331a462ca63cf86b70d8e2ca2691c75d1052345e50b8cc9140f155450387ed02661f4a529cd1714a62152690c3130cb921ce439861510e134562c180070b420d52685c4fb1a15160e10d858307d6234c2c189f7052a1abc68a8d2109ca3472690c58307d6001c23f837b06a5034e43b887f0fae20243f881fd01a5347e2a386788b073454689858309ca1aa468ecd191061346e03a87a882df05bc0924a538d0e294a50bca1710e614cc4384d199a32222c363886a9a331b14365886e9a2f1a3452945839a2e158c2a08d150436001c1a8858307320b1c24184c7053e16040924d17800e0fc423f837b06a1345610d8021000e0c0427d8d150a82158c2cd85a30cf205bc1f5812506a20a7c1cc84829a2b13ec10d8d1307d611fc33c837b17e1344e00383549a2319ec33e883a9a1f343c68887ab089220e2688c445088e1ec2687c849106a112c3d64d0d9a1a1a44347884c9a1b1fec34688028b07158c2a0821b000e0d441cc839f09060f2414f836d0b060492685c47f07d60d5264fc68b193d34262978b9e9a0f21fc248885a9a0b08741554c3387ee30ca5b7c2df05c2226a4d0cb6f1341340e1cf83a50a51340617a832699e70b642fc86aa883f1d0c38c841e99e30fac4fb8a150909328625683eb16561aa42f3893901b2038c4fb8485142a1062227c20b0ddd02de030844e816b02d405b41678a0213fc650816719e619d410b8cf099e7059c12f8cf3086e2ac2650c2190046059c6504cff8d521ab416b893899fb122c3674cfb8c561af267cc417151e019267bc4f10d750c26184807d04b933d61b28008991b021c6464cf3857232846468b9519e333c400442b986120ae2678c3650b1d339617682a487a70f4c29446698b9619a2591c1d70cb922561e3810111b91b9617b8b228b0b14040438309003a29442c28ce5112a1102005c6e5001533be072806699db00641a7841299d7290c0338013028906ee0dd81f899d30edc1b44ce788b232bc20a4c8d8c6e3232672ca2b07e61102023c4e9008d338e1eb8689142133861d48ce1064a0c840708285003206e415382a314c603bc10e84a7019d33861d481bf0032036c60682a503a6086c0fc85e1035529c61418321064607cc5384cdf8b8616fc09181a899bb0bf435e4cdb94761af4314802291e70b444794ba5941e309c0718ba4915322a42404cd987d626bc454c47f018622a24fac71b0dee14d44fa4cd78ce6171c3c08b2499ab0fe4004496d8b4e25b239ec44d0e79259635689650d512b562c48ad50b15068e0d1802299271aec64986bc99a718e435e4cd185820afc00c4ccf8596291a666c2ed04ad332e26c8824999319ec33f87e8998f0f1c0114cc58c3e188401146e785520a8c07c86e699870a8c152819f1983030c00c4cbf895e12ac00c444f87d2113c20b4cbd80c2037c0708bb30cee1052616c52f185932ee0e08148997303640674cb7975e1aac0e18240996b1af45b9825e99671ffc0aa88669227148c29383a107a50aee0e281c30485072616682cb052a006445b8381090506be1e083f1090e244c23f817581b611aa076c02d0111034e13181550d1e16542968683026615543ac87630eca22843708715188a15d4125824f039205d4114822d076203b40d780d300360aea658c1e302d132be25a84b9003132b62558484995717142df81df035132a60468102994b16fc65285c2994f00340c14ca58a96328e0ee81a8983f307c3544c0185063002059c3bd066a0e2a023c381003212a405e848080571b4c3688047016600aa650c08504bd31f631c86c288d703dc63e40eb8c2a1fb205cc46b08ce03ac05c4c9f85c608141284c9d8d8a1fba64dc4fd0045) (q (ReplayFast.packedGroup 6 0x23226cbc43d1b2b00b4004419d8a9606742e2405980b200226c9c47f198e1212643ca25190d351e17187f8998f03ec4644be7903a0b8c4044789815e1e245f380aa98532d741a983a508fd2a36256898e918307c432e42538946263a01dc25318520fdc1988333198e2a3401d85a1118229ac6a54a21905e26c6362883085270a4c307860d10f50a4e43e8615110500ee1298c29198e0fdc5468333066200ec4d884a3095a0a4c68e88c187ee23046a3429384a630a401d89b1197e104400385a5057e0a4c51081471ab709ec11e4293807626c465f825318520fdc0fa8007000a0a4c6ad4d8589ca0f22614c03b074a094c61485590ac62d541f58d269b03098c3e24a21841e28826afc5a106a5353e0ee81d7038d331e199833107ee171469d8899053e121c0808cc691830c0c4604d479abe121a698c19f0b892a360808a8c9a4f22c433c4b17962e212a510c21b028d276e1078d84927720142e6880685270a6c14981c684a700ec1d282530ab2158c4ed8d3b127628842d08b55094612b468e4a21800e3604510493b93b6094c2ac8d3b0ac600ec1d28d2714422d541f584af0cf20bf449d4d2788de1ae42df4b5b8476090c10980669277280449d802294430fdc002838916b5276e129856300760e9416e8d31099e04046a3834d144216842cd85a3001e364c5298d2709ca12a428884a70a1e008c00c81dd03ae071c4798d7705ea0c346a7882f14161b144ed4d9389c6349e4c28d269b1712a400c4d478076094c6c584a3095a349c510cd3102022882698c03b1a6200141fb8d469b23208433e88309b1f039407382409a63094c01d8d8b094612b46988d268617007c1854d318076362c257825307d6156454686791402121c6988a149b1b079435d4d8b933600ea692c20d1a4936261028aa69aeb08346ba4d87807e00226c1c3a51b120d62129c03b1362128c2568cbf1b0e360c08082530a160ee41e382711a39094e6c181010076361c4d88cbf0816104425183eb074a2ddc27a88bf087a008c0f28d8b04a62ddc5f883530b1e19e400280070b4e087c141813d11e6090a6c5cd8309ea040401d89b10046079425183d104e232fa591c1e5164536261f58b5d06a600145ad430b80420c2a6c3c03b1362102c25183eb074a360c08086b909ee13ec6b488bf07a2008c34c81d7060e19741a98005000e0ccc33c858f043e09f42d34d8393620fac01d8c29000a351e1988b5a985300ec1d2835296b70d5c2434a8d803e03e450a8486936300ec1d283588b07149c18a869886af036c07c80cc8077160c01d83571b06156469d89b1069a351c5468c29001126c65ad8357007635b44d84d85858a09026c1c35716b600ec5ae89b096b70d5c01d858318662a363af8008936322542df85c30ce60a7c242435786ae26c41a685831a8e00ec2ac8d3b16b634ec5468008936300ec1ab85591a76160c4d88d8182022d6e5578022936300ec1ab85590b0630cc4d84a8d87f22a3401149b19ada360c1a843579362160c01d83571a8e35946c0800500460f1c5ad4d818b0600ec1ab8d4707d62d7424280cd002a004c5f88caa96b72d6c6c28352936300ec0f28b5b1b010d5e4d88d331b02008c45d847f155e0f1c1ab8d85802e32926c1c017195536060f28199194935fe2aa80089afb1d7c68b847e9853008c1df855587f230a201dc6a9007615546bdc5a11a9535e6362882e9a9f207c443884511161f643f9888110aa202c0ff8d4e9aef35dc42186850fe135de33f867d0fc135463f187ef0fba1f6c3f687e10f7e35443f54d73888210e422a8b969adf090c46484848853205c21487c296672ccc3f94d6d87320cc41a8403b8aaa160c17d8559117600ea5afc7fb16be1f226acc86b10ce21a43ff8d5d0f9900ee6ac88c1007535ae2e6884e9acf0834618825a9ab3007c50a8d32807719e4240847f0076345a2aacd590aaa160c67880cb053a0fac6ad4d17866200222aac6a91ab2351c1f58d670aaa345c1858d6b1ada35ba6b8c2830b4d35be6a38d17061600846b74d1797123472626c20d047d26ae6648d728aab359c6ac8d4705ba0d042c885551aee0c2c01081e503c2075c6b5865d1ae2133c271839f0a2e29545f88d790b4a31340208acd12961a64419826113b6348c664879f0d6e21cc68b87630e2a03ac51289ab04560acc64040eb81d61faa4edc88510121fc4429887f0f7618544cc89db0d6d35e66b4858e9aef15545c48d589aeb09ac3c345559ace35646a38555061600840f281d707a219722aacd671ab2351c16e83410b2235942678911081e113428583c7077234842d2859d08b619740fa830f153220c45298aa91a6a1d8c38a855510f2207c3de87d904d21e326b9c8770d061fc26b6c4571ada10526b8c5130cb935be2858a0f1adb23246784d6b9ab20fac0108a1508fd35a619783689acf356467880f91ace288627d8a2087a30e7c1e84d679ab235961f58b5d08fd358e0a381c685d3167c1744d61819600226afc29d0cf135760aa88a49ab335644d8858311761214065829d1ab70024199867892f308344bc4d59936234cc3cd89b1090a0fdc1aa4d579062355636388269aa70f5c4fd48c9805e23226a8c2051a9f0f5c5534d4d8d320c542944d4b906235264178d138d8a20ca129c01d0042094c218850a96531a1c415479b86aa) (ReplayFast.packedGroup 6 0x11fa124c4570a45071e3578485169a19e414c8c0881a70194198833302c20fdc002803b038e034c5038248952f0c945ea86bc849336b4555801506b236643498248940f13f41fb8dad000a2aac00a8331000e158c6e48a0704e60922503ca07043d034e0698d4a940f09ec4798d6e940b13d427c802293630f1c320428189d2008a0e3c0d300ca0cc4199816107ee00ec1a08591090a2d3406189b11a3a1af427d8023038e329c66981d9152e26ac50b8a05140e0a0441082ad10622fcc2a886dd0f2e1a9424d882697e721943658874940b0d2456685a719a2298c5f949b180ca0cc41fb848501862d3406984cf06660584002803b17a213942718023140a329c625828303de20cc1938321021e0ab43ef8a9d04de26c46634c4b9066329c5028c4a998f21044288807139e1ee2625c333140629546254ca7841e0af413d8aa89897071c6888a9706660d042c8867903f6312c362888510861f5c42988771aa61fc2625c8831a56342443a4aa98546074c1904a078b4e071e2b1834b19a2071c00c4a05800a115c62540d38d52034c01d891f0f37355c419424995062aaa069c6a900ca0cc419984e909ca008c6cf80d306620fdc27485a104921e6c24242498b42115c66340d380ca0cc419984e909ca008c6cf84e300762f442ce85a50b420fdc00380050682164424280c3155214546538359002e051428b828914a6133c0f8810f12c6197454e860916e620cc5028d11142e034c691879f0d6e368c4148a0710421d643b2872b0492208c660c4470f51092641682491981368e6888a171052281c3ac87650dde20b441083d719831f244268ae90ff5329e0028c4b98961052554c33107ee121427483330cf20a645544249961609243fb4bf383de0c924dcc7f913721eaa554c4e5142b0c940f880228c231f8409987c687330afc0e3c197038d0d561dc83c70cb905861fb8b4d17e6368a032c1a902c201943af847f07320d546be8a1516ba086c68f819b0042158c6ef4355835200ec00482bf14cd01960d48161007633045828555169a019427d86bd16e6002410d8d1f0046372451d86790236329a0b7c7ef10d621444208dbb100e2edc3dc40658d52352c0d48161068218443548cc1160a1554004821b1a3e12140618b4d051200ec2c885a10b4a357c1aa8017073e052c6f082a300ca00841e384e502de1974090831904ae2aa26f0c2890342048c0118a0309ca2aa60698aa90eb21d9441986c710d232cc4e088669bbf15642d1816e994f0d542d38acd03de0a0c6534dd5900a213c4e787b69a7b173c416416f940605ba032cacd00ca10545078d3c9b9f048c33c4cc1807606a46608d7f16ba00ec0d48cc102c222bc4b34d4185421712660c2c708f6276a533c21b14cd276e10d89da873311fc24083991981335606482aa99170f0c1e3858e8af7086c2a38d4102c6008a0b0c3eb06aa0fac1fc81a91ada15ec354867307d6158c5aa839f07e2373c1b68d6d0b46168433b83d50352184401d8cd51baa131c68e8db31b0a05844188c8b11061b144434c8b9aee322c6eb8a211bbb222c3ec880b1bb707f45534dd790fa1b144404dd58b42158c33b86730d7e1af427d8ab30c7d373e2cd83549b7736ec42049db834e0aaa308c1a90076083c6e78dd5074a104465f82c50c22276a6eacdcf07d606a41078dd51bae103c3498b5d047e19e42aa811b0011375e6e783eb082a016c00481a91b9e0fac6eb8dd9841e19e26ebc11b12c537561078dc89b9f373c1aa4161804605846a04dcf8352158c4b14d419a82008a546c76b15d115ee163800884a716fc6cf8642835332840d48a8d0d5106a62bd8253035236762ce8d1c954719ec41441a984a6373c1f58ca10af62a8c6af8b5d002a005c1d28dd5089a11fc2428b4d1556142c00189e70042187c0d44aa180422a82551c2531b9e32842bd8b5d06a6005400b83a507d63754226847f090a2d345518aab0a16000c6ce89e6835306a42e14dd587d6364c20a42539b9e115c5ba8ca104a60fac5ae8d929ba70a0c34c4dd19b2a108a6e7c3551943373c6508dcf13361aa26e7c5a10af6352a6e6c4571a39372e3df89df0fb537262ac86789b8f141c0044dc5856626ca6d2c3d71045263e22e894a8af700ec4c78da50b362d741a98355002a0e941f58a010cf215ec35e498f93aa1aa435583a5131e22dc0e0855916a9369601d8da51b8a371a641cc830fb9371e1f58b5d06a630a400a8cad09fa13ec555802318d6279a48fc6bd09fa13ec48f4c4d841a09b4626867902361e1a6e2c03b17a216846e1c8311b8320bc6dfc6cb104d36f64168d5d0f8936961aa803b0ab2158c2d08b55133635b400a8a010cf21afc35e84fd09f6369c6d2863e95bf2b7c4114dbb9112126c4354241848208ec13f8066940319dc2428b4d140136e61f884e308fd36de32b83269b6b0f0c1b54035806a0022590cb21108936ce274848301de14925f9c38717e5071e0f581c69b6303645004daf870e139423f4dad8902121427d8a149b5721343a087b49b532a9c3d04a8381b22a0a6d3c677156622ea601c0e3180536966b68da39b3e008a140c321064a0a045314da180462ac40044d9f8b7e077c2e24d9d8b8600840d4440590a6210c3f884050f75366e3628806998f35946788cc7082932462748c909b333594678841509fa)))) (q (q (ReplayFast.packedGroup 6 0x25a40938d250fbd2e7e5cf8822929311441f8894902eb10e45b08174973f1b94439882a967316842518d8317c521ce20e8a53142e344441987c5105a208440687f707ae2ce457447738ee6208c22883f1129234a41de81748c2b215430a884e8ee720ac0ab85a106162e246888831083a294c18583cd003e168450b85a50b2215cc414841d04e62e243e2882d10662084406814f157207d413881c50652043c28d87a912961f7c70087350912274a0a7c5cf101a147c292844308ba04343d489cd029e0dc43b940eb81d61fca2b9c82d0c2a20ca2b8c87310f111ce41f861510890d0e00f8015094a0dec4e64157998e30d435f4077840a1fda015c2050a5a0f5c3768671173e1dac1a283430ae215cc0ab835f02b201dc015889a835f1aec35f81af187905d623f8175090d067645b84730bde067270cc3c10719385e25386bb1c22385c1fc89c50d7e302470c8c3c9c2f1aec2538e169c330f042414e1788fe0f0461e86be819b007c0028383019a121a70ac7ff0ff21f6c36787a49c271fa429687ea9c23007c00e863e9c1f1c3459f41af878a06ba706c6750ab608ea702c3870f0134ae6958e03100d35966b28e049c1700541d489cc99b30fe466c48c981de2322704c39b090d381e407891f15761fe24dcc83d123e26e25f1c9af17c603e44644e05935e23245f14bbb840a0acc5dd4d839b0635924f6ca8113d9380e102874e99b70c0466d470988e21c22700c82110461f7c1eb87449bff0c1c35e4dfd89ee37ee07e80f91556121a6fcc4e70952043429241618a920e240b04df78b8219d4155455f8026157a6fac4f70d7518661fb86189b2712b41f586ad0d520b245d783a7073a364c5f14df3916a1ab26f8cb4719e137be0cf8c2e9ba322dc0f9832096b7017c5ba427984f20b4c25888b7027a07cc6e88d25047608440b881e106411d5613c82d3095a22dc259813d16b51286362886a802300443aa84a09bdb037406f823c9bd721043628842889f2144362885287b70f6c22786cc9bd3086c1544b0782022c1a6f3c1fd0a5a04cc1318ae915fe1d9a552c1dd05491d160ff86ee829f0f5c296875d0e8a1da437b8aa50766301c4e0820b0686053a6f1c37b1bc60eaa6f2c73513a532660f886211931273623f89cd0905378e32483c89bc30f5c3fc4ddf8bf20b543584199950218840cc4ddd99a20bbc1924aff8eb61c3457f874e9ba309e409e81828a9b15346ddc21d0cf136b61f584129b4720440ff87e29b3b204c0ff87e682b7085c0ad4cc399a2330a3c1c3cf0f05354e0618ab91aa6037c2924b558a920e244f68b550589238606184868ee71dcc4704b8587e2032c10e8b85127a0aac27c8d99834a008a4acc54b0436256266cc21d1709185e30b835f0ae1315665f8cd88f07178c01d8c548c3315243c1415382a618646224c558bc60e0425283aa836b06d462a4551868a176c2a84d8b826630b26c2c6e504b135be02d8be28677007c274833a989708342b5823f0a7e15046e8405d80ba090a2afc3eb00c6312a147c2b303fe0a3a0dbc55f036d357e2e98b3e9aaf33446724d539152120c33b85b70551339610a8ce49a4732fc4d74d0983fa1f7a663c4fb11a132860118c7f853a0e0c2434c2f843a30ba625ccbf08312f361fb848108fe030c1be8018970b032c3af8ba1054a121c65f8ab901ce0e6c2664b558c422f3255cc4a51b152aae5b0844093db0e1c30f85be8e132e8465f41e980361c240f4446f8706008a069c01718fd01964f682a903ba06aa01dc0d300761afc0db8065074a11bc25184ad1b390b161fb80230192121a0dbc1b700ca0e941ac80d300761afc03282c5094e06dc1d281c704a50b1603283a501a606dc1628ca107ee0cc40e380050076121c06d80cd0032133400f80ef12261a4c19181bd064d2a5e254851b170a00622acc7c9109a213c3fd81551a590b16069803b0d7e16842b18559036e034c03283a50b462d546b6800507ee0cbc501848701b6006469882c5152e129c1294a9781b6133464b8d77105e20c43628dd7110e1fcc5908ddc858b0b141078240923f1f1c0aa87f8915f34b44164511879a36120dbc0d300761afc0db43d1827a08fa0dbc0650946094c0698065074a16846af800516ba128c65f84af07d600ec24381b70a22033400f801d07a21914138451183ea33441928321050a298a0dbc5a116ba0fac069848700ca0e945f88d5f197e00ec44c88a31b3e187c32881b7004605b6077832481a701941d280d302da11be2cd835882db01941d280d306b205b401d806517a20e9406981c70b462604266801301c2039c54b416d80ca0e94069835900ca0e9406981c704a600ec2ac85630b4605b45aa4253930234720b6c00708de143c25484e50a22324400c8253098e05b20e3c5a106b1034e03283a50076102c20884ad0946071c06984f709f234746af8005188e2ae20e3c59d038e3472069c065081600ec4578699123e034c6b848af80ca128c2568cbf08de0e9401d8d1d01a62a840fa8bf106aa0f44285827101ea191419281b70b8907ae66882a6835306a43ef41e794461f8434087e883531a1441040d380ca11c401d834d197e06a406988af174105b60f58911064a05b40db81e6940f077c0ed858e838f13ec27e8cd30045034e10d819b05550196032800507ee0cc419981c701a6) (q (ReplayFast.packedGroup 6 0xecc5b787c5161e1f7a616c3d70a5a1d3c38c8bc10fed2eae15981ff10421ea44c9852d07ae1bbc0c4c70b13661f120c3c69d08a2294c22e800d0a1a05c441588290a5a20cc41089930f521fdc3e283d7040a0b8c03a8267175505260fb81870312045c65d81490652070c53c417183ee061c0c4811702e2078c0f0865f0a3a0c9a47dcc2d17a118fe418863f0d7618244bd8c4113fa098413d828319062fcc47d86cb0baa219c3f38c4b0ffd23ee43e87ef100e1f54296868f0f1a165447d89de98972eec3e64411882220aa620c1570c7d30b66638c3498530fc46fd8022894321b4250886e982b344c445492988aa1a6a31fc63f13fa098414182731a6e27144368865102621bc3f387cd0ffe32cc3c682e312522aea5f1c02f01ae019a5d1c2870d35033643c87d90f7a202c2968595019929a6432883910de1f9c3e688690ffe16546f349cd875227324fec05b0d2d27361d08660938b20c4389c6c710651b6653480a68c7f016c482427992fe20a202dc05b13aa09e44c2805a86af07fc389427980b6258413c85a50c7e183c4e6805b0d7e1aec304859112f62604141834705fa321c6868699142e30f422f83c1138a382c45b86a713fa07cc0e183570652121c05283d5030605343ef8a230db220aa4fec9e713f92e7e34c80a708bd27f600283f91c32121a4e6c05b0142156c02d49c58d7e1aa4527855e92df070c355463f80b6261431f4965810a108a31fc05b0c7e258625386a9138a129c589891d11ae0e8c6d989cc91930ca418580f3117d1e2645b84b3096209d448e81f31ba20ca417b81108c7f18fc3aac8330d92209a31fc2790b4a20ba15dcb81080109e602d89870b4d028613e89810e0a1d5413c88b712de028415d455f9a6627322adc55b130209ec58982d30e0a22dc4b6814f83860aec0a7823a8ab733cc45b8964836f168c136855b13f9053e018806680b720ac418805b185a321c2af81b70c7e053c60a85a318821f7c417834307d6183c2c886bf0d760b7461e83c1090e02c44068d0d12c21c9c3b486cb1ab118fe418814f0abe3054307805b0b461e244bd8c8717a21aec0f2860905ba35dc2c888c90c7e38443e288f507820eec6fc89cd0912354450488cd173e0acc40648cd9a1a15644668b5e973f282441087138e261ea2464c8c917a1282613182690f491e26418814f0abe30543078c2d12922e7a2afc55f10611de61b683c88abf1e243bc855e91bb1b2c42447798ef236fa3c4c14f105d1de61f584a3068635945ae8b4c8abf053c60a855f0c1f0fc446e455f906220a4406814f00b626ac60a86bb105e175435f82fd05f630b46868c871b8228a41e083bb1bf227342448821104614b41eb86f714121f7a208c68d10450f461f8848108fe2d846b941af9112183c44641758752181a09ec8410faa21d440387b90fde0336099804f11f9016e0d7805b036e03341e8827b035e32fc02d8141095605d2066c14f00b606bc0db877880b706bc0a7878904fa016c066813d07a32f8c35f413d835e1e2413e84ab197e04f40bac69911e6103412140cd87d6033202dc789035e053c5d1827d07d6053c02d80cd96ba30a401d847f0692181c20882ba80b705d413e83eb0abe03346e38d6f0426016c1e88cbe819b1864066836e85270a4c30588868ab7156c2ab8c4a989b016c0044b9b841a007417b816b17352e8e2ff803b0ef334741a1c3eb0946115c20941af906230545d181b7029e30b462081af173e2f4435d8c3d1c220eec1e083431bf209ec4a588f30032273470681410a361de42b54b9f9a1a168c0a785910d7618246df8b9e9883252460a4c2d92f630525cfc81b11062104299867d173d305660a8830983b084463348dd8d7e06bc35d8dfd18de23725d1c8311746053c60e8c1517a21aec7088c3d06860eec1e085a704fa1a644798df9003227340f9851b065130764a48c15829e35225d1c831029e37025cfc7d5100e34ac5d149c190721b2c42049498d7e232635d86f385f60bf43794789829e169a254c6c710cd053e415814f12d620cc25488308b9f018413f845b0f1112a625485cf1aa905d622681748953053c2d08d111aaa16844148949101a14b43c186870b4a16844e088c909521f144108e010fbe1ea438581ff1b89270629686870b4a2ce44e04acf88ba2b3a5bdc7490ef52ce62d2800f050a043c22e80ad0a4e282c07e8db6895309cc2d2800f021e117405680af0a4601ec254806a93831ea43e2882110461fdc03a83d7040a05545d48c9e9243043c22e80ad141603f419148c984f62324692898f07f20fdc60a81170011237e5bd87c882eb0fc40ba843a919309b4283820d189a19e421185491b29053e4188157029e1dca3cbc8390d8e21123b9cd5510650b3e0028088829f055c2d285a10b2225240a785cf10460b3c41545cf87d6128c49084570492232420a42cf94a63444439883104e6285c3e2882d10662084406882907ae173c0fd81ff04b2095c3ef898f186231041678c1c8b9f173c13986ef16c61d643b38c2d12d2270409387df029a263c6b3428b9a8e203a0a7c949104620ac2c885a10b4a055c4a48b39173e1dcc3048343079a0c2c00f8d111062252452985a1142e16942c888290f8a20b44198821101a173c1eb814f091234a43ac86dd11be1bbc3cb85ad05161a92694c5cf185a) (ReplayFast.packedGroup 6 0x139c27284e9099e20ac223852d0a6620844198a21044201ac4148b430b4204e43aa40ad9056203400580a509ce294c27284e9099e07fc0568985068e261c51184c71042208c1eb882f0dda1d3c149876b0eea1e744168833004620a44fd88e70d6e295c3e2818b05ba05345e940ad8016029441884e909ca139c26780ad1a9107be42a86c510a102b611088211aee294c03580ad0b4a0acc0ff882307ae062637781890f5102b615981ff14a6088405681ef10aa1eb44258b4302721fec30a82e3125a12720f7c3d719821dec3a4882916161ea45a180750fed02b600681ff14a61434110854f02922eac34e826104e62c3a035c69f021e0a1422e85a5001e282c05780ad00f6008c03581f105ea300a0a4c28302923002052c00b014a20ac223852d0a6607bc68e8987044220a42d08139110a221c36388688eab22141598dd483df13ec27e81ee888f26141a38a1683df14cc01182fb0d7a18d441640a59056002c0528aff03071d5441740a589f613f40528d0d04e60be448880230d7a2dcc0ec825704ba0c9c10c809d153902964068aff09f613f44108a5910460a1434283d71b86261434b85a700460a1434c86970b2226042e4898504420bec22381ef0d7a02945b98183024e20a43a2875911ed2cc64188b2d8d9620ba595c2fb18d5296627e84fb099e088452c8b13156a008c223c981068e261417d86bd03b20c9c1928283123a0b5400d814b073a111c4f3c48513ce302252ccd0f14b2212442986cb10a129660ff868507ae2cac61a87bb0d7a2dcc3a789bb0e862024585827314b12cae1eb81ff0d0a0acc3a786710e861c54585806f16561ec4011874113661ffc13787cc965707fc34283d70dde1cd424d89d30d961ee257fc9870f362b5e27d84fd155328cc0114a97939e2cc45db4a69800a001c10f4a418cb6290432f43e187c20d74508449d8d0a3162028c68500a21274201402b8d0200aa095c5950255274634289d08f13129c3c44965800625920b3c30702cd1a9e3538a6a82a71a1c0a946fb8b2e1bea149c6470525183e00d860e83bb18b46fa854317fa254435d850103b9268e4d089a31239077645f858f004607742e38d3b073a02ca098c595026100ae348802a93ff1a4463a49f58d2227d21f1c68d07c5277e3418afe93a31a3c6f341b793fe06da2accd0d0ab1271e0098d52896f115c25b4965843225924cdcb390d3d25e600d8dd0915f1a3445748fb85de2aa2032c20f00c919a62528a9682cf18e40b345998b3219a2353c6a719c1232600b8cb6913b083c5bf46178d12185a407c2ef194d200e34789de82a716540a945518cf6154224cc68109311bee3478d5c88b311645ad419980260662379c4f318310a4e2b782928c7f17e4138460f838a2e92270c3d919f9114e2a389c68153114c05444df87d632b2239c68b15ad11862568dac888f19cc6d3426b84d625e2217c3c3085d101614c8db080370714612400b80160d1c00d43958d0a2b220c2cdab100501c61ce860280b7026c211401b8016016c4b082310036002c02d8a4b0d2a1a5c1f88c828037002c02d84b1096622dc00d8b2b127207045d6856d0a7e266a00dc00b00b6006c4e5855a803701c400d800b00b606141abc201056320cc157c6c9105d061645b8981037e070c258891d0506374446481848403079c69b8a6910cd073e596866082af117c34a407180160d1c005805b0d2a006c30786971c2e320a00dc9870017016c34a800b0036107441888330d8e264a00dc60f0d761afc663862b1851004641785970f89002e02d890500b608c46bb863f00b611846868c871976143434f800b103a21fc42188530fe220243dd83d7088e099403a801b111a2f9c56b84df0e320abc158873713a610141ca80108037055c67988888017016c34f8c870016006c41a881110a21fec3f187ad0566013c132822b0e16228403886c510a901c65e8893505ba2d7a00dc00b003620343ef805b0d3e073c64382b310661b1403841cf908a025e362884080e3201c44e87b88037002c02d869f17a21aec34b8935062a0984379880d187a35441dd89d105660d5c410400b80b61a7c64388fb0272002c41a88110ff61f8c42a87ad05c60acc027826504561c2c450893516bd002e02d8d0d11f61a7c643883308e6205c4078d0b0fba1fd440c87a716c6111c027826500ea1bec38c8743012e01c40e78c510402006c0aa800a88e7016c34f8d0d11f620cc643847309c21fac40187b50566227617184de89c3343402d869f11f620cc2398c870fbe0f5c02d869f1a1a0acc27087a5100a14cc3388715136624d43e044e18566016c34f82e30f52137e027826517bd11ce643883d0fc21fe4145883f08e61eac159899904ca1c6438d870d0e4a2d8c3cf8b9111fe0a3c1f086b7022a063c26f84e1113933ce4a48935110a2a9c3eb4cbb80b61a5464fc69719070a1422f48cd909a21443e485971199319e0f2864498970a1434b4139827231025d1c45d1745310629e85df0aca159c6b68b4e827f19cc1fb88ee827314f42ef85650ace35b409f8139195530b6299882c96df0384081463f8c7e20c234fc45d0d3d27f613686968c7f18fc688805b13fa0984410827304f60a0c142892f1052321c415880d161f208c296897f1a1a0f5c66086ef0e9e1ea43ac870b0e861d9c61685511526))) (q (ReplayFast.packedGroup 6 0x1a5219dc3591065046e05080711846046c19d81490be6324440e80230c3e2084237c833105225fc1acc77f0fbd0cee0388b430b421a7c0068171188219141e684e50666255c5428cd114de1802199c1f51572149418e8696823702840388c2306660524007833b0b2217cc3028a170c32324466c808d14c2008c1388bb111b60d6466882a30436002423785110fbe0d6c410811b0eff20ac3fb882d105227443e24359802e12941ac4271879a09c401d8ab9179a14941b6810d1bc6006230cc99b09d21d52302c783198619d433b8c91125a0ce401145f3842a09cc567894304ae2fec63b433b80e20ccc611869f0462324466c833b011a298401183cd0cbe19640fa8ab90c0a0d665e6837b12f10cee648833900460f344908658829316940a48ba300190cce0388b430b421a7c006817118820cec1e78cd106b2196c19981f50efe050c10d82a286b30f3c66885f50c02195455c810d0186300c07443338b4228b419985668677197c32c81f50be6180455c8cd1021a030c07485250a520c8c19d806901da304c272812282e30a0c0b88c00838f06943c18359038e37dc065861886b3178c54083590186341430c49bf97f60aaa4d3c5190d2918664ac86190011236e53f88db000e008c4bcc36d0a2124864e38a80903b007c19c86448a27144c34a481b95722f32223c00715d90cce1998350814301c422380a50fbe24840c380a1103e206c362881c924326146a54755850a043c3aa48e181ba0ca23c4c28512411dbe48882ed04e614541938a9d03aa008a27bc5a70d29131e6f087fa893b07f4553882c888f01c4202c2011a950f460fe849c87071b143dc436185e235121abcab911510cf62b481c30ac90ce618380c919b2288a183c01d003e2962100c4a718d101c6183807109ee002e5de800a819b1a3c41540719722080418380cd001613e41f88b0b1a9626040508b1315fa2ad419c8071116e006c0df832905060d5a038c6ad05aa01c44f3433989f213d448882310862169c137802284030d1c3cd41e78fe632743f8415b83e20bd45bf413d802a004c30340cd819a0c1c09e880f140904f60ad8383027a079c19c88310e26080219cc307070604f40668d1d15fa13e427a83f1167a168462d86970d2a10c40918009140a14fc17781f115da269c32f834b03be377453181ea824708740658023007e2a940718c2a823734dc3ec880b10f226fc131813303fa277c3b340cd888e04f4183815b07a2034c0f3838307e22bf419e854d0672086c33c811b0246258c418836105e20224066844086c320c41558d73019b0d6c3cb882b0402344469a86c701990ce657e83f100120ce433c836105e20bbc650436187e2002449e877d01122aac220848706c2101450a433d860e2bf41e883f10b421a5c4bc831305e20bbc4e68023099a1dbc47041e7827a056c18383f1088e079c19e84c716a20022263c4f909ea35145c241e7860e0fc43c48b5103ce178c5aa8008888f04f468e41e7860e0fc426383d0827b056c1838afd0706057c17883f1130a0d1c2a6808905de04f41ad8b1a827b261c1c180a1130a056c1a38201027a21043648844827b261c1c18011014226140ad834704020c1c57e84471056079c09e86c9019a1fca575c26513c10e0e1838a37070634724bcc30707e22cf40698cd9127a02245558441090e00240618339065e13341d48564927b007c00e80c900120b140d5839b03d51e265c280cb05e20bbc49e8022898f13340618b4b090d0e0e1418981058631a457e88b712f207cc5ad415b85da056c10a8273060e2bac54e83f1140604840b581d503b60aac531832682bf1a9c634415b860e09cc4a1808705da18ec10a8aeb07e22d840af815b004600241c18361090e11fc0618789099a0e841d283a90792186426381f70b4a19825c0c08104ee2e045754b3d8a823192552caa505510cf62a48389140a188459e4339867a0ce41f88d73090d2d4610d8b5096c309d40af8a048897208422587a888770fc421c843b16c22e5a5e9c27514b92ede2438c8509010216042800882bf085417f815e80db038c0364011802220aa5cbcb97090d07060e0814a975736ec00448d9838a23625d2c3a706b12e0645f825a96ff0c9c19080df02212d6e19482f10ef922165c086ce860f2d6c183888516fd2e464c3879a96ff209c5ad898713892d6e18381831b862ce617982c318d212c459aca710d4d2c3e3ec8bd70f7922f61c388bc9617261468e4aff836a05140e08c2e91b3181c0ba88d895af2e840d54a9d842a095a182c4fd060a1afa52cc3890589295e1c485c69447276c0044a0b984212c425988b31669097e10a825918f2097a4f6c549186d24b61c388e113d9221651d8cc7193628ec69f86be830f002c27484e50dca028427384cf030e2214473cdd710fd22160508833089e2214171820510e6344452983d71a9221dc0d7852d192922166cd880890e737ac42241879056002c27484e5030e1b9613d8911041a1b9412b851517f2008a0c3c8230142344413d800b09ce13942748023030e07c42c885a510e632643c188f306511d5622e8a0a8df330544464307814a1f7c18380a10f35156e39c8402860f02841838dc281432614050855a860f2b5c005429383f6323c64341398d0220a2029c6f900a502b61838cfa814b002c05280ad101a) (q (ReplayFast.packedGroup 6 0x23c5ca80cb15fe008c01f896300d905c63d4804f0fbd057646b855480d7002c0ae806b01a613a427c81708337007410d41718b3a327c4a6406b8016034c0ae859d066601ac4d2802280d7002c0ae859d01a60ccc13881710a160d940f0825300d600220b8c3330502189c0f8898b14ee145c6ee415d81a6057400581010efe13a468e415d81a6002c0cd815d07ee0fe41f88171001212cc285417188f20fc41fb86770016139418b88ba82bb066c1a380d300160804162859b02e20574259802282bb002c069819b068e0804162859b02e2008c1a3859b02e2167c0ae8c8a858b0ccc13882c50a150806005834709ca08042cd81710045080627281e10c02139410082808337034c0058d4b0efe31a417682ef08e2008c4d8819b07860ba4199406b828e01aa199c3c3078e161a18bc02303420aac0f2830786d22ac2162c3651a4d05c65ff8631034a171c23d838911b205c2129c50b03a209c210dc8b115ae0aaa100c631034a171c0358b4a83ab07640ea8588828f076c0ef858881a7002c0698201028e19cc2a285470a86086c2ce82c504a60022162c0090c4a046c66c414781a6002c0a3821b0b3a18941e683330cbd086e20280d283db1fa4425880113321eca0cec8550fe6202c4cc87bc832f208c4e987a882bb280c0b4414781a6002c0a3859d02ba065c003821b134a008c0648bb707e21a5c1b4858b023a0aa418682aa832f002c069814702ba167445d8253001222a440d84a519a207d40cb802305e225f453041978b3a07b44d3898a82bb167430d8b0302ba0d5c40d83f106d105760cf85e50b81051e005815d028e001c0cb83f1126e1eec2cd8369058a008c2bd880f03820672162c21b000e000c00e82f10c8211ba0cec21b022e04642c781c90545065e2b981479176034c100815d001606742cd85ff0b3e376412981470012206c00b8399057e008c0648d5704a600242cf859b1bb2051c10085ff090e120419a8ab90a3a065c6a782a6833b05740698201001622ec3028dd904a60024454832f066a129455c82c5003a078419e85ff07323344538814682bb002c0ae8003000e18641f883690bea002c069815d04020bc40ce41c786d2161a0cec3390c01057645d800b033a166c0698201038e0d5c0ae83070ebe37bc011801b17fd0c1e2f9800907121e4a0cec0d30402002c45d81c706ae06740f08cd90c1a00242f58389004618c43c9419d917605761838baa81a7002c0ce8a0b02ba19cc2a38543172a032c3af8253090e034c010837b0999094e065833b0ebd0576005819d0b3a1bd423a8003000e086c129801f0c4a25dc006858702ba059408b811d19d2003c04889630cbe0c5c189830f0d3a0aa436c845e88eb002c0ce859d1176094c31280710b0e121c1b18d6084a7067437a800b0b3a0bc40f0419d8016067401084750ce615142a385430012032c3af84870736094c06984cd899a06ac0738c2e84a7067423a86730016151c2a280090196121c3af839b0a8600844598c2f14fe094a259c387096515ce10d8d1f001511d623a8d1c896718bc47444758966086c33c8c6908ea066a1c1c383105912c61e083bd08a5066e10d84b1116e22cc0cd82a889671bd40ce88bb103a19e463f8008867738244e1419d833a34720f0c271117e23b42c4419d801615cc37a800b103a0784003821b1a3e29940ce81c906d20bc46d041c983ca19020cec21b039206740d386af11560aa20f0c81d117220743c4867914060a74240848709660cec00483350a3a07940f0858e86770cec004481d87f236ea3c4c00907ee19e4454829d0966121c19d83350c091bd600587890b3a282c66c86f507e22e544bb861910391bd63c48a0b19b2002c2ce8b9511b61894006858706c60edc00486f50cbe0c6434b48db94163364005859d103a086c4d2802301920a941188697050a0c6c654481d94163364005859d103a00241fb88a901a624f401181f10c4e2902454c47f0902032413883350011207666c860d1502002406188bb12451eee1b486048f13002c3c1cd1d0eff24dc0af4645855e209a30cc21b1a3d183619c8bff004518162c5858703c61902300c5f312b117d66d085f38c62008a2b9c5430ae612c44e18b948ae7002c3af8b948a3b19041744511964e21ba237c58f1b42047466a443b90660e0e306882e86b3172c416433b8bda27c2138c58b16e6161a038c3c1077a161a006c589078a162a005c071001a139c005423d8ae620aa0e3c017094a22a2006c071001a138c2288afd122210ea0dac3830f75061e079852682e32a946178b68814b07f455f406d80da2a92050c3d717d901ae10e895a801b01c4050800d014a1f7c62d81871019003603880a100d6083c4b182bd04f608f40e382ed18b609c40068be3055206d42d2817084e31a7c3c485a5001d071e15e889f0646043c5f1406b814201c403582f105da0bbc0e381490046324441083cd08de187c49082710235071e03885a100460f34272811b06662a142fa860115720434325411b879a139432f81f5062e2ae4292406b814201c4611811b0042007403583590292147441081c70c4211ba0e3c0a102360d640388149004200740358c230a3a20841b785110b22071c19d451d84e61dbc4a18cd9011514460f88a770cbe377428e869486b307c403885a112ae3774086860114f2) (ReplayFast.packedGroup 6 0xca440b82d104f6172423086a50d8e1224325886685a309843ca870f04f60a0c3f5878d0fa1067607981010c9218242e4801b1a66192c17b82ad05ba34dc41882d1135633441868c870d3a13e4524845b157a218c0ce86a514071234413419d8f2a1e3c38d89150d6e067227cc9ab1a6e179435287970f1e218c1ec86ef1aaa13e2431c8570d8e218a4f8c6730b820f042e249e98ce60fcc1f8878b8b82171c1ce838a89f32d5c43c44f5874a105a17fc2ff17d112ee45984bf184102ae22d827f00c202aa016c59f0b4a168c13e802d0976307c27a8b70897710746868457001611742218a171052107437a8821104a1fdc340814e805b0914286841d104e1fdc22e820d04fa0b4c135823b02fe05ec190802d1201053e3d48119101a1e2c26c883309f21c1444e82d30976053a0acc68f02b1279e52786aa91871f9c42487b113a6230c5f649df92a2277a46ac95111aa277e35f8cd3145d26d61ec88248f4b1e943da89b50f6d271e403887d110626d60fe868f13690ac61588826898713843ef42b180da130c53583a9058629c41798283098a038419481f70561270e6688b348ac7115c0e18415167601622aac00b107a216c371848918d2341a216c1fd15d5108e39c8adf104e155441041b788aa1a4c2268c1d0b36083462f84230ac610b40db49b19bda04424d3c1a71bd1232629a8aee838732bc6764145838605121d7c5430c5a23241d7488990f2219426988588db7222442f8841179e124436d48bf99ea163c4d388be805b00b45fb49a7820228620a7ca4f029e180a4d2c0bd0909265e2f183cf0cb1262e66882f1064924a6142892892ff150c5c74979836607e2408c811040a1fea4b8c4ed0d81232659285c68f0b0d943c2489d8de62cac01184f118d91b9e179815e897b258c48242cd859624e425e82cd0d590e9e1d28bac86a70e9c20942c986a6105a0d8c413082a0e9c447411985921ab40d8811904a60906256803e83630b2435586ad0752019410780030362293400c889d005e23220d8c01301ca06c208cc2c90d561ab41d48065041e1b9c0dc8a470032090407281190361019610782c90d561ab448589390bfa036c6c7813b00c925b656a83370b15258e13d84fb05a61c144b689631346169a4b6c2d309f609ec4b6805d9272158402e496392c60c8c35f80e11569258e17e82fb0efa0ca40df81f892bb2cac6378c1a92b70b64355435986b220a24abc48b07b2246a2fac2cb116a17d249ec13313d124b6139856d85f2097211bc56d0d2e08dc3554923882e0e94507492181ce132a46dc70509f6293c2b948d9809a100a45cc6c9106522ae29d8ad3115332c42c5486d88ae2dd242ac013099120761f787b29037045c0f041c7972a161a038c37b172601c40e347bb9092214c246884683c31e1c01681e087af21241eb88388f132c8412986f48f071674482476f82d2163237ac6f50aba20d23afcbcf1061019e03380e50d611bd62ae8a5a8dc307544c546d98c4e257400f80ec8c631ffc26987fc8c270fa421e843901fe184a312c62501d9189e22683e90c6109d622683e915e61a6418b85a30b3e09f413a860d0c4e18c65c588f08c4f11341f486130c4b007c07f895d0e79184e0768089082a001425f83528c1b0fa420b8cf9005a0014300c8f11b6a10f21f7c0750d2211245fa433b88b60fbc19d45f58d5a17bc52245f388ae1a520bbc1fd0eb21d8c45086e10e2a31440bb80950459179653d886110da122c421457b8896209a165c6ab0d520b2c522438d80e20e32285c0ff0a090cfe33a8677067d141628282530a1515ce1d484c48aab15742aa84028abb0f641eb88468aab29ec24588608a3b113c42a451787760f1c29344fd84f62ada057c06304fe116c65e80ae89f70b4c35544f98d561aa427ac4bb175d11ee29d859b001a11ea08fc11f0cee19d400685890c6216c45a68022828314f45da856b028204ec5ce8caa89cf05342c644d78bca265c32d42c586021afa140c74f12e2092a129c28100160b1412942419b1e0902213c749084d13360648bb682b3184c0ac411d823a05a20acc159188912ce26b8bd8894b14bc508447b8a762efa23cc86910ca1f9c31e87cc806300c4004446188c2205a23ac7b50f4a35743d043e18a6a0f82237c00f014d11863f582b310fd031e0638bb6880b14ec1a68b3d17550e664788beb0e790dee19a8a9a86af167c34b433d8afe096a10fc005000e087c54f433b80aa105a19cc63311a90cce5ae85c316ba15742e3431788b62f0a182cba708c10ba61f584ad1b261ab45d38c1108310b1627d894e84a728c4129428185d20b141408dc285d32ce44ea42c58946115c2738bd117b62daa129c25300450a061298cc7155109c617c82731585094e27e8c1884370da4138414391de2bb40a1801706a10806038833504e107866758786824718c42e3406d807e0c1401f806d09f6002c01180d38c7228e2036c00b007e01b4065c94f004501b61818c7c80d7253c46a403f8016034c03585450a8e150c01f80c90202066a01fc00b00da1674035867301a600fc48286970d2a0a145ca845f09ea10c4091406d807e002c069806d09ea008c177878280db002c01f806b0a86151c2a280d31542002468e8981058629fc617403f801601ac29d85470cea19cc06984e309ca1dbc49b800f0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x260c4aa412199f6027e27986be8107144404f864d01061af418986968107027c0fb84730a2217842fc899d116e020c523809f12aa039407080db003617240908231120a071c5298a170dea0a0411e87f28503285c37a805b0e9e1d9c11e87e90fda1efc3f587db0b2a2ba211ec82900b61bb436e821d8f8a25a441541c783f6321c55282a505520c4c17881ab0d3a000c048846e824311cc28885e10bf2267445b8083148e027c3268489137a1e0c56f8261157a1bd41398313050a29540af8c87024208f40e3887910de0874422423d84e6016c3ed88010ffe2c5440285470ff1071e643805b038e1d043a1874b0e6e1d3c390823913a60a2c1404239966e1fa20e3c7a70f661edc171852f094a11841ad84e68243016c3f1883510921eb458b88848107144404f86550c9a255407080db0bf2291c45b84730bc2267424485f70b921a5c34a890504c211541398a3703e20c4c0af87f7106608e40e3872d010610bc2c68587024205a20e3cc87047a071c413423d8fc20a2c11e41c78fbe09e450b805b038e0f6444283370f65071e42e885910b627443e540838eae0e3c3788023020610cc04181c6813f28dc04f42d18046141431586ba813f027c51386950d2e14442fc8a4708e617844ce8c82847b20f441d82d10f8d027e28885e108e6027c48286970bf2291c4aa80e101b622dc4ce801b091217dc2e48231050a20cc34b83250a9a0c2c16e869508be34dc130823d111218c441384d30fca216c16887ca8a9b319c520423d864a0b746ee898b00462a1c11e83d50a9a022422083b711da197a11ecd37142e15c40fd82a9031615ac11e86b68ad71e7c3ce87390ee238540fe856a8ae320cc13c8a1700b61d3c3ce8827066e15c444486b6866f016c37686dd0aa60cdc308409f8462027a10ecb0f0fe5027e482869704c21a54288895501c2036c2fc8a47116e11cc2f0899d0036122404f832505ba117c20e8a27043a182447282f1190e1fdc41388330472016c41089b5066e1fa44448b110d6e1e6436743378fbe0cdc3e987a10a8f14bc44243378266246c3d442398d1620ca10eca4100420d9c4bb858d0a8e05a204fc69508861a5c02d8455013e1bd419b86750cee07ec2f88619043a08e4004835b06c62904304862311ca2af452a850302060b744198c9512122c5a19bc661000e151433c8337047119862f186610ce6151c4eb80088cc319e41fd82388be319d453485e315aa161c0f18c568ae70b8c40645558aaa1ed22b5c7ed01d616b2237c46f08bd155e5c388588a231aa435580e70d2a144400c81bd0cc214640e745118d2e0c644e644738b4217c4239869706321aaa1d3c3a70d5111ce2f885a10cc21a543548519139a073a0adc01d02b50d2e1068259128a03c44d84141815a050216dc76d0d79043e0878b7c85b307c468042399152161a11ac2d30d6108ce35685730d5506a616d89e680b72084340805b10510506279897a827331bc6388a1c80cf277c4a88c3480cb01d413387410e3e11ca02dc1a91b22016c48289e300ca1504108813b05b20b6c49c88f90ad5019613d80650aae13ea032c05b112e19e410980090426019c032823519de1ab2032c24300ca0b6c49c86a880cf158411986aa80cb090c5d7801b069615aa02ec23900cd016e02e8141041a09b4169823104d6244449a823b0b3604ec02d845e80bb019413f82d3120a017435540659016050468787f50d66046409c86470cca198c4c28065157a205428887b10ffe204c17189070e812056364813890171fd40a081390d9221223fac7f50b3624340a08c628feb04e43238833046e12f23eec1010a0908de2d189ca827320bc11b81388f9f0b4c4aa85f90ca6238454c41398272208211bcd91046e06a23e1c6a915c61aaa11bc5f10b4223e411b42d98d561ab449c85611b1d05064d082d905b624e452286a880cb01942f38c1f121623e4073814080af015c00444f389e213ca0a1c53b15da22ac0a183631ad11dde35f86bd1c221db61e385048e4723b421f4717865e22aa325c53d0bbe2b72310c3230652075c0fc44f389e6008a2f1c36919d2254a213c4270ef510162028aec888f00342c58ad51ad2111a294c64f0a5203d428f44f98b36327c48642d184c613e20cec5df0bc62a042f085c90c42187c30d864d0b62187401180f3033a0bdc69b82d1121e1fc4404887f10ee03cc16e832904c213e414187d689f307f44b4871711890b462ef8aa30c3a186c2f08a810bbe16c4310861f0046178c0ce82f71a6e03cc32486090b920b7416888791102202c296869704c213e440f82050c9624943ec8595119d192e40f880b110221e43f98bbb05061f6227cc6210c3e0bc401142d18c3a186c2f08a810bbe16c4310861f0046178c0ce82f71a6e0b44079810101f2193430485c905ba0bc4194826109f2321c3e1864b0f2a1e3c387871b122a1c8c35b876d0a5a1bdc1ea848705062a4c46287bf0f961194697476d84c2200446282830f9d192e2e4876d0fd20acc35286c70912192c432476d84c20a0c30485c90eee16543b647778b921efc15986a50d8e122432587cc8edb14b43b68dcb05661dda3b6c7670eda1c3439088c515251f0e13088150fea1f74141828519021f0c3d3859512d205540bb44f98c9a03cc4874461840a2ea455d42d181e60404326887105e2) (q (ReplayFast.packedGroup 6 0x321c0118d3707d2016c44b867707aa19cc5598121026a285c3b3879d0dee19c421487270e2a2a4c17184610d6e0534075812503160a3a0cac05d125e11441f483f107ea10fc62380f10a46149c1e78657124225f2044c3e907e20fd400f84eb079a022421f85270a3e0f1418e810d09960ea432e409b88a21a641418911125e0fd410e89a30b4e09740ca84eb0135065608488970cee19cc0118163024a281c0ca8435148a244c18d86ac84bb052c0e0896e8213007c08484ef122506860d082ef055632e4151421d810e352a04dc01f013506d6079891282a306d43de41418ffe1f344348ddb10d5048644b81a313d1043e481836708a5026e1b38089087d021e0338121021e0fa41f888970cee0f54339882702a2133c215850109fe1a5434c80230b2209841418b2b05f628cc35e860903be2acc0938825010e20fc3db87ed100a07f44ab40878fbe021c3fc81fd0135021e02d848b043a021c70a853303fa050210ec7350e7e1b7c39787150f4a2e0c4f080b10556321a0a8c10f0fee043c35f82fd05f6008c63786bb0c522ef416e860907d2048441383f107aa20ac643805b0d1e054449a8a170dde1cd43ef8825104213843d441518d1e016c008809b028214cc3e987b710ba1fb413484e113f223120a0c68f0e9e1bbc3b387351006372c3d084e10f9504861fa86f314fa11442768c93188e1c8a087c911085625ea085c7b71b521ed204dc05b10821f1c41f883d154e1fe2043c7b510b6219c67e87ea8107017422b84b70d310176498882105aa261c041859d0b4a164423983fd00b6050402e8d37010e026c6118b67190e04d438c87670852042c419882b104a043c228869904c21fdc17188c50f89043e41588230f8a330426c81c715d21fda085c09b00ba020c2d2800f15fa0a143aa845d133603fc087409b810e050402e82d5130e026c57e8abd0241026e043805d0fee3424041859d105612ec296808305aa021c0a083fd00ba261c2ce8d3700b60542043c0830b4a11cc13d832c80bb09cc041810b0d561aa45b2808304e6042c354891107fa261c2ce85a501362c740ad87c311ae0e8402e8ac30862021c21980230efa0f24328832680bb11cc04182d501362c740a085a507fa09cc2ce896500ba20cc4c3810b14d62ca402d82dd05ee09743048cc5142e087413581518ef61b7c0a8882684d72bd46ce421d87fa016c64a86b71b3a1e7c39c81518f52130c412410b8bee194c48e89468137261c1fe821d04e624440a08083157a140c22f81510216026c04e807d04d60b64011828104ba17dc329891d06510a0613982d9010616740a0891108860ff402d85a508e6057c1918327123a195c32988d719be0f2450b883306b60db4003816b0526338c411410b82a209cc1fe8987010616742d2810b0d521f0c12e83a111822b0a085c91107fa117c4aa810b0106194c13983fd0b4a003c5cf8a13065109761fe89870d561aa43e1830f143d0546488808307fa117c4c38141157a1674529844304e6016c16a85a5001e11cc30486490ca213ec53586ab0d52122412e81510c3e285c419828115860b7418886b7173e1e7c020855a8503110c1fe805b00de027419382dd192a1adc61f8da284bb07940f182d9013a09720a8c02300fa0bdc5614141810616742d28a27146605444bd8bef028209c4314850a82a3020c2d2847302a20a14140832d8f9e13ea140ca330502008c4688a27099e0b54090c7f702421f7a0a8c0830b4a1b9c4c38a330502008c31486bd07fa2f2410e88d1077e054419683b9144e167468682d50b22117c34c894b04c20c346908c8709761ab42e48489066e209a140c0830b4a1b9c4c38cdd05fa1bcc32486510d7e13ec07a8c8709760c9c1308285104a0a043d4432d930e020c2ce84730a56285c61d85e10c3a2b942df42d5930e24c4185424d8f960f643e3421d802e004c2628dde80bb09ac10687cf00ba290a0cbc439087a184c07f80ed082d0486041859d024234dc0fe84bb0d0616942c88473032e1cc425281350e321d9c5668429106607f43d482e304ca08f45af4197810616740fe81211a6e087416a81970b4a093216ac5731065093669b81fd0f8a098c462882a843b261c041859d0b4a11cc6118c6914d61a9c24485c90bc2194c16e8a8b04c20a142b841978976020c2ce85a50e321d6c0cb8a6b0b9208720cbc4bb0d06020c38c870d0e6e16740908d3703fa1694239813516ce2b145448adf1042209c24482ad101a1f141ee8051093210045648263065a2cfa090c1fd09761a0c4c380830b3a16942398a2712621b9c68686f502421c6409a8b670bc218744b58a890d7a337428283bf05aa329209aca170e9d048651389871262020c2ce85a50dce28cc0fe84bb0b2211cc09082dd05fa008c1d6862911a22f241dc83bf0c7e05446c08adf0dea34340fe8b5f049609346598079026a381c41e41518bc2329209ac1fd0d06285c33886ed0dde203438a86dd0e6a20b4584849913fe04d437481510fa10486513898712621bd4041859d1a1a169434184730d7e1af409083c70a0a1924328861d01ea1aa450b832709121bbc13082850e6a208c0cb89b8897711cc41444a5897626b2237c3df10490e3e34187de86172bec41242818f8a1f7c0998957104d08f61718bc0838f201440c87d300ca1eda041c0830a22) (ReplayFast.packedGroup 6 0x142a16cc7f717121dca16bc75b1b150b5656887f680e70f7c26d807308490a4e1d28bf0850f28ec51a8a1a850311344a542298b2a07f409982290e221c2c3b588a110061ad40cd427f8d1e07f449f83d084d7032444f425587860ef423f416782ce28aa042c453010a09542a2858e84bb12d4507425b841a3612121cd3d105109063118c5281ef090407b8002848300d407b8004847f0be45fe423d84e61a72116c3bf0fb9059622b894c81fb09b4106816504ae2404045c0fd011508762838c4c8437115c4a5421988b631220bbc17712d1085e37787350805080e22d869a8093080c024822c8427016c39a878f08061a944214211982e19e20ccc6830331080602d842282ef099c0bb41f98d0a221205ec41d017907b602e877683af1a3c6de41c9982e158a0e0c3fd0af506ee02e8962835f1a341f0411f87e6047a055c62d0155068e102823c83371a3c46241638d2212ca0acc0c50335051e44b8d96827f22ec6be406187d6018209dc59302b1037e10a82fe81ab18b44ec40cf87da2cea05fc347007d002605f8008818b0314004405580aa002201ec03d001100ce0198008805f00bc0044025804a0022002c005019d0236002808c8007000c067408b8006022a061c7cb09221f1a060c82709a22092023c935008d026e204869480d3037c06a89a6808f177c2f385e9176a030c023813b1a39011e060809b018601a402385eb176a179c2ef85c900b634744888acf021a09cc2218621055a20c436287ef0f72210402786da8183030c419409b827e030c69b85e7008e01a42ef80110182239c6a4888d0fe220243eb81af03fa098c0aa88c50e3a1c6c3b5879f0aee1adc1ad8ccb099e214c04d8c96827f030c2f385df1a3a177c2f38069018604fc0b182dd176a04340a385eb0bd2177c29e8cd114ce0c9457681f917aa074c6b685c682c70b7406185eb176a17a42f385df028e334468e810d0c420c9434981f903a6008460683d2828f1be46bc8be6827f177c2f48bb5018204ee25c8457021a2db2091c84d0b2e1f2208fca2b087103c64e08842806f00dc04640c3913a03062f385df1b8502f668687f71a36109205bc27b0c41024622f894a80e31afc35e863509e501a62f488f304f617ac5da85df120a168c2b0824301ba1882031c32901220c8a023c2530bce177c68e85eb15722ed429e8047000600141fc80c1090236bc2b184e309d2002c2cd821a808f17ac55c853d008e00241fb8c33071232442b1800b0b36051c0914047976a01a402380710016018c43640718276084429e86790b360fac09f40698bd62ae405b8bb50bd214f444780bd10da002c2cd811f0cf211f4034862f19ae0032023c5eb157214f402383eb07e2002c2cd80c3090616c403840c389d2139423b80698046068c09140478bd62ae45da8485090236bc02385b109c6008c061800b08b201a443640c3800e058c23d4069976a03742f58ab91b5e17a42ef806908ae0f4a05bc06d176a030c2f583eb197e12141c480af9162259a055c5430f020eba048c1d70375018602f84af0829003e030827f08b6003c05789eb015603c405b89e30122173c109834f176625cc11f40b7815609fc22d89eb01e20cec05b8090834307f429682630b2a24f20ccc1fd02662c7a0a1c14315c2111a0cac45b0d31020613b8081032a19dc4ba8896832b09dc22a8af111260d9c0ca8101033219d45c041958c7606520ccc45511260d9c5788101170223b410b8219117d065667a843714a1060e472858c82bb0d0c2518df0818f0fac06384871a2e33e2063c3f9000a007c063414d84a600fc68e412180421dba01fc03f094e017403ec253030501ee194832101e61df201fc15d11ea01ec0a6815d02422bf413b805d0016094c01f86730cee0fdc1fc800902ca096c12b807d032a12c46458b130abd06561b481c91b4101ee090815d029a002c0ca82770cea2e5403d81a0832b053433c8253007e1ab448e82d711ae2802090c15d15fa05340ae800b0242094c52a814d007e01744c28705190e20bc0cc87890329066636483d70d921f9c43287cd13f621a20aec15d07f201740a6800b04a600fc4c289810b92293c356870514960ab448e88d7090a2804058846b0cf206646dc8182833307042678a551066070464381991019070613981a1867a08c20ccc52b126e0684118898d0331068629585910afe0664139825a8333016c0cc84c711be0b8c14887270e4a1d7438d879d03da1adc2a981331665066602d86f70e4e0a443fb415d80ba05340058253007e05745ca8985130224dc52786ad0e0a28040e0867907ee002441981990cf20fdc5328961192213945598306833301743224195910e1fcc445887913f61f620aec6a900ba05340058253073a05742cd8603038a1ab20aec15d06f62e4c1c6415d8782190470c801d172a08020a6c12513a9052e1298832824b094c120806d060a1ab422d88b302ba0ba2090c28706ad01ae03586be81d731a453582f30752270a04dcafd010d02262d08694810f0224413808710660abc044805d010e1e6a044c08707d2016c1f883f507e6225c33b83d508a224bc48885910d320984141809b00ba16742d08d37106620c4044836b032a133c27780230342321c07581270296005c1c58199142e04d433887190ece1c5421488ff15261fac56d87be81d7))) (q (ReplayFast.packedGroup 6 0x20cc1298905046202da109c0731019077e1f4844d141e0a4c20b41d981da0e0c007860910661a5435d86bd19ba254451e41c386f2119a007c383001d06ee015803f037609f411b88db0e0a13ec18b807a801f03b430488330d76003c0a7ca311455003e2cd859f0386053c30488330d7600fc2c8800f016f20bc412882d0f8a20a441183590fee1f7c1ef81d8801f00ac01f80b7001e236a0ecc52f0d2206620e4c68303530f7c13281fd018501ee523801b00f502de01581a905a62ad435686ab016e09ec03dc1bf00f5070e3048bef1065018e106834b00c60bdc4d8414f829e20b20dac6cb0d8a21a40158886829f053c41841878a5e20a20a7c43b021b00ac6e040ed905e20ac305882c813f0acc1e8406385a6018c11d403187d22bf42288031192e10f427782d5013e03b412e403181960b5401840cb87d211445bc403195e6086c1f48afd01960cbc5bb86d9002a15f401840cb88a22bcc10d83e915fa1834547857d06ca00c663080310cf1027e1f48451192e10f4277807181da0b3c164403d81c60a9a015c03d00562b0201ec02b0d32094c37981b509e6061c1818c5303be00f4086831b0546027c153403d836a13cc0c38c5303be07643048303005601c4488890d09da34344a580890d2a168c41789a3113a20c4379859104a60c9415682bf0582032c41685cd0392053c33381fb0d4a0aac3ca8003000a1ce43b4803d0fbe156445784750386274c48f41c9805606d4279818718a607646ee8d0306060c9416082bf00e2268c418825309120cb4015894b00e20724630841a836b227401580710d32243404486bb0d7e30f418a8516830f00ac0388911129622744d186990d2a168c2c8890d011213b42798831105e0bec35e86091056321c406826104a620b43ef82b30cfe053c0c388470f92156424b849505b21d9c1f283e71c1d061e23787c5154e2b9a0a7cd0d0a6617343ef867f0d4a1e543b486f708de1562065c02b15b201c6038802b0196188c31c863705d213cc011801f0369032e038802b0d2a032c35f81e5029e18a432781870045053e01580d38d3235c434a40cb80561a6434a807109e618ac6b8409f800a22c2038c0710056252a038c0cb105600ac34c82610d2a034c0a780cb0426203441482530506169c02e809f135601c44b887df0fee343412887c910a6090c5dd42518a5a11bc377870b0f8a1e34418414f8426053c64342138d7a1aec18184f2829f00ac48840d399ee33746ff802281971aec51884f2813f0bec17e802309e600ac1e685828057027c01582fb09e60bf406540c38d22231a04fc451104600ac17c809f00560b74228845d0186034c38c87f7126a1f144068205181e099c3d440d38fee20ac04f880d0d66114422b878900b622741028d0d185a1d3a061c82908a2343404f880d00560b7435984570f12016c22e80c3105614b40698e030fed034e38c87a90fee08145e08a3704ce1f12061c82b08a2115c02d86b30f12027c4068d0d0a5a1fdc102874f013e2034129844308a2115c22e86b30f12343402d8c7b01861fdc10280bd0a5a00ac16e87190ece0ecc41088250f52136c03a899917821dec21382510fbe098436f835d029e232c022875e818714b42288d0d0fee1d0c04f880d0d66114422b878900b6380a04fc2f30057114422b845d088601c44c8802b01a61af404f86bf1c2213cc278850f03be030c40786b30f121afc26780bd0e92208402d82130fbe20c43d286ad055a273c3fb42138d661e2405e87430e6e1d24410805b04a61f7c3d282ff13a5030e10a89bf196900ae4c880710d66114422b878908ba110c129880d01860c3c01582e910561f7c02d868d104a1a840ff82b3105a20843d485330b9a124402786ef04250cb641082ff892220920bdca090f46099c3ed4073904a1f7c4108b990f5100ae17f830f018620344c880710d66114422b878900b6117422182530ade1a340bd8337017a133c3608609105a14cc2e6832d0ece208441287a90fee124403986fb040a1f14231823713960ad4414859100550cb602d832c866f1a3402d8743105a0cb603b8b6282f715bc22b845d188627f4136820d128230c40bd8117173605ac01081e30dca1b02187c83113220bfc34682e900e21acc22884570f12016c22e84430d7a1afc26784f30a1e14540ec86ad055a27bc05e88210e861c1464387df0e9e14cc6ea42ff85d220aa061c82f00e220b406189331055030e4c8845108ae117417f82730ade2644346853308a2115c22e82ff018605cc02e880d0d661e2434b85910b420c3c3ef8c43041a250440d8c5e861f14cc346805b0e8a20c43ac8d8b1051030e406899108ba1acc22884570f12094c139866f00ba016c3eb87c70f42030c18787451bc90c3e3df869718be310c10689410b42206a17fc44305fe0c1e51b87c4860b16943e242ff8a661a342b7805d101a1acc3c4805b05fe1fdc0aa82050ef61bb43a4876b017a133c36086090d2e164469642ff82e614cc346856f0d661e2402d825304c209ec64386ef0ef61bb433887350e921dac39080bd1372133c360860905fe20243ed8b150ffa013c5e742ff8d1a05542108578813f28ec04f42e999a6027a16cc811154e1fea069c06b01a613ca16ac4511221056e16a87f7171208c451b8911089a0b642ce827302b609c44bd8bef078e) (q (ReplayFast.packedGroup 6 0x18840c5895a8327074c4bc418b865206fc310414b857a083c5de88fb145504de09187e6825f208c41284910fee1b8c3d441298056209a093c44914e5045651b886a821b19ec24f873281e319cc4b640d1842a3332065c20d05a6345205aca8301ed027e296884a8087196432d85890b0e0f340ea8c4f02d100963928791056619fc01280b5013e00ac06886a50b92090c08686cb019604a40218114819700ac0938874808700943c882b30cfe034435282430b92027c015872503fe04a44ae80cb01e20f7c3168042825303443c8809f004a0acc33f86a5048617240158725024f18744ae80f0821b027c0128791056619fc06886a50486172401580290e4a21942ea886b0c3a03c422681dd15e604e41f488670b4a1ffc0d087cc81a3027c0158029016a0094386875b056619fc35081ff044212240688aad021a1eec54a852f024e045424683df10d61d3c23c868d126e219a093c025016a027c0158a9500521c340ad8acd146e091412688ff0f1a08bc24687ca821b113450783030d310346086809f091200ac01480250e4a1c34159867f03fe08841448949159a2574068861d146e1af45f78cdd05ba087c1268505051e302c11583bf031601045ac85c681a31a8404f802b016a25743dd8029159a0094386867f03fe2fcc08a848d07be049c021c0430a5a0342093c02b126e08fc3e6824d0f190436244809f005600a405a80250e4a19fc35081ff021a2fcc4ae87bb01e218b4021852d0d1a1d3c1ef811590ae1b2c42f40f181e21aea086c02b12d6187435e82dd02020a3c0c585c306660efc61382d0805300a441980b5004a1c943c882b30cfe1a8401585e50d4a1724121810d12d6187435e82dd02020a3c0c585c10b8615241df802307160e5c591410d85fe2fca078c6bd05ba0404147850503160efc2e140b584a6027e0148832804b00a40a58825005220cc0158a030e1a1e44159867f0d4a1724012809f1872166c078409f8e1a0acc01488330f2219fc35285c9004a043405a809e821b168434b80f18ace09845c640b58cda1e44159867f0d4a00ac3a680430a6614dc29a882f0bb2175c0da8949016a133c23440cb91ba214204fc025126a1e44159867f0d4a1724014809f106600ac078870d03fe043412688ff024e159c2d0811512ba34343a7882f07be2372012c9350f220acc33f86a50052027c419802b01e2153c38681ff0a5614ec29f85410a7a0094086824d11fe049c08a8a271a1a032c3a783df0f122d043e4884f05ce357a08ac93b00861a3c3a783d907be27042268d6b10a1043622d84550f1234343a740f1805220cc04f82b303fe0434323802b0e1a19fc350827314ba30e402186cb10ae1f3408a8afd089a1ec44d980f0822b0be4015884907be1a345b18869129231c435e82710c66142a086cb43105d0346346874e813f00a441986950b420432021c8670d9621f2014cd791aaa027c0b284570e4a1c34159867f03fe08845c48c011a722b3412688ff0456049c0208b7500861e34068885901962a4c14882e300520a3a068c4570111032e464853910e2192c43d40298e1a19fc5c4845718022b34126822b005203440948041024e059469c8791025e1b541c884950e0e1a942e485d30326072c0e6824b0e361e7c35b84650e9e14ac56e845716ea2e245668557019601c2021c70d056619fc0ff824d045623fc69c87250f221f043d087d10f960a44171804311920a3c0d68115016a1b3424a86ff0d4a176c09b424d844205ec3e082650f4108be093813305f61f3204fcd55013e002c110822f049a20ec49b859b0a7608c44978142849b08bc04f800b0e1a08842a786c51082167434f81490f56093413487c6845f027c00586c50e1a02a4159867f03fe0984141828504e623fc115824d024e013c18787b2813f355404f870d11ea08bc130828304e623fc093824d10520c3e2cd853b131223bc0038716849b0acc33f81ff045623fc110878d15f21842117c09f0d8a02a64de882e813f1acc38682b303fe02a4117883710b2218c12687af013e26cc3fe8bd30f95093634f85a10d8a217a117c0a910420f64362822f072a14ac41783d9092220a43c882b30cfe1a942e4870d0e6e16842b285670682049c2008a0d0886098434e422f8d661a1c4178d37168621c2054c82b0d660acc33f81ff0d8a1a1c296874f0dea02a441b885f045e0934600845110c508be386875b026616541ff822e81531bd438682b30cfe07fc11083d910821e5c2288c010c221f1c506822f04c609a402087f901521eaa181c26114d90bfe2ea882e85f730042d2828303ee116c52f42f7917604fc5828484841314c410486ee85d30b646678af685b337cc35440b98dae1bac37e86d5065602e2167c8bb01ce038c4d283891b0d0b2625180c909d226ba149c0070a960502140c51d09b21b14430427d918620e212ec7d50f72201c032885084770d340574237889a2534140860c80e30fa4226873d087a03fc03841d983421d9a0e4c055082903e607c8002828317042e283c10715048e0a088668223048c2ac40f384f60b4c190832901e6301408840ed90921ffc42b88650fce07243d8400f81da24dc00780ed03b20e0c11b823b106614ec304858915a609ec1288d690786267a128c569022e2bb211dc00f0d2d080e1428202846f26340ec8383001e) (ReplayFast.packedGroup 6 0x1dcc129882507b2209c24d84e10e6a1cfc3958715030a02141268b99101a314c5de876d01221fec0fe83d103f20ab42998b071796213c30e8192812302843fb40858ee6094c41287a9104e138439a872b00a624d404281ab109502163b98253104a1ea441384e10e6a1cac13683fd00a6126c14183d900ce343c0c28d0d0cfa1a8429680d103f205bc51281f70522314c1798a750ed901460fe81af0a5a2f84099874f0dda19c437782bb06be1c0c3a187670dba1c5439a834502c60124028813080cf02b4048808507fa019c1368053104e1a842ce809c8123019c04283fd012102b6033808507fa055a04ec6cb02dd019e033877281270a141938323037a2f52042cdc1050a26f2039c1871059014e3b982f90ee6014c03980850d7a020604082770eda2b1c2c08308810b014c3b98827010a188c596408580a61dcc042894f12050216361877280e7014c3b9807302ce024c04286c0812718dc31c8c8d1206008c5288585112e0ae43c28440810b240c0878367112e0214220407387fa117c488405387fa01cc488845f12221dcc13b8053055a0be41908dbf105e0c8c0fb81f1013a09c2029c8270d96244403988231056024c092844304da1dcc129882507b2209c24d867d07fa1a8441780ad021220a4406852d03161d0c5a9835d02861e543c782010dee1cbc104802703fe123c1ed805283171e440a1c6a5048618745f7412580e61042056c277161a20ba039c9110ee601cc0568a35143901ce0398773046225ec2d38a2b086209ba039cafd126a209c1fe844b0ee6094c3d48231019624440db880d0fbe1f1413480728213097c16240d18a5a175439a873b0e721bbc36e87950ba2088c35240cb98a609cc16280d112860f1c639402d906200b406580fd824a0b0c05a40cb82321fdc68482cb00ba032c1308699058631a428d8a45065207cc0c540cb824a20940418afb02321f7c04185f5104200ac419868b024a209447a850d00ba032c417882d0f5227ec63487c509120a0c3718b00819700ac0928825059a23d4419850d01fa212c4ca8dd3019503f63d98c6909121b8a065c02b10661a2c02e85f5001e0b3408c88f5125e114404385a702be042416e82ef03a211440158833192e10f4267806f13e61ada016c831005a268c4144077926a166c2f98142805b02fc4128b67101a063c10d894b120a2f1c37a802d00ee0632016cbc7120a252c13d854f11ea01740658823005a169c0d080fd0a36051411a418d904600ac52a844300b601740078833101a23d426c802d038e097429785cb0e9e1bb464a879d0eea0a2c0c687a8831f153c05f8b6700ba063c2f9803108ae2e242c88699050602da0c7c80d104223d43d4802b017e20941ec805b0a9e01745b3800f106620bc3ef882d06b207fc297818f0f8a16644fd418f87b20a0c49b86991056110c3438b630dda1e743ba818d8b5616b41ba837706e6063c0c8818d04161bbc39a82370da6124c46c423785ca226c26e8c948417082c14686d10d6e137444d41db847e08da0ecc52d03b2200a08ec1db0239045e08b816a859f24ac6b88af28593186429d859b08090b1e30d8b0312fe135c5928c8911c50a4e26a84d11066094c412426d904e09b441984d5104501ae0358abc84db09b441142918d7e1aec3148c3484db094c06042338ce610520e6c6ab149e08ca0dcc02b09f606e414881b4829709ec0158927177a052c0e68c52849709b43c1824b131e317a114c52d0cf6098c1144017802e07d40cf82931ac502d6139894305da02d4672429180ba09ec16981a1183e0384119426b984e09ac507425f860202b466d80ff01f6097a116c6bd045a16fa0f1c02b00ba0be44bd89110d7a1ddc515843103c624b2147c53b0b3624345188231051e09440b48c57074e001c46985fb08120d42147c53b0b36111c2c58a2b133d0a0619f88b08337008400e850481570efc1e180aa82ff0fec28340f384ce066a031c05d04da032c079817f00c509ae31286268497115c394423f874a2ddc03840c9819208fc418867b0cfe1f7c62d8828847f08fc41786cb0d8a04a4419423f90620326064808300b5032611f805b019208ac0dccacd037108fe02d80c9127213044c141cf802e21520dcc0f30e0a06fc523400d804219e462b800c8357216440e880082b314140118d8d0d7d032602d86a90d5612fc48e40c79ac20bda051c159000e0b24064825305e209ac11f80a3135e348c25684ab057e07ac0dc81b30356041c06383210d26073c6a541ab85e2032405189af095607ac1258d22814708fc178826b02b2001c06483eb01ea0a045a682f706fa106420981ab19a207ac00981b31892028c18f428181ea0bc40648cbf095607ac125c1b3131508fe178815901920fac1c48b4d09be32fc0cf81ea82b303240ac8d2311620bc45d0415982b222c41f5810101fe1c2411f8b4c82b322c4064801f07d6133408082ab1b9e056211fc0c9054a2e841c089db059e00620d5c007003a0fac65f81ab169a2f2c1be8cd0845f0fac1a680af19e108ae1c78828843f12fc523891d0bfa1aaa04fc09f1099085612687a903fa01d4414852d0ce21c8412781550f89077628e84d90502217a0eac13311f9074e163839b0525022e4808c43159e022a0e6c0fb0ed9072e2e383bf0f1506d612988da835b03dc21e41a185a6)))) (q (q (ReplayFast.packedGroup 6 0x364001404985f215b407f8020808b00044184043814605844588d61055627dc6cc402983b609aa010c2db12f5007644880ae8017115c251834307d608bc0678b3d1ac1001e410800180a6000401588330d8a001c0258042800f015c6d2801d000201cc22e8057000e014c01588330d8a143433e800b104a00843ef827b120a164401487a9105e1f144c987f7137a1364050882b151a1d1a014c053000e000401588330d8a220c4de8044804300743ef800104e601cc22e805700a60ff4106804f0092008417a8b4903c2096a005c3fd001600a413980a880530ff4036880d001600ac4198823009a08e43df87a30fb6321c0bd82e301850076000807308ba015c0038053005620cc36283fd0cfa20bc6d288230d12007424886a3104a002c036859d137a203411882610052021438c87b30346200200ec3fd00ae0004039845d00a6369401588330d8a20bc221800704861a8433e801d0f2a1a94159880d00da209403b81fd044608943fb875f04e608c439d89bd0b221b7441588f7105101de1fe8001005619f400380530486015c039845d1b4a00743ca86a50566203403688251066208c34486c5105e04bc13989bd142e01dc415408583fe2c640c4401d8e72208c00e89d30f6501ce02b800700a6090c000802b129602144128073142e294c13c87df12220252039c001005620cc3628072810b000401588330d8a20bc1fe894d0015015e000802b10661b141fe845100ae002c039c94d105d015e0008bc70fbe20941ec800108a2001c0298243005620cc362867d010a022c417859d0d3e08f46a1807310521fdc0fe86ef0e161f1402b87a880e7014c0038072812b20a41ec87f703321f12045c28317c902165e38043142e2094015883310561a1c03b81fd05aa1fda03bc3d90dde1d6441489690f89014e000802b10661b140298451011220ba029c001005620cc1fe805300162094027808918b62d0c221845d1046157426c80bd0e861cdc0b88bce800f000401588330d8a001c03b8c5b105d01de0038001005620cc36280770b4220ba03bc00700ee011c1fe853d0aca159c6b68935169d01de00380538002166c4828066800f16a4000802b10661b1403b8007008a01363c1882e808b20a41fe800b104a12440008bc70aba00ac52989050b22252c221827b131e20cc28687a910561f144c980450eb21d8402986df0219011626c852d092219f435085dd0aa2014c39a875f08020104022804d1772044c6ba8787017a07ec5bd405389b214b43b2872b0e5e0f8c0a98617180e119c1ae8378800f000447a87df000200ac41980770cfa1b14417800710561a1c41483fd001620941ec852d0f521f14134813300a624fc4f04053801607ec0ff81fd101a014c3fb4007937a000401588330d8a20bc139854300ee00041fe86a10c3616744bf89970b0e047400380b311c5001e30d854304e601b40034077809600040a4804f800200ac6a4404b800200ac41986c5147e20ba024c98f147e1e0c125820d022e240404581e080870524417401d8cfa1ce438787c502661ea40278269080e04b4113804900960adc5dc40078b3a25342288077137a161c2c4804317620214003833502d200743708c5d0a261464241408588a210bc1b48ce90bc6046c18c831d0cd2149203bc543058d019e29d859b125e08c403b4057826610b2029c27305da02d412c8257058203dc4ed80df02d500060008dc0804f009c028c7f710561f146c4882c804f2524023853d045a1db435c81070125000600083fd00a2009c04485a118c5009e1fe805115be014c0338d0d04da1dcc0008a3f04a620944138279010a015c50b87f7004e0254406402784860f6424d867d104608140d786ef0ef61d6439a87490ea620a43e285511392009c247812a812b0004048c14b0ee5015e0288773000228fc12983fd12d6187435e810105a20244540805702fe052c55740578cea152c2a4814500ae2f72048c96b077e187435e85bf0b860d542a581b30296328a028c77312ba00043b989e303820a1c4068a3f0c8e019c0298253104a0f64413849b0cfa014413c8a1704861fdc102882b0d1e1bdc37787a9026a1e5439a87010e321d9c3528403056a1f14347820502aa099c07988030aea093c16f82e1076202540f4817880a3316c000c7df00a2000403380530ee6094c41283d9104e19f40428afd12ba24d404887a90022138439a86df0eca271c0eb87f6812301443b9893500a6000457e824d104e0ff42258253050e084a028cdc10ee6000403387df0122014c04e8051019a1fda04ec287144902464ae8a1680a31dcc129882507b2209c24d867d0dee1e54143880d05661a944ae82428003209c3658823105e0004029806704da1dcc413849b0cfa1f7c686882b04a620941ec88290fee0c1c222826300a10216033882a800300046df882f0b42312a000c05300ce3434136877304a620941ec8827093619f41fe8d0f0f5202143ed87eb0fc6028403a87430e961cdc3a6872108061004233804506560e4c048854f126a1efc13381550002081c12740918ee6094c4128827093609b41ec87a900a602143ed87e301421d0c3a684670cfa0ff4687873708020e4c201804d008a1d6c03387eb1a1a1a8470987e90e9e26ec365820702de02e451b85dd0f7d02163d483fd1a1e014c0338d0d04da) (q (ReplayFast.packedGroup 6 0xf415f819f05460a9c33a88b11a62228c19a81ac807b0fa42268033002e16bc03785b30c1e376469382a7007a00642f68bb5008e016420b8afd168d016622683e9065e00c421c8471039d011e22683e90826283c1978b4700b210f201ec013181a06c2019c01700ae256460b8033033e00f433a88b1008e1134034806f00322a3c1a6832f15fa01c2037c3a906a501a62df889906fe2a3c00c40558a06040a023c033007a0a8414b88b1041e07ec33a801712b200d441281a5033e305c02b87f70e62314c418883314aa0154136850300d2110c22d803700de01042078c49002a03740818023070a16fc140835b06c6011c4d58793146e09e403b87e3109a212c3e4809f03a901be02b803d0cea005c4ac8c170066067c01a88b1052e083c02a806908b600dc6298503054206940378419011616fc1bf838500322dbc011408b802e256460b806f0832015c01e86750066067c01a88b1052e083c02a806908b600dc2218c530a061cc4418826d14aa20cc15081fb104a06943fb85c90b6e0ea4140801906b60384081802306c6011c4d58175146e09e403b87e3109a212c3d687c902aa04cc0bb407787be28447098215095101be00b8959182e00cc0cf8035007a19d44588297041e0154034845b0886314c2818731106209b402b8a5510660a840fd8825034a1fdc1a4840b122e0cc41978899003228dc0748169020a163c01183c90caa0c84130806f07be02f4047874b0e42093c3638cb280df1b1c42440698e6201bc1a48917113201a400c841501c21a54329832480df104c54883a9073616fa034c7310692245c44c80191806194c34a40558e62115c65785f3159a104c20a8c49122e22643298c02807b005c4ac8033006a069460b8057153e08444b385430b7a00f41528055011601a4209841517e20e7c6ca826b06da314c03b806f1a06140a037c3c90206008a034c2e9089a20c400b8959006600d4108854300ae2a7c01e82a5055a14ac60b89670fee01a46c3821d18a620cc037808f0fc6113c426884b146e0292047c075168901be22b844d088602a2034c457089a005c4ac8033006a08442a1805708862a7c02a808b007a0a94156852b182e259c037808f01fe02ba02ac017007a0a9415689590422150c2958c1712ce2a7c0198035033e039c5238caf00320e9403480551b0e02b420b806f0a16110c057c6c3015320cc418826d00ae343441280170fee227c4d580af146e34d40fe80a1109a212c052c2290f9102861ef8b7b0849015601981a500d2008c00b8959006a067c01e82a501ce00641d28caf0422150c60b8a9f043a365402a840d18a601dc081860d0a0501de18d869880d3005c4ac8033006a067c5238831007a0a940738019195e08442de8543153e015c00f80691b2a1034629807711e202a468c4077878602d2034cc170166361a01ec033002e256410885430b7a305c54f8035034a067c004802f018a006401180ad00d232bc1d0803c80d3005c4ac82110a86305c54f802f0066067c0048019015a069406280230b7a00d4119841908ae0e7c01ec36d07921af42814035834a067c0518c55197e008c1df89f71afe0a844f64033802e256401980350cea295c4584035953e35841554033802e25640198035153e00bc1554035806a00cc00b8959182e19d410788b10b8e0cc4209845b18922d1c01e40358066005c6068069003200d40e282a3054e083c5668b46806b33444af4033806600d4034c3a90736170a01ac017006630344ac8c170e62334426482a312be115c4588a81122e105a019c01712b2305c20c823b0665005e019829d00d208442a1852b153e358460b8967001200d4017829f052a015c3fb873106c20bcc6ad8d3700ee352c51b8a810666005c2e18b9d083101de39888331356209416e8609112a187c47881dd0a3a079c35b83df014901a6019829d153e0a7c5a8854b07d603e400a81410e620d84034819d0c5e011c09e406996a20fa402b82f307d61cc44198831006603e414e84fd06c2036c034882507aa152c54f829f01620b743fb88e903960dc41da80a1157a11b43a8871b0d8a1b1c69a8acd022a1ec442481fd049a2f02019c03316a2069c03b89f106c101de03b8033134e02640d3854b116a20c417982c119a20c4441988ad15020e8c44a8525015f1b1c2504099834e006c0e9405981321a62019cc17006601dc16e80570e620bcc4188833017202bc69380590a560c340ca86991256115c36380ec81730bcc419873110620d8454f8549070a0a6c2e388950c3e0eec36384a108ae160a02cc0570fee0bcc03b873105e20d8460b8033116202bc69382a90a56150c0cf85b50b7a16e402c8d87159a077c04740b3982e02b4047845b09ea022a056c44d1245016641282dd00b2365402a8019015a0ee41e180b3195e103405ac1470a0502ce1d5840f028e353428140ad9062332447880a903ce05440d4851c81530f2c3bc4033841e2a7c15e8d5b134e00cc10e40a188ae148203bc3eb16a20fac1b088bd070e12ac65f848719a2067c44a82a90cea381202bc0cb00ee015a045cc1708b6072203bc077048a056c0458d18813b26f468c409582ca20ba045cb8900ed02162a485b500120aa203bc0fd00e7001c418405781fa20c2029c41304321062027ca31129e28a2026c21f19fd012e53389db01f6) (ReplayFast.packedGroup 6 0x212c2d081ee8027001c016800b000a17cc2c8867f005620cc02b87f703fa002468680030026285c376876b105a2ba43e24013805a00142f986a1005635ea005c00b0fbe00b4000821b1041002e005805d106202443ef400d8012001c001800c80170024003800300163474006c2f30eed002e08c80eb0fce22e43f74009801a01744188001001600240038013107a1f1c41d8595001a017441882871066000400580070006015c3fb8013107e20f43e3879715d22f1c3b382d70fc1004e0068009000e015c008cafd00510036004800700060034350803f058600b416781cc801b002c004800700ae1fdc1448831000200344208873107a1f1c41d814b05d61f82006c009000e0b3a005c00b089a374a005c821000e20ac0008831005a0ac408c806d000e000c0048a1700ae1fdc5e286ad055a1f7c41283d900b609fc3d44009926a002c004802b005a114441980010112025a005cafd0012002c02e82870f35002e036882500b6001c00180570fee003c008807302321f7c41581fd0d1e002c42088830faa0f644ee400b8d1e1f7c0fe805b10420f6409b810b091607e400585330fa5002e57d805b093a1f7a004cafd089a00241f4834d082e2a3c29f8dd9189100261f48b3d07d200246ca844d082e22c46e48af2801311341f48601000f00242cd80070a76003449b82c907d203c404d82508013002c00680070006015c3fb801300ba167441889ab048220cc3458d350d8e080c4a6801515e600240fe886910ca1ec44248443104a14bc03a80a0802b001c05188e507d618642ce893700ae005432f8a41076e048200ac007137a028c1f5859d126e015c0f881f506260c6401c8023197e09540c14013801624dc003800300ae053400983e9089a235457e8d1d02be065c1b38360802724dc4c68003001a015c05b400b801a019c0058003000e0594006893700ae00c40098591016d004e2f980068017001c0b280830056000c1f584a30686002c30c813f018e17fc2728545065e00ec302400d801a086c003400d823220c40a5827b01390026267806a800f2084000883102320174016806d0006015c49b877f05860d840e6853b0b3613e40068929010d0016003802c80070014016800100062082002c005000601ca002ca6b000a046402e8003116a17b42f7801305b2122415880e101b6002433c82a907aa225c2d98c5300da015c4198abd105e1fdc31082850d9209f2004c5ed05b2036c2f388b500ba015c33b80170b660a9c0f283390032005400f83c7078a002200ac5b11162000c00a86428033000c00b85ed05b2036c45a85b3054e0ce40f282dd03f6038415885ef0bce00643178360803301b455e86f51066182408c805d00b6015c3fb8d0d0c86188414283ad192a1adc130809f1c261e7c4fa8554802f17b416c80030562001445a80131162057c14d8361070a171a00ac365174a0cfa009c6750109002621c844108aa26a2002c005116a17b44d380db05b10016001806d034e074c354400385d2000c00b8005182e0fac025883112921dca001c017000a305c4ed83eb14ce036400180ef0132012c12440058066005c5a88015000a22c469380091ac203142dc88a7198a0a8c0098019057e32ba00cc019097e347200cc8b30991004e5a88005002a00bc6938233006603144538cc505d23732002c015002e2a7c2a482a1000a17141988013181a26da009c015153e0a842a480050b8a0cc41bf8b51003a083c009805305d21322009c015153e0a842a480050b8a0cc41078457006a105a002c015153e0a641508017002630341d485ed1502006441881bf0036001426482531a310016436816d0009006e00b8015153e0a840098c0d006d004e54f820f002a004c20c841301ae0862009c349069a004c00c81bf0036010c20a401b953e005414c801708ae116c5318324802700cc00a8013017633141748606802b00cc00b8077153e083c00a85b3054e006c01e834903d500f620c841301c6086200ac017006601dc54f8b51002a011c02a841708320ba422b803c80ab0d2402c8018807b0074418803d153e00cc20584c906fe0a041e2836f0c5a186c68c4047802e00cc03b801500872a7c01bc20f006b2b34624401d806a228a00ac017006601dc2a48b51007a015c00a801d01c6039402f80dd054e010c3578037034a16ec023834d081e018402a802307a614a42f94055878e0eec2904047802e00cc03b8a9f007a0a0454783c508ae0dbc011862d00a9007600b803300ee007419885bb181a106200ec017006601dc54f8549007a171414b801d008e0354453863306de0cfc20580e901ea1afa023c03d00ae005c01980770a92007422d803708ae2d442e28035153e0a5c6cf8503008e1abc07481051062115c6628d18808f102c0708281020623aa00ecb51002e00cc03b85490b8a00d4009803d082a00745238caf01c2011c030c0611066140c0818cc51441018606a861d01a5011e01e80571582023201ec033002e015c1f48b51007a011c030800900ed01861f4844d151e004c00a8549069a0cc419780711b3e10f421c806100be339c08f807f078e1422023c03d07d22d440198017008e0064056806900de01de45889e51a4d01be1f48047003202b454f820f15fa3122034c02f153e15241bf8d4080b319d445883311a61011e00b83e9089a))) (q (ReplayFast.packedGroup 5 0x260038005104200044188afd10461a440168adf050a312c001880d040a02fc412882709160c2c02e805b0d7a1afc1e3876d0a16041c19380930302167c49a80a7105620a4020852d042d001e0028821000200b43fb8ae705f208c44bd86bd078e001c57e80810042142c0cd8049020e05f45614007800a208400088310fee244417c8ae7005a002c22f89df03c500160038823089a003448887f7001225340024009800e208c006802b104e20bc004804d0732053c167400d9066003441386c710620174157400d800e208c001880d005a2e245e38acd0fee321c3ef892b0f520b8c01282830e321f1407986c5012a20aa003c003101a001c413802b005a2e24566821b08ae20cc3fb86990f52321c3ef82e304c2009438c8bc0800f001c13982930a1a004402e8731159a2b2c118800f105e1ea4031800d03c622e2006c003101a1f7c05f882507be0174417893718721f14414800d045609a431e852f02661d643b1866b0e2a12245978a0c802320c4003824502b62cc2003cacd0fee00443488003101a0814149841d0f8a001c3d4807504ce004c41283df17ea01943a1874b10661c845e0824f05ba05544158bfd002e0054418401780ba01344c681b9016d0056001880d0d96009441787830fbd004e12980bf138900463d480110fbe28dc41788b9146e0a0c41789370d2e1b2c41887310375004651b850d00220fbc03e88248023099420e8003101a1d0c3a580250e4220c44cc81a30e6224dc16e81ed106500361ac882e80171a6409c845e800f11243d44005800a00ac41180070f8a209c417827500131b2c4184007889a0c1434a4005800a2574411400582e600ac1228003000a20c402e800f000e07b416e88cd159a12f40bd400782e60174579804d0b4d00160948823089a05cc1228005002213da002c0891659000e0048823001a1f14003882b002620c40008821159a1ea402b87f702aa002c131801500120014009883104da19fc0fe80071a1a000c2248127083e20b45b1846f04a61c4a00ac005104d004e006800500ae002c00380091a1a000c02e803f01d6057c007882510662af416e882f0d6e1e7c3b4811107be03243648122801b001400682b1104231a4022400d800a004c51b800d1a39004e6e9845b000a0a0c634807b14d500160168001000a20841418b6a800b23d400582210006001422b801302ba2dd2009c007005a002c00285f30b22015c0048d0d00061fdc4128013109a1f441ef8015142e090c0cc8870802b00ac0038013005a00142f986a10b42239a009c825005a002c00285f30b22115c01580090006015c3fb801307aa0f7c3e4861503b2) (q (ReplayFast.packedGroup 3 0x30e40dd4003801625740028821000200b4004857b0f52000c4068007040a091441880bf104a209c245830b00ba20bc02d87df02e2099448c82ad039a24d41478050801700243d48007000a20840008831005a209c05f882308be030454b894b0fbd00260038245000a20840008831017e0174016800315fa312c2c8800905fa056400584f90b3e013c0dc80ab016d002e0028821000220c40168afd00120bf40ac83ad05ba02fc41180c11896164456f8003101a001c10282450616209402e882f104e016c415800b105224d4013400b835e1a44245852d01421d3c3bd89ff057601e412387670ea60d1409d88a50385) (ReplayFast.packedGroup 1 0xa20840008831005a0174413882f11720014410800110620174016800b12ba000c13d8905036a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825498 : (runProg 6 (evenMask 217) (s1825498,get4 s1825498 0) p1825498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h36 h60 h61 h64 h96 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1587 96)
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
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825498 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4070,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1225 57),Z2138,Z2801⟩,⟨⟨Z510,Z4157,Z510,Z510⟩,(R u96 Z1418 96),(R Z2325 u125 125),(R u57 Z2954 57)⟩,⟨(R u71 Z732 71),Z1573,Z2427,Z3508⟩,⟨Z996,Z1886,Z2627,Z3839⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4102 u36 36) u100 100),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,Z2188,Z2836⟩,⟨Z568,Z1471,Z2353,Z3158⟩,⟨(R u65 Z834 65),(R (R u96 Z1635 96) u128 128),Z2483,Z3579⟩,⟨Z1041,(R u70 Z1946 70),(R u124 Z2684 124),Z4015⟩⟩,⟨⟨⟨Z421,Z4119,Z421,Z421⟩,(R Z1320 u122 122),(R Z2222 u123 123),Z2856⟩,⟨Z613,(R u96 Z1510 96),Z2374,(R (R Z3262 u123 123) u128 128)⟩,⟨Z889,Z1693,(R u121 Z2523 121),Z3716⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),(R Z2748 u125 125),Z4033⟩⟩,⟨⟨⟨Z463,Z4138,Z463,Z463⟩,Z1375,Z2276,(R Z2911 u128 128)⟩,⟨(R u70 Z674 70),Z1546,Z2401,Z3339⟩,⟨Z935,Z1783,Z2580,Z3782⟩,⟨(R u71 Z1153 71),(R u57 Z2078 57),Z2781,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4075,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1234 57),Z2145,Z2806⟩,⟨⟨(R Z521 u67 67),Z4163,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1428,Z2329,(R u57 Z3011 57)⟩,⟨(R u96 Z775 96),Z1579,Z2432,Z3545⟩,⟨Z1003,Z1895,(R Z2642 u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4106 u36 36) u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1291,Z2195,Z2840⟩,⟨Z576,(R Z1479 u125 125),Z2359,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z847,(R (R u96 Z1639 96) u128 128),(R Z2487 u128 128),Z3598⟩,⟨(R Z1051 u69 69),(R u70 Z1951 70),Z2700,(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨⟨Z431,Z4124,Z431,Z431⟩,Z1334,Z2230,Z2886⟩,⟨Z622,Z1514,Z2379,(R u64 Z3272 64)⟩,⟨(R Z896 u66 66),Z1724,(R u121 Z2531 121),Z3722⟩,⟨(R u7 Z1120 7),Z2005,Z2753,Z4038⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4142,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1389,(R Z2299 u61 61),(R u57 Z2920 57)⟩,⟨Z682,Z1553,Z2412,Z3373⟩,⟨(R Z945 u67 67),(R (R Z1794 u67 67) u100 100),(R Z2591 u122 122),Z3787⟩,⟨(R (R Z1187 u8 8) u32 32),(R u121 Z2093 121),Z2785,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4080,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1251 121),Z2161,Z2812⟩,⟨(R Z526 u67 67),(R Z1451 u61 61),Z2335,(R u57 Z3015 57)⟩,⟨(R Z787 u72 72),(R u96 Z1616 96),Z2465,Z3568⟩,⟨Z1022,Z1905,Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4111 u36 36) u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1295,Z2203,Z2845⟩,⟨Z580,Z1487,Z2363,(R (R Z3210 u122 122) u128 128)⟩,⟨Z858,(R u65 Z1673 65),(R u57 Z2497 57),Z3641⟩,⟨(R u6 Z1073 6),(R u7 Z1977 7),Z2729,Z4024⟩⟩,⟨⟨⟨Z440,Z4128,Z440,Z440⟩,Z1348,(R u124 Z2255 124),Z2892⟩,⟨(R u6 Z638 6),(R u96 Z1519 96),Z2383,Z3319⟩,⟨Z903,(R (R Z1741 u66 66) u100 100),Z2562,Z3737⟩,⟨(R u7 Z1129 7),(R (R Z2059 u72 72) u100 100),Z2760,Z4042⟩⟩,⟨⟨⟨Z480,Z4147,Z480,Z480⟩,(R u96 Z1407 96),Z2306,(R (R u57 Z2929 57) u61 61)⟩,⟨(R u71 Z717 71),(R u96 Z1563 96),Z2416,Z3382⟩,⟨(R Z950 u67 67),Z1852,Z2615,Z3803⟩,⟨(R u96 Z1198 96),(R u121 Z2102 121),Z2790,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4085,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1258 121),(R Z2168 u122 122),Z2824⟩,⟨Z556,Z1460,Z2340,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z824 65),(R u96 Z1624 96),Z2472,Z3574⟩,⟨Z1034,(R u70 Z1938 70),Z2660,Z3880⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4115,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1312,(R Z2217 u123 123),Z2850⟩,⟨(R Z601 u5 5),Z1500,Z2368,Z3257⟩,⟨Z875,(R u65 Z1682 65),(R u57 Z2505 57),Z3710⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2739,Z4028⟩⟩,⟨⟨⟨Z454,Z4133,Z454,Z454⟩,(R Z1371 u123 123),Z2262,(R Z2906 u128 128)⟩,⟨(R u70 Z667 70),Z1525,Z2394,Z3331⟩,⟨Z916,(R (R Z1745 u66 66) u100 100),Z2570,Z3775⟩,⟨(R u71 Z1146 71),(R u57 Z2070 57),Z2768,Z4047⟩⟩,⟨⟨⟨Z493,Z4152,Z493,Z493⟩,(R u96 Z1412 96),Z2315,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z726 71),(R u96 Z1567 96),Z2421,Z3412⟩,⟨Z976,(R Z1875 u5 5),Z2620,Z3830⟩,⟨(R Z1212 u72 72),(R u121 Z2109 121),Z2794,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1226 57),Z2140,Z2802⟩,⟨⟨Z513,Z4158,Z513,Z513⟩,(R u124 (R u96 Z1419 96) 124),(R Z2326 u125 125),(R u57 Z2955 57)⟩,⟨Z735,Z1575,Z2429,Z3509⟩,⟨Z998,Z1889,Z2630,Z3840⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4103 u36 36) u100 100),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1274,Z2191,Z2837⟩,⟨Z569,(R Z1476 u125 125),Z2356,(R u64 Z3174 64)⟩,⟨(R u65 Z837 65),(R (R u96 Z1636 96) u128 128),(R Z2484 u128 128),Z3589⟩,⟨Z1043,(R u70 Z1947 70),(R u124 Z2688 124),Z4016⟩⟩,⟨⟨⟨Z424,Z4121,Z424,Z424⟩,(R Z1321 u122 122),Z2223,Z2857⟩,⟨Z616,(R u96 Z1511 96),Z2376,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z892 u66 66),Z1701,(R u121 Z2525 121),Z3718⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),(R Z2750 u125 125),Z4034⟩⟩,⟨⟨⟨Z466,Z4139,Z466,Z466⟩,Z1377,Z2287,(R u57 Z2914 57)⟩,⟨(R u70 Z676 70),Z1547,Z2409,Z3341⟩,⟨Z937,Z1784,Z2583,Z3783⟩,⟨(R u71 Z1155 71),(R u57 Z2080 57),Z2782,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4076,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u57 Z1235 57),Z2154,Z2807⟩,⟨⟨(R Z522 u67 67),Z4164,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1433,Z2330,(R u57 Z3012 57)⟩,⟨(R u96 Z777 96),Z1586,Z2433,Z3563⟩,⟨Z1004,(R Z1900 u69 69),(R Z2644 u123 123),Z3866⟩⟩,⟨⟨⟨Z391,(R (R Z4107 u36 36) u100 100),Z391,Z391⟩,Z1292,Z2197,Z2841⟩,⟨Z577,(R Z1480 u125 125),Z2360,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z849,(R u1 Z1647 1),Z2488,Z3610⟩,⟨(R Z1053 u69 69),Z1952,(R Z2721 u61 61),Z4021⟩⟩,⟨⟨⟨Z433,Z4125,Z433,Z433⟩,Z1344,Z2236,Z2888⟩,⟨Z625,Z1516,Z2380,(R u64 Z3278 64)⟩,⟨(R Z897 u66 66),Z1725,(R u121 Z2532 121),Z3724⟩,⟨(R u7 Z1122 7),Z2040,Z2754,Z4039⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4143,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u96 Z1402 96),(R Z2301 u61 61),(R u57 Z2922 57)⟩,⟨(R u7 Z701 7),(R Z1558 u32 32),Z2413,Z3375⟩,⟨(R Z947 u67 67),(R (R Z1795 u67 67) u100 100),(R Z2592 u122 122),Z3789⟩,⟨(R u96 Z1191 96),(R u121 Z2096 121),Z2786,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4082,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1252 121),(R Z2164 u122 122),Z2813⟩,⟨Z527,Z1455,Z2336,(R u124 Z3098 124)⟩,⟨Z792,(R u96 Z1618 96),Z2466,Z3569⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),Z2648,Z3875⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z4112 u36 36) u100 100),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1300,Z2205,Z2846⟩,⟨Z586,Z1488,Z2365,Z3211⟩,⟨Z860,(R u65 Z1676 65),(R u57 Z2499 57),Z3663⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z2730,Z4025⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4130,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1354,Z2256,Z2898⟩,⟨(R u6 Z650 6),(R u96 Z1520 96),Z2385,Z3320⟩,⟨Z905,(R (R Z1742 u66 66) u100 100),Z2563,Z3739⟩,⟨(R u71 Z1139 71),(R (R Z2060 u72 72) u100 100),Z2761,Z4043⟩⟩,⟨⟨⟨Z481,Z4148,Z481,Z481⟩,(R u124 (R u96 Z1408 96) 124),Z2307,(R u121 Z2942 121)⟩,⟨(R u71 Z720 71),(R u96 Z1564 96),Z2418,Z3384⟩,⟨Z951,Z1860,Z2616,Z3805⟩,⟨(R u96 Z1200 96),(R u121 Z2104 121),Z2791,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4086,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1260 121),(R Z2169 u122 122),Z2833⟩,⟨Z557,Z1465,Z2341,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u65 Z828 65),(R u96 Z1625 96),Z2474,Z3575⟩,⟨Z1035,(R u70 Z1940 70),(R u124 Z2675 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4116,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1317 u122 122),(R Z2219 u123 123),Z2853⟩,⟨Z609,(R Z1505 u32 32),Z2369,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z880,(R u65 Z1684 65),(R u121 Z2516 121),Z3712⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2742,Z4030⟩⟩,⟨⟨⟨Z457,Z4134,Z457,Z457⟩,(R Z1372 u123 123),(R u124 Z2265 124),(R Z2907 u128 128)⟩,⟨(R u70 Z668 70),Z1526,Z2395,Z3333⟩,⟨Z926,Z1746,Z2571,Z3776⟩,⟨(R u71 Z1148 71),(R u57 Z2072 57),Z2770,Z4048⟩⟩,⟨⟨⟨Z503,Z4153,Z503,Z503⟩,(R u124 (R u96 Z1414 96) 124),Z2317,(R u57 Z2951 57)⟩,⟨(R u71 Z727 71),(R u96 Z1569 96),Z2422,Z3433⟩,⟨Z981,Z1880,Z2621,Z3833⟩,⟨Z1216,Z2112,Z2796,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1229 57),Z2141,Z2804⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,(R u124 (R u96 Z1420 96) 124),(R Z2327 u125 125),(R u57 Z2956 57)⟩,⟨(R u96 Z768 96),Z1576,Z2430,Z3515⟩,⟨Z999,Z1890,Z2639,Z3841⟩⟩,⟨⟨⟨Z368,(R (R Z4104 u36 36) u100 100),Z368,Z368⟩,Z1275,Z2193,Z2838⟩,⟨Z571,(R Z1477 u125 125),Z2357,(R Z3183 u61 61)⟩,⟨Z840,(R (R u96 Z1637 96) u128 128),(R Z2485 u128 128),Z3591⟩,⟨Z1045,(R u70 Z1949 70),(R u124 Z2691 124),Z4017⟩⟩,⟨⟨⟨Z425,Z4122,Z425,Z425⟩,Z1322,Z2224,Z2858⟩,⟨Z618,Z1512,Z2377,(R u64 Z3266 64)⟩,⟨(R Z894 u66 66),Z1710,(R u121 Z2528 121),Z3719⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),(R Z2751 u125 125),(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4140,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1378,Z2289,(R u57 Z2917 57)⟩,⟨(R u70 Z677 70),Z1549,Z2410,Z3351⟩,⟨Z939,Z1786,(R Z2588 u122 122),Z3784⟩,⟨(R u71 Z1156 71),(R u57 Z2081 57),Z2783,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z4078 u36 36) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u121 Z1246 121),Z2156,Z2808⟩,⟨⟨(R Z524 u67 67),Z4167,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1439,Z2332,(R u57 Z3013 57)⟩,⟨(R u96 Z781 96),(R u96 Z1614 96),Z2435,Z3564⟩,⟨Z1013,(R Z1901 u69 69),(R Z2645 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4108 u36 36) u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1293,Z2200,Z2843⟩,⟨Z578,Z1481,Z2361,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z854,(R u1 Z1650 1),(R u57 Z2490 57),Z3613⟩,⟨(R u6 Z1063 6),Z1958,(R Z2722 u61 61),Z4022⟩⟩,⟨⟨⟨Z434,Z4126,Z434,Z434⟩,Z1345,(R u124 Z2252 124),Z2889⟩,⟨(R Z627 u69 69),Z1517,Z2381,Z3317⟩,⟨Z898,Z1727,Z2537,Z3733⟩,⟨(R u7 Z1126 7),Z2045,Z2755,Z4040⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4145,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u124 Z1405 124),(R Z2302 u61 61),(R u57 Z2926 57)⟩,⟨(R u7 Z703 7),(R u96 Z1561 96),Z2414,Z3376⟩,⟨(R Z948 u67 67),(R (R Z1796 u67 67) u100 100),(R Z2593 u122 122),Z3792⟩,⟨Z1193,(R u121 Z2098 121),Z2787,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4083,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1255 121),(R Z2166 u122 122),Z2817⟩,⟨Z529,Z1457,Z2337,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u1 Z798 1),(R u96 Z1619 96),Z2468,Z3570⟩,⟨Z1031,(R u6 Z1923 6),Z2651,Z3876⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4113,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1301,Z2207,Z2847⟩,⟨Z590,Z1490,Z2366,(R u64 Z3220 64)⟩,⟨Z863,(R u65 Z1679 65),(R u57 Z2502 57),Z3707⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2733,Z4026⟩⟩,⟨⟨⟨Z451,Z4131,Z451,Z451⟩,Z1365,(R u124 Z2259 124),Z2901⟩,⟨(R u70 Z661 70),(R u96 Z1522 96),Z2388,Z3321⟩,⟨Z907,(R (R Z1743 u66 66) u100 100),Z2565,Z3749⟩,⟨(R u71 Z1142 71),Z2064,Z2764,Z4044⟩⟩,⟨⟨⟨Z484,Z4149,Z484,Z484⟩,(R u124 Z1410 124),Z2309,(R u121 Z2943 121)⟩,⟨(R u71 Z721 71),(R u96 Z1565 96),Z2419,Z3386⟩,⟨Z973,Z1866,Z2618,Z3806⟩,⟨(R u96 Z1204 96),(R u121 Z2106 121),Z2792,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1261 121),Z2170,Z2834⟩,⟨Z560,Z1466,Z2342,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u65 Z830 65),(R u96 Z1630 96),Z2479,Z3577⟩,⟨Z1037,(R u70 Z1941 70),(R u124 Z2678 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4117,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1318 u122 122),(R Z2220 u123 123),Z2854⟩,⟨Z610,(R u96 Z1508 96),Z2371,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z882,(R u65 Z1685 65),(R u121 Z2519 121),Z3713⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z2745,Z4031⟩⟩,⟨⟨⟨Z459,Z4135,Z459,Z459⟩,(R Z1373 u123 123),(R u124 Z2268 124),(R Z2909 u128 128)⟩,⟨(R u70 Z670 70),Z1534,Z2398,Z3335⟩,⟨Z928,Z1760,Z2573,Z3778⟩,⟨(R u71 Z1150 71),(R u57 Z2074 57),Z2771,Z4049⟩⟩,⟨⟨⟨Z506,Z4154,Z506,Z506⟩,(R u124 Z1416 124),Z2320,(R u57 Z2952 57)⟩,⟨(R u71 Z729 71),(R u96 Z1570 96),Z2424,Z3446⟩,⟨Z984,Z1883,Z2623,Z3835⟩,⟨(R u57 Z1220 57),Z2117,Z2797,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4073,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1231 57),Z2142,Z2805⟩,⟨⟨Z519,Z4161,Z519,Z519⟩,(R u124 Z1421 124),(R Z2328 u125 125),(R u57 Z3010 57)⟩,⟨(R u96 Z771 96),Z1578,Z2431,Z3521⟩,⟨Z1002,Z1892,(R Z2641 u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4105 u36 36) u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1290,Z2194,Z2839⟩,⟨Z574,(R Z1478 u125 125),Z2358,Z3204⟩,⟨Z845,(R (R u96 Z1638 96) u128 128),(R Z2486 u128 128),Z3593⟩,⟨Z1048,(R u70 Z1950 70),(R Z2696 u100 100),Z4018⟩⟩,⟨⟨⟨Z428,Z4123,Z428,Z428⟩,Z1330,Z2227,Z2859⟩,⟨Z619,Z1513,Z2378,(R u64 Z3267 64)⟩,⟨(R Z895 u66 66),(R (R Z1716 u2 2) u36 36),(R u121 Z2529 121),Z3721⟩,⟨Z1105,(R u71 Z2004 71),(R Z2752 u125 125),Z4037⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4141,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1383,(R Z2297 u61 61),(R u57 Z2918 57)⟩,⟨(R u70 Z679 70),Z1550,Z2411,Z3372⟩,⟨Z942,Z1789,(R Z2589 u122 122),Z3786⟩,⟨Z1158,(R u57 Z2083 57),Z2784,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4079,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u121 Z1249 121),Z2158,Z2811⟩,⟨(R Z525 u67 67),(R Z1450 u61 61),Z2333,(R u57 Z3014 57)⟩,⟨(R u96 Z784 96),(R u96 Z1615 96),Z2462,Z3566⟩,⟨Z1019,(R Z1903 u69 69),(R Z2646 u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4109 u36 36) u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1294,Z2201,Z2844⟩,⟨Z579,Z1486,Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨Z856,(R u65 Z1670 65),(R u57 Z2493 57),Z3620⟩,⟨(R u6 Z1071 6),(R u7 Z1976 7),Z2727,Z4023⟩⟩,⟨⟨⟨Z437,Z4127,Z437,Z437⟩,Z1346,Z2253,Z2891⟩,⟨(R Z628 u69 69),(R u96 Z1518 96),Z2382,Z3318⟩,⟨Z902,Z1736,Z2541,Z3735⟩,⟨(R u7 Z1127 7),Z2051,Z2758,Z4041⟩⟩,⟨⟨⟨Z474,Z4146,Z474,Z474⟩,(R u96 Z1406 96),Z2304,(R u57 Z2928 57)⟩,⟨(R u71 Z714 71),(R u96 Z1562 96),Z2415,Z3380⟩,⟨(R Z949 u67 67),(R (R Z1797 u67 67) u100 100),Z2594,Z3801⟩,⟨(R u96 Z1194 96),(R u121 Z2100 121),Z2788,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4084,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1257 121),(R Z2167 u122 122),Z2823⟩,⟨Z551,Z1459,Z2339,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z821 65),(R u96 Z1621 96),Z2470,Z3572⟩,⟨Z1032,(R u70 Z1935 70),Z2654,Z3877⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4114,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1306,Z2214,Z2849⟩,⟨Z599,Z1499,Z2367,(R Z3237 u61 61)⟩,⟨(R Z868 u2 2),(R u65 Z1681 65),(R u57 Z2503 57),Z3708⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2736,Z4027⟩⟩,⟨⟨⟨Z453,Z4132,Z453,Z453⟩,(R Z1370 u123 123),(R u124 Z2261 124),Z2904⟩,⟨(R u70 Z664 70),(R u96 Z1523 96),Z2389,Z3327⟩,⟨Z913,(R Z1744 u66 66),Z2568,Z3763⟩,⟨(R u71 Z1144 71),(R u57 Z2067 57),Z2767,Z4046⟩⟩,⟨⟨⟨Z490,Z4151,Z490,Z490⟩,(R u124 Z1411 124),Z2313,(R u121 Z2944 121)⟩,⟨(R u71 Z723 71),(R u96 Z1566 96),Z2420,Z3410⟩,⟨Z975,Z1869,Z2619,Z3823⟩,⟨(R u96 Z1207 96),(R u121 Z2107 121),Z2793,(R (R Z4065 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4089,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1263,Z2185,Z2835⟩,⟨Z563,Z1468,Z2346,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u65 Z832 65),(R u96 Z1634 96),(R Z2482 u128 128),Z3578⟩,⟨Z1039,(R u70 Z1944 70),(R u124 Z2682 124),Z3883⟩⟩,⟨⟨⟨Z417,Z4118,Z417,Z417⟩,(R Z1319 u122 122),(R Z2221 u123 123),Z2855⟩,⟨Z612,(R u96 Z1509 96),Z2372,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z884,Z1687,(R u121 Z2522 121),Z3715⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),(R Z2747 u125 125),Z4032⟩⟩,⟨⟨⟨Z460,Z4136,Z460,Z460⟩,(R Z1374 u123 123),(R Z2271 u100 100),(R Z2910 u128 128)⟩,⟨(R u70 Z673 70),Z1545,Z2399,Z3337⟩,⟨Z929,Z1763,Z2579,Z3780⟩,⟨(R u71 Z1152 71),(R u57 Z2076 57),Z2780,(R (R Z4051 u36 36) u100 100)⟩⟩,⟨⟨⟨Z507,Z4156,Z507,Z507⟩,(R u124 Z1417 124),(R Z2323 u125 125),(R u57 Z2953 57)⟩,⟨(R u71 Z730 71),Z1571,Z2425,Z3488⟩,⟨Z990,Z1884,Z2624,Z3837⟩,⟨(R u57 Z1223 57),Z2126,Z2800,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825498 ok1825498)
