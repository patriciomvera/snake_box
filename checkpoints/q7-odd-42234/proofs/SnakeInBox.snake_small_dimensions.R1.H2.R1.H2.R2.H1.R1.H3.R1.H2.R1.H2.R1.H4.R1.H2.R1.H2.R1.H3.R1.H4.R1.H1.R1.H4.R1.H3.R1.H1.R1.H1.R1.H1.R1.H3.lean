import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s391979 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1720444884832075838) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 1105984) (lf 128104447402149) (lf 128104447402149)) (lf 1695823) (lf 15772475619)) (node (node (lf 12013707411) (lf 3375385) (lf 12013707411) (lf 12013707411)) (lf 1387139475112755220) (lf 119311307530437) (lf 62129454243913)) (node (node (lf 119307817394327) (lf 3260741) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956063) (lf 123709622509721) (lf 59930565189677)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 56629748359235) (lf 52232909938719) (lf 141303419314385))) (node (node (node (lf 565253) (lf 141304358904033) (lf 565253) (lf 565253)) (node (lf 7315234853) (lf 13422960712) (lf 7315234853) (lf 7315234853)) (lf 16040714439) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (lf 105015642742935) (lf 47834326425623) (lf 136904835916005)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (lf 11806208975238511067168) (lf 9150593986187843240088) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 127008023044291) (lf 140202699612319) (lf 2007219))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 1080987069898670224) (lf 9003074083391570215076)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 999917878962176198) (lf 136905372803241)) (node (node (lf 10805829783) (lf 3391835) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 122610245066907) (lf 140203907735759)) (node (node (lf 56628003266595) (lf 3408255) (lf 56628003266595) (lf 56628003266595)) (lf 99135164195684672269221896) (lf 12986944728738332016672) (lf 1693419987324829752))) (node (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 14430134419) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (lf 136351858360472) (lf 53332287332425) (lf 131407546245323)) (node (node (lf 53330676293661) (lf 3424613) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 123709890978005) (lf 62129856716849)) (node (node (lf 8486322021408760414342) (lf 14228168788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12175328513094859710530) (lf 9445746397716005126304) (lf 17248985325)))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 14630838362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5302214727) (lf 15772442787)) (node (node (lf 14161207443) (lf 3490073) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947558) (lf 117112149942421) (lf 57731273269289)) (node (node (lf 7969714099905612644488) (lf 3227975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11732696719070564040734) (lf 123709622493385) (lf 13429720636300764741676)) (node (node (lf 12013854883) (lf 3441009) (lf 12013854883) (lf 12013854883)) (lf 47834057990211) (lf 105784551419033653416149022) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 141303956250849) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 15033573472) (lf 7449485359) (lf 7449485359)) (lf 62127843434569) (lf 128108474425509)) (node (node (lf 83572884127876) (lf 3211559) (lf 83572884127876) (lf 83572884127876)) (lf 855784546461073558) (lf 12617969311018801217558) (lf 132506789404873)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (lf 11806208975238511067168) (lf 1794139) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 3473785) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486466157489704943750) (lf 9371954918371161129118) (lf 134155586912434))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62126769446959) (lf 131954818023496) (lf 62126769446959) (lf 62126769446959)) (lf 5704933443) (lf 61029808136231)) (node (node (lf 100615582834835) (lf 3277107) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119897) (lf 999917328870719638) (lf 9150666052579048063144)) (node (node (lf 12819095707) (lf 3277151) (lf 12819095707) (lf 12819095707)) (lf 13624729795) (lf 990912328639266970) (lf 131407411994799)) (node (node (lf 88859811084653856798556166) (lf 3539327) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119310502125765) (lf 141302345490653) (lf 141303956185305))) (node (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 11289650596080848748562) (lf 131956831289446) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 1744981) (lf 1071984270166999238)) (node (node (lf 48930482233367) (lf 3309887) (lf 48930482233367) (lf 48930482233367)) (lf 1466539) (lf 48933972287513) (lf 131407411962027)) (node (node (lf 123705863954585) (lf 3359079) (lf 123705863954585) (lf 123705863954585)) (lf 97926090784102505085681668) (lf 123160135155924) (lf 111225344864161882050265136)) (node (node (lf 22542605918217) (lf 15301910628) (lf 22542605918217) (lf 22542605918217)) (lf 129207314768067) (lf 6913040483) (lf 2105581)))) (node (node (node (node (lf 1335443) (lf 140754602934462) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 15704580202) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7449862223) (lf 59930162520133)) (node (node (lf 1220629) (lf 3359007) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 9003002018649834406084) (lf 66527500738633)) (node (node (lf 1269787) (lf 3408201) (lf 1269787) (lf 1269787)) (lf 17114325167) (lf 119311307448473) (lf 16175177957)) (node (node (lf 8338730055520019054755) (lf 3539313) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98530627489893313900199942) (lf 123710025195727) (lf 1007699))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 16107315312) (lf 7449468967) (lf 7449468967)) (lf 62128917192781) (lf 130307766132901)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 119311441748167) (lf 128108608430249)) (node (node (lf 4228128799) (lf 3539285) (lf 4228128799) (lf 4228128799)) (lf 5033730115) (lf 104576584825608357357961242) (lf 69826438324271)) (node (node (lf 125355601207428) (lf 3187075) (lf 125355601207428) (lf 125355601207428)) (lf 40136939708425) (lf 53332690051153) (lf 2007269))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 119861129461846) (lf 62126769446953) (lf 62126769446953)) (lf 5839151123) (lf 13208337187768711561254)) (node (node (lf 118209782161559) (lf 3473717) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 66526426882133) (lf 1925227)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (lf 15235375299) (lf 53332555817037) (lf 140203773452463)) (node (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 7969930299079227113608) (lf 123710025113761) (lf 1153058410180968664))) (node (node (node (lf 1543675923) (lf 3490067) (lf 1543675923) (lf 1543675923)) (lf 1466531) (lf 48933972254741) (lf 1071984270166769830)) (node (node (lf 84628054144109948558278664) (lf 3440961) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819259547) (lf 66526963769369) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 3506535) (lf 1335331) (lf 1335331)) (lf 125907571876035) (lf 53332690034719) (lf 132507192107241)) (node (node (lf 57727112224777) (lf 16644087928) (lf 57727112224777) (lf 57727112224777)) (lf 7315497035) (lf 7181492323) (lf 2007261)))) (node (node (node (node (lf 1089541) (lf 17249067249) (lf 1089541) (lf 1089541)) (node (lf 15771984035) (lf 11275477032) (lf 15771984035) (lf 15771984035)) (lf 13893198023) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091751) (lf 9003002017000365523092) (lf 66528037642281)) (node (node (lf 14698143899) (lf 3162443) (lf 14698143899) (lf 14698143899)) (lf 1144019320927797406) (lf 136904298930329) (lf 69826572574827)) (node (node (lf 29140078338083) (lf 3473779) (lf 29140078338083) (lf 29140078338083)) (lf 127007083520195) (lf 140202833862815) (lf 679987))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 11274813480) (lf 11745452199) (lf 11745452199)) (lf 132506252353743) (lf 9003074085041039229124)) (node (node (lf 47832447000599) (lf 3522857) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 119311441649815) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3473751) (lf 6375596055) (lf 6375596055)) (lf 5570617411) (lf 122610379350171) (lf 110621361574202983892762670)) (node (node (lf 56627600613411) (lf 3342715) (lf 56627600613411) (lf 56627600613411)) (lf 44535120437257) (lf 12986944728738600517712) (lf 206716307046488))) (node (node (node (lf 1695919) (lf 3178765) (lf 1695919) (lf 1695919)) (node (lf 97318457376912) (lf 123159932829786) (lf 97318457376912) (lf 97318457376912)) (lf 14295916739) (lf 128108608643271)) (node (node (lf 7895918115861830975622) (lf 3408183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 53332287348761) (lf 109412288176133265261609002)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (lf 55530236715075) (lf 53332555767885) (lf 9372022478413690945710)) (node (node (lf 127005875298467) (lf 1089588) (lf 127005875298467) (lf 127005875298467)) (lf 8560262142083443753096) (lf 141302345441489) (lf 8523833451))) (node (node (node (lf 5570224147) (lf 3277077) (lf 5570224147) (lf 5570224147)) (lf 1387139475112869924) (lf 12544182333624451366932) (lf 66527500755045)) (node (node (lf 84628054252200188107194376) (lf 3547567) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356211759) (lf 136903762043093) (lf 62129722712165)) (node (node (lf 3422871587) (lf 3178861) (lf 3422871587) (lf 3422871587)) (lf 1026930679425286276) (lf 69825498701903) (lf 132507192074449)) (node (node (lf 89464347826474012186542088) (lf 10201653272) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6241755205) (lf 15504023779) (lf 69827243663423))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1720444884831944766) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160359) (lf 13422878792) (lf 128105521160359) (lf 128105521160359)) (lf 5436465223) (lf 15504007363)) (node (node (lf 14161191059) (lf 3408153) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 119311307530389) (lf 62129454243881)) (node (node (lf 119309428007063) (lf 3342661) (lf 119309428007063) (lf 119309428007063)) (lf 69823216672815) (lf 136903762043081) (lf 62129722662989)) (node (node (lf 12013838499) (lf 3342703) (lf 12013838499) (lf 12013838499)) (lf 47834058006599) (lf 69825364451407) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 17249018097) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 16040845519) (lf 13134568226422339960868)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855785096552530086) (lf 52232641372183) (lf 128108608659657)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (lf 1441187619047669808) (lf 9150562459341049888920) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 127008023109831) (lf 140202699579599) (lf 1859795))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 1450033) (lf 524340) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 9003074085041038983332)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023605) (lf 999917878962176150) (lf 132506789159081)) (node (node (lf 12819112095) (lf 3244381) (lf 12819112095) (lf 12819112095)) (lf 13624713411) (lf 120410684874907) (lf 140203907735727)) (node (node (lf 56628540137507) (lf 3441023) (lf 56628540137507) (lf 56628540137507)) (lf 99135754527523827993837576) (lf 12986944727638820388896) (lf 1693419987324829752))) (node (node (node (lf 401425) (lf 3326221) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 14698569923) (lf 131407143526599)) (node (node (lf 13745439023113) (lf 3162431) (lf 13745439023113) (lf 13745439023113)) (lf 1564851) (lf 66526963769429) (lf 131407546245291)) (node (node (lf 53330676293657) (lf 3457381) (lf 53330676293657) (lf 53330676293657)) (lf 55530505183301) (lf 15101305051) (lf 62129722499121)) (node (node (lf 8486322024707295297670) (lf 14362386518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12175328519692063703115) (lf 9445746397715736690848) (lf 17248985309)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 15033491552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7449731147) (lf 8634112179769926238370)) (node (node (lf 12013756563) (lf 3522841) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947542) (lf 134705007239381) (lf 66528037642341)) (node (node (lf 7969822186296669536392) (lf 3260743) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292335) (lf 136904298930389) (lf 132507057873125)) (node (node (lf 15235080355) (lf 3457393) (lf 15235080355) (lf 15235080355)) (lf 56630151012419) (lf 105785658228184424395685918) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 1157564758855909600) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 15302008932) (lf 3154468903) (lf 3154468903)) (lf 62128917192783) (lf 130307497681093)) (node (node (lf 116558232961156) (lf 3227943) (lf 116558232961156) (lf 116558232961156)) (lf 1515577) (lf 12617996333166656798742) (lf 132506789404841)) (node (node (lf 1302559) (lf 3424597) (lf 1302559) (lf 1302559)) (lf 1441187618644951072) (lf 67626341212251) (lf 61030076833871)) (node (node (lf 125905424130211) (lf 3506553) (lf 125905424130211) (lf 125905424130211)) (lf 1646665) (lf 9371954918370892693662) (lf 2040053))) (node (node (node (lf 1179780) (lf 3547567) (lf 1179780) (lf 1179780)) (node (lf 35737416605737) (lf 117661971955796) (lf 35737416605737) (lf 35737416605737)) (lf 5704933395) (lf 13208364209916567371846)) (node (node (lf 118207768879251) (lf 3375413) (lf 118207768879251) (lf 118207768879251)) (lf 35737953443865) (lf 1777753) (lf 8855486620552901755048)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 14161600707) (lf 999919527894007962) (lf 140203773485263)) (node (node (lf 88859811120685952419553286) (lf 1089543) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 128106595147973) (lf 123710025212065) (lf 141303956185273))) (node (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 1499315) (lf 136354877866086) (lf 1499315) (lf 1499315)) (lf 51132995624981) (lf 1071984270166999206)) (node (node (lf 48929945329673) (lf 3350935) (lf 48929945329673) (lf 48929945329673)) (lf 1466523) (lf 66526426865689) (lf 129207851638955)) (node (node (lf 88521290481808) (lf 3408231) (lf 88521290481808) (lf 88521290481808)) (lf 97926681079912863791333380) (lf 1826911) (lf 13577312605488510795824)) (node (node (lf 26940786663433) (lf 15436128358) (lf 26940786663433) (lf 26940786663433)) (lf 119860593516738) (lf 7181475939) (lf 2105565)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 25841543503907) (lf 16107233392) (lf 25841543503907) (lf 25841543503907)) (lf 14027448519) (lf 59930162520101)) (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091763) (lf 8117540287063797563540) (lf 66527500738601)) (node (node (lf 17044376608787) (lf 3424585) (lf 17044376608787) (lf 17044376608787)) (lf 17114325151) (lf 136903762026649) (lf 131957302051044)) (node (node (lf 1351717) (lf 3359091) (lf 1351717) (lf 1351717)) (lf 98531217785703672605851654) (lf 140202833862875) (lf 1007667))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 62128917192777) (lf 134705812644037)) (node (node (lf 47830433718291) (lf 3424553) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 119311441748119) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3359063) (lf 6375612447) (lf 6375612447)) (lf 5570601027) (lf 104576584825607806998102042) (lf 69826438291535)) (node (node (lf 1368103) (lf 3195259) (lf 1368103) (lf 1368103)) (lf 57729796874311) (lf 53332690051105) (lf 2007253))) (node (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 123159664394326) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6107586579) (lf 13208364209916567142438)) (node (node (lf 118209782145171) (lf 3506485) (lf 118209782145171) (lf 118209782145171)) (lf 101717107875993) (lf 48934106603545) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8338874188302428700867) (lf 53332555816989) (lf 8855513644349823500462)) (node (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 8560226109437932765320) (lf 141302345490593) (lf 1153058410180968632))) (node (node (node (lf 3422724115) (lf 3522835) (lf 3422724115) (lf 3422724115)) (lf 1466515) (lf 51132995510293) (lf 1071983720075411622)) (node (node (lf 84628054252200188107210772) (lf 3473729) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12013887643) (lf 66526426767385) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 3539303) (lf 2617548835) (lf 2617548835)) (lf 125908377182403) (lf 53332690001999) (lf 132507192107217)) (node (node (lf 31339370061833) (lf 17046741118) (lf 31339370061833) (lf 31339370061833)) (lf 5436448837) (lf 6913024067) (lf 1941725)))) (node (node (node (node (lf 73733) (lf 17249067233) (lf 73733) (lf 73733)) (node (lf 128654538793122) (lf 1187892) (lf 128654538793122) (lf 128654538793122)) (lf 14966972619) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3293473) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091735) (lf 9003002018649834291348) (lf 62129453998121)) (node (node (lf 14698111123) (lf 3195211) (lf 14698111123) (lf 14698111123)) (lf 35738356228129) (lf 136903761928345) (lf 62129856929871)) (node (node (lf 55528357404707) (lf 3506547) (lf 55528357404707) (lf 55528357404707)) (lf 118211393167559) (lf 122610245099727) (lf 1666398938913718322))) (node (node (node (lf 79790579942186610048679940) (lf 3293443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 132506252353737) (lf 9003074085041039229092)) (node (node (lf 30238650327059) (lf 3162411) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136297) (lf 122609976631447) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3490135) (lf 6375858207) (lf 6375858207)) (lf 6644359235) (lf 121510733439179) (lf 132507192090855)) (node (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 57729259970569) (lf 106389051217826615441096736) (lf 206716307046456))) (node (node (node (lf 927837191354318982) (lf 3195149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 131953275027600) (lf 139652607492186) (lf 131953275027600) (lf 131953275027600)) (lf 14295916691) (lf 128108608643239)) (node (node (lf 7896026205551489900678) (lf 3424567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717040758936) (lf 66526426882121) (lf 109412288167125515646877738)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (lf 46734412128323) (lf 53332555767837) (lf 1974385)) (node (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 1663051) (lf 9445746397716005191888) (lf 8523833435))) (node (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387139475112869908) (lf 12544200348022960848916) (lf 57731273498697)) (node (node (lf 101715094462613) (lf 3490115) (lf 101715094462613) (lf 101715094462613)) (lf 35738356211743) (lf 119311441764505) (lf 62129722712141)) (node (node (lf 6644097059) (lf 3195245) (lf 6644097059) (lf 6644097059)) (lf 1026937276495052932) (lf 69825498701855) (lf 141303419363505)) (node (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7315497029) (lf 15772459235) (lf 69827243532351))))) (node (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 14228185172) (lf 128105521160357) (lf 128105521160357)) (lf 6376005711) (lf 15504007331)) (node (node (lf 10403111059) (lf 3424537) (lf 10403111059) (lf 10403111059)) (lf 34638307680279) (lf 121510330785989) (lf 66527500755017)) (node (node (lf 119309428007061) (lf 3162439) (lf 119309428007061) (lf 119309428007061)) (lf 69823216672799) (lf 119311441666201) (lf 62129722662957)) (node (node (lf 15235063971) (lf 3375473) (lf 15235063971) (lf 15235063971)) (lf 56630151028807) (lf 69825364418639) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 17249018081) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 14362484822) (lf 3288719399) (lf 3288719399)) (lf 1712209) (lf 130307766132963)) (node (node (lf 83418980732527781374738436) (lf 3309861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552530070) (lf 12617996333166656897094) (lf 128108608659625)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (lf 1441187619047669792) (lf 9150593986187843141784) (lf 69826572574799)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 7896134315035445444742) (lf 140202699579551) (lf 1859763))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (lf 5839167571) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638497305) (lf 972895731106496662) (lf 136904835670185)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 14161584323) (lf 999920078253867210) (lf 140203773485287)) (node (node (lf 56628540203047) (lf 3473791) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877768) (lf 123710025212121) (lf 136905641238745))) (node (node (node (lf 663569) (lf 3162383) (lf 663569) (lf 663569)) (node (lf 3691405347) (lf 136354743648356) (lf 3691405347) (lf 3691405347)) (lf 14698569875) (lf 131407143526567)) (node (node (lf 31337759301653) (lf 3244351) (lf 31337759301653) (lf 31337759301653)) (lf 1564843) (lf 53332287332377) (lf 130307900334283)) (node (node (lf 87045020344130017658339344) (lf 3506533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042054213) (lf 14832853205) (lf 13577312605488510992464)) (node (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 12175328519692063694914) (lf 9445746396616225063072) (lf 2105589)))) (node (node (node (node (lf 1335431) (lf 140754603065566) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 15301927012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6375989319) (lf 1876069)) (node (node (lf 14161240211) (lf 3195163) (lf 14161240211) (lf 14161240211)) (lf 11437233557518980268054) (lf 121510599237781) (lf 62129454227529)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819292319) (lf 123709622493337) (lf 16175177963)) (node (node (lf 12013887651) (lf 3482023) (lf 12013887651) (lf 12013887651)) (lf 56630687883331) (lf 105785658223678075989245982) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 15436226662) (lf 7449468971) (lf 7449468971)) (lf 53331750395977) (lf 125909316706469)) (node (node (lf 116558434312324) (lf 3309863) (lf 116558434312324) (lf 116558434312324)) (lf 35737953558581) (lf 12617996332616565440534) (lf 136904835915977)) (node (node (lf 2214846491) (lf 3473749) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 104576584825608357357961290) (lf 61030076833839)) (node (node (lf 92370051022980) (lf 3539321) (lf 92370051022980) (lf 92370051022980)) (lf 44535120453701) (lf 9371950412022486253726) (lf 16712114405))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 6107619411) (lf 13208364209916567371814)) (node (node (lf 100615985504407) (lf 3391797) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 53332287348821) (lf 9150666052579047833768)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (lf 15235342531) (lf 1810525) (lf 140203773485231)) (node (node (lf 88859811120685952352403462) (lf 1106053) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 128107668906183) (lf 141302345490649) (lf 141303956054201))) (node (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (lf 46734814781461) (lf 8781695141208057757862)) (node (node (lf 31338296188937) (lf 3375425) (lf 31338296188937) (lf 31338296188937)) (lf 1400987) (lf 66526963769417) (lf 1071986469458690250)) (node (node (lf 123156108132496) (lf 3424615) (lf 123156108132496) (lf 123156108132496)) (lf 97926681115943859833552900) (lf 53332690034775) (lf 13577312605488242360368)) (node (node (lf 57727649128487) (lf 15704563818) (lf 57727649128487) (lf 57727649128487)) (lf 128656686538946) (lf 6778806339) (lf 16443613405)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 1342097980676988962) (lf 16644104312) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14966989007) (lf 55531981545509)) (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (lf 101717107957927) (lf 9003002018649834406036) (lf 57731139051561)) (node (node (lf 1270031589472165906) (lf 3457353) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 140200551833775) (lf 136904298930377) (lf 1957999)) (node (node (lf 29139809902627) (lf 3391859) (lf 29139809902627) (lf 29139809902627)) (lf 98531217821735768159698950) (lf 140202833862871) (lf 811091))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 17046839422) (lf 11879702695) (lf 11879702695)) (lf 101553310987325458780586000) (lf 134706081079493)) (node (node (lf 30238650343447) (lf 3457321) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 122610110881991) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3408215) (lf 2080595991) (lf 2080595991)) (lf 6644342851) (lf 122610379350227) (lf 69826438291503)) (node (node (lf 25841275035683) (lf 3219847) (lf 25841275035683) (lf 25841275035683)) (lf 48933166964745) (lf 53332689952801) (lf 16443547861))) (node (node (node (lf 1433759) (lf 3260681) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 136353804124246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14430150867) (lf 13208364209366475784230)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 53332287348809) (lf 61030076801099)) (node (node (lf 1318945) (lf 3473761) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 51133398294605) (lf 9372026984762365821102)) (node (node (lf 127005338443943) (lf 10201636888) (lf 127005338443943) (lf 127005338443943)) (lf 8560262138234951729288) (lf 141302345474265) (lf 1153058410180837560))) (node (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 12544200349672429731908) (lf 1908841)) (node (node (lf 84628054252196339615170568) (lf 3506497) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465551409306) (lf 123709622509781) (lf 1071985919098699946)) (node (node (lf 3422855203) (lf 3359083) (lf 3422855203) (lf 3422855203)) (lf 125908377215173) (lf 69825498701911) (lf 132507192107185)) (node (node (lf 57727649128457) (lf 1187847) (lf 57727649128457) (lf 57727649128457)) (lf 6241787981) (lf 6913024035) (lf 140753864851676)))) (node (node (node (node (lf 172037) (lf 141304358969585) (lf 172037) (lf 172037)) (node (lf 3288703013) (lf 12215001142) (lf 3288703013) (lf 3288703013)) (lf 16040714443) (lf 13134568226422340206628)) (node (node (lf 46731190542357) (lf 3391779) (lf 46731190542357) (lf 46731190542357)) (lf 105015642841239) (lf 1761367) (lf 66527500509225)) (node (node (lf 119857371898002) (lf 3244363) (lf 119857371898002) (lf 119857371898002)) (lf 35738356162593) (lf 9150593986187843240136) (lf 62129856929839)) (node (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 127007486189767) (lf 140202699612375) (lf 2007267))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 1008921229322158224) (lf 8707908163813707907236)) (node (node (lf 47830836371475) (lf 3195179) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136281) (lf 118211661586583) (lf 128108474212521)) (node (node (lf 86441664369572614550798358) (lf 3539287) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6644392003) (lf 121510733439131) (lf 140203907735787)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 48933703852041) (lf 12986944728738600517664) (lf 206716306915384))) (node (node (node (lf 1187857) (lf 3244301) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 131407277777095)) (node (node (lf 7896026205551422750854) (lf 3473719) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136351858475176) (lf 48934106505241) (lf 109412288176132714901618730)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (lf 55530505150531) (lf 12839366271999406669852) (lf 62129856946257)) (node (node (lf 6715398561535624495238) (lf 1089600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 58829979623499) (lf 8302034753247350751392) (lf 8255266907))) (node (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (lf 11363446580124630417428) (lf 12544200349672429617172) (lf 57731273498665)) (node (node (lf 119307280507029) (lf 3178821) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956087) (lf 123709622509769) (lf 62129722712109)) (node (node (lf 87650737709102135901454371) (lf 3342701) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 52232909938767) (lf 132507191877809)) (node (node (lf 89464347826477860678565896) (lf 1105972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7315628109) (lf 15369789635) (lf 69826438225983))))) (node (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 1335429) (lf 1335429)) (node (lf 128105521225897) (lf 14362402902) (lf 128105521225897) (lf 128105521225897)) (lf 7449747535) (lf 15772442819)) (node (node (lf 12013723795) (lf 3473689) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 121510330785941) (lf 66527500754985)) (node (node (lf 6789122479188201341064) (lf 3211591) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11732696719620923834398) (lf 136903762043033) (lf 13429734148749316948012)) (node (node (lf 11476983971) (lf 3408241) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 69825364418591) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 17248952545) (lf 1351813) (lf 1351813)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 53331750412361) (lf 128108474425541)) (node (node (lf 117108257235091) (lf 3162407) (lf 117108257235091) (lf 117108257235091)) (lf 828762948696850582) (lf 12617996333166656897046) (lf 136905372803303)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (lf 1441187619047604256) (lf 9150593986187708924056) (lf 69826572574767)) (node (node (lf 88253503491431971867082756) (lf 3449251) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8486430125394151096454) (lf 8265145767599913156766) (lf 1728691))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 62125695688745) (lf 125357748158536) (lf 62125695688745) (lf 62125695688745)) (lf 6107603027) (lf 61029808365607)) (node (node (lf 84023517546408279781031942) (lf 3326257) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279119913) (lf 999917878962077846) (lf 9150666052579048063176)) (node (node (lf 10671579287) (lf 3211615) (lf 10671579287) (lf 10671579287)) (lf 15235326147) (lf 999920078253867162) (lf 131407411994831)) (node (node (lf 88858040197222780681601030) (lf 3506559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 99135754527527676485861384) (lf 123710025212113) (lf 136905641107641))) (node (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 3691405331) (lf 128658296356966) (lf 3691405331) (lf 3691405331)) (lf 8043744303020015894674) (lf 127008828350631)) (node (node (lf 18143619768329) (lf 3277119) (lf 18143619768329) (lf 18143619768329)) (lf 1564827) (lf 66526426865737) (lf 131407411962059)) (node (node (lf 87046200935750735069642768) (lf 3539301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042086981) (lf 15101305045) (lf 13577312605488510992432)) (node (node (lf 26940786663461) (lf 15033475168) (lf 26940786663461) (lf 26940786663461)) (lf 129207314800843) (lf 1859683) (lf 17248919773)))) (node (node (node (node (lf 1597575) (lf 140754603065534) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 15436144742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7449731143) (lf 57731139264549)) (node (node (lf 7748434236364146507923) (lf 3244315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835849238) (lf 121510330671253) (lf 62129454227497)) (node (node (lf 7969822190145161560200) (lf 3375433) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114325175) (lf 136903762026697) (lf 15906726117)) (node (node (lf 15235113123) (lf 3506545) (lf 15235113123) (lf 15235113123)) (lf 56630687948871) (lf 123710025195735) (lf 1007715))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 62127843418185) (lf 130307766132933)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 122610110882003) (lf 136904835915945)) (node (node (lf 2214846487) (lf 3490133) (lf 2214846487) (lf 2214846487)) (lf 4765294659) (lf 104575551798932480008470554) (lf 69826438324303)) (node (node (lf 125355399856260) (lf 3162491) (lf 125355399856260) (lf 125355399856260)) (lf 57729259987013) (lf 1843297) (lf 16712114389))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (lf 5839151171) (lf 108202919607636519910162470)) (node (node (lf 118208171548823) (lf 3424565) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 48934106603593) (lf 9150666052578913616040)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (lf 14161633475) (lf 53332555817045) (lf 140203773452495)) (node (node (lf 100616656707747) (lf 1187845) (lf 100616656707747) (lf 100616656707747)) (lf 128107668906181) (lf 123710025179297) (lf 136904835801273))) (node (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 51133264076821) (lf 1044962122311188646)) (node (node (lf 48930482233353) (lf 3408193) (lf 48930482233353) (lf 48930482233353)) (lf 12819259563) (lf 53332287234073) (lf 1071986469458690218)) (node (node (lf 123156108083344) (lf 3457383) (lf 123156108083344) (lf 123156108083344)) (lf 117111478853827) (lf 69825498701915) (lf 13577312604388730732592)) (node (node (lf 26940786647049) (lf 16107217008) (lf 26940786647049) (lf 26940786647049)) (lf 5167996997) (lf 6778806307) (lf 2007277)))) (node (node (node (node (lf 873787397950718084) (lf 17249067257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15772016811) (lf 10201735192) (lf 15772016811) (lf 15772016811)) (lf 16040730831) (lf 57731139018789)) (node (node (lf 46731190509587) (lf 3244321) (lf 46731190509587) (lf 46731190509587)) (lf 101717107957911) (lf 9002984002601856041108) (lf 66528037642313)) (node (node (lf 1270064574955225115) (lf 3490121) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 140200551833759) (lf 123709622395033) (lf 62129856929895)) (node (node (lf 55528088969251) (lf 3424627) (lf 55528088969251) (lf 55528088969251)) (lf 118210990497987) (lf 140202833862863) (lf 811059))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 11274715176) (lf 12819243183) (lf 12819243183)) (lf 101553901283135817486237712) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3506473) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 122610110881943) (lf 132506789388457)) (node (node (lf 4228112407) (lf 3424599) (lf 4228112407) (lf 4228112407)) (lf 5033746499) (lf 122610379350219) (lf 110620845065368920025317422)) (node (node (lf 30239321546787) (lf 3309947) (lf 30239321546787) (lf 30239321546787)) (lf 57729796874309) (lf 53332555735073) (lf 2039929))) (node (node (node (lf 1695903) (lf 3326217) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 139652339056726) (lf 132503030849705) (lf 132503030849705)) (lf 14698586323) (lf 131407277777123)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297241) (lf 66526963769431) (lf 109412288176133265261609034)) (node (node (lf 35736342749209) (lf 3490145) (lf 35736342749209) (lf 35736342749209)) (lf 46734143692867) (lf 51133398294557) (lf 9372026984762097385646)) (node (node (lf 127005875314855) (lf 11275378728) (lf 127005875314855) (lf 127005875314855)) (lf 8560262142083443769480) (lf 141302345474209) (lf 1121530463204868280))) (node (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (lf 31339638464533) (lf 12544200349672429731860) (lf 62129454243941)) (node (node (lf 84628054252200188107210760) (lf 3522881) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1564735) (lf 119311441764553) (lf 1941613)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 954873085387358340) (lf 53332690001951) (lf 141303419363561)) (node (node (lf 89464347826477860678582308) (lf 1187975) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7315529805) (lf 7181459491) (lf 2089087)))) (node (node (node (node (lf 303109) (lf 141304358969569) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 1187904) (lf 7315267629) (lf 7315267629)) (lf 14966972615) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (lf 100617327796375) (lf 52232641470535) (lf 132506789404901)) (node (node (lf 2214830107) (lf 3457357) (lf 2214830107) (lf 2214830107)) (lf 35737953509409) (lf 8265118743802991411352) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 127008023060679) (lf 140202699612367) (lf 2007251))) (node (node (node (lf 79791760605864921497911300) (lf 3326211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 125355600674856) (lf 16040452263) (lf 16040452263)) (lf 1080978823360086160) (lf 9003056068993060733092)) (node (node (lf 47832446984211) (lf 3244331) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542185) (lf 122609976533143) (lf 136905372803273)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (lf 97322144410151951708749891) (lf 122610245066955) (lf 140203907735783)) (node (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 99135754527527676485877828) (lf 12986944728738600452128) (lf 1693419987324829752))) (node (node (node (lf 139273) (lf 3260685) (lf 139273) (lf 139273)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (lf 14430134467) (lf 131407277777063)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (lf 136351858475160) (lf 66526426882073) (lf 131407546245347)) (node (node (lf 53328528777241) (lf 3391845) (lf 53328528777241) (lf 53328528777241)) (lf 55531042021443) (lf 12839366271999406604316) (lf 62129856946225)) (node (node (lf 8486285992611741450374) (lf 13422862408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12175256455500821782594) (lf 9445746397716005191840) (lf 1702429936633856090))) (node (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 121510599237843) (lf 66528037642343)) (node (node (lf 101715631349911) (lf 3195205) (lf 101715631349911) (lf 101715631349911)) (lf 69823350956079) (lf 136904298930391) (lf 59930565189709)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 47833655337027) (lf 69825364451415) (lf 141303419347177)) (node (node (lf 101716168335525) (lf 12214919222) (lf 101716168335525) (lf 101716168335525)) (lf 100344827939109294114947140) (lf 15369789603) (lf 1720444884832075870))))))
set_option maxRecDepth 524288 in
private def p391979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315e2f587bf1342268c4268843132623344af879b04f609e4225844908da02840ce81a50006186c41686ff105e315642c804898a701b403586750d16308a628c56b0bc1313e33a86a90d56288450c81a315cd31362f5806d00d61bdc37c8a310f1a1cfc33a8c4b8c9628b2617c56b0ade30ba624c20b1431311e3c38a30988b083c0eb8a1c98870844620c2ab0f7930fe26585030a36289450b8c3d888a30ee04f847698731ac41688a18986f1a4461ac3650c3530ce1b28c050c3530c616487bc985f1514513422d845a0852616cb2d0c3530ae252847918530df4613c35507a52a364178a8c984b0e1c2524c1f983e26aa611c78d146130863458a30983f2cbc23b4c1d861e287260dc3d3144130661b2861b165611d24c0c801100610442bd804d0e6e21b44a58980982f1ea41a783eb0a761fd248cc9b1123130561a1837a948f115c2a34a41810e035a51fc1d7041d28ee5208a3f14761a3c5234a3f8d361a3451f4c1380d201b45128a2909fe178a531c033006e13245034a419482298a344c675004e00a44ef86890d2a30464f589e9181f17e431f4a49858a00e407c4a4194921a545204c0d8cf619f451d4b4789f62d1a605c7d90ffd3026354866a980f0b0c3de4c05957e1ee2601c7db17b1300642189510b792ffe4e18bfd96da1ee25fdc98d12292fe61be867297ef2fc43e14bf594e2132433387a897e708a41944bf1964a268a5f7c84913552fb617e880097d721244b24be98c0219a25f3c1b3054d2f964268be3926612925f0cbcb0ca12f7e2ba8bd897bb2c8c1404bdb85fa0c8a5ecc2fd10052be657c84a497af269c49b4bd58aea2f4e55284a497a326fc4994bcf970e1ffa5e6c25103f92f2e574895c979317c433f8bc7870e192a5e2c5fb0f512f0e3de8b7d960e268a599c25f166521be2028b7c90830134420886e97832ea43ff4bbf92d226fc4874b7988ba2de25c5cb8b08f92ef64948bbb937625425dcc79908f12ede497884911a60a025dac341074d2ece21983c6976315ac2e048b9909622e25d7c70b0f0d2eb639987fe9757269c4594ba9963a25725d3c3a700260d040548496974b2cb45734ba38f561f425d0c57910092e7e1ba8638973b1c7c5cdc5e90c952e660eb866a972f15d44014b958bf22e4e1cf866897232c744a74b8f96f6220a59bc80f166e20425c6c23d00b52e2e49585c3171321144a94b87953a26f25c2c6a70fa12e0e1be864a97032dec4774b7f8af217045bec4070ffd2dee4dd88cc96f3163c2614b7792222dd64dd895e96e725644444af795ee20025b8c6bf0fa12dbe46b89bf11d92db642289a496d70c944d289a711e12da64de884d11da0c925b3c2f706492d96401841110012d8e478832496c326d44464b5f894a103c3ff4b5d804200745ab4b5b88721e225acc9a9156a19325abc44508f12d5642388b496a7206c4084b518e7e203a5a7c4f90fa12d3633a87d296971a843eb4b4989f22d1e22a84c4968b2a044654b43908625aa5a0c56b09852cfe59d88d6967b26f459dc84d167326843de48d59096235259bc5a50e86016a598c479166224a259ac7110f192cce13e88cd1663210c4d187bc965f21244974b2d88f22cae4b1898d12592ca613e8b27925e25644694b25937624a2591caad11a12c8638f87c310022c7e4d08b1d937e26f258dc64b16332ba44d04b17957e1efa58ac9a5134e2622589c59d09912c462f4861e961f24544c689a8961b232c1404b0b84de09b400b4b09933e22aa583c843119a0a02582c39f15dd2c0e1ba83d8960301344338833111a045257fc6a10fa12bf6424891695f70e3c25284110c952be649b8af7934e270a57ac86915e7267c4844af1889a15f41c784a495df115427b84c495db1cfc3c54abd957a2332575c25f055e06fc13e865111962ba64df896895cf0d9430f4ae58bd21872571c81f0a321f52570c7dd088e1e6a56fc45509f2130a56ec25f137a270c4268845119623b446d827b064a03841454adb86ee18fa56ac42115a92b6610c86f495af0744357866e92eb26fc4ba4ad58482016a569c605002d2b2e2fe8aca95a30ab433b878f04a206fc0d1864d03ee25a4567c9bf115d2b363d382eb0a8d2b2e2ff801695930c4c188805a958f11d41be835506a52b163d88ac38bfe1ea2560c7411032203255fc95f157b26ec4d14abb818202fc5594ab98512193455bc8dd156b26344b74ab38386071453bca7700052ac6048827c955f046c2a34aad908e258a555c0b905152aa63c88365099e11d2553c4a708ee2a9654e8932954718043d44aa19062000a54fc475153b21344934a9b8c8218e435d81ac950b000c0d28a84953311942318016952f09c41398016952b219c549c0491066216a548c7170c992a3e4178099151b20b40014a8b8c0e0fa43794a898c0e182400b4a8780062a16024882d150726c442c4a81937e235a21ac04d086a29f653e886494ff205c4074a7d9362248253dc9690c9529e61cf84c094ef013441889b510cd29d6433804c94e70d1c1a186ec94e3117c230801694df03442624a6d8cfe1eea535c39f14d3075c3374a6584d61ea2530c68b0f75297615c87bc94ab19fc3dc4a4f949a2994535867714d929365268a610cfe298a526c6790d1629a2525ca4f14aa292c26b8a4c94ab138c2688a52949f293c52a84cd14b9) (q (ReplayFast.packedGroup 6 0x1f0c4d0884d11ae24cc4de86db145222ee63783651442145c27e83d3142e28941be8445017212a236dca2f0fde28d43ec81b313ee274c50f82fd17b22f7c144828f0ad6289412e80af17e908b63c9817504ce069c44f882f105a22ec00183310dae08b436d4c75843a0caa637ca230556143427a8a17144a02e462fc28d18b7097c50d46dd81720a32327ca2f0bd6193c51886f90e2e1b725abc80d0fea15942d34a7b977e0efa36ec67712be064c265861b14f628cc3dc89a1134a21344228969131219343b38173043a1b7450d4a7b86aa19dc32288bd14420d9451184f90a162894514838708661d944c289bf14f522f6036806b00ce014c02889f70a061b14105821107a60b5462d46dd83ca23344fa89cf00d6019c02e87b913422694426884511ae25a44c4864d0c961d943b381b3065e0fcc1d6840304120aac36e88331062216c47f800300920da4131809704f51b7611289f500ba219c45488c3120e01340e3825307220bec060825f0515193e4948193145e17ac2658b570c9e317c3e68a330f7226844268969137a286c0ce81a5103228d439487d9132a25dc4fa89cf00d6019c02e864d0c9606cc10586c314420e041c287ff100208bc09d804d10ce20cc41888bd1236000c131879b042a114c36e86d907e20f7a5f6c7d90e522fb262fc5eb099601ac0338209042206cc3e48a330f72268442689690c9a1ca440c8a348c9f19144948193145e17ac19684cb00da01ac033805300a22d5c32786f70e021bfc30c87890f1a1c543ac86c10d8628cc3fa8c5f041206cc6374c73888a2892630c2c3143d317e5198a2112522d5c0f28995119a17ac26582ab04061efc4d0884d12d219343258173070e0e045128c5f0aca13ec5138a170fba31843cd8a1b18e3097412f8a1d061e0aa425b881098c327d44e7805d0f32114c001882d105e216444f8049034e026c13d4c5f94420e1c512837d0a9a132c5118c5f08ea110c22384c9144e040c2b1852696af132c33c867b0c2e28cc510850f0a06146c50d8a23144a285c395c09f16ad193e4af8193145e17ac30d835518c228841b28a230c9e28cc632872a98df1934636c969109a31ae4d087b898d30ae450f4c65943e2bb61618a1a8e5728bc2f5819306aa318451083651446193c51984cb00d6019c3df89a1134a2134422896912a61cac10481b30c9a194438a8729070e0eb451a8a2509ea13ec5148a17101a15ac396ca1f02c61702395c4cb145e17ac0c9835518c228841b28a230c9e28cc3df89ab109222244d2884512a62684426896911ae0d6463287150e521cb43958a3515da19441c38a2509f6285c40782f7183a319e4fa89cf00ba0a24147817504ce02d453b4aed8e5228d4395871518ce31a43948aed146931a617b8a1b143a27d44e7805d04be0b7c14584fb15762892633c30f101d3196265864b06fa0e1c1d683b1144a115427a84fb1452285c50f81630b8203dc2b580af0991318e4fa89cf00ba02c405a8ab28c9f01b4035806709f2144c3608a25142e1e2c1058211070e1c540d982ab05aa193c50e8a1b12de097c05c884711ba0a32630c645099601b4035806700a601444fb86c30f16082c1e982110e2a06cc1be82ab0c9e25a442689a10f7e28cc16a850318b7078c00a83a898b306cc3264c578bd601b40338ae50c3e2b9c37c8355144228c436183d2989f2aec50e4aed8e2a1c5c407881914611fbe036806b10322bb2196ca1b0f5628cc50f82c3145e1ec451585eb0f66288c26589f5139e01b4035805d0fca1fbc6298c591346210c494895f065a28d43ec8c5718b6318430e86f91462313c3c64c6184be28743cc806b00ce064c0d18275143211e40eb820b06ca1ac45104c5b943601744e789f5145e132c3d58a330f6228ac3d98a230f42287c16187e50fde314c62c89a310860cb451a87d918ae097c50e89ab109222244d288451312257c4d0884d137a25a42f5806d00d6014c0288a2d0eb21ca43c4864d100228c40d982f70df21d9c15182a90c3a0c74057810304ea03cc50b432d8f421eac5198a1b0f6228ac3d98a23143e0b0c26587e50fde314c62c89a3108623344d0884d132625a449988d70fe228bc2f5879f0f3a27d44e7805d13ee274c62d8a2d18c20bdc17282e7061e287412f828b0512315c13d827915c202bc0d987910122064c513808f0322151c00b859d065a289457d8aba98c3316c51687a10f5628cc50d87b114561ecc5118a1f0586132c3f287ef18a631644d18843119a24a44d0884d12d228bc2f5806d00d6014c0288811101e1c543a9864d0c961e340d98c5f14421b0c50c81a3037e0a0450e809f05460aa40818a1698bf0d941c38a250b3a16545138a29088e153c23a4c5b89961eac5198a1b143e1f943f787b11456314c62c89a5108a26244d1884312be28bc2f587b3144601ac0338c5b04be2874187880f0e2a1cfc51886f90ece30dc30e82511442064c50c86b103ae082a62dc7ab1466286c3d88a2b0f66288c50f82c309961f943f78c5318b2268c42188cd12be2684426899312661fc451785eb0f3e1e744fa89cf00ba014c62b827915c21e440d18a271432316c17385470a92202c2c9859d07da14741a48c5d8d6219a262dc5eb099601b40338811101e15ac2c9859d0e7e289428e8a31094a1ac437c837d184e186a62cc2c30f85) (ReplayFast.packedGroup 6 0x1e6413f8a1a9933274c64c4c9593a6326c5488a2f0bd60cb464a861d12c6211c4688c9d0fa532861c38c9f8e52192a64ec09105560a0450d4c9580da01ac64e867b146228b464a878a993b274c3468c9b9442326628780ac992f208c40b8a31146a1c646494c958fde1c5451a8c938aea1ffa54ec4cb0a2a142c5108a23088a0d945968620952328bc2f581930226210c4b58c4314662a745488bb0953b310c5198a2f0226210c46c8a1f153a286a648c4cb01ea03cc01c8163144214545144a9d8f9e1f3415581930bd6132c03580670346286416a82d90416287450b81b304be0a3414480b905ee0bf45128a3509f22a0c5118811013e1674513844715c211e454e8992991f1be438c87650ffe10cc2ba8a210a0628925d9c36517652a460358067041208440d986750d821abc5188a911459323650b8c8b82c60b2c1954c89945210cc3b24c8788661dba642c06b00ce0b541084c438996044c42189a31885320e33c87b899031ca43264c43832601ac0338c8114321ee433a8c4299031a4c3dc4c7f83b2064263ec64d145931ee1ac837f078531e62b5854498ef209c3fa4c6f837e1942633c4790ab6317e224844b150d308e2f586ff17eb0d9c30d411382262ec650c8af78346286a550c8230fa52a564df8880907701b403586f70df2308a395c9f5139e017404a809d150d193e41187f48667058c50f422d902e1fd2089c995032628bc2f5860d065a132c4fa89cf00d6019c02e864f145a044c51986af041608440d981d705561f3416c8a1d143e286c50b819d034a097c1168a310e261be439583551506289405c883b051a0ccc222845111ae288c001884d0a1e20b44408a21105e22441b18c549507140c27c8a2106ca288a41dca17099601b4033849d01720a343cd88df0fba2124513893b0fea12a42b1856506fa0f4c28f472b92be24a4265861b0d1a2884287850314461cac512422d945e01b403587ef0f1628d438a87d905fa0a2457b88da8227193c516895f032628bc0358067022608b410581d7042228bc4af822d0c2e28c43f78a350fb20aac50e84cb00da01ac3de89a1109a26f450f82fd10021c543c387e90f151b6e3ff87150cd1185e2f586f90d16186a116c5eb0cea1aac30d86f91461044e3278a2d12be23340c98a2f0bd60cb426589f5139e01ac033805d06aa185c30c86db1462044c50e81d70416082435882ab05a628843e18a1f1436285c61b836306b226844d289ab033a0694511884d108a212449988f112a62624444822d144a20ec448804910b220bc416800308a2024c455c4a9076203d2448c15d013603ca41dc9f5139e017405780b3000620b441788590092057404d827b064a0974148c2f7055108b650b84cb13ea273c02e89d309ea1154514843302c61dbc3b285c30b82092438d854d0932024405480f300de04f609c8a768227186430b8355145a07944af85eb099627d44e787b9134a21144a98989107628a4089813d045a0aac32d8a21186e0d642198a230ede1d9427d82910e3a285c0b981c9016220de00188a9106726d4418465b80da019c358839f07a50a4610e84cb0c2e1ee44d288451312254c4d0884d11ae18642f589f5139e017461b836306b210cc511876509f61c6c38c871d142e28d463380b505ee0134432882f10b201240af8a94845b02bc30c8617032627d44e7806b00ce01744fb89d3041208440e886610d6229c42648a210ad60d8c21985c10b721dbc3b2812f024e0874114871b107904f641d8a290996185c3dc89ab109222244d288451312268442688d70c3228b40f2897712be064c2f589f5139e01ac033813d0cb608443588a21186e10cc511876f09f6087450b82bd051a097c11641a782c60caa09ec6190c2e28b40f28193099627d44e7806b00ce01740d981730416082435882ab144230dc1b1843314461dbc3b284fb043a08a450b81c9114e20bc42c889f0092069c04d815f01e5044e41d8a290996185c3dc89a5108a26244d0884d1122186451681e5032627d44e7806b00ce01745128291036605cc10586b114420d8c1ac84330ede1d9450f821d04521c6c0e488a7115222ac4178833106e216441888690092000c0268161017e044c2bb82fb02790a466348a250326186426586170f72268442688d712660a4405c8a17017e030451489a5108a26244a988f113ea273c02e8c5b05120bdc50d8a1f033a069417e82f9146a2a0c18e8a950eca10cc2158a21009a14444338a2310660d7c5504a958e2a1d845d8881495071d9c3b7832b0e360fcc45dc161107b2a54026465f812209ec50d4291944a28a4265883d094e15ac2ba856d146a289c148865b8556317a148c06b00ce27dc4e982090422074432f865b153220543d482f704ba0a4241ec79918d20a3241dc4cb0c2e1ee44d588491112269442289891342213449988d70c3228b40f2897712be17ac4fa89cf11761ac45108c3706c60d64511850d09ea285c51282bd017220ec146879904be12a411683ad043a1dba41dc0b913ea273c02e8173107612a41d683b10ede1d9407a80f7043a08a409281c900922a0c453483b93ea273c3cc84510516000c117883b039220f445648bb86aa064c265806d00d6019c1058211036622ea36dc1930c9e28b41aa8617065a132c036806b00ce1aac1058211036607440eb82ab143a))) (q (ReplayFast.packedGroup 6 0x324e54e8a350f922a4451785eb0c1a0cb426585150a162884511844506ca2b9c4ae8963109a211c4b4892d194211d43898cc4991f164c2f04a9d8f922a4451785eb065a2a7430e86f70df21fd451886bf14422b9c5118c9308fe323c2268a26953b132c4ae884d153a1afc3538a21145a32f42218445089a288c6478a26953b258c423892d0f92183419684cb0e261fd42a68a9d145214542858a2114460d9464bc44508e92a7619687c90c1a1c4c3fa854d1462257c421895109962a74511850f0aca288451384330ada16e254ec54d12c6211c49684cb088a11d41b28a21187e286a1d7ca91145e17ac306832d09960ebc2878a23153a325c3e486bf14621c4c37c861d12c6211c4968cad198b15343fa4c97998a205c6628a9d075e143c5118445152228bc2f5860d065a132c036806b00ce20ec30e895d12c621344238969125a32b423c854d06aa0f4c1be87f50e261fbc3c58a2d168b1c543254a9d875e146c50b8a91065a19d46628a9d0ad6325c40e87ef0fa6204451682ab05ee19f450c82d5143a286c05c8b44992f19d466283af153a15ac28d8a1715220cb4518868f0cee28645168a3f143a02e440b87d310220aac17b8a1b168b097c13e8b45051528fe035806705aa28fa54ec675198a0ebc2878a23088a146c50b8a91065a132c54e8a31103a1fbc3e98a2d055619f450c82d5143a286c05c825f04fa129c615cbd111952a7626583af0a1e288c33a8c2b198a146c50b851514522a4451785eb0c1a0cb43ad868f0cee1c4c50c8a2d153a1e4c40b87f50a9a286c6568b2704fd2a762228a9d109a249c656854d192e1fd2662c3af0a2a28a42878a23099628bc51a87d90aea30ac6628a3119971c643ff4cc5875e132c2878a23146a14545148575185628bc3ec806d00d63312664c7150ffd30ae222806d00ce26f44e1884d108a249c49b8c2a985330a42524cc786fa0f4a662c7ff0e2a2f06411878a891b17ac37c8719178218721d7ca21075e11345138443145e132c548848d191e288a65fcba90c39323e1db860d065a274c2b2849906f20d0c1a3854905d61ea25abc56509310ebe51784cb15221234511850b145217ac30683af192628c438986f9086618744ae895f109a210c4de8987191e28bc1968b57102e1f743fa8565144d2d5e51786f90a1628a424e832d00a6013c3b28c970e2a2d5a647ca31146a1f646474c938a1628a42898a17152228bc2f584cb192632fc51a87d90aea330430e895d109a24cc4c989bd094e1e6c05780b904ba28741528cc385ee200a660ca2f00da01ac02980510dee2e943e486a70eb21e2265fc50b1452324c548832d099628bc036806b103a1f4c3538a2d070e32f4426895d15ca1bdc3c48715169a31342b2896f144e211c2b68939094932f61c3881d145e17ac4998969094a192c2b58cb98e2a2032649ca91145e17ac036806b0f9a1f3c41d878b0c3a1c544ae884d12d226f41dd8a350fde2f1a1ddc7d919250ebe51784cb15221234511850b1452144c50b85eb0cea1a3433d8695146228b450c87ef146a1f642ba8ba5153a2134440895d0c420ebc1dd84a5126e21144e18cb9055632ee19980f8997301ac033820f03ae28745ef8a1e953b24cc4c984a70f3602bc05c825d143a075c16a82a6891b17ac65c43b7952228bc2f5832d099602441db8a17091a288c54e85070a3628945108cb9888a0d9423c892d108e258c3108ae70df219d465bca31174b208c41d4a9d945e0cb454883b7142e123451180910bd6132c5198a9d1452140428b8a2514421114348836517492a765198a2f065a2a441db8a17091a288c2f584cb153a28942828cb5944232ce3488c0515cd2a762d78a33145e0cb454883b7142e123424e8a9d0a3932c64df88ca953b0eac517832d15220edc50b848d0122041430684cb00d6019c4e98cb10cea1a4c54e8a19041e05fc0d74cb1944611142f589f5139e01743dc89a1134621344218933137a24a44af8cad08f21874611854d0ab60d7c37b87010df201245188859169a20bc51a89050fb215d43ff84a50e5e1ca41c9448d812217ac265806d00d6144c27d850d0a2212345198a251452286c51086910f7226844d1884d108626f4466895f0c3a1bdc37c8a31169a28d43ec85750ffe1c543948787145a1aac50c8a1f059a0a02657c575146932b62228476978f2f1c5164cab980a1872622c06b00ce0aac15e8c4499531a2c3e18ca7957e1872650c6750d4e32845164ca583b219ca651c1d90cdd306e03680670cea1a5460d4c9b8cea0f4a64ac48d0ad12f0e1f6854a969b20643fa43b7876e28cc0488a910996286c1648bc2953b01ac03386750d26084450c43b781be274c1db8a2509f202b21dbc0df065a28bc4e983b70dee1be4518864f091a02b21dbc091152228bc2f583b7153a28a21dbc0df169a0eda425c84b11ed2d36517805313a61f7451380ad01521234241801300fe0fb42a443b781be2a4451785eb0996274c5a68817192e287c51a89bd02c615d4426894f12ba170430e8621076e326a5a6ca91145e17ac1968c95137a2134465895d193a2d3430e4c998eb21e2a64ac5af093a02445488a2f0bd6183419684cb192a19d430e895d12c62134423893312d2234464c8a210a3e12346518a2d0d4e1c4c3fa4ca38cea0e1c32587150e5228d4406856b094a) (q (ReplayFast.packedGroup 6 0x21244c74be5888a34641b28a2d08ea19bc493837d17c934ae51087a5144a288c02989f713a600540c483a515b619bc5158d19145934a64e981830359349e5118a170a3e286c155825d187e027c67a4d25888a09bc50d8a1d19c7338c61f4d23927634864ac88de98af14d40278053095a169c29c8d030ad6153462b4d1f8022004c3054d1b926a26ec4ca4c578f5228945118a1f18ae28cc40b8d1b154617e45698a2b076e0ebc0478a9d0fa6040c6684a9d8cea2a7268dc5e71446289451484cd088a014c4fb89d3145a34542fe85ff0752005c68d8a210a3e0e1c252893312722134423892712de32b4048808f020603243e98a1d0cea1aec3288d1d837e286268dc06d00ce146c35c8a1707a6058c1aa8475180330044944d15945a288c51284cd14563464510851b1a2a285c36286bf02c6286451882cb04a216f44ab884911ea0caa68cc445070e0d9468bc4a5154a11d268ac06d00ce344c1a6834707a5344e036806700a627dc4e983a906f60f4a688c8170cea19dc33e87d31462286466a82d919a20eba62bca1f1446289451484cd0f6e14742908c571a1f301c50d4c57943e1edc266844500da01a4033805113ee274c4d089a3134a21344218845126624a44af8953094e129465684750b7216f4057807106fa02441aa832f07e6058404783d3020e2a2433a8a2f15a628b4687821b002e17f45158c4318ae0b7418782f49a1f28bc4fa89cf00ba05c42ff8003145620b4621882f15ca2164677c70100912b4e4fb89d30c062b4a256ca23144a153403480670b8a12b46778a33143e134468687bd1346210c4948cad012204246684d0d80d2019c15582cf1a17043450b4d098f161e3439f8711145a341e33c8a2a9a07288c5128cef146612b42b5854d1452340c50f4d058fe61e32681c4d100d2019c67f8a17021a042415580910f7a2fc46564cff859e058c3de85bd17132e244d24cef80a6013c67785c9102e16aa677ccef0f561f52677c4ad144a288c2b5854d00d2019c4e982ab19de172450d8cff142e042416b82d9012202ac50e8a190026097c68287d1144601b403389d30f5a340c1bd88d307b22124510892f099e32b2682ca23144a01b4033805313ee274c5e98a2b06f6068c13e88d3109224bc65684cf14421ab41d483d097a7111435c86a1144228b4267838717a632b267fca1b05561114269809f195a249c494892d125e21344218847109224cc458896311a633c450e82d5143e286468187d119fe1292681c7ad145634060d1828099ff19d45888a2d0d5a1a843538a21145628c45e6c03903462f32588c67506fa01b4033838714421ae41e88a2b06aa068c5884cfd8cea1a843598a2d146206fc12881fa99f70d541be83d099df12b4512856b0a9a28a46778a1a99f302e40b184a719ef24cc426894f0b7933be51184cd055601a40338cef142e042416b8091143a32b412f8cf5925e2124679c8d304f533be266809f195a24a44218951154f287c0b185bc895b2894511856b0a9a014c02780af154e28a42d584cd19de28cc40b87ab0faa286c25682ab142e027c6568a1f1252058c421888301e533be51284cd015e11142538933109a286c4d08ce5980e287a553c0af14462894222856b0a9a01a40338a1b154e28cc26884a719ca24cc048809f109a285c4d08c419882043a553ca230a9a15ac2e48a1b015e289422284ad142e134c04f8aa6895b286c034806713a612b406482d70156043a256c0af14462894222806d00d2019c02789f713a6287406e825f0022004c03e8085010e043c15582d91432287c67788df109224ec25384ad099e0df451083d70d720dec1e84cef80a20a3414581bf05ee0bf45168a35101e0bd43a2821a99d30f645104ce5888a2a9a66ccbd1134114d629a808d0ad2171402780530b5a206c66c87a70f461e7c5118a25088a15ac2a687f319ca33a450b84d319d633bc3ea8cf31466287c49982cf109a249c4d084750f7e0d5433a8c530c7228aa677c4d319de24cc4268927187a286a677c80f1436134c222809f195a2c9c677408d809e023408e4cf3854a2874678c0b9094d33be036806700a227dc155827b04be129450e837d05520bd410d8745145a077c1c3820319db0f5c5104ceb809e27dc04480d899d31e8c3cf8a23144a1114036806900ce013c4fb89d30106042408780af01120374155801705a60b5c1a58345035a28cc1e8864109a2288451584a70d222fbe49d8bef0f7d33965118a25088a15ac6728a170106339a66ec84d015e3372673c06900ce013c4fb8109021e0a6c04480dc8107274c04180aa99cb134c50d809f061e32b450e8ce3924e338605c8cdf909a337649984a699b730ac13d4cd9802a004429a85690b2a119a1a8c7ab101e20343fa82e506a1335e60b86ec86a3014c37886ef0a6e0d441f54cd580da01ac39e8cd38e1a1e22662ca2f0bd62a4454e8cb70c3a2574426896907760ebc036806b103a1fbc3c58a2d0e2a192c1c38a210a1e146c6624cd19982285a65bc6f9196d333e1288766999b0d9423a43bb875e0eec51485190a16331650b8a231983027c50d43bb946a28bc3ec8a9d152217ac036806b0aea12345188ba50c3a257442689bd10461e2c38a83ba99271c543c34a9d952228bc2f58a9d146a1f646498a290aea123451886bf1982288430e8bcb1941) (ReplayFast.packedGroup 6 0x1ac4de89c1109a210c4ae89a115ea28cc3d58823170e28ac3598b34970f1b44036806b00a601442f58b870cea1afc3538a210eb20d945cacd370f112e1e2f586d1174a1f440898a830c412bd62718c650f79123623d85690a7214dc177845d145228d4511856b0a9a014c028875b15ea28745c38a21091a28cc2718d3d0f6234c45178755199626f442689a114aa1ee45168675172934f651a82ef08f628a42b4845d0a6e153429c8af5143a15ac5118b871442123451984e314561a2c3dc89a1109a25a44de8ccb145e1fc469e860114c934f65158a350ad601b403389d3145a1c7c2f4864d1a6a201432581b306f60bdc1be83d104d612dc154448d946a15ac036806700a227dc4e987ab0a062f3c516871f091a28bc6988a2b0cee17a469a837b07a20df425f864b12da21144e1880505ee09ac3d482a50552182416a81de9a6b181c532448d8e3e1f642f887ff137a270c4268845130a25b469a86750d721b143268a2b14321be42468d3b83ce1d9a69ac06d00ce0f5c3eb837d05aa192c3418a18970f13842e4894f12a2213442189bd1252257c69a8a330f562e1c69cca2f19971f646654b87970e34c451583650d1a11d43ca87ff0c361c5438f86f70dda18045164d318bf629925c3c79108ea0d941358bc514552bd651a875b144615ac0298051170e1e443ec8a2f15ea28cc3d58d31144213842e48951108624a423a835506ca28ac38785fb0c721bb435087569a6328d43ec8a2f0f221e3c3ad8a2300d2019c029805113ee274c2818bcf145a1d5c38f8d3109ca285c69c84bf072e043454b82d90f52287c50d8a190bf62b445154d3980da019c4e983d107ae0d5433a86d50d7225a4515837b109a29cc4ae8d378dee186a698cbcf145a140c03680671a6e0f441eb83550daa34c423a4d3793ee274c1be84bf072e2a5c3d48a890bf6023c51580910cee11dc3258d3195d2249a57ac4e31a6a288457a8a551a6e33461cf8a2c95eb34d451084e3170e1e443c7849d13ea01744d089a3134a2134421884512d226f4494895308ee11d42dc835508563344516871f0cfe2014326864b045e0c14197839115ea0132668c06d00ce0e7c1e8850519a12e1e5c38a2d1a6228cc2718d3514420e7c69b8d2f9a5e268269bc06d00ce1ee43de8675057a0f5c2828a169a6b138c34b85c91a672e243dc4d31970e28b45e78a210b92253c697c84d137a34b65ec8a1e979f01b4033839f0d5a140c1eb4b878e3e1ffc4de89c3109a21144a789a112da17245108b8714aa28cc3d586d50a061f5a52ac4e314a92e1e38f87ff137a21344a785c91442286c155871f0ffe270c422896d137a21344d088cb00d6019c12f8a6d14661b5450f8d27036606fc50c82d90416285c0c98b43813e09f236ac6750d721b145158a190bd206fc32645c989c212b621985b888f728d41778a230ad615342e285c90b1e289c22387db095a28cc3d587d50fa21b545168a1b179e28ac23d8a1905b21b1416a8a17143e288450e809f09d20d9423e8b8717b111ee5168a2b0bd219d40d18b4314621afc510836515ce25744b1884d108e264c496879b08f634ae12f809f143a33ee16b8a16968707945168a2b0bd219d43ad871f0d9633ec50e825f037e1e6c3268b43132933ee38f806d00ce0b5c50b809f0ffe26f44e1884d108a249c4b6847b19f6192a5e7c7db088e1ae435d86b314422864518871f1a56287416b8a17013e13a45e784769a570aac3ed825f037e287c693c2fd17b20a244e188db934e236a681c9c314e3269c4b646d58f561f4433a87d5088e014c4fb89d30d5a1a9c35786a1144228c450c8a2b1a061bdc37c8a2f0c021b5412e87a9182e29c410c86f28dab1eac22387d50fa219d43568a210d4e28c43578a190d4228ac68182ab0daa286c692c1a304f22c8c57346d58dee1eac3ea82ab0c26286c13c88cb109a1b52681c2ab143e094457b83bd86ca188c4af89631086211c4588987125a07f43b783bd08e912b651a8a1b095a287a672c70f0dd9338e386875898af2cd45154be589d6027c60f87be8dab1f6c49f8993137a14b43cd87ff07b6179c36a87150dda28ba256c2ef0b1e289c3ed8a23088e17242e2856b0a9a01b403582c3095a213449f89bd0a5a1ffc1ed87150fe61e245188ac78e3e1c645168a2f0c021bb2256c9a1095a2684493806d00d2019c3dd87bd0cea139c51083d707b212fc1aa8109012211ea29ac4eb059e1ef2256c7bd09d6285a177c053009e0bbc2d585630b590bbe3f8804f00a612b42d38537144628945148d030a6a15ac62b82ef04e228cc3d284cd0ad615344fb89d314362f9450e826f002e2b1c6724be5943628cc3d284cd0ad615344fb89d305661ef454b8ac7888a26844d1884d108624cc4948ac709490bbe5118a2514521334222854d00d2019c02789f713a62124177801104da02ac50d8a1d01ba041c50b8ce30a3d0bbe40b87d30f4a289426684450a9a27dc4e98be514562a741778745145a346451083cd0a360f3c1a98a171a4a005a177c7a5101e0bbc37a4be58cea1e9451289d30d421ae43598a2d144228c41c38433094a24cc426890f077e0d543f98a9a90931e945118a2514521334222805113ee1f3c693851b05ae0b6450f8a21143234a469581dd17ca28ac31f863b0e220d5437b8a3108ea094434d892f190e)))) (q (q (ReplayFast.packedGroup 6 0x2884519844d094e24d4499893b137626fc4ac8941129e26844e385310dd216f42dc8b970ffe28c408f812d10de1c541198d37009a19d443587c312fe0c6c44c8164959f2cec51a856f015e132c2a68a17159e289422684a7126626fc4a78aa6959f13e4519854d159d35b638887889ad7058c2de8b8997121f0a6b4c82f143d31161688c451431359e33a86850d2e28b43f78a309677063c59d8d658fd6204259dc0af0996013c4fb830f143e28746b28a2501b611342b68513094e28cc49982b9167535961878a1d143e0bdc05784cb09f613e450b8a33056e286c12f8b3f0515339e4ac8956890f1534243845519ce289450b856d170d29e622a8a789abf357c5164d638026046c5e14acb959628aa6b0c3d11441357637c861c8a7b14f408d8d5d0f512a2e057828a85e71e9c1f48a8b05e6152a6afc5f914553576029805113ee274c5698a890ea5356e0d18a189ab3110c3d44d578f22129a67cc5130a16285c67c8a289aab0ba43794843908604226a9c0e104f535465e8894e9a9f1e4c1444d4d8d8628626a5c73f0e7a28b42f88a2e85df1aa435a8a2d0bd228aa0c7c18f05de014c02785650ace169a699c28d0f2e1932698c04f13ee03ec03e80d699ff1d944de83b5937e26120c7c18f0769293603680670cea1a44674484d85d21ea2423c06900ce034416b810c876b0bbc029804f0aca159c2d442978d5e28620c7c18f1462165451482ef0ad615341da8a33108a288414b8acf05de13dc036806900ce043408784bf1087123c1e8429785de15342b585951452063c51883b51466211451084f70f66115403680670556210c33a88470f7626844268969149a33fc57783d101a60a5c1ba87a915a61b2267fc67514620df41cf8a2d0d9234c467eca2f174f1c5c2f8864a949b0b4c567484589da1a5c69986e890871654514818f1462153417783b5146615ac036806900ce13dc1ec83d706aa0dd4247837d097e0e7c5158109145a293453085e9142e26844d189a509e22134421884512d2257c4a9864b0c361d742dc484785561654514818f1462153417783b5146615ac33a87bb134a21144a986e9144213dc2a6856b0b2a28a40c782ef076a28cc4238acf942e2e1c50f48478a9a15ac2ca8a29031e28c417783b514660aac33a87bb134a21144a986e91442268c421895f0f661154036806713ee274c4238aef07a2032c1aa837506de005c5158617145e1824537ca970f51211e51982ab0cea1eec4d18843119a28740348067097e04240488a1b04be09ea374c43309da16e21dac7b308aa014c4fb89d3102e13e43ea87d1076a286416c86c50d760b5435786e9174e1312374c04f13ee274c06b801300fa16fe1bc8496876b205c3d984f90fa21f54518859d144e165451484550ad633fc51686e91456286c50f86b9144210cc33a82ab102e09446a289851312262c4268845108e235c4b488b312aa16fc2dc8163142e0b5c50e81bf04be33f414483b505ee29bc32946e9945a079440b87b30fa219d43ea82ab146218342f486cb1a96286c0d186e9101e287c1288acf18391ba65168a310ad6014c028880b0ea6287c50d82ab102e09443748a1705ae2874567c1bf04be07dc5678cee8dd3286c155816304f20cac12e87930f3223b43d4884d0dd20bd449f81110a61352e33a8a1b11a2211c4b188cb109a25a42f4881700da019c0d1848d0c3e1bdc37c8355145e0f441a8837d168933fe40b87b309f21f445188595145215ac5e786a1143e28842198a2b102e1ecc3e886750faa094467f89871316210c42388cd12aa16fc6a5816319f5352e51587b30faa0aac50e8a1b0346352612f827899ff205c3b7876d0dee1be438a8cfe9a8f0bdc53787669a8b205c3b7876d0dee1c5438b8cff86a228ba677c8d712d20a2432682f714df1c54407482f80d2019c15582b9059e287450b80d109f604320c7c5950b3a0bbc3d98a290ad61534036806b103233543f9878d0f121c54405873f145a28bc2f88a1f0cea1154028804f105e28cc27c86b30d821f545158a19031e286a417c5f10cea11545c38a1709f620bc2768a210d86286416687bb134221344b4864d0c9606fc1be8a6f143920be5c38a170be219d44fa89cf00ba1ee44d089a3134a2134421884512d2257c4a9864d0c9616e42de837d080605840ad84c501a228740df81c51432013436186b710ca2884515882f075a10b442c8cef0c352e1e2788cfe8a73058c50b418f834614e442689690c9a192c0df837d143a131413580d30f52047417a818f043514e6465895d0c3e32741aa8496891b068c572447b86aa0f42177c2ef08f616542ce856888f70bbc511856b146a11ec514856908ba14e42468a31170e2bd26a1c507142d2e1e3f58b87143d35060d1861e970f01ac036870d0f121cec5168715170e1fc46a0884d137a201417b82fd143a09ac3d486e905e9350633a895d134234f451986bf0d821acc5108a1914560d942f48d3f95ee187a69ec4e30f712e1e386806d00d61fac3c64af5945e28d43ec854d13ea273c02e8b870ffe200c38a82330e5e1ca45168ba51466138c57a89a3134a210c422892912be254c2de8131009a219441788591a6e19d434f86a9145628842f58c2306ca2b9c61b847d044204940244d3780da01ac3c587e70f0d2e96036806b10461a9c3c54b8780da) (q (ReplayFast.packedGroup 6 0x60c00b43b380d201b46b88a29144a11342b683b31a1d34d62458121031e01b4034805100a619143ab8d350ad235c640d85e29a6b014c24580510c8a1d4c518867f0f620484513818f13ee15342b38a29188234d45108d71176a12142608a25089a15b41c386e91ae735442524d7194421ec46208a310c82064c50d87b9108a268c2b689bb144a233422a8d690f52125c12e8ab09a6b1ec44e983750c72190435e81ad00a600540c083eb0de5310626b84ed144a288422a83750f5218e432086bd1a51122e38a87b10242289c0c7806d00d21c44245873d0e7617ec51a8a2d1a6628cc69a8a290ad231042768a210d6a2e7a69ac8270bc534ce388806d00d6208c359878c988315bc3ed87ff1386269c4d287b90cea1a1431c83751441122e38887150f620484513806d00d601a4033854d145e1f7424585f90d3e1cfc31c878d146a208c4138a33143e28a42b4856f06ea123c3ff8a21138626f427689a7137e26944a785bd02c6310450b448b945e1c4438a8121031e01b4035806900a2014c51687590be220642f1878d145215a433a86b30d6a1adc5198a21143213b450d82c70f7e26a44c6896f0916192c5128c1386fa04b622a84c08243289c0c7812d0b5e17540908a25182628cc2ea854d09ea288c27e8a210a02285c22387c1111a28ac3e084471a1228c434b8bf69a131f04036806b0e221e3433a8bf797ca286a49fc80d14692236265869106ca2fdc23a4121825a17542658a27031e153422681211466142c28a8a2314422234515836508ea249c49689bf131a24fc4b489bd12c6341451a87db0afe14b468c83db145a33245d28a310d1a0eec30087f30dd934163d5880d0e2a341451683871a222e6a682c73f0e8a28c45178a910d1a33e637c85f6994302e415b8cf105fa2f4e691828a911b0484519812d0a1614545108519142e288c513844d099615344468a350fb615fc50d809f195a2f4c49389bf126626f4252837d070e28b42fc86da911b04b42ea81211466142c0c7881105ee146450b8a230996153450f830f143a0adc4468a1a98af004400a8466911b02e404f825f195a0a2c2beca81124d0486513812d0baa063c2a681210afe28d44468a230afa11fa621ca2f0df2310c2fbc5eb0c3915f6513857f146a16042be844d099631943de89a3135226844dd898d137e24a44ca898b12de235c4998cad08ea315c516880d10221c5439f874505ee28c464a80b90bee285c34b85171441325662d828a8bef289c51787dd065a0d5422689f500ba273c05c8071142e145c510836506ae28ac2fc8c5b0f360a242fb8003106a267c434804d044a06ec3b38a190dee1a9431c4c5798ca312c62b82f710261c5464a84a3050e194a64ac4cb13ea01744e784a9070e0e345108517142e02545598d3298af132c4fa805d139e315c254828f05160e341338ab298af27d402e89cf094602e450b851714420d5c55d86510f2e0a22625cb350cfe28c25e3c28b15760a225c4c869009922362b3812c89171c5439f8d4b178d04860968a27089a132c4fa805d0a9a122c51a87db18ca1ef44d189a5134226ec4d389bf125225044e189330a621ffc40184a5094e08cc207813700ea013443389b5111a04842b38a22824332b40908114959f01b40358d048f830b3c50f448b98ca04b4513844d0baa132c0c7854d0f7a268c4d489a1137626344df8929131624cc2528567144632b423a83550f82145c51083651ace0e1c1d68a2b145a17e43d8880d0e2a312c518876d0eca1bdc31c86a50916287a3e0c4cb134226fc49984a7134a269c4788a1701c2287c5b388108917094450c447f943a0c6e1878810825b132c513818f00d2019c2a68a290ad2325418d847f020e13ec2888513055628945108a33089a15b40968a351ace1f0c1d9c9a5134e254c3748a311032312c406412d8a2628cc27d8a250ada144451080df0996153409683b314621a5c5c486e887671f6c2a684cb089a15b41d98b97026e1ffc119871513ea017469b86750f82268c4d089bb137e2504499852d0a6212942048075009a21ac4bf887f143e2f6406143b3938626f44d389bf126e26944a784a50f860ecc2dc447f94520c6c23f848b0996063c2a68a17159e28cc28784f914422894226856d18ae28d43ed895719f2208c51a84cb00da01ac5168387094a24e449d898d12b225bc4e38d091a6e1e24359870d145628bc2f48ca09a13332451a4cf9904601b403586a71a09255e51a856d089a274c4fb8a31086616e44a98957134e256449b89c719e212946658a1d070e28bc51686011a6a29ba62bc8171022287c27c8a25099633e460e4c4b8e2a01b4035873f1a9628b41c384a5127226344b7864b0cea19ec62b4b3580da01ac33a8d08959f285c51484cb0a9a2b3c5188d710996269455389a7144a254c27b8a2108660ccc2e14acf9ae628d450b847f1452132c0c7854d10322b3c4d4898d12de2a9c51284f7144213244068d6706fa1c5439f8d4b18952a9e4d289a712a615b45534acf9032132c036806b1aea2b3c39f8a2d190628ac35a8b349aeb1edc2658a210a4a359c6b487c29ae7285c51484cb0ade2cec4d389a51ae330c450d4acf959e34da6b7c6b714312cee2a68953154d2b3e33a87b8863702bc59d8a35159e04b63ed856f099627d402e854d01be13ec2888513144a) (ReplayFast.packedGroup 6 0xece0758a330ace28a40768a2b0242289c51686790bd20ecc69b87150b7e2894226856d09ae1b545108ce9870e32c6252864b15172ad449c46d580da019c4fb805307ae0f641b783a88b7f0ecc69b871501d628cc51680ed145617a433c8567145204840c7806d00d6019c22a85bf103235a4260878d06fa1bdc325896b12d226ec4df895f1342186c3df835509da33a22dfc3b30fd6338a1d9c7eb0765123e3dc8b1f0ffd0ece0758a33145a03b451585e90cf2159c5148121144e063c1d985bf146a203438a80eb146603b451585e90cf2159c5148121144e063c036806900ce153436a89a9131a25bc325837d025a289426b8387154e288450b83d1091e043a36ac7bb0f7235a426b8a248b7f1f6c2b784870ffe270c4d3896d134a192c3dc837d09ae04b4512448780da01ac24343b381d628cc0768a2b0cf2159c5148a2700da01ac15583b3146a1f6c2b787bb134a269c4e187ff090f1c5439487890e1a28ba1d9c3b3143a0c6e0c7831a87670aac0758a3301da28ac33c85671452289c24383b31469121e3ed856f1a5e1eea1d9ca1b04be0a0c15580eb146603b451586790ace28a40908a27031e153440882f7143e0b7424386c30f7628844d084ed137e0ecc46b8a8b098503ae2b38a290f6603b45158121031e15343f580eb146a20443ea87d1101a0aac33a85bf0e7e352c3608a2d1432286c18781a3143a097c0df8279196233ba2dfc05100a620343d988110faa1f4468e8753145a28c438a82ab05ee274c6bc86f7182e1e8c3038a1f143622cc18788f1143a269c12f88cf12da09ec36a80910b7d35e65168a310fa219d43ea8a2b1b0e1b1450c8d89134e26246bc87669b131b1450c867512c2123450d4d87946219d451086cb08660b643b28a1f142e262c0b184ef131a25542e14d1d94621c5433a82f714561ab43a28a21145e10cc37c8a1f11661d9469a88f281d7159c5148a270ade1f6c3fb87eb0f6603b451581210a9a03ac5188d85170a28b42f48a1f0ffe270c4de89a7137e25b44a78ce31a3a28746c387d499c701b4035805100a634dc671878c9a3b19d43608d1c9b0f0b5c3e88a170d7e058c51084ef0b793616036806b0e2a1e245d2870d11ef28b43948a2e81d71ecc50f8a270ade1f6c51580eb143a0bf45ec89bd137e23b43ea88b385560c94191816304a2285c16c8a1881d71f543e88a1b05560b5c16a8675142e28640b1825103460cac47888f7134e23e445988cf12b607f414080eb0b79360e50c86c507ad12b626a84ac958f1c545634d81815e35fe0848a169afb1c7c325448b8cea1a142454d7b89e61f0a6bbc6b9160535d62fc86689adb1c7c5184cd18cea1a5c245cb03144103b63f580ec890b01b403386750cfe33441eb40ed890a28cc0768121144e063c03680690a9a178c51485691ada28c42458b031442203451a856f10892c0e0368067160535b6036806b1ad9122e33a848b145a1a8c3528a21143201b403485e3145213b44068a350ade1ba44a989a7134a1f0c672c2cd143d122e03680690bc628a44068a350e3e01b403387db0ade1ffc4e189c1137a269c4dd89bf12da25044a786e914420dd41e8837d0c96179c3ca85f10a5a28bc1ed8ce4890b03b40908a27031e01b40348d331462122c51787dd090a19d435c86a10d7628845168a190e2e255c51484331aee203451886b9144210cc35d8a190cea35d26bcc251143d35de40b8d75946a287c2b787ff04a227143b68d35931a262a4abc8250bc51216076848b145e34cc51887b10242289c0c789d30a9a1f5c3e888170fce209451a8a290ad215bc4ab84851a6a17e4335863b0f5207fc0c481ac9a6b0dd44fb8053145a2ed42608ccb1a6a28924abc7b10fa2209451488171a6601b403389d313ee014c31c83d90f4617e42fe85ff1442125c1d380170982029c5128a1709aa255a68ecd1d0c9934d64e1835506ea269c51089130d0213541c38433077d122e3d889d300a61c3c2fd86ed07d600541a18a9a81db1ec4090818f00a2274c4fb8053091631040768a33116a34d460b87570d4218e43e888250ad20dcc2428a6e982f014c40b881105ca0b8c60b86f29a6b1ec402880530eaa1d4c40b8afe916b1ec402880530fce1c3c57f875281db122c6208a310e2a0484513818f00da01a4033805100a6153445a86f70fce1c3c2f187550ea628a42b480ed1a6a288435183d89a6b359c27684330eca26244c589a7131a26944aa87c30dd235a42b68a2481db01a4033854d06aa0dd42478a211ace13b421987651312262c4d3898d122626944aa83c70f86170c0768d178556343e0878a169883014402985fb0bf21d4a45ac48b14621c543d88121144e01b4033854d1a6a28b46208a351a1e288c2238a1f116a0d546ba8d7114420f5c1be839f144a13442bf8d169ae31a5c6b84d758cea1a8c5108d7189ce2fc63dc8bf108e922d631c86410cea1a8c35281931442286427382cd04a21ee44d189a913762634494898b116a11d43b683b903f9343e3ed87b10a9a159c514856f0ffe26f44df894f0dd228843518b9e9883287c09087b100d201b40c78d710ad228a46208d35145a289c2a68d0f0c721a8c32e8a21025a0eca687c1210f6201a4036818f1ae215a45148c411a6a28b451389d313ee15341ba8373090a28843d483b30982130c32e80870c76))) (q (q (ReplayFast.packedGroup 6 0x28ac026811310d2187c4cf832f12120e423f8c0eb08ba034c4e989f7151209ac3f8488d81da28c4075845d031e014c2a685630aca206466a8b3519de28a45118811101a28b417b87151a96287c69e89a9134226344df896f11ae192c326837d0982132425c830f015e06cc0358067009e27dc50e80d7057206fc1458505020628643cc8a21041e223435b8a2a94ab274c4fb801716162b0a25cc013010a2f0a245c6790d0a28ac51084f709150cde50b80d1143903b6075856501d6158c5148a2301da132c22e818f00a612e452a89a31376257c19b8d6313a627dc5698a2d0cfe2b2a1a9c7d910010cde5fb80ed0996288c075856314520d4c25c8a55135226344b7875b0f6e014402786010bf6293c18c860913ee014430081e3145a181c2f38a1d0f6e03ac22e818f00d6019c029833709920df41d386510a0a0f34553433793a627dc54480eb031e02142a586e7066d2fde07684cb144603ac2b18a2906a6287425c8a55134a269c4e183b308ba063c5fb891514692fde3d289d313ee2c3c40087d9145e2a2408d854b168b1bac17a4a558f7229543458d5e961f1c7c38c8a2d0c0228ba25cc0eb08ba12e43f8818f01d6117426480af06a628742b18a29144603b402789f704ba29042828a210d2e34f44d089bf11ae286c159828b07670bdc48a83b3146924560c78d64897303ac2b18a29144603b4265845d13a627dc1be84b907420e7c510869708662c3c53744b986fa0d4c07585631452288c07684cb08ba063c2a68a2d0cfe29544d4898d122a25bc25c87a9168a0e5c5108433077e0d945158bf719f9347638b864a97ef1c3c1794b45945a19fc1be8a1d0f6e27dc02983a70a0a0f3450b82bd168a1e545fb4b45943a01ac033865103662a9e0df8a1905be083a25cc18f0fc61ec451585e9173a192c65c8a3486a703ac2b18a29144603b4265845d031e27dc029854d1a3a28b433f8a55134626a44d289bb131a269c4af892912de23c44a984b906a60df469783a7161614143d48a170fc61ec45538a2b146a17a45a2880c9a5f0df422e8397144209ac2198b0f0f510d4e2a6818f01d611740768a230ac628a468e8a2d14aa268c4dd895f135226344b789a5134e23c44a984b91252132c6978353065a29921a9c45d0992034450b83e906a60d546adca1b013e11f2697cb0b0fe31fc43d444b9945a19fc4e989f7097213240698a891597310c56544b98f4a179c51684cb13ee014c1be84b9069a194432583a70366141415382a9142e0aac17b8a1f02c6170c3b083289a3b03ac2b18a29144603b4265845d031e014c68e850501a22884264869708660df41d08b0b161e34bc3d4854b0c020fb2587c7b114560d943dc8b0f077d2c2e4e989f7161534be22e826b0f52046c5694d1d8fd6063c075845d01da1edc2b18527073e13240698ad3142e288c265854d0f821ef44d189bb1252233413587a90f621fb45158c531436027c5f2847d0f320d5413e865b1ab532563a2880c982711743d44b3b8e2a1d922dfc36508f904b61d382f30f5103b6075845d031e130c0968a350a9a063c075845d0ac628a42b28a2309c603b469e89a9131a25bc48a89a3137624a44e989f70b7e034406984c1142e0df45538a2d073e0e845108017086609b41df8ac506ca28aa553c71f0c961e54660847694f3179c5698d7d1459222614588438f2620022dfca1d025a28d407585631452159451180ed1a7a26844df88d718d228740578c95081728741d9c2fd143d04b60c780eb08ba158c5148565144603b469e89ab12b222244d089bf11ae130c057812d01a2287450f82b918b60a2c17b8d64825b285c05784e3143e058c1678cc101e5048638b8a2e823f10cc0b185c281db1a5c2428a2081d7063c0368069024203ac2b487eb0bc503ae0768a2b0242289c036806900ce15342b38a2901d628cc08f8a310d1604b4512844d0ada135c42287b9154e28844d08a17137e24cc25284a706fa02bc421412d831e04840768a2b0ace28a40758a33023e28c434587b300d6019c4e989f708aa35a426084c3025a28b453c83a114420de427684970f86024403e89a315a6005c4dd87a9119a09740c4826d030634c450d82091ab609f2096c18f0242153451380ed1456159c51480eb1466047c518812d146a1154260837d1ad21a2c2f48a6d135226344b7864b0e2a0cde3f5880c825b1a2c3ed856f025a28b42f4871f091e1ffc26b89c3144a269c4b68c130c9504b62b788451442191453c8a2509ae11342b788450fb627d402e848f0f721c9c39289a3134a26844dd89a7137e25044a989c3126616f44018131009a21a44cf8909094a14b419b8392823f03b451580eb1466159c51487b30242289c0c789d3076633bc51a811f0ade289422a812d09860e841cf83791442125c52684ed0122123c3dc87151346269469b89bb134e1aac4668b3b1432285c0688a1d143631a412f8135834609f208fc0eb1466159c514818f076633bc51a8a270fb627d402e854d089a15b426b85bf0cea123c3dc89a3134a26844dd89a7137e25044a989c3126614b429885bd1006129c2058075026a047c1198b0099df206439f880c891f1f6c24745bf81d628cc2b38a2909ae289c2b6844d076603b4515812100da019c69b87ef0e2a28d43ed87ff1386269c49b89a5094a1ee41be869119d9) (ReplayFast.packedGroup 6 0x13542228c18853f0a7c25c8a2e8a7b05fc54c44b981da03ac03680670a9a158c2b287ab1452288c3e88445099a205c4118a3514621c643ec85750ffe270c4de89a7137e24dc4a784a5095a0df4676429f80a6063c075829f0f4623821d9c9a712c10a7e076829f0766208c56743b381da03ac2b28a23053e11142b18a29099628bc028805314620ecc40b8a350eaa15d438c87d90cd21ffc1be8af8877b2a643d443b38a9a03b4075856514460a7c1d98a2b065a1f4c2658a1b055603b40758565144611142a687f30c7218ec1aa819308ea24bc4ac88d3050234ac13c43b3865a1f4c1558a31088a28bc3068a91075e1be450d809f142e287c28d82d91442286451d825107790a7e3508a9d145503b64fb804f031e03ac51280ed14661eac22e83b30f520a7c264853d0a0e09ac52043b3944a063c0768a3301d6117414f84c90a7a140c5108507142e132c2b28a230a9a179c4468a2d076612e42fe89168767063c0758a2508ba03b4519829f099202bc29e8507142e132c2b28a2313a627dc2a68a890bf6034c5158a1d15060ecc50d825f013e0ac4145857d08f912e622e84c9111a28b42f385031442141c50b84cb14461eac02789f700a612e406b8a55122f28ac541867b1522187c4b1898d125a356a446c05315a6180425c429f944a03b4519853d0a06288426580eb0ac628a44fb805306fa22342f3834d074e0a7c30085f9146228bc515843315061a3437c83bf16ee186a446c0ed14661eac0758a2508ba063c3d4898101d6289422e80ed14661eac3d489d313ee0d2454b453d81da28cc3d580eb144a11740c789d313ee13044468817102214f43d482f1122e2a5a29ec05101da28cc446881701d628940c7845d0f56014c4fb880d09821f4432e87a5069a0e9c35f853d0ea61b9c2a5488d81d6289422e818f01da28cc260837d098602bc2b28a230ac628a43d589d313ee28d4446884701a6285c272826b0f52179c5448a2f15a61fac51687d50fa21ca415586751436192c50f809f12d2058c54a80f294df269c442488d946a014402783190fd62232434c8691389245e1a4854a911b28740c780eb144a11740768a330aca288c26184c106fa287c17e80af0ac628a43d587d50fa20aac33a888d053e2f3c32c86a1146228843d48a2b086613841b2825d077e0a2c6908916911b19d41558a1d06fa02bc3d5804f13ee28b444680d705b2286c50c825f037e0a2c46e898d12de194c6c28d6c911b014c043808511192606175854a92130c945b7828a911b358c17a87a90dd6152a3f8c25106510a3e2f4867d1a8104b64d38912822728a42b08a2281db03ac2b18a290aca288c2718a25111a28d4076845d031e044c50e812d099202bc20587f118d219144fa805d00a61ef44d289a1134e26fc4e188d711120a3c1458715046206cc3c989810ce61b44470cd6315a51fc60768a31111a28d40758a1d08ba063c09684c9015e102c3f58a2d146a03ac2b18a290aca288c67184870cea34f44d289a1134e26fc4e188d718d22222177c8f911c104b607585631452159451184e3111a28d40768a3108ba0df414f8a2d025a1f8c3d8848719c628ac33a8909190504b6516837d01d6158c51485651446138c51a818f00a2014c2a687f10e2a1d64386812d143e0bf415c87bd134626a44d289bb131a269c494896f138620043c787910c9611d433c8355145617ec31c412d945a0df44fb80530cea34f44d4898d12de192c2f382ef02591fc6516837d01d6158c5148565144634dc33a8d3d135226944c689a712de270c3f887e70e22121c5cd8a2a8fe319d4516837d13a627dc0298a1f17da28bc3f685e70c0e19441d381bf1a991fb63d486ed07d22a5a14fc0eb08ba274c4fb83a1158629bc036806b053d044e0758a2501da28c422e818f0226132426187f107422c2c56187a90fc61fb2561c6590cc634da3f6c06d00d61fb4196873b0f111fc61be888d146a03ac2b18a290aca288c0768a3108ba27dc0298a2d0fe2121c6718675079a34f41d389a9069a26344b7826b0c961ea42f48aa78f6228aa3f8c0eb08ba27dc02987e30fe214141d3834d14c91fc60768a31143e1f8c516837d111a03ac2b1856514461edc22e805100a6285c2938535072e0f344d48b0b1a6e26343d487150eb225bc2f385fb1a0e192a089ca25111a03b451880d301a2285c089837d0fe21fac51680eb0ac628a42b28a2309c628d42a684870f82338c3de8675135226344b7864b0f2a17a46848a2a921317a458d4869956a192a3f8c0eb08ba01b40358ad307422c2c3d4829f8fc61fb43c4865d0f19044e51280d101a603ac2b2856301da28c43db845d031e1304293811315a61aa469b866f0e760a7c19687a88227289406887b701d6158c2b2845d031e130429380d3111a03b4518806d00ce28b408986750cf2338c1e98a2b0fc60dc452a4113944a034c516886901a21edc07585630aca11740c784c10a4e28a451184e301da28c42a687f1022521a6075888d146a03b4518845d13a627dc3948487145e1f8c5448a648fe301b4033879505de309c5f8411381d6289422e888d146a159451185631452034469e89a5134e270c4d4898d12de268c4dd895f145a1edc0c784c10a4e0eac0768a3113ea017402880530c9619343f88a2f15ea1d643ec857b0af234dc40086b5045e)) (q (ReplayFast.packedGroup 6 0xd9c033806d06aa0f4c64189a3137624a423b817d146a26844df88d7134a269c4a988f1135226344b7898b12be0e341c785e90c8a27d4035805d139e28c43648213094e15dc395864d0366219c45a820903261874382804910b226c4432804d04921db42da889c916b27d402e89cf05a6287450d8099156522760d985e90cf227d4035806700ba273c10481930c3a1c143b1804910b226c4432804d045e0c9a433c0a114351cae64189a5134e254c47889a9131a262c33c89f500ba1c54391804d10ce26d442d872b0b861d84193888585ee2052395c05d139e16d40b080490e0a093c3b74213812207a40758563145203b41c6838f0aca1274525818f13ea01a4033805d139e153405784a300e2041c2de82ab05a6056c50e8a1b04be2acc32682890e2a0bdc3f5881282fb02445198a2b190626944d38953135226344b789a3137622741c6838f01be17a433c864513ea01a4033805d139e15d425385b90b7a02bc038815b02c2041c0be8a310d921c7c1698c4f0c9905f61d585e913ea01744e7875b0d8610dc50c8921124626c44da882d10ca216c43b8003009a012405181b9033a0984109817c897311d4595861e853f28ac511829f097228d22bec0af095112e62f48679088a27d402e89cf19062fc44d489a106aa0d7c4c689bf111a25bc4998afb0ca212a40d980af157628741dec26b05e70c3c154429f8cf211142ba8c8317e226841aa89bf111a2f8a0f4c4b914620a7c51682f303d203b407585650ac628a43d5818f0a9a286c51586770bd2288c22284cd00d2019c4e9857d146a205c40883bd0e562234325896b12de26ec4c68929127211dc2548091013e3602395c37b182a0d1c231854b05e21ea22bec6770bd21114266806d00ce15d438f8d19144232c41be888d07ae0d543628475143224bc5f58b1085e707a425c80ed01d6159451184450ac628a4266829f145a1274036806713ee014c2a682f314420e1c3958a350afa15d46b9472b83d212e43d5829f031e01440298a890ea6310445a8c1683d307a450f453d956e0a220f4c9bd102e03ac0c7881105ee0a7c51684b9146215340768563145215945118445099a1eac0f4896b12d225b44dd89bf134e24a4476853d145611d41b2872a83d312e451880eb0ac628a44de8817031e204417b829f145a03b42b28a230f5607a4494892b125a26ec4d3898d11de14f44b18a2b1a0a1caa0f4c4b9146203ac2b18a29137a205c0c7881105ee0a7c51683bd01da15945118445099a1eac44289a7126e07a425283871442146c50b88b399e23072442c81711e214f451585e90cee192c1c3872b9442146c54b8a168a7b2624478881711661f4c33a86b90d76288450c843304a235120f4c0eb0ac628a4076854d0aca288c22284cd08ea063c076829f145a1eac07585631452159451184b91462153454a89bd102e0ef42b989131442274c1aa81e90d0619dc50c8a2b117a06ac38785fb153507a61aa80eb0ac628a40c780ed053e28b42b28a23097228c44de8817077a15cc4898a210a36285c0b18937110a2584266806d00ce14f41be838d09460f4c35c86c5145628642f483670596324432680f7037207a439587050c3914f60c780eb102e20440768565144611142b18a29099a14f42544913926e244c40b8811088a13344fa805d139e10cc1c38681077e12a432983571576307254bc16311660c943e982cb0d8a28624dec7eb143e03b40758565144615342b18a290972286c54b89c3137a269c4df892b129e30fc2be8a20952f03b414f8a2d0f5603ac2b28a230a9a063c2b18a2909722a5451a805300a21d5c2ba8a310e3e127440282fd143a09ac3f98cd70bf6345254aca31088a1334516805100a628bc3a98717151228d43ec85750ffe270c4de89a7137e24ac49b894f094e15f42de8a210a36285c0708cac9513205c40644b981d6159451187ab053e28b40768d33104628ac5448cd5097234446624a8981d615945118d331456208c07685631452133414f8a2d0a9a28d467185750d7e346451044b9945e03ac2b28a231a6628ac07684450ac628a4266829f145a153425c86750d7e28841b28a9f1979295635f86d4927f09443b74915945a19d434086d514412236036806706fa0e1c6b048499a521ea229ec0b918390ef638a871f127d0bce35c83d907ae0dc41d4429f8f560a7c075860105e6274c4fb8a990a7608643f986f285e703ac2b283bd130228a4446829f0c0203b424e818f0a9a1ea429e83e90a960bcc17887e7122a1f443e98caf109114f65158a23099a1114300849d13a627dc029837b1616287450d853d14420e941b2866908ea1cec3a28929177615f229ec44500da019c1ec83d30a3630fc1be8a17124e02e44df893309510ef614f888d14821eb44c08a290c0203ac07689d313ee15342b2870f144618e431d8445099a0d5423a8927125226fc4dd893312a214f43a28a350afa15d451084a506e20df4337817f152e0ef229ec6010cd614f43f64a4180da01ac39d8bae9477143c6bb49818ac603aa48bc9a71255238640f8c94911b1ab451086a114561a9c14f80ed01d6063c2a685630aca28a451184d5088a0d9423a8929137625442be8817192915f65188a350aea172214fc0ed01d61534517829f0cea1a8435386ad145628c451085eb0df2158c2b28a291446) (ReplayFast.packedGroup 6 0x10de0328436807f006c01f40a3803a028a533c6b914cd211e283884694831a7c52048678f5e219a56ac037176928fe40c8cd488831abc51f43a9806e0ea21d2c03707490e9e01b83a6887b01b421e443f80da110212cc06d087d02a601280a88157009405541dd80d609620b5c06902d505be034816e81af00dc56a40338066035a06cc03301b1036e01980da806b00d40ee40dd806603721bbc02906ed02b601280ac84b701ac12d41b1804e06c20b6c06902d9078601a81e083c700d40f141df806a077a1bdc02906f50de60148378835f009c0d741ad804e06b244fc029182920b62f485f30bea000c0d4882d1362227a5e1c4df19e12eee13589bc975f058c1608324971f1e1420b878c87cf0f9c30087470dd92e361be866e919f269c4674977937625da5bbc09301e51cae395804c96e316544084b6f8ad62d2621285c08e6f17ac39b4b3782aa170a595c23304620a2258dc3050af6200a430c0491296218258cc7950c352c4612f80b905620a3469184aa95f306cc057828c95332a642604af590a220ce419800295c3089c112828895b7024413d48ff936a23fa567c181035d0106020810695970df41eb4ac986fa19a2561c54d0b792ade159828c953f1c5440a4a9d92661ee2321c1c30bea193231ec63d0f3a190a53eca7d0099123e2b7848e953315ac3ff4a9788ba130a54ac19304f1299e2818a638f5a1f5a525c37d084a0f424d2c7ad0d761f4a4b4c765076b0ed44b44933934226fc49989a5134e270c6ab87fe948b0134395884e947b1bdc3b748c1809a1cac460490593622412506c5e90e3e19324dec1d70545266e3478cce932b0764154498b8c0a328a4b7c0b909ba12a24b6c7930f2e21a440049638ca625b44b789a7131a270c46e8d4f1001258607a80f302c628f401c8a4492bf1e4c3de8937957a09e2497c5730b8224a620184a4919b20743e8489d899a325a42dc6790f762c64328485995b620c6014863e8a77216429d89fc8fc709743d446f1932a1e6a29ec1bf0a7a192a29dc929103a14ec24e86f10b3a11744088a6315911bc6418881d0f561bc43f18859141a1acc38887d10fea13e427f856890b324a429d881d166e24a429d8ac8906324a429d87ab103a1cfc6778b850d4e203c2d284b50ce200d45c646f1925214ec40e870d0e7a203c1728ac90de2003c1f547e3925220743d588d70a761f8c42d84f90fa219d4360892b10b22274418485b8fc624a440e87ab11ae14ec42d86f70fea153449588591062283c5018a09142228144668365088e1b043e884cb08ea24bc57089591335216e494881d0f56235c29d885b12571d0c188880e90b7216442d88309253168c560485b8fc6283c5018a091422281433d885a92270094014849691af140c5b848cd981a227601980371402280c44e89fa917b1acc321485984ba097c42c48b5971e09ea44ec2bf1a4a2d24502486788aa13e424a485b86ca2b8430d8aad133114ee40e87ab093a03b45a686f71a6628ac66a8a2f0bd6287c50d885b0ee21f4c3e882ab09f2141c2818a831522288c50b8a210c42027c29d886592ce235413d485b9a6628ac036806b103a203c5d2878b061e28b433a86c1143a286412f82ad0fd914ee3d5825f0f2e097438a873f0e821d0c42c80ed0c9e34cc6388a2d0dee28ac0d983650cf614ec3264859906200cc01a82f313fd20c602d8ac90b4a20423f6c1a30cba12323f1c5e90bd6299a395c9b110c9197659182788b6b0d0c1f6457d8c9614ee5e5861a84271e6c68d84a482fb0094014849881cb1cfc51840e183d228cc51580ed093a03ac0c7806d00ce15342b185651452292c511844502fa28b407086750d161a445188a2119de34dc51a87150e7615d451787d90ffe270c4d3892b126e30a423a40e1831e07a451980eb0ac628a451680ed0aca288c222849d149601b4033854d1a7a2fc410989a3134a26841aa8365142e14844dd89a7137e28841e883d9125223c4499837d0cba1ac435484770952129450c8a3101c203942ba8a35102a287c17b87f0853f28d46778a30842728b407680eb0aca288c222849d03d2158c5258a29146601b403480670a9a34f45f889a3134a26841aa836706ca0d7c4dd89a7137e28844af8929119a254c499847701220a7c2ba8a3504260f4423fc10906fa15f214fc0911442037c51689f500da01a4033805d139e129425385b90b7a0df40578071080604941e9810707261ac41558907143226d442d8877106201240518003033e098413c421381d607a4519818f13a627dc6778a31188618043a2880d0fce1f8c376853b0fd905f607680eb0aca288c222849d03d2158c5258a29146628ac4fa805d139e153433c85e9053e148406f817d19062fc44d189a913420d7c4dd898d137e24a44b7893308ee192c57d8651095212941188abb00e215dc02680c310d625fc43f417d81d615940f48563146628a45158679144605f449989bf134234f20bec0ed06fa03ac2b281e9093a158c2a6818f146628a4525829f0a3a148451585e90cf2288c222806d00d6019c50f8c8317e2268c4d4835506ce26ec4c683d312be24a44b7847702fa28d4109881919aa1b0c5488a190c3a1bdc3c487150c9a06fc23f42138a9a03b40f480eb0ac628a42b2849d1496288c222818f14660a7c290851d06fa287c515867917e2))))) (q (q (q (ReplayFast.packedGroup 6 0x129403c80c29b3f01c422884a680c3225453a80611b3b109c2e04d9b81a2042a6ccc6010cd5365e3da8375092136560ca8a869b27112c04c84769b23123455a886a96bf17a454d486f8b0a2d7a2bcc57910dd35f63958d7d14e9363e30086729b1b0d9c41e409789c61cac53a8c4f1ac6307c23a836706be315404b88329b171aa45c94d8986ca358c5f84d8783423606271872b14ea313c6c08d63183d360604e80951afb31541ad88329af317bc2f688329aef15d465e4d73989e30a46b1c449089620ca6b0c5030985357e4698b73165e23445fd8aad013e139401c83651a5629242db83c69ab723644e0828b10062d060578b409aaf028404c8c5510ba2a3442981b9003607e2671c51b19c5353e2838adc9a9b03446a2c505073e131269bc8411712243443e80c301320dac697c36508f134ae1b2869508ea1e545734d25845208c40fb4d1989c61ef44d18b251a3134863de89a3164a307c23e8c3b06ce315268dc72b14ea3154627836708f934663958b8914ea3154627835b106a34562258099183d0d6e224835b08e934461458b2b14ae0312684c3550c8121be43785b89a0f138c3de4d05943a285c4238a24875b0eb42e04cdd99ba041a67ec3650c4533b64f4870f0e2227b438c89ee99c71ae43e84cd78a0e275266ac7670eca091c50a4b81813e2ebc5c0827a997b11142534caf82b60c92651c0a104f5325601c83c699231c0c21887648dff17ac39886fe9903068c3114c1f983e1ef2638c73b0cd1317e1f985c2989f156c2ac8a9288db1e54236861e989b222c4b94c43832a067c62f4b29813e2ca46144c3f8d42303a61dc44908962a325fbc55917ed30a62728c3a92fb1c1c024897c984f03445824c1988661c643b24c1788aa13ec60ac0d1098530360de81b914ed301e2a88bf7885a16e25f5c2c70f792f960d6863e97c71c443c14bc984a20c8a5dec1fd03f605cc0e64bb584a2322a52cc4cd088a270c4e3891717ae29644384b9d977a11d25bfc5f119d12d764e087fe966b17e435086688dff187453a86ff15252c862898add85ae1f52567c6ad0fa1297e513800f001600344754a5999ce129452c85b894b70084001890294b30cec201847708ea02641d683f314b110265ae84450a9e14b42048a42911f20d44474a59804223f44828a8d0bea0daa52bc87d1711294e37b87f4948717bc2f685e9006211d4656836501320dac001890c947316f45bf8559107928de51c82cd058628da51cca39058e290a528ca5714a229642bf8a5294a315bc2ba8a5094af297c52b856d14b52856218842b1079284e05c84aa9423052c08e45a980a6013c2d44a0f883e0ea2505c5f119012826029804f0b55281e1db8a2a9063009c4184a0588b2181c3d44a03829e0362500c14f01b927fe301866893fb27c4519804a932f265c26b89a693f7128414649f98dde19044fbc1810359279634c87ba939b0de424849bf8f5e143c4ddc6ad0fad26e635c87d6936f068457247ed8cfa1fb24dac67f164126ce3458c429363133c68c49af8cee2e72327c1e90c9d005e4f78016934f278c4d7499f93c2269a4cec9dd133d26664ed899c932f279c4cc499393e2265a4c6c9ed132525fe4ef898c92f727644bf495993aa25ea4a5c9eb12b125064eb894a91d727944a0405b93a6016a02fc9d311d500fe0138ace8037017c00d403b80be00ea015c05f007d006e015801a807700ac01d403f805600fa02dc9cd00b5003e007805a801b003402d400b8016016a00bca13002d26be5038016934f281400b499f9402005a4cec9ff002d26665058016932f285400b49939422005a4c6ca03002d25fe4fe801692f727e400b4959941e005a4a5c9fb002d2506504801691d727dc00b4037806e005a024c8eb0091000e4758002918f23ac463485791d6215a026c94b0099226e4a5889a90bf25fc42f483f92fe20fa41cc97f1071242e4bf890a920325fc480485592fe215241ac99f1069228e4cf88a290fb267c43e4853933e214a3efc9b50fbd24ee4da897a923726d448d48a1936a228243bc9b510ed23ee4d888fa91c726c447148a79362229a438c9a710e11bc64dd86f091f326ec4a0486d937e21b203dc8f900f5222e47c888a867f256419f486392b2218a48fc95912750ffe4c683fe8fbf26cc3ef48fb935e1f7a464c9b90fbd21ce4db87de8f3726743cd4871932e1e6a436c9930f3521ae4cc879a87ff247c1ff433f91f60cfa134c8c904d101ee439807a90c721c403d404d90da013242fc86b00990126431804890bb2174024483f90be0122001c83f000520e641c8002906b20d40014ad98c122b6256bc7ab1a212aee38a8c4c95670ac456e4a9b8d2a34922bec5e90af900b60168aba94ab1eb454d402f805e2aca506c2c917c920b62328d62803f007c416485b8bd2216a4cac50f14a9224616088908c9f1eac3274351902e0d4245ec7171791123633b8a0c84db09b44ca43958f5a22f212ac67d0919059e40c8b3482cb135c60340c5805a0312031c06304a901860308164814b01840b3401d803a0292129c06304a506a600f81a8818f00b406340c3805a030a0e4c02f0391071e01781c6839700bc0e541cd805e07321c8c03107210e4e018839486d700c41c9402180420daa1b4c02106d10db6010836c807b181456b401b803600f201dc01b0075) (q (ReplayFast.packedGroup 6 0x1e940048007000a009c16b82d913b627744bd894114b21e3c3ec898d1ce21f4456889e91ce71c3c6ea4ad18cea1e3c0048007000a068c25c836512fe1afc356801712961c7c5684e718012001c00282d912821e843d287cf0a3620c44ef868913d20d940d184b88b77278c4f38005000e002417884090a9a1e843d280250046205c736826b12f6276c50085bb1ce227842b48aa50b3e16844ea805b0622394440781090ea21f3c28d894b1062277c4d889e89ce316ec15589e304d6276c2048005000e0024736881713ce0bc412e87a70f421e942b289130a1e144c47584cb0f9e277c4ac844d106202e467889e9127a0bbc146828b03660bdc407871508460e94337894b070e17a433d8cb08b77278c13589db0812001400380091cda28044bd881713ce0bc412e87a10fa61f5433a84cb0b76252c73885650a1e144c47589df12b211341c38c25056202e4588893d037e0bbc4eb828b134a0bdc4f4880f0bd21c546584e7184d6276c0038005001225ec2a689e7004a008c4f08569154a168465cc9d502da041a2ddc7a1000a001c00488170faa132c3e989e3081239b41358a0113b625ec4f382f10a9a097401280230d421a9c35686af13d2005c4ef8941086639c44f0851f1972041c4a981550b7539c615781a30996002400380050aca144c4758959089a33c449a8b7b04f139be3d282950f9e19ba736c8171cb10bc63d38009000e00142b585750ada27cc475881715122044120831305e2016c20e854a9cd709ac4cc4e699622276a733c6511ccb02dc6064e639256016a5afc009000e001435386c10d7e252c4a08b5f13bd39866c981a5033a02841b3835f150d397612889409caf19044f44cb98cea11140048007000a245c5eb8a7108ea0d944f486a10d76252c4a08387184a06fc2b58cb90ca52a96266844519e22a9461444098012001c002897b1cae27cc4f189e70f421e9c0be89e1099a09ac4ed84450aea09744ee8ca113aa00940118009000e0014156840911d6397c730810702121f343fa86f71cb939863d38a0101ba051c2a34e5f8f4e05b409f8e510a8d29662ba84cd088a272c00c8bdf1386271c52c891717ae21c467384a50b72100c52144098aea133422289cb00321f6c2a78bdf14b2270c4e0891717ae21c447c84090949396e33a8009000e00144f48ced0d421c3c4a58b7f96fe27b272bc26b0f42205c3fa86f713c6279c3d3817d13c213342228009000e00144ed89dd1cb60b8c4bd8811055a28047288e5d12b202e40b18cf11cae24f272ec25d0f421e9401280230012001c0028109020e1f3c28d82d91062277c4a089e903461a241b282791646188a72dc8170ad6396617188109caf0adc44580f3013e276272ac7a70f4213e4489416f82de05ac2e78e5382862042728c14502d9381e27a8e069c9f09141198320951712a45458650977f2efc1e24e4d8d7e0f62725c38d071e29da724c56b0949391e22284d3013e33d423c4e4586820ea2721cb7b04f539063b28b150f7508ae3d7849a842b08ac0bb82149c7f094434c876c9c3f179c3d18e1f0c3538f65ba898690d717ac4358b269c770a2c71782fb0e5538e61d988cf1c6f187471ac79704f12a160ce8a849c67127432881b305460a9c18b80d898e318046384e318bde0984378403180622a4c206813b14e938be145822f051938b6227837f095138ae0eb82d5041938a60498e2784c609ea712c6930f75388e39d866a9c430094014849a9c3f0d542484e1d84fa2c8c6d14531888e14c270dc4eb013e30c455ecabd04f538662688cbc9c2f11142538e1599b21ef2709c42f07fd37ce445893c88df111404c846f1be5384622b8561092934be04f8d2e99f335e44364b27834633e2452cb2708f1226e0d480a5113622925d4c6171752332a435caad10d5383e034806d01da1782705c5fb0e1e009c01486409c0b382c7024e0d804a00a44f085670935382e034806d031e1792704c7b30ace381e22a84949c0b01a403685e29c07158c2c785de9c0301244924a8f951e31526ffc3670e0632026fec3f9150d37ee26d8da09b2f13f42b384551b2d37e62b084571b2d37de26a83871beb192c3ca84a49be7030c2534df18596058c1944def832e36026f6c5f5037219325cfc6a3173d37ae1c383be9bd31c0c3828de790a621726f2c43107f61d92684c1931a111dde2fd86410c761ddc35a8a7306ed378e1bf8dd29bc3058409485bc9bbf0dd46ed4ddd812212626edc45509ee1242558c193156137663d984570aca12526ebc899014926e628d89b89bab1eb431d86410d720dda5d6c45508ae2942434c733070a21a45d64dd3889e1292032c0651429374622686f093731eb44dc4dcf8d5a2e4a4ddc51b137537363f385449b97104c21f4dc98a1e365a137c26f0f51371e21984ad024e17026e2c42f0df61d925fcc1b317f1370e01c83c29b771cbc6dd489990be22626e0c5c107ea16f26dfc07f015136f620783be9b77068c34986fe87df17bc2f683fd150d0f861f783e09b730df41e24db7832a09f26dac1eb0ca536ce22e8c149b63109c1c183c49b5f11746a6400f82c60c92006c361078d002e50d800b001e00344bd4dad981a19325cfc5f9173d36ae22a849696431ebc5904da9826e04c407b4da7884e0e0c1e04da5827615cc53a4da38bd219f430f4da18956) (ReplayFast.packedGroup 6 0x2e025c5c25d0f4210cc5c5854d0fea1bdc3b2827b11aa26425afc9df04ba1e840d18689114919766a88009000e001432e89e90d762504359801713ba09443d082f1093a335c350894b0f4a009c72a8dd50e1e27b438b85f10dee2d7c4ef867513c209744e889cb013e02644ea850715ba276c0df864d12e629c41778989051a0a243b48137018a0be42148a569aa3002400380050cba27a435d89410d66005c1788cd70d42252c3d280271caa375438789ed0e2e17c433a825d1cd606fc3268e4312d5335e0048007000a2e4615f899c914b0d94573827d0f2a2292147c009000e001435386c112960a3c4a0465d85e239544f0825d13ba2e4432e84b913dd2e4617887a105560b0466b87d48cbb2d7c4ef82f11caa27841b28675000a001c004825d0f421974357894b0bd22e444ac809f09d2219430d86f70fea153466dccf508f9219612e886497231e8428382d90fa919763ad8b5f13be0bc472a89e10c1a19d40028007001209744a086cb034619740d1836504ba1e843d28009000e00146408b2715ce1bdc4c687950fea153413c82e911a61bbc3798b2f0e8e0fac23a856309c2279a5afc675000a001c00482f104ba1e8428186b90d8a1ab435f87d513d225044a580170556068c135827913b623440df89dd16aa2b4612881f6936300940118d9a8b2317b42f78a8689731acc5af89e8881320444f942f185e2278c3d08009000e0014412840909721f5428c89590b2239aa4ccc387174d16464ec89dd056e1e843d3817d13c209740048007000a23842b58acd1cda23ac29ec57f13e512e63d082f1104a10243fa86f70f4e05f44f089e304ba00240038005055625ec13589db097215ac2c888eb0a7a27a447089d50a320b643e889410cea068c3f6827913d623445678aad13be0d9464048e1888a134c04f8cdb19e1164625c856b0f420bc44128409000a001c13582eb13ba276c3d3817d13c200244bd82ab13c611143fa86f704ba164c2a4859113e60fb417e870d0e1e005c4f486dd13ae0b644ac84d319411b760d1868f04a238e4478832289730014003840904d6002425c85c7959a23aa25cc2ab000e001400487a105e22094204897b04ba1e9c0be89e113c614f44f484b91282068c13c88cb163a276c4ee8e6d13e615fc60144b9888a09740048007000a0b5416c89db12b2277473684d313e615fc650440985e220944f187a10012001c00285670ac6278447586dd0a7a27a4204897f0a2a1f4456786bf0d8a252c00b8941097200a401180090b8e283c1e844b9888a09ac2f4825d13b606fc73689f30fb63642204c2f10ace27844f18825000a0024003856311d61b7429e89e9055611142a6825d0f42133c1b28475124e2a045e884090fa214642e28959133215fc4f9881105ee0a4c55589da8813278c178856713c2133c41280050012001c2b188eb0dba14f44f4854d004a008c3e784b90ad6172c20489d505ae280408444b98dba19d42a689e305e2159c4f08445099e20940028009000e158c475853d13d20d9423a8927163a26c44f586af128212e43c785eb131a23844f9857f0812275416b89db17b2277225cc4b9154b068c4ec49b1888a133c1b28475124e2ba42f483871362192c2bf8715101a27ca29ec2ab13c2111412e87a10f4a00a40048007000a009c6ea863f0d721a8435d86b30e1e19d44ef894b1282005c4f684cf070e17c438b8cb10ad615fc4f9881105ee0a4c29e89da8dbb278c178856713c2001400480070ac623ac2a688250f421e9401387d50a3214542e2895913be1b744f487f31ba91b763d087d509961f4c204857f1cda27ca204c44506ca11d44968bfb16aa2ab433a8009000e00144d889eb0d5e1a9c4a0801712f600e464a82c5034632043b181fc85e31e8420486dd05e21fac3ea45bb821e042c0a0816c85e31b744f185bb13e6279c002800700120bc4204854d0f4a132c56889e1088a39bc00b8aa513d635444ef85c912a6245c5eb84a506fa2e4472d8e7113d12e463d087a510622e4455489e89aa31e8435687eb0fa52a964f38009000e001400b89e109960bc46a8897f0a362a926a8c445184a35442e44e6f93c20bc43d087a510461f4c72d86bf13d239c44ef4ad18996144c5684e698e1a1bb25c8c2f10f421e940048007000a1f4c33488230e2a005c3ff8b9109592b464f180050012001c204856511d611342dd89f312b2279c178826b15a121ae0048007000a19d435086a70d5e27a400b886b12812b4612e8009000e00144ed8ca113391b764f185bb13e6279c002800700120bc4204825d0f4e1e843d28ad10aca244c287851311d6132c3e789df12b21f6c226883113d225ec4cc8935127a1bc417785e90bd627ac4c686dd06fa0e943a3866b03660a5473446dd8f9e0aac12e87a50cde39bc0d986dd13b526662658009000e00146788c25094a26644f5837d1cdd2b464f382f10a9a1e843d280290012001c002802713c211142668ad110461f9c3e687cb002e19044f48dcb13be0d945ce84ac9b9700a401183d51b960f62600c4cd02c6300461e4ad193ce2784178854d0012001c0028ad1154b25640048007000a09ac4bd8aa513b539c626684450012001c00289b106ca27ac23a86a7164a005c4a884ac9cb727842228009004e18346ea86b91cb6277a568c9e1099a11142a6825d0f42))) (q (ReplayFast.packedGroup 6 0x9401184cb01d204244ea4295855609740d982951cd920c60048007000a0bc44c9825d0f421e9433a883113d219e434989eb13ae19ac5cc81b31cdb276c72dc2fd051137463a0814505560024003800505e2264c3d387a10f4a00a401287bb1c3a19d42658831092e27a44f086790d2213444f5897f1b16269a3a0c14505560024003800505e2264c3d387a10f4a00a401287410f76387433a84cb1cb620c424b89e913c21a44271897f0876279a3a0c9dd0e8227cc38a8145055626a44d08ab5163a09ac4ed82fd0eea20043c78dd106a627b26e8c7150012001c00282f113261e843d28029004e1cec4a5864b0e1a19e472b477586fa2a0458e8009000e001412e87a705fa0a2c40280af0ad6128c26489a68e831c540a282ab0012001c00282f1132609743d387a10f4a27444e580290032009c39f87430e821cf44a5805b13da17c409587750c8227a433c87bb134626a44d08ab515021934325837d1ba2204417b8293029a276c2648643038a0a2c4f180bf1c9537460048007000a16942d089e311d61f746e847758e7a27b40048005000e1cfc4a585f105e2264c38a87a10f4a008c01386f70ee21dcc3ba883113d219e472d87bf134626a45ba8ab515ca19340d9820b154a250272dc009000e001417889930f4e1e8401480250046132c24b83d913c2139c4ef4e5587a625fa729cc3b10da185423c4e4388e609f2308cb250de2184423a415f82be170a70ec009000e00141788cdd8f7a264a2e7c675053b20c44f441458012001c002897b053a267c0a289f3133a17160048007000a0bc44c987a1005200943d384991226132c16187bd134209ac58e89db0aca2d0460188ea828b05141898e6313ba1e8401480250f4e00140048007053a267c24c854d1226132c178899312f6008c3a0880d0ad617142d1859f13ce39444f188eb089a05945c389a119ba27520a2c7a1005200943d380050012001c14e899f0932153417889930046203c40885cf0e861d042b589e700b605140a7810712b22e1c4ce4dff93d2366e38886409abf10ec1ec4d51873e27aa653c6930346329c3dd4ac19cc6165c5604b71804a008c0b4814d020d173e40788110e861d042cc805a853b001c002800912f6277417889930586097414e8e1b12b10a760038005001225ec4ee8d5113e6357c1788993058600940118b71053a269c28085cf020e36467288e5302d9173e25b80cf0cba203214ecb7113ba0024003800505e2264c12e802500461ef44d089ad15022f4442585cf020e02bc70c856b10220bdc14e828b13b5173e0aa832505ee20442e78e5096e327740048007000a0bc44c980250046043c0858141015e05b45b889e301ba1ef414e89a110222f442b58e1896e309745b889b105ee24244ed4d5f8012001c00282f11326274c01480250046132c27384eb09a2138c4bf89d5134e279c21d810f16e216541e8816901ae20326a8c009000e001417889930586097470d89d51aa239aa6adc9b1134d35460048007000a0bc44c9825d004a008c17e890909961ef44d089ad1502212c145832519e702bc5c5c155020d24260128023021e042c0aa80af12112d063d387a1005200940048007000a12642b2856711d615bc4f348659c32278a32ec7430e82016a178c9d905e219744118825168227542838b5f0f96372c43289de96bf0094011810f0216033c0b6486585e239544f08005000e002432e8b4113aa141c432881713e6277412e87a10f4a20c43eb89e905560b6416b894113b6068c17e8b5f04f116460d189d1139600646ff859115cd2d7e12e87a711a22dec5568d5b0f1e2b9a5a0c65d05e239544f087a10f4a2d7c5a085030f92277c418836513d12d060028007001219744128823168225fc6e582f11caa278404f8005000e002432e89dd05822194411801704ba1ae436286ad13d225044a581a304a209f44688b5504d607dc0df89da96832d7c00280070012197441289e705e239544f084e513ba058c04f82c110ca205c4f98823002e1e940138365086627a45a08dd5131e1bdc676876496bf001400380090cba20944f382f11caa278427289dd02c6027c1608865102e27cc411801704ba1e843d28029004e2d7c4ef8433171627a46ea863f0dee33b43e487651682263a5c5c25d05e239544f08005000e002432e8823104a2774160809f16be277c43289e717161f343e482351282335e0d18d5f04f908d60118027041a084411a825a97170bc472a89e1000a001c004865d104a279c272809f13ba058c411801704ba0b045af89df086633cc5a0c7a716e6339c0798b410b812d7e0048007000a140c6e586b90d8a1ab44f489411296068c70e48658012001c002865d1046005c41282f10f421e9433a883113d21a344bf85031b951976002800700120bc472a89e104ba1e843d2865d10621f443e989e90996140c28384ff0556277c4ac89e7013e21945af89d705aa27744ed8b8b0d1a335c4f74b8b85e21e8432e87d109fe279c0048005000e141c4ac87d31caa27843d2883113d2132c28182ab013e277c1b2886516be275c4ee816305aa276c12e8d51002e2e2c38a82e31702203c17e89f29aa31e8432e87d305e239544f087a5106227a43e884cb0a060aac0048005000e141c4ac809f10ca2d7c4eb82d513b6277427f89e704ba335e29d89f305fa) (q (ReplayFast.packedGroup 6 0x8c00c85a10b3a278c06e883119e2129c25289d50182042453a8b890a2221dc47f89e108ee11d4051832f04f220d40cd8020881f09740048007000a051400b829d0b8a26a469a89a115022774462881b13ce2b044d58ce70ad61e9c3d08b410b721534461817d11d627842ce840f088a278a5a0cac10012001c00285c51356339c4d08a810ad6051400b825d13a2272c00c842b0862019462a815b1c7616f406088c314b3269c2ce88ea918b0924595876691871e9c3d08009000e00142a6854f0525103e40d89e715820024003800505e2264c2e289ab19ce26845e8856b053a051400b87a70f4227444e580190b42167c2ce805b13c6088c25384a50182285472085b9081e153453a817d189e2782088c009000e00140888e6a90c71d4402d45798012001c00282f113261e9c3d08029004a132c275874088a710cc2e141118012001c00282f1132615e408880710b8a268c5bd825d04f62762088c5c504ba0024003800513462dec08889e70812114c4f044098f4e1e8401480250ace1262088c009000e001412e87a70f422b040888e1d13422a045e8828b05ee230c4bf8863133e244c27b89e308a2129c2b585750811218e5608e1d13462dec43148c38012001c0028145002e2b0470e89a316f610cc461886313c1230e17b8ac11c3a26ac67387a70f4200a401284990a9a16e42b58811168227ca431c009000e0014431429d8012001c0028145002e0bc44c987a10f4a19d4345829c90c70974229c97b0893026413d411188a62784225825d0012001c00285c513422f444d5844913e61e9c56088c51186129c4d38a590a9e23ac2ce85470222218c04c89d891870024003800505e2264c22988c51582278446185c78ad6002400380050a9e171a52ccac108a627840048007000a0bc44618992918b2b044f08009000e001417889930a9a230e68a89d888a70024003800505e2264c2e289a113562dcc5e88145002e1e9c3d08029004a244c24c84cb0a9a17544f3877b13d21a2c2b289dd11d6114c4bd88c30ada269c27d895902c62dda461c4cb0012001c0028d6b094e1f9e4ea84fb134d1dee3d087a70052009424c87a5004e1f9c320444984ba11244f389dd1ba20bf4461877b0515230e3d38025004600240038005015e02fc05889a713aa140426185d302111dee17789ad0b891dde4d389d50eeb140426145cf952604e453a45c58012001c0028145002e0bc44c987a10f4a1eec53085ce8af30acc4ec44498fee051417885af105505160048007000a0bc44c9825d004a008c0a2877513e6209c4f389dd158237443de89a313422c9454085c513c215e452c89e904d6276c17e828b015e11243bb88c5089602fc03880b1134e11e460f89d506ca153c4bf88eb0a0a397c08447778eea27cc0a28005000e00244ee826b13b60bf46e882f11326209c4f38ac10f7a2684540825d051206cc3d28023004e06dc0e189d713d61aac105877b0cd5112652c89e90b8a27840048007000a0bc44c98145104e279c56089dd1ba21ef44d18b7b164a268412e89d1003211242f6835f08ea21b43bb88c3189e37fc4bd48c58eea27cc0a28005000e00244ee826b13b60bf41788993104e279c5608dd10f7a26845408b1d04ba27444e58019106a20cc4628777163620045b28b2b14e929663d087a50052009c6cd47778b8a0024003800505e2264c0a2882713ce2b044ee8dd10f7a26b442589a11502268c5bd877513e61d6c12e87a1004e1f644c6870d0eee09ac4f4897b13b60bf41448279064606940f38ae100c515e62e289e10012001c00282f11326051441389e7158227746e887bd13462dec592825d0f421e944e889cb00520064013854d0fce19044f4897b1b2615e43c88c1f08ea02841b3835f14b220d442e8dff834a09e252cc009000a001c3d280290f42009c0a287e70c8227a42e289e10a9a209c4f38ac105e2264c4ee8dd10f7a268c59285790f2211d41b2897f0eea27cc3ec898d04d6276c17e89a11502097414481b3036e070c4eb89eb0d86388a2bcc77513e6051400280070012277413589db05fa209c4f38ac10b8a278417889931ba21ef44d18b250a9a25ec6c989ab19ce26845408b1d04ba27444e58579163629644008e1b1a2117164ee877513e617144ec4dd18012001c00282f113262d5e16189d895830024003800505e2264c3d387a10052009426584e30e811dd640c81448e83125c4cf4295842e1bba149c17d133d05166e889a10e820a544f9880f101a05440a285a31cc505160a28741052a27cc407829313b60aac17b825d15020a240d9828b17a220342b58009000e001417889930f4a27444e5801913c602fc0608775132e20c4252837d0ce6252c0e281c31c9520c63d387a1005200940048007000a113422288eb16ae267a3bac741052a27cc407880d02a22b0214ac7a10f4a00a40138dff028a0aac4ee87411ba22684540883113522fec4d18b7504ba0a5413589db05fa0a244ed874113ba05141558009000e0014178899312f60b742e282070d861aac4f089df1296139c1b285e90c361bdc3c48425077e19243ba42958012001c0028e6b0012001400387410f4a05144ee8dd113422a0414a866b129626b442582ab04ba008c01382fd051206fc4eb820b04860c8a736c0af05060bc4012802302120b7a074c155015e) (ReplayFast.packedGroup 6 0x201440085850b061e44062855f141a25ea3bbc009000e00140a280170e2a1c944f9881b10191dd61248b2b0ed910a60048007000a028c2e2811f135a212c0a28017085209241914429808e09740048007000a028c2e289a11502047c145819b13ce0cc414980af135a212c0a280170f4e27444e580190eea269c26185d309fa25644ef842f085229d4549815d06491dd6023825d0012001c00282f11326028c2e289a11502047c145819b13ce0cc420489e1052626b44258bd113462c944e889cb00321344418812507e63154395840512510fce1f983f5192d04961928127024a32b22e9c7a70ee90cc605787a70012001c00280c1016a1dda0cdc29304ba00240038005014617144d08a81023e0a2c0578289008e051400b87a7139600640cd843312fe0cc42e98065018202d44d389d50a0a130a2e9c11f014617144d6884b02c20c92198c1b30046009c11181bb038a096c4eb89eb0d62082a0cdc11f014617144d6884b06460cc42a685af000a002400388c311d6397c17880a30b8a26ac673819b13c2274400c8293189e21ec56089a11502097408f828903660a2c0578bd10222051400b89cb004a008c013824315c209444eb820b0ba617040ad816314ea27540628109093a20c4252851d071e1ac44f545d38662028c2e2811f135a212c2e3c5b306490cc60048007000a0bc44c980a30b8a26ac673819b13c22b04149825d13422a0408f828b0512268c5bd8b2502220a740a280170f421e944e889cb0052006401385c30b7204cc0b181610b8e2b844bd827902e635f420885731c82031437b833110f5171e0048007000a028c2e289a1150226a469a829d028a005c12e87a10f4a27444e580290032009c3b6876f1656104437b8a7506631904549870313d10a4e08f8009000e001405185c5135a212c0a28017049e0c8a0cdcac10f4e1e8401480250012001c0028913093215942a688eb0b8616e40b1856d0fcd047e0238009000e001405185c5053a051400b87a70f420bdc19889f31022205440d871513ba279c560811f0af2171c2a68292823f0cc44f9804705ee204440d89e715822774051829d0012001c0028145002e0bc44c987a70f4200a4012843312fe047c4cf89130932159427b85110a9a23ac4f189590ada35aa08fc33113e6011c17b881113ba0be44e889cb05f600240038005028a005c40d89e7085629d408f879112f62b0440a871505e2264c05185c5135234d44d18b7b053a1e843d280290032009c0cd87670dee19044f48705142a313c0508c1e833700240038005028a005c12e89d1139600641278ca31429047e003800500120cc44f9804705ee20444ee897b05f60be440d89e7102a1c5405185c5135234d44d18b7b16ea268414e8145002e1e843d28029004e047c4f085c7085610cc0cd897f13d218fc32086bd0dee333c4a045c7866227cc02382f71022206c4f38ac113ba205438a8009000e001405185c51356339c4d48d35053a051400b876d0af20c742a685c70b81066e4e889cb14ea1cac0cd45799356339c4d48d350eda0c742e1411f866227cc02382f71022206c4f38ac113ba20540048007000a028c2e289ab19ce26840a2801704ba1e9c3d08029004a244c24c877b0a9a27a429b886d1062269c27b84fb13be047c4ac45378012001c00285eb0bd226343a289ea881f27a467686408337002400380050222051400b825d13a2272c00c819b1af21c14381886d18aa358c050819d04f9066e088829d04ba272c00c819a86630024003800505fa2672023c00700120014023899c833735e4436861d033a358a023c19b008e27cc2b58009000e001417880a30b8a26845408b1d028a0974012802317b20bf441587910fb60a2c2e985cd11d602bc736810f16f225644f185791941066e0048007000a15ac0a28017014617144d08b1d008e27cc665898d135a212c54089a91a6a268c5ba8111053a09743d387a113a2272c00c819b0dee1c3c4f4833102fa27844ee8bd905fa23143c7828b05122014192861d0c361c94097817306be29da198c7f30337002400380050ad6051400b80a30b8a268458e804713e6332c4c687a10f4a1fd40cd89dd0dda0bf438a8804808f028c0048007000a051400b87a10f4a00a401380470dee19044f486f9131a0cc43fa8d55033700240cd43318f4a202417486ee8337106c29b83ea8147002400380051ba22672023c2e3008e002400380050b8a26ac67389a117a22a044d48ab51a6a15ac14e8145002e097440787150ece1d94570819b13ce028c4ce8009000e00142e289a1150209745708145002e093c5a040a38012001c00280a302c226720cdc4230e2a15ac0048007000a0bc44c98111053a27444e58019081216642ca859313c2016c4f188eb088e1d4426884a7094a252c06086431c95028e3d387a10012001c0028ac10145011e0048007000a17144d58ce70ad61e9c3d0881b13ba279c560804702c2028e2de854d0ab60a4a023c25d0012001c0028145002e0a742e289a91a6a268454089dd118a206c4f38ac11ca226b44258bd1134623e45bd8b250ad604444e889cb0032103c1278c870ede10ac191832b0b6e011c17d816312f623ac53a8b8904f609e45b08877003a066408a8447106a14bc1988474808f0024002800712fe011c2b58283022209744e889cb004a)))) (q (q (ReplayFast.packedGroup 6 0x2fec592879d03ca177c4e889cb0012001c00c8005027a1be430c8703131a325c23c80a1013220fc42e894510a620d42af803b0fb614ac63d89f3094a25fc3a2837d18b904f64ee89db055a13443de89a117a22a044d48d3513462dd4222825f13a2272c01480230012001c00c8005186e186c462897f06be1ac41ec83d5084a0df472084a9094a104405f813c8c1f06740d289dd13b60ab46ce89e109a21ef44d08bd1150226a45fd8d3513462c940f284450bbe097c4e889cb0052008c00480070032001430a85e90bda184c307847913d6028404c8833151a214462a803b07e60f1c4bf86b107b20f5421d837d002e12a425288c51c8204e42088a749b3b177c4ea84691581358e0128023000a042c087814101b9230e0148025118530c67168832956700a401284f508aa124a432c20d13ad177e0028007001227744ed82ad04be177c4c98d630012001c002886511572f4c475486593ba276c43282fd13e60bdc45589e701be05bc29488ab13ce001402385970b32284402d82f50476206c40748659156279c4ed8009000e00142ef899304be27741568d9d156627cc618859513c6137c05c844d10c92ace4ed89dd0fb62acc5ec4d9d9156279c0048007000a00942b58c3113e615fc4d384f51c1130c645589e701be05be23487b30ace383440d880d02de20442f0831106262f0e20b805a9157002400380050bbe264c4ed80df05be097c4ee82ad0046009c2788163186226844d589ad15022f445b9884b11560a2419481b3048608244a0825103d606fc4f780f913d6027c4cf8bd3178623ac2a68b870ad615bc67789f29157001400380090bbe264c27889db13ba30c44d58ce702c60bdc17e89f31b3a2e1c2e1856b1156267c3d98bd311d615b44d384551226204427b881913be10cc00b48ab93ba276c17c89d113960bec0048007000a177c4c98d9d170e13c40b18c311356339c2e1840510be252417e89a3164a22ac61484470b19367600280070012276c4ee85df132613c461889a117a2097c156854d1ac62f0e0048007000a1ecc5e9817d11d6110c22a89e30ada2f0a49ec5731b39177e0028009000e24f44d38cf50bbe279c56189e113ba276c12f82ad170133d64ee89db008e001417b82fd13e6205c40788110b3a168c2d28cdb9422016c11d82f4958713e46d5493d8f5627742ef89e702c6276c12f82ad008e00240038005093a136405c88ab133e2f4c475844d0ada328425389f3127a2f5c40b82ef12a60a2c17b8811101e108c50885a705ea015410d86e3116b2b0c3fa48ab93b602e426c89dd02c6097c156809f116a03ca2efc9db04be27741568009000e001466d89e30172209447f809f09a6238467a827b115615ac2a688d312fe2dcc28a80f302aa177a455c44509a6027c723827b1196234c5e88b73115533d604f84d319ea30f266dc7ab09fe36ac4f0809f01be276c12f89dd055a09ec66d89e9104a0b6e3ea87d10d760b6a66dc4ff1b56278466d854d11a22ab406f8009000e001441287d50fa20b6c33a86af0d8a252c4ef85e906ca395e529861a9b5700a401287af1b55388e35f8d548b7f13a42df4cdb89fe037c4ed825f13ba0ab43d5882511fe1f543e8809f05b61aec36289e913be0d942748cda99af027c66b4e218f5a1ae428a87d0914b068c34a88a49c3b067c549477b8e5e1caa343c029004e19d4343877a9bff23f4427801b013e0da249bc2b304be24dc3dd4305860a0a2c09c88029ba30d8c1fa83be99b333642544d639c3627826aac029004610ec27e83d8982300a401386b70c792fd607c83b9086d2f4e3d98029004a15945d0c45709312dde3f3868b16b31ec44f44b4186fe29da560c0050012001c4cf87b30a1a383255cc6a5181d296622a8912925317ac2f889e915fe27aa47fc7ab0012001c002899f0a163832461ce210f3e124a432cbd319e120c633889ea901330944a547f3899213dc1d347e78cea00a4013868b0cfe30423bdcc0f13d51b8600486e107d91dde01580f48e8300a40128009000e001426584d10e81174e01480270cea19e42e2c63f13d1160e0048007000a111c2228a58885306fc15d8b5913c9102601480230012001c00286750d023952178c1bf05e22ae2198c4cb09ce13b470689e685e30abc4ec429d85560822149c9d1139600640b0815b1429066e20c805a828b15ac40a411f815e034443240478012001c0028e6b0012001c0028047133904460048007000a15342b188eb088e11da051c7251741011e12e8009000e001405185c513422a0408f828b015e011c4d6884b13462c940cd89e7081227840888293064a03a40ae812513aa174c4d3411184ba00240038005028a005c14e80a30b8a26a469a89a1150210a43ba8047023e0a2c0cd89e7066210244f082890366268c5ba87a10f4a27444e580290046009c17887650ede1ddc121825114ea275c105811113d21904352870f12961c5c4f6411185e2044414e89cb003235e45fa42f18012001c0028145002e1e843d28029004e1bdc3818e56852709740048007000a051400b829d014617144d48d3513422a042148775008e047c145819b13ce0cc414989d11396006441f8c5510fe251439582f113e6206c72c42f1808e279c3bb825d0012001c00282f11326028c2e289a11502047c14583310812278458e8111053a) (q (ReplayFast.packedGroup 6 0xfac10b899305ba079418287bb0cea157c2e2430593a2272c4d189a10de22c74540880116ca0a241828647171205ec120cb090391085e02c8009000e001416c89410482005c128832911e221c4494898d042e1bd2120c8d7170a0e9a06bc5df13aa00140048007001a269c2808025004609040848b79098e035c0b4842100b608ec18c42418e2a27744ed813d13e60bf42ef89d5000a0024003800d134e140412f82ad015e033c14588db1386090402d84170bb6158c47587db1001090609e85df13aa00140048007001a269c067824113b6097c4f989dd055a0bf4280823b0632380c07f89088633011c002811d05e909061208318827b177c4ea80050012001c00689a70a02009470489db04be165440d880d10221664120813d13260c8406b80ff019e2f0c2f140d78a02274c01280230212131c0b480d68643276c12085df13aa00140048007001a269c280825f13ba0ab4012802302162dc4057805b0cba0a2c3a7801705de252c4d68a6c827b206c0048007000a009c3d58ae305b212e44a0400d8bbe27544ed825f0012001c0028027093a367400685191ac60b644a0813d13e6207c3d585990642203425cc74b0bce14dc49489e91ce62632190c9db04be177c4ea800d0012001c002849d0a32358c16c8941027a27cc44a881f0f561f446ce89e1088a277415680470052009401185931402119c08483210f52172c2e88a0f0fea0f4425c86250d951666023800505ee204440785970b32164c66d4895903e1e3c44a881105ee1d2a44ac0470012001c00285970b32164c508805b11d61f744c68807842e0c4417a474b8a32207c3d587d10cea2034408871504820bc44f58b850e9e2b3c02d825902d2255a09ec9dd13b60bf40048007000a177c4ea800d093a14646b182d9128236744f0844504be0ab40138825027a23ac23387db0afe0c844a581bf0512236446d86f11386179c2f4880713d233b46ea43218f56011c0048007000a1f444358aa3131904f600688250f5627744ed82fd0012001c00285df13aa127428c8d6305b2250412f82ad0ac61fd437b813d051206fc4f58aff170a27a436e8016827b1eac41285630fea1bdc0048007000a236446e8b7b1a6a09e40d189e919da1c4471080170d12333a006cd9d13c2276c24e85af0bbe275412f89dd055a002400380051326134409e851713be1d2c4f989450f7e268c4d089ad16f62a044258ca316a62aa417c8ae10642029444a889710a600325a9c25f055a0bec060828a955327744ed82ad04be36744f08009000e00144c984d1093a177c4ea813d0a2e1d2c4f989450f7e268c5bd8ca313422f444d48bfb13be11144e889cb1552214453a8383094a12a420280bf077e0f141b08357007609e44e889cb0032067c6ca4aa993ba276c156825f1b3a27840048007000a264c268849d0bbe275409e85170e9627cc4a287bf13462dec65189a117a226a45fd89df088a27444e58019001a213c429872b070612942548405017e0efc1b0835710ba20cc0cc8278801b13443df89a3164a00324a2c9df001219d434886850d2e27a44f589ef0e7e17e433483a50b2e2084406400d89a21efc4d189a916f62fec13d8279013227444e58019128a20cc0ca8199007600324a2c9d100320d5c1bf8c97077e0f0c1fa8e1d007522664e58019050e05cc61841ed848606cc01180270cea07b410589d6907f2dac3de474b8bbe275409e851713be36744f08009000e00144c984d1088a276c2d7825f13ba0ab44e889cb05fa1ef44d189a1135a2c945408bd110960a2c09280c10dc20c9419180a515c22262370c58507061292006ca9307e6003209ecd9d13c200240038005132613444ed849d0bbe275412f89dd055a0094011813d08ce1d2c4f982fd0dc11d2e2c9874b05ee2d4a409c15502111d2e6ce89e109a2276c2ef89d504be2774156802500461b863de8615934226b4540860f90960a2c057810902aa0c9209ec5df13aa12746b182dd0012001c0028993027a07946ce89e109a211144ed849d0bbe275412f89dd055a27444e580250046006400287bd134626844d68b7b15022f44425860f021202bc06e8e2f051a129c254812b081a09ec13c8b89013205cc5848e4b0391183e2ef89d502d205544ed89dd055a011c0038005064a0bdc17e89f31036183c08e82f50c2a204c11d805b0e96086a30ac59700b608ec407460f9036158c2c987f50a8a176c40984170dc104f65ac85df13aa12746b182dd0012001c00289930abe36744f084d113b6097c4ee82ad0f7a268c5bd813d04f10fbe4e889cb0032325c31183ef0c3d157e0048007000a2ddc34889ef0a5625fa09ec9db13ba0ab46ce89e109a21ef44d1825f088a183c378819d034a26a45fd8b2516ea07942d785df13a2272c00c813d13de14ac4ef8365155230dc23c83fd0142026442e8853106a00ec63d452b8052008c3618d5e827b276c4ee82ad09a21ef44d1825f088a1bc40ce81a513422f4454089a9156a34d45ba89ad13a2272c00480070032001409e894b15f614ac30d88c506ce0d7c5e382fb171229d441a8a930132345405f812300f514ae0ce81a513422f444d18b25088a27444e580190c321c0c64b84790142026441f885d128a20d42af838d0a56129209ec9db13ba0ab426887bd1346097c22286f1033a06944d08bd11352) (ReplayFast.packedGroup 6 0xc940ad80fe8477268458e89dd13b60bf400689e7093a2c6c4008b650475088e4ee89db00ca27cc17e800d02da177c4ea825f055a011c01280230012001c00282230f1e1f6c3ec88eb131a117419085070f522f145af81090c0227a416c80af12962504145867d034623641788b750e3e2b9c4f7897f1046235a190c32113ba276c03289f305fa00344f3816d04be0ab40048007000a264c27183c18f7a26844d68a81109603a41454321800a0024003806513e6088c3ed88eb08ba1f644c689dd13b60bf400689e702da177c4ea825f055a009401183c116be0424057828b11b20bbc5ba8b7b135a0c840238009000e001416c87a9178a250430089e91296068c7218da28783088c0028007001227744ed806513e60bf400689e702da177c4ea825f055a009401184cb0a0e264c3de89a1135a2c74540884b051602bc08382dd0782171c40243c193b6277417e82ad04be26845408289036626b44258b1d0012001c00287d9131a00344f3849d078232bc11d43c18e2a028c39989ef13d61804355866a847727744ed82ad13422a0412f89a316f60bf42ef89d113961124688422393ba276c03289f305fa00344f385df13aa0ab40048007000a088c26585070476264c3de89a1135a2c7442585c71005088e0028007001227744ed806513e60bf400689e702da177c4ea825f055a00940118109015e0a2c46c88db05de270c4d68803100215ac2b788eb08ba088c190cd071325088e5ba800d0bbe27545af89dd13e6276c12f82ad008e0024003800505b21ea426089410bce0df43788223131a2f1430089e91296068c33e846d15d5088e394871913d627bc4118222847712744ea825f13a2272c0048007000a132c28389930f7a34544d08b1d15022c6c4008b651a21019611d87b313c201943d589f080cb277400689e713b60014004800700ca1674475856b02da177c4ea82ad0a9e138c3de89ab19ce16e421283c10642277a11dc5df13aa003403280050012001c2ce88eb0ad6279c11d85070a0a13ec4c989df13c2153c190c845064227ba11dc0470bbe2754006816d00ca103c3d48029004a008c0848497015e12fc4f080050012001c032859d11d600344f385830bce168c02d8a1113b6097c02384170622201c17a89ed0c1608ec11c87dd0ce21bc433a886b134634f44c944178bce0014004800700ca167447589db04be277415685f90bf6252c4f687dd0f361bc417789a306420a2c00b8cf5082729b44c9440f804a008c25784bb02110f0601480250046141408484bf07a10c8603285a300b6206449543199bce00ea10bc4fb042d0c1645181a881ff27444e58019018a21ec43f8c4f15262154485842d17ee0d841ad803b10660f040e1840d072501964ed800d02da279c2ef89d504be277415689cb0012001c00c800501fe0bdc17c82fb19ea204440a89930fd6206438a80d7002e252c5bb8a6d134626a45bd8d35156a09e413d8643060a2d7c46182dd13c207946518099003e1d9c3b6822100c9007e2718a6d1356339c4d48ab513a2272c00c831d049e285468c801f0b821034325430594da26a45fd8d3513462dec4e889cb0032132c28284fb13be27842198ca30af21db4239824f077e0e1468c40ff893a00344f385df13aa276c12f89dd055a274401280230012001c00c800501fe0a2c05781090996141c27d899313c21ef44d189ad16f6212c13c827b064a0c8c074821d00e2056c627887b018903fe4f389dd0012001c00288db05de23c44d6832301fe264c3de84cb09c6267c10bc455027b1ecc48940ff93ba002400380050a0e14ec5af801705b23972074c00d13ce27744ed82ad064a056c191849d0bbe275412f89cb004a008c00480070032001405780e90212041c283850509f60b744c989df13c207943de8d15134626840628b7b150221ec13c8289114208740b981ed1b1206a206bc74f10c5003609e89f3000a0024003800d134e035c2c788eb0fb615ac4ee89db05fa177c4ea850104be0ab4012802317b2270c4e488db0c1d035e4ee89db027a27cc17e85df13aa00140048007001a269c280825f055a009401180d7104a209c4c9801716ee18543dd40d793ba276c09e89f305fa177c4ea8ac1000a0024003800d134e140412f82ad042e02bc14588dd05de2ad44d680d709820df4111894b060a264c3dd80ff14da19d44bf8d5513dd0c160238009000e00143d587d505b21f443d489410cea179c6374223808e0e7c4ef80ff13e21eac3e886590f5103fe27387bc81af276c12f813d13e6277415682fd042e02bc14582ef135a236c4e188d901ae177c4ea80050012001c00689a70a021e8c3cf844308ba12f447587db0de2200411185e90bd627ac4c686690ce619d418287bb13e21f5416c8dcf01fe00d42f1805904b10c1638686ab006a08e437742238052009c207421781ae04f44f985df13aa2b040028009000e00344d38501004a008c084810b16f2130c263815502d223ac3d1879f08860df43ed821700b60e8c209839b1296176c2a689df13ba276c17e85df13aa0ab40048007000a088c4a081dd0d1206fc4b1871f0e5227bc669898c84470024003800505b2264c2e9833117e226d41b289ef13d21adc5f14217827a27cc0028009000e23ac3ed89dd13b60bf42ef89d5001a269c280825f055a00a401380590446))) (q (q (ReplayFast.packedGroup 6 0x278c4f38009000e00144c984d713ba0ab43de89ad10962684540825f022a0be45708322822b275c4ee89db055a097c00f89e3001a279c0048007000a264c26b87bd13462dec00e89e1194626845408b53135a212c08a828b051202fc09f815103ab05cc13c4151888a135c3de89a117a227444e580191a3215cc2528e4b071220dc0e4413f84f208741914115803e003400e851d075627744ed82ad04be278c4f38009000e00144c984d70f7a268c5bd89e1194611144d08a8116a626ac6738bd113522ad44e889cb00320bdc03180bf050e045c252837d027e252c725838f14ea21045b0891b022a054440780290046009c38a86430cea19fc33c83d313de27a43b9863c82a3279c0048007000a264c26b87bd134611142fa86f113422f44252838d071e26a455a88f9164a111426b87f70012001c0028819002e19fc32687171192153c29783e1192d04fe4f380290046002400380050d620f4c21285b90a9e23ac09f85a10b3e035c02d81d50ce104fe40a8cef0e9e10fa08bc2f709ae1ef44d6884b13522ad44d18b7b164a011c4e889cb0012001c002856b0ada128c6d288eb027e325c08b89eb102a035c3a887450232086c17a41179396006408b85f5066a20ca08bca9f0ca9018e4ee89db055a097c00f89e3001a279c26b87bd13462dec651844513422a045a989ad10962f4459289d1139600641468cbd095215b46d2857316c22e2408b8af300c604fc64b832f005e0daa09fc9d1003216cc03dcc4f18ea09e2031c09900f500764ed89dd003e278c00689e70012001c002899309ae0ab43de89a115022d4c5e885df13aa097c4e889cb0a22277c03a82f9027e00740008451017e0a3425384a90ae60e1c1208b88803b11a426b87bd135a212c4d58ce713422f444d48bfb13462dec4e889cb00c621446d28a750076109c1c1893d1b62369c2dc84a5003a1a441fc844f10f224041b6406388d227444e58877003a24f44608062803b058400e406390ee11a400e804304f60cac094845300c504fe4ee89db000a0024003807505f2007c4f1800d13ce264c26b82ad0f7a26845408b531356339c5e885df13aa27444e580250046079416e813f1b4a29d41c1893d19e612aa09fc0050012001c23489db003e278c00689e71326135c4ee82ad0f7a26ac67389a316f6097c43b8151027e09ec0a48de082a30014004800713b6007c4f1800d13ce264c26b89dd055a1ef44d08bd11502097c4e58019051a38b40db883308a2129c0a4c56d115504fe4ed801f13c600344f384d713ba0ab43de89a316f6177c12f80bf003b007413d407593b6007c4f1800d13ce002400380051326135c4ee82ad0f7a26b442589a11502177c4ea825f004a008c14580af018a01d40f282dd01d3041c067c15502f5031626b8161107d01d6234801f13c6276c12f89dd055a00344f384d70f7a2684540828b017e0a245a989ad109626a45fd89a316f6177c4e889cb04f60c8c0f68ae1003a21d443c872b10aa00ec6d84065803e00342ef89d5004a008c00288171b22042406e8a01029a204200fc9db0012001c00285df13aa01d428389930996277400689e700ca033c07f89e1055a1ef44d18b250a0a277c02a80570052009c00f8149029604fc08c88eb0a9e111c23a836513d2031417e89f3102220543f287e91032190431e85fb0cae1d4a062c009000e00142ef89d500ea141c4c984cb13b62774156825f0781007e4ee89db055a097c2ef89d5001a019406780ff13c20024003800500ea141c4c984cb0f7a26b442589a11502007c17b81510626050c14589f304761f6c475845d0a8e1534074401f80ca01544ee89db008e001c17a821b018a0bf44f985a5003e2042062c5df13aa003403280cf01fe27844ee89db055a097c0048007000a01d428389930996279c3de89a316f609ec04c8279135a212c4d08a81025612744e8801902f60a2c1918155018a08740748c4f10f5007e2ef89d5001a019406780ff13c227744ed82ad04be0024003800500ea141c4c984cb13ce1ef44d18b7b04f6026413c8ca3135a212c4d08a8113522ad469a80570a0a10f44ef812b0b4a205440c81530e2a1d1400b815512960e9c204843302f60cac3218e3f0eea007a03ac5df13aa003403280cf00aa27744ed82ad008e00a401280230012001c0028027021205547288143027e130c26387a30f3e0df403a89f31022205438a82f102f60bd4111821b0dc626a439e87450c8233d455a894b13d2293c5cd42f180ca177c4ea80cf004600940848143001a394403a89f31022205409f805513ba276c15688f116da088e0238009000e001417a821b0e7a1d1440b80170826252a0bdc9dd13b60ab419240758bbe27540068065019e03fc4f089e7000a00240038023004a042472884c308ba23ac2a784430256276c12f89dd055a272c00c82fd0fb615bc5ec89c31382233c46d887111f2328c145828902f614b4298833d00ea223c08a40ff804a008c27d84550212394426140658bbe27540048007000a019410b899e80cb27744ed806513e60bf400689e702da12742ef89d504be0ab401280230012001c00282230f56264c27187bd134626a44d089ab135a2dd45928b7b17f62a04673884b19460a2c14480af0212041c28282dd13be07943d889e906ca1a4411d878f0f222b9c23c81a50132) (ReplayFast.packedGroup 6 0x2400280070292252c0f280010506045400b87e71c1627b40a387170be21d9c36c864d0492093c0bb81c7161222fc10a41498052009c55c41478012001c00280170002011c3c987d90fba27cc475830f17a625ec4f08e1b13aa0b4c15282351776034435e894b13c622f44ef41158e223042074c163170e170c2028436819f0d9461b879508f101ee1c3843680cb1d8c195406382aa314201ac59700b5007e41a835f08e9000600089d8803b269c52c899e801b208c5c2400193ba276c00089f305fa007401a800d1392212c08a400d803a177c4ea8023004a276c12f801f13c62774156800113e60bf401a828b015e04240aa8b531ac600344f3857513a2272c0048007003200145ef88050f221f6c595811511d623c447a8bd3119e2f5c5b68ce713c2059426689f1125e16f416c8a75128205446274035803a007c4f1800d13ce00044f9857513ba276c17e85df13aa00940118009000e001446f88db123e23c44e18bdf0fb623ac5e989e1099a033c65e401d803e278c00689e7000227cc2ba89dd13b60bf42ef89d504be0ab44e889cb004a008c00c84cb003a00d40b289f10a26146c4f089df088a018c46c88df11b62c945bd891f19ce23c44e18125197a1b845fb813f100a02bc0608a93020e29d40aa8bf280c7276c12f85df13aa277400e800113e60bf4156802500460a2c057810702aa018c4e4884b02f5018e006801d004a177c4ea802313b6097c00f89e313ba0ab400089f305fa0a2c057810702aa02fc1448b5313ce00d40b289f10a262784222851b13be132c2ba89d1139600644028b2b02f623c44678bd704f21b842528173168100d64ee89db000227cc17e85df13aa097c1568025004626844d68a8110960a2c05780e8803b132c00f89e3001a279c00089f30aea27744ed82fd04be0ab40048007000a019403d899305ba1ef44d08b1d15022f445ef880505121e443ec8715094a00744c6837d0c9200d44f5820700c501ee03284cb003e278c00689e7000227cc2ba89dd13b60bf42ef89d504be0ab40148009000e001401385130a360b643e387cf13c2277c4a084450d1201ec1458289017e06fc4f58c0f13d20d940d181470e2a20144e189c90766245c467884b024a05441f741478ce219ac1be85e70c02084c3ec89ec80f7237c46d891f13863094252880513d60df403ac7150ce10196265801f13c600344f3800113e615d44ee89db05fa177c4ea825f055a0024003800503660a2446f88db05de247c4e189ad17be20140b287910fb21c544f884a5131a0b643e7837d17d20782031c6010cd900764ef89dd13b600044f982fd003e003400e40358996007c4f1800d13ce00044f9857513ba276c17e85df13aa097c15680230012001c00280270a3614444c982dd13c21ef4105844513421ac458e8a8117a2252c40282890c92129200ec0750a39000600f89e3001a279c2ef89d513ba00940118009000e0014000801d00c6237446f8d35123e01944f0807b088a1334188831300b6037408481070a360b643e387cd0f9e277c4a080350d12051c406856b083e309441841478012001c00287150cba005c12884330ed9019600085df13aa144c032407b82920034000801d0bbe27540128023028e042403d8106828f052402a806305de26b4002801f13ba276c1568a01028e2044111881480f71f1c3e6880f00f620420a4c06311be247c00680050012001c000801d003e278c2ef89d5004a008c06e8109020e132c289851b0f9a27844ef880f1022111406b856b1011018e00680050012001c000801d004a177c4ea802300c6041c08487c70a360b644a0868913be144c4f087cf0f9a132c4ed89dd003e278c5a9825f055a27444e580290032009c08b82f706220c4c145828900b602fc0df81bb080227ac53a8c0f13d235e454d411793c211140048007000a203c4088715084615ac03d80d700b6252c3a68b7e80f7011c00380550b42052c2b482f50fea1b8c10d40638002001400f80dd1402053440b8810803b205c6c84001800a002400389db003e278c00689e70bbe27544ee82ad004a008c4c984d70f7a26ac6738001003a267c461854d00c604240aa81490b79018e00080050012001c00e899f1186277400689e71326276c00f89e309ae0ab43de89a1150226b4425811505ee28046b2401d800a002400389dd001a279c4c989db003e278c26b82ad0f7a268454089ad1096000408a801d17a2268c5bd825f13a2272c03d828d197a018c6d2827b0132226413c407b803e278c22280050012001c4ee800d13ce264c4ed84d7055a1ef44d08a81135a212c0008115003a2d4c4d58ce717a2268c5bd85df13aa097c4e889cb004a008c00c80af017e0a1c084811702aa24bc2de807b14e904564ed85df13aa097c4ee82ad004a008c14580cf815e033c084401d93b6177c4ea825f13ba0ab4012802305f22b847178329015e204a000c9db003e278c00689e70012001c002899309ae277415687bd1356339c4d08bd11502177c4ea825f003a278408a81e505ba07b400082f903760a22000c9dd13b60ab412f801f13c600344f384d70f7a268c5bd8151194626845408b531356339c59289d11396006453a8d19189e2a4c00081b707e60a2414681170b7107b622284d7004a008c2b9892f19e638620a8c19f04f1045600f800d13b6)) (q (ReplayFast.packedGroup 6 0x244bd80d106432564189c2c113390c462b5881084ef00744f48009000a001c178894b0bd22c945ba89d11396006433a86c10d8a005c4ef836515ce186c11087ab0dee1c0c4bd819d04ee11f423c854d18761fd462a88250ab6279a178c0010046009c3578e2a8527000402382a484b72d5c4ce4257803a27a42f489ad109626a455a8001008e00a40118009000e00140138211041a090c12b81b30ca20df412c82a501a203344f1805b070e10e472a42598002009401182f705422e2c19342418002011c1538673015e0df41d189e3088a12a211fc1d7137a08dc104423b96ae277211bc23704b505e6068850116f105ae1878814803b1ec400e414d89a21ef208ac315062e016a088c16b0bc500760148027003a27c408889ef0e220e52088c009000a001c00e89f10476252c70589ed0052009c3ad8717022218f437b814d13ba08d408a8940829b009c01481110c7a1bdc70589ed00120014003801d13e208ec4a5871700020b544a089dd022b1a0c12881150ecd044600e89f1047605e417b8e0b13da0024002800712961c5c4bd80010cea1aec35c894113be053415582d70f9625644ee8251022a1d9c3b686f70866279c47f87f5013e13a40888323109624c20a6c007003a27c411d81790d7608f435c89df001200144a086751c1627b44a587170002011c153814d047e279c21989dd04a204543b6423f904a1f5427f851901b104560038005001200744f8823b02f20bdc70589ed12961c5c0008985163a0c3c4f98115100108f611e81de847700a40138c3e82f327743ad8e0b13da00744f88001005200240038005004e252c38b81790c7a18fc37b87a3047608fc16a8234847f06cc0048005000e252c38b894103be0944341823f0ece26245388a0b14fe27ca11dc75b000e0014004897b0002011c15182a905560b5c16a80af12b2250412886830ece262453782150fa2244c41289e113ce372c272809f12c108560048007000a132c10a803912fe145428789e713c2088e0b1821b813e03ca10ac0f501ee027c0b1820791fe279a0bcce0b13da0024002800712961c5c2f889dd0eb600744f8897b0002011c33a86bb0d7225044ef8251057e05e40ef82a305521f3c16b87cb12b200e41038057029e03540a0825912ae278c4f384d9070e10cc5df8d1c840f0024002800712b202bc06c816b15862784274809f01ea220c4438b251a6a1db4212820682f327740038005001225ec15f825113be19d438b875b0002011c02c805504b205e415182a90f9e0b5c3e580af12b203640b5803915862784274809f01ea220c4438b251a6a1db4103c43313ce04442f2417980aa001c002800912f60afc12885f1000206cc11f820702f20b5c4ac803903f622bc5748a0b101e27ca0bcc001008e05e415242078e2e209440b89e713e610cc50583b50ed905e60578001000a1f54265817913c603641c38b21151611144f041798996001c002800912f60afc0008d4f158613fc4ac89e113ce00e404f816303f629245b988b6828f08fc0ef401d840e0bdc0bc89eb004e00a460786a313be002400380050d3e005c00e8941028e1a1c19887c3135a212c5e489dc840f00a4013817913d617e432086f7181e1a8c4ef8009000e001434f8017003a250434382070e2a051c0048007000a0cc43e189a91a6a1d9c128899c842714fc1f54207840e00a4013817913d617e460786a3003a1edc0238009000e0bd4705821b00b208e4339817b0749081e014802702f227ac2fc8641181e1a7c0048007000a00744a081470d0e011c3d48207102a27cc3dd89a91a6a382c37b8009000e001400b89ed0e321d9c12889dc840f00142a08a1083db06cc15441798012001c002801d1282051c34387b70052009c32289dd02f2005c12887bb135226b469a8ab5109607b437b86410c7a179c2fd86cd13da0eac38b86fb0dfa1db4325864d080606f44e889cb06560c8c1498131086907b60048007000a00744a08687028e1eec4d6884b135234d44ee8179002e0944000828313a2272c3b3832b06461c7c39087230262217c473830882f300a40138d9b0012001c00287a302f2132c3a08913134e278427384e312fe279c35a8d5482f327640048007000a00744a081470d0e1f0c2fd89ed0bce1914000817913c6081c4f9830f03d9081e4d08b1d13522ad44d185fb13da179c4ee8009000e001400e89410d0e27444e580190e52045440087ff193e282c180849f081a0e3460682630de107b640c8001008e001c40788110cba1d0c0a781e183be0aa20bcc1790e2a1ca44f981d51032203a0eac30f000106a63db800103660c3c0bdc001008e05ea0bcc9a9156a1edc00080470c9a06cc0bc817b85460aa406882e082f3268458e800105ee0d4c0a4c30f13e5051e16389d8822b002400380050fb2382c4c6401d8012001c002899d000e0014004897b00020b0c0a384cb022a0b4c4ac84eb09be007208ac007000a00244bd82c3028e00240038005022a0cc411a86bd12fd051e3de89ad109626a455a89a316f6002400280070292252c0f2860d00020a0c4e580290032009c0a386f70c8218f460885e70bf619d435e801713da277c37e87170c9619341c0897b02ee052c0e388a9114220cc0d4826304f1052e117814a82ef05e40ea414b844a0c8a0a3c7bd13522ad469a89a312ee) (ReplayFast.packedGroup 6 0x256418b82a5054e0bdc0d9836d12fe1b14356823c86db00140048007003a27a40b1809f06da29244eb82f10d82252c00b848d12e6212c5d7436d94de23c45d7431782c6027c3d5801d13d208ec0238009000e001405780f3110622045ba8b2517a235dc4d385030966277c3d483650b7e179c2a68e568203001400380090f56066c3e986750faa16bc4bd801d13d201e44f089dd13a2272c0128023003209dc28d810113c6277c083857506ca02bc7388d770a9a15642ad893512722f5c5ba8d3512a60a3c3fa80170dee10cc64387650b82093c124872502b620f20cdc005000e00242d7897b003a27a403c89e1004a008c41180170336278c222831713aa0c8428d81010f92277c083823506ca1a3405789411aee24d45ba8b25190211e438280990b2204a423a4321804a008c2dd43178336278c2ba807913c211140048007000a208c00b897b13ba08ec04f8163062e170419080f31be635da190c009000a001c219897f084a15d44bd8001003a27a40238029004602bc15282a705ee06cc5d788f117ae29c4252848d06fa27ac35683d2862f01e44f08007000a00244bd89dd02c6027c000823b008e254c4ad8a6f109603cc05782a5062b0bdc5d7419b8012001c0028823002e25ec000807913c2277411d801d13d2011c13b8959013e058c0cd895312b629bc538884b01e602bc15282a705ee06cc194848d04a227ac17889d6833727740048005000e09dc4ac816300f227844bd809f1046005c00e89e9047600a4011831503361704212843312fe140c1ec83d10d8a1ab41be89411296068c4d7871f12d62ad45bd89c504fa1e4c3ff419b808e0004002800700121eac03c89e10a9e23ac22e87a90a9a277413b895902c625ec04f8823047615ac2d885470a8a0c5c44380f3015e0a9426481190616066a18bc009000a001c13b8959002e00744f48bfb156a0c5c28187c913be08d41b2868d192a250218bc01d13d2002400380050fae13041be8659135e252a18ac23b003a27a401480230012001c00285bd0b8615ac2b78425086623ac4bf845d0a060f641e884c30d5a0df4057894b01e631344d7410b8f3230a203cc9dd02160c5c4f980790642279c4118314864311a447f43158012001c002801713ba042c18b89f30662256456189e302c615d45e988eb062a16f42e0854d0866230c287897e862b1134000804712a6253c5eb8b1d094e05f4057832080f3002400280070662256456189e30f5e25ec11d87d50fa6142c28789e713be058c2ba8079002e10cc2e08953062a113445540799586278c4f3857502c619d43d7823b003a27a44e889cb0012001c00c80050d821a9c4a0894b034600e41c3836d0b7a254c5378bab025a0c5407b81f918f636c403c8e6486db00744f485e913ce15d401480250012001c002854d0932110c65887f50e521c344c6431780120014003810b0662256456189e30f5e25ec4ee823b02da279c0b1881717a61f543e988eb0a1e11342b689df062a254c2de85c10a9a10cc3fa89ef03aa1dc440743158cea00744f48009000e00145d58bd7184a27ac17886a712822f3400b416d8f5e142c40f87d4821705b408585671565042e0048007000a264c11d89e30f7a26845e88b1d02da042c000804717a623ac2268035054a02bc50184a702de14f201ac0050012001c5e988eb00020bdc0be89f3062e05bc18a803482fb1f6c2bf880282db002400280071326042c4ac89dd13ce05b40be432185ee0a920bec007000a00244bd823b003a27a40008047054a0a9c17b8baf11e22db43e18c830d2627ac0eb89d682db279c0048005000e042c4ac897b13ba08ec00e89e90002008c013816d05ee0a845d788f116da1f0c33a869310c905b60028009000e042c4f38143134e11544ac89dd02c605b44d58ce70f662f4c489817d11d613dc25b854d13be16f42e1825b8ade10cc4f989ef103220420b6c23b003a27a400080470f86320c34989eb137a275a0a1c0af000e0014004823b0f7a26845e881428217001c002800912f6277401280230216143427d89e713c605944d08bd10202041c057814391560506226856d094d04060008047020205b40a182a4821711a40128023021e042c0a08ac102d908ee0048007000a08ec4cf832104b6264a19ac2c313b90c861558009000e00144bd83210663000401280231642144c087810b118605042eb816c84ef0e24000423b8012001c002897b06420cc44f9827712d624d411d89f106da0cd21c4c50713610db6003800500120aac4bd8001004a008c4ee82bf13ae0e241ca4335800e001400482ab12f6000400e89e9008e0a9415180af01a206cc4f189dd057e275c178894b066a123436089ee866309dc49a8007000a0024155823b13e225ec4ee82bf0582275c4ea82f112960db419881470d8a25fa1b6c001004a008c18b83950542041c1b6810a872b008c0138209041a1b0411b4147803a27a433d85e90002011c15282a3015e03440d989e3088a0e1c54540d7800e035c0a343898542041c085814306db14640b64277800e0014004897b04ee2e444a04277847627c41558277046a0aac19ec7ab15410cd622280290046002400380051aee12a44f3837d070e25fc28a83d48663011c1558001054a02bc19889e3066a0c4465e4335903a08d2198c0010556011c1528007000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c000894100f208ec00e89e913260b8464189b5134626a44d089ef16ea2c945bd8b55163a200c400856b0ade1c5460b89e713c210e411b878681ab00143228055023a0a4c4ec8009000e00144a0801d13d203545918254852700143228055023a002400388eb003a27a44a0867d00f208ec00086f712f603544698b7b165e268c3e189f105ae2b0c4ac89e1013e111c23b854d0a9e1eac3fa882513cd03560048007000a250403c823b003a27a400081a301aa08e616b8ac3052625620f0c01d13d2274400c83fb06be045462a40d58c8a011c003817b03be08e417a40558002011c003805501aa0782149c9e1051f027c1404259889a0db20b5c09f08f21e6413d414f834622943cb8ae6828f00744f481a30012001c0028c810c3e368c37b85e70bd627ac4c6873b18e219ac1be81b3077e07dc21282430f0d045e1ac85ed0c3d04564e5801904c60984546410196f638da03cc07913be051c4ec407993ba002400380050202264c08b814f002e08d44a0823b003a27a434587c3135234d44d6884b13422f4403c89e10002011c12c89f30526278c222816b06fa12a414780af13d60a941ce811482d700240038005002e00a401183d307aa109471f871502d6045421f85d9101d05ae000841502d50a4e0048007000a005c128802900460a4c1e983d5084a13f42828e3f13ce10fc4ac87151be210544424293803a27a400080470012001c002837d07360e7c08a894b054606cc42d425993ba002400380050202264c08b814f002e08d44a0823b003a27a434587c3135234d455a829306fa09644d78d51134d0a4e128801d13d21a2c01480230012001c00283d3084a1dbc71f86f90e2a1c7c4c68be913d5096603c89e1088a002400380050202264c0a78017047600744f4868b0f8626a455a89a117a20004023837d135e12a44f580af073a08341524115822a0002106c001061a0c2c02d4147822e002400380050202264c03c89e113ba08ec00e89e90002008c013869106ca1f0c4d189ad16ea2c945bd884b0292275c10681d70422252c12185e9186e2b9c0ce81a5047e027c4ea8259028d0a3e11d801d13d2000402384a910b602bc5f34257803a27a4212843b13be0d946f5414f8002011c12b89f3061e2064152880f1022053c32e4257800e0014004897b022e04044c9801d13d201e44f089dd047600044e889cb0046006401387bd134626a44d68b75164a2dec55a884b051e209c149870d062e277c348814913ae08340eb821113d606cc12185e90c9a095c399885b06462b9c39a895907020c040ce8b891c5220d218bc0290046002421d8d5507a61e0c210873b07510a4e0038005001225ec147801d13d201e44f0823b0202264c3de89a316ea045c00080290046009c4f685eb05261bdc61b8ca712fe275c21d820d03ae0f4c0d9894b06fa216a149c007000a00244bd828f104e01e44f0823b0202264c3de89ad109626845e889a3164a045c4ee8001008e0a4c18b82a505ee0c34185832300b6090c5c74317904e0024003800506b623ac2b183170f3e1fd21adc0af088e0d6c4f1836d8afe129a1adc01d13d200040048007000a355406889df1a5e256218bc001000a15142b5858f023e280a149c00907da107421c8782851f01e44f0823b0012001c002810113261ef44d6884b13562dcc4d08bd113ba279c14780af048235dc4f1428f93ce27740008047004a008c15282f7061a2ebc65c4241800200240038005015e03441118958822f276411d8009000e001408089930cea1f0c4d48bfb16aa268c5bd8b2516ea00744f4807913c2272c00c811713de08dc4eb86c30d56277c4a583650bd2186c5738221033a08fc04c809f014209041fb83fd06b60f1c546884f007509064e889cb00322a4c62a8851151a00ec1c083c2847f2dec59289d11396006423c847d0f3230ec1fe8ca318a908de33a801d13d2272c0048007003200140d1814912fe1aa44a582551b460d9c1af819b04c60984546828103a700744f4835f06ce068c4e889cb0032027c6ff8d57043e07f20cdc01d13d2068c4e889cb003209f40a8809f1aad052600e89e9034627444e5801906ca2b9c6958c810f2a1e5c2f785ed07fa11e46518151151d045e11d8009000e001408089930cea1f0c4d08bd113522d544d18b75003a27a403c89e113ba0004023875b022e250436481a304a22c9c0fb898d03661804151830d0616016c3a38240822f1d6c11d8009000e001408089930cea1f0c4d08bd113522ad403c89e10002011c08b894b02920a4c151801d13d217a400080050366074c326848d0e2a27cc40a856b029e047c02d85a3140505260048005000e1d6c08b894b13522ad400e89e90002008c0138237041206cc2468148822f00040238023004e08fa080c01d13d201e44f089dd047600040238009000e00144bd810113ce1eac41287d50fa6146428a84ff0cea25644ef89e3013e0d942228479124e24b45748aad16aa0a3c00b8bcd13ae0bc44a585e9070e38cc4d789f2820301e42d7810113e6066c4ea82770642146c4f189df0f56205c3e98675102e1eac000830f022d066e08089f30b5e00140008079008e037c0ea82a50f56205c0cd87d5102212dc28f419b8f561f542818a03102104060038005001225ec000807913c2277402387ab03361f543e986750202) (q (ReplayFast.packedGroup 6 0x250433e85e900aa278c4c98c8313522ad44d08bd115f626b442589ab16e62d544d18b2516ea277411d80ff0ada15dc475845713c2035c4ac816302f2128c07980f71916027404a81d281ff0164221801d13d200240038005128219f42f4805513c6264c64189a9156a26845e88afb135a212c4d58ce716aa08ec01480250046129461284a706fa0e344bf80af01fe267c22b88eb0336275428888c307a204242a68425166d066e00e89e90012001c0028993128219f44ee85e913a2272c00c8163170e02dc05985530aa2303432681ef1c9e20f207fc009000a001c00e89e91326320c4d08bd100aa278c02c8443184a25fc252837d0b5e26ac67389a916aa268c5ba89dd0052008c23480d712b214840b18b4907a1016602a89e30012001c002894113ba00744f48029004601644f380ff08d211140cd82571326320c4d189a9134226ac5ba8bfb17a2339c06b89590a42058c088897f051e129452585c0851f00240028007003a27a44a0805513c603fc12b8993190626a45fd819b13462dd406b8959022225fc23480590a42279c3228029004615ac2ba856d13e605e41be83d107aa1b243c087791019095e02a89e301fe111402c89e70012001c002894113ba01e411d800105ae25ec4ac809f02c608dc441893512a229244bf82410aea27cc0ea88170621090603c8029004612942e0837d084a0f443e783d281ff01644f3805513c60024003800513ba01e40008029004a267c07f82d70f5e256424c891302c6153428789df070e2f4c475844d0ada33dc25240ff800a0024003899f00b201544f18079003a27a44c98c8313422f444558009000e00144f3844d0ada30944bf813d0a220b8202cc0790012001c002805911d603fc4cf824115820b82120c50b0f5e244a07fc01d13d200240038005128219f403c823b0002066c07f8967155a23544d487c313e20b5c4bd89590473068c147419b803a27a433e8079047600040048007000a22c45aa89a90f8627c416b897b12b2027c11b40ff803a27a40048007000a25045528009000a001c06b8959003a27a402a89e3089a250433e89dd0bd2191403c823b13a2272c00c8da315ce0d7c4bf823913e214544bd80ff013e109421d8237002e24d44b5898704a22bec0cd81f70eda303432480b3095108e606b80790f6e0b820cdc0b70b0232f206bc01d13d200240038005128219f42f480790476000416b899312f6320c65381a31346368c5738b7b0335016600e89e90012001c00289410cfa17a403c823b000201644f080d505ae264c4bd8c83194e068c4d189a916ea2dec11b8b551b462b9c06b41ef849606840fb41ed80aa278c00e89e90012001c00289410cfa277411d89d11396006407980f7013a02540e9832903ee08cc0cb8e4a83a700744f489d113960064125824503de36341f7417980aa278c222801d13d200240038005128219f42f48c8313522ad44d08bd115f6268c5ba89ab047627444e580190952216c32580b7016606f46068a7506be0cfc48d861b07e21b4c1f1411d803a00a4011811c81ab0024002800712b201544f1894100f208ec00e89e912f60b8404f8237122204444bf851501a9044633e838706ca370a06ac23b13ba00240038005128225ec4ac809f046e261c488807905c201544f1801d13d219f432280d5002e094407f84250eda1c5438f89f30b262a2207fc029004600241ec83d10f960ea4507805702210356014802304ae393202cc5611186142c28682e080ab01e411d800101aa117402a89f300b2279c2c78179001200140038959128200744f4897b05c22b0c27f89e10986130404f80af06fa08dc441896b01ea26bc01c89ef1c4625fa02cc05513e6035422e80010012001c002894113ba01e411d80290046016438f89ef12f603fc4f882d7158625644f08163013e08dc4418951048229244bf850309862dbc72640ff803a27a40048007000a25044bd81a30b5e19f42f48079047600043db8c83194e0b844d189a901a203fc5ba8b2516f62d544f08da30292066e11b80d787f60d7c0e981150335016606a80590b3608342d78e51003a27a40048007000a250433e85e900f208ec0008025004625ec06b81a305ae034407f8109132627842828c8313be268c5ba8ae680b301544f980d508ba000400e89e90012001c00289410cfa17a403c823b00b20bdc106829b09920df41cd864b12da277c55a89a90f8627c416b8ac312f6256466b89e080b30004003864500f208ec02381ed00b2077c15480d101ad07b632280d500f208ec06b845d000200240688db3099214141d340d7800e0014004897b000200744f489410cfa27742f4804712b20b8456189e1013e08dc441896b048207b4326405581aa000400e89e90012001c00289410cfa2774322823b008e0c3c2ce80551022205406b82a901a2256440d89e7047208ec4788b6d0f86205c4f842398012001c002894102c6322c192825105ee27bc02a865d102904761e883d508761b2206ac0050012001c475801d13d2250433e85e900f208ec00080d505ee0c3c106830b13e607744bd81a3023a2b94653896713e2235411c411d800e0014004897b0fb6250403c823b00021bdc08e82d7158625644f0809f046e270440188010ade1c5438f89e713de20a45ad4237803a27a40d18b06823b001c002800912f6) (ReplayFast.packedGroup 6 0x3dc4d389df0772115409e85c283a70024003800505e223fc4a08bb513cd066e4a988f1000a00240038059133e04545e988eb0f6600744f4805513d608ec4e889cb003205741788ac311fe00344a089e313ce143c0d18163175e322c2b689df0d12089c60385bd007224f430e855312ca31545b98da90e55057647880050012001c02c899f01be1ecc000805513d601e411d804700520094011802705c2075c355820b04860cac191815502c60bdc4f382a90ace209c24c8e070f46280c33587f50ee6178208ec68b0f8504560028009000e267207fc7b30f5101660048007000a267404f801d13d2037c02a89eb00f208ec01480230012001c002805901ae23445bd8aad1a6a2d5447789a301fe2504170824b023a322c0a789e712fe145435683d9084a10ec0ae801680b3027c00e89e9047601640d18bb7047601544f5809f00b201e406f81e505c2047408a8478829f1a541b28b2d029d047600e89e90346002400380050f32111413e89a711a2075455688a513bd045611d809f003a27a402c81a3160e23bc441807901be0794170805513d627444e58009000e0064002836706ca0d7c4bf86ad022a09f44688aad03aa278c61e854d023a31540cd85150f9a1f1c4f3816301f203cc0598a8d0fea17bc37b832b03ea18720cdc09f003a27a411d8059034601544f5807901be0794170836706be0024002800706ca25fc356811504fa23445568b07130e22c4014802307b210940ae819b13dd057600e89e9034601544f5823b0012001c00282510d1e2c9c3b681f7131a1c540d98d98823b08ec04f801d13d201640d18b0711de01e406f81e505c201544f58009000e00140ae81d3023a0caa0eac6ad0052008c1cf850307a9074e2ad89e70a2a066e3d5800c822b274400c8799022a11dc62a855b13ce209428a8ba280b301544f58079047600040048007000a275c16a899301fe268c4d58b7300b103fe0048007000a000403c82d5132608ec3de405993ae027c00e89e913a200a40118009000e00640028b2516f6066c13e8ca3033a01641b3836506be2a4c4bf80ff10a21ac44d3802b073e03e41ea816309fa279a02ccb2516ea00040eb801d13d200a40118009000e00140138479047e1e54222861b186e269c33a868b12fe0e7c10583d313de1df43384055800a0024003800100f201544bd89dd05aa264c169895900b2278400e89e90476079464189a3164a26ac5b98b7b013e035c70d819b813e00744f489d100321e6423c836706ca0d7c08a884f18aa00ac0ae80f881ff27444e5801918aa2a4c546885101661dda06bc1a50501016600e89e90012001c002800100f2015416a8993190626845e8805913ce2f4c47580d713be03fc4f1838702f311342b684a481ff035c4ef80050012001c5e988eb00f2000402a82d312b2277402c89e702c600744f482d51326320c4d58ce708aa03fc09e8b870b8615ac12d413d805200942a687b3093103fe02c89e7003a27a40048007000a000403c805505aa264c64189ad109625ec1698959062a277206bc009000e001406b89a708aa13dc09e40d7800a00240038bd311d601e4000805505a625644ee805913ce058c00e89e905aa264c64189ad109626ac67389a117a225ec02380290046050c226856d094a17041be842507a6080c1488bae81ab0e9c2644059803a27a40048007000a000403c805505aa264c64189a117a226a455a89a316f619e44bd82d312b207942f4823b050627444e580190ace2acc46189e30a12277c1c3885b0c9608c47148177038e22a44568833089e38b457d8c250272013202ac0d701aa081c0028009000e016406a899f08ae23ac00e89e9128201e400080d712f6068c16b8959088601544f1867d13ba08ec4e889cb0052008c00c81630ada03fc5788141094a309405980b706fa0e344bf8c0d0482143c4a983d517561afc0fb811d84a2005a07fc0050012001c02c80d5133e115c475805513c615b4000807901ae0b5c4ac89dd02c625ec3cf8941003a27a449a8bd716ea254c12a85bd0dee153446187cd0fe903560048005000e000403c80d705ae25644bd8059088601544f1801d13d2250433e89dd0bd208ec234809f08ce08dc06a8883122224d44a8896b13ce04440b1897f01e60904251856b0aea192c4f9871503aa205206bc059088601544f18645003a27a40048007000a264c64189a117a203fc4f380d712b205e42528c2506fa047206bc0ff13ce00744f48009000e00144c98c8313522d544d18b7501ae2b020bcc0ff13ce002400380051326016402a89e313ba191406f817902ae05740cd837d070e04764bf811d0a12278406a846683370164221801d13d200240038005128219f42f4805513c6320c4d48ab513422f4457d89ad1096268c5ba89dd0476000402389d11396006442d84a9036606f405780b314ea0aa460682f70646092c0f38a9306ba368a0bcc059008e00744f48009000e00144c98c83135a212c4d08bd1088601544f189dd0476000419282f702f2216c25481b3015e0aa20bcc01d13d2002400380051326320c4d6884b047601644ee832502760cac07f89e70886250433e85e900aa278c4d48ab513422f4457d89ab16e62d544d18b2516ea19141be8387094625fc07b811d03d6142432681ed13c103fe02c8443003a27a40048007000a))) (q (ReplayFast.packedGroup 6 0x1262031c5110211016e425832a8097000402540598b0e0c0440240578aea16e202ac81b0fe9011e1b3835f150900a657d838d07c60cfa012c5e9002e00240118024804f12a420684a680132b944db8008804b303453a81f7043e2a4a011c1bd1a4a193200ec0b7094e04cc0794019894e018c0794017834200260cb8a86800f0674130827c800b068c5ee400193b200642658009000e001400082ab066a27c400b89d50662278402a804712fe279c4ee82bf00ae275a00bc009000e001418940018032132c0008029004a008c0048007000a009c00b899309ce13ac27184d112fe27544f389a701a2042400e89eb073e131c2e883d0803b00744f48009000e001400b89930032009c27589d50002132c26889a713620b4c4a0869303461eec4d18b75046e11c46d14017804e006426580010012001c002804713ce005c4eb82d500aa25fc02bc52b0d8a08d2023c0010012001c00284e5099a27544d382d704ed005e00c84cb002e1eac0234055899600040048007000a13a42678d5b13a9011e41287d4802f00744f481a3004e00640008009000e001416b895913ba13a4269809f12fe269c0ea894b046e19f43d588b111de209446b801704a207f4077832a804f00640048007000a267c26588c30012001c00287b30ace29644cb89e313e2132c00089e709b2275416b8320803300744f4800113a2272c00480070032001411d8079004e275416b82d3132625ec4a081a30d261f0c4d189a116ea23e458e8bd100ae27cc02389ed0bd61f64653870100aa267c5608bd3042e279c4758a5113c6123c0a08803089a1b4c09b85330a5a048c6dd405596ea00744f4861f160e11b405081e10de1011e00e800100f2009c4ea82d305ae01544f58601008e0a6410687470ce619ac1ce84191cd21b3a023c0050012001c00e89e9000201e401389d512f60b4c4a082d7132608ec34987c313462dec5ba805513d6045402c80730dee0f9c066805b008e2f4c4cf40cd8c021d2414a404780aa27ac000802713aa00240028007047601e44ee82d7132600744f482d312821a4c3e189a316f62c945ba897b029225fc6d789e300ae27cc0d189ab19ce268458e89a916aa011c4e889cb003204ac06681190552054c0d9815502d207bc0fb895f0502279c12280a10aea28e2039c01d13d21a4c0d18e3680b30014004800711d6000403c802713aa0b5c4c9805713e608ec00e89e905a6250434987c313522d544d18b7b16ea25ec0d189dd050209e43cb8ca70c3e01cc2b7857f13ce269c560817b014201640f04073803a27a40048007000a000403c802713aa0b5c4c9897b00ae27cc16989410476068c34987c313462dec13c8797194e1bdc3cc828100e623ac3ed89dd00aa27ac30089a1163a23e44e889cb10061ffc18082ff0e2a1bb41ed83eb0a5a14cc2008129160104560028009000e00744f4800100f2009c4ea897b05a625040d182d7132608ec34987c313462dec02a89eb0c02015c4f989a1163a15ac08a88eb0fb61ffc38a82790f2e329c37b86ed08360faa08ac56b0012001c002800100f2009c4ea82d7132600744f4897b05a625040d189dd04761a4c3e189a316f626845e889a916aa2dd4023828104f22f4c3cb89e1194e187c08f80a103c20aa402cc1b303dd015e000805513d60c3c02b89ef10322d4202bc0050012001c00e89e9000201e401389d512f60b4c4a081a313ba0b5c4c9823b0d261f0c4d1830f13422f444d48b5516ea01544f5804704a22c9c0fb898d036606a430087450ce60aa44f1881506fa02bc2b584aa804f009c4ec40358e8a203a013c05513d608ec00e89e90012001c0028059004e069402b88f113ba00d44f685eb0e0204544c9815d1952005a08ac009000e001417888ff1282279c1258c8a80af00240038005133a2db45eb88cf175600744f48027034a0014004800700b2267c02a89eb0476035c13c8bd30f661e6447587bd13e20bc456188ff1282278c4f3824b02c615b40a08c8b01c623d40fe8ce704821a22013c0050012001c02c805513d608ec08a8027076629bc5d5812d16da33740028009000e267c00e89e905e223fc4a089e700ae005c3478bcd12fe143c3568dca80af058c00e89e90012001c00282f11282068c56189e30f6627444e580190d4e0034287821513be1a2405b80391492051c6d881f903fa026c1b182251079009e0028009000e01644cf811517a623ac3d9801d13d2254c01a89ed004e1be437b89ef02ba2b0c47f882313c6279c0b1856d116900d64e188f1000a00240038059133e037c3d9800100aa27ac02386010f5211544f18057027a0aa417b8baf006a279a09ec0df00b201544f580790002075c0ed82e103ba074c4f7870d0e761a9c411878480af0014004800700b2267c023805513d6037c3d986010f5211544f18bd301b2280c02b83eb027a27c40e989ef0e1a1cec376413d815e0014004800717a623ac11d87bd028626844f38bd102de09644f94027803a27a44f685eb138623c40028009000e01644cf80df022a2f4c47587b300aa27ac03c823b004a066c00b871303a6264c170811d134626ac5ba8b730c2e009c4f385671c0e278c3fa881b13e615fc6654027800201544f581d712a623c40028009000e01644cf823b008e008c0138163175e0cac17b82430552082c05781430d62) (q (ReplayFast.packedGroup 6 0x14c02785ab0cf217a4322806900ce017402889cf0f6e08fc50b825705320a44120809100160b94057810d0556001c14a838d070e0e3c4468a2106aa1b5430f81a314320b4c109802d14390b9602c8a2909ae320c4d08bd113462dd433c85e900da01ac2558a9d111a1c5438f8355172a28c214cc06900ce110c0a98c25094e223451080af0912018a148c5e90522187c50d8a290bd219143fb849d033a068c50c8295070e288436a86c310550a565e88b1d13ea01744e784a5095619440ee879108a2113c1188733172e20d4149c13717110a461aa828f8f66124202cc0591c0908fe06f8a2b190626845e889a3164a1fdc24e8051009e014c51485ab04ae08fc1488355111a1294226828e8523037c64189a316ea19e42f48051009e014c30f825b051f297c13bcdbf148d096e64189a117a22c744d186790bd227d402e89cf0fb611340be8259091e1bc42528233016e02cc0ba8e4a84af0144027805314461114252888d06aa0dec44f8475068a09162a782438a8a297a11fca2b047e09063d98494847f320c4d08bd1163a19e44fa805d00a2013c4e780530886116c22b845902a6129c02f8a5f016e02cc0b8817d091e08cc725423d893a085426884df09b6288c50b8a211436287c3fb8053009e01a403685dd0b5a115c4d18b7b16ea01ac03382c30f6637642488091014e0d541b7805f046e064c0d18a190d6208ee0e8820a846f187c3cb827c80b3085c33c87b700b108d61eb8e4507b101664d08b1d13522ad44d18b75143e17a4306806d00d2019c07088270bba28c42b5871f091a26bc402837d070e223417e8a2106aa0f5c30f817313422c744d48ab50c8a18344fa806d00d2017407088270bba28c4364856b0e3e12344d781e5100a01641c782ff009a22b40e342178cf20856028804f00a61eec50f82c30015084e33c87bb10b626a41c38ab5144212343618a30841b1e644fd42078f22139c66641f5854e08f415241ed9082260a0f0cae917a2077425284ab0e661e5422784511ccd07765748bd11be9076e26e8ce883ab1be461a41d388aa1ebc27c8490819f139c06740018cd619a41cc81d9000106a63098e34834f298455f8616833f097c1568288833710c42ac8056833305842ad85bc82db06cc35d8a2b0d5e28b43628a210d8228c43e7867502da1f143e486c10d761c4c357805100a62a24407830f03c600540c48609030e1bd410987a882db1bdc38a85e90c9a25ac5388b751312186c1b28a2302da32220c7c06b00ce082c3e7820882f71bdc37c87f5145e1e743cf82e705ca151c40586ee827b206c09e416f82ce30820b4c9f500ba273c5a68a31064a0cac113815d849e20f20aac32f1ba5054e028804f00a6110c22b84a50ada297a0a4c35509e21f0c4d6884b02c631d44d58ce713422f4423489f500ba014402789cf00a60cbc0a480910932116c22c845700be297c0b8856d1ad6367c6f08dfc82930cbc27887c313562dcc0b189f5139e03cc07c84a301660ec46b583f906d223f44818a8d10ae065c015414786aa115424c809101f2376c1d88a20827f1d7c195403f89960aac33a87c313562dcc4d18b7b164a07941d5812b142e14141698a25027e287201bc60d0556132c036806b00ce00dc0a38a2d0bd219e4641885b134626a40d98b75156a082c3258193035e00fc38a8ae5030a1bdc3778787136628c20a3c2ab09961edc3f78a31023a268c4d08b7515022f444d986010e8a2e4c3358b99144a06cc50e82df04be0a2428882f7144620542228e48806f0aac265837d006e28b43f78a31023a268c5ba89b30c021d14334403780ce01b41be83d306aa183415584cb00d617a433c8c83134626a44d68b75156a212c30d861f0dee064c548820b147e06cc518864d0e2a1d7c539837b0a22069c50b4001800200da0a1c00114a904fe0b289a115022d4c5e889a9156a268c5928b7504be111426589f500ba273c33a86b10d8628b451885e915f626cc43686d1027e0e345e382f914ea1f7c2a78bf100f2257a09fc5e902ca26a455a844513422f4457d8a8116a626b442589a316f62c9412f89f500ba273c32584a910b61c8c14381c3027e025a095c9f500ba273c04f8163000e035c07c8d7310a200aa08fc9f500ba273c1698a1d143e097c06088c504f22e2453a883503322a4a00cce0513562dcc4d08bd113462c9422284d118c201b4034806700a2013c0298517142e027c61e84790a9a0d5409e85e10032297c2b580b3094a047c6634119944e04f451485590ab611142688c61164a2dec0918479065e04646308e2682472c94656844508f20fe419783550a9a25dc5bd838707060d945168a2b0246389c095413d80da01a4647412b93ea273c3d887f50dee1c3c13d8a2f0f261e5c12f8261143a20d4187891d101e0f7c38a86d6824717e44fa805d139e155c3d8827b0502098c1308193106a18fc42e86a5033e286208ac46913fa03bc029804f00a2297c226856b18c2132c24e806d00ce148c50b809f022a129425380b3023e0f4c1aa8b30823f027c1d5844d18c219d43df8a0d134615542ab8b2516f611e4197811993ea01744e7827b050209840238a5a822b01b40338935123e2c944d584790f7e0d5464d40ef80a6013c0288a5f089a15ac63084cb06fa385425240cd8f4e15240c7854a80f33984656407386f2) (ReplayFast.packedGroup 6 0x179c3ce87a30c0217e43018a2f145603841bc87d9052212443ff8ccb14461c54518820d186d005e10b8a21005a28b403a80af00b21ef44d08b1d17a226a45fd8b5513462c945ba849d00a60bc451580e10d220a4400b8a2301c61ffc38a8669074a11641a0828e81c728ac028804f00a61e3c3ed87d914be28bc22b87b309220d541bc861b06861bdc2a482ed0de5005e05789f500d2019c02e89cf088a0d94252847508f20df41bf80910252367c0848a170172038c50e83c707ea19bc0d981d71432005c0fc42f1805a28b403a80af00b21ef44d08b1d00a2013c02982f10e1e1c445178a31061a332a178c7b1042e00b45168075015e01643de89a1163a268c5bd8b25093a014402780530c7218ec1aa819300160a645118373074a0bc4048828085e3014402780531bb2297c3ed857f0db50a660348067088a11e4048809f1afd0166034806700b101d610b8a21005a28b424e806b00d2019c027829900ea288c17887b906160532178c2f100a2013c0298933061b15fc2ba830c85e301d45118299042e28840168a2d093a01a4033804f0e2a0bc43dc814d0d221a741558c451456286450b85f917320c46087810d00fa0372178c715088a28b44d08bd1094e12a4148837d1aea038203ac075052b1594075420d8dee1e1a03ac299042e28840168a2d093a0a4417884a70956110c3ca879906fa0c444d0893315021c54189831700ea06cc1068a1d03ae19a450c85f905290c5e4ff823486271274348869d145628642fc87b5173219b42488a1d03660dcc11a828c8623085c510802d145a1274035806900ce013c10a87bd06171a741558c45046a28641078a170026075c06e810c85e3085c510802d145a01b40358bd7123e270c4d582150d221a5c5158a31148228bc3ec87ff0e2a1c443c34299842e28840168a2d0cea0a6434f8a3105e20c4451187b505f21244148844306150c4633a8051009e014c22287b913422f4425382591aee0c361488a5f0ac628a2178c67506aa0bc41868a2317e21ee42a689a10522337a186c2f1053200b4516869f146219d410b8a2105f20a44185c4a7123e26ac10a42f98a9a03ac2b08a290aea2112178c051009e014c222844d1446297c17885750522158451442f1805a28b433a82151356339c5b989a1163a0a642228a2306e6013c0288053089a297c22186330c5e1a7c51886a50bf2085c510893319961c5451786ef05e2384424a8a290a9a12b2178ca1901220bc450b82d1007203d2178c0a70432017a14cc675005a28b40708291042a24cc4d0871515022f4425584a71c320df422187950f32288c14a8a190d5628c45878051009e014c339800b0366075c55b8a1c852b28ac10a80e113462dec5ba8051009e014c14a84930122002c09ac2c702690a5651583551a7d085e0168a2d13ea01b403389cf0756085c51580e105220a5433a86b10d52085450c8a31134626845ba8bd1053212ac253893306fa1e54228844f0e4a0f441b58355120e187c0cb8832853300b45168217052a19d410a89a117a22c744d18b7b16ea1ac450c806900ce02bc14c82e585560b446854299815e28b43548a310d62286433a80e1052228ac4fa806d00d2019c02e8051009e273c0298299142e042404882e5143a030405f82f106aa05541e8837d094a1e443ff87270e4a29d4005800710650bc60488051009e014c178800a85cb019c034810901221ac450c867500da0144027805305ca0f44005835505e3068c11b4299815e28b40708291145601b403380b9016e02cc50e82e505320f42172c37d0cc20e642528b0b0f22330c15442998d5228c43588a190cea0d5414c87ff0f1e34fa14cc9f500ba273c393872514ea35e469f4295805a085c0708291145628b424e89f500da01ac033805d139e0f5c1ec837d06820d541bd82350f7a268c4d08b75163a2f4425284ab0f221e54228844f015e1ffc401871505ee08cc09b8295142e284c50e8b0b0552075c50c86930c36187c37b81970f0e20cc518872514e90a5603480670212029c569800108150a4603680690ad615d411fc5dd145108d6035806900ce014402780530556311450b810d021e01f406e805f03b2002c10782c71431085e0168a2d00da01a403386a316060f5c1ec8a2306fa0d542228217126a247c59289ab08f21ef404882ab188a343a10bc445005a28b4036806900ce1294254856b0aea02bc51485dd0a9a11d459289a30f7a0166155810d188a285a016c49d13ea01b4033805d139e08d41098217134626a44d08b25156a2c745e88059005a0904510823f1446111470c84a506fa0e341c7888d07ae0d5435e86b508f228645188d9f0e3e1ffc402878f026e36b2120cbd1163a27d4036806b00ba273c1c38c25095607743c8879508a2113c38a871f0e521ccc4018651146228bc09b870b181a35bc3c3402d81c200b211fc645093a1b5435a83751462223438f81dc80b31fdc24e806d00d2013c02984d109ae136c5118a291442016412042178fee12740368069009e014c11f84d109ae136c5118a291442085c120ca2b1bf216b407585dc847f12743dc82358c8a01b403380530cea1a1411a8a20842715d4514804f00a2014c2bf8a5f00d215ac03685630bb900b65158059145215d451580591452135c64189a117a226a455a89a316f62c945ba849d0fee)))) (q (q (ReplayFast.packedGroup 6 0x208c518431182361522186c1e304150be63ce820d05f21f5c15585fb145e17e451685fd0bce01b40338053104a205c50f8a29146a0c4450c868304a20c3451083d706fa0ea464f849d12e6212c1918c8b05fa3412188c2ab00a2013c02982d505b228740058a1705fa097c5c0430d886617e451686810bf628bc38b85ff0bfa017c03785e713ea01744e782510eda26244c28a71163a327c3268ccb07020e142bd8c0c85f317e451685fb145e1c5c2f386750d721aec5108a19104a287c514825108661db44c4899114e2212c3268999191606fc682420d83d21e743e8820d0c4a1fd2106c79d0faa0aac3e8867503d21e8c028804f00a628ac17c87f50dee1c4c303800b041a288c24884951c3e0de404889670d8a2354185cd0114310836515805300a2013c3ce87d105f228c40f487f50dee083451a8b0f0e2618040058a2d0c0e381451486750bce01b4033846906f60c0c51086c507a228641be8255179626ba181c43306ca1d9471e861a85f328ac3ce87d103d21e8c35f8a21050a12445118365041a28d43ce8b85145a1f4435f8a210cea07a43d185e70fea361437b870d0afa186c517837d070e25743ec8a25163a2a62106ce0514521e743e8867503d21e8c2f3820d14622e1435986bf145a28ac51082850922288c1b284e10fea14ec37b8771144a186c406844512ba15ac5e88c24841b1e740f487d50fea1d6c3e886250e261b7c4078a1f05ee28ac37b8e0514520aac3d18051009e014c005830f143a1b7412f8a1905b21b1450b828517020832163c4cb0a1614540da8a23144211141c382c685e3143c142849885cb08f4516853b144a34cc5158ad719890b1e1b284a50c360a3e5ba8934850b0d1c1bc423d8e7e2e9210bc1af031d084e2bf8a5e841b124451141b5944a1654707405980b21edc24e828305ba02f20a6c08901b9016624e8283017a0aac028804f00a6002c02c80758f76268454089a316f6097c035806900ce24dc13d81930122082c57c810880b3014c028804f093a0a0c05e800b04be287c155802d146a01a40338059015e0424048814d144609ec5bd89a314ba059426d8a291442381403a8821184228aa0a6cabd029902f60348067009e0c4202cc02d146a01b403382ab0fde28c434586971456288458183d714460df4268844519b20532016c02d145a016426884d709b6288c5148a211c0a01d451580e1047a1a2c4138a3080ef01ac03381d705a6083a03ac6a3160501660168a2d042e288403a80af002e19d402c86a514320a3c3e189ab123e01dc1098de280ef005c33a8075015e00b451680590d4a286414787c3134226a45fd8b55041a1a7c5188217144227d4034806700ba014402789cf00a601dc04880710212285c05b8039042604d405e8b09106a002c0da809b013e1cac5de8a23049a1ed417c849b18aa0d542178c94825f09ac50287a908b6017a05ec217144200b4516801700b21a7c518867500ea02bc3528a19051e1f0c4d08077042604d403380690122042450b8039016e01c44d48b5513ea01745c481b5025d01de00b867500ea02bc0168a2d00b21a9450c828f0f8626844d18b250d3e28c410b8a21050a005c33a8075015e00b451680590d4a286414787c313462dec4fa8051009e273c02980bd00160b1c41a807704f502f610b8a21005a28b400b80590d3e28c409a8b1d0cea01d405786a514320a3c3e189a316f602f409782c7143506d612381b503f50b1e1308db6817b27d402e80bd17121c9c40282ff143d04be03a80af005a28b400b80590d4a286414789f5139e20cc43d812e851f01a403382e4825f085c510802d145a005c02c869f146204d458e820d0d4a286433a807513ea01743e189a9135a2d54425812f016e00e45c48727048e201411781fa825f030c09b812f0fe2287a106c02d145a005c02c869f14621a9450c867500ea085c51089f500ba273c06080bf05761f0c4d08b1d15022f44106828f1bc604d41328a76851f005c33a802d145a01643528a1905761f0c4d18b2500ea02bc03380690172285c08480910d3e28c410b8a21050b0a442a682f9195a288a106c2bb0419099618187271009083613281b71cb6287a09acbd1163a1b8439287910ffd016602c80170cea01d410b8a21145603841488215134626845ba8b25163a083451180e31a5a01d414284a1089e11443cc8795088600b451680170cea28ac10a89a1163a0384148821713462dd402c8a21164a26a45fd8bd1041a288c07188030ffe08cc09b8b7b00a2013c029800b051e101c39283bf14620d5435584931432024409a428f93ea01744e78a75171220cc43e819d1bf6187c1648355000e02442494285805a28b400b8675145608544d08b1d01c20a4410b89a316ea01645108075164a2f441068a2301c6200c3ff82330e2a04dc5bd89f500ba014402789cf00a61b842528a7517120df41bf8269143a19cc00581d71c62286441a82c7034601c4131827c84d327d44e780bf050a33e2106c0af06ca0a6450d4059802e19d403a80af042e28840168a2d13ea273c2f3879d0f4618042fc860315a628bc51580e106f201bc3ec82910922085451189a3134211141b28b75164a2c745e884a50de20a6430f880306fe0a140ba883904d1005e03a80af042e28840168a2d00da01ac02c87bd134626845ba8b1d002e) (q (ReplayFast.packedGroup 6 0x28940b18d42841b05f451881f5145210cc0568a2b0bf228b42fd8a2f0e2e1a0402985fd07da001426581e90bce27d402e89cf0fb20c5c3ff8869138627144e38a711a6a339c4cc8a0b1b8a1d943b685b90b82289437e8225024e141c5498a17143e055c53a41f5815a28ac2fc8a2d0bf628bc0be8a310e2e1a0402985fd07da001426581e90f46179c028804f0a1613fc5118a25088a0cc41c38cb10b9a207c2a28213146905f60568d33145505e6036806b00a2014c3c3878d103a1d62056c00503d21e942f38051009e014c30680ad1462085c1788a2d04fe13e4287820d144a28840488a07070e1824303805f00fa002c0bc82f90f9e1b0450c81f503462bac50e417980a60144027827f03d20014306820d140e1824303805f001601fc1788a2d0a1e288427c8a25070e142c5148285042e132c3d186e502fa15244ae8a5f17a205e217cc06d00d60c4a13fc2f1015a28c4306800500da019c511835b05f2288428186bf04fd0be610b80ad146200142f382f9152233145738a2512ba2c744ba864f000a13fc5148a2f05e228b40568a3103d2179c37b853b146a1f6439487ff0dae0f6c18b42f9815a28c417c80050f9201b40358cd3015a28c417c80050f9207a43ce87710fe90cc626581e900da01a427f85e1144a15ac2228ce885f30bc45168217015a28c400284cb0bce01b403582f9144a3314222838706421c5439e86df196228d43c68575105228a2190c06d00d60cc217cc0ad146201b403582f906420cc63868786864302b4518806d00d61b7c189c8230f190be617880ad146201b4035805100a6208c29d8c9885e3085c0568a31000a07a42f380530c02180c3538a2f15221fbc5d283ed196e28d438a87d907761874512895d09fe2c7451483170ffd085e306800505e2143c51082850cf6085c51642f18cea1834002806d00ce0d6c10b8a2d0cf62884281827e842f02b4518860d000a18145d286650cc6306c10b8a18815b001405686770d1a28b45108601179e146c2878a25142e288c66083ae815b02b450d427f9a260d341e942378dce1512056c60d000a07a43ce85e700d6019c056827f0c02182411b81af1506186c30f86f7034628643fa87cd0f92084213fca2f1522357211bca25145a02b43068607046e2884142838702fa07a43ce87f5104a205c5148a35161e26bc2ba8d03066105f651683870c12181c02f860d035e00140f487a50f461e742f38051009e014c37b86e50c3609541b28a191446063c28984990366078c6df807d0ca2321416a82a50a922ad40b682f714be27140be8a34846f28b4306800503d21e742878d130d8a1f2450c8a5304a902b63068005099607a44fa805d139e25944b38b2f11aa02b41068a23046e2884281851b0a2a289450b8a29088a30f404f855b08f20ebc30086090c0e017c689806f0d8a011c50c82c5050108de0f480050c1a02b41068a2312ca2bf43ad84cb0f3a0d9411b8a170a0e14645128a2908660efc1c38a2d0c020eec389822c846f07a4002860d015a0834511836512ce23544b28afd165e257457484cb00a2013c029809f08f21e642228447144a297c27f8a2908660efc64a837d143208dc3008a9104fd08de3ad860d03d21e745168237145e1c4c37c836b0fe908de516860d000a1e8c02886090c0e017c0d7818f0366078c24680d3162628d2106c7a30f3a0bc2056c96515fa2cbc4ae8ae90c1a001426585e7140e18043048a2d035e083451080ad09f2144c2858a25142e28a41c384330ca20f140d98039031e2862056c20d144202442658a23015a0d942838c7308f1083628d850f015900160f487a30f3a01b4035806700a2013c02982f91446124424a834701220c4c518832114560de410686010c0a1ab44df8a2f07ae0aac00581af0cce082c50c868f000a2c9a106c7a30f3a07a417c8a2309220d1c190837914560c4c518849501220d54106806d00ce01440278053145a19dc1b6860900be029c50b800b102e28d414883351386287c1d988cf14e20b0411b89af03460d8a1b6c321145a08345178d1f06ba0c4c5188717064228ac37c86770f461e740f482f9144612441a3837900da019c1488ccb138627145388d35143e29e44cd836386fa360a190c31314621e8c3ce81e905f2288c2488347092a179c036806900a2013c02985f90bf617fc6e48a2d074e28bc1f6805f14421a0438b807f014e01f42a48a17098a297c512844d03b615ac2b6823e8627208c10643038eb21e1a17cc20d06260be4515820d0bce0c841b18a210d1a0db45148303161e0d721b6c82504190dae1b5882514510dae34685e706061c7c1ae436388d20be41ad8a2b041a07a419f835d902e28d219fc291067e2ad44e2833486b70d1c1bd433f80da019c1ec83d10cb20df44d78a2c83ab1a340ea4335961e332c1988a2e85231e8c036806900a2013c029856b052217745128a290982130c2b78317069a297c1f685470c12021402f432185f228ac234820d03d21e8c028804f00a61be45178825102e18043048607143e28a451a8a2d00be0dec5878321135e2ad44e283310ad615bc5578a5e86631824303805f0f4a1e8c028804f00a61ffc40287db05ee297c08d8b450a910c863d1837d111a289426084c50ad6034c0658a1d142e0bf415b816316d2201218bc7a3185d0be610682f90627) (ReplayFast.packedGroup 6 0x59c1ca8a3101aa28941d4839b14420f4c1ba862b14461fd42a7839d145103562fc85fb02260e54518804f00a2014c3d185fd07da03ac2a6820d0a8a297c18189c3000a28cc24e80d51452153c5118d6906da287a089c20d01d6153418189c311e2001451985f9145a17fc2fe805f0bf628bc3d185e700d6019c33a86250c52044c13f87b9146226a438b837f156a2864325864d0d7a0df40d98a21041222f41c083850556289450f815709910836075854d0606270c2fd8a2f0bf228b40028a3306d6289410686750c4a09fc518837f0736286435e8a20841b17e42fe805306d60ea4512856b01d6153418189c3000a28cc51685fb07da17fc02f8a2f0f461e740368067009e059c1ca8a31066a28d41cd8a2107a618ac02a820c8737136c63688bc86d715ac50f80eb0a9a0c0c4e18005146617e42fd8051009e014c24e836b072a28c419a80d5146a28a42ce8a5f0a9e288c417836d8bce059c2fc8a2d000a28cc2fd8a2f072a28c438b87bb13522ad432681b313462dec075854d06062624478836d143238fc12885b706550db63d1879d00d6019c107820b032618b464e849886d712742b58a1f01d6153418189c312a623c40028a330bf228b42ff85fd00be17ec51785e700d6019c028804f00a619d43128629022609fc3dc8a3113521c5c19a80d506fe2ad451a8a291432192c326859d0d7a0df40d98a5f144208242a7843307020e141558a230b82055c5a3853882fb0dac51840eb943e0c0c4e185f90bf603ac1ca8a31073603b406a8a2906da28d4512816712a60014519806d00ce01440278053076215ac2ce86e9170e297c5108a170a0a2c0c1ec8a2306aa05f21d8c39b144a17e451685fb145e03ac1ca8a310e2e059c0028a330bfe17f402f87a30bce014c1d884c109860df41d380cb0c962c0c50b8ab5144626a429a43b18606270c2fc85fb01d60e54518839b01da0354514836d146a310440a82f7144a23c40028a330bfe17f402f80530626285c1d1c2cf001d0db602985fb0bfa0fb45178317199503560768a250bf228b42ff85fd00be17ec51787a300a60db440d8a35143e332c5f6856b0522287427e80d301a90db60768e0f036a0db21cdc5f90bf603ac1ca8a3102ce0c0c4e18005146628b451785fd00da019c029849d07520e6c514839d1c0a132c3dc89a313522c9455a899914420f4c2848355192e288a1cec0051466014c2fd85fd07da28bc3d18051009e206c51a8ccb005a15ac2bf85d504850e6e2fc85fd00a612741d485fb01d60e545188167000a28cc5168a2f00da019c26b87b9134626a45928ab5133228841e9835506ea2274511439580da01ac02880530e221e1c3c688190eb103ae18189c3000a28cc2fc8a2d0bf628bc2f3806d00d619d431281130f7226a455a80eb14621ad4510827f01da0e1c3258c9f0e2a28d41c4c8190f1109fe02985fb0bfa0fb4517879d0fea2d344138a3514520c5c13f8c0a81d7001451985f9145a19d418189c302261ee44d48ab513462c944c485ff0bfa017c03785fb145e18342f389f5139e1c5c325838901da03ac2b18999071a15945148a211446227435e8de50042286447e8ded15190e262f386750bf228b40028a330606270c08987b913522ad42fd8a2f0e2e19340d9864b06fa18a4312895311e217fc2fe805f0f461e7403580670fea0dfc50c82090d7a0aac5108a1f070e0e041c28a2502ae1314264856b0b9a1ba4514415780de01744e780cb01a6285c50e802f05f6055c192437f8bce19d42fc8a2d000a28cc18189c302261ee44d48ab50bf628bc38b864d0366192c47885ff0bfa017c03787a513ea01744e784291bda06f450e8a1f04a20b34195832302620bdc72582a901a62892089c6270c4a001451987a30f3a01b403484cb0226124410b87f514461ad42718a311452177440d836d8ad60dae19a8a348607001451985f9145a17ec51785e700da019c5388b6d060619d431387b90996044c10b86b507a228c41be8d1c86072db45388005146617e451685fb145e179c036806b00ce059c3dc84cb0226085c1ec83d70c560df432587150e2e311a0b3c5f9145a17ec0028a3300da01ac02880530cfe28c40b387110605044e07580ed09ae1344089436386aa01b403385fd069a28ac1e8833186ca2882189c7a30a0a032c06a43118c0e18043d187f285f31e8c2f389f500ba273c325864d06fa13245128387089a2bc41c68a21003a1b0c6068a1885e31e8c557427f8bf217ec47b42179442001451987a30f3a139c2798a23142e124424a80a7068e0a142ff805e82fb138c2238bf082f3208470240ad89b633a2002c7a3009e014c0f48005015a28ac2fd85fd0bfe0fb402f817d1442140c28a8179041b0c442d34179841a02b451585f9145a17ec517817d14421ae403680670bfa014c002850307520f4c315817914621c5c620862d03d21e8c28a8a290a36285c1f6879d00d60144027854514be1f7454487f5146a1f343ff8211143e272450c884b17690836002817d144214545148503144a014c0568a2b0bf617f41f681e90f46014402781f58ad615b4121417d815a28ac0be8c41041a28d40fa82138ad62a220fac20d146a05f451881f5145210cc0568a2b0bf228b42fd8a2f0e2e1a0400284cb03d21e7440b87f50dee1d944c4898f14e2339c50f89990b82))) (q (q (ReplayFast.packedGroup 6 0x2ad45e88afb005228845738c3706ca0e1c6128221192e11e432586510952374409482310b9d00a6029864502f203545158005146619e403f8a23144a13443dc89a117a2268c5ba844506b603843d1806d00ce014402783d307a200a405784a70ad6062c51889b30c12077c303805f14be08d6042854683bf0014519807f1446134422284a70ad60354070806d00d215b412c8a29146a206c2f0418b81aa28ac0028a330cf201fc51184d10f72268c5ba80e10f3a062c3fa86f70e1a2a44572418b9032209c51a85751451061606a8a2b000a28cc33c86450bce01440d9818b0c9a077c0f187150d860a845188815091a28d20bcc34d075100a60028a3318ca28940bc81850052286a10ac2a9143900a606a8a2b000a28cc33c807f144613443dc89ad1096268c5bd84450f4a179c4fa805d139e00a411b895f126e0a041b3835f1c6228740508099106a0aa442e8a1f05ee087c191402981aa28ac0028a330cf201fc51184d10f7226845e889a9156a268c59289ab088a179c4fa805d139e2a4430c8221033a1b4464b847907fa027c0508099142e217462a8517106a2464514854f0051061606a8a2b000a28cc33c807f1446289426887b9135a212c4d18b7b164a2dd43d285e713ea0174028804f139e014c30d8ae5030a0aa450e800b00f2097c239827a830b03545158a910c12181c02f806f144a286c17b8005146601fc51184d101aa28ac4fa805d139e011c0928a1e82f3179c06a8a2b000a28cc33c807f144613443dc89a9156a26b442589a3164a2dd432287a513ea017402889cf0366062c32681df03c61b0c1018a31054a26cc17b8607143e017c092806f02262b9430d80471435044e3af832280ff001451980d5145603843d287a30f3a179c036806700a2013c029807f06aa0d1c1428113092a02440bc86010c1228b402f867900fa029c50b800b05921eec4d18b7516f6187c0d18a1904f6097c50e818507ae2bbc512802d146a0c3c15482030549061606a8a2b00a60144027879d0f460384089849500fe0d1c0bc860900be002c2f3800514661804516867906aa029c50b82c90f76268c5ba861f034628640d7828500d6019c1be83cb10b606cc1054179945e044c06a807f050a0d540028a33145601b40338179144a06141eb837d073e28b433c821514621c5c37c857c842b03545158005146601fc142811300da019c1eb839f145a19e41be8215156a26a46b487ba842b03545158005146619e42f3806d00d6327c3258a350e2a20643c5418582f22894517879d0f4603540708113092a01fc142834706aa0014519867507962bbc03e8ad300be06140c5825b0d86286410a8aad135233943dd421580fe0d5406a8a2b0bce34fa0bcca2f022601fc1a38355000a28cc06a8a2b01c21e742f3802d146a05bc11a82150c1606140c5825b169a05e437b8a290c36135c602425b81aa28ac0028a3300d6019c51886c9053a069a10ac23501aa28ac0028a33022600b451a816f00fe0a141aa82150d52268c5188b750c2d08d60028a33022600b451a849d01aa01fc142834706aa28ac36a87ef046a069c518411381aa01fc1428355000a28cc51585e709960f3c28484f70a2228a45128a17022628bc54882370cf228b462287bd134626845ba8b1d0c421bdc12d827f82de28d212dc00514660354515806d00d615d43ec8ba91462324c3ff42378f722afc30f4113800a28cc06a807f050a13dc5128511142e142451483cf09960d5451580e10f46179c036806b00a2013c0298601145a320c33c89a313422dd458e861b0c3e1bdc0898a350b5615d419a825b1462297c11b878682270354515800514661804516867900fe0d542f384cb1906268c5ba861b0c3e064c4d6884b13522ad41428511142e142451483cf00d6019c51f8a31143e0b3c0b1813f0656193412881b3189101fe06a80e114561e8c3ce806d00ce014c24c8491076e1804303811300fe0f4c106cddb075101fe1068a2900fe1e7406a80e10f4612645158491076e1824303805f014e285c0028a3300a6132c3008a2d190626ac673807d14421494188856b0b5228fc51884330e590836089804f00a2014c03f8a5f01aa28ac0028a330f461e740708491099612641db8601145a320c4d08bd113522ad4304860700be06bc0538a1700fa19e43d285e700d6019c28484f5144228941c3844d0ca225bc0d98a1d0416059e17082a682270354515879d01c21e8c24c8491076e180400281130a121b1c3868c768227013c028805300fe297c3ce80d501c21e8c24c8a2b09220edc304860700be002c0538a17000a28cc1648091099618045168c8313462dec00389ab16e626845e889a9156a01f4037867913ea01744e78a2902260c445128525089a00742b683ab094a392c1c68a8d109e059c51f82f90e6a28d20b3c0d5145600145198a2d190626ac5b986c903ca00ac65d411380fe0354515879d01c21e8c24c8491076e1804002804f00a616a42d38a3f1bb61b1a03fc79d01aa03843d18499145612441db86090c0e017c0538a17000a28cc0298051009e002c2658601145a320c4d6884b00fe1e942a385490dca1bac3fa85cd14520bd418a8a1e81d701b4033837507a5035602985fb0bfa0fb451785f9145a001451987a30f3a01b40338051009e0c0c4e180eb0a9a08342a28a5f0226) (ReplayFast.packedGroup 6 0x58c4d6884b13ea0174028804f139e014c192832b05fe0c0410f8a390273002c3c98e1a81e301d451480d514560014519867900fe288c01784cb0f7226ac67389a316ea000c2f3805d139e2b9c61b8bf715220884368897c80eb03545158005146619e403f8a23005e132c3dc89a1163a268c5ba8003005203843ce85e709fa288461b86f70fea0154413817c805f000c01480d514560014519867900fe0d6c070802f00ea28a47028595104e28d4518833f066a085c5ff4075805203545158005146619e4322807f144603843d1879d0bce014402780531a7a268c4d08b75150203c4510813915ce30dc1b284c50dee02bc0c280d1143a002c15981a304be28641458075143e1b1c17e8b4d146906160028a3300fe288c06a8a2b0cf234f44d18b2509c6285c0bcca1b02af0b2470d809f177103c60028a3300fe288c06a8a2b0cf234f44d6884b1356339c4d48ab513462dec592802f000600a41ad87a50bce01b4035806707a20df425f8651036603c40ab82a7143a06fc50c81758412064c0afc9371435055e50b80050f4a0aac50f8163064a0bdc15482de81e30014519807f1446138c06a8a2b13ea01a4033805d00a2013c4e78053021a04241558091193a287c00580ab033209ec0378799008e11e2017c02901aa03843d1806d00d2177426084c314520d3401785e701aa28ac0028a330cf200a43d184c106fa01fc511806901c201b42ee8a291a7a26a455a86510c960d6c03380530c8a04e41ec834d098630540658a1d00be06fc3048a19145e1b0c38b8a30805f285c0178a1701aa03840018005146601fc51187a300a2013c029805f0c12287c1f68245170d02162a78a5e805f03540708005146601fc51184e3000600a451586790f460144027805301a6021450e8547057a297c2a78d6b143d000e03f8a2301aa03840028a3300da01a42b580030996138c11f40038ad600a406a8a2b000a28cc33c864500fe288c3d185e700a61ee44d189a9135a2dd455a884b000628845738c370dee04e426484c1152203c430486070a0200bc02f8a17143e192c32682cf07020e140ab4139869a0e9a078c0290c8a01fc06a8a2b000a014c54885270c12181c189805e805f0354070879d0fea209c02a8a31161e28d2001c13901aa28ac0028a330cf201fc51187b913422a044d48ab513462dd42b5802906b61e8c2f3806d00d6019c1d58003032603c430d835f02be00bc54881790c12181c0cb817302ea017c50c865106fa0f4c264818501a6082450e82ab051900be208871500fe288c06a8a2b06be15ac0148005146619e4322835b01c21e8c2f3806d00d601a4033805d00a2013c4e7805307b20f4414885dd09860d8c1be8a3514520614328880d102a206451886c90e2e0824517829b0c12287402f82f100de297c2b8802e82f326a455a83ab02be10444d6884b0052127406a8a2b000a28cc33c85e713ea01744e785051522285c304860700be01bc4198835120e0e44328823103162e220afc56b0052127406a8a2b000a28cc33c87a30bce27d44e7864b0c9a0df4206839102e613044838a9110661824303806f00bd03c600180d514560014519867900fe288c3dc89ad109626a455a89a3164a15ac01487a30bce27d402e89cf044203c4325864d06fa10340b984c90982141427e8a91142e28a430486070316017c0698a1d057a07146c040f181aa03843ce86f70fea000c1108a2b0c320014519867900fe288c3dc89a3164a27d4036806b00ba273c38a841101e2011438183fd146211d43c38b4d104e1b0c2258a35145228642bd8735032e35f2078c41100060354515861907560014519867900fe288c3dc89ad109626ac67389a9156a268c592856b005212743d185e713ea01740af865106fa130428284fd02f2285c5148907128e062c1c88a7506721cd423a854f0b19000e1d580d514560014519867900fe288c3dc89ad109626ac67389a9156a15ac014849d0f46179c11b8cab06ce0d7c00186510c9a0df42068391098205e4483400381aa179c0028a33145619e4655807f144608dc1af8367075604e43dc89ad109626ac6738b7313522ad44d18b250ad600a424e87a313ea01744e7815f0c960df4206839109822434579850509fa215c50b8a2903162e240e081bd000600ac04a8a1f02c603c20c5c005146604ec0998a1f059e0c920afc0d501c208c40af813b0266062c51a82910af613f4514418b81aa03843ce86f7169a28c450f875f064d057e208871501aa03843ce86f70ad6127403f8a2313ea01a4033805d14ea217c4a48179052228d42c5858d169a2054223854f1462287c17b84770ebe057c19180911a2d05e606a80e10f3a1bdc0028a330a0a13f450b8a2902be28c45a68a35143e1ff41d1415f80fe288c06a8a2b00ba273c3ae8705189e057c549413981aa28ac0028a330cf201fc51187b913522ad44d18b2516ea15ac014849d0c8a1e8c2f389f500da01ac02e8053015e04e426184c906fa0d341d383cd0c96194428284fd0e2a10441188a1714522e2443e8179046e32ac1af86f718c61e1c0638a3100de26cc304805e82f306cc03f8a23000a28cc06a8a2b13ea01ac033805d139e064c0b9820b14320b446c3402981aa28ac0028a330cf201fc51185e713ea01744e78a2509a211143dc89a3135226845ba8b2517f6)) (q (ReplayFast.packedGroup 6 0x2862037ca35001228ac50f8a3100de285c06489c316da2bb405f40e78dde28ba064c00300a2013c0298ccb1006201451787db0e2a1c3c52f86ed0dde158c1f4821900be0bb423285470b9a03062c7802d144902fe05f8a25005a132c28b87c30d2e288205fc501017e288424287ba817f1a5c3dd406f943e01b40348051009e014c16780bf144a03b403785dd0b1e297c3ed880313862db429a8a2319a2365c6bd8a20817f287c1678051009e014c01684df012a268c4d089ad16f62c745e8884b10061e443c984a7064a354c0054095859e14d43e18a230d2e1424510407f963a2a044018793155501be028804f00a613f427a8a2114461a5c6bd89a1163a04e44014009943e28c4028804f00a61a2c03f84cb0b9a1ee44d189a913422dd45fd8b1d15022f440048a1d05720bf45ec8265100a1e3c3c987db0e4a0a2c72d8a5f015e01bc50b80b9144a13f427a845d1442288c2648365186e0df43ae83be80df132c4fa805d139e140428b850d144a288451180c1017e378c6598a7502e620ca004ca310d1601fc26587b9135a212c4d08bd1163a26a45aa89a3164a183450f89f500ba0a0c0378a25012a0bfc180800901be145c2868a21144604d42228e1906ca2e2423c887d1b3e030a004ca1f05ee289434584cb0f7226a455a8009145e1edc0648a210a461ecc06a8a2d070e26ba06ac26b00061ea40978ceb04d9032613582f70d16132c3dc89a117a22c744d48ab50f6e000c2848a23088a386425280af06fa03243ff87150e3e28b433981d705c20a92064c2f70f1e1fe4135868b0f6e0aa415281b30c9a28b40eb82e0812b132c3db8a310006200c40287910e2a1c7c25284a7145a0df433486730366075c50c86cf059a094428b832903f6039c50b406f8d1601fc26587b9135a212c4d08b1d13462dd450f850109fa13d450b8a2114460b3c0378803100a1e3c0898c3680df000c028804f00a60bfc180826b012a297c22e806e812b0d9434587b913422c744d18b2516ea27d402e89cf0fb6111c3ff84791ae21c9404e80950aaa29d46bc8a930e0a30da03fca1f0c1a0384345806d00d2014402780530bba00b4512858f14be1f6c01787bb135226845aa8b1d17b2200c3ff8a1d05ee1c7c516826b00fe0aa40d981d7143209440fb80858346002a03fc26b000612ec037c7e50f5100be15c8d0d059e0cda004c68b0da2332c4e183b316da26cc3dd802d000b0ae468682cf066e2892001c00514660354515807f1446000c5168601145e0024017806f14420d940428e05104e206c5188ba91469021603f8a2301aa28ac0378a2106ca00bc0028a3306b600245268003145a180451780e10f3a179c4fa805d139e28a42718085146203243e189a3134226ac5ba8b1d19ce308c30d86f70e022d3451a8a1f0fb2066440187ff18aa0bfc180877a819300240018a2d15a600145198c69143a287c68682cf0192285a042c005146601fc51184e301aa28ac0378a2106b600245268003145a180451785e70df230ca03ac31f190d01be0048003145a035403f835b00da019c1ec865907a100be0048053000628b4300860307da28bc569807f144603540708a2b000a28cc3d1806d00d20144027856b052217742a28a351452297c677856d1462289426084c3073e032c50f8a21142e0b3c1b281a68013014c0018a2d0c02180c1f680d501c201bc51480090ad60c5c017829e80df000c516860101aa28ac54884cb00fe0d6c51180051466179c036806b00ce32cc510806f195619d434583d31462198c413878a80df000c5168601145e03540708a2b0f3a1bdc37c8c77146100262658009142e03540018a2d0c02281c037807514562a4403f8a23000a28cc3d185e70f7a268c5ba80851a8a28843488ae6810b001451980d5000628b43008a070012285c0178a3100de132c3de89a117a201fc1ad8a2300da019c512851d088a1aa466384a480eb000c5168ad300fe288c0028a33015e032c70b8a2480df000c5168ad3000a28cc0348067055631a408380c9143900be0018a2d0c0203545158a91099628bc0028a330bce1a2c014c6f9195500262658003145a180406a807f06b628ac0028a3300da019c06f85210a4e0e7c32d83d314321aa41688a31023a2afc4d9400381aa0384515800514661e7433c8003005e132c3dc89ab135a339c4258075145203c451a80090dee2d345188a1f0052285c0b182cf00c900a6017800514660354515867900fe288c26587b913462dd43ce80e101e228d400486f7169a28c44d986090c0e017c03a8a29000600a43228051009e014c282831314421674042884480cb01942e0400980ea28a406a8a2b000a28cc33c807f144600bc26587b9135a212c4d58ce716e6268c5ba80030052179c4fa805d139e186c61b8ae506ce0d7c5108a910a0a18243038a1700be01bc50f819902c60b3c5c3800918ea11cc42e80f910a600aa078ca1f01aa03845158005146619e403f8a23005e132c3dc89a1163a000c19a8075145226b442589ab19ce2dcc4d18b750052179c4fa805d139e06640788a210a0a285c0b182cf170e15640be861b15ca0d7c2398a9118ea03e4304860710ba017c429806f001200aa0bec005146600bc01480d501c228ac33c807f1446132c3dc89a1163a000c19a8075145226ac673819901e228842828a17059e) (ReplayFast.packedGroup 6 0x15ac70284cb003214342848a1714421f045f78c24803328b42f481b5009e01440298981027a297c22680a51466015437b806d00d217842b58e050996288c00c8517144230941478c368033288c51680a51466312c0da898100da01a42f085951c0a132c50b85230f821efc00c8a1a814b015437b806d00d226042f0856b1c0a132c27f850b0a2a14645128a231442285c22280a5027a03c40898a2d184a24e455a8129145619ec1634129870e34cc3878a31145e1a0468e4113847a28c45118a25088a288437b8051009e014c005809f022628ac1b2868d1859044e511805300a2013c0058a250f56000c35087d30556044c31f885906aa0d143f18e4682271a84511805300a2013c005809f144a11143d581930c6e044c14084411196338450e40f1942e28845118a250f561bdc028804f00a61e5c0788a2b0e1e28bc2f88a2d0d421f4c155800b1c8e23841aa8a1d181e1104089c00317ca34a462b8ac481e3288c2228a1709960d942f585e9145e28b451f80350e8a28c434680f112ba2f4445940f1942e188c0c980ef1432320450d40ef8996000c028804f00a61abc220818f0cd228740d9837d1622002a052ce050a16288c27f8a25088a146450b85151442015437b806d00d226042f0856b099601ac033804f00a616b40528a2b06ca03bc3868a310d1a044c078861b0c4617a40948193145a286435782108253014402780530f2e002c1628e4682270aac078861b0f2e391c50d40f1888a25945978cc108f103be5158365146a1bdc036806b145e1c4c54883bb0fb217ac310867512ba1e2c58e8cc8814b28d45108a250f56000c02880531a661c3c5188755145e1c6407780a5145a2cd433583a50fa6118c1a087a90c7e07fc69440a58d020292077c6750d4228b4052c5f103b501564c08055146601ce3d587f480ab01cc3db806d00d226042f0856b1c0a132c001806700a2013c0298055027a06d43d987b1065a297c2268a231456002c51f8c5318c21efc4d189a1003204540778bd11442129c2528c25024602bc51680910e8a02940834073930201cc06ac7b10fe901ce51a898100da01a42f0856b1c0a132c0358051009e014c5158c530f7226a44d08ab5163a2f44039858f0fea28943d087b3065a288c0058e19015e02fc3c487150e761ffc4028a2d0f1e0bdc32681b3050e085205fce05099601b403489810bc215ac51587b913422f4422284a506fa2c744d18b7b00ce28c405f835506ca288428b83d3142e1f0404f8e1b1a021e4c50c87ff0d621c7c51640bf9462132c51587b913422f4422284a506fa38640578b1d13462c945ba87b7000627d4034806700ba273c5f8847902ae04a40488099142e041c28b82ab144230946f18a2d014a1c543ff878f12be30dc0d2819d0e062a1a052c6730cd2080c36740739c0a132c62987b913462c944c0806d00d2178402780530b5a140427a84fd142e288c510806f86ca05e2022c069130201b42ee850908ae09dc039404380d2260403680090ad617742658a1f1462000c3d880431446143452384f508ae285c2a2809513422c7454080450e1e0fa4037871505da1bba037ca17059e289451a800300a2013c02982e702360bb406c805f0dde1d5c1368a1d05fa02e4444404588ae151402985b504ee1262021c0090ad6287c51a8a3100a2014c02187550fd228bc0228a1d0f6201a44c0806d0bba000c028804f00a601bc4d189a9164a2dec55a826b105a002c1618185142e140428b8a25144222f451687a908c6017c1d28ca480df03c450d40458e320ae417e80bf163e0d4a021c7b10a5201a44c0806d0ad617742658a1f146a16bc00189f500ba014402780530e1e010c50e82b905fa02fc4d189a1135a2c945bd8b1d1502212c19183250492093c1288133008a1044420894d0b1201bc0c2800a808b0bf415c87b10c1a000c028804f00a620043c98e5b001605dc0c2895f1946226a021ca1f146a0a0c4c0870f0da21ec4306806900da15ac2ee84cb0b5e000c4fa805d00a2013c029800b058602fc4d189a9135a2c945bd8d35156a212c0be8185142e140428b8a251442161c2c2806f01820bdc17f8a750e562e2449d88931612010c195825114320b4c5dd8a2d070e192c32985f5038d010e18e80a50ece010c0228708818327d402e8323064a04941248dd680df16142c389f500ba1ff43938325024a375a004ca1f146a2604518800300a2013c029800914561ec403782f705fe0bf41808a1d04d6044c6658a2f0e1e002c16180bf134626a44d08b2516f62ad45e880d50316288c06087ff0e2a2b1c37782190f520d3c1f5846500bd030606f800313ea0174028804f00a61e443c987db04f609e452f81930c820d5406084cb0a02145c23a8a25144211bc3708a56818301b403480c10bb9062e6658a2f00da01a4028804f00a614340c585dd005a1ffc51287db0b1e297a06ac17d199628bc0018051009e014c50b81851446062c3ff87930fb609ec52f809108ae12547038a2501aa28b42658509048228820c5c0030e2a1bbc10c812e830b13ac04f81571a120a020bec0030cea19fc34b86990c7628b45108a1903262e7c03b8281144604e604f8a16822728d45188051009e014c4e18b6d00160b0c05fc7bd0f7602fc2658a1719a214d451140f180060b0c3dd8a6d13ca19d451680c99732))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0f4804f025a044c219868d06ca0efc1be84c9046a00ca089c8cf14de245c0048a2909ca07940958a1a817b0adc0048a2902c60bf45b482fd00060144027805317b220143ed87150e3e297c51687ab08ba1abc33587a90cd2074413983a100bd01d6306807f144628740048a29144a15d422284cd00ea285c6508cf10f262f5c4e18bde80eb183403f8a23001228a451284cd088a15d40f28a1d05fa01744e780df05b202f428d8a2108661a341b28125124e253c4c2890f022611d42e083c700ea00ec3828c4f10a104960048a290aea000c58e8bd1100a30942528715145a0df43578668822700245148433099a15d44fa805d124e253c4c288ed121e04942e0819b078e0efc0ad803b0706213c052872b0e4e1db203fca1d001228a40898a210866049c51284d500fe285c28982d9017901fe2ba82fd02c60adc03f894f0b81049e3d781e900d6019c02881d308aa13e44338379002a0d042628d310fae06bc091c6af03c60822089c7af03d2287417e80091452000c036806700a2013c029850f0d8a002c1eb87d7055a097c1be82d9142e044c512845510ce047e05480810f51044e2ba84d91556348c509411198723112078c05308ae116c22c83eb15b2017a061c0030f5103062228bf0817f01a4033810f021a01f405540b78d4a2862052c9f500ba273c124815c81371bdc376409582220e1c0f0890e8117000c38a8719145e2b1c37783e913ee3752037c0b70b0e129a02acbd1163a21ba022c9f500ba0bfc1808a748087046c02f401d81160066138805e801301b4034898100322094413881b146628c40048a1f0ad61774265801d144a140427a8a17144602544d18b2516f6010c51587e90f620b3c00181851435010e00c8827146220945198a1f103601a44c0806d001215ac2ee84cb003a28942808a17012a268c59284fd144213d40378a22803b01a44c0806d00322094519881b104e00242b585dd099628d45188051009e014c2bf8a5f008628ac34587b913462dd44d9801d14461ecc28684570a8a0fa4022401d803201a44c0806d104a28cc40d8827001215ac2ee84cb009e01440298a350afe297c0218a2b14621a2c3dc89ad109626845e889a3164a16142c38a1f0b5e27d402e89cf088a002c161801d01be145c0608a210ff60bfc17e83651c6229d45c4847910fa02640618c30803b006450f88251466014c028804f104e206c0048a350afe297c0218069130201b42b585dd099628ac518868b0f72002c161846913562dcc4d18b7b164a12744fa805d139e285c2918e29013e055c1d58281008e03c44484019930201b403480671c0a1784265856b00aa1bdc0528a33003228d400e82ab0f82285c28085170a1a28945108a23088a026c0568a310e221c345158a91140e0d9434881070c4602bc66f895c815b1a5c3dc409b8dee01a403389a313422dd45928b1d17a232f405781070122033c51587110e1e34e4518401d814a28cc02a86f71c0a132c04d8a2b003a289428084f509fa285c5118a210d221efc4d18b75164a3304067409b814a28cc00c8a3500aa01b403489810bc215ac70284cb0e221c3c5188a2f167a332a00eca1b014a28cc515806d00d226042f0801900a6013c24e85ad017e14a451a80550dee15ac70284cb0b5e044c0568a230a1a142422b8a1714421a443df89a3135226ac5ba8b7b16e638dc7148bd10996378c58e86f713ea01744e78a91033a0694368870d106620d4518891d026a0f9404d827b0f261e643ff801d0e4e29d204dc943144601744e780910136126442e855d06aa384a089c4cb167102b60528a331c0a132c3de80a51466006451a844500da01a44c085e10ad638142658bd1094e015437b89a316ea2c9407883650d2230dc31180ad15221c3451840f193562dcc4d18b7b164a111426589f500ba273c5108517142e02cc04f8c3d08f20a04003835f008e068c419812710a200ae01580f8817f006451a80a5146601547028051009e014c3d987b1065a288c515800b0e1a28c434580be815b11145e884a5094e2c744fa805d139e1e3c2f4833b0ffe200c3938725026e29d46bc8269016634da00cc1b5009e01440298981027a297c226806d00d217840528a3300aa1bdc7028019015a3194515816f0ad6132c3df89a313422dd45408bd1094a0df40788a2f152217da078c0350e8a363c0d9830f05ee01440278053143a0a2412f800a815b006402a81b5009e01440298981027a297c22680a514661bdc03680690bc215ac70284cb0e2228c4078850d0a12285c51087c11ace287c0018d7b135226844d68d3517a2212c67884a5015a28741be825114321a9453440f180aa1c3c51787111462029451981b5009e01440298981027a297c03680690bc21bdc2b58e050996288c07885171442359c089891f13561ee2089c44d1c3212946f18c65070602bc6b3806900ce014402780530f7e268c4d489a1135a2dec69a8a811096002c0918091013202840838113023e286450f811584a202b2089c9a3164a26a41f983dd0aaa0d841ff40ad9a8e0c8a00cc055036a013c0288053130204f452f844d014a28cc03680690bc215ac7028a2d1896006451587110e1e28c451785f10e2e02b451085090a2e03c65118115143500660528a33145a312c0da804f00a2014c4c0813d14be113403680690bc2) (q (ReplayFast.packedGroup 6 0x116c22c808d00be0bd40c382a305520b5c06c40338006014402780530fb61ea422b8a5e804b00245148033145a17a40518a33027a28942ba88051386271c1d9891714de2eac4678bd714e2339c6fb864b06fa0e3c1c68a2100121fdc029804f0b56289451685e900da019c0128a230a1e1b541e886c506aa34fc50c402594420024514857503d218344fa805d00a2013c4e7805308d2111403a84cd0332095c28d800b142e3004160806f01661564012812a827b028c519801d05060024514849d1a0a058c09e89c719ce05743d58179800629920aec00914520144027805308ba115452f8a230ade13942a785bc826b000c028804f00a61f6c09a8a5e827b000c028804f00a620043ed8a5f0f5604d622e8a64814700cc51685e9003a0024514800300a2013c0298005135226844d58ab5163a2dcc3258801100a0df43ed856b0aea297c512826b08ba132426087a9015e034426587b3142e288c0058163059e086a019c01d001228a4306800300a2013c02980e10066286422081d7146600144d08b1d06a620044028a2f0f1e1f6c2b5857514be2894135845d0f52151c2a287b302360fa4511889f0226017c271865b032228840c98cb2800b002451487bb0f72132c26b800480eb13346bb40338c1a00740f2803313862db403a8a331392212c028804f00a6002c09e82bf026901d61668e24806703840048a2900060144027805306a620044028a2f0fb615ac2ba8a5f144a09ac22e85470a8a046c1f481b100be044c63f401d943a0bf40198a19056a01d40ae8a2d014628cc71289a1135a2c74425801d0269057615a82fd0bd219f40df864d12e62ad417789c51086396a051c075143a00cc50c82fd01461eac0048a290d2a1a3c5108a31179e003451284cb0a36143c2ba8a171446201405c89c317ae32f2051c075143a0bf409e80a3146104f63d5806d00d62e943538823001a1cec3c68a91145e1bdc2f58cbf06a5028e03a80331432287417e80091452094405188f311da34d458e876d100a10cc2ba8a21179e2892051c0331432094450e82b517b501d650e803314320ad403a89c316da389451980e3014628b2071c71f1462208c24340a3943a00cc50c82b500ea270c5b68e2514662724425871505fa2e9409a407580ea28b4027805100a600245148a1d01c6297c38a80a3174a28c438c8a2f174a28c43d5860d01c228740198a19056a0bf4028804f0006014c005813d0fd21bbc10c82e902661ea209ec7f50dee1b72051c0a3146504d65e48a30814728740198a190d2601440278053001601fe0d1893680eb287438a803314320ad417e871f037e28c42438823146601fc4d08a81033e286a019c06d00d600cc51880750e2a028c51986c1178104ce232846300bd04a60358067035e082a092c06b00ce08440bf820e814701d438a8033146228740048a29057201fc4d08b1d15022f44051857509ae2f7c3c887930fb2129472d8a2f0c920c843558a2c8147013c0288053001228a450e8033146201d438a82b900fe268458e80e314be2a044d18b7b144a03b40518a2d0e5228bc22e804f00a2014c0048a29143a038c52f82fd00061c3437686ef07d2044c2a3856b17b21e4c14580af0432017c005827315b6023a089c2190085038e2b78c02817b0d241d340a3800601b403586ab0cd619a43c58787036607441d08e5b00be1f8412e84610f5101fe0048a2900061eec3de86790d22135c5168a211b16289203ac033146228740048a2900da019c03a8a33057200744e18b6d0f761ef433a86790d22132c26b8a2d14420f5c1cf8a24803b287415c82fd00a2013c0048a290c1a000c0298801100a0d4c3c787db0ad615d45178a5f01c21c34512845d0a8a151c1f4811b003a017c10c86ef00161cec51686790f7624dc4d48193156a31640c84075806628c450e82fd03d201d41a98a2f0f56208c38687f480eb00cc51886c1143a0bf44e18a1b11b6233c0f4806b00ce0ab412f819f00ea01fc0d98a23144a082c558886680ff01ac03382ad04be067c55581b3142e0b64107407591b6233c0358067055a097c0cf81b30416083c0c982d91686285a019ca1d05fa0024514803314660ae453089ad1096003c0048a2914660ae453089a117a22a0458e89a917f6268c5ba868b05fa1fdc3068a1700ea288c03f8889100a02bc2b58575175a289427d84c280ff285c0048a2905fa028c0f2800313ea017438a87270e3e28b407080bd144a115427d807f01c6288458d8bd909da10cc395856b109e130401d8db8817b0ae40048a29000615d426b8bdf0f221e4c2528bf91cb501d65198a6113422f4458e80091452000c23484e300ea28942ba8445005a1294402851d06fa1c5438f8c5d145901d60048a2909c6285c53089a115022c7434581e500a2013c029849d00ea2884282807f1112123c40280af14be15ac54b407f80061c5438f8a2d0d622e4a03ac0091452138c53089a1163a028c4d48bfb1a6a268c5928b750d1601744e7843306ca0f1c1df803b109e2144482807507261c7c4da8e411922081c382855b152501d61b280091452138c02e89cf0bda0ce408b8c3708ea088462740338c1a01fc03a8033142e0b6428380be806701d4306807f1446287417e800914520144027805302c60adc05e856b0ade297c5b1845d143a0adc0048a2909ca) (ReplayFast.packedGroup 6 0x23e0048a2909c613c42768a23142e309c51040438066289451980c9005e0024514801d001a1c540128005135a212c4d08b1d00a2013c02980430236200c2b5856f14be36cc047411b803a003438a8025000a268458e89ab16e626b4425802f0236288c028804f00a604d43cf800b032213141cf8a21036a045c09c411b803a046c3d98134823700740048a29100615ac60b808f801e285a021c033144a28cc064802f003a010c511845502f1010e180800d0ffa1fe40048a29003a1c5401280051356339c4d48bfb16aa34d44d18b750c8a27d402e89cf0332010c0478a2106ca2fdc06988410e56260c62a8221043a30dc643873681a7109c6de408f801228a400e800d0e2a009400289a916aa268c592800313ea01744e7839f1726362c33986b1146206cc50c872503de065c04b40438006010c510839f1726362c33986b1146206cc5688a18808709ac5928b75001228a40018051009e014c1b28ae719fa1e543cb85eb0dee184423c8a2f0a9e024452f86ef0dda117410c83e900be010c069808e819300cc5128009145228cc00e800d0e2a009400289ab19ce268458e89a916aa27d402e8051009e273c02984cb023628840d88a1701a213ec51180c9022e0bdc3fc87fd0602066413582a505520aac16981b3001628640f781a314720c740fb411786ca0024514800513422c744d18b2516ea27d402e89cf022e033c23e84790ab61e443ca880316ca2b9c2bd82211a35045e1b28009145200144d08b1d13462dd400e89f500d2019c02e8051009e273c0298091020e0b4c0058a190346026411b81170f1e17bc4018b65106a15ec5c441b586ca00245148005135a212c4d08b1d13462c945ba89f500ba273c23e84790ab61e443ca880316ca2b9c2bd85b318ea346a064c4cb146600740068715004a00144d6884b05fe1c9c1148a3101921aac50c82cd064506c65198033144a046c0048a29003a003438a8025000a26ac67380df02c605742938187803a05e63d98178830b1ff4192411b801228a400e800d0e2a009400289ad109626a45aa89a3164a000c4fa805d139e0e7c5c98d8b09ee141433986b11462288c50b81b314321c9439382cf04a237c40f781f7060237ba019c009145228cc00e800d0e2a009400289ad109626ac67389a117a218342ba84d7005a00cc51887250e4e046c0c28163059e17043b0832a830b288401680091452135c2ba801d001a1c5401280051356339c4d08bd113522d54001805d139e285c2888a23088a06640cd84a506fa19a433986b103662864166825103de07ec54988510035046e5188009145228cc26b849d0506000c4fa805d075610cc29285c101be056c5c4887d1b420df4334867303ae1b3a019ca33005a002451484d7093a00740068715004a0324354826b1442147429280df0f660024514801d001a1c54012800513422c740018033172e046c09ec0f10f51046e17f8301005a002451484d70aea00144d58ce713422f444d18b75001a007414189f500ba273c5178a910bd61cbc11b861d17121c0443e86ff1b4205841d640c9946601b4035878706421bdc5178a910bd632aa012c0030cea1a4c064400d803a0024514860d0006009433a80d9144a003451986930cf21a4434584d7005a286451680e1144228c403b8b9903ae285c290873b0cde0b3c19683b706fa0f243de849913422f440a9400d803a009408d844114321a543478a21146204f451187af0a1e003209ec01d004a19d406c8a250236110450c868f1462014c028804f00160cf416b8a170f56027c5d2800d0e760eba08dc01d004a19d4306813c81b319d430680d91466046c09eca2d0cfa286416a8c85024a06ba08dc0d9146611045e78a190d2a288206cc67500061a4c33c8691143228b45358a2080e31eac0c28178804b00740048a290fee18344fa805d00a2013c4e78053004a0bdc18082ff04d603645198005134626a44d08b7b156a2c745e8813d030e12742ba84d7153a16ac3ff848f015e1e443c987d914be03842528a2f0a8e151408d83e900be05c41368a2d0016392c161807104f5061e0048a29003a009417b826b01b228cc00289a9156a268458e813d13562dcc028804f00a628940bc81870ffe1e3c3d98a230016138c161819105520a940d9818b145a075c50c82e10346353465a4191801228a405780d10446285a0c3c0091452007401280d91466001417b826b13522ad44d08b1d027a28940bc80ed13562dcc028804f00a615ac2b78a5f0a8e151408d8187015e034450b84f102c60b3c0798051009e014c005809f0f66288a0c5c5e90c99061e26482a906fa0d240d9865300be09b4516413d801228a4028804f00a61e7c09e80091452014402780530aea135c54e87ff091e02bc3c78a5f055204cc0d9826d18f903660048a29004a007413582f7050618340018051009e014c06c8a230f561ea40c389c3138e233c5eb8ce7030a01d405782a500160aac16b82d5142e08e450c418784d6000c3d48009145201440278053030e04f6512813508ba04f20c3c26b0fee0024514800300a2013c02985750ffe1f6c3ec8a5f145e04cc10c82f50a861bcc56c870d0eae11040ec81b1032106160048a29144a34140b1815c81b300743d780d902fb11540bc413d94be15bc3ff40d9803a09ac3d780030f52028e135804f08ae))) (q (ReplayFast.packedGroup 6 0x1c543a28a19145e079c37c8766813b05cc0048a2909ca27d402e89cf088a386401385771712360458481a1039102560018001146a01c430680e100da019c356866b0cde1d141cc871306f60f64196822c80f7000c0008a3500e228c40048a2905160bdc04e8095146613c408e89a117a201ec08e89a316ea01b40338a2f1366069c1aa83d90d622ec204ac001012a28d204ec001146a021451980958a1e1ab43d7808f902e1f42042c003000228d40388a31001228a4278811d13422f440148a2f00f71d1440a86730ad60df41cf8a13144900a634585eb005101c639f8c0880df02bc05c8b051449015614680af15b6041a022c009145215d45e88b1d13ea01744e787930f32098c1308b970ffe0154253883504660a4a017ca95001500963d7822b092a11641bc401d8026116c4e640018002287a006c2c51a09000600e800d004a01bc012801d0002289442381e9143200bc43380a908aa1ebc001826e805f00bc511404387ae0d041bd402f804a0034022801d050600940008d05144a0364006802f0e2a002451480031b9e288401c8365008632541e1843306fa28c4353866880870074141802500022fec4aa8070800300740068025005e1c540048a290aea010c50b80011442021450c807b0066288c518808f174a28b2047c695001228a42ba89f500ba273c04a408580022884012800d0e2a0074036806b00ce110416a8a2d0e3e17a433d838714621b046428787041e064c37b81b317c2187203dc0250f5e000451080091452010c50b81630aea0074006802f03d21c544fa805d139e286416580390d2a00cc5188ba5145a1ca41c38a2f03c2220448780f9078602441aa80f1093100ce34a80390596058c12884330b82254c4aa8bab025a34d40fe8c950c32321a000c49d004a003438a801d00f600cc13587af00061ab4000845b0f5101ee0048a290086285c2ba801d001a009438a800300a2013c0298a2304d6002c600854f14be1eac0718a2d0f521ab4232800080df1104022c0e31459010e0048a29003a003438a8025008628b4220826b005e0b5c5d28a310e3228bc0228a1904a21c9c34785750506000c3d589bb0f5228845118365088a27d4034806700a2013c4e780530016020c15f81a3020e053c0578099197a24d449c8b7516aa187c0fb85ef1af222a40e6404580061ebc09e4043804a038c006402f801228a4017849d09aa13642668a21142e288c16b89bf006728b44ca8d6c805f07a414180091452000c5128d0509ca13bc5118a210f5e11540e9836f16161ea2012c01d001228a45198025145a00bc26584e309ae13c45118a25142e20bc0688032805f00245148a33004a28b433c80051356339c4d08bd1163a26a45aa800d0e2a1ca4517871f14620c8439a8733003a0a0c4fa805d005e28942ba802d008602142e0804501be14941d5843712421cac180806f0f222e5a022c009145200bc5128575146600945168679000a26ac673801d0506003439987350e3e28c438a8729145e0c844d48b5513422f440168043010a17042de8b1d00ba273c50b807b06022e5c3c884a5184a192451084370a221b0c4918a2314320114627407b93ea01745c4884110fa249403d8da0810b19e40048a2913ea01744e7816102c6056c5c4872b10fa31546d08649070e28843618a19008b0b340f740438cf200144d58ce713422f440048a2913ea01746e0816302b6285c5c4887d1b420e1c5108511144611142ac836717e100be0048a29146600945168679000a26ac67389a316ea17a40178a1702c6021430d804307f2317a021c009145228cc0128a2d0cf200144d6884b005e285c1678163001a06140048a29146600945168679000a26b4425802f142e0b3c0b189a316ea02145728c75008626ac673815d001a1ccc38f805d139e17040228a931246061c21b83ab0a4d01160128a2d0bd200245148a330cf200144d18b75010a186c0178a17059e26ac6738b73001a1cd4399871f13ea01740228a7d02c617046f08bf4808b00245148a33004a28b433c80051356339c0178a1702c605740224085801228a45198025145a19e400289ab19ce00bc50b816302ba0b3c4d6884b001a1c7c39a87330e5227d402e808f01921c1c04289790e5601162bd81870332288a021c009145228cc0128a2d0cf200144d58ce7005e285c0b1815d059e127407689ad10962dcc006871f0e6a1ccc3948043015e03cc022808f013a032610f832a813b002451489f500ba1c1c04289791bc215ec395408f87fa0fdc2e1408580ba273c4be404581220b3c0048a2902c619e400289ad109626ac67389a316ea17a402e89cf15ca186c63a83550926288c1b28473013a0d9c70080e8808700245148a33004a28b433c80051356339c0178a1702c60574167801d001a1ca4517871f14621c54262837d10b606cc38683210006014c3768349017a2c2c3618166805f00945168a33003a0344021802f0065010e00e80d1001228a45198025145a19e400289ab19ce268c5ba800d0e6a1ccc2f4805d139e141427d8a21144632cc61b811704421ff4022819917ee2a4a019c679000a268c5bd806900ce014402780530212043404882d30616002a012ca33001a1c5400e8051009e014c012800513522d540198a25019200bc04780430e4e1cc45188a2f06421aac50c80851a49) (q (ReplayFast.packedGroup 6 0x1744e7825515ca06946b98d8110a205640154085945a17a40018053144202f404d8c3680df2894222837d001228a4028804f00a628941d484a506960d240fa400f801e286a02dc46108be017a014cb1908e9003e0048a2900b6288c27280291442003c0008a35000601bc3a2808f14662f3c3568a250cd2111404a8a190882287404280b904be0a34691809c812b000451a806f0e8a000c0148a21011e28cc356866906fa08f45188bcf144a036402d8a23001e0b140d1868f012a1e5c30e896711722b4450f4095888a027c0048a2909ca09f44658bd104261292047c001146a01bc3a2805b1446027c0048a290052288406f860d0f6e0b2404786b10d52286451881a316fa0322047c009000601b4033866917260e64290837b07b101be02d8a23013e00a45108001146a0024514806d00ce28bc2f5808f14660b240378a190d621fbc518868b01921be44d18b750c3626cc04a408f8c1a01b40338bcf0d5a28941d7804380860f62037c2c5001228a402d8a2309ca00a4510869301ed016e0148a21001228a4028804f00a6023c51984f101d228bc037805b0f82075c50c8693001603de58b81a30bd6000451a806d00d62c9c30e8a310dee1cfc354878681df11641b7803280df023c51980291442003c50e808501de2684540806f143503be0428009145213c43de40e98f6603a2037c06f04be0a32074c0291442183407080df01d2004c22c836f01521262074c001146a1d140478a330052288400780e5001228a4278825d16162874042806f167e0a32047c001146a1ebc0148a210d5a143c04740338922281c24c402981d228cc0078029006628c450f80f714321abc30680e1000228d400187ab102e1f443e987f50e261d14406866b0cd215ac25a81ff01de289207bc00914520b2c01c825103f62d544798c8a81d3287c0008a35001228a40198a31086600a42778163059e35ec4d589ad19ce212c2e0856b01ee1be4517874501d103de0048a29006628c4219816309de00a41678d7b1356339c2e0856b135a212c4d48d35000228d43b2871501d100ce0008a35103200ca072c0f1154500ce0008a35047a28cc39f8029001228a4277800f00da01ac3c586ab14320b4401c8032816b169c406407b95ee1872026c30f006900ce3df89a916aa2bdc0fc4029800228d4348868d146608f4518400f800228d400181b30052288400786750d1a0394335400f801e28740428009145200a451084ef0366000c01986730cd60df403d86ab0d4e286451981b7037600e43df89a913562fec5b983c50786109c1ac80b1009a03da058c9f500ba273c05a80b114ed01360048a2909de1efc4d08a81000227d402e89cf02c6056453a804d106623a40588267060e0a2a089c009145211540a98a248223044c2a340ff8bde05cc30e40f593ea017407f407b800200245148029144213bc0078a1d146210cc03d89530066021447880f5143d03fe0f6873881eb28d40048a2902c617042b580e996ce205206cc001146a1bdc1a84093927e287a03dc009145200a451084330366000c019867306fa19ac0078a1d010a13bc0968b6d078a032401c8297146500ce0008a35001e28740428029144206cc30680e1001228a400180530e2a1cfc3a28a31145e10cc2f586f90eca26241d98b6d006607540648a19144628cc35781270cde04a400a83a4806700e42f58009145210cc2778051009e014c1d98a6f025a2f5c5b681d5192a0324511835514661ebc0e98a250172050407a8a5f01222e82007c009145200a451084ef0c1a03840008a35001e28cc2208a1f1432058c34a82cb007200cc38a873f0e8a28c4517843304a217ac3b68989076629bc5d581d501f207f4511809115220092019c0291442003c51984411432000451a8a1f001228a427781b3000619ac3538a31042600ca007ca1f005228840078039000228d43e08691001228a427781b302c635ec4d58b7301ee02bc1de400f84d6287c0298051009e002c0008a350f8200a451086910506002451484ef036619144fa89cf02c635ec4d189ab135a2dd45b98ce710960c3c15480af01e603dc4488093001e08bc0e588a9161235e4472807b02760c2203dc691001228a402e89cf0b8237041dc885d034a187a007c009001e28a2038c30f054500a60d98029143a016e02d8a33022200245148003000228d40388a3100b628cc27880c9134626845ba8bd101b20e6403d8b0b015e0bca06cc003000228d40388a3100da019c3398745145e26cc23d861680f7000c1cf8399144a2c2c04e8443088a03fc511405b8006000451a80711462002451484410d5a287c50c866b02c60b2c128868f0e2a1d1451786f90ece016c4c840298006000451a81b300e228c430680e1001228a4028804f00a60214014807b11be0bbc48f89ad019228cc5e786ad144a19ac33784d902821d141be8399013a297c50983ed088631e2064c4f1023900a60008a35010a000c0d980711462002451480b900de2894511839f179e13943378673146619d435887150e8a047450c8a2f13521be40148d351a7501ee0428c5b00f502761be839f0952289204ac35507b1021615b8a1e80f7000c0008a35036601c45188645001228a4717828b00f60bdc51184e5012a28cc042868b023a268c4d489a1164a34d45e8809d144a0e7c33786730d62) (ReplayFast.packedGroup 6 0x28a42768a3108660eac0078a1700d6019c028804f00a600cc511800b18c204744d189a916ea2dec69a87650e2a012451686c70bd22b9430d819306aa08441698a1d01e2097c32f84988093000451a803505c60392019c01d1462183407080310fea1bdc50d8365001228a4276843318c204744d189a916ea2c945fd8025078d00c60048a2909da00745188433001e27d402e8051009e273c02987b31446002c1b28c610f72268c4d48b75164a2dec5fd83c7004a1c140d48ae70346067401d884f10a230ec6278474804b0d9400789f5139e30dc64080cf0bde17b401d809915e900760048a29003a28b40008a350fde1aa451084ed00d601b439f87890dee1aac50c8a3f145e17ac01289a316ea01ea012c051009e014c0058c610f7d007630680e1001228a40018051009e014c322801d0996138c26b84ed1446289451087b308aa01943d4849512ce097404888d50016318413d401d800228d451f8a2f0bd61834070806d00ce1ee44d189a913422dd455a8bd1003a288401287f50dee023a012c64500ca288c0008a35147e28bc2f5860d01c201b4035806700a2013c029832d001600c41be806f072e192c1bd871507b21e2436186f7004900c6036806707ae0f4436183551a82286200ec7b9135a212c4d48ab513462c945ba8001146a28fc51785eb001e285c0048a2913ea01b4035805d00a2013c4e78053003a1ecc1968a23001602fc61b8ae7034631840d2819d0dee28643c482d30e2a2aec50f8a1d0c9a0e140a5809702b60bec192401d8f7226845e889a316ea28bc2f5860d01c21fd437b861b186e0d545118033022611541c38a24801f02540008a35001228a40078a2d003a2ab44d480851466259c4258a1f02c6183407087ab0fea00c419282f7102215ac195822711aa014402780530016026c0d180491431026e00182790502097412f809f0f52287451184550145012600e896711aa38a404a895d17a2003c5168001146a002451489f500ba273c0c9819d00920b5450e825f05f609ec048809f1446219c51284d91c96284a04ac01d155a26a40078001146a18340048a291032205c5278a3309e21ee2042c4f1190500ae1d483d0803b00ac00e8a31001e28b42f48001146a18340048a2900a2013c02980e1147e20643d987f50dee0194510867b0c360d54019844308aa115c5128a5f0b4e15b4406871503b501960008a351032183407087b30fea1bdc51f8a2d00ca2a442878a330cf22b92032c065000228d440c860d01c21ecc3fa86f7145a17a40368067119a0f6436a8a3306aa122c30d40658c1a03840008a35147e1ecc07788190fea1bdc51685e900da019c029867515ca186c5488355041a0f42015c0091452288c272801d1462000451a800f145a17a40158a330f8219e43df89a316f628fc036806700ca2884042808f95ca186c548835507b21b0c50c8255143502160008a35147e28bc40c8051009e014c41d86c3143208e40054065801228a451184e5003a28c40078a2d0bd200ac51987c10cf21efc4d18b7b164a0144027805306ca05ac005402b800228d451f87ab0c9e0b9437b88cd0cea1afc198861a804b095450c401d801e28b433b8001146a1834070802b14661eac40b87f50dee003c51685e901be000451a8051009e014c005825515ca186c50c81930092007416a8064803b183403580670416063c3628a2106ca288c012801d0151019650e8355001e28b42f4800300da019c02880530366078c101801503121f443d484cb1506110c51283a901720f4c54583871441012603580670fa61f540b682088063287c1608a1a80571f040048a29001e28b42788c83135a212c028804f00a6002c018802b143e058c09f402b80a60144027800b006200ac3d980091452003c51684f1190626ac5b989a117a226a455a860d01c219dc2f48ae50c3601243288a1f02c605240a38a2480930d543d9800f145a002451484f10c1a038406f80030c92044c08f8498806300ac23480091452003c51684f1190626ac5b989a9156a34d433b85e913ea01744e7818b0c963244018825515ca186c3b2876701fe06941978433085608941b488fd1206229c546872b118e01240e380bb1122094a018c0091452003c516867709e2320c4d48d3519222ad42f4864b031626b442589ab19ce2dcc4d18b7b13ea01744e787051c5205dc50f816300ca052c5d7840d027600c45c48e4b112221f414380c68057014402780531446021438a800b011e003c5168677001228a42788c8313522ad40c58d350bd230dc3b2876708560894015408f801228a40078a2d09e2320c4d18b7b164a027c0ab86190501021650d8a23001228a40078a2d09e2320c4d18b7b164a17a44fa805d139e027c0038085144230dc1b285bf0e061c146334085801228a40078a2d09e2320c4d18b7b144602144d58b73164a0eac04a8255011d02561d58a23001228a40078a2d09e2320c4d58b7313462dec59287b70c1a1d6c001806d00ce1bdc37c8a2f0dda227c1e986c903ca023e0958a1e810b288c0048a29001e28b42788c8313422f444d48ab5000228d430680e10cee17a40018051009e014c1be86510c9608c43908717145e01bc04283ab072e002c01586f70dde1bb41f5859d08ba0442015c00f145a002451484f11906268c5bd809f000e26ac5b98b2513ea)))) (q (q (ReplayFast.packedGroup 6 0xc3d4800f142e01a4033804f0faa1f4c08385070a360224365804d01b9009e0008a35000a07a43d587f5000e000c3d4800f142e01a4033804f05b21f543e981070a0e05b4044807101b9008e50c8d35127d007e00281e90dee01cc002800106b9007628380dc800f287c3d0800503d2000451a88170fea1bdc0298051009e002c1358a1d04ba1834156827105c606bc0038a190fda28b411e80350e25001e002800f142e01ac033805105b2048c1084005803a1f940118a1d00062994027805100a6003c50b800700d2019c019810f099628cc0188001146a007450f800513422f440048a29020e02bc0118a1d01a228940a08a5f00160b0c4d6884b13462c9440c8a310c1a03844fa805d139e110c22b8133004e129c51181710aee00dc050809900521bdc381870502d221742d9801e8053014c028804f001602840078a17000e01a4033810f0996008c50e810701a228940578a330062287c00289a117a212a401389a3164a2dd44fa805d139e01940148a4300f2187201bc0091452003c50b8023143a01a400380670066041c0688a25146600c40008a35003a287c00289a117a2043c26580af0886129c2bb804f00a2014c0a08a5f026605c422b8a23004e002c16189ad109626a469a89a316f62c9440c8a310c1a03844fa805d139e035c65680970ab2156c2d985b1049228f40b44033943e28cc0298051009e008c50e8007006200144d08bd1001e285c0048a29000601a4033826b0f52020c012845708aa043452f8a25015e135c0a040258906020a011ca1b00462864519803100fd008e50d8a1f004606cc51982b9000e00c400289a11502268c5bd800f142e01a4033825f00a9008e0038a33006201ac0338174800f0aac5198031000228d400e8a1f000a26845e889a9156a2d544d18b7b16ea2064518800f142e002451489f500ba014402789cf00a6001c50e82d304d60c3c0058a190346094459381f7145e06cc15480af01f603440818a2509ae050452f8dd91446111470c8d01095215ac2bb8099102a1d1451685e9004606e4725400794360a0c1558a330062000451a801d143e00144d48ab513462dec5928b7513422064518860d00da019c12f82dd03ca00cc5118ca3006e0094510803b0d6228b42f4803f00f6186c00383550e2e2e0c1e8403f8bd2097c0008a35003a287c5198031000a268c5bd8ca313422a044d48ab5164a2064518800f142e27d4034806700ba273c37c87030e0a001c42e8c550122026408480af051a38ec0e18721106a0e2c325403b80da019c02140259466002451484e313522fec4d18b2516ea00740008a35103228c4018800f00ba273c1b28433078e00946f4803a806f097c0008a35003a287c5198031000a268c5bd82ab1946002451484e305060b740f289a917f62c945ba89a1103228c4007805d139e26cc368800700f61c0c3828a9310a200ec01b8bb3144100de0008a35143e28cc0048a29007e00da019c001146a007414182dd03ca097c1558a330062287c00289a1150226a45fd8d3513462dec5ba881914621834070800f142e002451489f500ba1ecc49b865f0082132c4d984fb0a2228945108b5308661dd40198619077e0f1c1c18a45007501060348067009e1254042810880671b443d989a1150226a45fd8d3513462dd40008a35003a287c40c8a310c1a0384018800f142e002451484cb09f614440828a2514422d4c21987650e2a03c424c83550c36034c2f480f4806328cc000827e803b28cc0008a3502de28cc0188a21006628640208a2300a60144027800b003a28c40048a29000228d463084e3023a26845e889a916aa068c0078a17143e011c1288a1d03ee09ac0d9830f0552204405780d10ad63864512404180a60144027800b006628640d1800914520074518860d01c21ecc3fa86f7009224dc26b8a1d02fa2892019c05300a2013c0058c610c1a03840078a1700d2019c01982d3143a097c3dd89a316f601040238a230f6614440318495010b116c22a80dc808f00040298051009e002c63080091452007451887bb13462dec12f89f500ba273c2718ca3126e09ec0d2819d013201ec02386f90e06184c62a8c3b17e21bc42a788fa80f7002451484e316ea27d402e89cf013201940148047126d00a65928b750051019604c8009145227d402e89cf0ab211cc311861b034a06742f68a86800f328c0048a2909c600044fa805d139e001c06b827d1a4215642a7886118aa21cc729404180a60144027800b18c22b6a019c05300a2013c0058c61001228a400e8a310c1a0384019804100f6288c03284e31346047203dc001146a183407080030f661fd4389830f04d604bc0e782a280cb2c940008a350122014c028804f001631840078a17001228a451180bf0156138c28280fd010228941538cad0366075c2a78a2d0232216a020c09100a60144027800b143a097c55e87ba8067014c028804f001631840048a29003a28c40078a1700d2019c020810f015e132c2888505023a288c51289a91342111469a8bd1004e32f40a0856b0aee297c0008a3518c20024514801d14621834070880d1022287c38a82f702f632443b380c5014900c60048a2914660074518860d01c213b401887f50dee00cc50c8a1b009331840d1811d13462dd408040338c1a03845198031003a1fd438986f70012) (q (ReplayFast.packedGroup 6 0x1d9438a866906fa0e94252834b069215ac2b6880d1b9a297a01ac047001a000451580091452000c31c86f7008201545188a2f08661a0438b89691331003601a8a330cea0034512800114561acc51886bb14321a845168057146a0e1c0048a2908661eb426a800300a2014c01c86410dee015451787530e2e17c44cc8817151225c44b98a71101e15ac57e82ef13120bdc1878cb1078a1da450e879903d607cc14440398cea000451586b314621aec50c86a1145a0e1c3d680091452135400189f500ba273c3188d2913ee06b40bf806100722ba45e88999094a12a451785730aee02bc37787150c96194c2f981bf181a28740598cfb054d00e60048a2909aa000451587ad0d4228b41c386750d6628c435d8a1900a601440278d2900c218c40d6801113ee10cc001806900ce243c1e28039142e01944b8891f094a12a42b680af14be1ea422b80ab020e1f3c0844065801228a426a83870866243c1e289850006266451786ef0e2a36d43b640618006356202bc387001228a421984d513ea01744e785750e3e07744a78985121e371c2e0876d0eca0f141df824704a209341fd803903d62a4c3298061156a04c44e28804806b00340008a2b006a1a9434f8a3100ae28640048a290866289426a83ab000601440278053001606b45f5801502fe26a41d28d350ce61c5471f8a1e80c715d466540578cea003401a800114561a9450c869f1462011c51280030c821bdc0248a1a809b2ff44c44049801228a421984d517d626a469a8092806b00345128675000228ac0018a2d006a28c4024804d15d226645178055008e190202ac0010e1e28aa026c0091452289426a8c6a8093002451480350f6e0eac3668a2d001a289426a8675000228ac10082050f7226a44d08ab5009a012451a8575048101260298051009e002c1598048809b00345128675145a00d43db83ab0d9a08141008193008628d40af8049943a00fe1358070806b00345128a2d070e002451484d50cea000451586b7143200d450e82bb008628d450c82bb037e01040008a2b00061efc4d48047156a1904328803f13ee17c407340358082000451586b7001a28945168675006a010c51a804710320c6c5a6404780022a9a021c009145213540008a2b0aea1f0c4d489a1156a090201acce5143100360008a2b001a28c435986b7146628646728a1b001a28c4020800114561acc5198009145213b435b8675006a28743d88043144600245148a3309da1efc4d6884b13462c9450c80011456000c4fa805d00a2013c4e780530c8234a40d6817102fe030c221845d14be153c6c98a0d08ee11d450b80a106c20d5c06888350552217450f82f704960c8a021c49d01da000451580030f6a11543208491093206b427d8011015100d601a8a1e808300043888a2a806b00045158a310d6628cc33a869f145a1efc4d08a810d6e28640df825f05120bdc4d48ab51cb628d401f880f0efe00d201fc7151a96193201aca3100da01ac1c4400d8cea000451580091452000c219803514661eb435d86a1143228b40068989143e094449f876d0dee1c5438b81430c8228bc0c086ee801b127407680351466074c0008a2b0d421aec33a800591b629bc5118a2d143212741d5806900ce014402780530016003401f825f037e00141468a17015e141c08480830156131400983a6807f28640298051009e002c0048a2909c2341404f833314910036157800c806b19d40048a2909da2ff401a403d801228a427687b8806b00243db875b093a03b40008a2b006a1bdc01e882b01a900f601a86f70cea0004515800300a2013c02987b10c82064c01d87a708ba016c0468181001624dc60e82f48077064c0008a2b0f62000c028804f00a6002c01bc93714ca287201ac989001228a421986750eca1dbc0008a2b0f621c540018a1f04a228643528a2d0e2e28bc38786ef0c820604174805b0f5100861aa849d08d2270c4a9800114561ec40048a29000627d44e78057033615d42198ccb02aa28bc010870f11fa190401a8a8d02e206b201ac0011456002400186390c821af4102851d017d00ce34d8c18803b02ac0348067009e0b6405f801d020d00c6139805e80530004515806b00ce06ac0c4820a803f00245148a21146613b40298051009e0004515800b00061a943da863f0326124424c8525012201dc00f8a1c804f000451586a500d6019c0d5823a804b09cc00c401f85662cca007c00114561ed402981e9001e12641b9805f074a00f2007c00114561ed400785130151003e0008a2b16960b64054400783d200045158009145215ac2ba8a2510ce13e45318d3115bd00160df825f001228a421984ef00722eac46d812d03f607e41468c95078a091c0ca832f070a02c2000c001146a001440b8005000228d400f853b144a08f45168a3f000e000c3d587a9001e285c0348067009e00940138a190cfa331456e814d021100960028001146a007c29d8a3f03d21eac3fa800700061ea4004804f00a60edc04187d108ae1dc405a401f800a1eac0008a35000e000c3d4801f001e285c0048051009e014c518800b0052020c012845708aa1f542d38a1f05560b644088a1905ee1b72014c05300a2013c518800b000228d400f80271432068c3478029055638e450f88f113120452014c027000228d400281e90f561fd43068713000e) (ReplayFast.packedGroup 6 0x5c0068a35001228a45188433000a0d5451686810e3e006422a8a2509aa007a00cca31001a28d4516871f0d02014c1d5800515aa00240008a2b000e005c14a80d510560dcc3da8a2908660d5400e801f144a13e400c8866803f15d41c383bf03ba243a00cc003098a1ea403e8018803b0004515800506e61ed40048a290006132c2778495142e029c02f82710f51005e0008a2b0f6200141d5837706860d140048a29144613840068a35146210cc1aa800300a2013c029801714be1ea417580cc802f15bc223854f173a16e2006c007001a004c519400d800e00345178017145a00245148a1f146210cc002835509da1a5c00e8a25070e0efc5fd89a902ca286a00ec023008e000c00e845504e2007a011c007001a28bc02380050756000c1bb834506862134379401f800a0004515800306e600c43d44017800a0eac0008a2b0006014c3a28a730dda1bbc1bb83eb0f6a115c02b8aa2801b28c4003801314661a5c00686fb0dfa002451484ed000228ac3d88a1f086600141aa800300a2013c0298017145a007c512802314321a9431d81930016059449b89a9143a2fec0eb8b8d077d008e0048a2913ea01744e78251059a1f0c4d489ad1a6a212c0118e3e803f00245148a1f13ea01744e787b9135226b469a884b003e28641288e3f059a008e195871d0e36056c45d401f800228ac3d88003004e1a9402d803b0c75005e34b8009145213b40008a2b0f62287c219800506aa000c38b85f1002e28943dc89a91a6a2fec55a8e3f078e19340d9801f06e6009400e401f9432002451484ed0f72268c5bd8b25000228ac3d8800506aa0eac001806b00ce0174028804f139e014c5118377068a1ea401d825d04120aac005815719460c6200bc6970069004e0008a2b03d2205c06a400d801228a4518843309da00340098a2c801b002451484ed1462287c2198001145600343dc80170d4a008c4d4400d9462001c0008a2b001228a4276843300a2013c029800d144a00cc3528a190092002a006c00114561ec450f80030f7211544d4803b1a6a18ec49f80b6800f00245148a1f146210cc0028355000228ac00186f700aa18bc5178007146613b434b801f00661ee441789a9001a2fec38a8717077e2b245164033800228ac00283730756014c51283a5006500d645e838714f500ce34b8009145213b4219800307361ee451689a90cd234d459d401f9466015451780011456001431786f7002f00141d5837706821a5c0048a29086600d44d48d350eca1c5438b89ff1459001e02a8a2f0dee00245148a31086600141d580011456014402981e900c2205c3aa801700aa01440298061102e1d5451786f7001228a45188433000a0eac0008a2b06e6001c22a8481144a0e9400f8b351229001e0308817146a28c40008a2b000a0dcc02a8a2f0fb218bc31b86350dee00245148a1f000601ac0338051009e014c3d4825d1616002c50e8007055a2f6469389c5036634d41058033143101860f480011456001431786351462000c03087d1099601941b98481004a1ea2032c00500a601542da8001145618d40048a2906aa0eac0018051009e288c1bb83450f520bac17185491022297c2b5854f088e2e742e4406183d2015451786f7001228a45188433000a0eac0008a2b00a2014c3aa8061002f0ddc1a28341002d018602a805100a61d5451780011456001431786350dee00245148a3108660eac1b98b4f144a0e9400f8b350d0228b202bc18d006101360c18030802f2cd45168681002d007622a87a8801f19a4516400d801228a427686f7008228c42198765162a1f0a002c00114561ec40078a25003a28b400180011456003431c8041146200145198697001228a421986f70c7e064c076806900ce01440278053001600d44d189a916f634d43b287150cd219ac1d0817f00be016c5f287a9173207fc12e80870102287408384990566285c5a18a22806b002451484ed0159007600180011456003431c8041146200145198697001228a4276843300aa28bc37b80138e2e01343b24005801228a400180011456003431c8041146210cc02a8a2f0dee18fc00780ed144a014402981d3002628b43a98681003a286401a8a35006600144c440358006205c54487d1095e212200eca2501da000451580030356016c00b88170f520b8c40740178be228c438b8009145201440278053146a1f643b28987130a25dc58e86d719960f6c2b5856f0485004e0078a2500060004515800d0c72010402a863f0026009c030805b0742017c00182730f51004e0018001145618e402080550c7e01440298be51a5205fc337866b0eaa205c3d484b10fa1003e1d5800d093a00d45168003000228ac023863f002e015c31c804100aa064c028804f00a6002c5f28441143a097c030837d074a004c1a5800f144600742228a17013e0ac44b78c2b04f901860008a2b00060144029866f166a07fc3aa88171349015e0018053002a05fc1d2866e803f28c400480571451005e0048a2900060004515800d008e18e40208a31086600d451684d5093a0eac5198697003e005a02bca350e3233fc031401f8006000451582950c7e00e43d48183003e2f9201cc00300a6116c22c83a500be05fc3374017801228a40208a3114661bdc24e800300a2013c0298a230a3a111469e80171352268451a8d3517a2))) (q (q (ReplayFast.packedGroup 6 0x145108003032618fc1ba8a230c760154517804114620d5437b805300a2013c0058ca3004a008c519402580a60144027800b143e328c0048a29032627d402e89cf004e321450b8a1909ca058c04f815104a2007444188ef130e03cc07c8df1026e07c466a893f0e3a2852011c001145600145108003032618fc1ba8a23001228a4003837116160d5427187bd13462c940118d5908e9008e0298051009e000451580051442000c0c9863f06ea288c0048a2909c61ef44d18b25000e0dc458583550a9e297c6098a25088a11e400180011456064c31f835500a60144027800b000a28841ba8a23001228a450f863b008228c427187bd13462c940ab854f14be15644d089ad10962f440038371161601744e787a9026605c40078c75065621741288304801f05c4235805300a2013c00580990506287c0048a2913ea273c0ad85b3094a11bc1be887b131620cc1c68a2c800f287c0298051009e002c0028a21000228ac0048a29000601ac0348067143a0ab412f80071466008c26587bd134626a44d089ab135a2c945bd8d3515022f44673884b0052288c65180250a0a28942228b5300560d541e48479113a02442ac802d0c761bdc0208a31005e16cc2db8e19015e041c16e820b0366067c18e876f0ed619fc38a800e805f287c0048a29125e0294195402d80a60144027802e8057014c028804f0016287450f82ad000e28cc01184cb0f7a097c4d18b7b000228ac0018a950c7d00a650f805300a2013c0058a1d055a001c519802309961ef44d08bd113462dec12f800514420004515800306ea03ac14a863f06fa064c0898ddd04f9009650f800705be285c0298051009e002c50e82ad1466008c26587bd13462dec12f80011456000c0358067013e2d0c0c9863f04220d5400e8a18804700245148a1f000e28cc0298051009e002c50e82ad000a28840008a2b00da019c1ec83d716060d5451184e30f7a268c5928023073e289402c80db0531008e0038001145600145108b0300da019c1ec83550026287450f805300a2013c00582ad146600245148a2309c61ef44d18b7b06e20f5c12f806b00d2391401282df0046042404880ab04fa00440c9830c8047000c06584bd00be00a43d44013943e014c028804f001628741568a33001228a451184e30f7a268c50c82dd003a02fc09c4007943a287c0028a21000228ac001806d00ce28ec6998a31000e064c31d8055145e004c50b851b017e0f5c16c837d143209440118a2d0d0600341da8ba68047004c50b800114560014510851b0006287400381930c761fa457f4013800600045158a1d000e064c31f83550056014c028804f001600145108a3b1446287c15680091452027c0b180130a06289422280b908f203cc44589308027037c00180011456287400381930c761fa416d4007805600245148a1f000228ac0298051009e002c0028a211476288c12f82ad000601b403380070046153c52f8013142e027c0b18b4311a62dcc07980b9144a140c60983d904e609c41b8805e8027287c00389c3131200245148001145634cc5188005144228ec28d80bf05b228640098a2d179e2bfc5128817146a0bf42ba8063100a28bc02a808a800f014c028804f0016287c4678006804700ac0048a29143e0004515805300a2013c0058005144228ec511825f055a254c4c4802d142e027c0b18023165216f44418443088a15ac0798a25015e3582016c02b000228ac0028a211476288c0048a2900da019c28d80bf07b20f5c16c835506fa28640098a2d179e2bfc5128817088a22745ea8a34802700045158d331462287c128805300a2013c005825f055a1a0c0df800d03ee004c4578a351502396a015c0091452287c0008a2b1a6628c40028a211476288c0298051009e002c156806d00ce132c26684e507ae289450b837d073e299c5168ce305b2205c50c8a350d0606fc17e80e312c5009e0028a21000228ac16b89b8804b0004515800514421af4035806700a2083c09281e280472dec592805300a2013c00580091452042c5a1401f800228ac0028a21001228a435a8a310006018c0168a2f079e01544fc401d96f62c940298051009e002c0048a2913ea01744e7847908fa1e642ac855b188609f200cc00514420004515806d00ce014c3da8375002e14440154017893a03b40028a210002377c515400d8dee01540908766800f0ab46a44005800e01040028355000228ac0048a290f6234cc51984ed001a28d45a68d670a9a03b414a80c1144500360008a2b000e34cc519800d007a26845408a1f0f6200141d5800300a2013c029800b0586005c35b869f143228b40218a250032299450e82fd037e067a00cc34508aa0dda00bc0011456001c6998a33001a002451484ed0f620104001806d00d6014402780530c761e1c0c98715091e297c00c8a2508ba005a00cca1f000228ac0038d3314660b0c006803d13422f444d18b7b001228a427685751bc6011413c4017800228ac3d88003006d00360008a2b000e34cc51980091452287c27687b10082000c036806b00a2013c02986750d3a1a1431d8787143228b40d587151482002c51782c30fb21ef44d08b1d06a61ffc17e8575143a289402d8a64800f00045158005002e0dcc3da800d000e0eac0048003052a035441580190d4218ec00e804d0f51007622a80388033) (ReplayFast.packedGroup 5 0x1ad451886a3145a1af450c825100a6014451b8a6d135234d400689a1163a1fdc415875701aa007c0764007943e014c028804f0016001c00782c3058228cc0138a16801f001c0298051009e002c0028a21000228ac0048a29000601b4033800f146628ec0138a23142e139404f801b146a00845128a670a062f3c1358c13026a0b541ec8a2d14be28641aa80e30ade00745ae4021803628d40008a2b000a28840078a331476288c0048a29000e009c50b84e500da019c222802317a215d40108acb0949006e0078a33102e006a011c00114560014510800f146628ec511805300a2013c0058007004e285c04f80231619008624e80091452287c0008a2b001e28cc6998a3100a60144027800b000a288451d8a23000e009c50b81e900062c745e8801b102e1f3451a8a090aea018c03a8c01145e02bc2a7805514be18ec5668bc500660a9a00dc0091452287c0008a2b001e28cc6998a3100a60144027800b000a288451d8a23000e009c50b809f00461f4c16a8a19050209445bd8030801f001c50f805300a2013c00580051442000451580091452000c0078a23160603ac00b84cb06fa28940b289a117a2044c532400f801228a450f805300a2013c00587b70046001c141800500d2019c271802500521e4c12e879904c61ef44d189a9134226ac4d68b6d164a2dec5aa8b1d17a22dcc425802b14620a04048809f142e00b4512802f006a041c1698a19035a1a6412881fd03ee0cac191801b0296056c007884f08ea238c0108308806b0024514800300a2013c02980af020601d40a08a3514be00fc3d4803382fe04ca017c005144201b4034806708fe0f5a016ca1f00a60144027800b000a2884034806703221414084402b801228a4001806d00d60144027805300821e343c388190e2a28d43ff85750ade28946098a5e805300940048a2909c61ef44d18b7b005900960298051009e002c011802b04f2014c028804f0016287c01489ad109626ac67389a117a2268c5928007000228ac0028a21000618fc1b88b0b0c7601045188355001228a4271879908f211d404f80a10a9e156452f8c13144a1ea4099800f107e00bc2bb81371c31008e003805300a2013c00580051442000451580091452000c0c9863b0c7e01041aa83751462288c01580250f3209d40198a3309c6008c2ad8c1e806700245148a1f004e321450b8a1909ca094400e803191de322a015c05300a2013c00580011456001451080030c7e0dd4511800706e22c2c1aa80091452234c5bd8b2f134600a45198027142e139404f8d5908f100a60008a2b000a2884001863f06ea288c0048d071451009600380011456)) (q (ReplayFast.packedGroup 4 0x28840008a2b0006001c33a86b90d7a1ad43518a33143228dc5188a2d04a229b44d48d3516aa00340048a1d037e07dc0c9864106aa0dd41e78012801300245148a1f000228ac0028a21000e1ae451986b514621a8c51686bd1432094451b8a6d135a212c6468a1f000228ac0028a21000e1ae451986750d6a28c43518a2d0d7a28641288a3714da26a469a800d0006002c51183750032190400a81ac8017002451480011456001451080070d7228cc0078a2509ae002c51a8a1f0cea1ad451886a3145a1af450c8251146e29b44d48d35001a26845e8800300220f3c3208d29035a05fc1878035055100460078a25088a11a40048a29000228ac0028a21000e1ae451984d7001628d450f86b514621af451b86a3145a29b44d08bd1135234d44d18b25143201a403380bf0022024408480af053638642548145111a1c541aa8e3f0b6211d2008ca25088a002451480011456001451086b91466135c35a8a310d7a28dc3518a2d14da26845e889a3164a01b40338479195a0d542a6806f07a1003e0048a29143e000451580051442001c35c8a330cea1ad451886a3145a1af450c8251146e29b44d48d35001a268c001806900ce005c0688505144604242718091015600740088355035a1902005c009143e000451580051442001c35c8a330cea) (ReplayFast.packedGroup 0 0x4b000228ac3d88a1f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok391979 : (runProg 6 (evenMask 217) (s391979,get4 s391979 0) p391979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h58 h59 h64 h93 h94 h102 h123 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u96 := (R u126 (R u94 (R u93 Z1511 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1514 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1516 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1517 93) 94) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u93 Z3138 93) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s391979 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3233 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,(R Z3954 u96 96),Z981,Z981⟩,Z1958,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z402 65),Z3432,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1295 u30 30) u58 58),Z2145,Z2653⟩,⟨⟨Z560,Z3637,Z560,Z560⟩,Z1544,Z2256,Z2760⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1749,Z2395,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3298,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1076 6),Z3992,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u71 Z2003 71),(R Z2566 u58 58)⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,Z1365,Z2185,Z2675⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1608 u30 30),Z2272,Z2812⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,Z1786,Z2424,(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z187,Z3328,Z187,Z187⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z2061 u102 102),Z2592⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,Z1387,(R Z2217 u123 123),Z2691⟩,⟨⟨(R u71 Z717 71),Z3735,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),Z2315,Z2840⟩,⟨⟨Z911,Z3882,Z911,Z911⟩,Z1821,(R Z2460 u64 64),(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3378,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u121 Z2106 121),Z2630⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,(R (R Z1427 u90 90) u96 96),Z2234,Z2729⟩,⟨⟨Z755,Z3778,Z755,Z755⟩,Z1704,Z2356,Z2869⟩,⟨⟨Z948,Z3918,Z948,Z948⟩,(R Z1875 u5 5),Z2485,(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z3962,Z998,Z998⟩,(R u7 Z1971 7),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z409 65),Z3437,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1344 u59 59),Z2152,Z2657⟩,⟨⟨Z575,Z3645,Z575,Z575⟩,(R Z1560 u29 29),Z2260,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z832 65),Z3828,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1757,Z2404,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3307,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1120 7),Z4000,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2017,Z2571⟩,⟨⟨(R (R Z468 u78 78) u90 90),Z3500,(R (R Z468 u78 78) u90 90),(R (R Z468 u78 78) u90 90)⟩,(R Z1374 u123 123),(R Z2194 u59 59),Z2679⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1612 u64 64),Z2276,Z2817⟩,⟨⟨Z868,Z3862,Z868,Z868⟩,Z1798,Z2432,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1172,Z4109,Z1172,Z1172⟩,(R u57 Z2072 57),Z2613⟩,⟨⟨Z503,Z3559,Z503,Z503⟩,Z1391,(R Z2222 u123 123),Z2695⟩,⟨⟨(R u71 Z726 71),Z3754,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1679 65),(R Z2327 u125 125),Z2845⟩,⟨⟨Z921,Z3886,Z921,Z921⟩,Z1827,Z2464,Z3095⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1237 u29 29),Z4154,(R Z1237 u29 29),(R Z1237 u29 29)⟩,Z2117,(R Z2641 u123 123)⟩,⟨⟨Z534,Z3611,Z534,Z534⟩,(R u94 (R u93 Z1459 93) 94),Z2238,Z2739⟩,⟨⟨Z772,Z3784,Z772,Z772⟩,Z1715,(R (R Z2377 u78 78) u102 102),Z2882⟩,⟨⟨Z954,Z3926,Z954,Z954⟩,Z1895,(R u57 Z2490 57),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z3970,Z1003,Z1003⟩,(R u7 Z1978 7),Z2547⟩,⟨⟨Z421,Z3460,Z421,Z421⟩,(R Z1348 u59 59),Z2164,Z2661⟩,⟨⟨Z580,Z3653,Z580,Z580⟩,(R u93 Z1575 93),Z2264,(R u126 Z2790 126)⟩,⟨⟨Z840,Z3832,Z840,Z840⟩,Z1768,Z2410,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1129 7),Z4008,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2025,Z2580⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,Z1378,Z2198,Z2683⟩,⟨⟨(R u7 Z694 7),Z3715,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1647 1),Z2299,Z2821⟩,⟨⟨(R (R Z897 u86 86) u90 90),Z3866,(R (R Z897 u86 86) u90 90),(R (R Z897 u86 86) u90 90)⟩,Z1803,Z2437,(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1181,Z4123,Z1181,Z1181⟩,(R u57 Z2080 57),(R Z2618 u59 59)⟩,⟨⟨Z510,Z3568,Z510,Z510⟩,Z1395,Z2226,Z2700⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1685 65),Z2331,Z2850⟩,⟨⟨Z928,Z3901,Z928,Z928⟩,Z1847,Z2470,(R Z3099 u123 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3408,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u93 Z1260 93) 121),Z2132,(R Z2645 u123 123)⟩,⟨⟨Z549,Z3616,Z549,Z549⟩,(R u93 Z1466 93),Z2242,(R Z2750 u125 125)⟩,⟨⟨Z792,Z3791,Z792,Z792⟩,Z1722,Z2386,Z2886⟩,⟨⟨Z967,Z3934,Z967,Z967⟩,(R u6 Z1915 6),(R u57 Z2499 57),(R u126 (R u94 Z3203 94) 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z3292 126),Z35,Z35⟩,⟨(R u93 Z1048 93),Z3982,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u71 Z1997 71),Z2560⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,Z1353,Z2168,Z2665⟩,⟨⟨(R u93 Z622 93),Z3661,(R u93 Z622 93),(R u93 Z622 93)⟩,(R Z1585 u96 96),Z2268,Z2808⟩,⟨⟨Z850,Z3839,Z850,Z850⟩,Z1775,Z2418,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,⟨(R u71 Z1148 71),(R Z4035 u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2045,Z2588⟩,⟨⟨Z484,Z3515,Z484,Z484⟩,Z1382,Z2205,Z2687⟩,⟨⟨(R u7 Z704 7),Z3721,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1655 1),Z2306,Z2832⟩,⟨⟨Z902,Z3872,Z902,Z902⟩,Z1812,(R Z2456 u64 64),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3372,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1210 u86 86) u96 96),Z4132,(R (R Z1210 u86 86) u96 96),(R (R Z1210 u86 86) u96 96)⟩,(R u121 Z2098 121),Z2623⟩,⟨⟨Z522,Z3574,Z522,Z522⟩,Z1421,Z2230,Z2722⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,Z1696,Z2340,Z2858⟩,⟨⟨Z939,(R Z3908 u90 90),Z939,Z939⟩,Z1851,Z2478,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3417,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1291 u30 30) u58 58),(R Z2141 u58 58),Z2649⟩,⟨⟨Z553,Z3620,Z553,Z553⟩,Z1539,Z2252,Z2754⟩,⟨⟨(R u1 Z806 1),Z3810,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1742 u102 102),Z2390,Z2891⟩,⟨⟨Z975,Z3944,Z975,Z975⟩,(R u6 Z1923 6),(R u121 Z2516 121),Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3234 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z3956,Z986,Z986⟩,(R u7 Z1965 7),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z403 65),Z3433,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1322,Z2147,Z2654⟩,⟨⟨Z563,Z3641,Z563,Z563⟩,Z1552,Z2257,Z2765⟩,⟨⟨(R u65 Z826 65),Z3825,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1751,Z2396,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u126 Z3301 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,(R u71 Z2004 71),(R Z2567 u58 58)⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,(R Z1370 u123 123),Z2188,Z2676⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1609 u30 30) u64 64),Z2273,Z2813⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,Z1789,Z2425,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1163,(R (R Z4050 u90 90) u96 96),Z1163,Z1163⟩,Z2064,Z2593⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,Z1388,(R Z2219 u123 123),Z2692⟩,⟨⟨(R u71 Z720 71),Z3745,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1673 65),Z2320,Z2841⟩,⟨⟨Z913,Z3883,Z913,Z913⟩,Z1823,(R Z2461 u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3380,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u121 Z2107 121),Z2632⟩,⟨⟨Z529,Z3606,Z529,Z529⟩,(R u94 (R u93 Z1455 93) 94),Z2235,Z2730⟩,⟨⟨Z758,Z3780,Z758,Z758⟩,Z1705,(R u126 Z2358 126),Z2875⟩,⟨⟨Z950,Z3920,Z950,Z950⟩,(R Z1876 u5 5),Z2486,(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z3964,Z1000,Z1000⟩,(R u7 Z1974 7),Z2537⟩,⟨⟨(R u65 Z411 65),Z3439,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1345 u59 59),Z2155,Z2658⟩,⟨⟨Z577,Z3647,Z577,Z577⟩,(R u93 Z1571 93),Z2261,Z2780⟩,⟨⟨(R u65 Z834 65),Z3829,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1758,Z2407,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3315 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1122 7),Z4002,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2019,Z2573⟩,⟨⟨(R (R Z472 u78 78) u90 90),Z3501,(R (R Z472 u78 78) u90 90),(R (R Z472 u78 78) u90 90)⟩,Z1375,(R Z2195 u59 59),Z2680⟩,⟨⟨Z686,Z3710,Z686,Z686⟩,(R (R Z1613 u30 30) u64 64),Z2279,Z2818⟩,⟨⟨Z875,Z3863,Z875,Z875⟩,Z1799,Z2433,(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨⟨(R (R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86) u102 102),Z3339,(R (R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86) u102 102),(R (R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86) u102 102)⟩,⟨Z1174,Z4113,Z1174,Z1174⟩,(R u57 Z2074 57),(R Z2615 u59 59)⟩,⟨⟨Z504,Z3563,Z504,Z504⟩,Z1392,Z2223,Z2696⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1681 65),(R Z2328 u125 125),Z2846⟩,⟨⟨Z923,Z3897,Z923,Z923⟩,Z1828,Z2465,Z3096⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4155,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,Z2124,(R Z2642 u123 123)⟩,⟨⟨Z542,Z3613,Z542,Z542⟩,(R u94 (R u93 Z1460 93) 94),Z2239,Z2745⟩,⟨⟨(R (R Z786 u78 78) u96 96),Z3786,(R (R Z786 u78 78) u96 96),(R (R Z786 u78 78) u96 96)⟩,Z1716,Z2382,(R Z2883 u64 64)⟩,⟨⟨Z957,Z3928,Z957,Z957⟩,(R (R Z1900 u69 69) u102 102),(R u57 Z2493 57),(R u126 (R u94 Z3200 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3262 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z3972,Z1005,Z1005⟩,(R u71 Z1991 71),Z2548⟩,⟨⟨Z424,Z3469,Z424,Z424⟩,Z1349,Z2165,Z2662⟩,⟨⟨Z581,Z3654,Z581,Z581⟩,(R u93 Z1576 93),Z2265,(R (R Z2802 u86 86) u102 102)⟩,⟨⟨Z845,Z3833,Z845,Z845⟩,Z1769,Z2411,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2028,Z2581⟩,⟨⟨Z478,Z3510,Z478,Z478⟩,Z1379,Z2200,Z2684⟩,⟨⟨(R u7 Z695 7),Z3716,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1649 1),Z2302,Z2823⟩,⟨⟨Z898,Z3867,Z898,Z898⟩,Z1805,Z2439,(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1184,Z4124,Z1184,Z1184⟩,(R u57 Z2083 57),(R Z2619 u59 59)⟩,⟨⟨Z516,Z3569,Z516,Z516⟩,Z1409,Z2227,Z2703⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,Z1687,Z2333,Z2855⟩,⟨⟨Z929,Z3902,Z929,Z929⟩,Z1848,Z2471,(R Z3100 u123 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3410,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 (R u93 Z1261 93) 121),Z2135,(R Z2646 u123 123)⟩,⟨⟨Z550,Z3617,Z550,Z550⟩,(R u93 Z1471 93),Z2243,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3792,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1727,Z2387,Z2888⟩,⟨⟨Z968,Z3938,Z968,Z968⟩,(R u6 Z1918 6),(R u57 Z2502 57),(R u126 (R u94 Z3204 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z3293 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1053 u69 69) u86 86),(R Z3984 u90 90),(R (R Z1053 u69 69) u86 86),(R (R Z1053 u69 69) u86 86)⟩,(R u71 Z1999 71),(R Z2562 u58 58)⟩,⟨⟨Z433,Z3473,Z433,Z433⟩,Z1354,Z2169,Z2666⟩,⟨⟨(R u93 Z625 93),Z3663,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1593,Z2269,Z2809⟩,⟨⟨Z852,Z3840,Z852,Z852⟩,Z1777,Z2419,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z162,Z3325,Z162,Z162⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2054,Z2589⟩,⟨⟨Z486,Z3517,Z486,Z486⟩,Z1384,Z2209,Z2688⟩,⟨⟨(R u7 Z706 7),Z3722,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1656 1),Z2307,Z2833⟩,⟨⟨Z903,Z3875,Z903,Z903⟩,Z1815,Z2457,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3373,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1213 u86 86) u96 96),Z4139,(R (R Z1213 u86 86) u96 96),(R (R Z1213 u86 86) u96 96)⟩,(R u121 Z2100 121),Z2624⟩,⟨⟨Z525,Z3575,Z525,Z525⟩,(R (R Z1422 u90 90) u96 96),Z2231,Z2725⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,Z1698,Z2342,Z2859⟩,⟨⟨Z942,Z3910,Z942,Z942⟩,Z1852,Z2482,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z391,Z3424,Z391,Z391⟩,(R (R Z1292 u30 30) u58 58),(R Z2142 u58 58),Z2650⟩,⟨⟨Z556,Z3629,Z556,Z556⟩,Z1540,Z2253,Z2756⟩,⟨⟨(R u1 Z808 1),Z3811,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1744 u102 102),Z2392,Z2894⟩,⟨⟨Z976,Z3946,Z976,Z976⟩,(R u6 Z1924 6),(R u121 Z2519 121),Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3236 u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z3958,Z992,Z992⟩,(R u7 Z1967 7),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3434,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1334,Z2148,Z2655⟩,⟨⟨Z569,Z3642,Z569,Z569⟩,Z1553,Z2258,Z2766⟩,⟨⟨(R u65 Z828 65),Z3826,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1752,Z2399,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 Z3302 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1116 7),Z3996,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2011,Z2568⟩,⟨⟨Z443,Z3495,Z443,Z443⟩,(R Z1371 u123 123),(R Z2191 u59 59),Z2677⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1610 u30 30) u64 64),Z2274,Z2814⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,Z1794,Z2427,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1168,Z4105,Z1168,Z1168⟩,(R u57 Z2067 57),Z2594⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,Z1389,(R Z2220 u123 123),Z2693⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1675 65),(R Z2323 u125 125),Z2843⟩,⟨⟨Z916,Z3884,Z916,Z916⟩,Z1824,Z2462,Z3092⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3382,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1231 57),Z4150,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u121 Z2109 121),Z2633⟩,⟨⟨Z530,Z3609,Z530,Z530⟩,(R u94 (R u93 Z1456 93) 94),Z2236,Z2732⟩,⟨⟨Z760,Z3782,Z760,Z760⟩,Z1707,(R u126 Z2361 126),(R Z2880 u64 64)⟩,⟨⟨Z951,Z3922,Z951,Z951⟩,(R Z1878 u5 5),Z2487,(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3258 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z3966,Z1001,Z1001⟩,(R u7 Z1976 7),Z2541⟩,⟨⟨(R u65 Z412 65),Z3443,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1346 u59 59),Z2156,Z2659⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,(R u93 Z1572 93),Z2262,(R u126 Z2781 126)⟩,⟨⟨(R u65 Z835 65),Z3830,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1760,Z2408,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1126 7),Z4004,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2022,Z2577⟩,⟨⟨(R (R Z473 u78 78) u90 90),Z3505,(R (R Z473 u78 78) u90 90),(R (R Z473 u78 78) u90 90)⟩,Z1376,(R Z2196 u59 59),Z2681⟩,⟨⟨(R u7 Z688 7),Z3712,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1640,Z2297,Z2819⟩,⟨⟨(R (R Z892 u86 86) u90 90),Z3864,(R (R Z892 u86 86) u90 90),(R (R Z892 u86 86) u90 90)⟩,Z1800,Z2434,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1176,Z4115,Z1176,Z1176⟩,(R u57 Z2076 57),(R Z2616 u59 59)⟩,⟨⟨Z506,Z3564,Z506,Z506⟩,Z1393,Z2224,Z2698⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1682 65),Z2329,Z2847⟩,⟨⟨Z924,Z3898,Z924,Z924⟩,Z1833,Z2467,Z3097⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 Z1257 121),Z4162,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2126,Z2643⟩,⟨⟨Z544,Z3614,Z544,Z544⟩,(R u94 (R u93 Z1462 93) 94),Z2240,(R Z2747 u125 125)⟩,⟨⟨(R (R Z789 u78 78) u96 96),Z3787,(R (R Z789 u78 78) u96 96),(R (R Z789 u78 78) u96 96)⟩,Z1718,Z2383,(R Z2884 u64 64)⟩,⟨⟨Z958,Z3930,Z958,Z958⟩,(R (R Z1901 u69 69) u102 102),(R u57 Z2496 57),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3263 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3974,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u71 Z1993 71),Z2551⟩,⟨⟨Z425,Z3470,Z425,Z425⟩,Z1350,Z2166,Z2663⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3656,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1578,Z2266,Z2806⟩,⟨⟨Z847,Z3835,Z847,Z847⟩,Z1772,Z2414,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1142 71),Z4014,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2033,Z2584⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,Z1380,Z2201,Z2685⟩,⟨⟨(R u7 Z697 7),Z3718,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1650 1),Z2303,Z2824⟩,⟨⟨Z899,Z3868,Z899,Z899⟩,Z1808,Z2444,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3355,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1186,Z4129,Z1186,Z1186⟩,(R u121 Z2093 121),(R Z2620 u59 59)⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,Z1410,Z2228,Z2712⟩,⟨⟨Z739,Z3761,Z739,Z739⟩,Z1693,Z2334,Z2856⟩,⟨⟨Z931,Z3904,Z931,Z931⟩,Z1849,Z2473,(R Z3101 u123 123)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1277,(R Z2138 u58 58),Z2647⟩,⟨⟨Z551,Z3618,Z551,Z551⟩,(R (R u93 Z1480 93) u125 125),Z2250,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3801,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1733,Z2388,Z2889⟩,⟨⟨Z970,Z3940,Z970,Z970⟩,(R u6 Z1920 6),(R u57 Z2503 57),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3295,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1069 6),Z3986,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z2000 71),(R Z2563 u58 58)⟩,⟨⟨Z434,Z3479,Z434,Z434⟩,Z1360,Z2170,Z2667⟩,⟨⟨(R (R Z628 u69 69) u78 78),Z3665,(R (R Z628 u69 69) u78 78),(R (R Z628 u69 69) u78 78)⟩,Z1595,Z2270,Z2810⟩,⟨⟨Z854,Z3841,Z854,Z854⟩,Z1778,Z2420,(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z163,Z3326,Z163,Z163⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z2059 u102 102),Z2590⟩,⟨⟨Z487,Z3519,Z487,Z487⟩,Z1385,Z2211,Z2689⟩,⟨⟨Z709,Z3724,Z709,Z709⟩,(R u1 Z1659 1),Z2309,Z2834⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,Z1817,(R Z2458 u64 64),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z315,Z3375,Z315,Z315⟩,⟨Z1216,Z4144,Z1216,Z1216⟩,(R u121 Z2102 121),Z2626⟩,⟨⟨Z526,Z3577,Z526,Z526⟩,(R (R Z1423 u90 90) u96 96),Z2232,Z2726⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,Z1699,(R Z2352 u62 62),Z2862⟩,⟨⟨Z945,(R Z3914 u96 96),Z945,Z945⟩,Z1860,Z2483,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1293 u58 58),(R Z2143 u58 58),Z2651⟩,⟨⟨Z557,Z3632,Z557,Z557⟩,Z1541,Z2254,Z2757⟩,⟨⟨Z814,Z3817,Z814,Z814⟩,Z1746,Z2393,Z2895⟩,⟨⟨Z977,(R Z3948 u90 90),Z977,Z977⟩,(R u6 Z1925 6),(R u121 Z2522 121),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z3960,Z995,Z995⟩,(R u7 Z1968 7),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z408 65),Z3436,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1339,Z2150,Z2656⟩,⟨⟨Z574,Z3644,Z574,Z574⟩,(R Z1558 u29 29),Z2259,(R Z2777 u62 62)⟩,⟨⟨(R u65 Z830 65),Z3827,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1754,Z2401,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3304 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2016,Z2570⟩,⟨⟨Z451,Z3498,Z451,Z451⟩,(R Z1372 u123 123),(R Z2193 u59 59),Z2678⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1611 u30 30) u64 64),Z2275,Z2815⟩,⟨⟨Z866,Z3861,Z866,Z866⟩,Z1795,Z2430,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1170,Z4106,Z1170,Z1170⟩,(R u57 Z2070 57),Z2607⟩,⟨⟨Z500,Z3551,Z500,Z500⟩,Z1390,(R Z2221 u123 123),Z2694⟩,⟨⟨(R u71 Z723 71),Z3752,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1676 65),(R Z2325 u125 125),Z2844⟩,⟨⟨Z919,Z3885,Z919,Z919⟩,Z1825,Z2463,Z3094⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1232 57),Z4153,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2112,Z2636⟩,⟨⟨Z532,Z3610,Z532,Z532⟩,(R u94 (R u93 Z1457 93) 94),Z2237,Z2738⟩,⟨⟨Z761,Z3783,Z761,Z761⟩,Z1710,(R u126 Z2367 126),(R Z2881 u64 64)⟩,⟨⟨Z952,Z3924,Z952,Z952⟩,Z1892,Z2488,(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3259 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z3968,Z1002,Z1002⟩,(R u7 Z1977 7),Z2545⟩,⟨⟨Z417,Z3445,Z417,Z417⟩,(R Z1347 u59 59),Z2161,Z2660⟩,⟨⟨Z579,Z3652,Z579,Z579⟩,(R u93 Z1573 93),Z2263,(R u126 Z2784 126)⟩,⟨⟨(R u65 Z837 65),Z3831,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1763,Z2409,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2023,Z2579⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,Z1377,Z2197,Z2682⟩,⟨⟨(R u7 Z691 7),Z3713,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1644 1),Z2298,Z2820⟩,⟨⟨(R (R Z896 u86 86) u90 90),Z3865,(R (R Z896 u86 86) u90 90),(R (R Z896 u86 86) u90 90)⟩,Z1802,Z2435,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1178,Z4120,Z1178,Z1178⟩,(R u57 Z2078 57),Z2617⟩,⟨⟨Z507,Z3566,Z507,Z507⟩,Z1394,Z2225,Z2699⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1684 65),Z2330,Z2849⟩,⟨⟨Z926,Z3900,Z926,Z926⟩,Z1839,Z2468,Z3098⟩⟩,⟨⟨⟨Z368,Z3390,Z368,Z368⟩,(R u121 Z1258 121),Z2130,(R Z2644 u123 123)⟩,⟨⟨Z545,Z3615,Z545,Z545⟩,(R u93 Z1465 93),Z2241,(R Z2748 u125 125)⟩,⟨⟨(R (R Z791 u78 78) u96 96),Z3789,(R (R Z791 u78 78) u96 96),(R (R Z791 u78 78) u96 96)⟩,Z1721,Z2385,(R Z2885 u64 64)⟩,⟨⟨Z963,Z3932,Z963,Z963⟩,(R u6 Z1912 6),(R u57 Z2497 57),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z3291 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 Z1045 93),Z3980,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u71 Z1994 71),Z2557⟩,⟨⟨Z428,Z3471,Z428,Z428⟩,Z1351,Z2167,Z2664⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3658,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1579,Z2267,Z2807⟩,⟨⟨Z849,Z3837,Z849,Z849⟩,Z1774,Z2416,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1144 71),(R Z4032 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2034,Z2586⟩,⟨⟨Z481,Z3514,Z481,Z481⟩,Z1381,Z2203,Z2686⟩,⟨⟨(R u7 Z703 7),Z3719,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1653 1),Z2304,Z2829⟩,⟨⟨Z900,Z3871,Z900,Z900⟩,Z1811,Z2450,Z3052⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3359,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,Z4131,Z1196,Z1196⟩,(R u121 Z2096 121),Z2621⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,Z1411,Z2229,Z2721⟩,⟨⟨Z745,Z3762,Z745,Z745⟩,Z1695,Z2336,Z2857⟩,⟨⟨Z933,Z3906,Z933,Z933⟩,Z1850,Z2477,(R Z3102 u123 123)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1283,(R Z2140 u58 58),Z2648⟩,⟨⟨Z552,Z3619,Z552,Z552⟩,Z1534,Z2251,Z2753⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1741 u102 102),Z2389,Z2890⟩,⟨⟨Z973,Z3942,Z973,Z973⟩,(R u6 Z1921 6),(R u57 Z2506 57),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3296,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),(R Z3990 u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u71 Z2002 71),(R Z2565 u58 58)⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,Z1362,Z2181,Z2674⟩,⟨⟨(R u6 Z635 6),Z3675,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1604,Z2271,Z2811⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,Z1780,Z2422,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z164,Z3327,Z164,Z164⟩,⟨(R u71 Z1155 71),Z4041,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z2060 u102 102),Z2591⟩,⟨⟨Z490,Z3521,Z490,Z490⟩,Z1386,Z2214,Z2690⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1661,Z2313,Z2837⟩,⟨⟨Z907,Z3881,Z907,Z907⟩,Z1820,(R Z2459 u64 64),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3376,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1220 57),Z4146,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u121 Z2104 121),Z2627⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,(R (R Z1424 u90 90) u96 96),Z2233,Z2727⟩,⟨⟨Z752,Z3776,Z752,Z752⟩,Z1701,(R Z2353 u62 62),Z2863⟩,⟨⟨Z947,Z3916,Z947,Z947⟩,(R Z1874 u5 5),Z2484,(R (R Z3129 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1294 u30 30) u58 58),Z2144,Z2652⟩,⟨⟨Z559,Z3633,Z559,Z559⟩,Z1543,Z2255,Z2759⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1748,Z2394,Z2896⟩,⟨⟨Z979,Z3950,Z979,Z979⟩,Z1926,(R u121 Z2523 121),(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p391979 ok391979)
