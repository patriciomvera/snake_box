import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 7181492323)) (node (node (lf 1261056277933662230) (lf 3547567) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 93696104730989123407855654) (lf 132505178595529) (lf 57731139051561)) (node (node (lf 14966579351) (lf 3449251) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 999917878962176150) (lf 9298240007368016167116)) (node (node (lf 1333096279248805926) (lf 126455917625396) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 96718788228421268019740704) (lf 139103053766869) (lf 974899))) (node (node (node (lf 13825851550) (lf 3293463) (lf 13825851550) (lf 13825851550)) (node (lf 1080969475564880044) (lf 138554169589866) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262142083443769480) (lf 1603345246266892386)) (node (node (lf 119307817394313) (lf 3408215) (lf 119307817394313) (lf 119307817394313)) (lf 31339772813353) (lf 14295916691) (lf 15638241449)) (node (node (lf 1008911880453079192) (lf 1638472) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472891) (lf 119311441764553) (lf 16175194343)) (node (node (lf 6789194545579406164104) (lf 105565599039546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 1826911) (lf 7852564533))) (node (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 119311307530389) (lf 131407546245291)) (node (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 14564270233) (lf 62129856946257)) (node (node (lf 129205167022243) (lf 125357211287616) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965122) (lf 14967070927) (lf 8255266907))) (node (node (node (lf 118208171548823) (lf 3473719) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 7449862223) (lf 131407143526599)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 47834326425623) (lf 132507057873125)) (node (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 12953575599) (lf 122610245001371) (lf 132507057856721)) (node (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 123710025212113) (lf 139104060407996)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (node (lf 1369155863667154990) (lf 126458870415456) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 128106595147913) (lf 15369789603)) (node (node (lf 101715094462613) (lf 3424585) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091763) (lf 132506252353737) (lf 128108608659657)) (node (node (lf 53330676293657) (lf 3416479) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 1777753) (lf 9298226494919463764140)) (node (node (lf 10920940896786848227366) (lf 102266795671606) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 106115691389089) (lf 123709890928845) (lf 811091))) (node (node (node (lf 14161191059) (lf 3473689) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 181426532761675) (lf 128108474425509)) (node (node (lf 7969822190145161576596) (lf 3539287) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 14698569923) (lf 15638012073)) (node (node (lf 12013838499) (lf 1835104) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 15101272279) (lf 16175194287)) (node (node (lf 8560118009301034107016) (lf 119859250413626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 12913153249393756454942) (lf 7986667575))) (node (node (node (lf 810733705035423890) (lf 3195179) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363716799950966136882) (lf 15906480331) (lf 61029808365639)) (node (node (lf 120409073901723) (lf 3506533) (lf 120409073901723) (lf 120409073901723)) (lf 12953526453) (lf 121510599237829) (lf 131407411765419)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244535) (lf 51133398212635) (lf 70926084186161)) (node (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276964864197) (lf 8265145767599913156766) (lf 68727329366077))) (node (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (lf 828761849185206420) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 8117414157133615939732) (lf 3457393) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 32439015923739) (lf 103367511405016791359471638) (lf 139104127639781)) (node (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (lf 12819325111) (lf 990912328639266970) (lf 8892402629997261095088)) (node (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 123710025113761) (lf 1818814)))) (node (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 15772442819)) (node (node (lf 101715094462601) (lf 3195211) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 1080987069898670280) (lf 132506789404841)) (node (node (lf 123705863954585) (lf 3539325) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 53332287348809) (lf 62129856929871)) (node (node (lf 101716705222823) (lf 117659958689846) (lf 101716705222823) (lf 101716705222823)) (lf 869299194305118368) (lf 139103322218653) (lf 1859795))) (node (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 12544308438262711230546) (lf 61030211084331)) (node (node (lf 15235080355) (lf 1966192) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 123709622493385) (lf 16040943823)) (node (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 123710025162959) (lf 1900728))) (node (node (node (lf 954862087519273109) (lf 3391797) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916265447603) (lf 14832738501) (lf 108202919607636519910162470)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 990910679573217476) (lf 1071986469458493610)) (node (node (lf 1026919682362613922) (lf 138548666662936) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356211743) (lf 104576584825608357357961290) (lf 111225898279995991730552880)) (node (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 1468229559387799623) (lf 70925010313297) (lf 114852675792889672121417788))) (node (node (node (lf 963870386017198226) (lf 3178813) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638441930775) (lf 14966972615) (lf 62129454243941)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 119311441748167) (lf 139104127639725)) (node (node (lf 127005875364007) (lf 102266661453876) (lf 127005875364007) (lf 127005875364007)) (lf 12819292319) (lf 68725987057755) (lf 974965)) (node (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 12101532535098593321030) (lf 1013431976714764496) (lf 70926889525313)))) (node (node (node (node (lf 148439304618014) (lf 3162391) (lf 148439304618014) (lf 148439304618014)) (node (lf 132504104607917) (lf 128658296356966) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769540) (lf 13134604257418583777378)) (node (node (lf 101715094446217) (lf 3473749) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 6107619411) (lf 16175145189)) (node (node (lf 123708011454621) (lf 1474612) (lf 123708011454621) (lf 123708011454621)) (lf 1423205656265465914) (lf 53332287332377) (lf 132507192090855)) (node (node (lf 101716705222821) (lf 126456051843126) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 8265136760400524181660) (lf 8389566565))) (node (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 87421711769747) (lf 3473761) (lf 87421711769747) (lf 87421711769747)) (lf 12416639157) (lf 1531287651155091538) (lf 109412288176133265261609034)) (node (node (lf 95119098552483) (lf 100065759117336) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 14564368537) (lf 8855513644349823500462)) (node (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 15101321375) (lf 15571026104))) (node (node (node (lf 47832447049751) (lf 3522869) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995733) (lf 1695823) (lf 131407277777123)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 7084382990303170461848) (lf 990910679573102740) (lf 62129722712165)) (node (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (lf 12953575611) (lf 122610379350171) (lf 132507192107185)) (node (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 106390194929471084095537184) (lf 16980476124))) (node (node (node (lf 31338296188951) (lf 3440961) (lf 31338296188951) (lf 31338296188951)) (lf 30239992635415) (lf 1712209) (lf 62129454243881)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 122609976631495) (lf 139104396091597)) (node (node (lf 1035927981531660455) (lf 117659824472116) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738221944865) (lf 123709890977997) (lf 958515)) (node (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 1477237858288402505) (lf 1013430876934635680) (lf 3219847))))) (node (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 131956025983066) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 15504023779)) (node (node (lf 10330573028833030774806) (lf 3227975) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 93696104730989123407855638) (lf 132506252353743) (lf 62129453998121)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 972895731106496662) (lf 9298240007368016167084)) (node (node (lf 10920940896786848227366) (lf 128654940913716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 96718788228420168508112928) (lf 121510733455517) (lf 1007715))) (node (node (node (lf 10134659219) (lf 3375385) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 138554572243056) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8560262142083443753096) (lf 1603345246266916965)) (node (node (lf 119309428072601) (lf 3424599) (lf 119309428072601) (lf 119309428072601)) (lf 31339772813337) (lf 14698602707) (lf 128108474212521)) (node (node (lf 1008911880453062808) (lf 1736788) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665325) (lf 14564384981) (lf 132507192058063)) (node (node (lf 8560081976655523119240) (lf 109963645616186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161600707) (lf 53332690034775) (lf 7852433461))) (node (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14027432139) (lf 57731273482279)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 121510330785989) (lf 130307900334251)) (node (node (lf 125906229436579) (lf 117657945423896) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 8265118743802991411352) (lf 62129856946225)) (node (node (lf 837765199746654370) (lf 126456722931776) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026932878649893058) (lf 14967070879) (lf 8255266875))) (node (node (node (lf 118209782161559) (lf 3506487) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 14027448523) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3375473) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 52232641372183) (lf 139104396091627)) (node (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 12953575583) (lf 999920078253867210) (lf 132507057856689)) (node (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 123710025212065) (lf 16040845503)))) (node (node (node (node (lf 13423018121) (lf 3547567) (lf 13423018121) (lf 13423018121)) (node (lf 97318524526761) (lf 128657893703776) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013061) (lf 15772475619)) (node (node (lf 119307280507029) (lf 3457353) (lf 119307280507029) (lf 119307280507029)) (lf 101717107957927) (lf 1008921229322191048) (lf 128108608659625)) (node (node (lf 1297089473536073758) (lf 3441021) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 846779546229620890) (lf 53332287348821) (lf 9298240007367613317292)) (node (node (lf 1333122668064800809) (lf 105565330604086) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 106115557171377) (lf 139103322218709) (lf 811059))) (node (node (node (lf 10403111059) (lf 3490073) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 14698569875) (lf 8855486620552901755048)) (node (node (lf 15235063971) (lf 1867876) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 14564384969) (lf 16040943847)) (node (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 123710025195735) (lf 1684411688424226870))) (node (node (node (lf 954848893111279762) (lf 3260715) (lf 954848893111279762) (lf 954848893111279762)) (lf 1387172460663054386) (lf 14027432133) (lf 61029808136231)) (node (node (lf 120409073868947) (lf 3539301) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 121510599237781) (lf 129207851638955)) (node (node (lf 125906229502117) (lf 126454038577176) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 52232909905947) (lf 62129722499121)) (node (node (lf 11879686315) (lf 116561655005256) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 1843297) (lf 114852675792889672658419804))) (node (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (lf 846776247694688404) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 67623924883483) (lf 103367511432038939215052822) (lf 130307900350669)) (node (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 12819325103) (lf 999919527894007962) (lf 1085498367919390896)) (node (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 1035945575865450695) (lf 123709890961617) (lf 15973728446)))) (node (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 132504104607919) (lf 128658162139236) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 15772442787)) (node (node (lf 119309428007063) (lf 3375445) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 1728595) (lf 15638257865)) (node (node (lf 123708011454623) (lf 3383707) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311931) (lf 53332287348761) (lf 62129856897103)) (node (node (lf 128104984289447) (lf 119858981978166) (lf 128104984289447) (lf 128104984289447)) (lf 869299194305052832) (lf 139103053717709) (lf 1859763))) (node (node (node (lf 14161240211) (lf 3277083) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3375457) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 1531274456747122770) (lf 59930565173291)) (node (node (lf 12013887651) (lf 2064508) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 15101272277) (lf 16040943791)) (node (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 15101321431) (lf 1769656))) (node (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 15906480325) (lf 108203214755541699262988326)) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526441) (lf 990910679573217428) (lf 1062978719843958954)) (node (node (lf 1026919682631049378) (lf 98967321215016) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11732417495893935505438) (lf 104576584825608357357961242) (lf 111225898279994892218925104)) (node (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 53332555735073) (lf 114852565098911132447113276))) (node (node (node (lf 963870386419859607) (lf 3277119) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772698647) (lf 16040714439) (lf 57731273498697)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 119311441748119) (lf 139104396091621)) (node (node (lf 819750800968704162) (lf 105565196386356) (lf 819750800968704162) (lf 819750800968704162)) (lf 7084410014100092207262) (lf 68725718605909) (lf 1007733)) (node (node (lf 11745452199) (lf 126458199326806) (lf 11745452199) (lf 11745452199)) (lf 1477229061658452038) (lf 1013431976714764448) (lf 70926889394241)))) (node (node (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 132504104607913) (lf 131956831289446) (lf 132504104607913) (lf 132504104607913)) (lf 7969930299079227113608) (lf 13134604257418583777378)) (node (node (lf 119307280490633) (lf 3490133) (lf 119307280490633) (lf 119307280490633)) (lf 855784546461073558) (lf 14430150867) (lf 132506789388489)) (node (node (lf 864779649745649816) (lf 1490998) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 48933972287513) (lf 16175194347)) (node (node (lf 128104984289445) (lf 128655075131446) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 9298167940976811344028) (lf 8389566549))) (node (node (node (lf 99516339626131) (lf 3260711) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 1531287651155116117) (lf 109412288176133265261609002)) (node (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 15101272265) (lf 1974385)) (node (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 122610245099727) (lf 8389615723))) (node (node (node (lf 1252047979033116695) (lf 3359031) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 99517816152213) (lf 5436465223) (lf 128108608643271)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 1761367) (lf 68727060930667)) (node (node (lf 56628540153895) (lf 109962437656616) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 121510733439179) (lf 132507192074449)) (node (node (lf 15906218149) (lf 138551887888456) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 106390194929471083827036192) (lf 16980476092))) (node (node (node (lf 48930482233367) (lf 3473729) (lf 48930482233367) (lf 48930482233367)) (lf 34638307581975) (lf 62128917192783) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 122609976631447) (lf 139104396091565)) (node (node (lf 1035927981531652258) (lf 119858847760436) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 96716463925156082222497824) (lf 139103322218715) (lf 1007735)) (node (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 1859683) (lf 3252619))))) (node (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 62126769446953) (lf 138553095848026) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 15772459235)) (node (node (lf 1261056277933719577) (lf 3375433) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 93696104703966975552176150) (lf 123709085556937) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 3375485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 999917878962077846) (lf 8855504637150434525356)) (node (node (lf 1333122667527872550) (lf 131953475846196) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 106115691421881) (lf 139103053766861) (lf 1007699))) (node (node (node (lf 10403094675) (lf 3408153) (lf 10403094675) (lf 10403094675)) (lf 1080969475564863656) (lf 1663051) (lf 130307766132963)) (node (node (lf 6789122479188201341064) (lf 3473751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 14430134467) (lf 16175145161)) (node (node (lf 11208532131) (lf 1753174) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 119311441764505) (lf 132507192058031)) (node (node (lf 8560118005452542083208) (lf 116560715481146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235342531) (lf 53332690034767) (lf 7986798679))) (node (node (node (lf 117110136316053) (lf 3506473) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476658) (lf 13758980293) (lf 65427989127207)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 121510330785941) (lf 131407411962059)) (node (node (lf 99517413531813) (lf 119856968712216) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 1794139) (lf 70926084202577)) (node (node (lf 1053937981860438178) (lf 128655746220096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276696404162) (lf 14967038159) (lf 8255135803))) (node (node (node (lf 100615985488019) (lf 3522871) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571364) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (lf 33539064422427) (lf 103367511432038939215151174) (lf 132507057873101)) (node (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 999920078253867162) (lf 1085498367919587536)) (node (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 123710025179345) (lf 1949918)))) (node (node (node (node (lf 13423149193) (lf 3383707) (lf 13423149193) (lf 13423149193)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 15504007363)) (node (node (lf 101715631349911) (lf 3490121) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091751) (lf 1080978823360118984) (lf 16175145191)) (node (node (lf 123705863954589) (lf 3473789) (lf 123705863954589) (lf 123705863954589)) (lf 855786745484361882) (lf 48934106603593) (lf 1957999)) (node (node (lf 101716168335525) (lf 109963377180726) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 123709890928797) (lf 679987))) (node (node (node (lf 12013723795) (lf 3522841) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 129206509478091) (lf 125909316706469)) (node (node (lf 7969822190145161576584) (lf 3391835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 8043744303020015894674) (lf 1925227)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 119311441666201) (lf 131407411994831)) (node (node (lf 163831125229611) (lf 125356808634426) (lf 163831125229611) (lf 163831125229611)) (lf 112713432342723) (lf 15101321435) (lf 15638143161))) (node (node (node (lf 954862087250813074) (lf 3178801) (lf 954862087250813074) (lf 954862087250813074)) (lf 1387172460931489842) (lf 14832771277) (lf 108203214782563847118798918)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 119311307415701) (lf 1071986469458690250)) (node (node (lf 810742502202319010) (lf 128653061865496) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244511) (lf 52232909840411) (lf 111225898279995991999184976)) (node (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 53332690051105) (lf 114852675792889672658419772))) (node (node (node (lf 819742003801809042) (lf 3473723) (lf 819742003801809042) (lf 819742003801809042)) (lf 846777897163456660) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 4228112407) (lf 3506545) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665770) (lf 103367511432038389123694614) (lf 130307900350637)) (node (node (lf 127005338427555) (lf 138549740404776) (lf 127005338427555) (lf 127005338427555)) (lf 12819325087) (lf 1810525) (lf 1085498367650955440)) (node (node (lf 11879702695) (lf 119861129461846) (lf 11879702695) (lf 11879702695)) (lf 1035945575865442498) (lf 123709890961569) (lf 15973728446)))) (node (node (node (node (lf 13691617436) (lf 3260687) (lf 13691617436) (lf 13691617436)) (node (lf 106114751766697) (lf 131956697071716) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 8634112179769926238370)) (node (node (lf 101715631349909) (lf 3391829) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552530070) (lf 5839167571) (lf 15638257833)) (node (node (lf 106113677893785) (lf 1245208) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 48934106505241) (lf 62129856897071)) (node (node (lf 101716168335497) (lf 123157516910646) (lf 101716168335497) (lf 101716168335497)) (lf 869299194036617376) (lf 139103053717661) (lf 1728691))) (node (node (node (lf 7748434236364146507923) (lf 3178785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 155035032076315) (lf 3408225) (lf 155035032076315) (lf 155035032076315)) (lf 101717107974313) (lf 12544308438262711230546) (lf 59930564976683)) (node (node (lf 15235113123) (lf 92369177608216) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 14564368585) (lf 16040911055)) (node (node (lf 102815948431523) (lf 138550948364346) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 123710025162911) (lf 15571026104))) (node (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (lf 101716973740181) (lf 15906611405) (lf 108203214782563847118569510)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 972894631594852500) (lf 1071985919098699946)) (node (node (lf 1026919682631073957) (lf 100066832859176) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691405495) (lf 122610379350227) (lf 132507192107241)) (node (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 106390194929471084095537232) (lf 114852675792886373586534460))) (node (node (node (lf 963870386419851410) (lf 3375425) (lf 963870386419851410) (lf 963870386419851410)) (lf 65424767508503) (lf 16040845519) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 122610110881991) (lf 132507057823949)) (node (node (lf 1035923583082487970) (lf 109963242962996) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1581121) (lf 68725987057749) (lf 958563)) (node (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 1477237858288345158) (lf 1013431976714698912) (lf 70926084087873)))) (node (node (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 864788446912544936) (lf 138553901154406) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560226109437932765320) (lf 1603340847951945826)) (node (node (lf 119309428007061) (lf 3539285) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 14698586323) (lf 132506789388457)) (node (node (lf 1008894837821505688) (lf 1523770) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 53332287234073) (lf 132507192090831)) (node (node (lf 101716168319113) (lf 131953610063926) (lf 101716168319113) (lf 101716168319113)) (lf 14161584323) (lf 9298167940976811278492) (lf 8389566517))) (node (node (node (lf 117108525670547) (lf 3375401) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (lf 12953526455) (lf 121510599237843) (lf 131407546245347)) (node (node (lf 125905424130211) (lf 105563317338136) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697964) (lf 123709622395033) (lf 62129856946281)) (node (node (lf 129204361715875) (lf 119859653066816) (lf 129204361715875) (lf 129204361715875)) (lf 125908377215173) (lf 14967070935) (lf 8389615707))) (node (node (node (lf 118207768879251) (lf 3408183) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 5302214727) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 52232641470535) (lf 68726792478821)) (node (node (lf 1324087980348211239) (lf 116559507521576) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 106115691372703) (lf 121510733439131) (lf 132507192074417)) (node (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 106390194929469984315408416) (lf 16980345020))) (node (node (node (lf 48932092846103) (lf 3506497) (lf 48932092846103) (lf 48932092846103)) (lf 65425170161687) (lf 62128917192777) (lf 62129454227529)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 122609976533143) (lf 139104127590605)) (node (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 96718788228421268288241712) (lf 123709890977949) (lf 974947)) (node (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 6913040483) (lf 3285391))))) (node (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (node (lf 1369155862660497448) (lf 125359358771296) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 119310502125705) (lf 15369789635)) (node (node (lf 88520954929301) (lf 3408201) (lf 88520954929301) (lf 88520954929301)) (lf 93696104730989123407757334) (lf 132505178579145) (lf 15638257893)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 999917328870719638) (lf 9298240007368015970476)) (node (node (lf 1333122668064743462) (lf 138550545711156) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 106115691389105) (lf 139103053766813) (lf 1007667))) (node (node (node (lf 12013707411) (lf 3424537) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 58829979639883) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 14430134419) (lf 16175145129)) (node (node (lf 11476967587) (lf 1785946) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 123709622509769) (lf 16175194319)) (node (node (lf 8560118009301034123400) (lf 117660227125306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161633475) (lf 52232909938767) (lf 7986798647))) (node (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950966136882) (lf 14832738507) (lf 57731273252903)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 117112149942421) (lf 131407411962027)) (node (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 52233044189259) (lf 70926084202545)) (node (node (lf 1053944579064430763) (lf 131954281152576) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026937276964839618) (lf 14967038111) (lf 2072701))) (node (node (node (lf 118208171532435) (lf 3359035) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571348) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (lf 67624193450011) (lf 103367511432038939215151126) (lf 132507057873069)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 999920078253801626) (lf 1085498367919587504)) (node (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 123710025179297) (lf 1949886)))) (node (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 15504007331)) (node (node (lf 119307817394327) (lf 3539273) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 1080987069898670284) (lf 132506789404873)) (node (node (lf 106113677910169) (lf 3506557) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 48934106603545) (lf 62129856929895)) (node (node (lf 128104447402149) (lf 116560447045686) (lf 128104447402149) (lf 128104447402149)) (lf 869299194305118384) (lf 139103322218701) (lf 111830139851395718072385586))) (node (node (node (lf 14161207443) (lf 3162395) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 7969822190145161560200) (lf 3440987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 1744981) (lf 61030211084363)) (node (node (lf 12013854883) (lf 1917034) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 14564384921) (lf 131407411994799)) (node (node (lf 163834346455083) (lf 126456320278586) (lf 163834346455083) (lf 163834346455083)) (lf 117111478853827) (lf 123710025195679) (lf 1900760))) (node (node (node (lf 954862087519248530) (lf 3375413) (lf 954862087519248530) (lf 954862087519248530)) (lf 1387172460931514421) (lf 15906513101) (lf 108203214782563847118798886)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 121510330671253) (lf 1071986469458690218)) (node (node (lf 1026915284316102818) (lf 131951596797976) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356211759) (lf 50033349713947) (lf 111225898279995991999184944)) (node (node (lf 12684992683) (lf 119860189937736) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 70925010329681) (lf 114852675792889672658288700))) (node (node (node (lf 963857191877664914) (lf 3522875) (lf 963857191877664914) (lf 963857191877664914)) (lf 1499191) (lf 16040714443) (lf 1908841)) (node (node (lf 6375596055) (lf 3539313) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665754) (lf 122610110882003) (lf 139104127639757)) (node (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (lf 12819292335) (lf 53332555817045) (lf 1085497268139327664)) (node (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 123709622460577) (lf 70926889525345)))) (node (node (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035209) (lf 1876069)) (node (node (lf 119307817394325) (lf 3424597) (lf 119307817394325) (lf 119307817394325)) (lf 828762948696850582) (lf 6107603027) (lf 128108608430249)) (node (node (lf 123705863938201) (lf 1376296) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 53332287332425) (lf 61030076833871)) (node (node (lf 128105521160359) (lf 125356540198966) (lf 128105521160359) (lf 128105521160359)) (lf 869298094524989600) (lf 9298167940976811344076) (lf 15168323762))) (node (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 155037179559963) (lf 3440993) (lf 155037179559963) (lf 155037179559963)) (lf 101717107974297) (lf 1531287650886656082) (lf 61030076801099)) (node (node (lf 8338730055520019054755) (lf 98966247473176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 119311307448473) (lf 16040911023)) (node (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 15101321423) (lf 15571026104))) (node (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995749) (lf 8707854109071898132676) (lf 108203214782563297027211302)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 990909030104334484) (lf 1941613)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 122610379350219) (lf 132507192107217)) (node (node (lf 15906250925) (lf 128656283091016) (lf 15906250925) (lf 15906250925)) (lf 127007083520195) (lf 106389051217826615441096736) (lf 139104127525053))) (node (node (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 8781650092566125297862) (lf 62129454243913)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 122610110881943) (lf 132507057823917)) (node (node (lf 1035927981128999074) (lf 116560312827956) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356162593) (lf 123709890978005) (lf 958547)) (node (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 12101532535098593321030) (lf 1013431976446263456) (lf 3187075)))) (node (node (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 1080961229026328744) (lf 131957099724906) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560262138234951729288) (lf 1603345245998456930)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558581) (lf 14295916739) (lf 15638241481)) (node (node (lf 1008911880453079196) (lf 1572928) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 123709622509781) (lf 132507192090799)) (node (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 9298167940976408625308) (lf 7852564565))) (node (node (node (lf 117110136283283) (lf 3408169) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3539297) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 119311307530437) (lf 131407546245323)) (node (node (lf 99517413499043) (lf 109961363914776) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697948) (lf 15101272217) (lf 70926084202605)) (node (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 122610245099679) (lf 8389615675))) (node (node (node (lf 100615985504407) (lf 3424567) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 7449731147) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 52232641470487) (lf 68727060930661)) (node (node (lf 1324114369164197927) (lf 117659019165736) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12953575607) (lf 122610245066907) (lf 132507191877809)) (node (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 123710025212121) (lf 139104060407996))) (node (node (node (lf 10330573028833030774806) (lf 3522881) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 65424633159703) (lf 123709085573321) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3309943) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 999917878962176198) (lf 139104127590573)) (node (node (lf 57727649128487) (lf 125356405981236) (lf 57727649128487) (lf 57727649128487)) (lf 96718788228421268288241696) (lf 121510733455565) (lf 974931)) (node (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 7181475939) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c1bc891f057a0e5a0acc9250216055c03d807901d6014c13c827b02b60564496847b15d624841e887730f061e143218803110e0822321c851112a230c12584b70c3e2464491892b0a461a1c57a87b50592247a1e8c201124a24b408386450032204440987f90ff620c444180b507a20fd44428887101a200c43388510c860bb2322c201020e116c4428887101a200c43388510c8a0bb4122891d12322bd448f831b05920e5a322c201020e190e1878379123e0e5c164891904961e8c3d089231256169e29184df8d0e1eba175c3f505d3202444642e58dd21f6a085c15700f601e4075805303ca2b9c17482e505d6042c2d3815b12362bc433786430cf6191c322892115ee2464122884f101a227c4788af3124a2c4c26f878f0f462c42589c4e5092a2c464918b0d8a6a1eba579c52b0f5d2bc648d80eb15ce0b94174807900a62bca230c3cf09ca118432645a7821603ac0f28ae705d60b94174815700f601e4029892d161a246c0af8837107220ec3fc87fb0ffa20c4409881f016e006402d85a709322bcc3378af7123209144278857101a202444f88f111362bc43b88b0f896e248c3d887af057a14cc48f810912512bce0c5883f100621445794b0d925a055c03d807900a6015c492847b0cde2c2e57589210d021a0c49589311613180c583c7210ccd2bb616487b088f72494496818b108a20244468aeb1242082622d83f500320f4440988fd1105042e07581e515ce0bac17282e902ae01ec03c805302fe11ec05b810b12360824492849915da1e9457d880d113e23c457e801910221fe442481af0c021e3c57b8919048a1e8c3d08851124624ac401888716022c164908b03879a0fd2580c53515ff1a7c3d74afd8f4a12642d383cf09c92bee4278af3848a2bdc48c4aed8932246c0f28157125a057c41b88390ff21fec4248813035e006421385a715ee2464122884f10a2215442b880d1006201c404889f11b223c444388c711362bb43498af10ee21df430f84b71256248c30183bd0cce18dc38686d70d712bc627283cb0cd217ec301878f15d31e844954209923607940ab805309b6016c40d881d103e1fe43fd87fd1092204c41d81af0032057c21386010e2e2bdc48c8245109e214442a8857101a200c40388091156233444388c711362bb42958ae9079619343b8877f0c3e12dc4958923077a126c10484d10ada1542574c54b0a06248c24988358f4612da407c3710b9b0dbc010410b81d6079457382e905ca11ec05b817f02ae01ec03c805300ae056c08545a5892e12da2a5c49b0a42140a104c49b0b421694280851f1251042e492892d04022b9c17282e9020e2bac4908ae90032203c40987f70ff620d4426888307a20fd44438889100620144288895116e091448c8af5123e042c10482c908fa2bc42d085cd0a962b24259892295d3116c443880310a20914574891895e32bcc5784ae9820e2bd45744af1859217542b88af095d31164100891f05920e54425c36310670d84010447b82fe07940ab8053105e20c441987f70ff21ff4408881b106e212c00c81af15d2246423d8af992362bde11782b9052d11ee426883502fe055c03d805300ae056c492892d15d6248423d8af58212081449489310a521c4634687ae88f70804083891f02160824164847b07f2222440288e70e222bce3f78af1872e0cc44994711923e042c104847b0e221d3436b86db12662bbe19887da95d3055c03d807900a609144278851101a200c466888715d2015c0ad8925125a2bac576c92108b70fd422d83f895d70f74349852b0cd21e442814ae980b6057c3d283cf0c021c5c3264ae7816a06b441988e110952b961158ae3862a091a570c2290542056c125865315bf213c56ec91311992b6e228801495b31e7c30f4ad78bfa186a56ac0ab015e2b4e079811e95a3039c2ce844708aa1b4a567c53f0f652b3601f84d2865b0cb400a4acb8f82125c3c74aa3888e2a8a564c49b0a461402563c63b0c72114c37b8014958b18ec31c845307812b0e2398ab095831cdc2398020957f070436a4abd8bfe1b6435d4abb82c61a543344ab98e321b5255bc5ff0dba1ae255ac9051567244c46c4ab183fa0082557c1d100292ab63878a0895570a7c33887830ef608140ad864f1553060c553c8cd154b244c41e4aa388921f62550c79505f2159254fc1b106112a761b68a9b86d6008254cc6090f2d2a5e39387e4952b0a043278a9390c22a4647588d2951f200c4618618951b0db42e387ec9517039c1834a8981961592543c807118d2a1602b82829507056c1404a81879a29fe4a3854113a129f6539889e94f71b043ed4a798b8629de2e0802094eb182c3cb4a73901a224a538c63d0c6e1a840a64a6f909e0922536c4ab0952001a535c585002929a6531830c94cf0cac5244a6586560ca400a4a63847a298611f800694bf1b3c36a81dd14bb112400a4a5b8866005252cc73314af1cc40104a558e1e193a529c61108761b4a528c611149f184c0034a4d9226216a525c8cd0c99292637886ef0029291e118831b060d29163c98a2a94871b7c520c3170f9928fe1ee84fe947b1e943264a3b9022006251cc805121528de1cf839b0d9928d6210841f0896123a519c4a51463129c0034a2f82c619a2516c0630a0528ae0b4866894530edc26a4a27808a1352512c0d70029) (ReplayFast.packedGroup 6 0x246a5c1c5230f692dee1608b7a96c32d845c14b6596ca2e1c4968b89123e2d5e15e835f052a0a643ca817116ad2e26083810916ea24a25c3c64117052e1615e822f15ee2d7c0fc8175000204941328269065e2d240254b83820e2e044948109123e0af41af829505320e5411c81ed02e92e0629485b30bee140428284a508ca1ebc20183e896cb0b045b2892d16f705a434a8297162e0f8c5224b658c822d86160810716c224a4084891f06be0a641ca81930f612d0e0838b430efa1dfc3c087a7125a2d9448b8b751252042448f8b7b1232092c42888571006202441f889b030e12dc5bfc66f12462df629187ae96f70b245bd866f0f612dd629485b30bee14142f9846507ba11343d7868d09192d9634a8b6b1232092c42b8809113612dc49185230a3e1ed449482d316c92d0e5a18b75122d2dee0c3883f1006225446184b70c3e2de6491892b0a462dde34387b496eb2dd44968b6f12322bd441e883f101a200c42d889505021e3411684b7123a248c564851f0b8a24a454e8109148e247a57ac181030e2bd43378aed123d2dd65898187107a20fc406880310b6233444a82810f161e3432984b70796248c2918b738936140a589c66f16252d0e5b78919168624b45b8c69516d52dbe114824b05022db6526884e96d70b343d84b658212247a5a1cb651252042448f8b43045208b448c891d16d30d645234b4396ca24a41408b4310b6148c4068923112612ec25b856d0ade124c4938b678b7a15925b2c641020e2d825b1c803119d2d0e140885b101a213c1258919164e20ec35486a1124224ac2fe8b4296c314a42d985f70a02141423284a50f5e1aa41f44b5f845e0acc14a4b5d86be0a625abcb5716b717145acc5c700412d5e28383e50cc600841b187ea95fb1c3433341e7893a2d5a0f2c2c10531005e02980eb00f201ec00b81e700ae0794337891b122e20de16087b083cb246c26d891702ae041c058807705822bdc14b82991232089c3ca8237162e0d1c48e8837048a2144401888715fa24b40f287c30f8a24bc493836f14f210ec2b54afd962e1a5452283cb07ae20e61fa8920906f0c3c18a83111266247c3d987b10fb61f741cb86a908aa085400a85910b2a150a0f2c245109e2034433889f05da07940ae883710721fe43fd8831102602dc57e801896af15dc2b24b55901621620f3c1e7124a005c41d891696a70b4c10d81a6907719bc597481f8b8e1ff6394802084ff0ccc00a41e7924a005c48b815700f203ac029827f1236016c40d881f0ff21ff4418883b016a02dc0ae87c503ce079459f891904560b043238299109e203443382ed06222d461af891e967f08bc15a829684ff249400b891700f6014c13c827f165e1aa435086a70d2a24844958931125a17f45a58929168e1dcc3c2851f167d2d3e25b8b4d9012226a5a5c10908fa247c1fc82d3110e200c4618ad912462d2629187b2968f14a45a187a112322d1616687b29687187c46088c3101a200c47888870f1e0fd424983cb0a052d064958b3f92462cf630f8b3b896e2ce646388eb11312cde25b8b3584962cce44d8b31917a215a597cb1f123e2cb616987b09657221c594c90911292c9e16687b4964b092c591c61f16432a1c42a4b1f821224a458ec5290f5d147e24d851f163716cc2804b0f829209943c98235046618ec1d88006906b16f4283424f8ae21f3a0acc92b021717f430f401782ae01ec03c805302fa042c0ac866f002e015c48d8af71232093c3b987850f0e092c42b880911362c3a127c157106a093a557c7dd06161f6c2c88455155d20d657b8919020e11ec115884f10ae2034404886711362c5448f8109062224a441a82ec963314cc3d7483595ee24641a387e90f5e16b429989271246126441a4b1784762c2e11c800682bf00640af881311fb23f441c401782b219bc085815700f203ac02989251616246c02d8af71036207440f89190ff21fec3fe8831102620ec05a80b70456191c3e2884f101a219c00b801903ce0bb4188891f162b0af43d840178cde005c0af8b138cf62bcc4904b0b82ae19bc029815b161624b2578c7b10f5e0b2429186439232248c1e8c7a304950566085817d02ae01ec03c810701d6014c0ac805712360f440c5883f1006214423d824f923a08dc1b4829a848b09143bc824e88f72bdc48c822b048a092c1878311062a1e8448f893312560af457887b1003e0e5c34c87db0dfe087a1e8c91b02ae078c23d877b0c86057c1e8801910221fe44188afb816a1f1405b447b82ae246c23d81e315ee246457d87710f021e94125815f109e20dc40687f910ce20c405a820905d92bee0ab891b08f6078c57b89190c86057c1e8801910221fe441880b50456082457d82ed08c3203443343d195ee246422c8af1123e0de4588891d04560f4457d87830f0a203444f88cd08c12c4611b888305350f4622c8af1123e0de41bb8af7123208ac57d891307a1190e41b87f9106202d405b87c50c852bc615e829915cf0d741ad802091070d9c1b2802082b3042c0ab807901d6014c49281591236016c40d87f9106202d405b87c515ee24643238851100620fc321818a8c8f08ac12582450f460c44491891f0a46191615e87b28c87055c57b89190456082457d880d07a211ee1a3837705320af448f42098402041c10443d18402041c43382ed0413)) (q (ReplayFast.packedGroup 6 0x146c49489210b662f4a5ebc509054e2f165e28ba71246146428d87af1252248434985b31702141407a8ac30fc92f161538ba7124614645e24ba78a12147c3d789290cde147449086a50d5224c448b87f5030e08144218ba707012f5635287ae97a70f742824bd190b62f3e4898874979b249403c891b00a62f22575caeb0f5d2f2e28e8920979314243d78aeb124220e628e851b10712bae0ab8aeb17912f1e34686a7178e24b25e4c92d0d522f1e0ad891696cf1aa45934839924612ee28f892880f3246c153801700a60214411882510522034401880710b62254445807909762d9c3b8877f0f4e12dc49689230a46126c28187af07960f74337883896cf0d1c14087790f1a08b425b891d12462a742e28ac8897709e40588825100622545df85290a4624a449184b30ada15bc49384a316cd12ce2598777097501e64138805116e21e4412880310a2208c40688d9016201e45e1c933104e201443c8825100621445e1824512322f1c1bf8349123a08c43f387e9061a07dc5ad4079816201e43f387e90692171c2e2891d004207dc184830f064e091448c4bc78fe62f1657a892897870c3c18b8313123224745e0c231060d2efe41488071086209440188510f661ebc41d8917059a1a8448c8baf9256220e3d0824a907719bc0ad818b125a0814346893080f31f9c3f4870d0b4216cc2e385c50b7a24a452c8021124e24bc39b8729125a24c430087f50702176c2ec874b0a921ae200bc05300f2005c41d805711062eba5dcc35f177224cc3de87bf124e247411b830d0fd20a6c0f98a7897732ee448e87c30f8a24bc4938bbd8fce1fa45ddc73314f12ee611b8321060d2ebe48f891b020e0d7c5d74bb797361ec43d989230cde14d40c38921122e0fd41e68b8912592ed63388ad697671a9c4984bb1857a1ec4198822f15ee09941cb8125031e074c10f8699029d2ebe48f891b057a2e5c14a82991232089c11c8baf12661e741258851100620fc1ca87b1040206060c98180975f0e441ca87b1066607b40c9821f0d1a05d25d0c7bf06d224720c0c181122d2c4611b82949107042449483751076015c48d810700ee014c5888ba1110624cc3cd879d124624642998bad85721eca441cbab12321e843d1892b124614cc2c587af0be617e434f869908ce1234441801100261bf419d87e0975708bc57b82b903f21ecc3d8853312461e7c49586870d4205d4000812504ca09a419c804a97432c4408489291076015c48d801700f62e825d4c187122d2e9e403887a9743041c5d04ba595ee0ae43d987b10a6614ec33789231242125425b8895100620fc443818717470fd448b83cd02d224b25d0c36f06e200842db8a970fca24c439a873108d224b449785f70bea1e9430085330a7615b4491892109760f3433b889b0ca6202446a4b9f877e0052588c83b00a6041c03c801700ae246c0848b1112512e764918b9b892a12da5ccc4b712452e5e11782b905292e5618987ce97271e7448c4b118fd21f9c2db85b900421cdc0fd8729125a0a6458889310582247448b847b0cf22e4642a81871717201c4214b758f1e29ee427891311e120ee08380b100a6249441d8b8b068e2dd453d891e971720ec492801700f601e408380b100a62e2c4948109123e2cbc53d4b8f8b762e3621c856a965f0d641b08363123a00843e185c5125e29643f24a7b965e249c3e287bd0f822474499892f06420c2453d87e697171e1c3c2877b0ee6249407580530a3e2bd449184b71126203442d82811236016c1b4881b123a1fe43e28831016d2bd62d987e890772494083805310760d1c57a8b75123e2d965b289190f421e743d1892b1266248c5bf8ac90a46126c19a83330b8a1ebc28180150d3e1a1c1f48593076613425b2c2c907221ecc1988b6496ff1f743ed85930b2a2d2e37f801495eb20ec1a3892500f601e4075805316ea247c57a891b00b60af45af881b052a24643fc82270f2a2c5c125883110a2215c05b88031012221c44d85a51246148c3da85030cde0f2c1ea883895eb247c1a3801700f601e4058805304ee2d2c4968107165e249c5c4891715ea2464125885110ae200c404883f1136061c2d28b7e95eb2bd416487b3107e148c4018923112a16925c4c69516592d2e48f8347016219040838b81165e24a44938b4b122e2e2448c824b10a2200c41f88d297130b243d98b130a46061c49188470b4a202c44e4b4b820e0b4c1ca821b12621ec433786a90d42248449585fd16952dd6492810700a604244948b7517012de639087e69687164c3ec4b2f894616f42b2856b0a0e04143f683a1088e11ac52c843e920f2424483483b924a005c03c805316861dc43bc883b125a2cbc140891b1712247c15e8b8b12321e843d18b7897172bdc5af817102de0d74519802107ca140c283852308ea248c3cf892b170f180c3438664965f216c406883d165e245c0c3866f15ea1ebc48c85230f46248a597c695165d2d962918b4792661e6c491483b96861de43ba8771124a005c03d807900a6190441d8b6112352c7e323891890770a0442d880d107a20ec48b88d39626061a41dc28110c2201c469885b101a2304442883b0c9e2c7c48f82d30f621aa435086a7124224ac49883f90e82187258fc83b02122c7c49486a90d4224845a3892a9687249400b807b00f202c40298b4316ca) (q (ReplayFast.packedGroup 6 0x248c24d8ac90a0616c41f4800307321354268858d009101e6284851d0f55016e492850900a601e41a3827b04fa147c3f487e7125a16cc2e385c51252008452c851d0a321ca44978921124624c4300854b07961ebc02d86a9122d01e603e807b0a12014c5e48bc480b72c4c1028185154e194a00bc053002e01e402d8057123603ac0588bb9123e2e9c3c38773010a20944148803100e2144421888b0496207c48c40eb8fee016e41c80eb00f22bec41887f91036016c49287870ee6005c0588b41010a234c412834705ce200c48e8851049624645238231123e0c1c1938bc296831e143c18773053a0aa415182a7122e246448f8beb0f62148c33786a11681234e3c387850ee60214412880310a2225425b89230a46234c5f4891e91a71e1c3bd8823101a216c5df8280907301e402980eb15f620c43fc89251036016c03e88d312322dbc3c3877304962144401883f1072248413d8bed0a121eba5b7c7730ef62f245b748d380a601e4492851f125a20e4490807d0a1203ac57d88310ff2206c02d80b111a60d1c173891d04620c1c19389330f7a2eae3f485bd124d234e5b389170f0e1dec0ad828110b6203441e88d296bf0ef431b48d98df22f32311c35f16bd060651c885280f301e402b891b002e1fdc0298181053a2e9c48f835f0c462e5c14c880d1232233415787b1122e1a5446c87a512592e9e14e82ad0562246448b8af702d21ec4496866f0d521e9449088d9079a0bae17588d49747168c4934b119472225a582c5fd0c9923fe0ed814e91b319bc0ab81690d521a84496892112560f34438c5fd0ca5188e14e8077110a188c48c82af122e213640e87b08c472304442883d045e2bdc5cb8bad02ae0d6c3d8866f103a245c0c2884d125a1a4c343868d124224ac49883f90e96187630e87750c4521363208175000204941328269065e012c29a8b04903b19bc5c486a9160a24b20c0c077010a20a440388431116207c48c8647061e207448f82bd06be0e3c14c820102ae06043d8482f86aa2c42410c1690ccd207e57b82b902ae1ec43378bed030e2e8c490481d89b602c41878819123a0c4c1888933123208bc57b82b9175a1ffc3ee81570f62099c2658bed0a85206611b8369060d1ffe57b8b9702ae2eac5d247fb8c8e24623fbc0571236142428a807d0f5724843a4c7b3175a1ebc16082bd123219bc35286930d3e245c48f8931125a24ac10287a10bfa062c30f837b97b620fa16fc4730ed905fe2e280b78e6a1f9205ac3dd0cc901e6075807904de016c40d87f9106202dc05a8925002e014c0bf834705be2e5c48c837b0c8e0a7415789170f621ecc33786a90d4e1a842948523124224c44958929124611f43cf85a50e2f2cac1fc4647810a09145f3882486f7014c03c817f068e2e5c48c80eb04de016c40d87f9106202d416f881d0ff6204c492850900fa09144288803107e1ecc16082bd122e247c1a5801908b2147c4968b130316081449881e18fce207c3f4417f81d601e4137805b10361fe441880b7016a249400b805302fe078414e837b123e1ecc29485231252248c2b784b31136202442b835f172e0a5414c8919044e0abc3d1824d0f62245c1878193071d109e0fc802086f70a7415682b11232245c5d687b10a52148c29586a71252248c49089310ade081e259847d0fea225c2ee8805116d078604288251006214444a864712322eb429485231252248c2b784b2835f15bc491417f81d601e4137805b10361fe441880b7016a20843ff88ff103a1fec409884910321fdc426801700a6142403e86450a122494137891f175a2464323822b0622213c4288855101a200c4038867119a23644788877118e0bb41bf837b03c200640d7842702fe1dc43be87ab0e2e1ae43a48931040e2c4c30f892b06331a643d7417f884e142428f892d0c021c5c35c8749040e09dc491849b174e140c0bf83cb0c9909de3d18aca84e32f9c43b4079924a005c075891b00f2247c5eb827104f609dc48f8319010a20944148803100e2144421888b15e219bc5f681871242245c1fc82d30d4e1ecc498852908fa24a218cc91f0a122fac48c8ba9107e200c428824b048a1e7416f80b5105e1fdc4388318975314245f789210a3a24a458e87b30cde0b4c5d44bef8f5e2fb633786a917512fae16487b297d3092c3d982c912312f9e484885097af005c029827517ae09cc13c8bc9010a20944148803100e21444458aeb12422bc43378bc707ea24a41e585b30a5214125e3c66f178e2f961fc8be388fa24c25ecc5ab0a012bae2958aea97a7092c48c427580a61dc43bf87810f4e09d4496851f010a20944018851112a092c25b891912462f2e1648b488a3f14245e985090936147c281892907ba2f2a5ebc01717ae2f6414e82a9122e1ec43d98b890cde1aa435086a70a52148c4968921125624c4494892317c311f43cf8bdf8bfa0fe430f8bdd910e2f6e48488c297b302144118825101a200c42d889505021de43c684b71246148c4154bd78a1201f44154bcd8df60052415c7b30f5e0b24169866f1232245c114818705022046526883c869f22f441540799236249400b80eb0162014c03c8bcd17ae0d1c1a78349123a02d441887f91022006422c87e70fd216cc2e389290042147428c81f71242248c186854b07aa298a5ebc91b17ae24925e9c9230a32) (ReplayFast.packedGroup 6 0x2e6c22dc8951132200c403884108b6246a13ac843002e245416780530a122b3c49487b50a2224845b3869304ea245c496815702b62be2439c50910cf0b3c3d9483b9076061a426c6791051210e00b8915059e249441cc52f0f6520a6102818a903f2b7446042758cde1a7c349827517d9205e337868d0d3205660ac892c84eb24b413a892a902b2054470887282bf0ce419b815e90030f3432644bb899e09aa0afc6f90029016e118831b04c9015600c8801102d005e02d80530976015c02a891b002e207c48c815f053a0ab41578839123d057e48d881f12321e1c3b9824b02be214442b88031012209441f8887113602145cd89230a6624a4084891f057a2edc0ab8b5c903f1dcc5cb8ba11266207c5d38b50903f2e5c57b81f902ae2e94494845b100e20a4042810702122ec448f445b9086222c40f40178976015c48d805b00a6005c14e8ba7123e116c48c82af1073245c40ec7b1103a2e2433786a1110e24b449587ff900617f43d088c30c3d116e02984bb00ae246c00b805b174e116a23dc31505dd0de623e85da841319dc4984203919a244c442401780b6014c25d80571236005c02a815f0406247c15e882f123a0de404287ff123208ac10489290a66248c24a87a3166d082615e87b10cde041c417891d04121dc43ba87a30f42248c49585350d321a843438921126224b423e83cd07f22214443880d10062334428865302ae11ea104c2bd105e247411587b10cde092c427885110ae2034401880910ce20fc443889b176e21340ab89170532062c1a3820905dd1ffe25d80571236014c00b805b00aa057c101845b8c46247a1bcc8251052200c40388511086222c40f89190456092c3d887a30f4219bc491892b0a6a14cc34c892117ca24a2101c07704060424494853312460de448c87a31736226444d88071012231c42b824504960c3c18b8311044e1e2c499891d155e1f6c3ee80db0dae115400a86210dfe24aa1bccaf70ffe055c499879b1749080e0428823104a20a44068803100e22ac44a88431116207c48c864710720c3c49987dd0ada12cc49185330b0224a449384990b46154a0afc91b02be080c0848929020e2eb448c87b30f5e1d24160866f1242245c1bc818b107e2114401880910a22254446824507f20c5c23c89330bf215b42c584b312450de63378379040a091449888550d1a1a64403892d1256231c3d0810a82bf246c0af82038c8a247a0afc0851052201c445884312361ecc3d78749058219bc490891708b60fd40c3818b04060f340af4839862e191a415c83d030d12ee02d8053124a12ec57d882b125214a441c4a4789462f62415c7850ee620ac291852b1246248425b8895100620940428109123e2cbc523482b8f0e1e143b98b13010a042448f8be910aa215c40388091056226c3fd8922962720944148803100e22544158b988977249402d805309762bee57d891f15d614ac4908523124614a4494829d0f6219bc5898919055e1e8c48b8b890d4e1a844968931125611f45ef4b13853a1ec43378afb123e2bac29589210a46248c294892900ee2c4c25988951006221c1fc847d12621a9c3468917170a0aa448d4b138ada15d403d893295f72bac29589210a46248c2948929053a0a9c158891b122e2dec3d8892d0cde1a9c350893117c224aa578cbdd07f12bae14e87b291a7225448488b48a3f040c01044bb924a016c00b8053097614a4291852b1252248c490851f068e291c469891e948f1fec44a889b1006202442b8a4712360af44178b97163e24723fdc4b30ada15d449987dd0fb20c3c198833506661b5c48c80150f46091437e84b710aa24ac3c485d1900e231c310451f8a56248429189230a5224a428f891f0ba21fec25988951136200c4048857148e246c5ab8b60948f21043d88af1059220c2420c887107e19bc5e3818707f2245c23e8bb2906308a448c47fb8ada15d449987dd061e0cc41908919123a0914115885305de201443545d1810a20944018895096615b42ba89330fba0c3c19887fa8a3f04244188085104a20a44018807112a222c259856f0ba2249c1f984a30b7a147a25dc92500b6014c25d891f17d62464322891b0452210449187a30496215c404889b0b4a12dc49384930b7a1402420cbeb1232191448d8229159220ac2e285c7100e0084414885506c202145f4810716c912ee492805b00a612ec4918841068e20e449488d3821202144128803112a12cc2b78baa908312ec49188391252042441880850fea209441489311006201c44a888b0f5e12cc33786a50ba20fe449048398b6614143d787e90fca2b0c32e80f5170120c60848085104a209c4018805112a21e4259837f0ada15d418787dd126512ee41588071052021408484ba90571ebc337849b0a060f2c421888b07ea24843a48bed15d6246a40dc39907d11fe62ba84b28fef15c449347ab8452092a28fc3cb0a0d0b9e2d085da84fb0ae43da427b8bfa1e6436f862080b71fdc02d427586f6042a0c2c0cb061901f637a801480f70cc43ee40799016211a02dc92500fa142402d891f17d62464322891b045201e413d8ba9107e200c428824517d20c3c3ce87a30f4224cc4918b7f125501e6284805300fa01ec13a8bc91055016e492807d00a6016c48d851f00f103ae480884080f301e44948509175a01dc3a489210a36)))) (q (q (ReplayFast.packedGroup 6 0x2222673c90b10be0a0a672c03f04cd2196440886499c71b2c1864ce18062033266fc22f0f2d32962fe8ca499bb1c843f24cdb89ca193466cca911149335e1f48003000a0e9466ac2410f2d334e193837299a3330443d4c618a223182667c70d0d9933361188ccb8c0a1e5a664c6870ccd331e18b879d0f9d3316314879699871d44660c8eb11d132fe1e68cbd88fa0fc265dc2350f2d32e624d84fe996f180c0a4868b0c7532d644d8b3196620922659c6d9195532c662c8282895b000400284ac995f29344494cad84560922655c5ff0c35204e409801899531eb41ca48bb917a22ea653c7bb0db61f2a402c80510a60922652c6df0c31328e0848c4b1943326c2ec4c9f857a0e5264ec7bf062a1f3a5cac7bf1729326e42088b2954b1e3c0c38aa511e1326656e8904992f1f3c64ac91116aa091a649c91311c5324602280ae991f17643e78c8d920e22d2645c2c3015932263878c878c021932642c3470501320e1148246990302c42a94c7f868e1f9a403c8070dae23a46104809901222ea42dc85b119a0a0463ec64f068e31ee38687e698f300fc1354b4180c62d0263bcc550f2d31d63d08ad69087210c42d4c738d8e0c32638c52f10cd31be36b861898db2b744494c6b8a561ed2634c51918cf04242ec4c6582b6193a631c51718c311f42ea4c5f82b61e3c3278b6396c623ca42fc90110bd234648088d098bb1e7c1238b2115b1316e30586cc9013308440488ec98b3229c45e8862813b0274049803498af0a04479890910b9315600080030c29314e450890911e531463d28495079a230e4618c0298971ea46254c4f840a0622626c7a31805312e02b84e6901b1ea402b880d113e139a61fcc3f04913126102874e988f15b42fa4c458fde1f2a621c5ad0be931060958796987f21044274c3d8956033261dc70d0fc930e61608296986f05bc3364c3582de19a2619c57b0fb90de6084837898631eec3e9487f8c2a1e5a405c80b10fd30be24a8575096a2c443e94c2d82120ac40424a7394e623c2615c47d0fde1d4a614c22d0505309e3e98a3994722312612c2b9045e0992611c47d0e9930863fa847d0ea5307e36e87d2983b015c60dc3490505306636e87cc982f056c3294c158d1a1ec2609c08310b6244c4114c118f8608b43c742e785ce1fb2607c3cb09d1303602b84e89817015c1424c0984060fc2525c3cd08fa1d3447189130f4a292a603c1570c9d30162d085f49807125425a4c01967618625ffc3cd09c92ff64878b4d09692fee30c8b3909612e3e2518b8e97f32c8430d433f873611141e3433d867e003c19e4bf7893a15925facbf304fe1be45a14bf38fba1f6c2ca88d897e300b40364bef82d2069a13fc33504fd2fb6227844b0c6d1c96392816d0ccd2fa65f4858f0dfa1f625f4cb4b0fb21f6c2c8827e97cb2a8c21e4be38fca1fa41b18ac296270f945894be188aa00542c8870897bf11441e04bd980d600825ebc00507c62f363328bc98cd21c940b94bc7940e14a44f84bc5978a274429489cc978b14ac29d89ee978711441e34ba197422efc4ad867f13a52efe341867d12c92ee6392876c976f27c433889f296af2d5c4b5895b004219dc39a896696af2edc341867b16ae286a5dbc9d9004219e439a89d497432e8450a4bab974e1bf437f8baa9767180c31d4bb1974e1bec37c8bab94d600545d4c3350fb92e9e3ec87db066629aa5d2c2af01092e864ec868112d52e765cc89d50d02259a5ccc6730cea256a535c58714d52e1639384810ed92dee1af87e896e714f42fb4b6f87b619925b2c79109a92d8639b8b578e6a00825a8c7210cc92d062928b72966f1a3c3334b2f86920dfa58fc161052d222e475888a96271c8c3324af982de0a5a557c3cb0cd921460ab8280909b24bc36e892a9007076400a4275859e1ec2139c27510061dd43b8829d002e245402987b10f6619bc28485390a8214fc2978923124224a449287a30f3e246449586990d0e24c4496847d079a0fe4442880d119a194c0ab827315f1200e00b8915109a2bac33785090a72150429f852f12462484494892510062e6a426c29d0f6120ee29787b482b319bc34f869302b109d600b891504ea246442687710eea1e8c3d08923125614e43d98017122a14e402982c305aa0b5c48d891f122e2abc49287af0cde1a7c343883b124224b441e83cd10a12abe24d87af0a0619bc343883b079624b441e885182b620344668652909b005c48a827512322abc49288510f6219bc3d985090a8214fc58989211252200e44a88991006201c44388c7109a0fe2428c2c305aa0b5c48d891f122e08a4125885110ae200c404883f113620ec3d78b138a1214e45ce4afb8e361f92557c017122a14bc3d98017122a14bc13a891905860b5416b891b123e245c114824b10a2200c41f87af107719bc41d48e181ee047a447c90b0f9521ce58b8796909b205c5f1484796420912421c9131181116e2b7892687e7056c33d818684eb005c48a82cf108609d443988670a72150429f845b12462484494891f0f3e24ac3d886a10d321a1c48b8931125a213423e83cd108e0fcc405888e9147240445147fb954e061a22dc017122a0b3c3d880530a72150429f8923124224a422d87fa918729f427248419226227a13ac843002e2454167805304ea1ec456789290f6614e42a089231242) (ReplayFast.packedGroup 6 0x34d412180210b8e1fa407f8cd70926248c4638a7b0ce612c44d789c311360c4459848c79a6a231a53dc9d51346273c4db898d092e0c443d38a7b1a65231e30c88c711d622642594c5784221ca43b648599abe14a42918d4d05d61f6c37986e30dae1f742b688590e42337434687e709ea1ec4332866b0c1e07e4146817290b3351c5ce8c5716b61fa454b885900422e741b183711a89315e3948c570fcd357e6a682eb0fb61bcc37186d70fba15b438887af0cde1a9c3aa87e50fce16f42d985c50b8e2fcc0108c579a8e0d1c1b0836f1a92315c6a2cd351a8a186c46388eb1132357c18889bd137226fc6ae89b69abf26944d189ab1352357628b8d5b892e12c262bcd47135a2704188822b18ad35362958bd485d7352c39487270e360bac6a685bd094616143f4802101f603fc2b585071ab30e8421f4d4d85d6039c6a587270e521c846a680130042171c3f480f501fe2e0456485989a9b0bac0738d4b0e521c9c121833b16b235326abc6990c7d353639387290ba31fa41b1802085d7352c393872910b21f1c26d87d903ba1bcc37c875505d61ec43d7829d0a52353469b85d09aab0dc43f44d4d8b7a128c2b28d3b81b2005242cc22b045234ea2e8c7c70ba2142438d8721061e353442c8a1113fa284c3d38601159629ee53d824890b31c84187885913fe28246a9c4970ade354665a84b09a9b1f1c2e88721132e21644cc4d3d8eae34f26a5c7e50fce16cc2e285c71066352c3d887af0a5e14ac6a682c106e607bc6a7c7670eda1be42454d4d8486173416c4d4b8fce1f942e285c7106616cc2de866f0d1a1a6435286a71a7e17341a3830f06e607bc3b586d70fae1b8c68e8d211a8e315c6a4c22b045226226a3c7a30f42278a62bcd451422284c4f18997138227f44b287a702b61804565829f18ad351669a8d431a8a0aac150898a9a87350c4aa4d459a5631744f24d439a6a259c4b0896912ba1e9c6a04d21893634826a0cacb0c322a1c47b4d3f8ec234f6245844d0fb134ee69d8d2d80422a746964d3b931234de01083711a5b171c3f448598fb21d543d8829d0f5e1b5c390871b1a6a1e8c18788590ce634b242cc5090fb21be43d1830f0e521c9c38d8bc511b203641248d3710b2273c44084970ade227425a45d18ba2248c3ec87550f5e148c4924d2b9a5631d269cc0ff0a0d335e66b85069a37000c0028cd48ba3346c2e889229a6f29e4694c5650ace0e9c21f45d18e421c6c69a87270ba234a43ec4d358bfa17fc50c4d299a3a1be424e84d71a4a2364693c0d90ad1174638687210e361c9c17587d91a5234743aa81dd0dae1ca42e884d709b21e443ca849f094214246938a1913fe1ec429c85350a66001c46c829d1296282419585a3038e26bc629899905822e7469a4c538f5230446298c4a9a6b090c0aa8967026e055c30d8d3186f6061a693c7b10a6614d429c87a50a121b5c46c832b1a4e28044d48d1f0f8608ac1e686731a5f1e3c5b1864c9a4f1e946938d33079a19cc66d85a3141634c44d54d2791ee23cc4758909118e228456b8673173a24fc4e882c10b46312c4c645d18e1a1c8438d872705d61f6469486f90eaa1b5c18788d9065634bc3d28d270f5e347c69a85d111ed34d629a8d3393ae268c698c7c104561e3a697c243135e1ebc3d88535045612fc14e83c3000600141cf879704820b045ce8d2d8c3234ae59082469a53347437c86d709261dfc24c84d711b2349426980d90ad2347c4ff8d27879a19cc40f4d25873610fa68fc535139d207e326881f0c31347607188d89a370bac394871b0e42284450989e30c021f643aa88d90f5e0cac06c85090a4614d429989ad13e2274c50387c304561e941e68d1f183a124c24c89fd14f2159260ec78f18a61392175c7210e1a1dc43ba87770ef20bac3ec87dd0eaa1be468e87a30f42284468d89e30f5e1ec446c827f0a7214d42998509053a0cac06c89c11292274c50389ad079a347c2728cdb114e19ec45e896510c60b0460e89969a3f16842d18bf713f934763ee87d90eee1dd4693879f1a3e349468e4d2782be25fa692c7d90eaa1f74390870d0f5e142429a853302be26044bf897512fa23641e6867301b2336c2d085a317ee25ea175c7770eea1ca439387210e1a287450b80210f3e1e844f58d25130e349c24e8a0505d6142429a853313b6283c1e686730b46336a693c7a1130e0bac3cf89eb0eee1dd428485350a66276c50783cd0ce6336c2d085a3140a159407d87e885d71dd43b887b30f5e2eb443382cd0cde1a944cf895112da276c28a815b079a0bac3274d258e521c9c3908d1f13f227ac010849b0a46171c27f84d10f5e0ff440d4d1f8fb21f7468e8d1f11b2348e24d80e31a43148c2694d1f82be25e268ec15f12ed346e4f88a170fb21f743aa88d90f5e0ce4291897f0f46278a68cc4b11672187a66dc7a519b5345e66c84e49a2b2a4c1404d138ce20fc459584b09a230c54687c90b0fa534361148a849a171eec36e87ca8ea708143a94d098ce21862683c90f169a300a462c901118a1862682c79b0dbe340e5fe87ca912f240444b4d018e561f9267fc2370f2d33f63cc87ef0cfa33ee3e58cf99472186a67bc901118933d645184e499e729b43cb48279202209a678c6cb0ad5339e1148cc7053e339a677c12b0c2933b62fe86750c3d33ae4858ce99202)) (q (ReplayFast.packedGroup 6 0x19a2429c90110a5236e48488da9b9303541c84dc78dd61b3422286369b8b036c1834dc381fa0c1a6e0c6e50dce00526dfc1d10389321e1e68c869b7b1e2430c40c5818a001a6ddc7bb1b731b6c3e64db78ae2277a2f7c5ef0edd23a647488eb117136d607b83949b6708a43d4805705460a1462c84ea9b63222c1fb4daf920e2282444c90111120fda6d6ccf90f9936ae07080149b531d346d3c8c511cd35966b2874c9b4b17f44f14da386421f6a6d0c6d913cd367e3548d9d8a821eda6cdc02501ae013a6ccc12f025a0c126cbc1c5060936563de8d938ae21f2a6c8c0571281363e64a87cc9b1b03cc03a4d8b839a0c1240ac791145e28ca389c66906a7055c14240198e261c5400c881506a5362622487069b0f07041824d8588ea00826c1c3d50a05360636d89e69aff052402d4d7d87aa13fa6bdc5bd0fd935e625187969aef03c406a811c9aeb03240824d699ad219326b9c6a10f6135c622883c899271d34466cc93119935be1ca838f01be04726b6c437075535ae24c89de9ad31e242744d678e9e35963e68d63920e23926b0c3bb0c6d1c0e02982988def0c3418280d914bd138e271828480fb1bdc03e47018e02004c3814c77806631da6afc1690525356633f8c489a9f26243d489a69a8705bc14d4d3f8022003c3824d3d893a16043ee8bf71a47158c0ee80d915460052658c7790eee1dc402b8cb11a292f3e07f81031591227e153810918960dfc5e7889e986b183c61a4d1580ae14542744cd783ee0712669c5950b260052608c58f0b2200520cec19f033a108a5fdc01100260cea5eec47d0e1e19dc36d874c9703142c6014b6384d20994598c0e300952b2e4d8831313892a56227848a94e71fcc663488d8bfa2fea42cc33119a520ae15282eb845a09de1a4828084a31a9c5b541e1918e07844638d4d04a21ca40f787e50b66353c353825103de1ca43f285b3118e35346a78d3f0ed61b8c36b866f05d609dc6a5882b1a6a21644c089ff1412275446c83390fba2fcc2b689e50f3e216e24b885a90b335344638d4b04ee094439481ef06de1f942d98d4f105634fc3b586e31a6a1b5c33788590ee21dfc3d3896f131a265446c83390fba2fcc2b6898f10b7145c5fd48599a9a231c6a5827705d6094439481ef06de1f942d98d4f105634fc3b586e30cde21644b7898d1326265446c83390fba2fcc2b6898f092e223242ccd4d118e352c13b8a9d04a21ca40f787e50b66353c4158d3f0ed61b8c337885b134626ac4b8895711b2216419c878d0fba2fcc2b689a5111b145c446485b9a9a231c6a582eb04a21ca40f7836f0fca16cc6a7882b1a7e1dac116885910b523ce479878e90b71b8c36b8d1511b22fcc0738d2290b309441b08859053a0a9415487b30a5e24f242cc15b1a9609440f787290fca16cc4638d4d1a9e34fc3b586e31a6a19bc42d891311821b5c337861c90571a644954251918e2a741a382771a96353401085c706c60dc407a80ff0fca2bec5c0870d1a7a094425283e90a0a14bc42c8a73105619bc34c89c1132e284450989ad12922594158822d0f4e056c44ac601152920ae6a5827714e6231c01085c715f635343d8829d05b2225437989971422274c50989ad12ca08b43d3815b0c0219ec42d8913105529ce3c886a70f620b344bf8a330de604f431c4859918e008407f85c71a9a352c12884a507d214142848493159203d45c08afb06e22a7417582771a6a216435387b1059a26044c1897112de25ec4be89770f4e15bc3cf84b114e6304242cc8c70042171c57d8d4b1a6a03fc6a68251094a0fa4282852f0a121f943868ac906e20d8c54e8347173a21644d289b913ca263c4a0895d056208b43d3815b152921666a68d4b118e00842e387e515f621642498b9d111922563ed876f066e0872446c79f1a6a346242cc56d0fb21f743aa87b102be0b62128c5c70fca1c3407f8ac915f60dc41b188c7153a0d1c1758d4b1a9a335c28085070a1214bc1e5881b07d20e943cb822717ba1f6c12b82511aae1ec433786a7111a1f642b68858911b27044a4896505622cc242ccd351a8621644aa896112d225743d3879f0c9a2d8c5654859912a356442c879f111921664dc8859131d35664db898d10b30ac442c488d911a0fd244ac939127a0a9442c488d910e223448488bd112a2354258877f0c99350e4f289ff13aa125c3cf84b116560fd25eec70d0dae1bcc3aa87b1053a0b345988d35173a34546a1885913ca2f744ea4d43931e26345eec79f0c322f741fa48598f4e216268acb9d12ba1e7c6a14b31932e28444e98a1312ca1e9c300867b10b3056c68a864c85d7231c2de84a30fd21f9457d8729004203ec07f85650ad6141c2c28d5884ef352c4638d4d048609dc2de84a30fd21f9454e872900420dc407f8cd684ef231c0f08d4b166221644638d4d153a357c17585090a461f743ed856d0de628444fe8a13135a351c4f184970c0208ac25a8893122623c413b87a7101e265a6a5c8c70e423374388868d0fce171c6a2c4f51a67109c3354b31918e1b8c38d87db0fce2a746a54859918e21642918b311abd21664638d4d10b21b5c3ed8b3105d521664638859166334b453dc72911370dac3f348598f42231c6a68d5f05d6216428485290fba1f6c353856d08aa1ec4245829d05a60b0462b889a918f171454b489b9a92) (q (ReplayFast.packedGroup 6 0x4b40e14f579e7229245d34f5586223caa7a9c54115fd3d4665a8c029e9f17fc7a6c8ab1e97230430d4f498a5e3aba2ddc5bb00413d1e1f280209e8b02c42b24f438d0212c43c48ad89e83142c5cd4f3f8a563aa279ec5ff13e93cee16a82bd12713ce62c38ba89e6f25244f88f3585aa20e2799c5411d513cc629584229e5f1a643d84f2d99822262795cf231bbd3ca624a84e69e4f03dc1c94f258c0a1bb431e4f1d866a09fc55184530ad23c7426b4f23900a21e2691c7dd0fb2348c2b24f219956279a69eca490fb5349e2c087dd0fb2077424e8d3d1a4e1ba437e801501b2038c2b484d71e3f11b46924d278b021f743ec81dd093a34f469380e3002a2a8c2b48f1d804a3912693c1dd093a160426984d70a6a114c1e180150736349a78dc7db03b2053278cc7190cc93c5e5a788569e2b2c841254f13966a3c32788c9c10d0e270a787c47d0a3a1752786c51909693c2e2d0805315913c263ed87dd0b2a2922783c51d07f13c1608480829e072f6c30f4f018936149477fc0630a013bf618882489df711e43b74ef98c7618dc0ed814c9def2fb42454ef5840a0df2779c06305293bc61028ca49dd31ba47748eef99a61f6275eceed08fa3af44ce4eed936e0af44c64eeb943e11f44eb4ee98dfe18143ed81d9039e18f436786d3076e11bc5f24ee78d0e1a64762847d14353b9645d85d49dc71f64770c7db15463b6a76fc897096d3b7630286e90fb21f6c31b84511db7039c2cc4ed982e63b5e002812515893b5664d8c609da73b4c4f0850d13a13b4e285851113953b4645b8ecf912e12d2766c8ab14dd3b2e1e68cda9d931a6431c4ec7840a0aac1be4ec58d0e1a7c4ea47b985aa1ee2761c3cd139d3b064298cac9d7f11cc1f34ebd857a271a75dc47d1b613ae624f83b707553ade30186369d6b1e4c14a4eb38f660af4161893c9d6314e4757c2c30f653ab614e82489d5714e47464ea98d261eba753ce910b2a164c524827f0fb53a962a087b29d4717f42ff89af0e5626c2750ca0713e2168c4fe4e9f9156224c25a4e9d8f8a249a74dc20518313a662fe85ff13ca1cac4f34e9790ca0a0274ac8970b493a4e16187b09d231f643ee833514913a3e11c81749d1b0b543d94e8b95460eac2298e8988a21f62743c6d70fb13a164bd85a312f13a0e4f089df0b462772740c9f50e5627ca6fbc3111bed39fe11682809cfb06cc3684e7b89aa0e642814e7988ce11c42104e7786920c4c1be4e7592b219fc4e346f783821bda739c047065e099a738c05709d539be4cd86dd132d39b607e80ce9cd703dc08e4e6980fa0054733c3bf0c7939960fb81fb026d398e0b6866c9cc337043664e5f803e11b472ec6d51a56070a72dc68f0cc939663df87bb1361395e4a7894b17ba24fa72ac10100e5394e23384909ca314546254e4f929e1d4c49a4e4d88e20fb2725c7bd0f762802724ca0b0ae22802723c70f0d71391607e80cc9c8734d436e86189c4f389c50f86dd142939063098e3f84661e5a71ec49f0c221e5a71dc10100dd38e63c2878709ce38de62c82849c6b0ebc20d4e33820201d2718c60d0cc92ab65568a0a9c5f08cc3cb812b04c938b6133826d0466053a715ce2912aa0a9c49a4e2985620a9449c4e278db61b7c5094e25940e15c44fe4e2395ca25ba710c94500ae264a70fc005026610f436a4e1d9c3616742684e1b89aa03942684e19846a385e25087969c0715fc7014e1580d20a52709c7bd0f7e26a2708c39b0766382a700c001046a3802707c7bf193a1f2c36f897e83030c543df86df15ca06043e64e0d80220332270c4e10509382e3668d2b0e1530be0938c2e965f0a7416782b9129e26740848b2e9c1324dc161896e9c0f19c44b34e05932e0b0c4a44e038aae160c69580149c0300fc6ffc26904ce07640a74dfd893a10ec2198557078613426fdc5351bf31a4c3da4df7845637d615582469be70d24152837c9be3181424e83b71bdf10ec1d54deb8a6a350634f87b49a571b340e886d498331e9c60c4ca582120ac41c14c2f839a053260cc22d06920a940ad828117af2f441be4a438f3e3502489c6751a5522363cf888c9213142c61749038c1a2f5a480c79b194923ee2868dea91eb1fc452148f38f763062448c90311212126481884891e3240447a48bd921223ca456c909115921a648488689157244c4784881922622aa437c88110dd20b6440882c914f22f4453478f91f61e3a47cc8f90f1d23d647a878e91e323c43c748f791ee1e3a6f6c45500292afe3098abe9a271e7c6894d418bfe350240ec2d310392b863d38ae09ad31e946b44c5d8d02317267ec6df19f934ae3d08d2a9a331e7c68c481f8bfa207a446c673111930be3cd8c2e98ef00c463b4ca58cee32926f5c79f18a1290e3cc8a4297bb1fbc5ee4dc78c0a371a68ac7a91a2930663cc8c189b3f0b5c6cf4de98d422cb26a1c2391a8532763ce8c9c9bcf19d463a47258c1e1c92572c79d15c92ae63058ab89577183c55d4ab78f762ada6f2c69f18d5016e164805a9aff0b146bf4d25888a34926f1c6a10f69303e143828302ae1e34607866a9bc308dc6af4ddf82120ab41bf4ddd81ce167c6edc0130689376621c85629baf1b8c3ed4dd588721b326e9c47508ce1db26e8c76708d21dba6e7c1d7072d373621c847691d70e6433448df91d6237a6e5c1570796) (ReplayFast.packedGroup 6 0x217443088631652222c1a788a718060fe4041909b1e5130160838c04981f1ea442f88a3181d44063dd8fe8a1ff143c62550fd8f3615cc3de87cea1f7125c2b984b4a1f3081487bc47d0ea143d603a8e3301fe1fa2348c6910ccd43ce0df830ca1e321dc4838cc69d2f1e3c0ad8e9686a306fc1b5830c80b31ea4114829f06a2016414150ef8d2a1ed2876c7c10c0223e2875cc59189543a618b879d0aea1464124885710a62d3448584b50f0a29ca65ac7a31969439e35382d8a1cb143c7a850e38f661ebc35082d8a1c3146c25945d38f46174a829c15b20a5437e0ad83cd1b65437652688b2a1b71a943db4f178d023c5a6c7c79d1b1d43660b9866ca1af07cc0e250d5893a135a869c5fd183943465b68248a19f09a41c2826aa19b055c71b50cb90ca0a1284bc3cb212e218a815c497205543261c485f2a18f0b5456750c5879a3452659c67f1965430e5498e7ea1831c3c85fc60118bd42f60f8821ea1770d1c85cc5a10fd942de2d18c60a16b0bdc0e150b38b5a1fa2858c5a320e942be0b2835b053142b62db8a96a15714a45f550a98a521eca853c2e910f9174e2e9824aa14b06940d481ed04413c5e3d18ad904961e2478b50a38a5e428616b87b2a13f2fc400e83e88103403c040509d879a19bc287849510aa213c42b888b10822d341a783f717fe12d45d2909b88f216842b681070be942661028df2a12f229c68a4a3d879a180451e4c3f8f4612542878c3f1895425633f8205207e21e41be50938f522a12848c49517fe326c631508f8a160424601908d91a61762845c3590fd142263f78c61116e22d4451890709ca1e143e550878d521ed2842c8ab1209420e2858495189629f478650818c02336a83fc46d0ad141f60f88394a0f703ec1b950799f9e0dfa83bc1230236179c07a87e89bdb076c6f650758fea31825ffc7a517fd28f63878a3ca0e71bb43758014a0e3011413347098022003c3844a418f3a2902837c7a509d241b666c8652a0d71e941e6867b1812194a1bbc15b00ae1e941e6867b1a2a22944548b8b105a21940c4808306ee0a1a834c6a50845419e1d1846507d9419619b833900292b6e3ed87d9066e0ce456d50638fb61f6431c80e71005417e194832b20bd4186432878ea0bf334c00a905d88a61f6282dcd270b021f743ec8329065641662298014a0af125428784b6996b12542878cb5096d41561cc83eca0a7233c327505181b60c2a076c307039e0c3200cc2290ce217f46f3891302b6230418b8add149a193c142828101da0062827c3131d3541365e0830b03ea36fa825c1490c7141263cc8317055640fa823c5fb0c31411630c90439ab241065ed88e499671e842ff8fed196540fe67b88530c3640f63c582469ff7162c3ec87dd03ba3fec00a844f0be217e41c6903b81ee046a7fdc0df01c63fea81cc369060940de3cf84971e9940d637686eb04ca09a4819c0e3002940c622380149e33182c78c502f85720a4a816c8cd0e9d40ae3d183150ae63542814cb330969409e07c806ca04b18343078006a04705a416081a4a043134c26a80e7173d407e739832c94ab180452a4e5d8f26397238cc7190ccd407628184711035406e2998644a0332c846764f218dae1b8c7905017892e154a10cc2190ed540564858cf70c39404e1158f7b84e6092c7bd8914a023020c807c82d115140364858cf70cfe1872805c1d5043d402636f874c99d733ac1fc5007920a22042a85005993a400e4378910a0032d3447c4fff8bfe23c27fec2ad04913fee2c584d90bf217cc233844b0f5e10342464ff9892a25727fbc1dd06753fd61fe839907853fce33f8cb29fe317cc2fc846709193f8e46888a30a2a3f8a7f7c53b15fd2fa65f4859117513fae74885911fd53fb654388f696971bf45a54feb9d2234f41998c109fd3180445e4fe78db218627cac6031f293b0676088789fcb14447f1c3cd1fc319343c484e49fbf1a343da4f9b84723e6a7eecce907f13f6e158810907013f660ad8e7e9faf0e6c7eac44507853f4e64685dc9fa33e0c64e4b658a6a1a7c1de8b650c753f3e40588be9f9b3ee41f84fcb816215aa7e4c49d0b02134a7e3c5411a813f16483885c9f8711f44ad4fc18c7218f434f83c09f7f0abc1244fbd993a3eee64685d49f7321044424f91855a3e427dbc49509c937e62a08df89917018c2978c8a9f6b0c441558fb3840a3c8e791837c947f14ac51f4ec786223b1a7d8ce450ad13ebe29a8f789f3f3e7c2b14fad8c7a3eae61786d29f5317ec3274fa7895608ec3cb4fa58622377a7d1c2391f43184c3cb4aaf82ae2aba7cfc0fd0ad13e7621d80069f3705ac1494f9981ae00940244f9790d221da7cac68901693e4e37487de9f2308ac7aa4f8f952219527c6c1ab0d9d3e2e221848a9f130c4c084837e9b6f15d46db4f87993a242c4298ae49f0b36c442a4f83921e22ec2ec4f818d322c527bfc5230a72250a00bc01701013df61de863e9ef7215c1a780809ef30ef42684f77876e13427bacb7515c93dce251852f1dfd3dc654888f69edf17f462e4f6d8f663dae34f85429ed315d464e8f6792163d9644b87f89e3b16043ec87dd093a3c746914f638bfe260a7b0c56d061e1f727afc7dd0fb61bfc5354f5d821224da7a1caad1419174e42b834f169a21544458a870a323d0c5d285d307f13d6e30286389eb3))))) (q (q (q (ReplayFast.packedGroup 6 0xa941bb508f8f46423a789c7a31e2547f638791fc9fc31e947f04dbd8f3e36f2898c50f226140ae115902aa1cb1e8c872503f8f4240fa7f1c7a51fc541ae28a906aa1071e8c8414c3f854630fa7c4c7f31f113e463d18f909c230e7c7084e398f5238e270fc7931c3d390e3cc8e4283031e840c04e7b893e39ea929c7f124a549463ce9250a38317fc8e04d0d8f523432896c2ab225943a615690e8980b1e7460252498f463c327dfc7a31f7d397e23a8e5e9ce31ea473852138f7e4922685c7991a15478e33b8a3ca37717fc8f150fb8f3643ea731c60f1cc537de3d08df6a287184c8dd50af8e56450a15dc2bb215d40e611b90389d73181c75c4f5983e63d628eac46b242518ae31591d4a16b04cc85a514f824e453a813c02b204d49f6485889717012dbe5b78020a26b00ac89a527b829a18f293cc2c31f8d49de19087dca4eb08b488052738002050c5b152718f3a49be18b8c83853e320a475c8eb078149b611e8796a4d7126c3cb526996522e02933c4f10f5d4996158818aa4c709d42a143a7874e10f2930c23706d20a4a92fc001009132164328c850fcd2e463d18b91049549761178b6323f60004889525b8d322bb292cc4ad0f2d495e3df83151b1d49561518248a4a70c4c84c52518fe63012927c045249b0b2c134524b862e3252517c3e7145d49263ce83150f99491e097817289c313846255245869e0212921d0cb11ad47762fe91dca4830c4c902910b213148fe150861d164232b291ec127029d48ee19387de906b128c41a4dbd96522f6c6de523982c20a4a91bc001009d30a61a48c28a1730d1c85c85d8a46b1c6c919c3590fcd30661898c18a4630e8c1f6522f800204945b14dbd9b7a12c2916c229050948ae3cc857519f52cde3908b36a4531364269849f0785489e14292259022061a911ceab17d60122910c0030091487e3228f3500d916a634082b10212081423e85db0b5222da90ec5fd0c9d449e1569126a43708bc81752198ade176290bc7990dba32aa90ac125029d484e1d083e8a423129c3cb520f8dc61f62708c3b71c2135a61e68d68a41b0b0c3da4e8f852a3a3c14c520b8d0e1ec2904c053172d22c625487968b5303ac0c5405580aa22c42d44a8989562a22903c68310530ac441452058f7e0c4c3e652038f2a129c025826aa40310ec2b14a2b8d1628aa8ffc205070547f633b8601234d47ee134802316c547e61d283e8a3ef0e941f651f58dae1d0c3ef830f06f9065e14d8197052947ce0ab81a2a3e3032c18551ef862e092267dc6df19f5340e36d879b1a0547b6468864ca3d7125476551e98f0e23d28f3c575194d47961cf83c6a3c71e7c33e8fe6a3c3032c2b451df8f362f742ba88e5120e329a6d4c47d1b5147762ba851723b71e6444686190f0a2a1c48687caa3b30e7c1e140198f4e00628ebc2a1122547561cf9158950b22f442e8a84a3a7228462551d1862e363a8e7c0af015a008c03a51cd8ada31828e5c04509a5472621090550845471e118822f13164716189898897f31a045fc8df6a3871a9c41b51c18db21ae2270c7a90f1a138260bc7830ef6305a7eaca371fa9444e14b9113052946fe001804aa37b0d241168df31f2e0bb28ddc1c10da546ce134826501c646ca8dcc23104ca46de1918325002946d6119860904d2099431c863b01c6114c8d9c1dd002946c634a8b269fc32b744208fe0a35f0b341678008a35b150c004841c989b143c62651ab8f3246a63f88d66a34f145476551a38936468a8d2c6090c79468e29184d0a34311540738014a33f1e643f78180a33b46642c88c1111b2466e19487daa3331f743ec832b11b1465e52483390fb946560b38666a32730544cc51918b8e463e1b187e8a31b1cdc1b087e6a317181c3048006a313086c3b751878466461611a8006a30727244da8277133d4606333866507ae05bc003517f807e011c067507f893a41fc5fb517d91a6300a8bdc4a1093e001a8bcc02f1c75434e11487a90f42434a8bbc229053e0a028bac79505260a5c07f806ea0cf108c833841ea2e700a4026517181c6012281ec775207945be4ba898512f219dc1e68cdb22db1c3c4c1516b93ee269c4f789bb0fea3b1a8b4c7e91c760a6a8b3cfd90f520a04141815b00ae252a8b2c953130225bc4c2897312e225f48b1c2050fea30627ecc9f3134e1e9c7ec5161881e2f7a8afc26900522d8a8aec7ad0341456e07380db061100661508018a2b3114c1e145378a6e01228abc445087942d60e790b4a2ab0754110515381b203328a8c0e50b32133c265841aa29f07340e1514d866203843ee514b8bfe34628a4c0dd0725451e070811ca28b036c06751438c1619b28a0c26704d60b340a74c05862e1f5203fc4e7180a01fa89fc05700fd44f63529132a27714ec75451398d4e1eda89bc72b0fcd44d607c806e8eaf1d5c2fa4b3b8f421a0459d8f16a26714ec3d751318cea2c0a897ccc11ab144b6188822b122544ae035829aa25307b41ca4f179e2e1e2c56c51278aea43a43c68f0ca24b14cc3d951238932168c2735121879a41ba88fc5751805408e34a9022a23b158c23a86cca2371cc488cc5c10fd9445e405889ca22b3364274511383f205d2888c8cd0ea1443e0fd8174a21b1e7410283171acd442e4838876a2131efc3e651078f761f3a882c35f0fcd440e62c84e8a137) (ReplayFast.packedGroup 6 0x158c0618a5aa7bf0c5c3ce8246a7bb0ca43ca87db03a24514019830aa7b71e4436a8d2b1eb14f662558006a7af09d443385410d554f5616182c100114f4e2918cb8a7a3162c3ee53cf8d5214d416087b4a07717e481d85f0a79b1f0c3e089a8a79745d40b08006a7932d2c31780e309b1057e5f9815f27892f5629a8bd4a78f0c3c1888819135d4f163ed87d92787164c83253c18ade3b4497853bf9c2a2c8457253bd839e071a9dac7f527694eee09e863aa7731bac3438b870cce4cdc09686d4a76f1b644fa53b5840a3f6a9d9c13b04c94ec63ee815f0fb14ebe6fb87a10bfa2dd275fc6671d7e19a2170c2e10d754eb6004841aa75706f401053a98b161f62985c7e526161f9a9d3c1d10fb54e962e487ec9ccf1cdc3f344c5898a0cdc19c8e66898b1e5413593a3098a2d2c3ef53a38f2a011c13553a1863e0c7400a539f94ca1f7a9cec7dd0fb20cac5a54e678f2200545a58e66a7371e4439a87ed08e219b29ccc3cd18394e5e067801501f60ca49cac1b506094e4e3cc879d12fd4e463f387e903ee3612127c5451c26093a8a2c30b060a03ec8a2538f818600529c6c3db0cd54e2e37186d0a713160c2bf8014a70f12642d18bfe8a4b126c29284d4a70b011406f80e120e21e54269538383b2054a9c0d0650fb64dfe0ed826aa6fb16843f451db8dba476a9bdc7e725120a6a9bcccd30e0d4dde3c8845308aa135a9bac149209618ec22991b2a6e713f472a5371932a056c504536f8be617dc226848c99131e9c6448a9305054db62d98af50fca07f41b992e301ea141420185f6a6d716cc57a87e506da2b0c27f850526d3129c036536781ce0d029b2c1dd03b609b29b1d10b24094d8602082c71c594d7e2ba8d0a88331a4c20e84190a820022621c5730aea25846218962a5270a5c33492930ccd4d766b1874ca6b711bc251856b106a158c96cc0db25b14d66011806ca6af0dac18281f70fd9370e0818dc2964b0a8433a85fd0f422c929aac7930cd238c49a9c1fb02e54d467e684e8963714a458d534f8b12163400a534d8a222ffa9a3c57f0ad13a767bc93470dd21f5c52486f101b6039474e8231061607048a04e9d9d3a24729a5c7f513414d2636986cd03ee070a9a3ce9d0fb60c9c48e4e9d9ef2465c74e53438d9a4d0c36853458e36398436887e72687184c9a0c1f503854cfe4d987c51405465e2c2858720ca34f27bcd1970fb137b61de8f790c6e18ec70d8deca67b0b4c3d9533b82b619ec329513985a644e299cc3cd0a2a1e948f184eb99b213aa99bc46b074210f299ac6950ccd4cce034829aa66304f4732532f800601ba996c7370fd94b6607c92d8a657037408d53298db6260a993c6850ccd4c963448666a6470f6427f532180ce001a98fc6d708f21d9298ec4631f154c6e24a850d1a094c6624685f0a60f17f416989530cfe4c1a98bc5c300414c5624a849712f216f44bd53138a564752988c90b19ee1882987c16303494c3629484fea617040c1b088918b6e0082214ca3b112210a2984c2bd05254c1e3d28495057a0b54169896f126e254c0ad850f18963364327530580ae41ba981c43b07cd4c0644383f4a5ff1a94244853b21b617c416a82d3001241a4210839917854bf61e692fb8ce6207a97cc4950a1a223297bc22d25d54bd64b8822d12dd4bce223843ea5e3142c2d185d498370a7c60d52ef938626fc4e389c1137226ec2fe85750dbe4bb624a92eba10a1f2a974c9b3135a255c4d7801913114b9e14f82ab12a94b964b9897106264592971c0ff06e54b862b5856301b6033296fc00f0b3d4b764d986df13594b6e1538082a5b300ac06652d78fd24a4c3f252d592e625bc49b897125a70a9c1a48f88a5a319cc33889d8a59f26144bb8981120225d2966c73300414b2e96589e4a59317f496452cb930228244e18ff3129545b64c2916d13014b2632686750ce225aa963cdb713c215cc4fd52c5a58615ac2b180db089a167a961c4630886123a960c33f0ad6158c06d84510b3d4afe3e092bd9ee2322295dc5190212423492452b982ca0a4a782c2ad1e094ade0718344a56b0b04186812d02e94ace6258950a563040494452af86de4a9a956c36306da272418889b4a5571714954c7310fc94a9e39987e69813302432652a58a16125433883cd08fa3f345ff52a383fa1ce2950c29f0a1608a402b81091826424a94fc96d13b6367c4a8407f8452125402b850f0546424c42e886316520d3c45384b50ada01fa868d0d121254a765ba8df6a537107c210844b078d4a66663929792164a564298c82a52703fc561529193e226ec4fb895f062e1b7c947c2ab12254a36928928b921633dc13d528983f60082943c06b0a014a164c590e912714a0e8748942a5031b7436f89f50e3627da622cdb7188949fe4a590e91385006636f8018a3b719cc8ed4da98f3e36a2860c679218142563d09094a3bb19cc8ee52038fde49fa2e9c2af0ba50dde28a8376a24f126c9014ff38f46449a61fc229187d390e3568e429a1b0a8c6864e158f423fca2cdc23b1c29165e2cb80110b353c0e3d08f02a3eb1cfc8fa509d8f4642728edc5fd23b536a633e8da8a1831e9c86050958556425244fc513113d48fe3d0923ea3571b7c8d54d038f76340a67dc79919f549fe33e922a9e2f1a0478b45d38d02174a886c7f122193f963d28fe486ef)) (q (ReplayFast.packedGroup 6 0x159c01081ef03fa0d1c40783610b5a16f42b4876b1cc6047c24987d919da1aa40aa4ceda972530ca56866f02764f5ca5b8ced2a1a52eca5954b9a972285c3cf89ea99db530ca568ced2a1b26d450b8a2314421f0c36c950a99db52dca6194ad1c4e3964a598ced0c32542c46589a112ae26ac49d880b276933b650989e314221c3c676550b8c323d34465822d1016262c4ca8955276a24e2a84c005078a0f04304863300221114a82d5052a0f040c07d8566aa0b00040108427019a07d42b48795026d540e26994b581ae03320e3c00f038d11de23b849d0b8252d2a80c40f09a553fe115847aa9fb287c4d98a15144625ac4ce86dd29f70c5491f54f9a3c653de4668bdca9eb26044bc898323c625d2a69c66d025e1e5a23bc00529a61824319847708563f02a79c967135e270c7638980a9e302ac05680dd009d53be300864ea9db28244d789c313023e944a554eb9366271c4c28a0d1f22253aa74c9e9092a27daa73c9e70c0227929b8d37112c553965cd89e8a9c7128c27f54e1865a0acc13254df934e12544d254dd881e0ff427f4477a9a618cc3048477003a0014000939f29b703340088fc0a9a711dc00e800500020f1c19f8011019a4e7aa5ed4bd13c54e7e2e0856688ef08f4a69849d15324e7c00286a50786111423b54d98f32187aa6bd4c32726187aa6ac3870ed5534e9cf80050d4a1a641e244778b821c9c23b53b3859a4ecaa68c9f11422478c4e954cf859a0992a66ca17143a25b44cf8987164b08a459254cb8c1e1e5aa64c3cd13e9531e72b894ca98b286c1e689d8a98734d450986011421530636c8495180152fe8748948a97b15d4503539f847a007c00283690b824e7c304869f0c661a1c350879702f2127409b83c1060211142b3539f8b824e7c24e94b58ac6528e23787e4a73f00142e0939f06b20da411e801f003a0d1c33783c7067e0f1400880130896450c2b1856708ee103c34986a90f22124c2518301294605e408f813702aa4f5c49994b7296652e4a5a94bb8fe21fbc4df54b98f321e6c4f154b7a96e52e44a0851313c152e6285850f128d52de4f789dd0a32250aa5ace270e1a52cc67689b913c625044f08e9912ba44be30c93b51016232a676c92d19da12c46818899138a25a48978a1299db15d46218a07137e35648208ceca967286c50a89e9141a17f42ba8d18a96327bc4ee89f713ea52be2ba8d02a95b52b43d487a713e552b64c887a513314e7ea56842b273d52b62b382f50fbd52ae4c6899d133626645ee8994a953389c6a38bdb120e529c3c187bb0c32284aa53ca410f9626e4a52c575137d11de2b1849d078e0f1422583fd08ed528ea1485f0a943102c22583c0a93f1154366549d81fe03e4186549b81f200ac03a5499943a15cc4ff5497879a12541f882e911f1525600880130685524e15581868d371a6c5af520189524802a48c7910c06140c280847123f1523e22584510bf14af630092bca91b0d6c1ca548b866e1bec3ed4c018f3e3002270c8a110ba1382a44c49d20fe34942b45487a30e09aaa42c581093a3d7c3ec86e916960364071907f0ad2349426b54838ed61d940f581cb0d3a0872a40cc030962125c4f6547f802a0cb49f3530f82764c3a5b9c48916e551f639587eca8f7461c3cb54798f2609a2a3bc6030cca19b43458172a8eb15cc6815473894e019c2835471827a2b12a37c235046650faa36c0450a4947d62b691f4a8d7182c36754698c061a2c333546783f205caa32c77f0ee212c2a31c6db2219518630186891bd9517e70a86d9208550ee07e8237061a370c0e781c4997b288c65e8a0ea86b171c2e2945f02e250ec3c98239286950ee0b8829b287613f4731545f847600840b89332a8bb0c549099003a0060bbaa2dc7d90fba0cd45a554598ade4922a2bc7290fcd4c8e2909322a8ab04741ca545380160682a28c3710041513e26a8e1b0091513626b808b09a1291634b83d71489512e34b938ca89316dc3f2544780420f7c9fd54459f22252aa21c37100ca0a6a9c6c73527191a463908690a883268481589c8a87f0f8c003543d80d62d82a1dd12b26662d848129435a86a001a895c371225550e615f800d014d28ae3018a2aa86f22ec2ed543587c619b2a19c355060d50c60349024a85f111c220542d83de1daaa15c4250aa150a623a81031561509e234841aa84b1db43b281d7043928c62e3806b06e2006c6a1866327f628c4283476980fa1da2a11c7210fd5508621d9348a83f0c4c36d941d840a46a2a0dc0df02354f8e11782b527c53d1e0b88f470a0d5066197811c9e8b15b47a2541786263e2443b8907049d5056072804aa827069c0d281d30441504639887eca81f08bc15a92b8a81b00541df84d0a8171834003540996c6012ca03c00f029d50160e9821ea80711941f35401828609a29ffc17106de0a4a9fec14b236618f29fdcb5b094a141a9fcc3d90a094fde1b487eca7eb04bc09481a2a7e708cc00353f183da087a9f7c45527de0e4c1c780e105aa00540e88309060a35dc078823f0af6033a9f7c45503ae005406d915b060e07ac11e821f0dc607126d5c2d3071e0e4410a8daaa7db0d8c3f353eb94f61f9c9f4c72700414f963eb93e4a7cf010413353e584ce010446c53e382d20a5a196c32f0659416669091a301c6416252dca5b0ac94f8624e8bf714b7) (q (ReplayFast.packedGroup 6 0x3834ac89519093a563cacac3af000d563e7eb8569019a004400791d926913f567ea958f0785564e24e85630aca3f5ca5a9500aafb11dc7069591093a07f49148a371faa10cc003840f09a600fc0f781f506c21f64abe86a902a1564619f95072452008453685631cbe11d48f2958f80264d0aaa2c013269148a60fe8e7d2685383623b8e0d245255141db95472911551623b8e0d2452189c34f94db203e001c254954499e708dc679502d840a1fc438786db2059563654495690ac54786010846d203f12ac8f04c79846a31e2159c22f0566407c132558b93ae286458189f4ab131f3c2ba89e71b7227a2ac3d58513d61e8c4c355858f3a1e6c4bb5533aa6625e2ac1c9b129be26244d78957218226caa99c98512e225bc4c1897712a654cc4c055818a0e13fc2979026aaff09b4a5a8568a9b711141cd83c0a453536c706847706c2189c53692289fb326447ec895eaae328345048a0b132a55044b15229aae229dc914557d807e00f419e81df002955ee01d8034aaf308bc8fd8296802f005c48a557793621b6c4d954db9c1a189c23b94db076e1274a4487970062001aa6dd5711c1a18cc3138477068e536c2d085c10fc616b42de87d91a4a109c22595592a6a19b434c86a10d3e29b43cb8569044e00c405894b51c8a036406a880f048209b414e82cf2a42310c43694df1342269c4c489a3135e255cabac3771275310e4f389dd131e272c4f289412a3627a2436d4bb10da26dc4e289c3138e477c4df486d8f360c4c177886b10da21bc42f8cc1122252ac5ca9167188552be28594aeaae726ec4db89c323c6271aab8c01d1a4a541aab7c22b06220bbaab6c985130225d44be898323be25daa6dc47729b629b42b2856301f63494a9ec01f06e5536e70686330c4e11dc1b89229095212acab494db0acd48a63cb85650ac600c4ab44e0d9c1a48a423b948901960bfca9e556b893a1e5aa9ec49d2a7955a61cd8006a4531f649145567a87e140aab2c22f04d1558eab18006aabb4e4caae55638046444a40fc3cd103d55860118006aabf0abc572555d942e1e844c3555b807e001aaacc3fd2a1d55560348006aa5b26cc92b8984aa1f0e641f3545d805601ba914ce0d093a11dca4480fb2a1e16842e087e30b5a16f4213844b004203eca5a9535068e19bc0f7836f06c21daca2e8399075e0ecc1cf866d245214e4a9094fd297752ec4e387f3141953f671394c329fa555c3cc86192aaa23044dd89b7138a54b44e1555793a6265c5098a1113e2546c4a455559c4e530c3cc861911822a1c56e890d2a4a481456589a7135e478c4d154fd9c4e287c4d98a15138e485c3cc9510a8bb02c4337800700621e5c2698c770bf6142420785390f5a1a546ff945d29fa26d450b8a211392261c4b69555144553f6aa894bb29f955464c287f112e55176a9a955129fa3524a2e89b5142e28844e4896d2aab276c3d086d917f15176713945d135a255c4d09553862e4252aa8c98512fe25d44a9897d12e616a449b545d9c4e5172225c40d0896122aa87ce0d291203eca5a849d0ac611141cd950eaa9f125466d554d93ae28649a689f4a1b31a5486c554b8a2e27baaa4ca6d0ad2551e0658006aa8b15a4aa1c2ff0f2d55060ad8a549c1b3834a9fc33f08ee29b42b480cb05fe54f6003839f0f2d54b656e91e29c1b11dc706833f2a0e0cfc01095278b8229b42b14e0d867e11dc53685692a4e006c706869318ee454c3ef5527867e11dc53685690ac6549ca96552f892a32caa5ac025296954b6a9a94b900363834209840f14da0d1c337836f06c216b42de86930d5254bca96953b944627243fa8a0eaa5b006c713953718ee54b4a5694c3293631dc3d98797019a52d414e822701aa029ca9d5537a9d254dc3f889b8aa771e3c7a688652a73265c4f89093129154dea7484950fe226eaa9ace59136a1f0c510552fa97254bc4da8a2113d62874511899f12da27e4a99c22d2a631254860552fa986389c63b952b2a5b0e7c003552ba95a1e5c11392ef125654a630c8f4d150e537c4869204aa4f006c3528e0caa47548c50b55259c4e1f32a91ca211fce288aa88ca39240938361e283c900063832a81c40d08960f22676c01100260d0254dc3fd07320f1223bd50308ee33b4a8c8a9aaa0b270418b897eaa0711dc6769519004207bc0fa81fd084e127400283470cde54443048633077a1b3c09b95031a4a089c11982392912158c28495050162036406a85a10fbe13d473186990d4214e43d685230a660e5ca9092e51f2e52eca8e552193b6288450e89f914462544a8d899e9f2f3964972879d2a3a3e5c6b39521136225a44e28acb1d35548638786db28ba547e4d0910d12ad359e72c898b1312266c4aa8313040a1c3c36d8d669f2f26bca768f9708f5547650d896b13b226744a790df13ed546e02b933889eb13d41f35519820603ec5fb5517840a27027d8c61f0c3a1e647d85503893a0004a819488aa2b1e8430f55139c4e3ec450b5511aa22184ca595511803633b424e80050002522406694b50022543ea8083c299db11dc54e8cecaa1b08f40fc81bb026d54261b680209f63288436c8a2299db00140008ced0f22189c1e3833f00223ec42b14ced88ee542434f8ceca96707f40fa86ce99db11dca84840d07fa00141e3833f2a0e0044a828013004207f43668001019a) (ReplayFast.packedGroup 6 0x3492af0d5e12912134c2e194b4abf3184c9d586ce836f184c0db86d2807b00f40034a4f8a061e5c0348a4eabe3158caf88568abef27e450e8bff13b557d61a4899ea5eb352497a55f38526001c0b58020abe303f4a5a4d8d815e38046c680aaabdf265c4cd8e6f195557b64d689b10bfe187aaf5cfd7078611442b155e98b022f0aaf3c2130ed557962bb8bc2abc3158cac9801d1a495776a2b8020aa870d244e04dcdaa721f3c6858aca99df26d450789c9130e3e944a84a37a5aa25f223bcc63136d0bc6164826685130a241788a370952563c1cf839b09525784aa142f1851211dc22895e305e2189c31986a11f821274677938885e30bc423b845105123fd41e1840d06d60db46e6802085e311dc228828905e2189c3198fc1093a576a2ddc5bb27a533be1b5835904465772178c47708a2578c144856d0cde0f1c1e1849d0aee133c2c093890d521a4ca898cef2aba0da41ac82f1299a1094a5d95e50f9657143dd8c0513895796a61890b121a33dc46f86191426285450887bb1c8d33be1189501027e21fa178c36b06b2088c17895d919de1e5aaecc2312bb10bc617887970c2a06d454e81df0b820bd42b555e38d321a941e154e583ea07bc0ef4d85a9ca27da51bc39f073612a436994b3146e0c042b581031b0957861b58a76aa87550c2b555df83721b4aaeec2f10f2d563e081958eabb7298c3cb4f3d9e7a27c2aecc23d02a1575e3c986132b5137362e087311b99575602b8ce6a9c716f4a71550184625402ae9c0ff004157464cd86db13394586387910c85e30bf417881de9bb313248b042898512376431394b30c6611dc22895c92b221a8434f8fc1001a12742c184cf09921e5c58b91852ba20d8cace55d186e64b8c07a80a721c5573e4d589891366255c4d0893b0542459cae6cbd12769572e9728986ab93155c3f186ccab6709941368235009556766708b8d004156462549590a30b1e5c7209184ab23000c21d9590a94715f400a42899bb20a241db83b10732001400194a3020611dc2aa85a10c66189c228856d0cde16f42d687e30b821e5c40784270042112c120866d06c250b456d94ad2a6a167c07280e704da0b3c62194b72a4252ec3cd8833092a300c4498899112e2104445890b09ca562c3e586db298920ce4e689ef13ea27cc8ef89f6851311dcad984c9099e160c6ec83bd0aee528c08185550c4e16f42e086a10f66003441987970512040c470959caaef571cabb87caab2b27ac24a89f8a94711dca51800309525652ae3cc9d2b8b26146538982ab870394073826aab830ad4ab254a388ee56cc2c18dd9093a189cac7879719c215aca518d24ab7f329c4d855bd934e015c49d55bba9ea2612adcca2113b627e450e91e3144556de02b8c88ab6b07f43f255b39bb218cc313847708a23f02ad8c3890bed538611794e0ab4f04dc00355a5845e09aaaacc9e913c21fd44dc51e1845a43026ecd1e108ee37642ab9229020629da6ecc47723c23764aac83af099e1034209840f08a23fd4ad3836306c25692ad3c49d2b4e1aa43f281fd06e64b8c3d980f501f6029c16c856b1c821b14ad7ce19000d56b61889162ab570c541898972ab5300d400355a786e20dbcad2ca571b9a0082ad1c7bf2afb17f467d5559867e2f0c00184a92b2154e64d68b951381376622883c91fae0f0c24e85830ad6000c6ec542d83fa50b28f0c47723c216049c484c9099e160c2bb849d08a215b4abe81030fc616f42e09559084e112ca9c8020ab431fbc67d55398f6656641a381f503de0dbc1b0876b023e54e40018005075e0e7c3cb866d04820b343555539aa260a74a9a866f0786104c35486932b3a185462a812b00ea077c053830f22c652ec3e8959f12161de43cc885f2a71458e4da8a0f133e272450e8a2322c625b2acfd5132a6a52ec3e58fd5121621dc67b8619135a265c4e08a1524a62592acec7972b3a3864016959aab3b001c03a82332b37029c16c55998bf619b4a61557da3c2127423b957d000656561cd9590aafb478424e958f08ee160c22883c32afa565434987e508de15ac63b80cc9fab544c7ea559798aa5642acad58f00415646706856aab1f007407d8d250ad555f623b91e10b06127400f801b1a4a15ac066869318ed478623b8451067e2f0c8f28003095238348f0856b0952001400185c1101e54fe3ed952ba0ca33528f0c47708a20f24209840f23ca2f0ca818a9b067e4782a85c22d1e994786a9a94b90006383425483470cde15ac08187e30b7a17042d684270042203c2cf866d03de0d84a56807501ca0384a61876b014e544c35491e1136a285c51189eb13f21254a8551e1a97654aa7eacbdb120e1f2ca914e0d81b6376607d80cc88ef11dc7068dd923c2189ca598fd5076e5464ac895449fab478434f953f1bb23834a6d8fd4aa0346dc13551e1aa0254646ec953f2afa478470684772b2a563aac8d1e1000d563e7eb8fd4aafb0dac6ec55459512001aa9fc4771c1a37645449201000d5406a9f8dd89fab50a436686d10f220c042b44dd9aa0254647068fd50c4e52cc23b83b72a8a52cc6ec8006aa0338347ea8627296611dca8081032a8b397c01055019c1a3f54313847724021a7ca804dd9895637640105501a9b655141e04fd5aafa11dc70695912a321274ac9958f0006008483f8475296a54047ea558f88ee)))) (q (q (ReplayFast.packedGroup 6 0x1a64859866f0c8a3ec42b685572c3245ac7f2945d93b228344fb89850a2254728b5cec5141227cc4c08ee70a223ef27f2d4ad22d63274485890d121e228c4688cc1117655c4a5593f31fca3c3c4a153f393ae55044ad516b92ea25e449b896f2a36260a7d8c49d09a657c496691189f2f2fac164832d099a09b2060ca9b093a189c3cb869f0d421a643198289216619bca9d8fb1067a03042b68dd90b06133c9c496771f0a3e5c4d189b5135626bc4d98971134e26841e6847d0a221e743d2831707e2221c442890715ba59c4b37960d036e1c3472e4f979f2e261c58b95ac9f2f59dca9d8f97143625ac4e389f72c0a1e94485885f10562c5c4ce4f97a7e659dc19e953b162e572c64e890b121e244442f88bb10163e5cb0d94f29f2f1e74006916b048200c4016856b0b42170c2e088e10042029c0d98f971acd45ae3ce800d000204cc0db81df1ace088c00d81f100ea047c3f680a70b423e5eacf8f9722d6257a7cbcc611a1a24fa7c2c5570fda57ec39986c90446077a060ca9b093a189c34c86a10f2e0a24859953b1f62089c34f866f1f0a142429c85230f5a2eec3f487e72cfe15a47cf85a10b8202c4060945d2512001c14c81332b96547436995211f2e1e74acfd59f134626bcb41c9a712762624a8d89b0ab3f567cb0dc9c306922662acfcd67069226dc4dd893d2a3627127c2c227093a59dc2698f851346255c4da89ab135e26cc4b889a713420f3423e8511062e1e74b0d4f85804e3e144c38007047256b27c2c027044e56ac7c28a1b12d6271c4fb8007130a0aac3d282390f3a09244ce884f149a20aa7c2d5ab004e54ec1138f8512ce270c0038981055608e43ce824913322f9c43b909897771fa43f38bbb22313e16ad580271f0a1e7458592e49f0b4fcca9d8227162e572c7c2895f13763a6c4c84f859f0a256c4ac83cd08fa1444973959e9f0b3e144db898b079a11f428882a12b3d3e1674d82ab131a09241e6847d0a223e12b0dc2ab2b3f3e1412453f3aa7628245068b172d0d3ec670c93f295370a24859866f2c362f0c1e383c5067e2a6c0088013081e1a9435494e31f622fac3f487e7292a170c85e838f07260b5408e4fb1a1663ec4acf95a3ab4626b44d589af134a5a544d355a3aa7652e4b4189e313d62794ad189e8ad075a0ca9d968f142e28744fc96958bfa5a4e24a9694ad1f1efcb3c890b112e2e044f889f32afa27dab41d53b2d262832acfcfb119da0044b3f80132d1e42cca9d801329721e5c24984ab2d06053c09381250da654d4a618fd5119e40bca5695712b3e285c4fc89eb2d2b142c68c4fb1a97242ccb2f8fb12d2a278c4f589e513d25a5e4ae89b912ee1b7c8965695aa76583cb4296930aea285c591c96d1392261c2fe8b231bed5a4e5078a0712c625f44df9691855606027d8cced002259fc0098fb12d1f1e44af8826b025645027d8d0b32cbe54ec00994b90f2e12acb41814f024e1b4ca9a94c32d16278c4f589e113723ec41898a392b115a2ea6195132a76583cb42968b0aea25b44e48a212a4608143878bdb2d1b23943a7568b941e281c4b189bf155a0c4c8d5c2052355586e14486270c661a6434f8fc117be536c008967f0f2e1fa43f385c30b825884b0d8738ac73552c4d189b5135626bc4d289b32c72269aa9dd4bb2a75552e76989cd2a962772b44d60f13c95876b0e89f8ab5b56b44e45687941e258c4df89952b563a6ab42ca230aea2832b07d60f14395a0e00980112d0233b41648beb0fce09a45b18097217a0e52b40c26b04ca0b3c025567f8f2a15a47cf8ce0acfb056c152882b10c22e2c0c4567b87d21412415c15b105559e63e795ab135625c453989a0acef538c6bd847307d159d650e89f91446283c65f89daace756acb198970ace354d4b3695b8acdf1f3c3c187bf134626bc40089a6acdb1f3c3e58acb0db626cc5ca89c6acd70a4c044829aacd328844fa8a0b223e279ab33c47107d1599636d874eacc700ac0035329a6522612b30c2e911d9597e4da89ab0aea2692b2ec10101f2159ab2cc5af2cb2159ab2dd4830d9d596607885f4a23b10e488e420d841a077aad3d3ab2b4d595e11782b504c9595606c8ce0ab4f1b3c94495a6aca726e44e489bf223e26eab28d2890531532650c89d71dd653241f8564f8aca15a42e08d24ac9b282440089d0ac9725d44be8cbf130159264f98c4b1295591e8608934ac8b0084b138006ac871fb4afd8566ac8327644a7899d298a3452b1fc94112ba3bc44dc563d93c22e6c4f7563b92be27dc8ff89baac7311f41e6911f16560fc2b1bc9a72c3a3272b1ac97912ee447c4be5633862e26826e4c0d91b9158c6177962f8692247ab16c9a7132226ecb15c3491fb158a64c68bff1331589e3ca816b053558964f289dd13c24d344e556239416295450456218f2a3994536561f94fa3ca28a4c0e3229158764f7857513b9586ea6d9619ac1a0082b0bc38f07260b446bb51199a4a57ec88c5615938e0d244ce5611ac22263aa8bd51712c9584e3099560ac230d244dc560f8aea2822b06c6cd03ee1b4ab05c7331cf958264fc8b9b13d504e609c8136ac0f1f543e787bf25b958164d98c9d130906ce39981b30d9d031e0638006857f0afc01056038c3228e490942bf82ca0a4c14d82bf28b958063f695fb0ac557fe107838eabfb12547a655fb88de) (q (ReplayFast.packedGroup 6 0xcfcb4c958aad2b08a44ce8e1512a9562e24e93d9078a1aa435283c700265a54045828902aa12ac3ca87912d52001a9ecc49d0956030434f94db2d321274b4a82892b164f62b55c2292181562e34c86330f2a1e44b544b2baa96562c5959668aceb59d4101c2032b715a8ea73860114365a8c50e56a98fd21f9c2e096a19cca1ce2b4fc22925795a563438693078955361148cb2a96352c44fc523bad0a27a2890c3171b71362eb1489909af3287c4e291ff12d123ce0e0830c811703041448231011623cc22884cf271246dc6c5950091e7022c24e80c1046235e4479840f099a1eb47eb82690f2e407c095800691e70304045849d0462134c01f96950182022c24e8d792c860a2426991212bd63f5c479504784621e5a479c5a1093a3e7c269803f239608c4b3b85c10f2e5a7c003923b046219bc8a1813502565774182805b2a42544c187953b2aae1e6482388c1150e2104486952511e61e14aa68928aaaf555c50a5121807e011c8905695a996001ab21c2892165448611883b9236e00549ca80069af308c454d455f905a232a045c08b17861a7c5ef408ba242103c1e28687018208c414496952242103c1e286271af2407c1e080110c665aa42a186a10f5a5a04b5082690f2e022c5368b972c86157c09b56a9a242103c1e2863301820a24b4a901f04621eb429f8b62a24303041449695203e48ec3379121078e0f1400886a50d521a4c859800722865aa4187831b2d4f530ca8994b92a763f5430c8a8717b6243447296a712da28745118a2113921c3c6ac56a984620c140939680ad4f23cc3ea968d925215d44f34fd5aa76530ca8994b91422285c50a89651382284ca5e87bb0e1e08147ea968ca6a3390c51c88f28b5f03242d78566a24303041449695203e08c433786270c661a6434386a10d3e3f0400896812166016c91d953b046259dc3cb954b09265a845369643026e055c2af8b9726a2014c3ba96a7143a27e489089daad4f1dd4aa5879b2962279489089caac870bec0dd9643273e4c5a2afc179025a3994186855f0fd94d46aa596a7172e40bc029815726a15a9eb538a1d0f4a27e2b53d4b10f4a5a9650d89e514325a8eb078d02a6a3552cb518a1d144627e44ed9351141d5a8eaa594b12d4627944f089e913964d4623e83cd26a15a8e25b889311322b74420888b09d25314b1185751a065322b50d01f2d315a7e5cb82b92cba57cab4ec98f0f36267ab4dcc991b715a668a18006ad2b08c4222833f236e18cc1828bc12a02032c51281b52ad15a464b189bf1d362652b47d65d00dd5a1e4d78a1b14225a1c4c05683a1263c0c42e560b8f321862b01c315196955f66768264a9f753ec4ce551d82b6306c4ac54fb92aa3b1c4c553479932329a966c8d505d20fe2946c7750ee21e744ba8985130225f44c18bdd119a1932920c9d913ee26144a785152a393e5e4a98c6512dd2c8e24e95f12912349400e94b4961727144cd8a191d3625a254dc6270f2d211e84e83151f7d0306144884701821a1c3498fd707860f140088451093a59fc3cb86590fcd211e69387d90fb611445e18a6b03b2189c7e040c1851242cc3378a9b01824904585840f07fa1aa442394e30f663aac14e82c9057a1fa43f3955d0b42170c2e08b230ada3e5c50b8a0f143a25b44fc8987133e4a344a84f979f2e3ec697489709f2f3e5c50d8a1113023ec40c04f97a95a3e5c7d88a1512d628344fb8985133a253c946c5fd02b6144c6d98f0309c13ec63f78a0712c625f44ca86df29f53e5e7cb8f8713093e5e707890b19ee214c4688e23259a535c509954112c92c8e3f485c10b863ec43f34b0b893a3f5c1e195eb00224d1c2e185c11c8a00849538c76908f03041448a9b24823e5caae866f0d52211c4da8a1716462872423c6a905122a6c06092411f2e0cf424e90b3108e15b49c48b0b2afa26b44d589af13664b744b8928d134155f619e955d2a761efcb3c890b19ee214cafd957d142a25ac4e38df7130957ee5088967138637dc4c0557d8f7e19bcabe95fb2a26535c5098965138245844bf55fbac1606dc111815103be2c5c3cb8f858d8e1f9a585c5571f0a1fb40a895fb0d8a04a43cb48478d52103c9208f97093a42ccaf084d32be22c2c4d68957135e26cc4b889a104f60c5c1558846961754ec5858a1b1422259c4e1969113012c2eaae8b0b142a25ac4e38985203340646fb4b0baaba54ec3378b0b2b9659c42fe86df2c052c2eb41802716155a1e14e8180ad071e5c36287e6a4831fa47f2c7e70b8617043fe4f97893a3e5c7eb83c30d5600442288ced059a59fcaf882669f2f42cca9d893307fa103ca7186a9093a19bc7f28f970ada133ca2e94ad2d06286c50889671386266436f879924815a0eabe8a1512d6271c4ce879910563f145ca557d8f7e55f4b38c9651382413c4cb545d845e0ae4ab28797025637fa7f2c66f135a255c4d789b325ba26842fe87990c322f6c4728c7b1ab13e5e207849d2bc2134c5ddce412ab5030654d849d051242cc31386330d321a8434f83bf0f2e030475587e90fce16842e185bd0b823e5c5dd86451f62155cb0c95211bb23f94a2e87ef1412546e3f789d113de26544a3951b141537664d189af2d0626ca5ddcdd90f5a2eecb3f8dc90ad13f9631983bf1f2e0a243f3870d0fd217042de85c30b423aac313869f0d42) (ReplayFast.packedGroup 6 0x19bc355802103620c2418793a111c2532416b80a8a993544ca6195212aae33e43ea54bf9a8e25dc530c79f12fd0726045855905120edc9c480c10392298407654a99346256c4ea898d105626da965c1f703e619b26c2c5c10b86399c0104a9f86522a7a51cca39242d112e824890a841722ec63041c9847a06d4186408b8116000c254839b073e082c0e4856288270334a5a9153001e4502181d6a3130d082e3ef85691f3e1e5c17c91528393553c045839b073e04d4254800500060a24337820b2166593c2e085c30b7a57c472291530042003c06a81c90606112c2078413075e1aa4349814f10da08946c295a52972530ca898fd50c32232c5aa95352b46597cb4595fb12ba25dc89689b89b0b52e4a6195131faa18645ed88e511922d34a9d9535293605dca5680a7296e07fc38696531b0a09ac11396192a5235644b64d85a96e52e4a6195131faa18644648b4d2a7654d4ae592f5297e5822436c393217a1f9a225d64f1c8a00442de85c30b8242cca9a85a10cde0f24af085090a721eb471d87e71cce5524944967529760a64a7e43038b82170c254964f0006391406a801122a602c4859844b073657c42de95350b420e7c002866f0c660ec41db86870d422a6caa582272cea0c0c66f886d297635a633786872b0e58e4aa596750d420034a9a956d062a361416180a500a61f9c3868c311216225c45188d12cd2594c96589d913ee35a450d52cb8db6443448b4c31aa6a56246188a0a9b0b552cb3a95872c7255b418a8b2b1862242c4868911112e3304405963d2ca63614b1f90e91cad30c6a9a966d1b7248ea436c2bd2a910c0e113866f04820c0cabf94bb053a0b3c6218dd90f3621b4acf961486070b24196957e8417553c045839b073e04d425482890cde15a47cf80c32c86082ca9d87e70b8216f438692890042569cb358e6703e2544caae94c329ae5ad4b0b86a905a6248c187954b24c259d4a5682bf0c3223044648a8715ba2d344869669186258742ba964c857f281c3f78a148417590c045839b095215a40618f9f2a9e16841cf8135051219bcb5288e10b8216f4010820b06064b2c35486952a9659d4a6494a9046e0afaa64d0472ad952a6a56954b2cea52a444388e5295608a4a6889290f765322a68d54b2cea52a446794c32972544cb0c94a7121633dc44b861929a259a2965c3032972544c001866f2d6e103c20983ad0d260054a618fd52d4e06c430c830f060a23245ed9039046257645a688e52936013ca6681df014e4b2c10094b715421d3c3879668ad6f399c35556a393b627ac4b68a17141e174c4a854bfa972529c4858cf7112e1874b29963d297e278a181c633076a2a6c00a82f90606077c0f887e6ac035a8c842420b8b420e7c1cc866f076e0ebc1d9951319fe1e5c00a823105f20c0cb00820b2aba1a540ef94c3033e1ecc28485392cea555c30c88c111962f6c56e8b5511ca56eca55926f2ae755cc4e256a5ac86022c1cd84a90ad2030c7cf954f0b420e7c09a82890cde17042de87e7004259ac733870d03e2569ca6194d72d6a1aa449196172a960c3cb3a8833092a5a9466d83cd13a64d444eb56b5ab4e00140a886ab075a0832a6bc3af07663aac35593a11aee535ab59c9950aea263ab54c9e913ee267461f894eacd708c418d82c92bdd586650f94e91e9e2852b00c1b10d561e5c17c95d903be07c40f6866cabdf0c140f5838eab4f18cc1da820da742083400a554f85123f92aa4cdc91c89488e8a49222aa8b1434287893eaa8715d45ca54d7841e0e4aa29cc4b128d302e4c78c0b12814e56aa189aca23b0f34286954e9e3f260c4e28a0b1e0a2532721c31718b9338e5ed8e42878b46dc182420d8362083219fc49517fd06ee23384750ed504d62548f9f223a5862045c2890fd2030409a87d9067e0b6c04582890b42338c78f901f0ad23e7c06190b30b8216f43f39289000e08f4a658021153606ec53d83052a761e5c9d0812b078a103c35483b90f66191416a94cd15421fbc4be8963132a282400c8a069543261450689f713d248ec4ce9083129d0f169ca83c494b708a47a64135867e0a2452d96010fb2030409a833f14b63c7c2b482fb05f2030c7cf901f0b420c3c16d808b05122a84a6585c10b7a008453d8a9b0f2e04ac098945329ae0f1c1e28013081e1aa41a286450f66533416a87bb13064e3c4f354d7a72a103c35484d322e259aca6687bb1306286450989691336006450f5453a98629eca89955d061e19bca6b83c7078a004c20786a9068a1914a2987e6a9af530ca89955d061e19bc9ca840f0d520ee4269801522e20754b3581ff28a75334a56870d2a4a242c67b88d10c32535caf78c6512c94e561e186ab00260d14755820f05a6514a9c7c99b13ea30fc4a6413594b60cfc0608289026a56349c7823d272904d6550823d060a04d43cb4aa19e3e552252dc33f018255146718a890ac6159452d8aa10192076421c80070c26569a671c28901825aa4aa4828901825aa419f8ce32d5f29843cb554581820a246c396af2a895ac618186d2ad5f0a240608d872a9215845308306ad5b1c6c3f356a9a28615844794ce38f2615846714d87847a361a479c23d11e5535e50e94d71421579e39495e6a71f158c2b28445271d5a661508057244d562e23884750cd94f660da8136867f030424e84ab27b2))) (q (ReplayFast.packedGroup 6 0x5bd653387dcade707640ea81a0ada7128c9e542c5858a0cc42c28a6b028a0854b6994e104ca08cc0bd81f9071d56ce16283310b0229ac2c381452b65465e8cb8f78a7c334ac9f056f1a6ca4e229e5c4a909564f2ab77c1c1026d5bb606e80df04cd35f66be9186add724ec49e8b9512a13e2e3b58f8b0da14f6611e93d8ad7f08f418547618ec25afc46c56e98c3e2c846414f2782063c9ab73c1f5060d5b9611588aaadc7022c22b56e184564392b6fc893189930f62b18c3d0acd5b764328286836306c41824e97845a3a5ab6dc58117e6483c3ec88d91a3a0364b6cd48921a95b5e37d83330fc15b569d0835707255b4e162814503415b4662a823f0f2d5b3e3bc82eead9b127426856cb934e08ac4bc56c9935608ac4be5239847248e2b63c323028a08c41325421800a1844a1056c5935632744be56c3935e2e544e156c193462e544db56bf81be17d2b5ed0650fb95aee309823d0ded51fe11f947ea7c34e249f0559fa0ca1f7a6f7c6111bdd14c624e85312b3d48f60e6923cad732f6c90b56b781aa046ab5ac96518ca265aad2c8db120e342cad28ab6a7fb004c9fe56a7807e4352b52ca1f14163bac3a656a38ad6036c839541d86265072ab1c22f0c7a09a430386092ac540d63189034ad2701041364a27893a289a202c507080a1402ad3c49d2b4d5a2e5368cbb000d569e02395a6aceb0c5411582ecacd308bc2518cdf0c0e1824314956328f15986317808aaca70c740e88304ac9f236c35c5433846e50cab0cd61913b5592e3dd8ce6ac8736bc539561f8756001ab0cc9cb0aea2742b0bc5c1152d58264ed83cd13f1580639387eaabdb0ca453551f1847e47c2ad3d38909ad54c611880cb2a622a22ad2c56d084a158aa3fc0cb151203b4183856b2712528c07384470b3d14de24e938909ae14dc26844158bea10542f942c7858e51faa51c5792945568e8ea85068e3b10e438e86ccab3f15dc268557f81da4e2296fc01325bd54c62b58447236e54ae5e0830b03ea07125c8c2a10452056c5c854d783b20d12a1cd66107f142062548021019215aa7f2c0f326dd2cae4af89f313ea26440ad94ee8aab278423e89ca881f27844b18a0b2a6226521e4d1b704625a021e2c95d02b6263a144d4ef0caa0f344eb408b81160a243f441c9828a09a2060d501046207341e240a98bfa2002045c08b08a203040e485bd015107263438693079102a604584510182072405485590aaa15b4144866f216617042e187e7165647941e483c7081e1aa4001800500423f943998a6b174e2b6c3ed94c30f2e1ecc54f9559061e54ac113829d0586535caa790810fea24f465a8972965717042e18289011602a43f392890e1a42cc22880c1039215642aa85a10cde189c31986a10d3e2a6c7e0954b044e000c00280210e663f945358587174e2b6c3ed8a9f11c25564027830f2a562cacaa4943900a655fc3fa89bb136e13ac4e1557f93de274450484eb8f4a13aaa1cc299053a1eb4a1c954f0fea26ec4db893d138612548fe554f93de25f465a8946aa93282c3fa89c496572cac4fb4fe58b3e54ec00780e101ce21b20e4c6990d4a0f22060c2891b0a022c2bb85812712160c26480a90ab2114414487b31fca54ec0e48eab05a639ac35583af018229849d081cb072554a60e786d2815316f405454fd952620aaa68ca230f3228527eac96b144626cc4c2894f055e3e1a530d3a1061102a6aa7808b0aaa1684228856d051219bc85985c10b8602a453585870b022e9c4708adb0fb61f9c1878329039e1c3494480c114a6000c002839f1b0a013c3cb952b044e3f541e494c3081e1aa43d98eaf053a52dca6b908129a253246a38a60a9af27d44fb89f112be27cc4bc86d912255346a6190812992300c24a8893113222745438b552bda57eca6887a50f8622aaa68cd19142553264ae89e713c626e4a2f8976a10327a450a969314193f5633786a10d3e552c6618fd50eea1ddc84096250f4645bc4c050818eea1dc4aa58b2b114a228c4458a91116e592cab9964d0f4641d44e54fd58d3e552c33786a119862cac6b490810f4a3f5402982990f5a50e4a6489d1136e272c4ba908f127d53263d28c87119e235459488bb18c258f2840cec5141227948be8c62998727dc4ee89ef139a257c4dd8c6308fa081466188b89fab552c5958d691faa272c27589e49fab587c60144eb990e0f342754d6993ae282c50c909113cd2d164d189ab134a42444d74b2b943e286ca7494c5210102a62e185c1051242ccaa7808b0ab2155c228856d0cde02a42cf800f01ca03840738b2b23ca0f24a5c86a90d260084436960d1faa530ca89861911922a1c5a6890d168a568ca9a8e2d2cda0b3c4f589f9296e300a5a2d4b91faa544ca618619150e24341838231046e5a9ca6695c5062e342c4e24b2b8116114414490b30152167c07380e101ca003c2e185c12a9e155c2aa85a10ada19bc31386330d0e1a8434f8a9b1f8221b41138003000a0084b068b451656337c6b44b2baa6a552cb3a8227295a090413682cf18861e6c419966d16561254b004b45a2b607dc3f340a985123614aa781c901164e2426785830992170c2e08289216615642ab855508a215b405480c1000600141cf83af0f2e1aac5a2824105821eca054c0ed0f26577c05483af14c502a6076823f046e38cc118955d0b42) (q (ReplayFast.packedGroup 6 0x33407d8b96af7308acbd9c31118b95ad62948924aaeb000c0364a478a52128c523928189fe475496c442b803a00442bc842b187936f635386990d4a19bc3f497152c2e1f9438687290eaa022caba8dbd093a2fdc2b6802106e20d8c07d94ad0ad61094b8896b5134e27e49408b2aae2326bc5088a09143228744e187990dba2adc3f98ab524095ad6a6195352e765c44b9e890b1b9a1e644d692812d695cf642f88d12f655cee4da89db12da2724ba0899eae23530cb8888cf2502236c4d88ab713595c46b2688012e1b1fcc4db5281919e235c46d88652f1a2adcb864dbdaaea1f943f496172e2a1a9c34c86a50cde212cb88954b0e1a4a04b0e8dbca5034a04a56954b2972530ca9a97b90f1a5eac4d889a5136a268c4d6965f0dba2232abac7e50eaa022cb9e87e52c2e5c543f4884b2e221a64a5c875b0e521c34a6195350d4e1a9433794ad2e760dcc2b680f50bee142429f8dbd25025ee43c697ab12ae268c4c4957513415eaea5c822d133e265c4c68e6f103d4a06a5694b9298654d44d78a192f5628726ded4ad0e1a27e44ee89f116564a046de88ceaf7352b4bdbd7b5092a5ec4a6f57b591ee1e3c54888652f672004a5457b19372272c4c7974112b95ebe24e85811a455e8e3f297a30fd15eb637e85850fb15cf63f2875b2e795eae50889e513e6266436e822d2bf95beebb696faaf530f3495e57a7845a5e967b8933aaf474d6c95152d98ac64b642b557a1862631246b187d0af3f08ac3d192bcaf3b08ac3d18ec7277b202c3c753a78d8204da09cc16102724ef49d3549f86923e42705cab311c5156e3c8855b293e382a976c57525d9400e11687bf062648141a49002af371bfc0a0863caecb286ca748a1f2eca2612bccc9b312ae31244d0579792ce25a4300895d12be25a44a984952dc95e564dc83d112e55e4e237843eaf23286cbc7c9c7133a20ac4b5578d943227144cd882b12d15e2e008843eaf1327d4849894caf0f282c084894cab830524ae05785800a181c66a57838af61f94bb69783095630cc3f491532f0a4a8abc1c7e50af65e0abc2c46f0acd5e0e2b1846f25461fa2bc0ca0d138e2614782894eaeff27cc38789f6ae1726ac4d08989134e5c2c49d553d803a54f2bbec01d000610d4066856aaef71c3c8e04d3b83b234eabbcc7d914921afc2b380d90fb95dde1a49092aeeb26544c7896f249224e2bb9c97f0bfa2602bb8c9c706222612bb7cacb161555de38786db221a26827a2c22b120e21a4abb8f4508f5587e239846f2c3d5db600e801b0e715dae0ee826aaed341cc35f857d2ed1031e2b581b7018d37563988dd4aed302f42b357658c025b929adc47326b556fea9a95b92ec255da6dcc56d24765a24b4685630db65d92170c8db120e11bc00e95350e1a5984bb4976b092629b4adf923b2cbe5a24b468db90c02440436d82e0ab7f1f2c36b863d028656fabb5c56b0ac6036c6708796aed31e443c986290ad6158ca5a856d0f9e0c3c13595beaecf18143cb8b172843480496f9420839b1274a1086ed1e4a073452956a38dae41cc35f87cb017a15b42b3542188764804b519420aecb109472357638f2618a41325761a4765864b0e968923c65a32bafc143000d391e3008e46ab8f160c9c490731e4a073436755bfab8e56fcb02575d99324872badc5fd11555d4eba987e8aeb31fa4babc1fd28a15d5621c8e0aaea707f4251840515864d6c0105751935a0c4c4e041978042017c1178196ae9f297c0e78340815b03d407f80acae9b54e4ba5c7cb0f9e4b7436f8313138d5d2650d8a11135e5a2436f87bf0f955caea74972b1339527e219949eab27564cb985747936a27ac4fc899f092a08b445557458022115461e57438e520d843f55741879a5c164158a932675596e1b6800728ff12aca3f471d8c0a1c7238ac6050e361b8438a97050d9e57e4b2d82192bce070ab9fc9e52c1e5b0ab9ec57703ce43542fa80f129695cee3ad87290bea5ce607a8372ae6f26941e28e7f131d5cd6b0b8020ae6727941e28c0aaceb1efcb3a4bf797ee435407d94b4ae632fdca5a90d4ae5f1814a5986cf229e18f28f6d1ed12154f8621c93e0a71707d49c58557241d475e116831523ad5cb618987bf120e21a490282ed0dae3e32b72c7c32dc95cae11688bcae530da49f55721ae42274aabfc5592afd5c9e96f953084f3194c13c88aaad1b5a3451057259392283c4cf89f92e162542b91cdf712b95c8650889e3067e27c2b8fc9cb139a25d424a96e4ae3b27944ee80a913955c6e00e801f0e4e0dcc3f557198fca5c5e3aa87d8ae2b128c2de96fd2c2e1fa4394840500415c46b0b9710ae270dbc3f357118fca1fa43949450ae1f270490289ac880b16f407f80fb080a15aa9afd5351b9a597ca5e968d0dba48144dc935f137d5c364b289c11056265ab85c109227d101620295a2ae1316b42be81190be90b461688394ae0f0dacb5d8006a21356ac884570595f6170424547158022004c38a41358c2210ec09a570395ca28da678c791019633c48f855a7801e569ab80c9db2c325b02b7fc7d50f9a1efcb2f56fd8b7a1f9238ac71500295bee1b185c30fd537be2548deea68b27e4b0e89bb172a269a02ec05d000d1c56219934483c72a446608715243a078c3a756f98b0212743ee87d9064e419422984492be24352b7bca490b0e) (ReplayFast.packedGroup 6 0xd0413281432226001c217968e819b127411782b927fa4e2426885392d4e468cad380152cfa050c31e8449019959f611782b922260d74037557d8c521894ab1502f845e0ae4159849d1b7a2ac43cb8dcf0e02315404595a72afa1854098812b15ee40bcab28371008a01baabec22f0f2e5df41d4880f25b22e5a6e7c7e90fca3316957873128a10d76117801b06ba05d4817442b893a15dc29984d0856736f433782b32cc21a7c350842b136a288c4f589db198a5e8c51089f92b72180438787a5092a14341e688d5114e13a40298dcf133e5cec68a8beb12a214fc50794fd88fa3022a7cc0db19c1373e15c822f16f6444c0a191a52afa46ca662c6a112da19bcbea89c9040a17b44cf8a478f4e59f22f6c6a105725fea215c2b32cc236f46628a472f460b8485987e525465db4234846f2a7a10acb8482c917d60cb400a8c3d2ec6052c2f68dcf0c790b86a5695350d421a7c6de866f0fca1c34bfb91110f360b843f789ab1416274430097a685c31a7c3378dbd0d4252b4a9a87e50e1a5fdc888879b0fd24a8c41982e1119e239414494ab02b64fcc8f18968a223279ca7c89ca948f3314159869f2cc218148888a4721661f94399873107d637bc2e883732ed2461431e84ab2ebd5086a56866f136627dc4b594c5133a5f540ad865529fa271a888c2b30c0a444425193ada8424612888cdbd0fca1ccc39891110ba252ea888cdbd056633143f287310e1a598435094ad2cd21a7c33797d52ffa4eb44d389ab12ae26244d189a1079a056c23e8205222219529d6d7ff275a256c4c6904f136d5ffe4b18995209e26fa9d6c3eb1bde1efc3cd860508fa15d4bdd86d7275a18f2bfed7d7134959a64d989e912d648ec4ce879b2faa271c415885d120e54ec5ca4cc585661a8434f8dbd0cde0ae41178b7b2cd25fecbf48acf24ba49cc5368cc4afd354d4a9d89312ffa1c3c36d97e91396268c4ad89b70f365072bf4c6db29f21e6c8ef97e9135553e64f094f913b95ff6a9d954b2a6a279c4fa8acb2d1a282c3cd8d072b115fee11796610c0a40d466f9563095612a4baf57f9aede26c2bfbc9b3143e27a4300879b20a55a2e4d394df12ae262449d83cd02b6345466c8654ab2f08cc93953ad82865a2a159c2b31563128c6de84058fd25e8c3f2840525562ac220ad5611bfd0ace49982b31b7a1054380808b27594f2e29d8baca75b42cc3f2976d25462b0c215846908de4eb41668acf0f664f2ca9e832d2e12005461e82150bda0e5a9e5c22f27961e5cacb8562a75b1aac9eb853b2759105649582b3297236f433785fd082a1aa416690b3159e1f9438687330e625144a5685d12fd61b7cbf697f5134e207c4d157f592425fce36f8901150e207c48689bb2fe31fc490257ed8dbe26944dc971d0fe2326490257eba95a26cc4fb94e913b253144a7899d0f7e3454b9588a0882b17f415994b91b7a19bc355853b21662fac5d687e5295a1c34399837301ea10542fb856d08f25fac4d992dd12ae26844c487f11892233463257eb8bfa1efc82986df2f761fc448f57bba6ba1f2aa88c7bf12ba50744dc42b3856624ca2adc22f0572203c5cb902f2be6049402f925c856724742ad8dbd05661aa4a8882bf13a628544f18a1323be281aa88c2b30d5236f42ad9513298654d4a5c866f2fd654445bd87e5295a1c34bdd87ef13a24bf44f757bbafda5f8cbf78a0b2f762742bf7d1dd2fca4bb2bf6c9e713965eec4ee57eb93ee27a44ec923b25f10ace6de855b2a26530ca9a94b90cde0acc15f8a1513c6284c4b28a0713e21c3c3d292ed283a08b44e08b7b132d0ace6de86ab0ab654d4a5c866f056654ecbee935eafd3258c4df8aad28390acea8994c329722dec3f294ad0e1a0acc82987ef13de2654116840ea0a725ac4ce972b20a548ae4f087ef13d10acea5697e9056615d43e5890b11a22cac24a922b2fd50ace50582b32ae15fae91d92f713395fa64f3895d131e5ae4829455ba97236f4337855b0d5258e4bf3d54b29725f9c15f89e3297a27c424a97d517fa54e2bf3d7d52a2354eca8897e2afcb08b44c657e393ee27bc4e689dd2fc31b7c8ee5511aa761efca5c97df24fa1b7cbe989d1137e5444480527daa7652e491d8a0d24fa5d2abefc9e913725f6e36f928b2409156e48e8dbd2972156c15f8a1513c6259450394bd13e2142cbed89972faa413c4e057db96f6341ca9c455b8f7e36f435594b90bfa156ca5697d52a765f6436f97db240a5f764858cf702b15f6ea5687bf25de08b44c557d992d62674b9589c710ba20aabebc9e912ba263c82789b8afab1fa43f2975586c20d8c52b455b9b7a19bcbdf8b7b2a765d543c887bf297224c436f97d312c6156c4df57d38aea4a2cba557558f221efca5c89e912ba26e436f855ba83a1c343f6855b06e2203c21c9755002230f2b61cc0316225b0a6decafb1b795f4644b84b29b1b011416785391b195f3e2919280af9b08b448d48478456211a84ed09d1f7d5b7668a805705525b7445457cb92be26ec4bc97c9855608ac62e57c78a7e3ababe2c8a711f15a664ae898f078a25dcb4c8940af87143428a8940af83049400357a792c627bc4f08995079a1254bd34ff99ff2257a940c4a325021402bdfc2b91c8208bca2e879722261844ab057bda07e242abddc80105675ae446740cd9d620acc2bf85672d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c3f445319b7a033460386a9103e079c29a955d0a6228544bf82bf1f3e10bcbea8be31d561fa43f287012546002404594269f3f26b418a822b0d52259429a8b7b202a270448582ab100914c66de80cd180e1aa440f81e70a6a557429886df1f3e4bd47d887bf23d254ec97291092b56242c67b8de712b24b9c6c751e98f7e56fc97a85fd0cde3aac3d987e90fca0a741a395190e1a15b48f4831512261f4c4aa89351216217c68651e9a95a4bd44a9896f1f2e2a4c8b34f9f9b7a033440f8c070a6a1aa40f385310dbe55743378b7b2a763e7c4ab897113420aac18b90491226242c8f44f9f96f65f72298c5fd0cde26cc4fb896b130a08ac2988b7b1d561ecc3f4899d129e0a741a396828a631274a9d89c7055644b47cf8f8683cf15dc298840d0bea079c0789592980f24cc603892aa02b26b424e953924263e7e2b686d701161342603d5ad103e36f435580cd2aba5d7ca5689250dbe3e7c3379015180e5fcaa8cd5192b2557f675597d50fd224ec4d8834700ae0a8c6445015a9761fbc3f487e51d5626544e8897d068e1c34afe8946980f1b7c2fe866f202a3e7c3378eab05a61fa43f2800b06c61c34ac991470ada4e24707821512160e5c4688c072de55d7ead686df103e3e7c6de80cd2aba19bc5bd953b2ebe269c4e689ef221211f44868cc118761d32bafcb7b0dbe3e7c33787a52ebe5fce4d189ab08fa30ec64980a8aebf1b7c80ad015221157f66868a93015156b66de89309f3f12742bb842b2b263f5c7cf481f9b7a101440f4c1b9836460e2178a14a0a756b44da4c1bab964bd4aae8fb12ff61b7c884890b19ee217c6f3895512b21e9c60d44058946101240fc0cd2fe64bd4aae8dbd295a207c3549053136a288c50b89eb12da27e44cf8987092a0a840ad95fd2faa27248c1971f96da37daafed53519662882829c6a925ea3ec43df9053142a278c4b2899713e212548608a132faa27043f8842ea0a71aa47d894ad25ea19bc82986df25fa1b7c2fe86a9295a19bc3df95fd2b7f25e44af91d713214bf64d2897712ba475c4c750538bfa26cc3df8c3b20a5207e4998dbd2fe652b406692f52aba19bc40f8a1513c626b44e9899712fe27c43df83cd062a125495e8a132faa270414f975f216654f43f2873306e603d49b7853f196a252240fd7f3295a0334aae8dbd0cde4bf4adf86df2e3e269c4d18c3b103d5c7e4918c3b2e3d56feaae8c3b30054bf6bf994ad019a55746de866f0fca1c34c0186df2b7e269c97e89a2ab7f19bc6de80cd2aba1f9438698030dbe1fa41b183612fe652b497a87bf2b7e174423784692e1230f42b698011a2225e44e68315184f309c4804d118f7e17f424a92f911e234444ba58018f7e25dcb8e8315119e241c3e955bfaaba1f9438698030bfa5f5488895bf13de1fbcbf155bf892a23c445e890b119e56fc3f7964cafe70334aae8dbd0cde2decc0097cf21660d1c3f297ed0d525fcc4da8a1712da261c4e49759225a1cc4a8957f38e1a19bcbf98a15135a25944e087bf283a389c9549758afe75a5c94e86df1fda255c4d089710fe2554a7f6c6df0bfa1efc94887a5092a5fcc3f8955112b208ac7f657f38dbe4a2c884529d8bfa26cc4fb94e912d626144e387bf0f4a08ac94e57edaaba24cc1b8836f2fda28544f189ad13a625fc4f887bf079a08ac3d28495257a295c50957ed8e1a5fb4c0186df2fe6269cc04c9a3300f1e9497e57f38e1a56acb8f87a5137600843f8873126a227d2b8fd71f2fe660163f889b6b00717f44d989f729d227644c287bf0f4a02a41158f70afdb27a44ee87a52fd96006bd187e9255e4aaca2857cf8cde5f3c3549801136a288c50b896d130e27246fb82ab040a21545c5818ab00324ac354953b2aba19bcbfd86df2fba26acb2f8957134225c4824890b24a15f7636f97dd22114a464bc822b25215feea9d89b312d648ec4c289c705563e1ab4bc9e92d2e2692be7c9332ebf24aca9d955d2fc61e94baf927d0dbe5c7c4d591dd13455c7e36f85fd22121efc485890519ee2404b8f527d93661efc93e575fafbe2692159ca150bfa0aca7f6cfed1bcd5cf625185650ac64754ac052cf93ee27a450a92f913b140be0fc817a9c8f4b3c4bf43b988aa1c2a159c96b133a2b844c241c993ee27a4872894e819b0acc0e496612ce20724b3080cd056636f49c4814b1e4a0ee41648c7887730acc9c481c92cc2052c79295350afe1a7cbe7849d156210acad386a1019a36f433783b9205e00fca9d80070c0e5df431e83eb0dae3ae4212967d1c8e5fe45104e47a95a1804723870f11ba5a3e468973d165559f6a5689b313ee287c4b589d9298a26744e386012e0938fe46d8e469563182471f43b9829651e49b2863c83930acc6de83b90d520b3455881c92ce32fdc3f441c99b7a0acc06683b90d520b3455881c90afe4e240a28c79205f1ecc19684cb04d92ac624e96708393127472082cd15621aa4ad381c9205e001ab38cfd72bd6022c2b183b30e16133c9b241c9ad4e08d401f81c9271140be6f7977d07d50ee606682b31b7a1aac29a83b917d631e63f487e52a7a4a8a1dcc49d1c8240bc04583b9075e1c2c0ee81db18f2001a817c49d1c8214d426884d5007e001cac887e8885f59c44d640cd8566127415c822f205e598435095a72afa4ff49c4801523465a9c2688539019a) (ReplayFast.packedGroup 6 0xb844c093c7138532f64d6895712e22684a2f89b085c303343f2870d29f654bcabb86ab20d6373c3f4834729d64a8c23794f70b0a56fca619753296e19bcad98a1112ce260450489c312960b8465e822b1e5556ceadb87a52b6556de4f889791376257ca2f89f4ab675324706856b22ea055c249856d2b6e193c4678b292b6657564bf86d9130556fe63b9518ab6f53242b68e0d0ad6124c8ba81570c9e233c4688b2911ce56b4ad9cd47096956b64bf89531ab225caa75d4eb13d156763fa8f90aaef54bc35580cd0fd21f945d38be31e723d5c1b192a308de11a4a7b8a6b0fae075cabb87ad05aa002420d959b978612a4bbe55778f660e5c2a0811caa5f53ec06687e50fd207f435281e115f62ec454b800d2e3216142c3880f06e64b8c07a80fb2a32013ca8f87ad2b35547e3d980a50a85546600184ab2f2615aaa7dc0cd0fd21f942e79197254611bca7b858526ca4194a7d82c52cae31e2a7dc0cd0b9e465c3f287e9254611bca7b936527ae207c63c82b924b953de3f487d91a7e21ba9b2c58514d641940ed87daa3d3036406f8d290ace118c2fa50c3901658fa853c069222542767af97ad20c930f6619857b1e7209fc551844f2cb230f2835c5411d5d3fe6b64896312fa27bca978a0a9e8b256c4ba912d136d32f63d0879f12ed301e2bd8c330fb24194224844f2cb25d12162c2cd174e01ecad982c514d6219c04d9364967b1e7c59e486faa0e30f240fc5cf174e0b2479c833100f629ac9eb81e783b64d940f382648b9f522c53593b085c30a84155899916f6270a101ca111302259cafd818116f60a844cc41e7804e012a0e6c9e5143a2824b4487ef263503364968dbd0cde03340f396610d3e1a8420282e1085607342e789db13f2261c50783cd0a22414cbea82031979173e06681cd25ea079cb3082e1085636f434f84050d4219bc40f9535108e173c437953b2ff23d1436d870f2a3d21be215849d080a19bcb7d87e90fca5cc41a3870d254615b4237856b016211ec4d3898913460f34afe447b8f3a52b418a847b10d621bc46889112ae21fbcb3745cf880a211c24e866f136627dc4b589d92cfa28344ce8a1f1d56056c3008c072482253c2e7906a908f26144be89752b7653dc4c1481f9b7a079c20281cd295a033497a966105c210ac24e86a10c0a1e5c40f9519108e427429c87e9068e573c5fb856d068e1efc7fc895f12aa2564aea8934a13b127426884d52712009c792814104813fe61a38bf70ada3274488880b1f0e0a84a7d4847893a1fa45fb836106c6160cace481f930a1fa43f287311ff107360f3966105c210ac24e8dbd0d3e101435080cd0cde2deca9d881f136a288c4ed896d13f2261c50789c908fa0f342888311040a429c29c84d109aa4e2401c81cd2b722884468870f11ce1d420e6c1cd1e4a0504003481f83ce5984170842b1b7a2deca9d869f080a1a84066866f103e54d44238f451366255cabb89b09e8b19bc202842b108e1e7418a909d1e8a256c4af89692d36478a7a2c49d080a3e7c3ce8f4510ee233c7639572a13b127433789f713b2287c603c7a50f3a1fa43f283470e1a3d144678c86908f26144ba897922da0f349468f68903f127460342e19b7a079c34f84050d42033433782e121660d1c3f2870d103e52b442389b513b625b44fc8987133e0f34150815b21861952423cdbd03ce1a7c20280cd0d420b8440f94ad25ea42cc3f281fd0e1a0d1cac3866f213a54d463c87392eda5fdc42390c708de11a4b848c3d0ada54cca13951123d20c54ac9d68b13455446a568b2b15263f628f4d4270cde508487291e9127d50864e58941131e279c1e695b6a13b1a7c20294ad21661f940fe870d0d4259843378731284242744d180212d1603d429f936ea13b1a8485987e50e623fe430292f503fa0d1c34f85d106e65da407a863d26de30bc29f86d3086612342fa856d283e42744af895500fe24d284ec315284e3e1c3f889b71376427449e542785420abc49c541f93721fc4beb4ff992e2254c4b7884b2b56554474d8972903f561c5bd97c7103e26d451189eb13b625b44fc89871b9e272411587a52a6a0c448f4481f96f61f9438690b3068e561c337881f1b9e54d47b492130f4a3fe44ab89a128c626c2909d21312bd3fe63378d81062a08ac4239213283e47a4c0248479ff2256c4af884712d1507e18a822b0cde484c24a91e9136e275c300979ca42726eca3189f4a3d319bc24a909d079a4af44a64d819b0254427b4c97112a6260ca0f897285c30334ac38dbd03ce1a7c20286a10cde47a497a94ad05c2288c4f589db13f2261c24a83cd20a65f5490942e19b7a079c34f840523d252b406686a105c259a4a1395191ed224725ebcbd722ed5466bea94ba9ed31014aa597d52ffe3da4bfe5427afaa4b928f4c0cd2b0e36f40f3869f080a19bc8f489b5144627ac4ed89f9130e08ac24a83cd0f4a373c909d535257a2882853ca23040a283c4a88cbd214e32928f4cdbd03ce1a7c350840516f619bc6e797e8a02b341c5ca4c078c0a073443948478c0214c240fc985136627dc4f4896b13b2211c4a745319ee220020f3cdbd080a207c066955d1b7a19bc60386a903ce14c44da8a23142e25b44fc89870bfa1e9480a899f20a65f547818a21119e550280ac22b14462deca9d89c9055608141888f231f3f)) (q (ReplayFast.packedGroup 6 0x25e4bf18d9d2505073649492f7019a5fa44d78a1b13ca28444e1898113e61efc11590e9039a252c6ce89d4afd34bdca9d80cd2fd21e1c3df89a5135a4b744d0897123ba43a44d18d9d12755fa6bf4980b8bfa24aabf4d4b925ee54ec06689230aea59e44858cf72fd260144d9827b135960161158918afd352e4a9d85752cf2242c478849513e225e4bf18d9d2b394bde3f4961710961fa4b0b87e50e5203343d795a30a121ec414e834715f6530ca9a94b925ee26d450e89eb142e2724bac89f9295a267c24a822d11ee1e3c5488865263e424c415929ea5ef1fa4b0b87e50e5203343d795a30f620a741a3870d15f6530ca9a94b92fd20ae416682cf295a4bdc4f089ab141226fc4f7899512c61254bfdc22d20c220aa97bd4ad298654d4a5c97fb135e27945089689138628644f989990fe61b7424a92f6aff7530ca9a94b92ff64d7cc01c7f3123d5feea56890b120a244442f88d1101658b4b9b849511565fe44c4895718ca19d44d657f9845a262c7c48938afd31fa4b0b87e50e5203343d795a30a122beca61953529725fa44f08a092d9227bc3d284951156224cb1e57e98fd2585c3f28729019a1ebcad1870d15f654d4a5c97e92fed568e251852b004203ec07f95a30ad55fa6a6197e928a252b2bfbd53529724d7c3f989b90aea307abf4c80f12164bd41b997e911e203ec21297f3892615aa60fc9a113822714ad58c1eafd3242c48688f111be5fa424a89f1156e27d2bf4c9e3156e279abeed20313a95f5e90187891a095ec697a8985133a253cb02831505463252bc9c05319cd525e4db91db138934ee025826704d233b469d4b63845e12ac25491752f822d8a98fc4950bfa23dc54386730152525c30c870d263d012e01280d700955df6297977985ae1ed2988d3112cf15d7e33a9216ae631e3425a571f845643a2b81cf672cf159be4db90e11279573e8478950ab3b59e448588f1092a4a0c4dd4ae1940e258c4ca85fd0cea2b82abbc90b1222214c4059702aa5f242ca7eccf7021553ee2fe8e9ea88b26944f189dd0bfa5ec296cc45525b14e7e06687b0a5b311343b74f25862a3172202c2d50273150c3d740cd819a349c06681390d32351c2bd84049a8f5eb47af87e90fca348c3ec84a90dd22d2cbc992a301b24e7a202c1390d3e1a64202954b019a3d7c187909d0d422eacb3087e9068e1f94386866f0ada29ac3eb81d91e4a469431e92a318f229b42fd879308de4b64889829d058632f41708d47135e279450489c32bfa51126a3cc6d0f4a351a636c9a713ba31b44f74d47aa9655dc6a389ab0ec227ba6a3c2150ec231b64dd959d12851d8611587a3092a439449f894d0f8614c210ac9a7042a268a170c98112f225d44be87a5042b0f34a7e4139819a53ec09c857b18661f640ee8761187a0cecbc180d92cb104e6a7d80cd0fca1fa40fe870d0cde0b8435486a7080a552c10a813925ea31e41b980fb2cb215b42c38d3d061e54bc6a38c6d13ca26644f9966f138531b66a394ad2b9e31b2b79d6f32e3327043fa8a06ade724a43fa8d12ad17202c7d255cf861e573cb45569b9252269ca6f864f13455a2e6a3954b13c627044f889972cdf0a7c7a855cfaa96573c494966f2d071254492566f924a59a632789209a2726dc68989baab9f17f4a569577aa96272c4ee8555079a3022636ca0d13ee27644f48a15015231b45c0552faa9626044c2897712fe25e44ba897d1a271254327c3cd08fa344a09cc6a7019a1f9409c87d90fba2fec0ee97790e0904e606687e906e21a9c3f281fd0b0a29ac32792a32b7e11bc706856b0f221e5409c8a6c8c9f07f452b421585c21a9c35484052a9653ec06687e90fca1c343378b7b174e0b4c7ab836325ea52b436b87b329864a8c2a1846f29ee5d142b68a6b0fae56fc10a81db1c1a0e5c2b580a1092606840ab92cf1a8e193c4d789e514321f0c74f464f8c9e233c48e88bd0f86284c4f3888d13ad4b3e4c0897712fe25e497c8974954f4b3c50d42e1a9f603343f287e903fa0d1ca9786ab2ea655dc17092f5295a31e41b980fb269659642b685871a7a0c3c55391650a82573cb348e2b2cde1fd4aac89ef21ca251ab37ce2b1a8e3ecc4ae89631f2224d2b34c9bb131626e44ac89bf127a1254b2bc2a11e252a9e066952f2aee0b8463c87e90fca07f41b980fb2cb25d4ca7d94ad26964bd4386866f0f660a74b2b9559278e57f46a38aa70fea281c4d5896313de26542fe8aab1bee12545ba56598fca1f6435f8566acaf03343d9829d29f654bcabb82e10fca5d4ca56934b0fd231e497a83470e1a19bc2c38d3d061e45946a3965712ae3ecc4d05657a2ca52b49a592f52cae53cea7982712bf5595e6a38aa71f66245a063c0c70f221b4a553c9c1131625642fe815b030e2a9c632534b92d626cc50d8a15130a271cb8f978e85c355dc06687e52a5e1aacba994fb0fd20dc48358ac30012373c951846f08d253dc2b685852b7e38342b58493095232f494795e905c21eb420d528faa924f1cafe928f269626aaafeca090fea270a947c22b2b661fd41888a0712c61b6494755b384561f0c4e089bb12b21e9465953c792e61fd44be4cbd92d626cc4c289c72ee20aac11581c885c303343f4952f0fca53ecabb86ab20d6373c951846f29ee1614adf8e0d29865d4ca5b83470e1a19bca758cbd2b66) (q (ReplayFast.packedGroup 6 0x36b457194b9019a21bc4d792dd134e1f94711870d301121be0668dad162a21bc0e68dad019a344461389989a2314fc3dc4c2793e62794066894b184e2bb44c04c27845a0c541518cb490df36b40668b15039a36b457194b9019a390c43787b721661f941b095b108d21742437d2d1295a17f43df85cb019a14fcbf586df21661f941b0870d0ba211bc234970910de15b457692f5259e60046888315184e2f12721c1cd1b5a0334711c53b0f6e42cc8c783612b6211fc0104dad92562b8c0e694b9019a36b44d792dd134e1f9438698071c8536b64968e2315c636b49688ae3019a3dcc0e690b32fda1f927b9c2b90f6136b6a568e231b5a2b8c0e694b9019a3ec429f8f729f6352b42fe97eb0ce21f9438697f49ee71edc16b82cf1fda4d2a792c22d054e5dda711c1cd0a76391a6d6cae3297226944f289e313d226e43df86710bfa1b7c3f883131b592b8e0e694b9019a4e7c14e892315c60af497f82c905a60b5458e92f51c4626b44f8897f2c062522711d2f516e6388c4d394df12e2255c49d89a32a8a2cea5b9c9f32a8a2dca711c5fd1c4627344bc8f2512bd388e2fe87bf173a52b424a88ab1182042a5b9c9f31302259c4a58e2313a92b8e0e680cd163a07349cf8923019a2b8c15c82c105862dcc4d689a729be25c44ab893b0a1e2cec721d13313452dce06687af273e2b8c28482b9058652e414e901312312b8ea5c81cd273e248c14e80cd15c626bc4d694df134226242fe8f730a7e0b3c16b8b7312e24bd44ab8e4313453dce4d389af12763dcc4d1853b091217dc85987e52c2e03d43fe4f738a1e0f3468a88a11ee32ca45cd4ae3925a24ac5718e4696e712245b985f1013e41a421083992bc9391e06687ae95c752b40e6939f1246033449294b90a1214ec3df853f15c60a74a5c90b315f61f941a3870d1c8e4bd41668b992f55391e24a85fd117a21744679093263e2632711c49516770abc59d45ef8436069c0d481252706054c1cb81db0bdd2b8e49c822d15c536768598c1bac2e212a571c5fd127e250c24a8adf9ee24c7a101c29f054624f20e6c933039a1f9438687e9068e2dec97b939f053a0b2416982d51f62080c15f8adf0fde1b7c504897d15c6265256fca1b130a26744b585fd0f4e2b9433a8adf18c9080e7d894b91202080c91d9689297a15d4b5986df12fa2b8e8eb896284073ec497a97b11c1e242c429885f0406388c3d38e7f02b62b8c4a9490193c625dc0c089e88c9f0c44115829d02123e441a48249133e2f9c160887723fe25b20e6c93325ee54ec0e6864f05720b341678c1b1202460a60dd53b297226bc50489c32e92252c4cc891110164b4a480c1cd0c9e0b3415c92f72a7624044d58ad9affe2832480c5fd25ee54ec0e6864f05720b3448091af2972033456c84a325824b147988c1b13464b748ee4c1b8aea0b3c15c87bf2e9624444058c1b240624fc4c692d3136d306e4e38313165d2b664808575123a52b42fe87bf2e965f64485867129f92406bfe89e48c9f4bdca9d94b9019a1ed43278a11142a26b4a5e953912162344480852f0a8227c44e991e32fce284a480d4b9297a54eca9c890f1176242c44b8a071382278c50a87b50a12252408485dd08fa274c6358c0313e1193e97b953b2972193c4d58a09141a5f6c4df464f819a1ed428492f72a762b642978541120215d432789af143627cc4ea87bf2635193e2ba953b29725f8c24a927d0c9e268c3df97d295b303343da850925ee54eca5c89010aea2b644d78a1b13865d244a587bf0dbe0c4c084890f1176177423e89d518d624244f94ad9920215d406687b50a124bdca9d94b915b21dec3bf8bfd2e952b6648e89010aea4bdca9d94b9019a1efcba5890b19ee306c635827b0bfa27643398ad898374bdca5c89010aea54ec3df974b1216225c06687b50a125cc497b94b9120215d4a9d87bf2e96242c67b85fd11e209eca744901a5ee54eca5c89a52fbe27920e6d2f72a760734b438d9d12021e0460d8e471292270450390e912fd391e60d89010f024bdca9d81cd053a391c4d58f731419306e48081cd0586306ca564e4792021deca5c92f72a760734b438d9d0aea59e4485889719ee1e9c3bf9775058209ec7ea4901a5ee54ec0e696871b3a52e40668e4709464b049628c1b120225244d689c1140e5c7c4bf4901ad0e391c6ce829d120226ac50696c91ee725f436f92569837128c97b953b039a5a1c7b9852f05ae14040298c1a920315d414e89010a56108c9ea9281130a25c496a910b1c1d4a0697a857525022684941d0e912754a0697a95ab0f7e5ec436f8d8e9c8f24a46ce829d0aea391c50a89ad13e225fcad5822b21ca252416b82c3085d391e6ce85fd1c8e0b5c161929d25ea3ec436f87bf25da4a42723c575053a391c4d08973137624f4ad596e09c8f17f448c8575062e581c48588971fe624ec3df822b2b3936764d289e313c226e44bb89e92d2e1efc47a82c105ae2444b08968b1281073606681cd18d64a042978d9d135e279450489c313025c7c4a54d9d839a033497b8c6b250214bca9d94b9124624a4480c901135a27044bf971f129124062ba890112165814bf096c0920315d467b88971c8e59bc7f9894f120224fa0e6d2f72a7603340e6877b0efe1ed42848d9d1436279450896891a0936763c0953b0f4a27c44ee89ef1376) (ReplayFast.packedGroup 6 0xb5c2a08adf135e26b44b88989164a255ab37d7ad0de6418a56fd2f52986579456f966f132e25bc4aa97b313192b7e4e189c1137627144db87c315bd59bea6192f5295a5a5c4c0897913061f0cb375697a9864bd4a5683112d2e1f0cb72878f109e21947ec966f2bf55a5e50989d718ba25a2b37d7b50f1e2e74432882b12c95796a56944513c9568e4d289ab134e26844b8893b25422622a9fc7c320c13d564b789951eaa24e26c8cd9113b9390eb0b8afb1a4615ac72185850b0e56fc21f88d9000a0ea4a9f558395261952a6dc0cd0f5e536cac941cd839a03343d795832b271f94bd187e925561cccad15583819a0734a99c7af29b71f943f496170e52568aa10c7a70505362631b8d89075549a6934867b0cee25aa934c9d90cf2256a8daca1d2cde267c415896c8deb112431b41cd819a1bd457681cca1a3050c8da4d9d8a161fe2623c4510c6d073637a80cd162a073260dc47d1f791d8664e8b1118990736ac386f5039a306c49980cd1a224bd43b089a7132225e44a18315054609244278a4d216637a41a38fd88ec336740668d112166463c3f287af0f6237a41b083890a760a745ab97550e1a43443df834725ea4a8ca998469188e1d82868d4ad2b2626ba3b0d4ad062a072486890e5129625343008760a1a350844f24f698546434260dc93318361bd40e680cd0fd21f943d88de9068e5d5414e870d25ea52b4ac395352a663fb47b483152b053fb64f989f712be19e4a884f6985aa0a747b48495196a3cec49a894d129e43044a54f6993c248acb998fc52b11306e37a8c1b0fd11bd60e686f52bca3da44e489b50dea0334ac3898704560c449348fed29b625447fe88551522373c3d7853b2b713fb67f681ccad17180445556878a7e5de27b4c1cd0dea57947b4566f82920b348da81a9034a08440bd5639929a24e449f89350c025d023dbc53f059e1edaaf2c0cd21661f947b981fd1fda071c1b954db8a7e48327b4d2692b0e1bd40e680cd21661f943d887af03fa14ec7f6837105822d5c7b489c31342271c4dc89bb136e25cc01087bf092a0f341158731138a1e9495e4f698dea073406687b124d23fb416087af0a7642cc3f281fd06e22d5c29f829d0e1a561ca6d87bf1ed227dc4bc80210e62484aa6dc7e50e1a25c44d98dcf1362255ca9a94629ed30dc43f28cc52b561efc38692a308d211bca6d95e52c0615b465e96e11ed1580e2fa96b70acd579649b894f129a518c49a54db9b0227a27f6c0cd0f5e14ec85987e503fa31e41b986052ed218dc31c94db1fd949a637a926903993eae30286e10c6e18e4a6d8faaaaef1804497556984060a9c49b5269819a42cc57d87e50f5e1ec4b0b87290a7614fc407837305b203ec7218791095612a4a3880069827042402b82a718263c9269dcf2524d2217237ac9330dea2794b448a09138627cc3cd87f30a165b0a37ac0cd1a761bd4a7ec7af1d26150a37acd3b019a1bd49d6d2630f5d1bd6a5689230f3634ec97a86f51356597ca6f89a112e2268c98f8afb136619dcb1c531faa6a26c4539860121091bd6a5689230f3634ec0e6931f0dea54ecaa589290f7e1e6c2ba9702a74f225c5cd46f5ab561efc97a80cd15f61f9439487270fd21ec41b982d701f6390c3c88493095612a477b8007158a050410e876f0dae1bd4694856d0fa6242c9cfc85f11e21804bc6531f9a7607342a190e2a583337c25584a9000e4a060a18ac4a4e7536c88fd60d1fdb453c3694fb185ae1ec26dcc2cf1f8d34ee48e8fb1039a03347f68d3b2b56248c93c8db90926373cac3953b1862242c44b94b72b0e52c488f963c9b735d9cad595870f7e54ec618890b121a225c42988df1b722464ad587bf04564a044a38943129a1e94300959c9a770ae41178fc724e634ec5b192c12637181466f52ffaa7648ec2ba97fea5ef1e6c5fe9678a5ab54f43f652c18aca15ac96f84470b3e4d9c38380e504ce1e4c11a95690c6d4a7600e976d0fda03ecac785650ad64b7c2238707087e181c31b529181ea0482940cc4d1ffa26ea93ec93d069224e28ffcf25128d460e4f4941f1c4641a616b8fc69c4758444c789b912820a9c7114fed9f6254ec0e680cd0f5e1ec43f487e51ea631e4284829d068e07f43028e2306e603d407d8fed059a05e48348795095612a40038143274e18e2834c60527593fb63cd8605053a1efc19e82d91fda124c25584a922e6001c09e863920e65a8c074890b0ada3b3a7f6c7bf0aca15b4abb96789f63073406687e50f5e1ca439385410fd20d1c7d889a51356269c4d0802112760dc40e38989254225c27d8c7e90fca1c9c40787e9068e073406687b1053a1ebc28487e50e4e1ca457d837301ea03ec71181c70f363ec20e3c7e9019a1ec43f287270e522bec12881791fda1e443ca84ab0952001c0a18ac7038e04da7f6c0fb2b1e15942b58447087e181c3cb82530c753ec6a9a833d2b560b647218791095612a48b98007027a2b1c31c80e90dae15b43e9890f169a124c2584e438aca15ac223843f2a325e12711c9e113ba26e44c789411b5b3e24613cbd11e492b7e28684950f4a17f456f41cd839a24ca571c4a310df14a428092d72619073643781cd0a52391a437cae3039a52e40668dad10de28447118b1513e2274c1e68a150cee278c24a87a5135a1efc4cb822d257a5f54509486f839a)))) (q (q (ReplayFast.packedGroup 6 0x1fcc49e4a7f8d321ec414e87bf04561e743e38243124629fcb0e963713de242cace885f1d260b5cb164a7f8a12090cad587bf04561e7424a88ab2b36307442789bf079a3ff453f56598f7e08ac3ce87c704865964b4c96dd092a22ac45e8905109e5b3c45097f7067e26fc50389d11bee367c4b156dd93de1fcc4dd56cf848656ac11587c7120a213cbfb969b928e3ff44df569993721fcc4f056598f7e08ac3ce87c704864d7c485890510a623c4491849513ea58744f789bb13e21b74ace8df723ba5e5c6cf89cca4ab1e8c92a453da382237c47b41118a7a04442f956318f4a5a62af0c7c32c61396624e95e0983f396460f552b8f7e5a6aa8ec22b2a39505e16d9416a783142c9e0407f8f4601fa795c7a31e55065ea07819681a3000406845a98a3a16a27b4c2291ed12d8e2518b62a14f000485354358c4e54aa890c7f122414fbe1b79434a6c3040c9f747d78fae368a197c32f26c102a633980a8abaf19e4b2c54858c22575a82bc7a320ad510e11d9442a0b3468482c533384764cca774d4851dd15b0639596fd0c1644dc0bf87e50b8e5b02b66d48b18224ec2b61c72b0fca16b430585b70fce040cb60c4270cda00840fa86d52966112499b509b8a1e426ab4cc6732d3158c611696309b13181c6c442b3a97e0acaaf0d5e109a14db6293936ca60f0b2498350898a22422260fd393183d14c63d28530ad371fc4bd052ed8f4a5cea38ec79b25d91c5638e8714aa3b1e9ca8e54178fe6505a9e0c49527814ee630793b8a57f180495f407f8f5201fa795c2ad1e5559be3bc9730908f19044234bd7853e2f5ab36c7c72dfd58f63d096e8ac6b1ea4b6e4f518f463d42a0ec7bf28392caea568b2aabdf52dcb1e5585ab0a58d29cbce592cd9373672c8dcc81a34e5c06854a78f3a529a2d4c7f50b513fee2998ffaa123145c8484f698f463da2853c23b214d55f63d39704aa57180cabe41e38ce2078a144c7a5051144863dd912086af0d5caf754d3846254aaa1ac737286950ee30794d2a7df006ca1d47d78fae4fba97dc79f25f54e060099380a6c3003c9b04bf98f422fe2826c2312099383e9c98e0e9ffb1e8c7fe566b8f3e601aae3c6052b8d59a61ab966a990f1e9464340a98f4a02a2632c7a718c9030600980c09647133c59156598f4e5502aebc7912bad2cee28d8b3aa7931f5c9e448018f4a200299dc7a726753c1628c8f04a6ab00149aa52f18ade4bc292bc22b24ad477e3f791de9dbb3ba476e4d7d8f2a35f219fc50d067d59563999706ab2316e48c742198df60862900d591240120ae3d3882aa9ff1efca7f53b384664eca82cc1dd20b155a624b9458986f183c61b532389364c8a992c60326494de622a9378a663182499853878a224e1a571c3752ad116ae2d58ae2ac931824bcd56218b025b32af2c7912c4113d623884f4a80308cca00517985f2595227dc4fb22f1455e1cd9156a34307748d0559b84561e8c2ba87bf210a32727adc6e91eb51c76370871cab274214b3c52738c0a1ba431b92730c7153de3d18b9aa94328444f28a09143628645d889d4a62714049898506a3d34ed44a95117ac9226627e5c9dd13722504792898e9f6711243824c3d937e27145d889b6980f15ec6038c330fb2077461e8bfb23d20cea6a3c827002d31b650a8985129e27642e9896a97631b646d44adf9ebe1bccb3787d90c0e29ac0ec81d51aae52843b741cd8a821eba0e4c76f1ba2122a063c1cd019a1ec456f80c7232e0b2415c8c78818f031c6e781cd0fd21f940638371158603343d893d505823a4c5bd87af15be564c1a397832546150c234846f083a2ec47af97ad1a8e0c3c3eb856d20c632f42fd87912d6e15ac05881c9134a26aca6f89a112e224ec92487f5222e377a0e4c7af0a120724aac95492dc257f424a87c304561e8c3d28e9e83931ebc28487b1053a1fa41a381c918da25f449b897312a6260c9da87c310f221dc44b88692d9e300a636c495045632d44a5893d129a24d43d287c32f392ec63f2846f29ee161cacd41c98fca1fa4951846f068e1c344f089b9299225dc4a089e71f4a3d7cbd68d470f8621dc3eb886920c655bc3c88fca818f073406687af15be564c28487b1053a1f943f481fd068e52b45d88f5706e603ecb2c856d0b0a161c535857b2b2234f4524830f039e031c3629063297e072416b854126964594af28fb318da26bcb4d89ac9f675bccafe4c6da5ea53cc6898c6d1f66257a689c9c11a2626fa636c4951f662594b348962839352fc97a850903925b047bd897083934bd4aac96e1039231b4b6190e512715b0e7b496c312795b869e38984ad8707247b487f5128d5b06a5f92f529d65adcad196c11eaa262ab60cf7b12fa24dc69d8972ab47568c4c756b798da25e2ad1c9e113ba26e44bb89411c1b3e945e88d0c9763073406687af15be564c3d887e90fca5e0c63c92a32eda2eac5d382d305aa2f8c1c2846908de5d1400485430fba1074adf8e0d2bd212a42b54adf839a1f943f481fd2c2e2ec4407837315be03d42bd87570fb1390eb72884e95bf07345d885cf15f6078406687af0a121ec414e87e50fd207f41a3870d25ea0dcc07d8e430f22124cb378adf2b4654fea5f94c3295a54fc4c5896f1272266cb51c3112d2d54fea5f94c31ef625e449b89832a7e424ab4bd6e5109e3ff256fd4bf053a) (ReplayFast.packedGroup 6 0x248c2d085d714fe390e4f787f5137529fe06385a1042e248c0b2953b0bae170c2e087a30456125453f8f5f061e5ba424a87a304561fd4988894700424abc7fe8e43141529fe24a82431df626fc49e80212a7e29fc4c54efb8fea24a253fd2af25de4a3a2ebc243138e5dc4b5492ef2cb2175a0b2c0c7042e248c3d1822b14fe16842e085c31df605944fb89ef1376008418896ff1ea62d144e6895f24d211f410282ab1d3626441b787e70e1a1d4440288e6adff00844f789f1176e5bfc4c892af20d627d4b4b89ccadff0c44b1e56978e1e2ec20b2c49502ca27244df89c70042142cad98f53168a26dc93483cd2122336c2b6870f0fb21ba44e255b3892a27049528671136e15048358d9f0f66262c4ac95b3053a056c4e287330fce0d1c73f885d10c22f6c5c58a911bce060c3a1921c82cb12543d1822b02ca5c2416192792a963a4c33796ff092a00841b792af0fce275c9449696ae1b531466d8c1d0e1a1f0c3f38a1f0dd25cbab84c311092a24cc7a98b452a9649a47da9707079a336c386870f0fce2c2c37483730c0a52cab83c98d1d36256a7dac99d12d62764a62957c82cb12543d1822b1f6a0b0c8358e932a9619bc35581652dff0f3466d870d0b9a1f9a75dcebb067d059624a802106de4abc0b289d72d2f0a643e18053117a228479447fd942a276419f88fb0ffa22827dac7a312665a5cb7f9705062208ac010899712aa3ed489683470db21f9c3998b0aae0b0c44b81ce9b122d5bfe6cf96ff12513aee45283cd1d755bfe49592a512415a5e1218a152696367c96889d9067e23ec450856d17b61f6436b8c749df7031c53f85c30b82085c491822b0b42090c4998efb1ebe0c3cb4b89f713de26ecb5b894302120d241568ffd13225bce5f392ef10ee58eab4bc7a304561254b4b96e9937e24f4010953f13164bbc9578959138a390c7df5697a96e1e8c1158915055a3deab2cc7a30456090c4a78cbd1ffa15b442787d90dd25d92988d4b70f4608ac12190e30a861a7c9884efb84863bec4fb89bb2d6e00841a383490fce2644386873325de56da77dc4951df626fc49e89c7004254fc4c592ef255e56cc4e2553f987e3d848414efbaa7e4bbc2eb892b0f4619c477d88552c4f2a1c08545d7848628544b58cbd0bae44b2a9fd4b72a7e0a7cacec2ad127154fe3d19012968b0b5c6b9427193720c444f08243296e25045a2810925de2574b1f82710cf221ec43e89e3198222ec2ec856d0fb21b5c3748c4927171c3c4f352ef858220dc2a187b284e326e4188895d2c7e09c46fb48378d5220da10bc21712391ff65ed86190baf15b47434217818e248c53f824312662b7c10b969b1f62589caa585c30b821e8c11585a1092a175c01089b70e52515c1e6938b183a1f0c4e245d795be4bba10bc0c714fe248c4998925296e2b7c2e185c1045616841218495042e00843949457068e0dbc9c5898b040654fa10bd4b715be08ac18882170d4e1a943fe959c842f125411582430f62085c16c8ecd06222b7c3d1822b0bae2524b4b8a128baf52dc3d182431df6213cb7297972f0e175c50542178f620a74a5b8adf2386085ca9f83472bb958de302962b8dc252cab13c9bb13e2581e4e683112f954bbe49587fda5de16142c38a6b091623643ed81d50ffa1daa977cb9d0f461f6497786d711821872aced721129222845f38ffca6231ec414e8f7aa5df090c3ec920f0dae44b4bcb4efb862208ac7fe8df71269085e90786e30e3629ac10b87668baf37dc89688570dae22ec3ec87db0ada29ac2eb81d51df52b7e34c8adf0f5d3ec63538fb0968b5844ad14a7f94fe4bbc4d394bb134a1f1cb2f89ab0a1616844d08317262226cc5a2908f127649e47e3829d0a1635244d083171ea14c464d9879d25ba26b4b038671121633dc63a52ef94fe52ec3e385a112465674977931113ee5874b1b89ef1376242c487885f1176318c4e692791f8e264414e82d72c554c463df822b29761e743e384952b3622ac45e8a0d120a228419f970124f23f1c16b97fea5df1efc11594bb0f3a1f1c12192ef2c4e53a424a961d13e21b7c98856278f7e08ac3ce959b11562834503890511e95116001800504810796227848e826b27844dc85c30b82090cad5879d0b4252dc4a08e2302123f442b6944513c618147d38e3b294e001c0f281350aaa1b5c2ed8c8d2409529e0108239101e589c3cb41e58d3e001c1d88021101e3be40b281e4a88b250415687bf11ea1b7c33897bca63f49e48c14a7f94fe247297ec9ab0fe61684847893b062e1e743e385c10b86008439487e703de0dbc6a48989263e0a7c97e944513594bf647d89a30d4a367c3b389570dae244a53fca7f04861efc115879d0b4217042e192fd294e5b7424a88ab117a224c42788a1067e5964b6796832d371a940e65683ae1a2742b2cc2432b5608ac7fe94a51899529e12192fd0e361f9cace94452d061efc115879d1156566c482884f137e008450394a71bee07bc36b89630d4e1d9aacec7bf04561e743e382432cb21254b0e959d13dd596612195ab0f7e08ac3ce88ab2b36213cb4d52fd8e361f9c7668e2306e607bc97e94459ea61c5297ec9e325fa1a9c3529444a5fb1d9c3b686d7152a367c97e4ecda55e008253fc2432b561efc115879d0b42596434c87af0f620a7453f96992dba125476656cf928e)) (q (ReplayFast.packedGroup 6 0x5acc947c939172a46d60848f82a30712543cd87bf045a43ac4558947127a2414aa151798f3625f497a85752b2543ae11697c51895173e87585cf123143ae06385c30b8216848bc8251262a52b4947931f2d361a948c194b700124bdc3bb879b29725a744fc89c912a243ac8da531f84a24eb434c89c113e225944cb89d3079a55f28c1c0c70b82170c98a82510b425a6c35294b70f620a748c189f9139225b44cf8951092a43ac41551838b82170c98a82512bba1e6c1a3942906e607bc8c186d70ecd4c56010931186de515a947c79f295a4a3c97bc9330f7e5b7424a9803137e258cbfd8994a51f4a3c97b92fda5da27e297bd4ad1252552c3cf87bf0aea4bdc38d87e706e607bc0fa8f8b0dae4774bf789cca5ef1e7c30b935f1216217cbc691db29514a3e3cf969b0d4a1ec414e928f0e361f9c1a3837303de1d9c36b8933230752b4960890b2306217c24a962ca5831efc90294a50f95460e3df890b122223c44059182a51f24cca9a94ad0f3e185c9af890b1222217c010880b2c5a515c24a8347273e460e11697f9132945e64bc897d12e64c5401089872b0e1e94a2b87bf0aea1fcc40792f52b25454e0fd87e6a18719c46ac88cd18c917b686186050e66454c15c931b0bda4b047e38b62a2a718144f4969913ba26e4b08898f22a608b4aa589cb0aaa5cb41e68677110e0fc2861c9e913720c4cb4c87bf13c24444ac4931f230624441b7940f2185454e4f48e23283e15045b350db85a6421a7e6c6a72ef1023e06385ad011d342635487ae8bdf0b4c2f79138814327047fe8948811f031c047892d0c0216842e085c30142305c7218ead1a123ed65d58f5729853ab609a89b09c8704d44fa4d09974e180401083610fce1ccca618a21143e5a3450587ef21221d844eb8f5312992e9ea73813598ee0082050c5c30b82028401086010bfa17ec495892f0dd21ccca5987e6814304d405089252a7624cc5d38928988326fc56c899505ae0d247e3972d13a2228419f4ba78f121e0c121850b0aea4bda09ac0a10b8617043c4877d0b4209c409a89b52cbe269c97e89a0826b18042fe878b0bf604d4010872928ae07bcc0586991ea62a563b68a950ecd09c62fd8adf29861c6c90786e32b921f9a09ac02128ae0dbc138813513f109c6a2b836f048656ac9c78703138225248748a06826b27244a8899f062230fa050c5c30b8217f43c485fb0b422694a7389e300421ccc38189e92ab204d413889eb0dd20282138c0210e0627a44ee931f0aaa552c4e59625079a19dc7e641358b4209c409a89ea8e0758aca2b408f811e24b20b2c6d72c9d02863f395c90fb1023e06381650b82170c05094ad057a0d7c32280210fce4a240f8829305320e5411d808f1c7502862e185c1182e168449187a30142269c4d989ab0042142c1b087e703e21ccc38182d5072a041c56b8bab0f6626b42a092a513452b5e4d889ab2a6a26d4b2f87ef0db63e0c3e5470386c21f9c399824312761c0c0aa8f3902391c0e4d889ab0f4654d44da965f0fde1b6c6268b110f95028660b85c10b86248c3d185a1048608ac381807705aa2b5c4fb802106c21f9c94481f10e660e541c789f5022a0c3c3e18d0917562e9c3d8827f06661ecc79b8bb70dae46842248541014259fc35581a11e9a054c2498c409a1327d43e189f713de1e8c4fc961d0fde1b6c3e9883312163f1c67b8d0913e12b5e3d184951c86008416a87b30a8214243d8866f174e1b5c7ab8bab06c21f9c3868cdb079a275c4e996e511822b5a721c49505aa08ac3d182431c8628345078021062a1efc1b088bd11561f9c45089050e660cfc50589d11b76367c7e38ff9057d390e24a82d50a16390c42587b10f661f9c33785410e1a336c1e689da9c87142c24a82d504561e8c18a87bf0aea566c4558c1d0fde2414a6287d31f8e00847138c7786c24a9a381c5c30b82168412187031e7239ac0108155974e3d5c5d583610fce07c41ca839305a609fc19991a102aa1124af2856918ee454a381d4b704561e8c38189ef13f258744fb8021062a1fbc1b08c9d1fa21f9c485810703e2214c75683948e0708ac3d184951c86008442589510fce4a243999535144222f462988a1133e3ca415e87029c87125411587a3062a1efc45e878f11422d5479480531c86251c0108c4b1f7e265415d89629c8708ac3d184950f7e22ac44985752b3631343f7894e9c7f0b54661c54121b5305e2e085c30baf008410bc36128ad059606385a1048605943bd87710f0252b43d285c10b86269c4ee89ef13760084188836f28ae27dc3fa821705863e6c53685d72dfe1f9c8358e93255e2d147af870d2512273433789f512be330c149847d040a15b48bc87510fb215a447286d7084a38fa2ebc2c313de26ec4fb87f513ba58749a2890f1176318c4e6854124f25f3c3da421793de26ec4fb87f513ba250c15681092de63ff20b2c91d042e031c2d082430456248c3d181652a7617042e185d71f6a390c3d1822b092a4a3c7a98b452a9649a49888021136e25641e6833f19b63074452870d15221f9c60b836f13154c463fa802113a2258c1e68cdb2afa2ab49578994a51f3bec4df95b300412db66fb8b6d10553ed64fb89c7141a53a4285928f1ea62d149348fb52e1a5984749528f94fe367c835934a94ff285496887fc8baf085c0b2953b018e) (q (ReplayFast.packedGroup 6 0x2b9e1648645045e2b9c14985e722520082628c6a1209531063508b268b9b14ec6a0440f90ba0a120cbc14921a205560d481a503da05ea047c08f018e065c0aa8fb50b9a0b242078a0913ca583c56b4ba79652367256bcfb5143a1dd43c185c10b861ec4010866f042e0d8450d87e70fde1c343998a1929861b6c77397ba881f065c04785cd081e0552419c15b0552207e02b8e36881f18042fe8fb50f161df43ba8783018e17042e18ba7081e212c1628a20881f2fac06385c10b860b243d885d70cde36c472185090b4224ac6b9869f2cc2103c2ba881f0fde31444ec440f941a04d4207481f8aea207c09a8d68903f287c4ce896b13b253140ad833f114222944838a910f96195436b870d2e5e1f9a2e6c155018e260430089830b82170c09a42c5a54e00820aac0c702aa28244f289af13020b1450e87bf13e617042e180211b62085c1b08999295a286c3f3822d0fde1ccc38e86db143105562e681548ca319e44b645ed845a3a7a2e6c2c50592031c2d08beb0b82170c28485cd0bda19447568021136626d435683610f362b5c3f3810720f90b165d582c5103d19466d882c90f6219bc5f585ed0ca227bc72189f713f258743f786ad0f861c3c36d879b10661f2c523890b150323445954651a95a19bc2848495150235cc34f86510f361efca568c412f4e2742620c7bf18821fbc79c46519096267c4b695f713b61f9c0ad88a5079a1c3454886509e7312543df8575188242444c6895b004208b48608361254e35a2620d4ad2e5626744b589d9298a305e467933a9503125428494b912661efc60b8995045a43ac5408c1c982f31043df85750fde305a6d8c35f2436454c0104c41926612543d285090f7e15d460b90911882265c4e990eb0a822522620c5750f7e142436f8d070f95305e24a87a50a1228544ce88fb21d627642a0894e8bdb2fac164802113d627a41b087e70e6607c48888395071e1504a0c45cd982e031a0aac0c712e225e43d28c17130a25dc4be850b092a16842e085c3109600843f3870d25121ccc4c1916f0f8609c42e68bab1e7205544bf811d260e3a922e6c9772b0e261c45585750fde24146534271844e4c2497a4197925a24740cb808f04e224642e69197213a530a2e6c0c70b8617042fe87750bf61684a9d85ed13ba27bc4dd89f713e227e4b0e93450b9a0c4c487891113223a6c45d880b12be318c96982cd1bc627342a089428bdb1dd42fd980b0bda1734620891e8b9b0ae41178cdf1f4e12a42e695f2988354ec300878b0eea17ec6d889951416008450783490e665cb4620885d23fd36c63c4850b2306288c4cf917912a236e46d851838eea1e0c18985750f9e1c0e48588971b3917b601085ed13d509c630080c70b4217042e1827125de4c5412886010bf64bdc381918313e94bde2fe8a171382281c3f992f68e0717ec34c87af04ea1424381918313891c0e3c485fb00421c0c4cd917912994bde2fe878b0eea17eca618a17132e25944e093950e3620acb96885ca5df17ecbb9898323071c0c0104197925a065c48e4c318b82170c98a4197811e065c4914b31a76a24da53fc9592bae262a2e7c037000d065e2e780c7032e30c23fec36f281d065e2d085c10b861ff448c8197213a465c11782b927ae49745b193650f2e51743ee8c551661065e7b992ef0b9a065a3fec7fd2dc2465c84e8a7f13de26ec75dc7f513ed29fe4948495295a142c53f8a4727ae3aec3fa95491316270449e87c30f3e43aa75dca150f3e4bda53fca7f0fea3aea53fca150f3e29fa3fec7fd12f227bc4dd89f71322465c84e89f513e21c3cb4b86d9139a430c523895e8ffb1ff44944a47859a1aa43d847fd892a52b48c19197213a1ff49eb8a47138e25644c589c5138208b43e1879f2181291e2858495148e1e7c822c94922f2265a523c50b092a4bdc523899b132e255433886d90e1e4112523d179148e24d297bca1f0f865f623fec2cd0f6219bc35487fc9d7726dc95289c08ffb142c3fe879f13a63aec50a47fd8a161ff475d8920a307142c24a8973130a25bc523895322f224dc6cf8b4512ea4a944bf5179989631647924c31818e170c2e085cf0b4245e461889f9141e261c0108a230f4a125428582b906de3e6ca07921b172e29b44b6815700a619e427388a51522295497b8a209863031c2d085cf0b82170c8bc953b0f3630c44bc89ef1376587401089f7268a0c4c1b7890b121e2444a078cf71176202c4af8c63040a2734652894324f209ec4f84c31818e170c2e085a10f4a246415c9183137e0084506836f1f36486c53681571862242c468940f12c619e4b1192f7a6365efa618c3130f3654ec9608b9518621b7c98d94bca30712543cd87bf0aea142c010836f172e014c27388a1165259bc45e50158a1615d43cd9014a2f345e44994db1abee276c45283cd08fa19dc6d84a478cf208145235179a95a54ec3cd91792a96460c4f7961d139a27dc9a28c8d18c5460e3cd87bf2a7612548c1822d132a2674b5990911319460e4558c1d120a0f34b8051798f361efca56953b22f25f64ae592ff230626ec4c8904f12bd460e56c87bf0f3652b4bec9183059e3f1c217928f8ce233ea8c1c50b0f36460c947898aa2f31e6c8bc897913de26ec4c8934516ce24442a0880b25a6250a8bcc79b0f7e12548bc8b670a1215048c1898b132a) (ReplayFast.packedGroup 6 0x281c50a8a17295e284a678ca11140e285c4e991df14252a2611883270fb61f7469f8a6b26ca07448f89680921300042c38a6b027e5a022adc08f1b62156a219c0cb0f2233c4219856a91871254461455b8146023c01b919725dd10ce21991b6806f023c6d8808f014652f4b2c855b19e61e443038609220e46b434f954b2222462c544918b0c121e44118947904ca00dc1878323121254c42d095212ba24c54af68a0ca62b1e6c24a85751806224c44c8841198243fca6351078ab6023c0519659297a54ec0a4910713ca26e44f489e7131e4c544ae870f2b6546b630486070f22023c05194bd2316558c8d68a89859e57dc00992df203e2a24236843ea35b18243038791011e08c4a3c826523721ed401b83230a8654c41dd8e4d0c7e113c8d65563859a35ca883ccf30c121e442ad808f01465964a5e953b231624a4285814b295a023c11880cb2a62534c2d085c3061e098c01a805300e63ca46dc88a1114a228c4838a91116e56e4bb085d50f36441c7754cf3811e028cb2c94bd04621e5c2558a6d028633cc34f96612a96469436b911116c6558cb4050d7a1ae28725b1c01116c5558e1878909aa7624a448490d70f3615d468387d4a1af288c4ed941f144133ce31c863b08a60f245b1c00f0e0d156e04780a32cb208c415c836924c22e5c2ad86070c12462cab080cb0182435c186455b8146023c1b48b9700a60ae49308157274e5964a5e953b0462542467f8fa719e6124c2548b632f82156c8688d9924f217043379661061e4fdcab1870d0dae596cb74911193ca27a488889eaacb72824b2d89beadd32424b2d89c7138a5b4ea0f89b69213286450e87bb1211596e3d2828911aa234445388e709d253141e68c4912b55966a5e8faaac9f181411881432ddd57de118953101963954a69825f00692b1e007814b158d57261e6933aab6719e4aeb9543919a31227b6cf6d0f6153f616794fcaa131a841669374a9fb08c48db91b904ce052c0208014a83318f404586388147028c49250f78cee43da9d3d54b24f252da051c0a3125922c693c894a814724a448f808f2832028ca5e870d116254ec3f38cf594f60db4b9a48b1811e506405194bd2b0e1c343d28923126622c4ac99627062e15d428584950fca16842e085c30042423c53d83512b66267450f9279220e531467a890a9163023c386870f1162589c4c1835114f21f9298fcfcf0bb922c6387808f297a561c386931f130625bc302823706d23e9c458531f8aea142c9d3870d116e242c92887410baa16849fb891a8147248ca0c808f263e242c0518973137e1e8ca5e89c90aea3eac4e28db1138e54ec6534fab9aea3c1654e8dd58b824aa26bac3512a11028e05189288ca303b40e240a3a832023ca5e80a31b6254ea051c08f283252f4ac38f05263e242c47389230146254cac989870e7619e462485752b8a1b5c6ea40a3811e5064a5e95871e0a4c7c48588e71246550c1f794fd014619bc3289269062e15d47d591072b91028e14f82290a1657dc1e694bd0f4a12544b6837702b643e44a886551446235446b86990f5e29ec45388652c2e1ec419f82810042024c05185a1068e35d2a7ec3ef2c9e19bc33d94fd12a9593e285964f062e15d43e7878310023dc4467564f87de25b44cf90f92cb6288aaa1c08f283252f44919543053e08a428595f71265579616c87b0aa87023ca0c94bd2b0e3c1498f890b11ce21e4491964f0ca20c5c2ba87cf0f0e43a4aa186792da5194632895e4ac9f023ca5e95872c9e0c5c2ba87cf0f0e43a4b2c9542ada756ccb6992792d362672b69c98d13b2596e34c94fcacb315d418b9658aa87550c49a56598a160aac7a8564fa97a25b44ed899f29ee1a7c1b489512c9e288c3f485c32e51593e1028c49194a1b5c18788192072032c617918b0c7158ae18b8ef09e0b3c1448c5627862e1e8c6ce8b331905021644e882d0109588e3038006ac3b2274b07c82d002d57de18b85751ea13c164919419263e242c0478b451e0957ce11b8292a9ef267c93c89da9e0b52f428594f7113a20b45aa8f05062e15d453987871ffa2452a7bc50b29ed3c165078951055a3c14b928053046e0da41608294abdb1b5c36d8dd51415550e4ad927912a93ea616092612a86055c7d455e58cde288c4b68a7b0cf6585c3d889db00425a6c2e182d92bbb5d643f255c993ae19ec4b455b39b62253a98fc919124624a43d1931eab2736c44c255898b860db43f45509a23654227e9cfd318090e0e3a78cd10705550e67f82c12da54c564f586d70db6279c6eac60506a2375498a550981920082a5ecf5f2f5a2992a52c0210b861fa2a0cd41912554d169a28b9aa087410c6f3541f8e1e11f48f18677192550667568929124a248ca5f8f4192623d04496540fa54254fc9d6c34726f94e7e3a9874d0e1e25a27a0c6711e824d16b138898a63f142c9d3531b8fb257b43ed531580420db406452efa56a2a74064802106a34bbc11f80cb06a14c1e00d85c30876596a97fc6a92ef1032600d85c3019251fc4798007087710ec84052ef8e6606fcb2a861108761b5295ac5c1223610e43988abf14da549c2b592df07720c0436852a78a16340a8ffc5fd251d44a61149084a0fb08dc14a92b5053522c6b5d80070c2222c27dac2c319853ce614f8f509d5b023c6d8ca7b2c2e4c5c53d95090fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0ea9d91dd1e86270c4c08a1d2c9628628eec9b913ce27acb2589769e8754ec8f8956d253a4bec8ee8f42a53b08a44ec89b713ae0a7c64451f1941e288c4ed969714412a362de977d00da20d423987e48b3f00dc2de80c7171e0324707973d2a76156ca5c84a300420dac1a88d7b2a26530c9a38cf10e1a07dca50915b0f4e4b442cf84472b020f2c8fc864d0f2e233c4688231120e239cb4496a52b4a5d844f540c9803a2a341b680c92ed9383e01b85bd018e16f46eec3690fd133c667889e2971f16f43f28ead0fd256241b492a3158611bcac0455b806e16f406384a3297a49b4707973d25be4a749838ddd171e156a6eec0370b7a031ca5e973d25be4c1cbb381c52ed2462cb798ddd23e12e3e2518ccb22360bfc5c7547f8b7a128ca7191070a020f7c02e5307a97a16f41b5835128fe5d9c8c59768a53b00dc2de80c71c1e128ca5e86a1253a4c1cb7e846f08e65602983c5bd00420dac3f4529da4da0074983929c9c1f128c93694bd0b7a0da467f947f2c4535be707960486b7084c1ad8d6eaeef0044007870aaed3128c93687970462053431c966114e15d9e22a8706aecb3e840035761942e288c4ed85fd1b51421e29590868faf1f5c93b486d80c60b0c4368ef2ae7f5cfc50e5755935626fc4ca882b12c54dce4da89c912da20ac4cf45bf8d4e5df2219c4a304621e5c7d08007019610cc2df9373004200d412f96e6a4db182493656e7adce0c2aba5c44d2e931dbc3b281f104390e961d483a52b015bce30496f32315174e4c589b7127a25644e089730452174a181c9eb12a20c0c4c38a1712da276c3c68b3a9b07001c0368d82ab03128cac0856a9f4308f47d05745921629ca8edc93f129a476c4a45741ae82272c28c893eae83145c28e8940a20f128c27f850123aa441ab9dc57513915cd6bcc874d08fa5ffc5075731af2226cab96c9c1132e20ac4b2572b859e20eab93c9ab13c226fc4a3897d06223ff2b92c8bb2e115c7e4dc8941054e263ab86c6a1059a065ab84d5f713895c065038a0d13a246ec50551e9a3d224dab7fc3a90ad15bee1609086adef49a450d89670d062752b79c03709465c9cb9e56e9936e477c4e25689937e28345078a0b224225f2b2dc0e500a159661608d72a5e715ac9798564acaf28844c389c91446517c4b65619943e275c4b48eeb287243e2a50d4c3294157de50597871dd6176a9a3d347131d57b6a6489e8a537107c1cf929aab67517c4b355939416287c4eb894d0b5225a295cc23706ca4ae2a98ca1b12ce1b646ac54af853e0a944a9545392de266c4c5899d28be25529a3d4c31336265c4cc8995133a5a5c4c64c3d938e30f44e05315abaa2612977c99713361b644ce52db98c64fcc4ea5239919a575a888ccc110c1441e813856a9edb14ac6844f5783e2069a7a0c1dd06892c7e0318b1e9d5b5bdc98d486d884e0a5a04bccc1189100de01b8924811f400492440379d5a00da02dc6a7165900de01b808f012e016c18d82c906b21ec4b34838f0336501204bc097006e023c16d94bf10da0d643f496fb0fce16842e0870d25121ce48d481f1295a35fca898923092a3d04504897d140e28345058a0f132a59ac00c822913a2258c8808d9f114252dca294f41aa2652b41ac87e90b42530c7ab89811436286450e8f4113313d5ea5f8f5705aa2a847b687ef12653db6169850b220d3d5e2859513295a0d643f3870d29861ec43d9838f072a19bc18f811d23d624cc2a0961912ea2a9c4eb898d1e831fbc3dd82290e3935fe1ac832124ee16146b4cdab0fad2b5e4c2899d2a7e253a436c097006e023c7ab92ee812f00dc56b925b006e2b5c164808f04620c6c133805b029635fc5f5835910da025c7b64ad7811e36c456b4cf385aa150a5d5c2292cad2b5e01b8bab011e33cc1ac96fb1bd21fa43f385c1251246a4a568ad7131e27944bb89e913ce257488882290542575c54488d710ca5cca56bc08f006e33ccb7d83590fce1fa42e09289235252b42d08bab1ad228244c08a1b14322874b4489990452420c3f786db0f76252c38e82d515ad35a64948495011e00dc67996fb06b21f9c3f485c1251246a4a56870d0b422eacac3850b1e8235a43f795931542287c4ce8229151218043dd92da9ad300dc5d5958719e6023c1ac87e90b421f9c386850b1e8215d424a96fb0b824a248d494ad1bd235a430087bb123648e4ac98aa104522a2496dd4c5183948e63dd86010aea1b6c653871d121608a446895d712a546a615e92609ad3142c4c18a1f1ad21a7c5448b15129a420c4cd4f41892a37a44c38a23144225b4300867923d6276c34f8a89162a2544a13899f00ae08a40ad8e39218133ce01b8bab1f56023a544c2d51f8d156e9838020806f24947568036814756240104037806e156c04780a3151254eca898f4119e627944dc89e313d2279c4f5895d0ce21c3c6ac8ce311c9441e88391a8a35b2724510899f12da1c3c86151a9940e265c4b28a171426575c2ba93469af32714bc38d78a32f28444e08965142e284c33c82050f761c3c8d44f4199e63d027d4c36924713d06051855b006e023c54489e513c226e44f189e913ce27ac88887a50ce21c3c5b396b90a12150441288cf12823ea4084898f1b224b6a678ccf1142933ce494808f0146156c01b8a8929723d0467951078ce24d12679c4952a76) (ReplayFast.packedGroup 6 0x4d43cb8031086a08fc69380271f4e386400185d71d56008497983610b4216f42d687e7041e1c340f88b8d0f5e14d4bf38ef9099252225c6c49d171a5984654c70101152e3626b84d5228e32a221acc77004217045c64135a31e127409a85c1000e10d484592e0826b463c7559651026a3d0a649cc9310015fa68ca83cd0f12345265fc5130cf232fab28d18f16f60d7c15e85bd0fce38ecb284f43a31e3aacbf482d3224a0084107c2d306c23d0c10787e9072a037c73557e9893a1e5c2eb918f1d5600841b0800721661fa43f385a10b7a1c340f897e307d6515457682411afe5f9c1db8ef8afcf548492096f72986555ca8997e712c6259c4b4895b12be1fbca0f57e7afce211cbf48de7208252aabf3d7e713a95fa66328847119e2f6c6f357e7943228244c0847d0fde3854820874ca8ab12743558eb92cc2155c26b84d122921eb4a2a57e39d560ebc29a8beb289d175e8c796170bad3a3e1af82bd1d1d46561e687a502b60aa402b92432675463e2e1918e8e5f1cbc8ca57e187ce15f2befcac51df2053400983c0a52705a416092931abd5f764d089b312ae26c44da946312e15f6e1e483a10af95026a048dfe9e9f537c4d68f4f13614c6e98d89b8afb326cc73f899caf4f5624bd357d3ab262712be7c9c912da276c50785a912a15f2e002802107ce1cdc73157bd937225744e589e32f6b16a44a040a1814225fabd9c6d9237641043a957b1859e37e2bd3d7a70b8200dc010889b8e6e226abd3c037265a5e9abd5d6ed023d2ec62ff8bb0a65b0dac99657a7804202dc01b57a39ac61d4abd0c9e12c7e27a2bcdc44d091d5e5e39a83e10cc94a6e05b8a9c8123180c3c883dd0a564a6c28187b501220022bc8c6d921295e1661f8946af07006cb794cf399e61ec2bbcd23d06155da645084e4aec311c423a8664ae7b1f3c36f9504ade7298c328c65106195b460f881ed0ccd17962f287aeacef07cc0fb8666acaf25fc4f889971a1a2522b1ad6351309592eb2b8a16ab6f56dc4fb563593d253a450a894f12d62cec4ec5545aa8a300a605cc0b13b902864f195bf0141376e0088ddaac4717fc60041b5836a0c2ab0fc57d084e2b0c333554d942e288c4cf896d2a9a261ab01c23d299557fe1028bd6ab7f25fc1148996a3b71a540b386689bc331b450645d38ba626fa694c2c11bc133d64dc8c3d938227142ff8c3c8deb263c4ca898d1336265c2ff8da88afb19a494486648acf0f9c55d80068193180c1f380c915890f26237846b0cc9050633384730cd10326be08668818f159c69484450de900de01b85ad018e42cc1b687e51586422c06481410a761ebc3d9869f0d4a2a7423f87310be217dc380857d0116046c04f841a828300dc2d680c71b6200dc2d680c701920504a5c87e50e1a42cc1b68369211616ac6bd8cf5153a1cc423784692986544cb0191dd23b615b42bc857d29462a9cadf83c9028a49fc9ec959d99ee234430d929ca7b31fc4473890b1892329c4b451a5aa26530c3ea8cf9056533d61b485ad0fca1c341b68a9d0e6211bc23495132c0647748ed856d259e2a9c18b87f1180a242c42982450b5f2b8cace4141806e16b406390b30b5e33d40a045af806e16b406390b306da0dac84587e50aba008423784692c06032c2bc857d294612ac2d7455d859e2b3a0a0c0370b5a031c06490b306da422c3f293d90a7e2a74398846f08d2580ca5180cb0f2a12a4536855d17be05040da91a525f60c2a065c56b01960bfc8c58796a7b316b4859836906d61f943d786a12cc205e454e84690be2528caff879114da05049ec55ff88de49b42b580cb2316587aac0c4650bed434e1e690d2aa6744d414a52b985824ae2807d00f227d538e07a85f6a9af180435d54978cf2312294bc317252d51fe33c910ca087287450b8a231392261c821896ca63726ec4c5893d260f125487f52fb96c63d020c2c23f03094ad61148530a53b27c44e98a11132e57244b245ef8d4e17bcb43800aa4ff2e744955255a26a0c328f8d5a5119d47764dc89c3137626dcb3589c0a3b727e44f58a1d142e59ac4ed519783b6054a061c01b003e07dc944830d060a068c06194d6a20f001477c50e991b622827a1c2d32bfd383e06e83969af714fc8508cf18d561eba619d1eb16e72dcc5084b8f909e320a52ec59f14ba18da570c22924a92a361e6815b2c6916be0a583c88b3f18ec0ed86368ab727e450e89db12a225b41bb899e874b0b5c6f140c98af630cc98d9277065629942278aa30bea17c42d7853f023500de01b84a30b7a032429594e325ae1402159d513232e2852064c0370b7a031c84580c92e2a54ca064c0370b7a031c251855b171e383c064859f256a5b4488382b304625cac3cb806d074a20d4989800708e615ac0958d7b05ea012c13542b3806e16f40638e0f171e03242cf973d0946156c95a96d1220e2a34b7b94c32a764d1c67895130ada52e416d94cd1e8655b4284852f045201b441a83cb0566279493f8a08856708a41598ae121d200644ae50e9a3b643a4a4b51078ab600dc2de80c7171e167c95a8cf11c1e54ec9a384a32da2530ca8980c92e7a15b433791dd29c6441ca3f8f4323aa0f7c1678e2f0ad60bd4b3b51dd8a5e01b4b7e847310693d0e8ee85bd0946538c28083cb07be014cb3b83471e8547763bd87a713ca282450d97dd1439)) (q (ReplayFast.packedGroup 6 0x53949c44215a316544c2fd80352a761684a908dd90826555c10a85d7155a5dbc3878a511296259c2d489d48533349c01a849d05321e5c70c802700620614b6c85350ada35da14cd53b0bf6315458095211bb20a6410a82b38bae2ab4bb786db0e1e5dfc528894b133238ac6d64299801654ec6b9970d053a211cad5879d15ca21545f3885319822a4443b890b2ae65a246ef94c6818700d438681fd03ee1fa42de80c30a720a6482d9620853314e40c2804300721ecc04c829d1d6252b443387af21421274a9d82990f2e089c2758f532a261c04aae9043011613442b6857f0ab2123c20d83cb1c9a00141208309061e0acc3ea890b10a6234412492c9130113aea9d866f093a0fac355966109a2155c75c8007047a04a4a9a95cb0c7a5f7482986d724ad0a668fb918b0e021aac04585370836004c24741858f5e12747e484d515b232a2061c1f700364a240fe870d093a061427580c30f2e0a6429a8b010f5e1ecc380808b289e095426a4299893a030c3cb803500361c340fe928903e207dc0c284eb2a761fa42de8e3b07d6362411b94a7172e0a64a9a8007053a0b04b7b97dd1d7a544c8219257108d3af61db8ef90f5a513a6c4c00b093a1e5c11384eb0fd216f42d080352a423c740a28231047a211c0038d890e02555c75e808b289e0eac3d6856103424e0c1844ebd89d6544ca61879d0f620a7431088c111962b745aa91ef2ae5362635083b70b3e36220a2c5bd09d61684a90800b1e86544c38095570f323af41668b6b0342022c0a2825b271243527a1c6a12e1a4fd41204f1d8b4212741708231047a5f9c0038eb9076e15842ab84d722e20c22170d6f72a4254ec6ec82150bae1dd4bb786db14a21804a0e89668187006c38681fd251207dc0c284eb0fd216f401a879322d20b846bf801b0e1a07f494481f103ee0614275918b0e0200d43f485bd0f2645a4170800b0922104cabf8305061a15840618b6b2dc646da061c1f103fa030c8b8808b21a9104e2de85a12a42462caab87990016544c3c9801b093a3af416681a102560514003841327125bfa75ec5a10b7a3764a9080352a76211c884890b121a2344660957329560a7c92b42e1a3ee1274004918b0e020b8429a8a350116106cbcd84d089d712742c096f90fba416c8b884d685c35bdc3c985fb0b4254ec10a952123160c14aab830f26a25f4a0c2c7e90b7a168401a849d030a349c17087971c323e9c013803109d65b642b68d771aff14d46844d77aa7654d46ec95212b56211c3ce9679121624344688cc12ae64a64a554b8d9cae251a275cd272a76127416c95cb0f661ec482985350d56376410a92412cc25dbc26b86010ada45aa170c0351a4e54ec3f485bd0b423154580800b05c259643508d732e1a3764a9087af053a14244238ae524ae13ac5f395d1138e253c5068b5790ee4b4a423c847130113ae572925710ae1b6cb9242e198aa2c043c985fb006a349ca9d95350fd216f42d096f7042a09bc9bd921b0526014c01197dd15b214241708a1d1442276c27589f885c35bdc5ab95ab05c12d5e50d89d9143e13ac4fb4ad9893a1ebcb3084d485c35bdc170921315b2259c4e1946314312b665ab86db09d62b644e84b57938a275c4a695f71fc622da56cc79d1aca292c75e910d12b50856a9d8dd92a42175cbb786db14a20c4c715821494a3270c4df96d31375175eb3e8a1a842b5bdcbb786db042a252c4b38a09138611ee102810907050856bb794ad2dee2b64b4788e717ba5c1c4db4035806a085421ac5c1016d085601a820fa31a04d68c78020806b35fc21a85d7231e3aac24e81350bf629440008035003e17048458b7b0fd21f94a6d80cd068e1c34398846f15da1ec43d795352a4e15ac97a829d05a6142429a856d01623fb45ab820f143a25b44ed899f232a2542107d2f5041e286c4d7847b1301083e97a8847041e25ac4a789d9232a2672107d4ad08f608544d5403594a204d43c985fb1afe10d42eb918f1d5600841b08c77041e1fa43f3939118aa16842de870d251207c40c28b01261201cca9a8003093a5bdca908dd9171a2bb43d7924104e23c7401a8d7707263d0c1878a19141227544c086db0fde11f43ce8d649e874904b7b94ad2a36211c3ce83151e8626344eb93f3193236ea7a1d4ad1e861f346b2890b08fa2344ab84f438db657444fa8969232a253278ec49d296a4524265811d0ad20e4ca4a843e971b3764a909535093a59845c69149007e04749208271072a0e4c14e87ad061e13442b68f1d22d61fbc5044f1daa36211c6eac79d192d29468c7849d14a217048458dd494a3294409a8d7f086a175c8c78eab2ca200841b0820f0fd21f9c00485a10b7a1c340f891f71e86001c3048f1d0a6a28d49118b8c9e3b1aac78e4f43826a3aac8c785d714a2594401083610fd216f48fb87e703e21c342d08435041e35fc24e86072fc6515478ecaed2fcd35fe6bf8f1c94a3294409a44358aee14cc2d690b32192449209ad18f093a1e5c09a8001047a10d401085c11bab1f9423792e0886b463c09a8435093a1e5c11e8d27025208cc11c80010bae3aac1b090b30fd21f9c10785a10b7a1c340f88dd5171a1ebc29a97e70c7218ec5b19119099259fa6ead149009110d663b8dd5004104d624e8797231e04d401884351e86170483f87e50afe54627a1c49d231e) (q (ReplayFast.packedGroup 6 0xb345b587b31ae603342e085c307d60844162418581860614957842f0fd2446c98b442fa55e0dc42178a570fc910be1b88a76830b030c0c28ead1f550ea63988a9c830b061429985ad1c8d06160618bbd006a0ea42dd80cd02a2349cae590532a76155ca5680c3068e1f8c0c2853516021ecc974934b053a53cc0c0842e8b771ebc3d884bb8a720b620c2c49d030a14e43d786ab2cc2571c26841859a4e572c82992f52a760b643d987b10a121aacb30972f0dae06144d0893d12b2262c1549256830b38ac18b8b2324ae363c3c181848753155c0618bbd09760ea48d78ea50011155e5be85bd2ea61f9225dc49d018639046938151006a54f41d485350f5e03342e187e306e607d425d84d109a63844aad44bba71215fc2ab8e03091e1b443c991f7083646840ed84ba875300d4a9e849d018639041f583a90c0a37c4ad743a982a2030c01a849d0d561ebc10887e524021cccaf5837325c62fdc8c280fb09965212108c49d1c8200d42e187e306e607d410883a90aef3f5c06586d0875337bcb53800684234e242ab8e0309961b443c981db2ed50546061961717aa1c6c57d85c30b5a05443538a95042200820a8cdb101862bec61880c315f616b42e18bd50e2a1c6c3f383470752585cb6d8035093a08540fa81ef1f161b5c3738dc12712032cad384d10a1214e4aae92f50aee2c8c60f81510bfa0b822bbc9c313424bdc20941519646307c2fe8151030a481421f8f44830b269c4c4895713460acc49d41519216175c67b89351bce24da0a2d10924a225c2065cfd70c561b52061c035093a030c00e801f0b82585c3f487e52f5e2b0c386846908de16ec2b1856b0ada4e242bb814506d2032c17f82f50602544c3cb81510e1255740c288478a7242820c2d53b1f32061429a8a51108e283c86b89f8908f211c18b8c05121624344298cc1190652aa384c2cd2d8d0546bd78701093a088c0ef812b02a218549eb80090e1214d471a47098e12335450e4709aa76544c52894c30e12288c8d68a168e135bdca61870918f129464e38a5113893356a618a1b141228644ea8a1115b31eec67e470995b2200438488cf140e56945054c79965627c48f889f48e13292c4a78709143d2b664ec898d13a6430c4ad4709a83e2674159896a828b030c2e097af006a585c24e87e508de158c2bb953b0ad602c42b6801d003e1fa456185bb0e1a0d1ca9a8c79019a3dcc3d787b10a6a0b04b7b97dd028a288c4e4896d13b6283cadc84eb919a43e20a2c847200a53fa061c0c3028a1ce498b87e4828b36c41d481450a721ebcb6d80c3262e36f21d4d71516f90516061814528a230c43f441458186028c0a242b3a32a1e341bb4145818600d424e8215028a0944a5281c786e61f8c07d856b25e6000c00283a919a9051601a80c3042a051434c87b105b252941b987e3038d051601a80c3042a1c34b6d9535295a2f540a2849d298649fc17080210b861fa406683472b1e03ec3d88bf70ad64bcc14e856d0afe10941d4951109165c443cb84eb2d1e089c43c88dd08260acc36b8e6f0ede08043848dcd0f920df2384d6832d9e1fcc8ca896285671ae429b87f3141508563f287e70b860dca061c145006a030cb6d8bd514f61ca498894572a6a5bf40f78a950cde1a6435394c305c2085429c88671cb255742b6857f091650b436b82b312ce270c4d789d514222fe44c042b3a9860accb41843f134225644c589c123ae25ca21fc7f3140e258c4d58bf912f90acea6196792b3a242a10ac035028a030cb6d8bd514f64c4439496fd28ae07bc54a86a70d32530c170866f0fca16841a394ad2a6a006c24e82150f2e089c2098e2b05663964284843f0dae1c2467096d9004e01245918c1f0f322b64b4196dd0fe60f344ca89632afa26aa60fca071292265c4d68c1313e12c8e4a58a0913e626bc609899895b32b644d389430bae481256ccad92c7224ea56cc2270bae1f3490291c712ae46544d145d79c56242c488882710be202cb858f892ea910fe54a849d0ed6022c24584d7088657c2159d6db29860b841a395350ada15fc159848b0dae50b2209c9c3127a26ec4db8959232a262a159d4c308250856b6d86a70d32530c170866f068e54d43c98c55042a0acc21f856d271215fc245942d0dae46840ed8265053a104e2eb96832dba5b3c3ea83cd08261e6465889968fab28243f989c288275b3c28a83cd082621e448587d30faa26844df895913165fe48ca47d58fe60c4c4d545d7a98614dc4858cf711a2582c94e45379b9a1f443cc975089d752b4485891111a25a3c405964d1296270c4d792d3133110fe24e84d109ae57c43d683a9000e10fc6768e2e85673154b6d94c305c254d4aae82b30ada15fc245942d0dae567443c890b146e307c18b87d28827217c45197551ce21fcc4c542e1a5fa2872159c49d09ae57c402483a92f150a66afd89ae842b18ac0454145893a15dc21585ad1a4a158a061c01b006a127406187e50fce5bf41b5836f084e349ca9a953b028a14e485087b310ce061414e92f52b962c8c82984d10ada3754ad59632828b07bc1b7836b068e00d424e82150f2e051429a87af0f660614354825505b105162d08299006a349ca9d9521028a376415982e0842b16841a3836b06de07bc14c8d27006a462c38082150a6a1ebc3d981850d52396416c825f04c2) (ReplayFast.packedGroup 6 0x1c022bfd40b0af910ae2bf858123b21c04045857c8367030c0518fd7015a1eb426484352b12407ca8790250af9028e6ec80c3006a028c0d982238d1a1c8429b87ae8367028c0568dd9018600d424e81b32c42134426a8701271210ac2b082d700720cf472394cb026604a40ef8223003e006cbe5442b893a06cc26a80a3015a37640618035085639645bb944f1f32000c9794b77893a00fe12a803f0f2e532ca05442b893a06cc268856d2c42028c2158dd9018600d42d08b77183d349e0b3866a983f0514a9d95131742307a0d9c0a3085602b46ec80c3006a142429c87ad086a349ca89953b028a14dc3868737036615b401085c32ce114de21a87e50fce170c1b981f91bde587a0d9d535036614da71ac99515b225f2654c03f20492dde34a87ae815b030c24e80ad1952180c3438b77076e1e5c26494890062001c09781412a1e19a2654c0ad0186305471a87b11a4e32a271ac49d015a030c3d984c92c0638d4ac640ad8186482c0618cd5015914de4e48a0f133e27e44ed8a17136a254423e867d1e4a44443a641b38a6e24344878911198222ec40581b3137e27044db867d184506ce49481b308fa1d342ee867d09bb04244a441b3931a24fc96989a2815b1ecc0618c150366028cb3880a3018630540d98e450a122e8401a8dd9015a449424e856d0b0254d4a89953b028a13743f487e501f61c342b584251d4a25b45108a1718923ab670591c09d4b2e8429b890d1982237c62496a5156e259226ecc1f2a6a26844df89bb1392262c4e089b7138a1ea429b822d0bfe1e6423e92eb121613744444e45806a030c6ec8e451cb31cd496a4e458042380639b87e49b6318341f341b383661eca0a2ca23028a271a60fd5351d4a14dc60f890f137e26ec10589b6983f14dc494890d121e244466088bb101636c41028c21131a494c4d141b3818602b42e085c319aa5f2c2d080a3224a06ccad38e011c8a29e400396f90186183439b85091bb2190401a849d2a263ab473381f90cda0f2c1d085690ada307c4e389bf137627244c58e591e213ab6a89860d093a15f4bed83cb0ad215b460f89c7137e26ec4e4898b138239664db87a90f32422260fd53b2a26307c71595351cb23a96be78a169cb314dc2ddcd47121506ce28480c30b82170c2d08dd9006a00846938e672a2654ec1a381b30b7626844c5893d12e60a8c92b45bb8b76307e0a28a228b77544caae8e2b183e5f3cac985bb221244844b84e478482001c30687968147028c71ac0c3113629e26f7c66b0c1a13d2056d1251bb2030c01a849d0a7202b48778e1b0b86003447091ce8147030c99684350145335634a87b0977b38048124ad984520c5c5de40ada24a37640618641006a127429c85611fbe43bc3da962109a2544ca9d800d2aba15b471a80ad0fda1c34b258ad919aa271a56ccdef137e3c444db89c50bfe2b626f7cba127b233dc6f788e5120e3014ae24e3594ee473a717d4510fd137660618dd90b861704706c0211bfb0dbc7334df18472532a6f7cba12d4a1d343a795ad2a2e38547e189629bb3030c21a95dc9b7b17fc5fc4db192c6257c83a895a9b5b415451a4d89a26a0a6a6bbc36f0fd935d6155893499c30edc0034a9984722a6266ac99d143e26143dd8c79862e4a62618c3992bd5309e50d96f70ea6259a609c53907492fde3dd9160977b32546024439893a10e2466c8cd292d2c8e387892e88731704398843927c215ac308954694ef047c06e80e109a5295e5ed861c946f0d247914a278c0a37b238ac7bf12391b160018005048238f2315c02125123d5a2afc49d0abd175e0c08a068b0700e426a45618a7212748e58045059e5bc429c82cf144e022c3da455fabe2134a2abc90b120e228c2708e70885f1e644f842c5936a092e4cf8349036508464f789951356251cb4481db9f8a3c920d0c00b2e19061629a8b66828b253c4ce8a0d13ee26cc066cc2725a5030e06181850342051495782c10f6229e406641a181863ab46ba8f050185054664d85da828b06144238d7f02a2030c01a849d1a4e155c10881a10fd21f9406683470e1a1ccc3d787b106e614cc14e80fb2a7615ac2b281b30d8a15b42c184c914ba55740a289c3138e26844df89b7138219c43df95ab08fa1b7c6b24145aaba54ec2dd95392c0a5b1436f81448343030c2e085c3058a16b401a8185108e170c0908d2704220cf46bf800b018612743f18373034207d40f786050f2e380c36786d51e8641cc2b0802701d106861a38d27006a05442d6953b0422155c0c28d7f034206ce4da89c9141e267c4a889871c1a27e20d0c035123e030c3f180350b860dcc2ab81852a7a109c0fa81ef001610bc10885ad1a4e0544a9d85d70a12068496e8c1f0dbe253c4ce8a0d182627da0d0c5090016349c108955d25ea155c0c280c3006a157c3d881a10cde054c0ed81b30bf6307c30d88cb16aa202c51b85af0495157e284800b1a4e0844aae803502a254ec97a8557030a030c14e87ad0346054c0ed81b30bf654b459185bb183e19c4902861b0abe5c2a2ebcd272aba12743d98dfd053a1b4436b80cb09a215b42eb89b51392276c507899f12a227e42888c128baf175c4d0925712e5175e2dd81452d8916ee97a890b1222214c40591ef146d10be24e86132bf21e5c70180cb27ea04a48ae84d08423155c0c280c3148e)))) (q (q (ReplayFast.packedGroup 6 0x39d673a89c082cf059c28492ff296d41564f39055134921461208ba082e3417c01897a7006e17042de85a102e227a450694e913ee287c4e38a151366142c3cf85ff0f8623144288aafa0b65ec44ce8c53129d21463498a1f0f8628542ff89f70d2f1cdc2d0898504561a5c4288dfd13391a5e4fb87370b421a5c1e58c1d106e28de3d4899c918b1e7c50689f70a162764120896b118a416c4ce822d0f523a7c7a6856d1d0e5a12462c9c72ee25f244c24171925e231401897a7006e17042de8171146e41fcaa54a37806200dc2de85c12f4e23140b8905b0b4228dcbd88aaf123a45a44f789bb13e2257c8978942a2d312548b489c1131624f43cf85ff18a545a624a904522d226544aa8939225f399c36c85ff0f3e0d1c8975169892a45e448a4aaf806200dc3498b6a946f416c39b8241146e2abc4f789bb13e227344af91618db246ec102915da0823082557c7c3092a2abc4e0898b0f3e17fc36c9149845a42063d48f4c955f2abc7dbc79f12552abe3e19081140e274c4b29517132e0a941a4822d155e21e445b88e724a641d461090f923ea285a557c7a9092a217c45188f105023edc2fd8aaea10317fca604a37934242044d141718e6e28dc284954b296e1a4c97f8ff902e20b0c333879327fd3fe68a487c31ff225e44dd89f112be264418886d9069242527fcc50b140e26543d48ff8a29326ac28589a6946f52fc39b85a1146e1a4c48e87c302ce446e6fe911aa27f38544e0511ba5ea446c4dd84952231446e86a8349223625e44f8895f06225e4288dc3490f8612543d488510bf617fc333897f2a2e055c5ebc31117ad43564cb896f01162552428c349295e1ea460e878f07962194428866a82cf1cdc2d081670d2e4cd41e585fb106e4bd486a89bb2236262a86ac73702ce4cd46cf92f50bf61a5c1e590d506925adc88dc49522131ea460e50d5932a25bc6cf8e6712720d1c7c84a37a97e09046fe8a3712f226ec4f889a71e7a581a51bc49525ea28dc4ba89d31346256c884898c946f125488c92f5210243542ff897f2a2e265c18892e7146d446697a89a112e625644e0898b22131f0c86bc7a91965435624a90810f8653044bf8965132e1ea41a4979ca1931b646005081935626b44ab847d2f65231601897a7006e17042de85a113ba279c4d2905520be2314769907faf6252da82fc031006e170c2e086870c06587c73348c5a0b6278c2ff86d91189416e15c822f27fd23164dc89dd13c21cdc4c79611118a272c34997b112823644b8f8c0f10f24ed4523895c918b27744f183ef08fa09044ae875311ce23b447788bb101641d484c88c50ada0c3c3ee94b8a0ab26e44ee873712ee0c4482a86870c06199c0ab817102ce263cb08895d0f5257fa82ac9771372278c2ff86d920aa272c6fe89b912ee0c44b0890952b46367c4ae505587de2fe44ae82418d2a0902821c0cb1355349e11382290536266234bc6971a4d407e5058a0712fa38544b145558aaa27a22bfc7dd0afe1f6251ec9dd13d2272c51e89e4a00b28244f089d1067e27ba7fbd70113c13f8e00d801f28fa182cb0f4fdf82d24e32235c46b0ad53f260e290389f6704247e9416b86de05ac11c829a9f575cb44d64f9d8dbe26127abc96d0dbe25aa7a2ca15140e25244b29517194a27027a1d1a126fd3c7636f85fd23da1f2a582ca17160a2872782c6a32775009e01380069d7b17fc3e186b89d4b1a24301859e88d711ac1d092f29cb35db407d87ec83630dac0d84ab58f761ae455a95249c8f2344aeb4e4582120a9c89f4e038c061e5a6f7ca23130a0c544d94a2f945e26ba6ecc94b1272550449a4db1944217fc50b4d2587ae0eaa618c983130a36ec4c34c1f93de02a45034b77856e0a525b1c00d01492b2e5a580150fbe076431c4ab7943227d44eb95c912d129761659374945f260418a8a1c8aff34fc7fb455f83ba3eca21dd05f0fb910e6705874c8793180c1e48d250c6e2d8c52e442ba04a28bc0034351944625b462489c8858b544ca9a890711b60b14a928acb156e5c3a162ca231442470450b42418e6e059c33382239b6219aa0d9c9b7131a42644ad40cb932a0bac4df40c38c060edc93696ae815b1834bcb4031806214d475480c28147283c4cf89f912da26d44a882051e4a2f447ed408b9bee2c8470a4049858a2722018c0310b7a00d656492d727a500c60618035093a3764018860b0e56012405185c10b86022c010950f25962e1c06586ce81471cac305947d1cb248041f390af0cca50ec0fc90d8811700c402480c3093a29d4395860b0b82170c70197cb09ae57c40138f9c8093030c24e8a751f420d4411f8439000e29e421d40319bb2030c01a849d015a022c30186870f2e012405183b703663964979950f2fc200c4334801b0ace491a0d9c5c10b865f82051c49d0b3e18ec9c482530252135c01382408093127406186030f2e1a1cb0194bd208e08fc00383b70b3e18ec31b8ef92712063460984d70d222d8c024408b9bb2030c01a81b3044606cc05180ad1bb2030c24e808b085630c4af58003000a18343cb9355059a0902215c0a3011606cc7eb8dd9018600d42e085c32a1e10ac2af80210e6e14da0d9c0c303661c440518fd701861274045857f265a57ac3069797210115fe051808b093a030cb018fd70b82170ca87842b203e15fa045c08b20b6) (q (ReplayFast.packedGroup 6 0x24a420c82110d2e15d452380a288331a4c3d8829d0e42544c7af8f331252051438694b90832028c9af890d1222330440584391f12245221cd2e11359106639095131d7a1a4c3d8829d1ebe3ccc49494b92a6a19045b592f51ee234ec7aa4351806200dc125869304ee353c0b387e90fca1c8407d801d2b1e4b14979846b083a183420c8669032a1ec2125c0312f4e09dc6a7918f02ce1fa41b880370fca1c84a898f5f0e1a03ec00e94b9049615b491d95070aca109425484ab058a10e42b388e517420d42125c031006e059c3f2872104ee544c6a787e906e21c34aa597a7231e52e4a9a8bd712123a9412584930dea2ff49af46f5aa26285c6d88a231b52276a125c0312f4e353c0b387e901f609dc8c7856b084a007401b87e50e42544c1b8870d0dea54d45eb954b121208b41a3918b1d02071a108d23b2cbe544c7af94b90422367c8c2964b22d2281c4be89632b564252108d65f0d2e08442ba824a814726d4afa80a2a30b367cbd895ed0aea592a7afcf5f13713dc64d38989135a26d4751871c9ebf54d44df89c5134227042ff91849d7b52e4a9a89dd13d6279c4d2898f13c61ea411685ff25d50d461a88c490aea258a6c0cd8113d5348eae196808deb1bd44ce4bd7a97227ac4f489e30aaa272c33e97ba9213537c4d989ad1a0a26d213bc031006e059c3f287e9016e1cac6a780fb0cc220d413b46618d0e180c7af97ad018e468483142779a9e1984018803702ce1f9439580b70fd233746918795095212ac0038abb0abe161448495e9091e106413b490994d60cdc4844277806200dc0b387e50e561fa46a7837119ba1c348c78d230f2a12ac25480070cc22aec75e97a7253230f4006954b0f2203d407f834725ea52fc2bf95b70b0e013ca8f829d05b2029c3d6866902ae09dc50a89972a2e25fc3d48bd684ef56dca2987a904ee3dc442e4ea5932a08b47524ebd97425e9c4f389a5131e26e44f489e30aaa57b44ae86d90e9a10e447784251016541c84c830f1211348e0b387e91a9e03ec1b8918f0cc20d1c01880370fca1cac38680b719ba5e9c8c58d232b1e071c979856b0ada29ac2c393650006109496183372d021f6c11386d71d02291c20c4e81aa9610e494c8c3d1d4a3af42a187af0f6619bc34a829d25fa28544f889491d02265a97ec79f25fa58643e185ff0d72237444b946511e13af613a866f0d2a3af43b987750f3e285450989d312ca1ae470590f89d7b552c75e8a1513e2274c4b28c031e5a43e275ed54b25fa12d444988991566330475e96a4a5fb1e2424a94e91b522732752d54b13de26545058a07092a1ea43e185ff0f3e3a7a21cc9e7134a27a44f1855513961f0c33e84392381353e018803702ce02dc8c580208cc300c401b81670fca1cac05b87e90cc22b0432e883501f61ebc23584a907ce0fec6a78ea514d6031a6a7c0312f4e0f2c0b38be30fd200dc3f2872b158220d41b8865d0f5e142407d846b092602dc25483e71e66440c1a3870d19ba19046a792f725fa34ec2b6855f8fb21f742af9506a5fb262c4ce899725de24e47c8896f148e4c244aa4d3b8f620a741168d3b297e1e7c5238a1513e225244e08e8192ca57348494d3b922a3a043e189f51a762712740ce81142a27c44e087a925f93a0611687b1053a4ba47408d3b13ed4ba64dd89c50f524ba48494e818e1a4bf43d48e812d6e1b64523895f26133564981ccd127694bf61168d3b1e7a5adc45e8a4710ee4ed44af52f793de265450589bf128e281c3d4822d0f863c943cf92e98bfe41826a7c9ab134e26c44d989a1131226b46a7893b0db2015c95084e912e222945238cc125c335644ab510393ba26944c78d911f961ea488152dd914e13a296bc8692add13ae2758c648d0b180c3428664a5ab270c4ea90f912cd4b2e50e8c9d13014946b089250a5935d545044835894603fc07d846b10694a664d589b1136626b45d889a2a4eb04b40b9525193c226e44bb8fa51281488e2fd88bca42718dc2cf9766a403183c6ff4e2f816e38ba8fac9e923e31fa454b945080bf08bc02f4b7782d251a202fc05f16ed47be9ca8996a3db41544d851cfa21227128e3c109127d46b630781630281462e0b380311c0200da8c2c9c9131608b44dd871d8f521c728b8ca9110e145ae3019326a2d326ac4ca8349137d44264db91bb138141564d191bb13593fe64838b95138a49d44c54e758f8617fc60e4e238d0e180c2be416794f200c40b380370b8244da397c60b0d2a1cba2e0c031006e182c39985c30b8216f40fc81f52c3e42bc36a86932605059e0188167231a00da1a1c38f072a4e8419681dd01be0d0a0b3c5c10062059c394803728ae1a340fc81ef155f1c443358a9508022ee234bc9a51c4627aa0b8d60712f1059e2e085bd0b4200c401b97a720be05c4337885102ce27a450694e913ee287c50a89b30a161e7c2ff8aaf143e28542ff89e90f3e26cc3e18a0d13ee142c4e394e90d2d059e2de85c1006200dc82f817110a25e9c2d0816720b65ec4a5b8ff920aa442473a916913e219fc4af5169892a44bc33f9044a25f24d48bc8954a21300c4bd3905f02e216f42e0803702ce19bc5b5507f845a442282ac66f135a19fc5b589569ff319bc4f1867f16d625720b3c92f10a2415448e94bf0cde16843e1816720fe52dc7fc911b858637e283fc7372235) (ReplayFast.packedGroup 6 0xdc700907b07820f243f2870d068e10d4b618c072a6a33742d594b92a26157c0e38791092612a425587b10f5e0a7429d853f08560f9c5d0866902ae11ac902853d12160d4442f97d888d7262c4e0893d045a4ba20e3c0bd00625e9c2d680372d860b148598e0120f61f9421a92f308d60014306866902e62dac0e3455f817a16b4018803719ba5e9cb618c072a2652e48598e0120f60f041e487e50e1a54d42d589dd13ce26e44c789e30f5217fc1899205045a2ad448584252fe623c2162c0bd216600c4bd385ad006e380483d83c107925b0c603953519ba16ac33786872972544c1628351143e53a44ce8a150bfe542a162c031017a00dcb6197a70b5a301c66e87e50e1a42cc700907b07820f2433786950d0e52e421c95130d2654d432085ab058a124c29e89c51376262c78885ff229114f6902941d121625a44b2895b19ee46ea162c031017a00dcb6197a70b5a301c66e87e50e1a19bc34a8687297210e4a8986932a6a15ac2b284250ada0b149cb88e5121624343a78cf711be545c8e791c1283a25a221ccd8113d10f2605e85ad0fca1c340188037086a3374bd396c3180e26944d889b30db60f240638031006e5e9c05e85ad19ba1f9438689a52d8626c44d986db079210d42d589ad087212a425587af0a7641544d1842b17b619f44729798887300c4bd380bd0b5a1f944d68ea3006e337438689a52d8626c44d986db07921e6c4d095a50ad623942128439156a2dac18b8166879326cc33786950d0e1a4cbcc904120a90f0605e90b30b5a00c401b8e012f4e41ec3f2870d086a5b0c603953519ba16ac4f589f91392267c4da84950f5208b429b853d018f137c30183c9018e14ec2b58579294612a41e0859e8a7b26d44cf822d13f21ea44f5849514462884a9a94b92a2636c450b97470f1e2304471886523763564792929e8a6f19bc34394b92a2636c47a68a1685a3052c31c42778e6635da125c68b2095090635982ec842b56d457a4167ab5625c205ec031017a00dc89b872b0fca170453c40bd806202f42de87e50fd207f441a80212f4e4d6a05ec0bd0062059c01b8435042a00842e1918f19ba54ea10ad18d1cce1cdc0fc81ef2a761a34557420f821e0b420b3c03102ce083c01b84351c19083e2e18d5482cf00c401b8435041e00c401b843502ce0904346871119ba1c8429b85c3042a1f9c21381ef177210043354241817a00c401b843502ce556412087e90fca1c3439b837320f619842af856d14d6161c2c2824b2a32158c13b9365066e1f6cb4086d70f2a089c2b584250ace55243fa89bb1342270424a87c30f3e17fc29e4567a9d226cc50f8a150f861e7c2ff88f111ba1ae213bc0bd006200dcaac824b0ac61cdc20c84352dc252fc0e38493095209da2b1c3510fea158a1a8ca3713ed09de97a8277137627144d089c1138e44643e185ff0ace367c047893c84ef4bd43fa89f713662674bb88f38848300c405e8037083210d40b385a10b8636141b9905f048209dc1a8856393761ea44c544198a123aa4aa54351aab209dc4dd89c51342262c4e089c70f3e27042ff822d0f86125445590eb118224f4bd8910884ef55641a887f513ee53a44d98a1f133a28548bc87c30bfe253cbd8827686a327bc4d589951416281c24a87c3045a1ea43cf85ff25ee22acbd888c11fed0906aac857f2dc215b412583512a921fd44dd898b2a7e125449e91191e6609021a8c57f0ada092c4fb94e91366287c50a8ad70f8617fc799827790a22312125c9ef13563a9424a8f3325ed059e01897a6817b00c40b380371a0202f2108c9ab250625c2064c901134902f60b38031006e337413b97a704221a1c30183c90192128c3cb85630ad602f4a7c40c9806200dc13b82110d0e059c66e83c90c065e9ca9a918b0192092c5bd93a724f23e9c8c0873506a202f41b884930f2a29b49498d4302de597490d82930ada32f4a5884191372272468189c48833561c20c96791216244444b880b180657bcac283172c7d1066ac389eb141e26d44a8864f130d092e0648031006e084430186872f4e09dc0b38cdd2316092c1a8918f017a1e545368419188e15b4b4680c701622b044dc973b137d2b0691d965f15825acc36d90032b0e1e6c6dc8696988f00c401b827702ce337410886870192462c1258351017a1e543018a6d0832124c8c797a7188e1b5c31c81431a7626e44dd89bf1392271495389c69a77561ca9a8ac12ba259e494b9328988f00c401b918b042203241258351231e247c018803704ee059c66e82110d0e03248c5824b06a202f43ca8a6d0832124c8c797a72a6a1bd4560879b0f96242c488889710a6202c62383131a7636e4a5b81451c56340c6bc4d3ba5ea34ec4ce8985295e4f7a69dc91b295e494c9ef8952988f26ac6ce89a6958326d4511899f014625b411683492f620a941029587130e24261888f228deb27ac4d2898f13d22574189925322161f4220cc60302c604f47828639026e114c0e8870686a3180c3438b6f1582388a064c167006200dc66e824b006200dc10886872316008405e84a90956032205ec031006e09dc10886870792180c0b385630ad64b7cbb380bd188e0052125c031086a00da108c1671a9e084441a87e88423353c8c7827700625e9c01b81670fd21f941a383710e1a1c84a898f5f04960d442498f33028a))) (q (ReplayFast.packedGroup 6 0x305415c8ea300ce1a3457685131ce2262c01887210f52015c56389bd224617544508479120e1d9436b8d949ce3144c26d8c15059a0ae4751866300ce1a3457681090bb222d44838b95158e26243908a7b1ee21f9a563c8b5120e22dc45185130f8e312c7388d3b0f0a0f2c3e58f1900622b1a83dc00f0b39417e71e95aea0ab34ec4a4504baf0e2712820c9c1129246d4a9c5031824a3bda80ec7770f32139c4a48057132d403e4df8995128e3c944d5500393e2342c4fc4ea39d463ee615c8c149f4f27bc4fc857113d93d7e07f921a9def37fc01194089d4709442b686630d1a2bb475193b1006230543d78721053a0b3c5be85091d7a3bdc4df8995128e27ec4f784991ebe22a44328f25135629ec5bc8f718fca50941b684670b913d7e6258f398b42337277bc0310fed3af64a88a0f1392267c50289f91d4b04248078d3a979b18341cc8bcc9d47198c740c56d00624ec45544e7b93c229e42584e7393c6342c4f34b138462466419387db11b2570c06d97788cc71a347b98b6b0cc600143068b12979327c44af8991139a3cf43cf8bc896271a343908667162605ca737c0310cc135ae4ed895112da267c4fc8a171a2a1a047dc83f496a3262c8e2899e8cc71a345b58aed163a1ebc29d86630e470f9ca01801f0e45198e3468b6b1ee62d446b586628e4b2b1c3924d6b8d1a1c8453d81730cd5198e3468f7315da1c843f287e70cd616e40fc83728cc3198c33089dc97931a04a854b518d1a183c5a84b379cde267a143ce7f2b7a0a1a563c9fd140a1b7450047699c4227b2392c9ed0cc627f44ef89611402273c2ff86811801019e03387210d09019e301868d00ce050c31d82332a121c940028aed0f5e0fec5628b7d28060f9c391c7232849198e3308d6a80cf019c301868d15da3dcc5b587af0ed20f5c1f086630a663bdc56387212849240e4a189ef18ce26ea331c6030d1a2c1c033868d16d63dcc3b483d704ea1ebc48185430c0605cc3318b1383f22b1c2f287ea961327242b989b880cf180c3468007046a54240338f730f5e1da458985350a762c22589d40307ce2b1c0b9814096131a343018007046a54247b987690f5e09d4033854308022b1c0b98b36958f5b445dc47698c062f2434240678d1a180c0038b131612019c2be802125120f74b688b1d152902e618987d080cf129c3468603162608d4a848ac715da006c033821d1ce639ec05c8f951dee1da2584c68d161102e611a80b92af539ee2da85290a0139ce033866302e651cc0818b969c3f1a9c593443b81da4adc183411f8b1610ea078c0f1023d383626984d508a20f0c00183991cf601b4700c10109fd37464298bd29aab126c28184ff020235526d4cd6126b135de2918d4f1aee35e26cec8e719ee32aa0dac23d036909263d082489b0b26ac4d18f0f136535e6291849b1af13606291849b1afe2df43d988470d421a5416682c11a9e35dc6bcd01d159135de291849b1aaa358600e810110364f4a6aad35900da134c00185930785353e24d84d5289e008c0018ac92cce140a69dc0570f52144c89145838a7212842c14ad38a7202bc05584d901c22b4a623c7dd0de23042603c06329e122164428841270d2b5e0928ebe958319fc36f903e956b0f2c5c34aaf93c627f42b78a0695534b1c5028a0f0ade27aa53cd74113a2146c4a34a6d92fe27f450384970ade4aea51bc5b127f124063ed87d906523042462c6952525214608085c8906b0f5c1d8841c8d6700545a58d608d131e4c3ca83aa87a70f541e985c980621722231c4550b31110ea8183ab0886118c22045c18cc2170425a4661892e12544f6464f9216170e44b94808b834b1c2b78a048b7b000c03a45ad8c061a2431b45ab8fb2113c2fc458788d211d42fb4585828645ea2bcc2c91ce515ae609800d0acf011c1678539270a02ba0f5c21d03d607bc182440b8aca18dc00f81f108161d922b2c6371ba21dbc205c40b1ded158e152815b155231922afd7d1116d14de3ed87d90957163c83244a98f2a3dda21ac7950b6621ba215c317040a1fc4878837c87830ab418b857321c9071e01886d5026639749a0801f00364e92016c4ff0a0617142e3802d000e00843998e1e826b1cc439583e8818f1814839863d0296050c8189348817b50fc2834031806202f42d68037086a1f94bac8135006200dc05e84350b5a380466e97a72d86301c859907b038e1a1c06341c7806202f42d6803719ba04d40e383c1079216aca9b90b32f4e38041b996c3180e0b143f2870d2a6a52e4a89842b06a2287c4e3899d142a0c4c11685ff0ace23c4212890b2a0e15b43e9442b817a00c4bd385ad006e5b0c60394b919ba04d40e383c1079216aca9b82c52a6a1fc44e289bb131627043d4822d0bfe22ac460913b239d0f264dc87f113d10f0605e90b30b5a00c401b8e01026a5e9c83d96c3180e33740e382c5086a54d42d589eb13f2267c24a87a9045a14dc06380312f4e02f42d680372d86301c66e8135038e0b144cf822d0b5627e43d489eb092a27245118a212a6a52e46d88a172e8e1e3c460886523763c944ed8f3312a10b164da89b30fe226820e3c135017a16b43f28031006e10d4bac81c6826b02f42d68031006e10d47008134838f00c401b80bd086a16b47008cdd2f4e5b0c60390b320f60b1406382c5017a42cc01897a70b5a) (q (ReplayFast.packedGroup 6 0x1afc3325539827645eaa9bc57329013c5e28d82a104520f445908f16aa6b1e7ca7d552d85464c22a94c53f0e211c663058718aa4f1f14a92c03113d9547e2ff85fd129a5b0c4a5551b935e270c4cc8f25129554664a1895f139a277459d89f0aa1727e44f68fa7128625e44af87bd14e6442cb154f83940627dc4c2894f141a288c28985a3021215c43de8f83198d541e14687b0a083281c50b8ea1208139e63da93d51cf1540eb89802129ff0dc43f34ef3934e08b44c842b7856e3bcaa7cc5b30fd553ce001944e9ee33dc42f852e993761264974440f80a6103aa74c7c529cb00c44de4fdf86de0dc47ef802096ef3d6436a468b96ee1a2c0b48a2b158603fc14b94df87c62c5aa6dc03129b61b3c366934100264cdaa6dc0310dd61bb499b93410da934be28285010796124c69754c188fa1fbc2b897baa97b126429854b5ab2231dc954c0210b6e4aa2a58c3590fad52969b28aec842b51a457a85b3042a2fa4a9e9489ae724dbaa34c9011696164419587dc9b971a0c5c5888b189e372c1fa48eb8c7218dc0c684c908a223aa870c6050dd21f6431b8c6f88a2418a623c9690582266a5e2d4691fd651541878c471a92528c42b8b4d109e293442a8a870f42090c2e58c6f134626dc4c694891e4a2f143d74c6f895e438428d8c6f0ada12dc337867d241e2c74a7454a39ffa2b844c55489949a01dc257866f18de26347928bc50f660b6434a8037291131be870851b0ada12dc3ec878918dd52264e7898d13aa125c3e287a72eb551a629d8feb1a1201dc12182d90f6551563ee85911a79514e12194bf1cde22ac4278efd283e26ea77ec243297e3bf2a18c9bd12c237dc4fe541f848652fc4dc849516ea5e522bdd20f18221b8c3ed81cf0af61c6c856940a9f57217c47885fd1f55502e3ec86cf0da2163c308843ca7174e2c4f4504593e2270482289aca81354f43f384750fd1034e06993ff824203a29fcc45309a14fd6280852b23f14f8e15c8266a7c3144c65153df929a28044cd904d8a2612646514d239296286c504837913a9289626884d308a62892193c3270062348a193c3270fb61f7422a9385046200048a28d3d002a41340129380a28b003c07291409a470c9c3ed87dd08aa4e14118914503a2334c00a8d2301ca049c8a053d98f3e4eee23e93c0a75f234c63153a5a712318a9cace7914694e463cf856f1e1e4e264698d5ca70b08c419387db0fba0b945a586ff01b6570c0a194d2a7073afc1d18668a29325244a18945128224e449d879f0f8a4522859c9a3139a24fc4e590b313194d961648aef06622fac03d938326ca2fa429d86aaa7070cc457782c927ae4dfe5a593758c625a4a9b2d36507221fa40708e6aa6cb0d8c1b09147072e075c10f536384ea2bb44a593b513854d7e4b389d511de202c47688bb15de270c102803113fe1f6c3ec830f0ada3294858894b18e227ca9adcc77255646468c88020a6ab1fbc3cc86df1b294d4e084851d0bb94cd62d98214a6630cdc3ed532793a61b644eb4da19b42278a98bc70f292d3fa63e08fe89f5b1ba43028fac9b2f2d2c37f86e90656365a984c56f092e3c4a94bc795252d311e6238900a5fb20fc46781830e8e4872623ca67188d4bde35086e9120249ca644c3cd1911345e11593ae8cab1e9468b8654a5e70d3c453808309ce041c2d0936ea5c30af45ae42b385661e241bb52df8c7e1ec412e87da96a71a9c5a952c582b60a8411480572fd24ade62c922ca54f08142b1529f893232ca7b7c3111edd4a660218117014d4a5e1ac83068fff19d43ff5293859a3052941c4d508a23482566c10100de13ec566523b845e4dd2245ca95091650928e2c3472769463e27e81010af9462e03d8aef230b34fc231518182de3bda578c6810a3211f457891ba9c0308bc1198bf1287e380288cc2cf045e322c77980f52f5543de34a822f27c650c49494e77a6c639da878c603170e2f669a986688d1728ac1f181690d16180c0a08b772666001c11c8d4326622f62859c50f22f142568e4801d1cf2400e2f885f71ee3038408d4f398582378a739d1a101ce18447394f19a342039c308863d1ce711441cd9529002939c624f83b709ae468431e4dcd8b4600c44c944a9893638645588797208e001c1db80c7095132fe2b8856f133e36044c74885910a32fa6adc2050cee11f408485dd116e22e40758ce91982313c1fb864b21ed2b1e24d85390ace1584a3691cb0ecf11442ce44f58dbe554a0f5c66312523ce40f5448b8916004c10e41eb958e13d460a82cf1d46198c033868d15da00c46ad81eb13da27f4b608d0b140107ae3468aed00ce198c7518c15059e2b1c27a8d5b0f5e142439082cd1b2a1b5c3b3876508f2175445a88ad03d6125c6e68afb0c1644dcbb096d10a3d37363e38e7316fa400c4fa41eb8f7a1f3c18785510aa610940588c5b1b9a08c418581cb03d5356e3d785090062242c487889711761764481810916fa26f46ad89b889eb30541678ea30d1a250c27a80310f5e242c4a28b7d0a12225c6ad8940958f305416782cd05723a8c3468aed158e24e401887af0e421ea44a28509093213d4485890f114622ec27285d5079611e4335942503da1db227acc15059e00c44a287210d1a1ebc03389490f8e3a8c5768d0b1b2a5bac4a686d704622bec78c8a750eca10041d184f4958f) (ReplayFast.packedGroup 6 0xb343fe844f09573de42559454889f136c29980370cc214fc2848d8b089e30442c8833703cf079c9984d8b89b652b450a89d3142225245098997079a478c02b9114889f530c26d8533006e198429f866f064e14243ec807b0fba1b5c69f9065229241dc22785f50b42310c3cf86191182210487f8d8a8ffb14cc35086a7059a4a942db85b90ffa0082952c5370a7e2dec3f287e92eae1cc42348d3f20ee17d48d0858f2aa548463c28789092e27ec5018a05139e480c4fe50e1847e484286ece95116d423e63189751b3e31a449b508da10e002a752ca1b274a2752745cd5d13b136ae631892094db4aec4a14477937626fc4e389b72122270a042d7a70b2e0c9c2b690dd040e470c35381e10cc211dc04289fb12fa26544f787a3045229f43d482d71b3e33544e88a09200a23ec4508a071fd24384505408588ee5e9c2b68597064e36ac86e820703c219848e18a6d296e2dbc745896f12725dd42d780849d1715b4bd38597064e2dbca5b8ae31d1627b44bc89432ad2021608480849d175e9c2cb832715c652dc74589371d4a25ea745d7a70b2e0c9c57194b70f4639161148f7a96df26ec4b9898b210624f2536cfb1040d1cbea27898088ef5e9c2cb8dab21ba081c0f08661238626e44c78fb113ba2784a5b8941189622a44168e44840f43746d597a70b2e0c9c2b68923040e1cbc851892908ee0b044ce898b132625bc49c87f5092e4aea23bc9292f4e165c39790a3124657247b6820721ba36ac193856d1ae652fc23b8a6d133a1fd44c54a6da5722dba259c9d90fea26da23bca6d096627644e78975127e125c23b4a6d929229b44e04b6f96b63772259cb6f096626f49c889c696df253c9d289448967042484684b28e5f081c49190dd0ada1cbc4ca89ef106e0b04b2c89d119aa281c47d8a088e5f081c49190dd1b565e9c2cb83270ada2dbc397869519aa1ebc16b854296df367c41b8939133a262c4b789910fea423a397c9231b565e9c2cb83270e5e27fc4c08a1b13e62754afe87a327751cbeaa597a70cc2081c49190dd1b56165c193856d12422dbc47d872f1d1659644ce4b6f93da25e4a5187a327111cbe5ff92a52122229474587f515221a848709572840f248c86e8dab2f4e165c193856d0e5e081c6cf90a32a9619845b7960513022614b708975212225e2b02cd9f21462dbc49087a32902224c5948841116a528c5ff89ff143642c44e154a393ee26ec3fa8c629d1727c44e08a1514221fd48484b6f84de52b44fd897d141228344f789d10f4608a41e688fb0cee4afc5038e8b1415081e397892321ba36acbd38597064e15b45b78f6d2b9224a4b02891904de08a4a518497137a273c5018109040d528e3d19249113a2d345aa94a3061e1f6c36b960713b2286caf7888d05ca2852b03c4772bfa1fd44db95f1111a0b944e04477a4922ca445a92bb08ed58164a38937129e24f44a2893f0f461fd49d24e8b8d423b725b7c92321ba36acbd38597064e15b433094b714fa24545b789f712f226ec3fa92ba96df5814a9f96e08e5f09bcbd3869519aa1ebc16b95ff0a861cbc5b787e70fd2399c39a85c901fa3a2ca3bc23d289712b4a654e8b8b2e5e0c328860d07ae1e543348e8b032a1664532848f106a46b669f87da96df0db41b580210e6a46b4a2580b708e2119c0569477032a2f0c20e472f8d2a1cac680872f0c1644dc0818b6eac0b54fc651897294fb25f44f78947189a29f487f4b5982fe2d62affc17f153a2d663f48e6716b157e64e589df13c22774330954b2162326c5ff55dd8e662d6aa50c8e90ba9437649185a11b565e9c2cb83270ada1f946ee87e90e1a07f41a3836d00422b0c39a8a970e62437449486611d0a1e8caee94a12bf225142d18942abf319846cf95f7aa9612c2a50c7a30cc2224c44c8b4d15ba2a1caf790ed05ae367c5a287b12ae63a8433787f502165282aeec0770a32577435487b1053a587492450dd8b423db4ae490a32bba124c3bf878d092e141c4bd89bd13f6273c4c98a03128a014c2d795e921ba0a0aaeed5dd113a2ca45a6882d116a57ac3d190ed2bea24a2876c9451272252c876894cabeb57c42d78016abe31e8c4e189bd131627143d3860104521f0404755ef9406267450d8a1f21db08a43d390ecabd31fd4af455eb930a24dc4be96e112e657a44ba55ddabba2462af4c47d26a557763d184b4ab933db428490a114f136aebd385970642368c22a83591b55571e4468bc6ab7b22ec787544f92ea0cfc4bc4d69a74235a2794c3072ca6036c00a450f8a6650342698f770079008e011944e8103143c0408f288b83228c44b86612a9640142e09624ab572c4487d53f1845e0ae4889801b01fe05d490d435d8a5e1eb429195970d0e08bc92e835d0296569c1af921b27e20e52ad3d6ed023956960bc96eeab470704b5f559d8ae2401c6ca462ba826006c3154f058942127c0038791077a3c12ac7d13500de563607980e8a31f140c8c784fea81b4d3ca064e198c7218dc0a58b9e9c03180c7018e191c011c1660885f11ef21f642278704ab132f0c2f0841aaaaf00840b9958a9c033804aab515f8f2a457a5bbc60b0e562ddc85755418c16112499b9540ab0b1874495557f9c261f32abdc5550ba9559ea1f866d1a72109a0cdc19b072d555e3ca82332acd34e60818d38aaa734fc0f38704aa83))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c350869f0cde0c9c0a3873b12461dc412b829d05920ae4063938514f2157caa495fd222a1fd42598a7f08fa4b3288ad2c9152655c22afc9230d3e29e434380370d42051c3128ee50abe245a772c34722d21fa42d0862912360d244d4856f1f6d18a64db89c5137a29fc23e856f1dca23522afc66f028e0e042af898a87031de43b882051236056c541886110be2a4443c8a5520960e02312c6a10d0e28244d7894b1dce270c4ff89672c3604249da856f263d157e0a389230f3e1de43b889c51e222564b628a7e84af1d8c854876314661a1c350869f0cde0c9c0a382570c0a181c3128629286a5d8ca3c956115de0c3c3ec856d281247e428385a10abe42564948f1b8fea247a2afc92d028e0c9c78d892314f21c3c7db9691064e051c49187710abe235446b88bb10ca318ca544fb79356268449d8957134638ac6ad4f1b961626c22afc1470abe4d7c96a455f828e1dc42af93f31319157e0a389230abe318a12ccc651315095e3b18a330f2e08d4003823504ae3c6c12c94150fb93c6e1368f1b06722d2c3ec42578c62095c3ed4f1b84da41948d083b50c7938de8e389b69c5b0cc4576937f0fb51d8e49287630d0e3dcc3b18687270a09d43d8829d15da2dc420c909d064e32ec87883cb1c1e1dc43bb8e212c1e22a2651c7f51945383e3bb8771128e403c4ca886300ae4b7265dc4ad15611d8e9c28327028e1cec3b180c72d1a558ca52940917bf4a8c3f287b7820617223b1d659028e1ceca529385274e08bc15c8037028e1dc40638f730cde1a7ca1a8cdf2d7e12b419c91131696014c3ec856d12422f7c3b187b714012f7e3bb87750ee22ab4504964d079a44523dbc7750ee211f43b189ff079a1c3c60447638e76448c45288a3152222dc8589572817b1fa40fe80090ec60ae4a0492e30e72180c3438f95156232ec05e476383fa565c3d88a330d0e5db41b985cda86a337a244d17913ed051e49881470311080619888d90df61d8c7078e2c83133edc4914147828e561c0338699031208046a685cd091214ec3db82c9235e4252100d5870d322bb4100969d12461e6c50781892b0e019c01b8a05143a1de43b889c92d3609446a689511c5625b44fc815b15bf015c71b8d3a84035a04ac3418992461e6c4ed958700ce287434c87790eea1dc4a5c969d04ea2544005970d12da19ec8ca82a913f22c7492d818910c24dcc5418a7b068e2d6c3f4418982b62e2c548818918ca08043868a950b8a1f920a3d2df15be1bcc5ef8f1b028e0eec7f78eda828f1a643798d57028e1ebc02d87d90fb614ec04280e706753c6e3798bdf0d323fbc8c48d570c6e182478d518997be0eec56f86f31db71f6476d87da97bf1a6437987d90fb62f7c13f833308a211346ab86372312418e304814c97bf1bcc3ed87d90d322f7c8ce832914ca0214ba54bdf8de61f64073869917f60cec83181d90c0e2f7c6ab440b8816074c10e56c7952653bab62ca9315054b7e379869915b64b7ab5fc7db0fba2d2c31895c2a70b5afc19b833916960b9660887d8807708d401d826a818f4e143748f7905ca2b6c07380c6ad7f1f6c3ee86ff18215ade01d8006ad671bfc1684e2f9bfa38bcb25c5b72c95522689d8af50a5216cc99a95ff02fe5a14a4456af8c063be43d882d91e6643c4bef83e12a1d5a9e256926c9f2b180c51984a5250214ac7ca83dd0e6a28d287cc68321f15a3e1af9208ad1b1fa43f3976d2d1311d42e453cbaf8e0ae47b985372796497431886aaad0b2bd429485b306e21ecc3f2828f2d072b0c28254b9ab0e52e4b40c6991ee547d639d90ad262200842dc91f4acff57a408485470bb559f65199046ace3316469d5667906a0f5c2478469170d4a469f3803b017e099c5e080e905924a429f3c2cf27cd3b2630286e11d91065e35081971bc618ec208800aacc30374b2fc391072e07bc10f4f198c0a1ba417287d901ce00540ec8f191f813e4e30286d3223e30bc53280851f25597629789dcaca71a54bbe4fad8dde1f6455184511f5941e683c95e8aca31a7c359564b8b720082a01d38713c13f767ee88b685bf0f9ca0182deac734b7447c5633800a183c75f562b991a42dab10c535144d58760e086050c6e39f48ab9142ac3318147d08ccb1df208fc670561781863be2883c1410cd23afca879106ac171d6c2fc80f70be1581e11592bc99e71a1c67984deac0b28cc701557b8a5628cc2805553854208a46f3884315054fd6118830aa04f2a4c632440785ae068c005840708221a2273fc22d20c239fa73ec7910d9e11bc3694433846210cc9fa860b0f2e28cc0e09552886708c400f81bf2dce0c141b281fd204e55ec13582672b923e843cb8433029e23fc3088523002639f4bd3843cab931e4425284a308931b3c36a8449087910ce00f82311f421e5c281814f11fe18442198013087a39f2abdc2312dce0094025849b1c7a5d929fac2312aa648f40e0826b14661e5c30880072ac2009418392ab0042040c9fa8d38aaa70c1418580fb2556008228fc7e50fce29ec28f54bf94f23534a5b4e2189ca13a42d18e20a9471e448db825f09a6114426a50f386ca43ca9ddc04301ce134a9c8c2050cfe060a9c4ca650b264662055c539059e01140554ed59daa4e1a752ca110f3e3a9287fd57b13c11ff64f089ab141226543cf822d29f5113e34a86a70d42) (ReplayFast.packedGroup 6 0x1ebc28487b1053a3ec404e93b12332470c97a838b11b21f7406f8d1d066a1be4371819900620784a0489b10bca355c1c3813317aa1c84a6194ad1b7a124c6e98c571bcf25c44d389ad135e26ac4d489a30b46434a6e9d4ad12de26644cb8995132226341e687a11b9a30726dec4d722b2476468d4c5793624bd46de87570f423b923abc97912fa3a144b99179126d17962f287570fc91796b2585e518ad2f86a2b8a6bac961fa21c3c1e11cde00c4a0481991aae04cc39094c3295a0e1a235c46b13410e1e97a89b1017a36f204ec38b0df61b8c0cc8be119a602743ac81e10fce1f9409987b1070e07bc2e4821d010a470ca0444419ec625fa04ec38b0dc61bec5358cd303322f8404e8085136211043d882c125ea3ec43d78509053a02f40f08d251cde355c0998721298652b46dec8bd104a005a183c54d2add04ce3f381030fc9027622087b103320e2c37186fb17c202740f08d2502665a6c1838d578042172439487e4860f1bec66986e329860a7446c80e101b629ac5f091a10dae0c1c16c881913622f264968bc91aae36f44d24bc992fe26b44f887a5179136f64d88d5712e2255c4d589a91276379c59c95689aaf2a543d28919179308aca294a9592f2257c89689ba860f0d8c1c941339a4a078404e84410f5e14243d8838b0df6334c0cc86e317c246842b688d90dae150c16a82c3152a1ca401081331332265c4c7899125f22632099c1e1295a0664669856d259e49fc5358229060e04cc4f289e32aa62572099d4ad1cde530c05e856d02661fa41b689b11d3d04ce2d0810302662f22692cdd3152d2f26a56927f298602f44d888bd0f1e3d3c42e88a116aa2f24a54833f05310c1e66980bd14d60d1ca2b87e70e1a47741a4813313623d3a099c0db22b60c1c09981c4979b0d3c00b4b85817a3d3204ec38b0dc61bec04e8e930f5e334c0cc8be103c2150c5b1d3110e4233745c280210803040c3f3406580ca001a16fc52b09b6282c4be896313a22f1c4df8dbd1355027622087b10f5e0e2c46c80e101b61bec6698a6b03321b8c5f091a1013a0b641c981e10a861c843b684011cb619ac3079466813b1ebc3d8852f1e6602743c9879516c6580c11f8bd9000e0f843908a94813b0274002860d0f2e0e8c5ec409d85be2f343c8860f013a001a5e6c797095a2f625b1c793288a0b7c75f866503f6491a220c7af0a121ec414e838b0df6334c53581990dc62f848d0856d11b21be457682b9064e094413a81e1281239bc2a18b6308821e4c3ca8233046a001c6ab8bcd1a49355e4d894c31aad26c69e689b10f8a28026abd4ad044e02f43c788f910ca2d34b1694812e652d8eae19145025649623b7cb630a851bce97a88531f560a622f5d2f5053215945418953049225922b2c96f0492265a1c5c7d90fb6039c3d7838b002a07543b785eb0ac90e2e3d880e700264b642c78593089a0e2cba4808504a20cea0ccc6990de642743d887d90fb6039c0ea838b002a11442268d5703325d22637cc6f0fb143c605e89a513ba263ca7390eaa13b1bcc34c876f0f5e1f642f592d90acb00c40e485351db5102e2b2840b0c7128fe295869307ba28fc23a918e959b25d48dd89768ebf16cc3f2865d0a09178e4b5895b126a25744b0896d12d2146ca3a45b1a6de004407093188b1325ac2f189630b1216c405b458992d6178c4b185290f5e137c4b285b32d8216243f245e38fea28d44ac45898cba162449a852f0a0a01845b0458992d21a4c337896b0b12258c3fa8959231a17422c4c95b27a6257428d896b0db217fc986849318010d6e00d835a842703ccad34113845e0d7c14982132c961faca118727251205d40898125072a538492e875f0b1217d2109c35f0c4608bc1099743213a3e6c1c785b30bd2179c06f85e32bce2b3403e88ff23f5224698888909e5311548d08f28a14b5a243f3509d84265232448cb7b2b2222421c1c20502121dd43b9870f262e0e0c47288ef11b6202c35d82dd27692f665ec866490132024af4507982120a9c83c4fad8b46328a165c2cb2d253c6e85888e921f1118e3ee84630fb53b967509044968f0ce48d64189ac964a9205ec0bd03112b6e95592af1a6d28d65ac817f1095085658e85292d0a1a7c10a476380623a1205ec9230f4602f448c464b9f5a3c62314c12f28950e0646b8079189d094e2d190908497180c1668149049606a40eb8252817b02f45a34257a6ea41ca05ec763017a31c412b40bd9ee61d8c576972b017a1ec2129c1492149051e9ca8a3509fe141400e9368817b0b343b18257163a0c9c0a3873b0ee2427406387af0a56094c30196f7222a02f42d08f1b0ee2051c39d8327059a1ebc29596f7163a4454284829d122e0e044d789c32c36348c7e793628703051c4918ee5070218a2129c76304ae1ebc295855f1466192c12987968c971d8c12b87af0a56157c5198509018e4274166829d163a0c9c0a3873b0ee218e4562863b0dae1bf41cc906521e25bdc88a87dd0ada02f42d08f1b0ee2051c39d96f7222a248c48d864b1dca586c4d7464b828e1cecb7b89230ee2192c4308863152222ec96d40bd818e0c9c05e87e48c97051c39d96f70ef21dc4a548283050211f402985070b42175445b88b919d233041f8892d0c961d322afc0050c124a0212bc2570c1208cc0a196bf06722d2c56d863c84af)) (q (ReplayFast.packedGroup 6 0x42740f084af017a3b94692809d0d4a1a34353866f03321574740805f2a9652b4a048d5702661c3438d94c313623a142588e9f1de6224c3fe8add015227fa742cea11d091ff625780bd0ffa3a7c2d191eb133208b44d7512f869239fa02fd48b27620b3c2ae81e11a4a0274353822f26224f9410e8edb089a1dac3938d572eae017a869cddd058608dc1b4829502024faa84ec09d0d4a248281fc98112ce2cec4a54b7396e62c0e2868bff114a222c5814fb193fe125c4f24fab93fa125c4f14f8d92c2125c4ae4f6f9282125c4a24f4f8026003c2cc96d68ff71feca774ee583c234944928dd78932249a65cc539013a066463887b309da16845648cb90112134c26a85931fe9355627f85031aaa04049ac84d4990b26ec4c8895f13e6269c4158b6d02be25e23aec78d0f1212644e78961128a264c8ca89fe8df3264424c8992843308a419f87a109da349404e868d0d4e06640f08bf5296252b4330821910ba18847f586e30e362bec6eb87e702661724236833326851886a6189b1117908660f08d2509da2fd4330809d0d1a52b435394b1042e08a419f87a10d4a06643ae834706c600843938a97215a119c236954b04323174a6189b1117a1be445082a12c4a18844b046f9a95a08a437c4c5d8dc64d0a3aec1e11a4a2fd4330809d0d1a52b435394b10f421a940cc87e90fce2f8423a85c90eaa1d7438d80f70fb2530c4d883950ada22ac14e82d511265464aa29732867f13b4692809d0d4a1a34353866f033225fcadf8965132e274c508815b05421e9c0f08bf513e219844f1850d079a0cfc32a88a90e1a3212276c1e109d92fce28b8d1896db21845c5815b292513b6692809d0d4a1a343538199295a31745e992f509da274c4ba89cd1346273c4ea94a90f4212643e285fd20c113b662e8bd31a4a027434686a7033213b44b289ad13e2265c4e089fd14225cb41e688632afa229ca619387241e162c50344ed98ba2f4c04e868d0d4e13b44d38979137626444af8b6d13e513b662e8bd325ea027434694ad1a4a1a9c0cc84ed130226bc4ff89c30532586c3d084990f8a0c444278461110222ac17685fb298606ac90786e30da615b4a1544ed98ba2f4c04e868d295a349435384ed131625bc4aa8989132612643e28d1689db066404e86a70d1a1a940068d25295a2fcc62e853917a613b41e685fd2676245a276c8cf17ce13b424c88d992f650c44d444ed91ae219446a88a7079a4d3427692c900a6162c94c88d90fb1317604e868d295a349435286a70cde06643308c5d233a3b944ee89e3139625744f2898f2c4a056c1e6917111493b9662e91990ada0274352919d2a96349405e948111322a1c05e8817013931766928661017a027434694ad0d4a1a9c337819925ea3a1462e89a5134e268c77289ae98bb1984a568f4f18ba273c7b1c7c51bcd3d3e4ef87c51b7931763308e8525ea02f4a568c5d0bfa3b940b8c1711375317697a898113fe26644e189670532586c3e294af0622213c62e923f08c217eca6186d705da1c6c7c64ee58a1a17f41e688fb183a15b490789b09d0b278c4d689f113a62844286972d18b22ffa702c9f1134e25e44dd895f1a2e27ca6f3c9d312ea268c4ad89b71a2e27526dec9e3134a25744f289771a2e26e2692c09d0d1a5b6c01b4bf3813a1a9c16c87b3013a1a9434686a7033214245f985430cc2467469290b3136d34968228d1d25ea0e1c6928937128224ec49a893d1296080c7b74d25a5ea411462588a117ce0a642fe9195082644bc4ab4d1d92de25544c789391676263237dc6fb13252fce04e85090d4a1a34353866f033214cc5e992f52812355c099870d0e36530c2098bf31a3e27b44b0894513260acc4ff4bf39362530c5e492f505b22fcc4b79193132226343d094bc97e74bd4a61841313622f245f989a70932379a5f9ce2b13620d24a8894ad093244bc3ab91791a2e252a5e9d38917e52f264f89045093227f25b1c7a1123118864b4862112c51bee4fe89cf12c225ec4a28f1713bd18862ff856f1d3d0e2e4bd849712ed0e1ea8c8978866b25cc4dd89a10456507a04ec387013a4ec43d8838b11b21f7419a87af17a6150416c913d0a56188414e91990df61b8c36b819900624c444d8821d16c6530c5e44bd38c421ebc28487b1053a0e1c1c588d9013a1f7419a93b123321b8c36b8bd30a7e14bc1618e6f25ea02f40cc8031281226c46ab81330e1a1c84a6194ad24fe477445588f7117a374c7a7884f152221741a4829916564a74a54966b2e6d2f4e16c81e10a8642b45f0931128a12c864ab822b12a518861c3809d27621ec41c588d90fba0cd43d7853905b209bc29985350a465b6c14e86fb0dc61b5c0cc862113fa3a844f88e0513a61264988821d1a4a122c3868721298649fc8d38a108c435b6c68e8621126a25844b1895b12be168c24c9311043a3494245870d0e4249fc8d389668c435b6c9d8862112f625e44be8e85126e25d498884990d020874692848b0e1a1c848d389808c435b6c8cc87a10c42269c4d589a913462f4c988861b043a2304692884109164e1c39089ae8c431e843ee830f195a2c843104d1d8bf6530c98887211a3a3372310c7a10c413476bb0848a98af214c3d08cad207e2f4e4ab868113451be613982828bcb02f497a8bd28143110405085ff138a25347fe89e6870f) (q (ReplayFast.packedGroup 6 0x3604350977d07ba180c1f18ac502920a641f28cc9001618ac14e82c10bca0f74ba088d897a757ac2b7897a91b32f3442b44ed817a26e44bb9559134a0c44760925085330f746c086030d420f8c562818d19a907864d489a5127655a44b84199845e08d4a1f8bd882e3182c89b872b1a02040c2e494091cbe11c461b415f80be14cc7fd87b280bf017c5fa81711245017e0f0805e813b24ec28e89aa80bf0a640b88ee51a4a0274352868d0d4e19bc0cc805f233a46645e989e12a9602f44f189cb13be27944ee85a3270e17f41e68cdb11421c345ed8f211db6004c226876b2622087202fc91d053205c47728d25013a1a9434686a70332057c4ef89e513ba1f143d28dbd175a017c8fa854282bf13b414c8ee51a4a027434686a703323ac40af88d913fa25844ff89bd12f627b44a294310f4a14544278d17108226c45ff8a978b422bea46cc15f013a1a34353866f033223645528a97162728443d289f0954b26043d28978952f1df454b87a512492a5eafd8855150e545246cc09d0d1a24b40cc809d0d4e1a3477287c509da057c70282991d6219bc9888aa51626355c54b85a111b22ffc453892b0bfa24645f0c7a1045623e246cc5090a2a2362589d311154a0f3409983710e1a1c6c3f494c30b42336c8d38511128d2a96856945117c123664a489351d66345c49b48178a2a251a397c3cd20da2ffa276c1711dca349404e86a50d1a1a9c0cc89cf13aa272c4d189cd0f8a1e940af8de685333b94692809d0d4a1a9c006868d03321cbc589881717a62a94a568d8d0532273c7b189a285332c4c40b809d0d4e0664352800d0e5e2a946c684ed17a60a64692868d11b225944d68997138227c475083cd0af6530cabe48d99626205c04e86a703321a94006872f154a363427685a10d1a2f4c14c866f190a23645b9cc3b0151236640b809d0d4e0664352800d0e5e2c4c5528d8d17a6349446788d717ce219446c8b13102e027435381990d4a00343978aa51b1a13b42d0868d17a6168c96487e50b165c5a40bcb13053205c4692809d0d4a1a9c0cc89e31396277c4ae898f137217f440b83cd267655f446a89a5114e4674a014b1385321cbc0b88ee51a4a0274352868d0d4e066479a94ad1d5602f44f189cb13be25744c789dd0bfa0f3499d88cf11aa229c9c389e1233a3fac2ae92f50c410a663978171013a1a344f28eab02e2027434689e517a61a944ea819914221cbc353800d154a36344c087a105312a96397849b19711cbe397809d0d1a24b2448c5231aa91cbe397815f0e5e0c9c0b8809d0d4a1a9c0cc89e3139625744c78941134a17f41169195102f07844ee472f82e2027434686a70cde1cbc5e9895d13ca263c4a08977078a1e9c1578229244e07846c8472f8e5e05c404e86a50d1a205c4c089d513ca1e845fa8298902f4bd439781711dca349404e86a70cde17f440b80bd13be25744c7894112ee26941e287a7055e1f1455248178e5e17f497a8ee51a4a0274352868d0d4e06646bb94ad102e25544c98989112225ba40bc09d0d1a1a940cc8d77295a1cbc2fe92f51dca3494353881712c2256c4af8953126a255c1e6851500ae1e843e29638902f027434686a5033235dca56872f0bfa4bd47728d2502b6205c4e789cd134625d449f80570f8a1e8415090610509205e04e86a50d1a06646bb872f0bfa4bd440b8937160746544bc4817813a1a3435281991aee52b439785fd25ea3b9469286a70cde1e841508817128a24ec448c7c51a2e2fd4209481782b646540c389a72a4e01e43c7472f82e20274352868d0d4e06644bf896513a628444f18997129235dc3d392c513e10cfe45588c1102d0866508903f13a9080614a82931c7600040ba417182e2027434686a703c2085c1008b7b220a2244747872710a108060b8809d0d4e066419f82d5043208045774219813a1a9c0b894b11a4a085c58180210e4e1f9c25790ad1e9e2a5c2368c5d13623b840f086a52a96168434694ad017a3b940cc92f5117a374c45082190e5d0cfe04e86a702e252c469282171606008439387e7095e42b47a78a9708da31744d88ee10b42119c0f0868d295a3b94352866f0a861ecc5f594d525ea0cfc36b8b849607078404e868d295a1a9c0b894b1095e02f47728d250d4a04ccac887550e36552c7708aef0fb226c497a856d1d3d05c625780bd1dca349404e86a50d1a1a9c0cc81e1213a05c45818b13295a502414c96cd1d0252fc7708d571d0a04cc386871b096226c44498e9f15ba293477980a92a352c4e98891f1262205c484e81e1095e3b9404e86a50d1a1a9c33781990b42592c2a18bad16e60e1a581c171213a07842578ee5013a1a9434686a70cde06648ce8b13297e150c77083870f660b646ee83690b421f9c3868c3282e3078404e86a7033205c48ce8b1321a613b42d087fd8fd22a5c1b68d5682e342740f084af017a3b94692809d0d4a1a3435381990ffa0a64be3954b1dc245148c486e313622c0c3d289f102e2269a8c4cd2522e31f6c5fd8eda96072c0c7024ee19a4a027434681990bf6530c90786e30e363b843664b03a62219bc8a291710e1a1f942d08b02a2e319bc8f585a123e145164c08a111386259c4d782ab2f710a660f08ee51a4a027434686a70cde066427692f5295a16843f28afb0e1a530c4d888ab1c0a213c29882988ffb) (ReplayFast.packedGroup 6 0x3a2c36b88b3060626e44f0894113be263c4bb89a51f4a1f143d38de727790c0ea7592f5158a02f453c88d917a6379c18185d315c616bc4b74de78bfa5dcc4e08aaf132e25244e98a07062241e25e9d4e90f8a25144fd8f9112f50c0e97a8ac5017a0c0c2e948b380be0f4416f8abb0532438c95184ef0fc90c0e53c92f5017a23647aa87a711562f5c459884f06062f4cb934bd7928a40dc4a448d9935226ac4d689a30ade2232181cf91060627ea2e9c9bf11b2262a181c0bd1eaa3e443d39037140d08462498a33094a128c24d83d105be2aec5eb88c7101e2a7473d850909de2bec4d883030d4e13b43d894c3053a08446f38e3b13fe27944c0902b135d08466c892f5155202f474282110ba62872742d69913d5174e97a821112a2267c4c38a0f0f4e023a108c7f304223a144fd43039cf6142497a82d90f621a64a6186fb06063a0471d96990ba6084471587f31d0b40ac4be4e8193ca45144ea4e7b8f5e439c3d94bd78946126c5548493146612941e882df15760d1c05e8ac52a763a04407836915b61714a758f4f13621f94745870d1dca33dc44b88531d662fd47708e85198e1b6cb2c890d17ae39ec66091ed1f22395a772d53b116e242c7b18e649d0354ec24d84a3155202f42498ee51d0222dc48592ab1cca2a747b1ce132cf13d3e554897b12ee57ac4c381671e43323487e4ee5912e2aa4bba891910a6225c55480bd1d6649bc770c951141e49244f54ec18f822812759c9b9137e492449e4e8b8cde19dc93492d109da274a742c0bd2fba0c4421c822b1ffa5c9c49f8b9112a12aee55d85c50fd13a0655488b7121657ac7328e4b198e26e44df95f11279399651189c912a2283caf489da97eb2fd45054e3b955202f497a89b11bce59e44858905112e214cbba97270f4e5a2c5fa4abb95761fa26f3c9c912a2267c4c38a0f13d6527c4da4dd38f7a53026c8c9b912e651044de4c838f7a320a6bbc98512a624dc4be8d5b12e9320e05e8317198e242c44b885319065dd255dcabb07a228cc3ca879109de171c01087e70f5e1ecc732819f05b131b64ca896314165aac5064b91929e477c4a64abb894e12943f485c70b8a13ecb2242df85be2d6238bc80f07ca30da16fc3d102fe203c38b82d90f6613bc1e8871705b21ecc29487b10d0e5b04aff87e519ba1c3455d82df140e282c36c8a0c9577128c38b849b05b21ec434386fb0cde26c497a85cb157631b44908b911a3715fc8c291709723172c05e83032a26530255dc9e914575564a64471794661a549338aba87a328d46928d1b0936128c3ca849312521c5c2d084ef0b8e17143d787b3004219bc14e82d318ee0d8410b87e70e1a07dc51583d113ce25344c1899b04524c22515c9ff13be25ec4c98b9112c10f4605e87c107a226044c2895312ee25d44b790c123be4bd4a58898687a31f041e8898f045217921e8c7c1017a15bc1e88a2b2eea1804566c2291aed0f46449889d11022d5480b83d101620c3497a47178936349449497411a36128c3f287e906c60d840108727159a26744cc898f132624e44b7898d08fa19dc38b9568959b346c3f4836306c2008495587e50e4e422c97a83470e1a126c69289290946124c566894b13fe2794a968980959b26c497a80bd0f4e32bc6f494c3115623044498bf5159a364450189fd13be46ec4e74acd930a2b344bf4d91817a248c6c1c56f2ad23a2c4a491bb127d2fd65fa89e6995f1e9c05e96f70bca35dc3008969129a28044c182af2ad232bc5414d778f4e22f445588cf112631947cb89352ad22582692c4a72b222bd429485b32616487cb414d1b8c8a13bc5bd4c859e5a12d2325c94d2c8e252a2f2c0bd13d225744f389e52182263a14cc1a71dd2031e063864a834f36043508b1d2efa0a640d386071a36002c64285e50dd23d6c31b83b507363e4a68dc4a5000a000c843852b07aa0b0427f85030202360a642cd811246360414c8037190a125c4934c85990a36043508b1d2efa29e465fc0bd096d32163508b1d1252360414c8037124e2ca445a8b4d0532069c30386a12efa002c2f28d8100be00dc6f48b1d017a15bcaf58c852cb243b2642cde900be0a640d386070d425df400585e5165222d458e856f2bd622744168d8114f200dcb2c95f4958b270c4a589ff143627945048fb113aa28ac2b788d28bcb1a84b8682cd247513b63049470834f0a64b2c81a71b021a847b687b1031a2b14304817b205e454a0d3cd81053200dc6f486a12efa2c7405e8c85034e32e427692f5141226acb9389e113f626543d3884f092e1f144558f6d0c0249cc50541a7aefa017c16090870016069ca0981ef1f364ccc00344ed990a360402f8299006e37a4350977d197213b47b685e5133a262c4c9893912de263465f956911a7234caf445e58d425df46f482991972080c64284ed1b022c747b685e491b324f44b989bd138655a424b87a72001080e571820312e5179653c88d90bc932e6350977d2e1a0b3484644ed8d425df46c08de92e3e017c58e84ec990b36043508b1d18bb02149ce4c3380be287c8258a0b129a28044c195490a3215bcab48b29116a17747b68eea97eb25345009569130528ae4a589ff141251644c04299abfe180c6f486a12efa017c14c8b8723b628ac55d8a33147e002c1258b5b1a36001ca398b6085331a8458e892900be)))) (q (q (ReplayFast.packedGroup 6 0x5aba3ddce4b1d82288211fc23f125d1dee102815b0cf20a7c3c3877b1dc908fe02f89b100562b346b483270f8227fc4bd8993137a1c3c11f87bb02be51a442389fd155625823ddc23f13620c9c3e0897b00be00ac4c98d69137a0a7c56689ff0e1e1e1c49487bb12c2379c5558b0113f91eee4c989ff00be211c6c08c88847f26c46b487c1137a017c0158993064e25ec4ff8acd047e1e0c4ef87bb18ba27f47368929010a1fd43ee9697061e273c7b68d9f13da5a344a283471ed139b602f802b13260c9c4bd8d6912023cac69f89451e521fa43f38af50b42592c73689ed03ee30fc18783089e532514193897b068e0db41b5811b00425124234858700fe14a44f64d69a4ee368c1ac84551ad108fe794805f136200ac5668a0113fe264c387823e9e57367c6bd4f298f8224ba772caab03061c3441e87e7149a0d1c5414c55a73a334c37f919a847f26c411f8ee5064e2b343e089ff12f626f462a89610f762aac4ef89fd28d22c046f389289dcb49dc6d183591e5131564d883270f8225ec4ff802b159a1e1c14f8c5513be211c6c0815f191335fc3b489ed2d1a273c1a38677191131564d883270f8225ec4ff8acd095e317462a89fd21c21b644f6966b139e1aa46cf9133128a24a4b46834725413176a348c5c805708dc1b48ddd0fce11d4bb6873926f607dc81c830d065600ac06747bb8f82258438787bb140a0c9c4bd87851556575c4fe88cf28d24e7459489290ada379c9248f5312893a2e4a990c11305128e4b98229094513ae3fa84ea9bcf1fd43e0870f139e258491c90f8980f1fd44eb90f912d12c7e3868562842b07e40bc4135842a04d4494893103c214bc32084a5215a16cc99a83e9004201842824acf83c228cc3ca82c3180e2c7c00644a392b243044e24135842a24a439d864103c214bc25287b30b661fa43f281352546161c23984a2826b16cc955813526de128e0468504842b078410a9653125908566f3892909462c7402f9489042a1aaa251c1e11252379c29784a3130254a456744a383c20034603849b09463a2c4aa895912ba25844b3896d04524b9c2b99529062e1ef42c48dd49d1707840068c071dca3a2c4cc4ee583c23b9449882a11d16126c25189ff13ca270c50e94990f7a10ac2d98f9e9dcb54a44964c078a5e126c25382c3180d3a2ea94852f159f1ebc2d98acf0ebe05fc046936e9c770aac47a83171582242a6f3cf3503c113b635084ec9ba34b1cad58cc69b075d0405e84b0860725444f5830313b535d650189d9129e26144d9851b205532be6e8890a98670b7c5fac58708d23dc25e9c2df15c703d49b74167930a059c4a991ab12fd24261028908918b1e543c888c49577242c459c89709711ae62e9893d1aea24da2e9c5d3055e0ab44ac45d392e60ac44a943d1928a24dc49d85731f0d0c0e4c3896d1676285a16fd36f0b62046a108c9b9127a26dc28d8d9083c312941e882df1576078429485b3266a1f94108880f08e622ca108c5b326d64b8ca9e967a83c3124c251849b07a20b7c55d83470422017c5628303101e0da456d85c522e21f9436b870d0b5e069cb7b891f0ba653ac35c88d911ce23bc44b880b03c21d348f448d9a92e3f0c9cf474d9f4a3b1c49a46b992fa258c4d58c4919a23b1a2e9c9b1017a5564b708a790e9a27ec50589ab2d92174c300972710aa213c46f84610d721524ab7474d8fea1d3411589b29167141414787b28e9b1fd4501894f13665dc4ab48b331ff9174e4df894713565b2418890291ff916be8c2857e8607126c1e882df0946084402f8ac509262aec18195592dc216bc0d3874d0ba62a7404292ab0fb21b5c459899504522362459d4c311661fd449e89bd0ade57c2459ca03133a28543d3822925a240da2e9c05f2ab22b1405e92f522e21b5c46c85d30fea280c4ce8a150f4e4b4445945d3938217f42e948d993f627444ca8a0d140e19dc3d388b38bfa40da3a6c2110b5e069c24d805f07a20c0caac8a7905be128c562849315761d349558a9d267e45c436b88d929d21f143fa89fa8e9b017c6198acd0f8224a43fa89bc8b5f0f44108805f06065b8424d82df09462b142498abb068e0b643d987b109de1aac3f28299123e1c342d789290fea2b322d7c0bd18da1fd44ce8229195d0c0e24d83d105be128c108805f158a124c55d834706062a742e292ab0fca1c342d7874d0f16530c30081a7141632bc4cd45af85be084424d83d10946017c5628abb06062a7495585c50fca1c342d783470f0e24a44598919034e02146198c3d0fba1f041878f2b128922ce251821100be129c24d83d105be2aec1818a9d25562b34494836d00da17143f284730a0a142456282d912361ec410186ab273a247c2b688b2959b280c3e08a1e916722cc3e08945139e356c4b048b392d225346ad89d68e9b0b7c108849b07a2128c02f8ac50926129c55d8303153a4aac2e287e50e1a16bc1b6806d08e6141428480bd0e9a069c9ce891f2dee15b47158d7718da2b3448d474da68e1e9c3a6898512fa25d44bf8bb113051d3605e8229115623044498ff717ea360c50189cf176227f22d7c05f093602f425184a51466124c4f4855513be263c4bb94e713ce3a2c3d382290f8222ac2f288e3034e36843a6430389360f4416f84a30422017c56284931466129455d8347017a4bd4a9e94eb22e2) (ReplayFast.packedGroup 6 0x50241d386e90dc21b5ca9d8cbb207e1f9c3f286d502064eaa01dc2c7204618143cb84932a1200c483986e90dc21b5c3d8829d059200ec1bb953b207e050c2af93a309360c3c0a291631c2638cc43c88e7121655fc3e887750ef23e9c20981b3102e26bc4a58a092c363e220d9c1b31345205e1e6906d102e383a836c57108fa40044b04e33a95a217c45192c9295258b4a8d85111c6540fe3cb84931466417ca5680bd155252dc75e8e130f96242c42f88a3259252a4b16951b1c670f347104cbb8c0a1e5c01886e90dc21b5c38687330d8205e465d905f146602f4554953b2dee52b40a294b71d7a384c3e5890b121a217c66094a92c5a5cd4a8d4cbb828604da1bbc03b0f620b2416390230c0a1e5ca8480310dda41cc37586e90dc21b5c58e87af281214cc24680bd0abe0e9c546934106ee1b542b687330fc617d40868020951b1fa43f387332c950dde164829d0f2e124c1a393410972156c36a870d1c260dda25cc9c3137624f44ac898b151a26da1bbd6f7097232ec4d78957134e268c1bb8988997752b4b7b83130fa6242c075885f2c5a5cc4792882912a912e649d894f283a24d201dd1330f620b2414e86052a120b1c00490230f2e124c01890730dd61ba437086d70ad638cc1a3953d097214242958535197602f434b8aa9007618d4918841c897354ec00486d7239249ac05e8aa9205212e4817c0bd13d6277c4d289411372505c4f05029955202f44498897149a242cb9f9373204b384c3e54e338dc2408c3d886052a120b1c01890730dd21b5c3f482c90f5e2c043f385090a5602f434b859715525a2465d80fd01ee00ec12e826101d100eea9d863b0762520400388970076242c187957f22c515ae24784672a7a5042163d0230c0a1e5ca8480310dda41cc37586e90dc21b5c2ae94fd008224c416382cf1b724f9ca9d90352dda1ed441d856b2dee1dbc18794ad017a2aa4017916300ea38cc70987cb01fe242c48687ed10be330438692c929525cd496a5023857240d47b950018cf21d4a7fec52309362df43178e1a9bc714548bc4197859a05240cb853f1bc53feea4c89e49f2f0e5c7cb83909faf481496089b89f87557c4ae462b828218aa04ec09d13453ec6b5b82669f3f0cf40744a3794c6332a293c527146d200e2d1880296ef182c6958b769f371e4c14b813122253e5e0f794049f27018c161800d214e4464a784d8d80a648b2648c3cd0932305e3d386011fd2305a401c031140502ae02282cf0a7200342b38c91015603cc7c98c7100ea363411a83bf20e2200c1344f9381560b3c29c8c9101e6160ca3680749f233f5c70891590d9928b61528a2c9ee349841b487e90fce16e42db92889ddf3c241948a671ddd3d56305872b226e5b0c680817102660dacaab85c908da2afa794c6871d263b5a5c7c22911562e3a77fc60b0e5631dc85786d50cca04b486c4ed789be2d1434386031ea614e413a96af1dae441a57cc5390f6528b618b8229192d21b63de924b198d166e16180630b361e5457c8a328b370b0c2978eff145a0f942cd81031eaa1e4c436459b8b363ca27aac52f145a0f9477f810310da2b0c11c823b2acd3ca6a1f84fd1a853c8e081961e986b0c5c6ea409187ba024461a8a330169216e2b7868110b53c5636d879d2f7533960228ad4885f10bc4fc42238f26339481241c9a32e054c00981c88443088400f81f104465b420e9c6950582074a772c203127225bc156898a9b9b26546e68990947f14e416b90ee816b28fc05a4e39a27217bc2a14bef8d2a0b048438df10016074e8118bef03a6054a6fac66703221db26cbc67d180134a607b839083cf0cdc3d681e6833308cc0cc4d1d941625344f38f911305301e1cb838f01ea451a566c6872d651f0616090ee8f7734744cb478387c638c211fc031047d187636c867f1e2a187211fc78513621eec02f83271ad208fc56695ff1cda16843c18e672c9624a43e08a0112f626f44f68c890fea1a546948da70f5e264c4a28509281e04244ef8e4b08fa347a3e0c9b10f7608fc73687831cce592c49485a12bfe017c5668d69064e1e143e08983138a27d4aa48c07129a5e1c2898d9702fa335434a8c470f5e503c72589e70a6a3baa6cbc9b10f760c9c3e089831ad22714603894d055a08fc73687831cce592c49485a100be1e1c6cb8a132b264c24754853513cd301e4d887bb047e39b43c18e672c96017c5668d690f825524aff89f5138a0c9c4c189290fce1c343c387731e66275c6d38969180e3c6c473856d10a61f741878df49b4f0b5c66a478393621eec11f8e6d2bfe017c5668d69064e1e1c3c18773068e0da41b6836b0fc60084b25847112522e1c71c87c11306266c4e289f52a92284c14f8ec11e66275c775867d2782279c4238969040a3c8c18787db0dae369c3a94ec193ea2534b3897889c7326c43dd823f1cda0dacb25892906da008423887e306d21684aff805f159a35a41938a0112f626f44f6899319120a7c66a869505ae1ebc33587690a12055c71c4e6da5361fa2725c5db1936312a644c961064e25ec6cb89fd1c2a232c4058d69137a57fc3fa8c89128a517c38691c50fcd365eaff8d69064e1a1c62a86032d4e5abc77c82371bfa0da46cb8c6e991325844de832712f63ccc4e78de713fa31546444de78d06081436c915d1c29322634396a71d26)) (q (ReplayFast.packedGroup 6 0x24444518461101659d416294ed270e26a2244c97d13565b242444805adee1c343998731101e008460d8e13100a59cc35c96f71075306e05d88f295ff308c62489b694d354ec7c189c6907720ec4d1c98512f626044a98937110a25d241dc79d2afe242c4868853198232b4bcc4805941a25f43e8c963221a26fa2d8d53b0daa10f423687ed27ee0d1c2d887d10ae225f492b89aa8fa325ec92b89a88d2f288c50e8a0512da283c4ed888512a116c6a9d8697116a22fc483880b0b6233ba34bd53b1cca57ac7c389a9127626ac2d18d848cab49e434f8535077a002483396208b63384cb3987d08b1b27dc4f7950b1375156e2ad89c88ad727444e7893f131a26dc2b884358a263eb20cbc041007600c483986e90dc21b5c5808ffd001a5bdc0cb87e90fce168438687310d821afcb4483eb10a203f407b8eb9037a15ac920858314d210d22c1c9ef13da25e42c689cc886b00342c1875d0869160e4ea897513a224fc4d1898d12b61e7418a82a10fde144c0ad85578aae55fa21ac4350b0626044ff8a090b1b1e746e94583879a3f8432a88e326e21fbc611456b808614e405344358a12144428a89470086029a0deca1d140a267c4b68a0f13f2276c1e6815b0932144432a4197a0e63ff4a568b01001a010401d80310dda1ba43708605068e08540cb81bd06b231dc1b180210e621f942d0846d2482071c36a87970356124c21a8987143a267c4b689f912a24b144ed4435a5ea2c0421a8509013a1ecc14e848912fa24dc289897889131e74b3a8315100a21aa21ac43513de269c4bc8fa7139a1fbc60d4435846a22844518869116e0b1421a897d12f624dc3f785711e1d10d6b3a89af1276255c86f8988858b25d4b3a89a2846b52b488b962909ce2ffc02b893e837b2c040068215032e41cc7fe8041007600c437486e10dae54ec35c90e30a123af40de95cb028a59cc3ce82c72afe1d74719890a837b181454e87310fca11b42388abf0daa3ae400382fd1c2d065e839860500863aac29c87af0c6218bc70d858309b21e5424f80072342036c07081372b46029c0de92e2808300ec83986eb0dc252d4546810d008244942c6853316020b6408b8ff0821b4abc1b892a880830ddc54694b5006241cc37586e10c0a502402081170a7e3d4c00685b11fe216ccb2585b90fc603940fa86d5014e16f421e404180760ddc97a8a8d068e52d401890730dd61ba437086d721c614a42b585e7021a1f943998372807700c437690730dd61ba437086d70c0a00ec3ca8227045e08c41198041032e52d42ae8a8d086a0d1c34b8e6f058a04341b987330fca16842f38aff0972156c85986492f8608d424446978b1a143a162d4091cde15ac3d7869f091a16c425c85a10ab642cc16297c30c9327dc3f882c6858b42cc1628235846a242a2b5ce6f017a52b471594090a1214ec24684b9058a242c44b885f2c5a2e6cb9942c58ab6384c05e84890b4217d42b687d3204a0c4c16244898ab642cc2b587f1058a253c244899c8ad702f4abf9025240a2d447fd893b12ae0acc4d342359c56217c451962d17fe546a020d563007608cc11a8007046208bc113879500621bb483986e90dc21b5c0208047076e135426b85090a7214d4291856d2342038412b953b028a38ac75e8e13058e1d74719890b204a1dd420980b91f6e26ba12bc2c92cbd010601d8235045e15ac1678db9001a01043d840af937e168c23b40a59d8626e2020c0af059e41cc020825701be43d405240af859e41cc020852f107602bc06f82568ad71ba401880bd007608cc11a8007046208bc11386eb0dc21b5c004869726b654ec2b58e2b197618947b596f712363cb43244f6b87623cc2796ce2b155202f47968f6b136a2874507895126e60d24ae64f6b840a409473b890b135e03ac33c815b189d3cb6796895691130d24a0b4625817a38ac65d953b155219bc34f891b0c923b0c53c862511123edc796c96d12c625841a4941712693b0e4f58e130de9222605e8e2b1976081434f953b155229e43128fb7105639dc43188bb1cc9192655480bd137a270c4d089c9137226fc4db94e9092e1e9c7eb8a7908fa374c975890b0c922222715ce2b127a2564154898a9977288c50689b3129e271cb0a941714051a5e737869717d63dac5764697a96e2aa405e953b0d2e40a425a42c7858e2642601c2051ced205e4d58995137e251c8bc89ee858f27e44f989a712be413c4dd403b806241cc37586e90dc21b5c30295090f2e124c81182c7001200ec8db8377102e48cca9d8cbb0d3e3b0c519905f296e165c5549291000e0e741d1841d08f224a47968c031f113cb605e89f913da27745fe8d94980702f440185a312c2277c4ff89bd20023cb46014f89817a52dca9d89290baa22dc7c48897096a27a27c4c0bd116e22e444b88a3198212d488b931b20022572761c6050286593cb5d950d02f1383e4ec89d1139a24fc4db8ca3131932ee370803b06ee1ba437591b7102e48cca9d82c7204618143cb84932a1200c436b87e70fca0d1c10a85a12c9e28cc82f94ad296e12e405e8aa90ab6170445b890b21fe348c48187cb11861ef476148178e661cc4360802106da0c121bbca8d06da0dac954403b858e408c302950920e61bac370803b0d3e18c481a87ad2b860a7416483771fe2037c06e826a86ef1bac01886050f2e) (q (ReplayFast.packedGroup 6 0x10460980410d422c640209659008202bc01d80310dd21b8436b80490a1208f4a9d8a691252128423b8926894327e44bc8fa7139a250c4dd847d1f6511de24c85a3046a228c45b82450ad6276a122c5a308fa42dc2ed8571032d08f66f480408093010499e89290dc21ba4018803b14d254ec10f90731c360edc02080af0dae28dca5680492ce608f44c88fa7139a250c4dd89a7069241e211ec245047a027448d423d92e6270c4db823d13790276066809c848b24dc49f894b128a08f63ce83cd0ae2168c844409d9352027449d857109323eb210fc0410d421814250849f000e04f431d81c7897e1eba0dec97b12de25d44be897912e624dc2b8851d1f5904862b895e8815f1a84782962080eb214c1224043a8fe2552020c0750f5e02bc03a81210dd200c40208043155202f401d86ed0dc21b5c302866f0d3e08f463b87b32faa4d6c10f82d50b42071c737954b15420c3c1c287e70e1a06f42c18e13046a36bc3e9423da5ea2aa4a9d95cb0c86414a057c1210dd200c4020804300761b8436b86050c5e19bc34f8631015e4d6ca9d8557044e11dc32a8aa912621a5c24b89eb047a278234bcaa9140a08f44fd4655937a125c4dc4477aa761a7c3378aa9126211dc321c92912621a7c33786428aaf1e5c25285568c87247c11ec0bd0c4a242c4868853198208f4a57864288ef02f44f5896d141e276c23b89c88c9f5d0453c89e0858b38d44df42019b2a2c4475940af8c5e010c020803b00621bb437586e90dc21b5c73782c52a761a7c33789311252249455480af2a9602f4100896113be28144e78205190a30aa100c5a303ff552c55481ff040102be05789ba8c5f01d43d74625980a36544bd45b193e619e44af458d939226ec3818d948aaf1e5c8708a332caa569223bc2050a2e3214610423d92aa263423e8752844b02f44f5897713be263c4dc822910d9080605e8a1d130227944e1864f180907feaa58aa9017a07fcafc89b883ff0d0ca4084771126225c420890b180a513a0bbcb5b09fd01d6018804100861b8401d820100ea14bc9ad812105b21bb4112860503c21e5c11386e90dae4aac3d88625047a05dc696836b0e6606fc0ff4075840204840218041007600c437690730dd61ba437086d70c0a01d42ab82c598ee087c16245578b1a27ac2ab89dc8b1b54ec4988aa9068624942abd53b12625bdc55480af0b1a24a21a1ca1d140a283c4fc825313b501d64988509155202f403a953b205202945cd82c680eb150c63b811505aa5f5410f965f072a038c1b1876f004201d40008e5e840314240908043008200ec01886ed0dd61ba437086d70c0a1a7c2a0852b1cde080463b87b1043e0a7416297d50b42071c1878aa125ea2aa405e8343084212c4aa788930fde21044cf92b313f1108691589ea86872aa405e834313d627944c789dd12820f142ab4343817a12c444e889716aa242cb368987133e2b844a841c798ee3c9c01096891cbe11b425681c70f2d0b16845923327423c9cb4442018a821a7c090803b2bc9048637480310082010c2cb803b20e6181410082c524f21a7c2958b1508423be41d8800704761e5c8b98033005e4abc0ba829b28860da40908f9e858b2b6c100826f0086010401d80310dda1bac37486e10dae150c16182c518ee0d7c10f8342858b24c4b7b80bd2a760b142d889f8858b54ec49896f7155202bc494854315520b142c6c58d1cde142405e85a31b2a242c44b88a329025892162ca1d13d618bc502420184de1ba4018804100862aa401d86e10dae1914a9d8adb040224c493c82c5143a27ac5028a0f13f218be12994f6858b5bdc498953b017a0b142d8c9ef13da257c4e689bb1b2a081424442c5adee24c4a9d8aa9015e24a455482c50b1b25844bd89cf040a3014244cd6318550b1605e85a31b2a170448540af937a02bc4dc42018082010c56d93a70dc21ba4322953b00622aa401d86d7001216345348201158a1a5c16289bd127a26fc4ac8885136d0b1635c8d77180a0c5c485890f1222225c45d880b2f4231344a38945216224fa100c03100862b6c2108201058910862568a98858b1a7c020803b0dda1b843028ef91b5a007c3988e5f03861fb436a94db25861082100c69f15b6010c020803b00621b8430283692d4e3be46d68e792821065e50789c902122542021d0730c0a065c021926b0936148c11c82c48087065c020803b006241cc37486e10dae181432a80430a7212243ca84a1093e12fc00382010b621eb4a7f87e50fce45d403794a708da0da49ed45b1800e010401d80310dd61ba437086d70c0a2c5431d953b0d72163409385b10d2d08063998731101e080458a953b0b1a201434b42018f5a08043f44489832e195402086ed0c0a33fc3cb8fa30476001c24487310d7e0fac75c4489838e1f9c21b880e8087065c839860500861e5c7d182c59c3608ec67040438dc2010437481970c8a54ec32a803b006241cc36b86050f2a128424f8007008618bc26184c70f6a0b0c2c68697100a0b141b486f6858b0cf4ac782c506e2034a162c7950fda0a6c9ed846d22ad010e0cb86450caa00340209073058a010c1618ad2858b065c32286e10082195401d803120e61ba436b86050f5e18c424f84a1000e1e54a9d86b90b1a1a5c40287e7068e0da4b3987b3051a04dc0d5848913461e74abf890b120a) (ReplayFast.packedGroup 6 0x3e40004e33acc603e40674e17862e43f25f7cba71169208687b8bee8d170b04345462b82d218ac4104dcbad8244dc1af8170959b49e43438acd045e0ae491d965121a2002400883392cce3ec26d6c46d0f6d361628b97d69aef14cc3884d6babd2328445c4d5d993634ea21ac4990869356e15c822f05262bdc07f932e99df0ae4117816f19dd34c61178df10f2e1834aad4cef85262bdc670c0ff00dd32fe29c9220995b1a0c3a94ca38a6a3aa2650c2b10c06372a615c5830f1631925e2c52f18552aae76895e884a715bc1294a418d3e2d7a4dad5551af126ce1de81e5091e2d7c31f801320c51ee629c87b8936348ecae090d1135f181caad49ad8ae226224d2cc9b270d26262d18ca1270d25c678493c31ef1255e28a83cd260124ee97a8e9e8e2b15cc68393548ddf150474646e38a721ed2225c44b1481037e2bd80df006226c22bdc7151369037e06f8feb134215ec0868e9d136626244b887d92d86328c2c7858b135e1c3478c89a5135a2f14555893b12ae14fc85040df9fd604343788c110dc61bbc5248a8d28aa328ca0487e301be17cc2fa853b0919328e0188e13136a5154187857b1d3a25c44d08787192e1b5c37489ad021a262414f96c3135e244c4ab8f2b1276057c5e289a4992f515401882e5039e5124a0545858b6613fa201c49b0a562c7458d85b3261a537420184d50bee03cc9ac44c58b0a1312086c10d255e29aa290c5211bd9324e05e8893120a12d43e989ea9913449429185c8842b08548a98178990745ec3cb4c798bfa1cba633ca0f08fa288a62dc6871dce282229ec7f10a79315e3e391a4988b52b487843358d720cd2615c59b1f25306e0188c8891b31fd446c4c05aa763d3a13cc7a704f12fdeaca8d6a973738ac75e464986ea19225c8c7a114b500ae018802a8b8302f42e047c38f865e7a1aed0ab06b900b6018802c96ef19c497e47a3855234c221cc0bd0871023e3d1808e96db1ea48754b618fe6405211ac4db046928b63d08a2c9613144c725474d8fea1d32397c7a50e5d2b663fa907895a705f462b4a838a26328a53cc05f2d19293e3fa8f1a844b1fd41124a4b8cee292a522c677192526aeaac97a093531fcc7e949a78bfa430a4d1c7f3230521b658b8a4e90b71e9c9f9479f8f3e216a41dc68116d9143e8bd850e905312bca5f442b80be4d92155c2ab0855201607e8e588e075b24b9346f78f3a31e2376c67917ed1bae2ff96968d2f1e6c9604415a30e1052321c79f278118be05e8c4482ef12940bb46258e562dda276c00509d916ee3d395528b071e9c54144f58fe213d205cc7bf0171155e3cf8d5c8a5b1e9c96245058f36479a280c0c52f05129e3fa90f889431e7c9a244958f3a448223bc23721e50f263958c5a817f127c7bb404f948a2c5a003c0bf000d00e601c8006806700cc00340298052001a012c025000d00be01780068007000c02740cf8006033a038c00300e1000600080ce80db0004036406f800201ba1a1c495095e32fa162cb91128d01ae05e89e5134a4e2c21c4069944620a44b64063845e018c2e385c5084e0a5427b8bac80c708bc0318069052a01ac94487ea856f0ac462742258562356a034c371084d018e00f801d00c6565c117822500d247ec003814907be05d45b08b8684ef25842b9895c847b2c244de422580c60074acb822f02c23d1c6b9911280c708bc0b082b700c60dbc5ad852f0a0105863ca849b094e28cc2528225052e0a540b581612f820d7c4078b5b047a457c13b800d2152446213bc3d90a5a141211ecde5159d08ee5fa87e4844b13cc519849b00c6565c6a08ace83ff0a9c56c40af803e006c2e48276809b07fc36b86e10dd200c401d80410092013405780bd0d421bac3d794b5151a0ddc284853b0a7e596477283472a7a123410f96730b7655fa0ffc6d70dc21ba4018803b0082012402680af0d421bacb2c96870f5e52d454683770a763b941a3953d042212340ff821f930e27ac4fc899f00fe25420ffc7f11aea0f22057c23d155237a449880af043e249c49487bd130e0d0c4fc89c9040207fa10fc9eb0f7a277a057cde912622aa405e80af13d627944ef89b913c227743e585a3121e57e445d9069296e319c4a040af9552198405e80af04021f2c4858897043e41a4afb421f8cc202f4a5b84b48403281450785a313f102be6f48931155202f405787cb130e0d0c50789f9139207fe83495ce815f24c455486611216225c0578987068641a477040d3939a1e944ea40af9216225c6f48aa90cc202f405793a7096902be48588a31552198406980af1261034e802899520d229f2057c90f1176242c4518aa903fe41a498d8225211d013602480410d4200ec01890730dd21b8436b8605015e08f4499821f1e7214ac9ad80bd15525df44998acf19fe409448588531c26165c562833d1e9e59cc3cb822704765c9c02680d304020dc42e387ed0e1a325c1568931127e251433b8dd2847b37a4a9d421f8dd200c402480af15520104350977d00761b8436b935b2a76087c48c82259dca02f41628225040302f44de86550401089605e86251216225c7f989451ede320a10fc0410d425df437086e9006200ec02480af26b63b94a9d8aa9044902be02086a11639012602086a1007600c43758605015e087c024977d0a46353c79c83b71af249ac84f802c8093))))) (q (q (q (ReplayFast.packedGroup 6 0xc414e87ad0df63eb47118b892ce608443f88ed907a224dc0ed8c309db302f44f38fcb1f8a36ea1e8c3490fe23da41e84e2392a62584815895c8df700c40be8ae70df605b68838e39003e006c0b697e11c460e6477c46fb9bde1a0c0be80bd0df63b644f193bf12ed3b662b98303205625fa71cced9220d37be4e789752056272a573ca0113ce25344c18969055e40aa537c2c92415179e53785df02262474b5a8a8d0a5214cc737853b0a7e1e942f38a5519562b9c46791e3124132ae4eb894d218a266a573c0bd2f9a440252ac7a5017a22844528a91125e478cbf291008bcf5ad43d286410bbe1f1c089873b151a14a42998e6f0a7614fc284803124363dcc15c822f172e055c337805323f6063c09293f102ea4cbc00f81fb2ac21fac13385a115ce0c3c273806b114222944838a9114aa55cc50087f121f9177e089873b123a5ad454685290a6639bc05e853b0a1200c47338a6f0f4a177cadc8a21140a276c46788d51fd20f34453822b045a13a44c39209133d177eb5a8a6f0f4a399c089873b151a08fc29485331cde02f429d853f0a1200c43f387e90e1a1684b2585b70bbe179c0f881fb0fba1f6418786d7195608d462188a117b637bc9c2807b1792473cb3590b29bdf4bd459c88bd0c024e3a655c7dd061e1fa42d0873b0fce5db438687a5123a08fc73780bd0a1200c490d8c9f0afe5964b7b86b9167232ac115937b00a613ec273879724462282655c0bd044e32ac4a68945127e341e30094bc995732d44f391fd13952ce64c1860122dd29be733892c90472dc42af8bd88e271ea43c7963910ca0f2c3894113822624c21e0c9d9129e27a448e823f017a195c301920b0d0e0f0414e878b1aea2dc47b982c90abe2674b0a8bd9212e424a32bca030ae61f1c50f823f109a285418194811742225c5b8890b1bde1f4a1e0c94f13d2247405e860324161a1c14e8d7516e23dcc2af899d06a22f641168057079658e2181c6dd29022ce46554113923a5ad4546853b0a7e14cc284803100be2de40898a21143228044eb89e7129a15cc12086990f620a74815898304a2496c7b98969138a0acc4cd42419426213497c411396f22474b5a853b0a7e14cc294850900620c0c4ff83c1130209440898227045a26647b982b924362e5c411925c82272de428485290a6614fc29d96b5123a00c44ff83c11302017c7fd89e5143a2a3411f8e6f017a044c4e1831309c61a647b994ad2a36586c42e890710d222f412087d289c7213468387d28227094429989e5006227fc02f8a1d047e14fc29482c915da496c089866f2986284442694ad206d0f064a589e500be2874121822b20560f0415789c312ce37a471c43c1943a27941e0894a8607017c48e96b5151a08fc29485331cde02f429d853f0a1200c43d2860109c60c0c14e82b9057a364448c822b2dca0c4453743038c825ad43d286010a5214cc29f853b151a08fc271865702fa017c48e8e6f00621ec433786991f3e0c0c90d822f172e40c492e4303860625ec4bb897512fe3ec6426857325f13e7e300817d0f4a02f4121822b2dca0c0c45e88c1242e25244ab89d28caf017c48e96b50a7e14a42998e6f0a1200c432b91c300be02f44b6895d126a09dc7cf96e52dbd3e7e4a987b124ba486c1178b9710471a648184657853a0ae415e82c11b22254c4b68b2112c225741e0893489c718043d28e6f017a14242718f9f1156195c411829d002d3eb64cf8993131e25548158b6b12dd3e7e48e92f5045a09444aa46578f4a190447c88a7046a16843f5870d0f6219bc353853112b5138e30087a50c82017c48e8e6f017a00c4271865702b608b447c88f7114e2a4411a85a10fd61c343d8866f29dd195e02f80bd133e263449c8993131e19ec2b9895716525202271c17d0c021e94320891d1cde02f4018829d1f3e0b2497a88ab11f223dc3c78893114e2a4443282352e6616843f5870d09c6267c87d899289c71e940ad84e30cad3e7e0be86010c823e7c4c5822d08253e7e30087a5017a246c7c9c15b225d29ae53d8a6a9ccf399c5354f899136247429489f50a66277401889ed0a76273411f80bd0a12172c2b98ca1109a2f1ca408899112e2a1c48591bb0fa627dc18a866312f1328644d891d0a7e14a44a1853313ba00c44f6853b139a14249058687053a40ac4bc866316e20b2415c89f712be26ec4c88ca110f6494a7c1c509109a571a201d0c70805300e4c2836106de25ccaa88c0312dd226e736889b2c95342629d8d089eef15c424c959d0d6e4baa7b5c91b1d7a406c58a864500b6148c1adc68d057a0d6c7478b7b220a11d44284f4f86aa57ca75ecbd51d62265c4cd85ff0f3214e403b823f109a263457c82d505ae0b3c4c589551c121a045fc9049062e112c48e890b0fe61f4c4ca87af0ada3af453d960b27d13d1e4e9895b136e112c4ba4f2d8b6a4a1a793c45123b107a632981e90c9934b653d88c71a593c6e29182c30572353a78cceb10f721a9c0554b759a3224aa10bc217118e4642570c7a704522dd45704ee78a721c42770c2d918293b0e73684670a3d3af653d964b0fc93a362888e589cf34fbc5ad4291986e5554148860d0cd9396624c85712c8613926fec3eb003e1c9c23294248ecb1a346fe872119ba2de43b2837108ce0082725c35f243538d6b2587ea9c671c8491940f99c66) (ReplayFast.packedGroup 6 0x15237dca1323c62852227c0bd128a24fc4a0894912a225342b9867306050fd603f8113068e14a42998e6f0a7614fc28483f5089e209442e88a1046a16843a0891b0df6558c6f48203002d1bee73786fb12b624d486289668df7247411694ad1cde00c48b3829d1c560aa41e887b12faa496c4a58945126224fc4a8866f0df51d0603f81130a7614cc02f87e517d250243a092a2889f113c48d4741a5ee031a234c5730fe22e52227c92d07ea01fc48e8113068e14a42998e6f017a14ec29f850900621d04026860508d252d4a59893f136e113cb2582a710be2bec43c89d9110e558c97b8def13b5221e4ad9253018e276a3a0c22d295a08fc45e860119562534454805710ca0a0c22782a91bd225a2234c3cd00fe2ca429485331cde14fc28494b50686440a227cf251a1a12e4ab1897287eb14a4a56807f123a14cc73780bd0a7614fc01883f513a628444cb8949079a08b468a88a1115218844328f25296a27021fac52900fe247408983470a6602f429d853f0a1200c4227805f14aa0fd45948469131e264ca9b899e88d3142429485330a7e14ec089834700fe24742278a5507ea17f4a568e6f017a00c411684690e8218821fac85d110e0fd449f898d1e4a08b44db909300b60aa44ad43f5879a19cc1fa4a5580be52b448e8e6f017a00c44ff89e5129626647fd87c5045a3a7c52a94c311421d0657d85a10469113e29494ad00fe247408983470a6639bc05e853b0a7e142401881ff0e8227544ff894b133219f43e28057045a295442e88a12a363434141823513020aa42d08aed12ce5f5422794c32a263d3252ac9e5017a2ca4310948120ae15b47fd8f7913011d0629d8533017a4b443a08bdb02151d0603f891d0062142429485330a7e14ec73780bd03fe4b443a082350b42233c5b989208e8317f429494ad0a6602f429d8509114222945ed888b152211a44c683cd01520fc43a0861888d322a443288a100fe247429485331cde02f429f8031045a22f431087c5296a251479289bc83ff52b499f8a1b133a0acc2fe822d2f8901fe08985290a6639bc29d853f11360dac1b683692c9600843f2870d0e4e2cb403f8a1513ee286c4ec82b319b202a203fc37711362cb4a6181ff02260db41b580212c961f94393870d08d208fc1b48359068e14a42998e6f017a14ec29f8509006229546c58e23064e240436b8d3f20ee17d42b692cf00fe27944e5898f0cee4ad203fcd97127e01fc4c64e23817a28744ed9513300d2cb60ff811306d6592c3f2836d004211a41b4835911360d1c29485331cde14ec29f9469043e558c2ad4a558a5252b429d85330b9627344f689dd13ea27cc4c889f90cee0c9c480946912f21b5c5e38229148507fe089836d06d60084b2587e50e4e0ddc1b48359113614a42998e6f017a14ec29f8509006207fc46788d5120e229c1598a5513da27744fa8e271375295648382b314aa02f46558b2d1396273c71389b6965b52b41e6827309d129563e380bd14323fec71189c2856759044fb41ff82260db41b580212c961f94393870d08d20da41ac837711360d1c29d853f0a6614a4ab981ff13ee286c4f4894f13b22674159807f015225acadd9563142907fe29d889b0a52044c1ac836d06d60084b2587e50e4e0ddcab9870d06d214cc73780bd0a7e00c42e587f1147a3b644e6894313ea264459686db14aa07fcadd4a3d93ca279c4e5867714793b6629d889b0a52044c1ac836d06d60084b2587e50e4e0ddcab980310a6614fc737834706d21c342848ed9165a3e0c50c894d1956266c33b88a9054e2004432878b2f113e0e3f88d029db314ec4904a5593e629547c14e278ae6388e3f88ca699272ff43e74b2d8f8e3fec2b9867713da321c5004a558cee558c59541138a5214cc73780bd0a7614fc2848031151a5ad4089889b0fce29ac3f4870d2eda1684b2585b703ee179c11a8c43114222944838a9114aa0c9c11896692a420c34182957301b2033c000830f00661e5c2fd86152ac65bdc649911d14362cb450c4c9393ae2764596c7f11b75295673787e90b4208d44528a9111422ca44538c43017a00c4add905721d9177e737823511422ca44538c43017a00c42ef8b392bde43b462685730ed2280499c89ce8bcf08dc92a937a8bbf1f1c0188a1b130228644f2894b1ff6313444988971082242c11a84952352270a089d6b5151a08fc29485331cde02f429d853f0a1200c448e81130bbe1f1c2f38e67165a2954618898113ca252c7fd8a2f055e138cb2c89669863246405e87a518621f1c11f822b062a388c4eb89cb0c021b6c2b988ab1925388e05e87a5186208fc71183cd257e3b6457385732cb20902618c23f12f6273c1158e231861295611f80bd1bde388c52a87a5079a3b64713897b045630c276cc0bd13ce581c4bb4e27a0562462711c73b2dee19f433b965914212cb648e823f1cde00c4a5692f5165a37bc711867714ab260452a89fe9c4737bc05e8c310df6260452ad02b13c91bee05e8a550df632aa618c9ff2f522802596d2f5295a1f1c39d891d047e39bc05e8031053a3b941e88c311ae6530c7138d8b0c4222ac45088cf120a08d4a7a85a1062a1fac3e98b2d0e1a3fec337971d0a6215cc4e74c318e7602f44b396f715ce25844ad86fb879a4afa1e8d427126e0aa44b741db8f8e1cec48e80bd0a12)) (q (ReplayFast.packedGroup 6 0x2dc41fa80ef03b614dc36b86631cde02f429d850904060f044984203974200c410189cd13da27d44c88ef312be27dc8dd82a9118223244658ab308c22d34174880b29020fe42b687dd00f60c3c23582ef213215243a291c084072e8410196231335080e11687a900ae42042ff89d712d20aa484d909283b739bc05e89e71c5e27744a0898f12ba278c2ff822d0552087a077c055022603bc1b0964b06c6080a077c0550142198c29d8b7107ea2e84b61807f0a5214cc73780bd0a7e142401881db057208bc6778ef715ee055c07789b91382271411e8303139103be39295131742247405e843913d625044f4895d01de20fc15b4439896e226444b8a87121610e46d8952288732474234865683b70fd402a96c30142198ca8981db0a762dc45d0823f00fe247408983470a5214cc73780bd0a7e14240188e2b2a7a178c1e584430bf6138c2fa87e50e1a10e425b8893149a19644cb89490e2708b48494659aa262e8460045f58b721f8c69944e38bf6247473780bd0a1200c432c87e50b422f24600914916da263a221c0310a1214a4299853f0a7639bc089834700fe0154b6180a10cc62dc41fa85e3079654f427184270b72110a213d53d06e6109c39b866c8bc738ac11f80bd08d6544c48e910317ee0c4c32b87f101de178c43b8ef48887044c07a87ad07ea01540508b712d8614ec29f85330a5200c41d5857d0d210eae3ca9187088617d46b8942f07551a463cb8dff22be00a4a0391be8afb08cca2544e3868e38ac11f8e6f017a11aca9e80312c3e006c271866917b2491ca2544e3aa262e8448e80bd07960f9c8818bf7000a195c0b98afd0a790fd602a80a10cc65b0c03f81130a7614cc294920b0d0e180c9c282b90592208ca9e961f1e460fd4a8780f5242617d2050c055022602841b783712c96080e05b802083b70154b6185291f1227e2050c1db00fe4bd402a96c3047e247408983470a5214cc73780bd0a7614fc28480a10bf615f41018991131e25bc3dd8b891dca11ac1888cb484074bd411f80bd09c62e24101821f124915f602a96c3047e14a42998e6f017a14fc28480311272250c4a2894107821ea474f894f0ae6017c4a840a183b60154b61823f00fe247408983470a5214cc73780bd0a7e0284390868d182a199c14e81570afa24e44a189492a3e1ea473f457d80aa028460a829d0d1a017c0ed807f123a14a42998e6f0a761424018857d131e26344b78fad1676265a2bec11300aa028434687210cce07e433283cb182a0a7402f81db00fe4bd4b61823f123a0d1c29485331cde02f429d853f0a1200c42718b890422440c1b9857d0d220c447b48f888d230d1c9568f6913f115f64bc844100ae1c4a050c1db00fe4bd402a96c3047e044c1a385290a6639bc29d853f0a12028466a963507821eec271c4e305520a8c4a944e3870e02f410f8f7b0881087e3d48a848143076c03f92f500aa5b0c11f81130a5214cc73780bd0a7614fc28485cb053a1eb410f83c1014227344ee89f5178e3cf427140a18a1208fc14e87ad014224721e0c0552d8601fc29485331cde14ec29f8031127e2524a8f894d0cfa1b648a440a1817a39bc97a821f0142263c4c692ef1336265c2ff8d9681434bd41a38e6f017a1ea402b90930e262174431844117ce229c62584e90b420f2c05b857d06c611ac18880a0843f27dc4a7899d143e285402b85ff0e25076e02a96c300fe044c1a385290a6639bc29d853f0a1200c490586870c061d04443953d05b206341fa821f1942076c1e0418d8c061a1c3908691170e0634a878bb2910f180c3438361171238e23a0c0550c061a1c905807f022614ec29f805f17d254f416c961f1e4603d41fa85f518221bfc47543f597da12321a1c5fd169e2f8202ac529124a01fc48e81130a5214cc73780bd0a7614fc284803107ea0d7c086836f047e592c02a805f0fca1c341a1965905821ec4952866f0afe09dc2b6844f0e824c549674741a98608ac2988a1914362844271c6d91b2d113e49f89b712ea08ac18882ad21c90d0e08983f506de592c02a87e50e1a017c086823f06be01fc48e85290a6639bc05e853b0a7e4f2cb7b892d0f4a0d0c49f89b713ae25d4300822b2d450d0eabb98050a6109de05e89e51396277ca738977045652f202ac11307ea0dbc1b88021021a08fc1af807f123a0d1c29485331cde14ec29f85090062172c02a834309061c9ca12866f0d32530c271844f04ee27944f389cb13c65ae44ab4277889e09dc3a0444f889e252a3a0c84d298602f44e789d3136e15cc18986fb99f21f4a13bc84d298602f4495861911922d3417494811ff644c413b44e393d62cf450b4343923a39bc01896f700d60d0c4e48951144656e44b688d7040a01e4932434389c62ca41a144e390ee228446788e52ae60c4c22c87f109c6252c4b382b11de9138e3f887a518623dcc15c822f0d56565c889805309d20f344ad89d70db64c5a22cd6f71436253c4ab89d880ab116411f891d1cde596416091c32a26138c45088cf00aa56e4ab986fb14362ffc4ec46fb817a28f4bf8890b112e0d0a271d5132986247405e8bdb0f6219bc27180ef2a45138e52b8a1481df241c5ed80bd2fe2473c4dc4055817a00c445088cf2ae656e4189805513ca3fec2714055924239bc3d294c3079a13a407786fb015219cc9c581e91f62) (q (ReplayFast.packedGroup 6 0x136426882550f2204dc8bd40a180aa1ecc166829d0aba00c44b0893512be25b4050849912e2100a1fcc91d045a00c411f83f912c224d44af896d0932057c201c0bd043d0fe611f891d045a00c48b3886110c62a4445395d7140227d44a68a2109324c1c0af85e487830eac9b641178062384c3cc891d022e0d1cb0d9615151a06241a487f11acd06264ac89bd131626ec4e2849923c1045ea568e130f32045c4ac89bd1386262c4dd815b093217f473f4117a95a384c3cc87c70c92045c08f8a03133a25ac50d84990bfa3e4a08fc7990dbe5fc208bc3131216244442f880b2e621fc41be820512aa1c4c49a40ef831224b408b80550f660a743d7866f05d20f040c483ab123a24ac01885fd023e431c16986ab00be03bcaae8a8d29f208fca56833f07f226344c98991133e266c59b8f6b148658c21fcd4ad07f2257c4fc884d23ad0fe62fe875d17c223dc45588a71522213c1fc8ae513b50fe61e68d15267624d219fc96f12ea24dc5818952823f24ac2fe811700aa1ecc14e87af05d20eac48e8031023e25ec4b7897512e602843d3833f00be1a9caae89532afa3e4c1e583cd092616144bc433f92e6045c4ba82e912de00c44bd81890756247402a8d7b126e059c2d085b312f212646f1411f9256045c02a87b3053a1ebc17483c103120eac48e8031023e1a9c79581670b4216cc19f86610f0a057c6eb89f7137627e418886df0fe2363a19fd4ad0f4217f448e803103fe0cfc4c6899312722644050851527310cfe2fe87a1067e01543d9829d00620d241fc89cd139e24fc050821e87f30fe41e6892487f317f402a87b3053a24941a4803107f21f146f1894487f31e84478821f183a242cbe188f502be254219fd4e9136e262c49e87a711f2229c86289ba82cf1faca9e8bd2823f24ac3d0811700aa1ecc14e87af05d20f040c483ab123a00c42e586ab05b2017c19f8167023e16cc09a94f9163613fc57d834700a60f2c1fc8959136e271460b898a87f31e8418883f910ba4dcc426912d284225521fccbe70c421e9c2b2416780620eac48e833f00aa1ecc14e84930efe125c24c81670b6653e458d84ff2e360d1c044881b09aa5cdc7c6898f137220ec4e5433f939e264c4b089bd107620aa0b3c9cd2c5a26ec4c8883b12bd047e2fe86ab00be0b8470994ad0f420cfa08bc0550f5e0ba41e0818907561a9408f87e728921f9409980210b660d84a568117047e530c2bf858b017a39bc45588c102b1045e02a87b31a120ba408f87e702665124010836105b206243f285b3295a07d41a3829d0f5e19bc1e083ab123a24ac0189455192e0c3c36b8a492342045c07185f9081a105c26c80a7017a39bc02985bd17ca1b542fd816707f227fc4c0899901422e421fcc031122625ec4b7897301423e4a0b3c96712a62554141884318e9047e68480550f5e1a943d9829d0cde0ba41e081890756247449580312aba047c54687e50b66592c49881670806259c4b6896112be3d5c2fe8e1309320fe2201d4b507562474018840308d60c547098e3b1226270a235ca1d225a2722201ca8d0fca592c0fa85b3295a52d41d5891d00621b5c36f86cf140a28744fc89c9133e17ec05084991f25059e4c389530dbe300a08fd55d1a1201543d786a50f660a7433782e9078206241d5891d125600c411f811308d6047c4c0896f130e26144bc8e8b02ce100c1c5446b847a257a08fc23d023d044e11f955d1a1201543d786a50f660a74337891d125600c4235811309b652b4a8994c32aba12647a6446b930225ec4b7898509323a2a21cd5132986557421c844382ce261a21cc4390932044e0898960887324c41fc8a19143a4efc4b343f98f4a3d321fac9f313ea27e436e8a9487830eac17492f487571f9c3f2836b2c95059e4b9916d02cd062644d891d300a0624174d4492a05062602a81890f660a7489d871112560ba40be889b123a5b0c018896f1326266c4ce83ab21aa4efc24c898b133e431c0af87ba83130624174c0550f5e1a5448b41899256062417483ab91362474b6180550e2208f44fa89f7289204cc0458021231a26ea174c979047b16cc3f2418982fa09bc0c494af07a20a84863897283131ea43f3889b2d8608fc4958055006206244c1897b08821ebc38884990cde4c545218977047a55747a6423da892162c425857e83131ea426d87e711362474b61823f125600c43d0818900be1f9489d964b231a15fc498856d0b1639bc65989d713ce27142868df7166652020c4c3470f52136c44d891d2d8608fc495805500621ebc388866f2a26044c24c8b911b6217fc5728a1f109e13d452689c5218e5e2208fc9f913ee4efc4fa4113940a280c9df8a0081df0d841b180212c96015424195b10f65037e1b48f711bba1f9c57a82c30b72592c2db81f70bcd02562c593d102be01543d9811f14ca136404a85aa814308fc3e2837701bd01fe193805517d62eb4a04853700be1574b2587e517a61c1489d86f10e71015601885cb0a1214a4299853f0a7602f47378113068e01fc48e80552d8608fc0508b7107ea15f4077823d13a62f1c4cb894912ca08b43d4805705520a0c10f88630bf60d3c45380831a2a312c08383cb0b422f6405b83ab0f5a1a42077c0ef07ea01540508663022614cc1b782b9031108f629485330a7e044c1a3807f123a0154b61823f0142) (ReplayFast.packedGroup 6 0x1684337870d125615b408995130e025574a908117269e077c18786fa823708a4693898d0152264208bd4c3154e47743f88cfa82270284399823f03ee1ca400180ef125600c43e3815f0b223044206807f123a0ca454f8305013f033c531407f988602f4a5694c305b64bd40ff88f7150e2a448e795bb062242cc8dd938e8007027c48c8113123a01543d9829d0f5e19bc684807f0142000cb2587330e6e530c11f87290b6e16e4077870d125615745d691af295a045c206820302be14dc5a380bd0dae046c09b87dd1822076c8df83f51e8504de83291a10b55044e02a87b300fe0284001964b03ee1cdc3f185b70b7203bc0188113026e15748d78231060a0c348db83252836033c24285f903b70fb4ac441378142000cb25873701be027c02a87af0cde342403f873329861ca4386896f12e626044c292a712a5044e04f807f0142000cb2581f703f61f8c48c80550f661ebc2ae8231060a0c8c12e8325269e04dc81d409f80aa1ebc3378d090142000cb2587330e6e530c077870d125600c408981db1e06233c11e80df013e2caa11ec03101de076c330824300aa1ecc14e87af0cde342403f80a10006592c399823f0e6e1ca4495891d047a162c2bf41db822601543d9829d1a1201fc05080032c961ccc39b94c3047e1ca4077892b03b62474498874904561e84a5688bd19662174bc641db80aa1ebc33780a10006592c3998737298608fc39480ef1256037ca5681db041b1b5c480951283b72e4448d41139a12245a088ccf711e25a54114899a80ff01545f580a10006592c3998737298608fc0fd87e301de24ac3d790c70c8a19bca56807f0f8e35a40af840d04e202f47a686d70fb60ccc172407f81de0284001964b0e6e015432294ad0f660a743d7866f218e436c5f58733047e07dc0f881fb0e521f8c2dc870d125600c4a898701022209c4089807f12f1044600494c302221e541138a632bb2076c00881192da9076eaae80cf244208341848485075a0c3c1c685f9083613542b683cb1cde23dc4558a91120a1f4c5824111860a0c3418f80cf000200cc43f409f8df2126463289fe80ff26444fa89f713e627e44af93bf0031000e050805500065f543d9913d1d521fa4ad8847f2545000e05087e903fa0d1c0ed80ef1256015401887af0f6644f47548d09053a096403f809f123a08ec086945506e652b416c830f01ea4d2c08885f70b22162c20b80bd1cde029c0019237004e00a43cb85fb07f21f14a7489ff132625843bd897a87f34bd445e88ab10ba213c2f5423b80aa4a8cbb6953d2f8e08ea04fc7e9014207f412c807f00aa1ebc3378d091d5244f43d980ef125600c41bb836906da240404a823f2546530ca5682d915861b5c05e8e6f08fe161c2f8809f1822163c20d93dd23ca1e5c1fac2271e99096602a87af0cde3424754913d0fd20284386892b07ea0ddc1b48a9d06da08fca61847f0be2400c2b6855d12625334a6c8cfb11821fc456e895904b2270a1fac0550f660a743d7866f1a123aa489e80a10fd207f4077870d125600c448e83f5021a0dcc07a85f70be611e42b682030f32384c08b855d12624bd4b3986df1aca1f4c64a9550840727244cf8a1d12da17f410143f5923a08fc951823d175a54f2101d0271055076e05081db04061fa211ec3f5087208ac221420383fa574a0edc0a100aa007423f8587200602343d940ef814201542d987b303b603bc00e83d908fe149c2c384ff011a349480140ef83b616cc58e80ef16361fa46928a9d101e4db2077c1db163a1a4c02a80a101de080c99a802084075db407f8a8c83b701540508b1d01de16cc0ed87370e6a1d7c7f2802083b701540508b1d01de1ecc2d985cb0d560b3409a886e81df16cc39487270eb600842fb80f515e9028611e80ef00aa2eb448d80a101de01543d982cd053a1ebc5d6855d17d60eac48e892b00620adc17096c30cc6059c2d081db136e26f449e89bb138a145424c85ff18a602f43cc815f1391076e49583ab00aa03bc5f5855d175a1ebc3d982cd014200c414e82b705c25b0c11f8663123a0d24201840d07f227344a189f713f227d40af86d9017a076c28d820287f303bc2ae8403081a0eac48e834900aa2eb40508beb12561ebc3d982cd00620a7415b82e10cc6059c2d096c3047e08b433787a908d614dc0af86d7017a076c1fc951f17ad11ae4ed8de312a11036018866102be27e424c8a04880701541d580ef175a02845f5855d12561ebc3d982cd00620a7415b82e10cc6059c2d096c3123a1e64426846b08061264501840d12c111ae4af89f7081b08143f88e7688071e6411f822d0f520fe4a8f8935126222f443b925287f30d24116821f22f217fc28a89d685c3247411680310d5652b44ff89d513e6270c4a5805f09323c9428a8a1d10ba45e43cc8a970c410ade48e822d0cde19042fe86ab0826017c1a482e10f32384c15b8961126a257c1e0c499043d0ade1a48641045a056c912916681431f9c02a80ef175a246c1d5805501de2fac5d687af0cde1ecc166913d0d2615741e094ad12560a7408b891d006208b405089ff13e6546c50e849910ba057c25580bd0c41028689e89310bfa0eac48e822d00aa2fac5d687af0cde1ecc166913d0d2615741e0829d022e1f941a385a107f202840ad916710c22e2c25589c9056e254209bc5e1081a)))) (q (q (ReplayFast.packedGroup 6 0x52f44b0410da95a02f4bdb410781be2474050807f013e08fc00180332f8e015418c89310aba1ecc16a87af0d421a7c30b80311e2225cc0c48601017a1e7497680efa7524f249e840df814201fc00180332f8e157402a87b305aa1ebc350869f0c2e00c4a3480df1e2226dc4de89591392262c4b9879d0452324206fc3ab0e1a000ca3480a1013e08fc02a8319006624c42ae87af0d4219bc26f80df12ce2874a31898081bf000ca3480a100fe015418c8033126215743d786a10d3e19bc06f897512a604dc4c340df800651a4050807f00665f1c02a84df295a027c11f831912621ebc350869f0cde00c406f895b12c225b44aa83cd09321e74b4f40df8142180402a800306320eac386946900665f1c49887af0cde081408d8563133d028604f892e80ff027c03f89f4813f000c01997c700aa1ecc16a87af0d3e137c18c8377151a013430294092966044a03fc00300665f1c4c8855d12f201543d786a112be137c4f987b305aa26ec18c8931053a046caeb89f911ae51a4432962c80d316cc27f958126dd00ce03480550f6600c4ac881072c9601fc1b5923303ee00cc08c838d060a027c184403380d2041cb25807f246607dc0f8870d06d60154001864509be16cca568beb06321ebc350869f0b4249045f494b52a4216dcac8823f0cde00c41c996d5061e0c7418f948f014203bc36d810d01be1de411387d3061a242c00080cf112e234401995bb16560a246ec940d189a0f12086c05500d2041cb25807f246607c4b6a948f06d60e4c18f831d00062fa4a5a84df0b6619143d7869f06321684a9086a1042a2fac018856d021a310c2b989ed139e5f0c2ef410d80aa01a45f5810d0005028602a806917d6000c26f83190c8a1ebc35085b30d3e16849208be9296a54842db823f0f660a7401880a10ada3fec086c50f24be1362083d4b500aa000c3d984df06321f943f492a30712161a03fc055000601a43228beb25ea5644a5a823f17d21ecc14e87af0d421a7c33784df063200c42d085b32c9616dca90924106c21f9c38681f100fe0434083811713e627544a589990eba145402b90111895045e97a823f06ea00c40778601067e1e7449286010eba14c44ad90c11dd904363f3870d2b2200c41c985f9061e15b405080df01df275c4b4894d1c86266c296898281bf52b430086db067e1e743e9890b11a223c43ae8b2a814352b44f989d51432252c4cc89810eba1b6c28a80570f3a4bcc48787d280ff12342f49495072501a600180550f5e1a7c26f831900d20ddc546810d009a1814a9e94b32c962f4a034c00300aa1ebc34f84df063201a42d9807f0142059cbb68c32814316cc00180550f5e1a7c3d9831905720784796930d05be1194801407f80aa037c9b54069814201fc00180550f5e1a7c33784df063200c403489c7136e26f44dd9573138a24f438783cd09321e9446a851519b6229c60485a11a2a11e44c5900300365db41b88e3480d301fc11f800300aa1ebc350869f0f660c64018806912d6257c4ad896112d224d48f183cd0932233c46a8907114e34544aa82b901be254c590849501de25b2034c00300aa1ebc350866f09be0c6403489f513ee5dfc102811702361fc44bc9665175a2a0447341179286000c02a87af0d3e273418c840d13f251a49c2815f123a5b2c4bc80bd13ba0c447df851b10ae2d341a784b5174a15b408385ab1fe101a603f823f000601543d7869f0cde137c18c80310f4a24bc03489cf127e276424c870f022e276ca34938502be24744ba80bd04ee08ac188878f16aa3efa08bc70f040a046c3f889752cca2eb44738e47131901a603f892f000601543d786a10d3e19bc26f8319006201a448e80df075651a43ae870d0ab6200409b88d5114e0aca034c3cd00fe24bc11f800300aa1ebc350869f0cde137c18c803105b655f408b840d033e01a40ed8bad270a156a0edc0550006137c18c90e3126e47f417485a104761fa2034c92f047e0f34abe803100aa000c18c84df0f5e19bc34f86a1022e067c8f188d700f21c3c3d282430f8609dc0af806912a1067e02a8003063200c45018a23133a4e14077822b1309045e1e68117026e26145d6899c826f40b48f1411784561e7408b8a0302371b6c37641178f4a126495f910108b103be02a87af0cde057c17480bd0e1a52f2050c0550006137c496407f80aa000c26f95771259000e02a80a1000601fc5f5855d01de198c39b87352c962f4c3f440ef80fe01543d982cd053a1ebc5d6855d17d6000c07780a1125600c435587290e4e1d6cb2580210bee03d4535891b056e0b8203fc0030142015403f87210e6e1cd47338113ac96008400e8ae280ff028402a87af00fe1fa40fe81130e4e1d6ca718020822701543d987af000602846bd86ab05a62f4c00e8bf480ff01543d987af000603bc05085a10b72592c3f187330e5207ec6bd86ab05820b4c0398113022e01fc4ba898112f224dc28a8b3880ff01543d987af00061aac16982c11af6530c11f866f01de0284386892b006204dc03f891d041a046a09bc0550f661ebc00186ab058235eca61823f0cde03bc050870d1256057ca89811b8f4252b430c8f4d11822b7408d41178062124c33084d309a24caca478ff08227000c050964b0e5235ec07785b900aa1ecc3d786ab0582067c1698733298608fc0fb81f10fc6) (q (ReplayFast.packedGroup 6 0x1a1c199820b12410cce5058a0713c21b64b11420b83ce1a1c34a8003006219bc10595490e7e1fd4aac89c112b217fc3cf420b88fa000caa580bd0416190c6d089e712ba26e46ce8752841702f44e08aaf13c642c42e188b683cf1c343f285a1000600c411f8337155a11f41058a1913fe270cafe89f313ca079c978856f142222d445c86a1115a33042a886af184d082e387938b1402552412989f483cf11f44ff95fd13e6190c4f2414f8e1a0b8409997130fca2d6c2d080310cde053cb2c88370d2a0b04a6187b30a12079c105815708060cdc496870f14020ccc4fa440393b2286c501833313ed082e1178c391ab613ec037861519bd079e0f3870d0fce0d7c1b487e52e262d6c48e85a1006215fc8b6856d04561e841058a1f1436280c4fb94c509321e9473a420b8e1a1f9c3f2971316b60d7c0018031066e2ab4496870f140255244fa904b1311053e170870d0fce0da448e87e52e262d6c1af83470b42000c018814f080610ec105916d12620cdc55684430e1e25a450089f5110a2532221c47d138657f44f9894b0e9a0424288943710f9082e48e86410d0e3c4450a8a0713e2274c4bf857f0e9a1fd42b6820b10f910ee3f281332e2600842388b5b00060ae45d6854308761aac16f8c3722f510eea1a84c519bd100e349869f03cf2844509870f1429053e170870d0fce0da448e87e52e262d6c1af83470266000c30b84030d2610ec15c8bad168e14d40f3925d029e48540378af6887745b435c87a1045610ec50f8969138a5524484443b92621c3c4b3808b1385100e30b87e502665c4c01084710fce0da448e8b5b06be0d1c2d080030cde1aac61b840322f60b7c2bf856d2fa610ec4ec895b136e022c4ba443bafa6110c21d86d91261110e4b5895912c624d44a995e91f9e1d3221dc5ff0876271c5fc89848877247c0458937040a2024045897c8807000c0188543175a346a170c03105c224ba1d5d5bd121d0b963f7800314150b86499834f0d2a245c1d58003069e1a1ca8982e10cde08fc17287750f1217fc35b89fd13a6285415f8a072b3a365423e85a3121633a47838f3685cb000c1a7868705c219bc11f840313b2273c4e882e513a5100e1d58003069e1a1ca8982e1047e100c4988439140e251c3cc8eab05aa2aa44f08ff7242223245a684b10a121eca21cc4390876252475580bd0c5e278c7d5890b0a2e3b7a21dc57119f910e600189fb13fa25149018eab13bd100e3868931124e1a1c919891d087201dc00184030ee202f43cc9393057e281c5f585710a4627c47508c61116e228c891968f203910e600185090a3a2fac20bca07082e25f2201d233123a000c34386950cde103450387e5082e25f45f5840313de148c4f092111801100e16485a100ee000c26d849916da26543118cef0805105e15793be881b1fbc23e857119d6329a201c101265e10521f6c4991ca10f0e2998bea8757000c1a786872a261a54170866f2a760eac50f8a211426275c4b48a01138a282c9aa847d2f450eaea9d834f0d0e544c34a82e10cde08fc49883ab0786283c4b18a07137e38ec4be43c3878625b44b089650ae217fc67d43c387860fe41f68f470ae227f46f3897a87f326f42b889c887870f0c4e089c9136e0fd62ff8cfc8787557410283c307db285c4ed8de7130d0f0e7a383ad8912329a1d5c34f0d0e0b8434a866f1252003411f83ab12da25844ad896512b215c42ff920326aa25744878377117657a449a43abaa76544c11f89330fee00341d589c1137a26dc2ff879f26aa11f44dc890b06ee33a4783893c875708141d583ad101224821d6c949128a24fc9aa847d1ac632b21d5c00d06ee18bc1c6c90b071333dcac24377859e14e42b38ce486e71474112434f92622c8c496433793aa1c3c4eb433389321cba18fc117063b189c26a42e185c224c2174ca390f950b8634f95130d260b84a61866f05d2284c01880030f3228045568cf926a90ba634f869305c2530c337823f0e1e2844018800313fe2ab4172c5712b410b8650e8a230e1e288216fcd3128b90ade23686d484ef14a4252930d0a0616d4aba42718d0e3ada12cd02b123908f6345882084773e6421d42278a461a1c34f8d4e842b185c78886a114fd083630486070f22135401c90e283ff04640a5902109aa099c1db9186823309a408c826c83fb168ca7241e1800652ea0efc3bd0d3e14d4211841f08ca26ca0edd56b2f4d067e343849b1f2906265318e0282cf08bc9f1413581ce46840b3863d026a2e7a0b3c6030f2217ec08c826916ca0b3416782b91316059c8db89a1045a104c29184d50c4e1eba0b3d1a10026114481087ad0c7d04d60a5801301ce4684a0c80030b3904663c98e71230d044e66983370225045e30489ae822716546698b4b0296044c1358793230e0edc31e411399a6052c2ca8b4b099e18f4b2489ae821b25544c684a71315041e00986fd24f503be3f287e706d62d6a06fc109014311f4584409f9526160a046c6072aa901fe5698d0e80d34d64aba83c309a9015688592528067035c07c40038b96015400183190f5e1ecc34f80330aba01fc09a8b1b011a01a203fc09f047e000c01997c700aa0c64498855d0f660b543d7869f0d42137c03f80a101be041c49692f50cde00c43878601021a03bc976811312ea04dc4a941138c021c3c08d879d12b6) (ReplayFast.packedGroup 6 0x141464690b0875b11f41028683075a27e45028201216222d445c88ad198215443578cac875b1b6c1d6448593ae272c68189da89071c34045834f051b1f943f3836f02061ec4010828d08e219aa23fc6db1b250cce49887f50e1a081421c887d066510e615881090a3a491220bc2c30dc5062e0bf808b0316101620287b083170d3c5c4808b069e1ee40bf818b08d6180c3868667170e0b24206950f08e22f8a206c63b024a3be21fac4710fc9062e2068931011608fc0c58947129a25240188aed162a11fc2ff86d9087225420c5c40d174205fc1a7893101161c3411f83f512d2258c4b2895f0db200c49198aed162a062c23f896125ea25543d0896d0b461ea43f78f76881b2e840bf808b047e00c45768b15048d0fd65d0817f069e24c404583f503171c3411f803124662bb458a891d0f5e25e4220897b12fa25bc3b1850903161264aae8b6c87eb2e84498808b0e1a090c1fa8a07142600c49198b1508fe14744fe891d2aba103450b43f581162c541218ba102fe24c411f841707ea11fe5d0817f069e24c40c58924882f27bc018843a87eb24c411f8417126615c41fa892e882f105c0188a04882f0abc386919f24662472206c40d082d11ae04587b088b327144eb8a0b2bd22532215d53b1652225c45a890b0f963992213c49b0a46348479384d482ff0d3c045870d0f5e1f943f3813302fe3512201c52f0f5d0cce63f8fda85c3494c88580b884bf331c24a8e488417168c82641f98a46045c26a862d04d5067e1188003033e380a0f3c9e90ade32f20a7c811189d022e045834e8223000c018842b059a558c8c5807b15de211c0f3408b829e0b8438687e7068e1f942d0800300621a543438693022203bc5ad891d231a07e44ec89cf13ae27444ad89d3136e12cc045897518e2100c49f8e6302124ed4519887d112222ec3279219139507e6170870d0fce1f940888b5b03f24634077891d0d261a1c34a814f0b42000c018820b18e2100c7319599146622441be833304be08b49778955132e26543cf898e86fb27044e38959138a26fc49e8af11371097e38687e50222082c34380310d2a31c42d0800304be0cce501896113f627f42d4894484bf1c343f387e502222d6c8c680ef029e04cc1058403084e18343c981f90d0e5664731869518e21a4c2d08003006219bc12f92012ab624c41998f8d092e3eac7b785a913c10cce63880030c9e0ccc1be89e32f6a25721becc710006193c49590c92fa5097e170870d0fce1f940888b5b231a03bc0a781330416100c21387931cc628cc0fc86872b321a546388e2b168e247434983470b42000c018866f0f5a097c6aa93810c9e4504187845906fa24c4a8b82050e863e34600895c88b3000c38687e516b64634aac8497126231c4001864f0e7e3004495437d8c9e08fc1be887910ee21ec43e8cf710d2330445d8ff705da5c2449886b11841100e1f184f90cb651ea12fc7ad04c2097c12a9359224e1e5c32d850284170b8438687e502222d6c8c680ef123a1a54343814f25ea24c410585230f660a742358919123a1c343f38347000619bc22c847f0fea0c44241837d0e86100a241c87910a62eba23fc9c1138a1b64201446b933643544c5445992c6282c503808b137d100e201888310aa2a1cac2440392ca2704a8b87f5062230846688df28417000c0188d1a82231a4c3438695029e0b8438687e702661f9400180310cde08fc2e4820b048e0444498424793b2273c4eb89d3139a4c9c4c689750932100a105c00300620c9c22c820a8223000c38682e102661f942e486930d0e1a540a78031048e044419384598156462ca044111848e19bc170870d02661f940a786950d0e000c2e48925006208fc21d8111140227f460d899312f61b642ff94090f522e447558e6e822308fc33780310006053c34a8687124a10ec123811113364bbc4aa899712de17fc3cf8de7131e3aac4c541118d0e24ac33782e10e1a1f9c09987e5029e1a5434380030b92007c49287a9093208fc018843b048e11c41a3845912d2260c1508229022217ecacc90d902ae50ec14084ad10c23aac5c59391138904463d087a9029e0b8438687e50b4219bc11f8b9102221b5c39f88b7239a1f6222cc70d0fce0d1c3f285a1122e17fc36c87a9093211f4001879f172225dc7558af912e64f1c14e8205195a23b447788bb101641d47b0837c887727ec5058a07132a25f424c86d9080717fc3d48b90848f19bc170870d0fce04cc3f285a1029e1a5434380030b922494018820b0316407c4fd8947132a230424c85151019062e38687e7068e00c4123818b13fa25244cb96712cad091e4c189691402266c15082291d81062e38687e7068e00c411f85ff0316254c4b0893512aa087e3d08499054608a410f418b8e1a1f9c1a38031047e0f440c59233183624643d08de7127a262c11492e883170f4438687e7068e1f942d092f5066e1e8470a88c911962d5445d8079048e0c3c3ee856d18c21d1c0c5433792f624dc4b782579a76316484941e799a646840f3420b803e000c1938b4710b2502473587dd0fb6095c16481e783ae301a0a7c70d0fce1f9400180310cde5c4c1af8b5b029e41ac4988eb12a9639bc0f386950d0e0ccc19b820b139a27d44af8f3d13e2277436c879e866f28044e7896113fa26f48b089de841719bc001954b03ce))) (q (ReplayFast.packedGroup 6 0x1f1c1a7808b0e1a1b5ca898b870b5a0fec3d740f1811624c41a7817f013a02b4053891701e2065458a89c4832b1c3412280bd0fde1f1c0188b15032a16344dc42458fde37ec0cb82bd05724e4c4e08973006238540ca8a87121a3652078c031126202b43f780a7013a05fc1a7808b0e1a08fc0ca8571048a03c44e2923315da247465184191e662b9a122c98b24662bb448e8ca30f6225bc4c787611e7506564de923315da24746518f3312f64b1c4ef8761128903c665185a30f521fbc38680bd1eee08b448e9233123d029e056809d069e24c4045870d047e1fc4053896912c61b6c01889610b4615c40788955223624d428981090bb222d448393550c5e065c4b240f18ae2168c36d87f10f5210d449a97b112a61e7406ac2291eed029e05689310fe202740bf834f01161c3411f8205032a00c412297b1014e25f450589950f3a4b9c71d86db1cee281c48e9325032e088cb538172814f0d3c04e82452f62065401880ad12620b9c05386db2ba24ca4b1389e6814f05fc0ca8031048a0b9c1a7809d2f62150405689310fe20dd4045870d047e0ba414083330c062e1c992840d2936366c1ff80a701aa03c2199c931015a08fc018862f1216225c96380bd0fe21f1c04e817f069e1c341408b8707b60f5c5c086f5153a088cb5396f285d308fc806862e85cf02b449887f10f8e02740bf834f01161c3411f81972f62544c9c982811c7625ec4c185710fe219fc1744281a72627f475095bf132e284c3d48f76848b06540188375015a02741a7893101161c347158245032e24a43fb82810f3227f44a48435132d065e0cb9324850324c4056817f069e022c49482811272081e289820685031c3448a825f80621fc42898057021210d45008ca71216243c60788bb217109160ca80ad126205fc4948031258e52dc73780bd040e2e8c54189148447007c00d85c92659081e3f8899b1b9a24e48da8ca6832b02741a7808b18f60dbc1b880212a0e4e32056c34f01161c34146870d01160d3c0bf809d1266088c3f287af0fce14d408187b10b92007c2389761271a02b4233860f02e62e240ca9409083a081c82e83c6844702741a7808b0e1a180c5c383db037b1f9479187e6832f14d4a3083bd22f604945d9418b93f2277468289f0813b062c386808b12620d3c0bf8483050254ec01882e7013a27d44f689cd13de26444fc8fa713761b6c23e81bd12f2065c00589432bd222d445c890719824d5465689f10496257a0dec9bb1f4e27e411f86f6832f3e9c4fc89f5059e1b8caa58d0313b90276173818b0e1a022c498834f02fe120c140953b006208fc04e8197037a283c51089db133e28141008c670a221ea4111825f170e0f2c27288a5048a222c39e83f084bf267c3d48a172a9a190c51f89ea848b281450788a51146330445b8cad216225b451f8aa884472814507870d059e1b8c4f583ad0c86285c3018b87196e29741cc9186837b24a4490870d12620d3c0c580310906022c0bf82812a760b9c0cb809d0a22088c2b890b1037a22d43b887a9120e57446ca4223940212145548d0313bd06f62888031047e168c2b890b1116e22d44518907115a139c272825f26aa154c02983cb016219ac5c386651c6204c44bf87910f26173cad44197938a26f44df89b713920fe44c581fd0a2242dc3d488b7116a228c48384e51a160f2c5c389c0813b0b9c0c5870d011624c41a7817f09060a04a9d8031014215ac04e89bd137e262c49e8d5d0489027649882e7031600c4241817f0e1a022c1a782812a7602842b5823f013a0cdc05e85431552097c3da95c5194e0b341d68a0a8143283c4ed899f040225440cb80a0813b002c173818b0e1a022c498834f02fe120c140953b006208fc2b5833704be06f424489fb1402264c4a28333013a2584166824b261e27f48bd879904451226386808b12620d3c0bf818b09060a04a9d82e7006215ac19b89290a22168c2b8824527be329c45b87711146388455a901c866f00c4485890f114622ec4938245132a251c3d482a700ae145427390bb181d0916288824485cf062c386808b12620d3c0bf8483050254ec0188777092639bc37c8337093227ec4de89cf140a2804288847d090a25143b482a70666042404e89610446242c4878c0f11760d1c1734223892a36ec4bd830f059a088c823448594021b6c4fd89cf08fa08fc51f80ab12c225ec6568d6304bd0cde4fa89cd13de27e47d389bb08fa1b6c653890d121e330445d8cad2bd2257c51f8942850300c411f87e50f5e1f9c2d08509068e040c3d885c9053a007c2389761281219ac5c385fb0f26183c193815702e6369c2a1821f066e1dfc3c686f90502218c45d8485093227344a1848d137512162848d1f128a12344de4337843e1424244877909560cdc3d089fd090a2522255c9f10f4225e2244c21f0a8624942848489090a347c4de899308fa1fd40848b08891324f449c89370f5208a48309176890b122424288bf115234ec4c5898d091b1fd41bc448992e625d44b793c701bd121640588651a1a262c4c687f50212377c23e830f0bb61f6c3ee88b51b7e15b44568c810615087e4f7899513f6281c4be821f128d0eb655480bd075a27144dd89b7139207f46308c8d194d0eb6554954b047e12141d689e7140228844fa8bef216d0eb655480bd075a25744af896112da) (q (ReplayFast.packedGroup 6 0x17c3e38a1b0bfa186a348cedd0d42031a345cda513c919662c98cd304fe1bfc3ed455d8aba27ca326c97912ea15ec49b461f95ba2934615457b8cf615ea30dca1500be285a286c50d12d916263ae83cd0b1214b4bd28601129916261e6893512d2015c28a86012c7115ee1e6815b00ae14541548d1520de22a43c590ca8a1b27e44ed89510a5a261a0fec9bf03fa26ea27ad6a5143219dc4eb44f18d3201f603e8e1889670f3428688c286f725b44cf8a1d13b6582433d84f4843b485c10e4293909a1f2a10eca171b62187a101d143088e12120a0c76b285a087209fc203142d04ee14b8ce1052504ae0958125027e04eca9d861b0af61f5209dc13f00be04ecafe8a1a827708cc09587970926017c018814302760504337869307ce13c4256955918e21624b60864f06fa0dec5018a0d142a287c2b7914a86f71fd4259837b1fed13c602f823302561e5c0a0869307ce04ec006866f00620c9c0a1926b06ee4f1467786d709de13c44df89bd127a26ec69d864991422f6cac244f192621fd44b189ef0966204480744b38fea481c4a343e7896627420a0c0310256049400286690f5e050427883e7194612b230dd53b143a15ee3468b06827f049409f857b057249822bdc13f064e54ec119812b0f2e124c32080310286049c09d80051a5a12b45ea927f0156156c2d996cf06e20d1ca1484b90c7e1fcc32489ef13a22f6c4ab43718fce0c340f2c0fd2d1104fe119812b0f2e124c320813f024a050c09d891d03ca49ac32c953b17aa00341bb825d281213bc2ad8d57045a0dc43f3871b2986192420988c10fe629349644371868e040c25c8afb0fe6192442192c884bb2bdc90d837100dd0796119812b0f2e00c40928143024e04ec00284ad03ca2bdc2798bac83cb00c42bd891d28120974277861b068e1e9c0f2457b847e3a742bd461b8c82530c2fe95c90e3617b65038a150fea2702277c99513161fd43f9899d00be267a12ec0310fd21f9c5ad84ef28ae1ccc3d9953b168e097423141e598e238ac05e8493006207945548e852a7620a42f68993132a267c4c59417127107966388e2b001202f424986410062017caac865704ba1f743ed846317861b5c0f28d3f2b921c343998b5b00421fa407f864d1742196c1168e7f1156056c460861b12c9196e4c98997132a25543cf898c8c9b14ac798841b0cde0f2c697864d045a233c54789968cb3017c66987dd04ba1ec43d985350d55195e3d887b30a561aaa324c6490fe6258c5038a0b2ebe2822324c9c313822564baf89c48c7f1b5423684488bd300c48c5457b8bd215ea313c0f90a05021e0438266872f0cc4b2f9331072e075cb2f46198d0e09d22fcc6831ba517de3f387e529662d6a1abc5c52c010c6e18d823121160d5c5ad45f5a486194a2f9c6a12efa32e416681490aca018cabc45f18d1e2ee40f78b788bdf26147458980832f065c4be42e985721e543c882e91dee444a2f5c9dd0ade27ba2f4ce130f8a28122f3c9f1129230344cb45e58ec625f22f1cabb0f9d07262f781c88bc3267c6828996837b1cac0de45df849a21722edc0031251170e34a85bd8e56182c0dec66507ea06f22dcc5131b6516de305872b0cce199401887971cba550499b86cf00263d622dac9bf00b628322d9c00321161fa43f281e106da1c9c6ab45b18f224e0a2d6c11309ae0efc1db9065290d16ae3518b0e8b23045c31d458faa72493a2c6c49b0a723c0464580f714ed161e1d784d08b0b180c34386388ae7372407c42d18c0a0b422b3c5fd0dbe1c722b0c2d7008a41c48e5856109aa4eec3b345658d4226c20e4c2d304361a9c5a98251035204940e4455d8bfa27c22a4c6d1035631fc176453f800628544e0871b26b614ee3f287e7068e040cb3a85c9035611b43684537a26e5f54298d7611e45149e4fb87ef13dd14961db84bf10e5146e3f38e8f0e622142287c7a513850c763c8831c89f328243f78a1a89eb1e9c2c1815b2b05138e12183d112aa0a8c49a44b79f862502126c22b17ce0c543ce824c892b0ebc91084d4891b38f4aad4489adea1f62242c0050c260912241c1d920650fc690d83f1172d0eee34f8aec8763181431c8637185e0eec1d8824488b7116c491446f94da25e2235c69f15e510d63028f5b0dd20ffe88f863722ae0eec1d8801f229e09121fcd28b26a90fc69178ef683ff01140ff43c7811235e2041c1090562020a1d6c5230e222f2c6a740698936148c9e98503020201a21a7c7ff119d0cde36b87d2866700e426942e9857208bc677869085cf073c368428181f6000212fc23120be070452f95a2848b1b3c369846f0879081e4e186550945065e6368a08832b16c4595417fa872308a07ac69f077a2e0c04c852481e30b24198838f072e03d48a6811c81ab5ec405540ad990a129a053c003009d02761b68500809f05fc4928929014e02b43e3809d02fe0d3c498808b0e1a00c45c4804f08d60b5c16680f101aa262c4c989390ae2081a06ac70d01160d3c04e80ad0f8e029c23582cd01e20b5c5c489311252035448f40f1817a065caae40d580621c3411f80d50fee03c206ac7a90fde25344a289370db6168c06a40f1854e097a027cfdf0582013c6af40a7815a02740bf834f01161c34053819501e226fc4b1803124662bb458a89fb123a328c20c8f3312fa0f4481589e0832b) (ReplayFast.packedGroup 6 0x25fc4c289730ec624dc4a985a90e85074e0e993cf00151f8605e8b190f0a1f1c3d0861b162a270420b894912ca1ebc29a89d30f7710e4422920685d702f41758b0d0e091e1650387a112f90bae05e849b093a04bc58c805f033e1dcc3d785350a7216c40ab82eb1d4e1ec4576829d09561dec3b5843b14191dee4cb87a112dd1dae3bc87710ed61e844bd8adf126d1dae4bf89490eb6015c95b42eb817a126c3d78535034214e4af280bd09361ebc29a81a10a7238ac8bd85b1024a055c26084bd0f2a04bc58c805f033e1dc4193826b123a0c3c4b887d90dae032c3b082eb0ece1da63fa89308ecf02f424d849d0ef21dc449e89bd15be26ea065ce2b141a032c4df814f12c50bae02f80a7123a02f429c853509361d844988e2b017a126c0cf87710ece07f4175886110be330443c8c2303651d9e7158915017a126c24e819f0ece26f44db878513751d9e05e849b0eee0d2444f81090ef658ea3b0c9971316267449c89551b9a16a44c6475b93fa41544cb47418f422702097c0bd0e82071c09783398eb602f2097c0bd0e8204bc26487ae825f02f43a083bf0c062b2c5d480bd0c061d041de83b70672098c0978d8105b22e0a097c263017a180c3a083bd076e0ce477283bf1596030c48e879700622c6402f87770ee23afc4988157025e00f426985090eae31bc36b86e90ece13bc3b588170ed21d8449e89bd00ae4adc69d476b8ee21dcc0fe87f506920bac3dd89fa8ecf017c053891d0a1224c477287710ed607f43b38dcc8ed714240cf8777102e1d843b5893d137a26dc4c5878598461ce469d476b9dca1daa3b0cee513761da44c847418c0602f431b859f0c761bf466991a30e82135c24187dc8e83180c8bd849f024a328c75f47399982229219cc70510e50a2e05e86390c6e050c1db95ae84c7098c05e419f8e82067c05e828b04c7044c19c826285171d0405e8b01051518ae301862a8517067c3a0828b0ec237a405e8c131b0219bc58c805f0eee1dc43b980310f5e3ba43d8965918aa142414e891d281224c43ab8789003604cc39c860303421e5ca228ebf02ae1e14821916913f6205c3ddc85d0a9a4b5a3c4c5c9004256d43f447858eee14243ab891b0fea0c441a4877b1bbe24523bdc5091a8e21e23abc75712dd1dae48d87698a121dc43b3c2eb179a218a3b0cde9017a304c6c0866f1632017c3bc87770ee224f44df89c7137607f44db851d0cee270c30181a10f2e1ec4b2c8c55288a0a744c58ebf00ae4334625428b817a067c337805f0e820a2c5808b7d0f5e5bdc3019107081a0efc264827f0fb90a2e05e819f0cde2c6402f87410ec200240ef96f72416017c30180bd163200240ef82d90e0a1ebc291910705161e5a38ec71d12b11d8605e866f0eb714e43d740f581ea077a3a0c19f0e821d6c495475f940e27043fa8109161200c4750475b817a19bc02f87a1130a19f43a1cb0d12e91d063a0819e8cff1d0c33f8e068e8725ac33a8a1a8e8319bc3d7866f017a017c29a8b6b1741067e3378933033e55745b587990e82265caae89650e860b2416789490eb628545d081e10cf2284479f842f0062000c71287448eb755743a187410cde02f43a38bd524fd1d1e3cc82cf12920b244e08997017a3a8c6bb8a070fe61d145be89f08e8b281c4e0820b006227f23a1c66f017a1ed429a927f182a2e823a0d55d0cde3dca382d17b093605bc2d841a182c645ea0cfc0bd033e304c37d869d059a06142b281a08df72e4c49945dd8fe64f842b8803112f50d4e2998318833f24cc3ce866f017a177428485350a66148c29c8353033d1a164e6868313ed0d4e3bc87770eea1dc45768b1512a625f44bc893712de0f4419f876300ae312c4c088a90c06441c4328352833f02f42ee85330a6a24cc3ce819f03c21ca43f9897d12c6019c37f419f817a177429c85330a6a24cc3ce86850e0a1bec0cf87410e39067eb7b879d0df61c14006866f12b625ac7b9819e8e8300c405e85390a4614cc29a866f0eee3dcc39ec7230d0615ac4e64723929e27dc501873d13391a1601880bd0a4614d43ce866f0e521d044a989750cf6260430191070e42103434283b70e451d0629c85230a6614d433780671ee61d044b1893512be258439e89548e831c9437f873f0cf624fc68f873d13191cfe4a589ff13321cf62b8820a8e5326dc4b989590cf6019c4e146ff8dfe2742392c9cd0cf627ca38ec9b70d06271a389c0990011177633787ae833f00c4341847d12b224d44b08955021214742b885dd041622fc4af880b033e4b4c48e470593a2258c3418a0c8dff19ec504407d817a1bd426a8e1b022e01f237dc95312ea1a0c4c2444d806216720cec3bd08aa11340ce8f7c856b0ad4b8640a189b602820c6c603182a1c840c6868508ca37d20b1c1632c651be629a86f88d3b05248d882cd196e133408c42b58d3a0ad44d846f9817a0ef437a84d5022e37b237ac0bd0f2245ec0a1863a8b5b181488f863c867302f40898b4b067216b2376c0bd0dbb1f643ed859304fd11763bb877508be117466d45ad969602f426280470b591ade0808bf08c6b184c3694263817a567c1df80bd098a044c26b81170c7a098c3f045ad8b5a18d426b45ada746011c2d6409389221c0422b40898126022426a427984f213a21d8c04d07611ac6a8d89f28d5f25e424c897a8d47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0e0cf8917070624522c5ca110f42260219dc05f017a162c299809527a21f640af81dd1a7e219c755833a8a8f1b64495407b9d5601ea26cc3bd1bd63ebc34f906709b23c1438943078eea1dc4b2689ee84c71e445af40f59b02017c7f781df01ea002210ac03104c6017c049819f017a1dc4001854716023154774821512fa27ec4e883071b022d2488a84438d6a0edc78d43078006024c50489bf00be029c48e819f017a1ddc3ba877314f213f44f783472812200475888cf128e21a418391a6842b167c187805f017a3ba40538c55123a2c042a380030062098c04982150dae416453c834709fa5024b2c8eb10d72110c3fb85c513fe168c4f944438d72029c0498443126217160cf85c507ce26dc4eb895b070624fa2e2c77508fa1714aa48a4513e917160cf86351376250c4af87f50705110e4ea89810886286a27ec00314f2017c5ef4215812624b40cf80930062000c2a380bd16023ba462a891d0b3e0c3c3ec856d0b8a334c0ec805f04c619b46c08523042a35e4a48863c842b02f401a8b49053a2df448e8b010006024c212805309fa3ae435a91651262246c3808861152208543fa97028e031de43b8951d05091ad624d8f1b153226d2086c10d133919b6492819f012600c40018547017a2c047748c55123a167c187856d0b8a017c05384db14f20d1c490863589b6067c3bc87770eea1dcc40083cd0a22233c66d88690fee07f4176847d0fea1ad452245c580be029c50089d7143e2864aa485c513ea168c288832c8b8b271450c805f143e02f46c08523161625a475783731299167e5bf80bc8a8f02f43768b4b0b2a2ea225ec47d2cfd0f862e293228713004c83d432d8eee1dd476542eb93a61e844ba41db8712239a0ebc7a112e504be4e989c10fea426466884a681e3260c3d08a12812704bc343876b025e109405e82eb0ebe1a1c34987ad0d2a1a34291860d03b60cb4049407b81e201ec0eb8cd2865b461c3d686870d2a2ef42918533231a491c196866d27da1f941f08c88865b461c32e87350d121e241d98363065a34a43f44093817a2ef42998797190615e425f84bd098201ec1338269065a48f404987010e56297a049c63508ae024c72980b683b702f409786870d2a1d7c17585230c1a1eb45de85330d1a1a4c2a38231064e076ca9d80a129a1151e05e85230a66167c05e96f912e24f1436b85468ebf0bac29c80bc8e730da46c4881883ff556c2694045808a07fca00917a85d70bac3d9460d85be33bc8bd42eb825e1a3434a86930d0e02f416482b9059e0bac19396f912e24f1436b854709363554306946f0f2d151e48e80bd02be151c84a8a0d1012271a2d4c9470ed224f22a3c7c9014e24543bb8547141a27dc3fb89c713b214448bc45478a8e27344e789d312b626dc4e88d3b0e7235622a3c19f0eee1dc43af87bb13de27b44dd895f0b52151c3ff47c98ec226523ddc51500ae1eec4df89bd18461ce489147bb9e4a21846608c231892258a3afc9970ea627c2175c2cf059204bc34686950d261a1c0cf94d10872096c1754753940e11f43af425b8f32274c4e089651292000c12d4439800654ea175c2cf12a204bc34989db0d0e1a544b682c913921a34a68800305d504be09787ae85d71eec507425b940e10e423e88ed10fa1d4c3e48f44825f04bc175825b0f6202f429c85230a66142416482b9059a16dc3a38031173516de15c82c9017a14cc2cfd4d12a7600c4050c0bd0a4610bc29c85330a6a1ddc05087991c4a25243a2899684b70bac21280bd0c06019c14588210dea1e5c8238ab1230e0edc2cf863b04b6135c9bc872b0b6e59dc36a46f5817a12fc37a4821817a0bac37c881b0c060a2c033812f084a1ed412a879522f616c437a8125077e131ca80826b03ba1c1c39593da84ab02f43cb918704aa28a240dcc710936148c70046f98df202f240bca0f0f3a25f23a1ca050f3a25ea396c72d0da91bee00f801b2fc10ce64b6879d12a50bae09786fa84ff288c3ce8984825f067c05e8b19025e1d0c175878506722df425587b11946002c13f86d7006219263248802902326143d0861a90071fc43bd875b1a761e8449b476b96c624aa110c9650f42254a0d1c0bd16321e145be84ab0f62328c005827f053a1dec02f82d902c6465c40187dd03ba068c0ab80310ed5068e11081a290071dec05e858119a61dac0eb91f284ff0a743bd80bd0fb21f6c2c9858119a609fc3b581d903aa47cc16c474fab5a1d3c3d095168fe325ec3d089fc85d702f417582cf0dc50bae05e8b0d16d60bac097860d0f2e0664175812f16d618343cb91870e8608cc5ec8399017a1fc426b82550f611fc6175812f0c1a1e5c05e87f104aa132c3da47f1817a2c641758031025e2dac3068797230e1d0c1198bd907320f2c57684d50a1238ac193891d00be02f43bb8971278a1b5c3f883e709de200c40b880d923e202602f8768900707f41a488090fea1fda3f8c05f014e15b4715891d033e1ddc3f881fd1b9a0d2440189d1101327bc658894690071fdc5d1894312be27343ffc20510111fde40189f68fe3017c40b8e0f12621f8623e94a11845183605e87930c1e1834aad87e12702334a3f0c0bd09ae45643ec4379928626ec1bc89cc8e870bac09780bd0e862dac16f4743817a2df405e812f082e0bac6f881d316321e1458a805f0fc2) (ReplayFast.packedGroup 6 0x1f94245846728490b9e018826f1c520dd40be87790eea2474a0483491aae459c00d886109162a443868c65060e2cac3ea873e8517024c054808b04de05f41ba826b0d321be405e8425063237f437a8eb928f509ae05e87772aba0b6448c86991bd62e0c3ce855a814705f40498425014609ac302804d0d323b24369828b185d09ae051808b04de38a41ba817d0152024c0cf8425017a1de43ba87712aba04fc0ad82e710ba21844348a9118ca194c38683cb04d61b9c3728dc1008e0cec0018afb17aa1f9ca0480690f6d0cee1188abf236e4502135c0bd0d9a1b443c986110c2648f4aad826b061e1b443bc87730a921f9c179891c85cf160c170c3472d59028e04583750152024c0cf84250eea10e41a594d1040a028c09f82e1163e1b42170c26f06ea00c405080032aba05f405e86d705c2285c4d3870d0daa1e443c986110c26556c47f826b2342134a170c6d72aba0dd40be80bd0f3238944a482e10e8a24742179059086504fe50887991439028e054834b29a20814aae8375087205f4137808b017a1dcc0d5833b05d604fc48e81d10e160b9c1dc84532346000c051433b82fa48f40d594d1040a55741ba8439017a1dcc3c986110c26556c1358dff061e46f448e85b7294504fe054834b2aba0dd421c817d04de024c0cf8425017a1b34175870d123a0cec09f434b86ea02a421c808b04de38a4049819f084a1dd4302804d0d9a1b4c386833b143a288c0ad838118c90cee0d5837502fa09bc05e87730f3a2464175891d0b3e081417342eb8462070464142e7862646f2045c0a90126067c21280bd00ee14e40af83a5008a0ce417582c305aa000c04583192a7624c4173879d12e63824ae5820524da0bbc302804d2bb6577c1db8a7085df26044c1916d24725992173c0bd0a72067c04980a902be0c644988045074a0bac16182d506721dd44e48a1d133e0b9c05392a685cf0bac16180a9133e024c50e82d5139202f40cf815f008a14e41d28003102e0ce421287750c0a01343668a410e1a1c6c4ed84eb1261022e05e849b05d60b0c0548539033e024c0af83a5008a0ce403b87770eea205c04584d905de1e744c08e0912ea25e43b182e685df02f424d849d0eee1dd44ed8201143a27e44cf82e78a22056c397408b817a02a40af8b01017a130c054819f0126057c0228817093645ec17582d505860a7429c83a5067210943bc87af0d3254ec49882e701160884b46834706f60bb63ce932885d72be405e42e7809a450c2d64221814e2bfc47388d12b721e74add42158f3a15c4994952b12e5070e02280390c0e29c2022c539059e01120afc15f2ab902a605482150ed6057e05e853910cd02a602f8931017a057c0548ea70d5a0854049819f03860d1c11082e703ae1f9c3f48eef0e66168448e8b5b06960d3425582ed0f4224dc175898085db024c10a80a9017a057c0e182e704420d1c3f487e70e662d6c2558ea703ae3bbc48e834d06961684356819f14222524175c51308ba10a20ebc1d713810b9e4b880bc844302f44b88784838702f40548971038507c62898234838702f40af82150126162c0e18c7b017a02a4753821500be1f1c049819f084a1ddc3ba878500623bbc7848bfb0fce1fa49be87330e622d6c010848f10a212ac1c980fd0dae07c43ec87a10ada334c4b989372dc24f840e791a70ef61b4c1758eb523ee52149ea915083870bbc10a80bd02be1e140548f091dde00c4753805f0f8e024c0cf8425067604cc173905914921bc48d0878901c6007ca9e81c30daa1e4430884d309ae14d48ac41c3861e24743bc8773035642d47ac81c305da01bc4348c3910ee08841c187a10e9a27021c1cb3112e50b9e1739342867702f438687e3006a0e4a177c0bd01523a9c10a84250eee1b5c0f887a112e624dc0af8f090fb21e142b68cd3039e1b4439887e3101e00d43bd84ab0ec62a0a0f8c215125502a610a805f0f8e024c05e833b03e229e41a3818f01521b5c9e288110a8e03c20c7c0bd0ef214e4433884712622be475880f104420a743bd858b013f027caeb40a98706024c0f884fd042a0cec53c83470062017c05387c7033e02f41c98327123a54f45d68f730a1214d435585c5126202f429a8509014e024c0cf84bd0c6a07f40c780a913fe168c504418f939e168c4e840a9845e1de43bb87750ee21dcc1e680a9119e235443488a709d2014c59f818f299e0c3c177854d13f61fd45254635833e18d435a44bd8a6a14244f789ed1efe26ec4e687f5184623a425e46b59386275450495fd0cdb348c324c8e9184518d60cf832d1241171650889f11d420cb44e94393817a1ddc3ba88110fe212ac3c285a30b8a1e8450889c112921fd48d3839313a517163c280bd0eee1dd4b708973126e26048d382eb072735fc11093030e9d0e0e04981f1042a0cec53c8031033e02f43768eab00f60d7c36b84ab0c921e120f8c2150676017c04980bd1b022df401a86ab16b60e0c37786ed06c2416469f87e71cd607c41c94383842a0cec1c187850f8e017c40885c5278e1fd43a045c58f8e017c10a8383102202f46c080f1014e067c2a381db0e9d0e0e05e82150126360402f8b49053a148c19d80a7033e1dc41938beb278a31c45d6891d0dae445448f859f0fea0e0a2cfc7750ee2286c4ce896b204e5e3a1c1c92d0706284c4b489a71335)) (q (ReplayFast.packedGroup 6 0x109404980a1017a45ec12a828b05820ae415e87ad026b02a405e8533102e1424050808b0126067c3bb8775026a1e744ba8979130224dc3b191a716721c34159d311060d0a2e05e8605009a21cc3668eb908e60faa011d659017a024c04580a104aa10940118eb907d611cc1fa4023817a024c04580230a66028412a917b0152109458b887322261814ab091350566132431685692aca1d0c40b828b0ae204d2159c08b017a024c0508255162e444cab0917b10e6181401184d70ada0a2ca1a8f728517028404580a90126067c19c87b1017a14cc40b85090d32029c13f968d00620d7c1b48743123a08544a88a1d13b608944e44023817a45ec3da828b162e21cc54d9113063e008c18e428b817a181c1db8cdf29e509568bd852308863ce41138607076e337c6a74227962e555488940a1817a2c0405e806d015202844cf8535175a5572050c0bd0a6a01b40548799014255745d68996814708bc15c80bd0f2e51747cd80a30263556c9f8932e814701bc0988f5e81432c0405e407d877a107c211846523ee419c6f6406d815202f403680a12aba0ce4350807d0a6a3c146a083bd1f5e386c0ce8003089901f6054807d014209fcaae808b0126067c21287770eea04d43ce8981126e25d41138979079a34544528a91014653d2113c0a10152557403683390d422df405e41219ac235e2051c8010c0a013466740a18142028c08cc69f0df1028e050806d04de022c049800b2e1a245a050c0a900da028c1668119015201f4a68843904de00c405087b280d311447fa8068823301f4036826f011602a404980bd0232028c0c28121026b02a44994121827e534405e83c30eee1dc43cc82bf1292281c4e9851d024210bc1e685e7114600c445b8ea11c4a3c3a090cbcb0179046616480bd0786090c03e806d04de022c0548093084a37ac005970d12da258c5e5896b12b6259c49a826f0eee1dd44af83cd1a2a22946608a9102422f7455b407d80da02a403e805b0672496c051407d80da022c0548093017a01f408c8353026a205c49981f98eee1e744b9893712f21d8c2ee413582321a6405e83530df2002c15a893512da259c4ac895f12c6256c3f981090a2626b401889608233557412880a280fb01b405480bd0a4601f4aae8e1f014725b43cc896480fb02f403cc523063101b6137808b0152024c05e87790eea05f4036807902321e643ce80a3138238ac4b989c306a61a640ad89bf0df21d9c2098523170601f412a862d0f26045c0fc81351a41028e05e87770ee22f54051822724b604fc4a4842f0af6274a113c7770ee219344c040a3817a2f540514119817a1de43ba8951139228745ea89db232a27e4051cbcb075a2df4aae83bf076e578a03cc06d011605f400480a9012602f43bb877100f2028c4a889c9143a4d6c4fc857b13b614d40018beb05165572051c07900da05f4137808b0126109405e87790eea1e643ce80a3138225cc302804d14821b4c20982eb0936148c254911f04aa011c08c40a380f24d6c3ce80a3011602a404980bd044e286c4a5813f130227cc1dd83c313aa282401889ff1a7615c464d90b6844f1e7403c808b02fa09bc0548093084a02f4090853516022facaae4121817a1de43ba833f17d62bb416486ab0c0a013436982eb223e0464266863c814701e404580a9012602f43bb87710872028c3cc89310fde000c9ad8a09128e281c4f78b010af62742051c0a9087201e40be808b0126067c05e87770eea254450e815b01462fac28485230a6a582498289f88147287421c80bd2aba2c049ad850c80f3022c0548093033e02f43bc87750ee2029c03c84390146254450e82a902b6319446b8865050a014c02b89f90a462df45f5955d160235e411340a3887202f43bc879d12621fbc17280031412251c4be82a917d6027c29183472d1901e63ba819f014e01e463288cf17b602a405195132b09028e3ba819f014e01e463288d710ca056c036808b02fa00240548093017a1de43b880a312a22724154828500a6015c4fc852300062fac1458d791a9d028e3ba819f014e01e463288d111ce01b4045817d0012024c05e879d014624f44a6893707860a2c5c640a38eea067c0538c6511ae21943bc82a902b61dc4139828480f3029c036808b02fa00240548093033e02f450e89c31432286c4a5813f0f3a1b6c4c083c3051628244ea847d0a3a05fa036c08b02fa00240548093033e0dd4051806d0872029c04e8079143a286450d894b0db6312447688bb143600c400189ff0516282409089d480f3067c04980a9014601b41ba8439014e0274045826f1c5205f400480bd0ef21ddc3ba877102b6319446a88d7114e21944158285123a014c001828b00f209fc15982310a465244935407998ca235c03c815b04de38a4627428b817a1a7c37c81de813b1dd4a68813f2a26550c632406d811602a4049819f017a02745ea813f02b609bc714837502fa1de43bb877100da235c432882b050a2474696842f0ab6015c135c799129101b609f815b04de05f413580bd0eee1dd43b88c650ca61c341e587e50fce040c036855b0f324a72036c49b0a4601a46968503002633b4036935917e2450204ec0bd0d322df404980a9011609bc0be837504d61a6437c80bd06a6028c0cf87770ab60a2c303860906ea05f41738a7b060e1c9c04e8d56860f) (q (ReplayFast.packedGroup 6 0x15fa06ec0dd024501b6036893286a700c419083528be337a43438b1902d9179e3d089f513ee18744af45c5938a271c4c589c312b208b404f44158bfa317a1d6c8bd16ed0d3e29183ad00d21eba131cd5b082906a62fe834f18c902667e38db90a82000c01883bd00fa13640d48099071213549bc826289b314d426c4449846218240a18a9d02ce5a843f643db8a8248321ebc0310c161cac333866507b60f5c22481f324e90d061a085b7863a5f521a0c35f00065a32134c12502e9073e3c8822f0062309413480e319da5d3c1a091b30e62073c1d386d28b3f0da4b5d401f80061c8466e801f060d164e3d38e9e85af2d245be82d30d55026e24d8523000600c436b951301361cc4399802116b604849e991a31a9e47548fc83891c82411c9a4409baa261b5c001803105ae026c24d85230b3d013e001804f0e1a00c4291849b05ae0e241dc85930b3f11442238d4f09aa1b3472086112ab5164e001804f0e1a00c404dc09b23b23e422c5d00b0721160639b8b7d16b619749e945738ae6109c3088613007115ce2b98f91024229622b9c0030062026c8d18013088e0ee4366960d0e622d6c0108061159108562b9895312e625f410a941c8ae7093447283f50fa115a64a78a0d13ee26744c2855b9a76153612688a08a8f007c3f6451b80360db432844a58c0e1294823450d8c0e0e6c31b44e9ac06180c3439616898f1814343872b28fa3f8c5c38cc91b8e4cdc3668d2b0daa4ee49a093f702e5130e4248a3a89831fdc506441181b203e20b3c605009a18e2019c03302cd099e187831302ce2474019c369103200cc5cb41498292104206bc23129a6099c18280d7004a0db406744118d2a2c9c1258bb30d3a104401d44bf8d1a3054033874703d507e63e381f9102d127e504846513e5123e4b1846512bd123649484651249122e50589f508cb168c22ec031124d10a69ae80b8884728245068963119a55c220fc7e90fca1c9c425420f86c6083a1facaff1846256a0bfc47d02fd0f7e4e88c1f14110eee23e89d4876b4cdc1f484730d9906d61ef8d6c81a3164c669858114ca03440da43978f22134a1c9c9f913e227dc9aa952487071a3c39085f128490e0683586ab1d250dee3ed8d3f08c503860018aef00f603842f442b3afaa2bb41648beb03ca14d4355913706c60acc644431b837245020f2c2c900062da4845831b03ca48ca1aad2d317a220aa1a9c2bd105e0d542b9943281c3017c1648331072e3de4070846285af468c6908d791f223844b0940a9a34602a469041d3918a37c40e941ed85ae1b8a04dc49b0a46468c70d859c80771a8427682cd029231040aa800b01361864926947904da461c628863b03ba0ed401d8706827b181435085c3009218e431b813d076e298c64141a98c0a58648bd849f2c3a070402495410e5a1cac22441a5a4f214bc79c800d0b1a2f120aac1490d420b340d281a903da092c8aa8c2502a90d360848c8e86970a9c9da86790c3e21d219ec36926225ca408080fd20f906f6302868703790c7e3f38dad0d990c769ad8c7700060d7c28d42eb8d0e180c2988687162a2bb426f86031bd246345ac82eb1c7205cc923840d097e532a176c00300be0d7c5bd86450fce5a345ad84f703f64b82175c6030d0e441c3348b5b17c505460a8934c85cf3ba434842e58d12298a00fc01f00361722159c46d08e21892145c4ad1c810a26afe805f1435057640988fd02b909e63c687790f0e2b74420827884ff53bc14489f484d7180c56b863884ab1e6471289c113fa1fcc084898884731b6c110c7ef0fc107c650d8a0913fe286427c85710b4606de36d87e0833f263449f89cd13a203344db413583e208d4288893e815336a46bc40a393b61e644e940a184d62542049ca0f0f32281a045c9db0f3a25d2036c05f1261008e05489330152008caae806d026a08bc04980a10116067c3cc894913a6028c0db8003140d06dea68879913a604fcaae85cb0fde00c44fe8e25026e10bc4d290b6826f172c3cc80311c4a274c05e849b0a4649ac5f58427138257a445c8cc117ba284c720848c81471e644a4955d045e0ae409f80bd0eee1dd401880032386281c5a4851d085e3a84051872f22f6055c09d4135932e1e644cf40238116028403680a9012602f40118939133e26644c6879d12de04d41a9925b132a262c277851d021200c418c89930a4626b44c84135817a01b401180930116028400580a9133e1e744b7970d12aa26344cc8939133a00c40018993132a22142b8899106e6148c5f5898a8047022c0548093084a02f40118609153208e424d8135009a450c0db86cd0da6447c096863d077e131c2618015026e080415e833d198a0a6c89a958d00dd080611c813a826f0ae4a004135817a008c54c849b093a08e430480a1011602a4049819f0402596409a81370572050ca008265008e130426393fd0c8a0ae411c834124c20da40969255172d04de053879d017a0ce44ba8979130209fc1e6813720364a3209ac699017a3e040118a9909360c6437a81348403000c100870d009e3e048e186990565008e050808b0152024c0cf8425017a45ec12a802305720af4160833905160b940018220826f1e744ba898312f2260409b89728443205c0188319014e09fc21c822105da08063bb877512a228744ed89f90402469a172c08b0046) (ReplayFast.packedGroup 6 0x18cc1348c570276096617497be8427023404384af044e150c13388370f621a7c3528743045e0fc2043c2270a82248411385410a1202342468031124e24a42ba879b095e096404382e312621cb4b9088a1120e21a410942e38aea1fbc7908c62810f09641138541011a123401889290aea12bc3e3808712621fbc3a34087861e0b0c39d833d123a0c54189872d138225fc1af8623072208bc043425981a6089c284808d091a00c449387bd092e24a42ba879b0c2e155c449889708c22204485855326aa24c419e891d04260c4c17188ab2a6a470ca6189c3063a2bea109c33d123a00c449387bd0fa61f3c36b884d0fe62bec38d831f220a14ec3c8897323865efa069c2270a1202342468031124e1ef424b89290aea1e6c3be878104b22c4c10983410a82034ca3292031126225c49884611102242c19e85510fa6247421286d7109a1c6c2a443418426089c284808d091a00c449387bd125215d43cd84af0a86099c28787f3191e042413ec94b0f4a250a133c2bd0f6220dc35283408427023413e8213154a0c5c248850e84270c3c018822f0572099c287835f0722084c311427d844e02342a080d3044e1504046825916261df42848031124e1ef424b89290aea480c49891c3173a346212cc227011a123401889290aea12bc3e382590fde174c2a1807704fa1d1e63185c1116d174e4948031124e023424682270a12096415d87ef092e15d41f7869f04fa2c54287826725762a92287c50f137509661138509011a00c449384af0e5a150c1f7869f126209f458a9681067a470c55285d304b11cb61618f2f12610aee3f782ba84fb1d3c3d288b113a9089e396808d0c8a089c2468031124e1ef44948575061e09f431996732a0a20640589017110224c448293548c6700c449382670e8d09f6187864503c2123401889270f7a125c49485750f3609f445a89310ebe318c44988810aa602c440c891d2ce60c4c15c8d41136d09f618781e10062249c3de8907115a1f2c2a885530dae109405888192ce64e5c13e8c250c6616b23afc1e1091a00c44938497125215d43cd893118c63c345c0874f928649e44e6472d8062249c0468929044e19140f082bb0e4f142c49242bb9ece43f2113c645067a02345d69673091a00c44938929095e1f1c8e187af1d5e1ae435294b704221fcc393408d806224a47a482270c8a02348e187af067a1a944148bad0575023611386451e92023439696fb175a1d0e018892712521d0c3a3c9c713820fe44e147438d7207840188927125215d43cd87411216244444b880b1262246418b8ff31e8a2b0449a474183c21ef46ca87cf14e63e74a82472d844e19140f08f49011a00c449387bd092e24a42ba84af2e8213dc39686351b062c4470b472d8062249c24b89290aea1e6c1338bfd21f913de2ba89c7138236144db43618c6a25ca15dc4af0f8e1ae43a04227844e4c444638d36844f023456d884d0a5614247a48031124e1ef424b89290aea1e6c3e38227085612d2113c52b162a2dec3558b5b09ee0aea046c08d1e6a0692046c7430062249c494808d044e1a7c6f28361162a0ae416089c7127a25cc1d89569138a225c4858504844f2b6c04687431252089c6f481611385089e3a180a70062249c494879b2dee089c50d89d514320d7636d8dd2844f24a42579741011a1d0c01882c502c22c541c7864506ba247457382270fde477cab6895b055e37ba113c9851aea0abc4b54161add2271a046c743125212bc0b0808d0a1214643278f39126e24c44a589350762046c4a64161895e17cc15c959702c2089c3038cde811b24a43f987430062249c3de84970aea1e6c257872d011a1d1c1d884b1112e242c53995c48e8f08dc49487f30e8600c449387bd095e2b3c6658dd12ad90b16162893e811b0da411b82c1210e13b40b08295011a33fa396c37512521fcc018872c8e8700c449484af0f8e0c64b4086991f0235343d88f490a120a7419e874184221fcc396c5750f363d9c7b147278f7a15d43cd87131eba323a19ec33d1bb91c4e3de84af1ba108f6462859b04791c1e485890f112e22ec2ab8c6912ea3ed449b47038d022fca380cf6705251be64c68557132d1bd69aa892a8de325bc539898a87f70fec20646b58e2a25fa356c93712f225bc5d388a1260d0ec6018869f0761108e4ca8a090f4e28344b186791416029c36d842289230c54248469191322a1c13d4491871e24721ebc5c307ad0e3e91982bd1bba3d3c417847525610d8658a81e085e312bc5f5854305922fac90584af006e249c05e85091d2a4d6c79a82c90f621cec5f5835d241612bc01b87c70b2e249c34f88e7121652ac87e830f02970b2490587b12b2e28cc1b082f104ca1a3c3198f9702965adcab095a71cd6005400e9313092218c422b4361859209bc8c3868f04da052c1c7836106c655d4a23438f8fce42f41c7468fa37e003cb304669922a01b633482a7095e02f41a4941700d91a0e3d395348cd312bc32789210ccb12bc05e856f092e2aaa32ecfcf2769194e4a189cd12be1a0c3ff463b8792213231ac97d130a24dc4ba897712fe15bc46985568c3b1f1432782db25ea18d44be8977071618744bf463585b64bd4772864f0c5b02f47bd46258c9e25044a48f6f128e18762b795348c3325044a485fd17ad025e3818963012e2152091c6ab1b96)))) (q (q (ReplayFast.packedGroup 6 0x36d4b444067806600c449387bd125215d42578087016a1234a5b80b1063a062405880670292021c25780b5296e12340198031124e1ef424b879b0f8e06f41eb822715423054719829d123a4bd4573824b1272250c4a489370f5217fc7ba424b892e1e6c815896f12f21104629422780ce062401983d7109a021c25780b5296e00c449387bd092e24a42ba879b05d106f60c480b5010e12bc09c41898162019c0a48087095e02d4a5b848d006600c449387bd092e24a42ba879b0f8e1a343498aa1070e1fbc2f0810d21061ad2086c7ef0aea24fc6c28948816302d404384af01622bb45f586930a8502c60338149010e12bc05a94b7091a00cc01889270f7a125c49485750f8e02c4346869303c21d8470784f70e46062c6c28745129102c60338149010e12bc05a94b7091a00cc01889270f7a125c494879b01621c843d781eb0a861fcc27796cf07ae0e0c4dd89c513823b0c2ff8b6d123902c60338149010e12bc05a94b7006600c449387bd092e24a42ba879b03c20434018872b0c16089c0d9866680cf06f434380b115da019c0f08087095e02d4a5b848d006600c44938497125215d43cd84b111262ca444b8841116a242c98d8903126214149ef40b18c061a1c0a480b5091a021c0198929095e1f1c12584df19e602c43f78aa10e42396c1fd916a816302d412584af19e61a1c0438149001252dc24680330062249c3de8497125215d4356834111262ca444b8881116a242c2a985d521fa32740588479061e247441a929703110d0625794b7092e15d43cd84b08497052404384af016a52dc24680330062249c49485750f8e246416c8b6f062e305415d8aa08293021c25780b5296e12340198031124e1ef449485750f8e092c6f48149063b2dbc3f98dd10d59052603381488497170c34a8087095e02d4a5b8031124e1ef449485750f36092c9498aed03c21c02125c5c3010e12bc05a94b7091a00cc01889270f7a125c49485750f362e245b787f3021b2ff414940b5821a021c49484af1e7e5d042e180b5109a00c449387bd0f8e15d43cd8b891a9610ac3fc40b5821a1a54301824b07ba205405a424b821a37a42e18695010e00c44938497125215d43cd84af2e82002c6a584ed04960784519831d03121e0c1f1873727f612c4029889d112e20b448597810a0a3c7a18ec0331dca00c44938929095e1f1c48e8211180a4bd43349284821b28d43e38033010e3cfc6a581e11c5600c449389290aea1e6cb6095ff014e24749cb8cbb121a243c66088bb021a116433486db136e1c746e940879e66021a113c0310a8e199c0b9924724b1021e043822716f224c2148c2d50f61089e49487ef0e76021c0198031124e1ef42ba879b095e44dc3f38da716b21fa49be8c7b2a965a2407b81d5011a3b5c13a884d1742089a0eac2d5072a0e440ea90bc844f1f8412342139216142c76741b38c52519a046c6950d0e029c1498d630425021e0198031124e1ef424b89290aea1e6c25787c71e66021c736891d19ba24c461d87ef011a0b5479a97d50f6233cc2468419052619bc426818b0fc2178448587a913ae274c1168ffe811b24a40198f331b4e021c66e89310fde30ec73685750f360234486890f1222330445d880b1a02084c13a87af2ce614bc0d9848d18c5084e3f7866f0d0e084a043cda71e66021c34687af182a14bc16a801e810f1f8c0818f33006600c449387bd092e24a42ba879b095e1f1c49887ef010e3cd4919840519e610643c4891d0cde17840c5847108da08b43d48eff109a029c9758dd313ae17fc4e94087925224c43f781031b4e3ccc01984af010e0dacaff80211dae106423682270dae18ea113c9290062249c3de84970aea1e6c25782e8810f24c40818031124e1ef448e953d0b9214bcb608c7109be21340538ba1042900ce01889270f7a24a43cd808700660b0c148836906be24749058df91b96213460a8cd5126207845d080a7044d0ba65fe862e8523021c01982c30062249c494879b226e482c6fc8cd5182a029c5d0884d1262374c49042278a7a13da109c84d07e900ce0438033027739e4109813b0fd5084e39a8737287a203c0108d43146228cc89594df0a0d018e82d8b5b00c6203c39a813a80c70ae4117823d172e486c03191808277203c38b83e514660a44283408d8062249c3de9397098e5d32019c0870062249c3de89290aea1e6c25782130276089c87e87cb061e1b5c174808d20b63094019914f272e1caca35408d8f3624a42ba8087095e084c09d822705d200c449387bd0f961b5c87e830f126202347b19355058240e4a828c2f0b090ba601889270f7a1f2c36b8764844f084ca5b80310f8e1fcc21c87210d1a3ee43d78c150a8620dc14e83831d863642109c2bd0c8a150c34987b0827724a4069c575095e52dc0188927092e1e6c5fe408d80621e6c87e8f63061e08dc1b495331031021e0468087095e089c2a182670a1200c449387bd125215d43cd87c702760a7415c82c101a60ec47b3821314e636441b4833d2d19084e01889730fe63d8c19e95c481a70b0415c8227053a023404384af0a86099c0698509091a00c449387bd092e24a42ba879b0f8e1d0c19e891d1b2238143f98b9513464104acd87068277084c1b7808d010e12bc113854304ce24a42ba879b106e1ec4337869f0d4a1d0c0f0822f24ba) (q (ReplayFast.packedGroup 6 0x1f1c00b81e5087200cc03394ad0062249c3de8497125215d43cd810b0a8236e416792ff0526530c42687b512164bac337889711a22cac285966e8217005c0f28031124e125c49485750f3612bca5b84b5020712bca5b80870f8e10e42468033125215d44498b29112e210445a890b263624c42ec85052f0d021e00b806704a2021cb4d86a51a9a002457681bd04621ff453d810b1b86040c8db83230fce0dc424397490e36071422980051c9a10720dec017010e353424686a515da12bcb4d94b704a2019c0198031124e125c494891d02922bec38d81bba81210046ab41498aea1e6c0a4890b031226ec4c5893d138a314c30089c283131fcc5ca41499c5612bc42f88a32c5a2d8498d410b94f61ff43528d572d121204a124087802e12bc043810b06321a64931410b810e005c0c4814904a2019c0198031124e24a4a61927f095e552c24b85750f3612d4449889915ba2a1c085929c8313021c246801704a2019c0198031124e1ef424b89290aea1e6c25787c715f61c6c3f383470206355c23681890dae1b9c6e086e503761b5491e828b1cbe07948dc82cf097217043f9888e83771e4c309861111fe5adc867833b2a79062657d846708da1c6c3f382510d9a1b440dd861303964d040f281408293019c00b825124fe12bc043954b091a00cc01889270f7a125c49485750f3627cc50889d50aae0c0c4498a191082220438d82350aa210940a486d70d9a17ec59e4149942215d44ea8557112e242c3de879b037a1f2c2fd87d5065e3982043c01704a2019c0198031124e24a43cd8d2d18e22474414808726b62bec38d92ab1c562d6c3f383472c6e07bc0fa927f1f161b5c0a480b5042206244a54211845a1ef424b879b095e1e9c0ad86191cfe505c2fe89c0810f005c63888291a5a24741288067006600c449387bd092e24a42ba879b010e530c426865b045a164c0deca1112ce1e7c4ea40879a5a247400b8c7104a2019c0198031124e24a43cd925b1c56021c4a5961b0313505c4e14087802e0944638803324b638ac4148d2d123a090c01889270f7a125c49485750f361f1c04385fb031213bc4c5893916a20424a0b93ad191d062601889270f7a08b43d380b511ee3e4c0ad8a910e5231f473f40878d32005c92d831918e220a4696891d04a2019c0198031124e24a420586d7010e0526019891d125213bc4c5895512721a5c48588271859021e71584970f36021c05a83f3127e0d544db40b5926a22244ac40878f4e08b441f883d1fd22934bc640179232021c00b8067006600c44938497125215d43cd84af031202d479a935b1bd211acba084e302920b14b7b902b2ad22474449889916522d341ac8add198222d4af7937d29561fbc787885a8293021c05a8de90066005c79a84e308d624a425797410f3605247bd40b5810e005c0198031124e1ef44948575095e1f1c0de83191a5a353429780b51dca084410d9744837b021c00b80330062249c49481bd0a5e0e9448d8227053e0a844ac42278f7a15d411382290f3632ba0dec241006600c449387bd092e24a42ba879b095e5d047728e45037909060c48087002e019c0198031124e1ef424b89290aea1e6c2578de5053a010c0de821b1216089e539891e843700c44938497125215d4257889710a649c475941bd8de22c44bba40438f8e10e401889270f7a24c483483b1014e06f44c595d1008506f61148c3509450626033892c816b00cc48d408780ce24b4043892b0062249c49483f91261021e48c801700ce00cc0188927092e24a42ba879b016a05240438d4d03123cd49ad805b109a08643d3865a8313005c696806712321e6c49485750062249c24b80b5006605240438d4d0f7a062444b890b14e61bc43d389c28313125c25786f91b061e9c2df8e80829334b46a440b58062249c3de85fb29864d6c57d871b0b422d6c07785f70fce07d4b3986d70daa1f4c2129006810f1cec01889270f7a125c49485750f36023c47888ab10d6242c4498a731a5a247418a87d30dae213404385570a7d021e426935b127a5a6c4db401780ce00cc01889270f7a125c494879b0f8e021c00b873b016a142c7b386f4816b52b44c88979072615748944017810e005c0198067295a00c449387bd092e24a42ba879b126202d40a4899113e225e42ae89bb045222ac71f88930aae27320a4c0b5002e24c4043803300ce52b42468031124e125c49485750f36142c0a48189037a4e1c47d88a12b7e27041268fe9123a48d412041bd8f7a125c2ba879b0f8e266450889c30452155c44988971d3e220448585fb1a6a154438d9235084a1b3451783368313248471f891e829326044bf969b11f625d205ac0870066019c01889270f7a125c49485750f3602d448c89290a161fcc0188713124d02d6a56899112f21574114908514e5021e4928067125a246449480170066019ca56848d0aea1e6c259808712625a6c49040878062249c4948087123e2a2449040878fde142c38940179232245425794b7006600c449389292ad22274416808709c6005a043c031124e245449495691126210424684af006615d43de8897121629cc98d8de9010e02c63ad89f0810f00c44938915125255a44498841091a12bc01985750f7a225c4858a7326360b4c24b8067296e445ca5687c70bfa1a440478aa11a92086c20f923306b2) (ReplayFast.packedGroup 6 0x7ec23b830508220a6a0dec03113fd062e8bd81fe82f3502427e416d869e02a20b3cb830936148c6a784d504c216420b0c68d0c1614da0acc6012239052e35381ec829342945bd414786ea000c02f87d514390436508801713ca2be44238ebd059e259c5168980821708ec26984d508a2167406d8a8a8093126c1de820d0a4100b61df83b7077a126c01880490c0a1e5c1da802c820b07046c38ddb0909040e5148a3681bb005c49140ad8af62842043c26d04ca1a3c8c34071a4ae2472033c3d109c6254a01dc6030d0e05b2019c6030d0e2c7458a85f0802f000c0438017126100a6053975d0525005e014801700ce00c449387bd125215d43f78071006617cc01d8d85125500ee4e987ef0f7a15d46c28920806700a4056935b00e200ec2d089290fde021c00b8067006600c449387bd092e15d43cd84af0f8e040c27b86ab2e5638ac327810d0bc2222448e8433061e0372081d35b009a1814081810514661e5c8c3810b0a0e13fc2978bf11a721fa2085d1d5073216b2082c605000a050c1198e411f8200446769127059e0992081c6052cfa0704b2786cf03f605e2056c07112521fbc0148087002e019c0198031124e1ef424b85750f36029c08189d71432145c6c28a13197225a408280ad02c104160338029002e00cc65c807112521fbc79a82f082071e6c49485750062249c24b87ef15761412038c029002e14ac5f5891f125200c449387ef0f7a125c2ba879b00e2178a06ec7ef0aea1e6c3de87cf092e2aea038c01700761684014852b1afa2d9c4948031124e021c0338033061e0c4c48e935700e203749aa86df0cfe0e3206ec03300ce005c043802900761684189891d0a5635f41879357125601c62958b671b72129434f8009028e0f640108449264255ea01dc9290fde15d401d851901ba31a47b288b68077245400b8929005200c4493879b2e56040c01d807126a9040e3f785750f364e9201dc92b002e00a4b95866f059e14bc01d823103ca24a43f78067006600c449387bd092e15d43cd8cb91b7253f4252800d00222b542e7814304ca0c3c17187cf1d8a2634485890511a2220442d8551009a10948a140dd802e00ec0f2891e81a70a04185403b92521fbc0148087002e019c0198031124e1ef42ba879b095e247401d85090a2e14645f580d32e5601c4234974d1b7226da038c90b19ee01c2069c5090fde5d0449c894b127a2d9c1898e9b126901c60ac8920807724744948031124e1ef42ba84af00e200ec0698f670c5d034e49485750fde17546318017059e00a479a852f00ce00cc36f874b12423f1c97f89c11422265c60c896480e3247449487ef0052021c00b8067006600c449387bd092e1f1c25785970aea1e6c038935b15da2fac16480a70cde14ac06982e30fc20c3c36b884d2ba25d8c628814a81a726344ea89d7045a1e9c36d860125d501c64948f67123a00c4493879b08d2247a01dc4970f363b42014c087125224c43f7879b125200c44938087091a00a4498891d0aea12bc06980dd296e00ec4dd8903191a11a201dc4af01ba52dc069879b125200c44938033010e12340148931092e01c401d8715208900ee00b82cd095e0374a5b803b125200c44938087126216ac18782ba80e312bc06e94b70076034c4948031124e00cc0338087091a00a4498891d295a125c03881490d3e013430283ff02cd037601d80d30f8e1e6c4948031124e1ef40198067002e021c0148931092e15d416785411f8e4bfcba68213058d00ee06987c7125200c4493803300ce005c043848d005224c448e84af2a96037401d82c7020627544e1831305c5040e2ba909116c226da06ec7bd092e15d425787c709ee2d840c540d38f8e24a401889270f7a00cc0338017010e12340148931123a125c2ba8beb0a12034c2a0892501ba3a942f09091045a159c4e940dd924a005c5f580d30a821424576866f0f3624a401889270f7a00cc0338087005224c448e84970d420374053810304a607c2081c98d13aa256c8f089d681bb5f540268605063e5a243f1810f03a9034e00b8beb0a122bb44948031124e00cc0338087005224c448e94ad095e150c523869f124a01c63de879b01a601c438a8a1081a71e6c38a899680e308b42b3894912ca20cc3ad404b84a62492014c4af0052552c04387c7002e079421c848d0062249c49485750f3643746d589308053005c0f28929095e00a40258db9296e040c3fc404b810e029c3e384390066019c01889270f7a125c49485750f360a4c485889711a224c4025854125fe065428584b480971ef42ba879b01a60a4a014c031124e125c49485750f3612bc01481bd296e12d404380330062249c4948893112e210448580b126aa24c2014c4af0062005c145804b010e1f1c0f284390462019c2cb8927125236e434f804d0c0a332c6e3807105a21b3400a850d074e00a4003801d27fd012e04387c7002e079421c823100ce00c44938929095e042c14587330e6200841b6804b1b721a7c0268605199601c431b8bc1073a0312025c10b0e661cc4010836d095e00c400b828b010e1f1c0f28439046200cc4938929037a01c46e1830500960c6a038c4af296e1ef424b85750f360c3c649404b81ba012c08280712ac106f600b89290a820b3c3da87270062249c24b89290aea1e6c25a8899150e0562085c70d010e))) (q (ReplayFast.packedGroup 6 0x946418ccb01f6296401e80072a8e2a74001859d085a4ddc368403d872e135c29a85768073006c1808fa1093a0bfc71e86130502004412280fb14b218fc57d8eef0079006e01c8fa10382006c73e8a9c80df25cc4ba84a712a5006e1ac80392b46299c0e08613000a006c0188f41153a1cc431f8afb007b5ddc026813d098d00e601c8e3d05fa184401e83a90da900f601c8437153900e61ac917b003600c449383470002298c51b95db0bf6182c01e86cb061601bc77789331bb61ef4001843d08da2bec2d980390ada15c40ea821e80df3bbc2918a6322f6576c01e86cb06160d6400d80311bb60dac5ad933709fd00e649389330f7a000c2fd891b00de558401c80a31592087c4b989790bca1abc039c5dd126d01be49389330f7a17ec8bd891b2b52014c03794ad126201cc4c0928f12fd01ce673891e80df0f84213403d8062249c77789330f7a0db41b5802100060ea48bd95db0c1617ec51b8a6306b2006c1a38001123603bc3f294ad08ce01bc18581b90d8600f42b680af2b52014c039853921421ebc0a0866f126210e467d89c119ce25fa057c56d1266123449387bd123600e4265821f1cf61ecc21c893105b235fc051898112f23b544ba40a38dee247a01ec92712661ef48bd81d51dca01cc10f95a90ae200f400a8457099a39ec3d78439126219bc67d95bf2a0a37544bf406f9dde0db41d48a6306b245ec00d800105e61b447a091a1007a075403995a880cb148c941401b80361e448bd95a3064a0ea412f401b846238f47d09047199a2eecad480ff0036296403281b905e64502032d3f50da24ddc8db401b8d964fd48db8447088a135a000c031046e0da400082c125723ea414a801b0ca203e400780d91f91006e1b4823700020b0414a801b1f5238f40328a590fcd007604980a1085e04fc12a80a280030da400d823700de000400e87e71bba334c777847503e20ca40d88020803b006c000917b00de0da41c78003046e0e2400e80e7020a486c5cb80f9061a07cc0ba8a750ca100761b482372072206406d80f9053607cc0ba8a7503890006037801d06d20e3c001801b046e03441c480af02de04040828819100a036c000410581ce0d12080c369046e486c0968b96815f361c30981c115a101be1b4838f046e090403780af0b3e361c47981c114b20364a4e8b971e820412057c01b046e01bc71e824106d20e3c001917b1906075453a8ccb2f7e08ec0858d2109ae14d405791d902ea376c39c406f86d2000c00d823700de320c080816b2aaa0e7c8d1416ba2f605acb319135073e51320b5c30d01da194466b85468203006c11b8c8322f609041b4838f00062e5c14a82c30476348426b839f1bba1f9c280968880df00741b4823702de01bc14d816b1b3241f406c8805000101be120801d06d20e3c00d8237025a498490d82c304760404690806e82035db408093f6825b04b46cc8411061905be0018369003608dc6a1860f02de580c935939b10a23772120c3690006006c3f38ddd04823bbc2c087352d1221446a1936083ab45ec29c833283a728fc0e9411d9266017c33f861b142219e44b240f381e604720e5c907115a15c46ca8777004615420b4c97312a624dc4ba80838a3a020a09ccd950f9a25f418b89be805736fc97d8308803b0da45bc833c8037037400e802b003a006c001823702720da43f38ddd03e25a2209cd7a728ed007600e83690fcd0076bd3801b04ca098400e800302d2072c0ba81d506d257cc161813883ab5e9c0ea81cb86ca072a0eac16900365e9c132826102ea0da411b81d5053509962568fa283ab5e9c00e83db046e0754363879709f63772130c01d0b7906fe4fb89ef13e227742f589cd275e155a00ec01d06d244da017cdc508c500761b4848900065e9c0b4801d0f22184c308832704c2017c1c0965b005e08dc7c281d4805f122411b95a901b6292469e859905ea0bec551829b0da2072c0ba401d80be09840b486ab2f4e006c11b8797095a0074889829d0f5a1d2200ed7a7003612b402f826102d21aac001802f07460e7413281bf05861eb49ea932f0836122400e979a84cb5e9c00d84ad005e098402f816906ce0e0499741bf82d25e9c11b81d52be606fc0ba426180065e9c173401b80360a641304243937225744f489e1139608944a0401b8486024401582430a560244bd3826504da33fc7d086112aaa21b41ec8ecd00360d9c062907c84db28cc0e082030481099653382651466070481c426594ce292411b8cff1f42092e30886c3000e0c2a121c2610486092a130d5ff0055092e1938acf19fe05a40018353178a5e9c11b8a751f421844aaa87db1db60cac55180512b520bd417d829b221e1b42121c327159e33fc001805f2f4e08dc12191a106f6118c3619050848757fc120416981ba000c0428169048312240154169858205a493040dd81ba24ca119ca0d137e281c4be823314150246349823d012108cea2f8962844f005c0018a09092e15bc95d894b1266017c50d8a111d4a517c6cf896681a7034c182402b80be00aa10dc7a11ef5084e30a8c82842308bc14b922f2225083637086050d9e1a6c366931d290502de8c680b70ba107fe32c945a81a3165406841fb9b0e23cc07e80d9000107c607e851a83db0d7c5ae81010291062e8bd858703150756182830d065603e20e5c23703ee) (q (ReplayFast.packedGroup 6 0x44fc4e240c3800607940158001005e03541938933046200c4493801b087224a406780c301bf15c400380a7047e000448d848d01b61c8c06f86db27be27d206fc7230ae2072c32988a111ca1264062873d07e9036e38e89b7138a271c49e851d036d033e651802e818b24d469d895e8187206c9358ca9014502ee24683ed13dd00ae34a8b6b005502be4e089b7137e271c3cc867d1ba500ae5c4802f0d2a2df401540a38a46126c70640398baa176423e8e36805700e44998695005e28fc000891b0f5e14cc246802b0062006c21c8a6901460222015c01b007200bc34a8ca30342058c301802f0f5e14cc00382231cda030c29897610b9209c407e802a8147001c11f802f147e000448d8039126607e4493884d0272242c4298ee50f55022649389730d5e25f44bc89370ae22a0a030c8a3093234ec47885ff129900e60038031124e017c053802f1b02025451f80011dca1a5448d8c5519461ebc0d18509007201840518499011225ccb70898512ea037c49b40a393ea27dc4f889bb139a1fd41bc86d90cfa1922044c02f147e0004722891a80c316847364039924e001c11f80011236282c4be8a0713de251c11485ff0f52015c10f93ad01a100be000891b1246005c4998003064e35a4aff84191cda1684017808519aa369c3ee829d061e00e44be978513dd00e600b8933064e017cbd389270002246c2b78b6f0ed2249c2b7849708de249c2b7849727c224dc1148f50805f248c00b89331cda168400195ff083235a4003805f064e5e9c49380bd047e0004012837b065600bc4988f331742091c01c803c80a327c44af8f3d0e0500f621d89ee8073125c2b784b511322ca454388b518c600f48dd9548805f238416c8e5500a21ec43d986930edd009679482d92415006e346872119ba29ec28f8ec3284a30543b68471032219aa007c0bd03d6198cb4c40078006001c06e800f01de0ea4aee87e8801f003c2b68488802b26e42b789be801f001c00780850911003e00780072f4e00544968ee30791005600d80072f4e003c6d1832700be249c000891b0c8200544bb897312f225f44c2825312ea0ec424487db1db65dcc012870d18f60bcc01c402592a619e495340158fb60c3c32087c705ce0474495891b0bfa005200dc0072f4e19840078da3064e017c05e800112365564b7084890fb60214187893104523bec4dd89bf12b2142c1508d50802b58f448f400f8002246c003805f064e12240078a671492005400d879714661ba404280db2f4e00bc249830b0d8248cc7aa892d0f8e04741a389310dae00943c38061138225fc4b2829f02b6053c2c14061923216ec48b4025a95a24ac41885fd1709006e524848901b6299c00d86c107520c2200dca49001e299c00a87e70fca0bf415b8a9c802b1e4c125400f801e299c52495a301b61222007c0072f4e070410187d8800f001c24e801b22f607ec3f44007815e3e8400380c5000e003c00d8031019e03f43f4400f815e001c05d8a58800f3e84057801b0002022471e8231000e1b0435f830903ba4684533800f07660edc00a8a610e16054c0718ab90e3e1d643aa84d302f61ec420384ba801f135c26880e3197d001e00d80af011238f4007802500c2135426b8eef0a66001a030c3b301da0052003c5350062001c71e80af0992167421882e508e60182012cfa1003602bc0448031124e003c71e82310c221c34000891b244214e40018eef126600943de87a901ce06e4364801507660b942688a71079615b4aae871b0e563aac4988439014625fc4c086711e39039e30883090da62b441cd84d0804b001c492400f803602bc0448e3d0462001c00780e301ca0c2401887df0d92039c1d783b7099a000caae8933124e1c341e4871b004a15c47128fa713a2282450686df300d039e00d80af011238f400382e51c3611cc29a80618e560faa007c01b015e0224007839b0d92456c26b400f803602bc0448e3d0c22001c36982f7001e14d41e48a590e620fac34484c901d203dc3f4400f803602bc0448031001e38f411880071c36134c08183af0ada334c9a78025aaba24cc493870d07921c6c3d987af0cde1aac169893108720184012890a80c31ef4b9e8138804b33dc46883df004a24344878cc1117600f480486df176a0eea01ec9c113e242c44e94025a6aa1d044e04007815e006c24d8fa101ce009401e8007011100f624d85231c3618441cd83992c1a05da012c0e709363e84057801b007a0054032802500c202265318c732bb5018624d80e7007a005403280af1c7a18441d98431046206d4b06922100420184aee8ac8804b009471e861108625ac201ec0e709363e84291801b037202242688d21007a03b63c98a630736577a044c01b0936148c07380f9065206e4009800101f603b43c98a632bbe294c73983a10b3a140c13b80890f6503ee00d849b0a46039c07c8fa1015e0be471e80c5818a296207cc1b9060a0c243c98a632bbe294c1d0862681cf126c7d08523015e006c35e80d90d821afc82c8c83208e576c18480e7002a29246e0907301f203ec17284d507aa0f8c2b98f9881f7148c24d8399000613fc2ac838881f3148c24d84d10732577427f40e7801e456c51240d988aa4fe2068c4992f8a139a057c01b0fcd00f671e8025061900e622a84470da1006e777801b060200e48bd82ff1c7a) (ReplayFast.packedGroup 6 0x5b844989719035225643fa896280cb006400380a70026001400d800112360194499811d064e027405789c312e606a44ac40af813a001400380a700260194499832700360474000891b126202bc50c95b3130102be48b89a703524c5204ec005125501960018019000e029c0098005003608fc000891b0f8e00c449380af00ca27045098a1512ca28440178679013902be00d80070002108c4df4065800e006c00294c3002619fc42687990062249c67c8d9480bb000cbd38927017a0064009801b000e08fc000891b126201744998439002e279c4f2895d005e278202ec9310032001c0538013000a0c9c515832712625e9c49380bd0032004c00d8007047e000448d8497032e017414487f50945017600980010036001c11f8327017a5e9c4938497000a1f1c08e89310032029ca61891b125a128c02e8953262a269c4bf405d8f4e08a462f89168033001c0538013000a006c11f80190a4614a429580bd2f4e49fc02e89332a262aa400b89e924561554bdd405daf4e001c190837a8033004c002801b000e006401883271e6a0c8493b87d71b46000c1bd8cd3179e34fc24d82d703a2019424a80d30425006600980050036000448d82db1266005c02e89e913ca25744f181e5003225da02ec00300b9019624d801b000208c45318bf10a060f541cc8d4e80bb126c002801b0002422c75582d70b8e01745318bf107a6140a02ed23321162d6c0fb8eab06b2079424d830d060a3e6403293a08027004c291933d000e34b402e801b000a004c0018d811266148c24d94c3047e00040f080af141a281c504897d0ce208c45b38561015215b467d40af800a004c6c080031a5a001c01889271266029c02e884d0a46126c057977d25fe24c4337815f1ba625d41188560815f00140098d81003634b44998523015e557405094d1027e08c45b38136815f004c6c089331a5a078400280070062249c02e884d1b2a2464488880b121a237c66080050026360400d80031a5a001c018892712660784053884d0a46530c11f8001123608c45b38709164e02bc051866f2d4a1aec72b81ab054e0424061830f06fe0d1c186880522fd030e16680072766035a02ecd2d0026148c99e8005000e004c6c089330002246c114884d047e078448f829f23a1004e009892280570c9c4994013af4e249c05e801b000e0014a61823f0002246c24b80171266000c02f8327010a029c93b80131432284c4c18a0b143e55243d382290ade023c45e88f9129a23945a6852f25fe13d42ab93268027005c4998003010a49dc003805f014e001400d80131412284450d828917623db44ea4013802e24cc001808524ee0c9c02f97a7124e006c0038005298608fc000891b1eda428c3ee830f06c21e9c4938497017a08a45708624800b001406180130056005ca5889328027000c06c805d0026001469697a7124e02f400d8007047e000448d80a72dee03bc1938919158a08a43d380fb13d2287c4b58497217d03ee3d3891904525bdc05e80bf092e065c32584a30ade023c037860112d103be32789331552005c12189e481b30014061405d800a0174061c1a701b901766f28013000a000416c832701b900be23f8c992bad004e0018013005e24cc06186fd1d11004e009801100ba030ea7e852f074a0014bd380bd0036001c11f80011236017c79a893101863d4c103801b00be24c400380a72f4e249c11f8001123624b4037c67900de125c05fc0bf13c101be33c80bd032e02fc2b780d900de129c11490c113ad036605e88b311cd030e02f8931000e029ca7e83a52f4e02f400d823f0002246c4ac896912ce3e344a989630c021e9c11488ab11c61ebc7a98edb0cde1b5c46c40138a5e0e9400297a7017a185c00d8007047e000448d805d00be0c9c5a58da3002624c43c884930f2a28cc31e8637246e049c337869f01a600341878ad5053a0364061896912ce254c30087a7171d0366003823f0002246c2518f10818724c400380a7017a006c11f800112360814496815b0ac6060c3c5883f0bde2f9c81e40bf93ca539c4ae89b909d6272a02ec933005f005c015c0051245004e29783a5000a49b4009860700ba3d4ca48401396960c9cbd38a71020e0ca42cc87de800b126c291802b000a0edc05f8e1b005e000c0098c550899004e26a801301b2070a017c5230056126c1db84d51c361294910402b893649b424d802b2ac2148c26a8a6315362df2015c5230936006c564850308e22c041f4401b8056030c00d86d701de00bc3438001194609c41db8b7d01f3180c13591070df605ca077c0ef00361b5c003884d0fb624ca077c007003603bc42689330dae00bc5a18a6481ef1b644b440ef80361b5c061802b005e180c651868704e218e41df83b7090607640a693a114ca09ac0828d208037006c343802f1946180c061802b09d2126c2d881c70819039e4a389d113de015c95b80ba8037006c07340ed9dce3b8200dce330035039e00180c3005600bc003823f0002246c05380e72bfe00c46518ba103b603a64938ba1048e038c611803c81cf00c4aff802b005e328c5d08007014e000c061823f0002246c493824701ce52c4499955d01c6374c01e40e381c62612073c9272dc2038c073803c81c7287c4fb835101c5039e11487f52a925c644ac89bb0f524a7a071ca15093217fc5c840cf92b2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0538327000600acbd389270086185c002801b1432127c113898080b300acbd38047002e24cc02f8931064e001433080bd000e006c0218d35000252b411f891b0ce2296c48c40478056248a014c02b2f4e249c05e80430c2e0dd400d8001000a52b4003823f1236011c001805913ca27744f0895d078a272c33a806f12662aa410580292d362502037c00700be0c9c05395ec80b3000c00280070036010c30b8375002e24cc08e805f064e029c11995b70a16128449640478086006c1f78b9d000a00acbd386610c2e000448d80032a96016402389e114124dc44b1801718f22c9449983270bc9011e01597a7124e010c30b8007047e168c037805f008e24cc9c3884d03962282037c02b2f4e249c021893127b2248a02cd7a7124e0014330800713ba27bc2f580508057010c30b8375000a001c11f80010056016402f8933109a000c246806f13de01f44af8675089600c44938bd512f23e9c0e589cd015622d44a1851d120501f60378059000a01f45ea89cc80fb01bc00280590296250c353800313de00ac1f7851d00f901be00180070086185c02c805f126621343cc802b003634d41ba806f011219cc1e686a7000a017c499848d00360004a568007047e246c018892704a21ebc24c81390a12241413c8c1c81130164037814b000a017c4998003091a001c0218617109a1e641ba801b047e0004018892717aa094424c813913a236bc09a406f80b2000c021802b06ea01bc002805f126612340038617109a006c11f80010062249c5ea8499173227447a381cb0156228409a406f800a016402f89330006123400380430c2e2134015801b1a6a0004a56823f12360fbc33983cd0062249c03780891142233c9c3937110e102263398ce280df282c55b81cb119d01660018005124a010c0158617000e01bc01889310ce2022449380a7003634d40008005047e126402c89330f32123404c8231030a3d2c56e884107be04d429c858f0ac102663cc867106ea54bc09c40598086185c0038031124e126401589310ce20224053801b1a6a000400294ad047e246c16d83270132282c4be8785045223c445e88f7257a237442e81e3079e535c02c84c303590266021806f126202240158007003634d40538a4b012b35fc49040899262010c30b80072a260c9c98a87a10002246c114806f0062249c053802b003634d4002823f0db219c44fa94bd1afe275a037c007014e00ac00d80431a6a185c1ba8001000a52b411f891b0cfe01bca898031064e249cadb9315093208a43d08c5f01ee25aa037c007014e24c401580430002246c4d389168057010c002801b000e08fc50c806f014e286c36c8003093e28240de808912ce54c4a2f88e51302072c0154089800a006c4f981bd0932000c0218007143201bc50d86d91afe275433e801b1412001424f8a1b000e029c4f9800113aa308c47388a3108e04d2037c00300362824023c05f1266001400d89f30086185c003823f000200c4493873f0ae20432021c01b125a01bc0018031124e0014003823f0086017c5ea8933091a011c4f8884d140e274c0e5807391424e1a023c04300be24cc0028375000612340378bd50062249c00d8001295a001c11f891b0d320c642848539001601f424c82351142241c02382b503f20224663807312f9022672485711fd208a44be4047863214e434c87b114f6001400187fd17aa001c000830705b25a243f18231008e07c46e180c10c12050c1928e6880fb017c499800506ea000c2468a7b0062006c003823f0002246c4fa89ef1f4e240c30088b7116a23444838a7312f20944183895f0e1a1c94632404380de000c018892706ea001400d8007047e000405380951266123404e804313ea27bc4fb86db0396233c472819517ba01f44e6404386ea00c4493800300de0254499809d000a123400380a7003608fc000891b0086304c03e800b2e1a24c424c8375295a15ac33b83cd251a02241148e8d257a282a03ec6a1000a006c29a84d91bd60ef4782819d1c39010e018892709320dd4001806f012a24cc04e8005091a006c00380011236108c2b8820b12623b5404c804301be0024022c5350d3e01f2021c2050cf2000448d82a50062249c0378095126615c41ba8003013a006c003804505de1e7408d804313ad0266002801b12b624d434f8098813b00142468007014e006c11f80011236530c50989f1109a281c7128a150396292c3a288cf13a62524aeb853525fe259204ac0030062249c1ba80050036001c000891b064e29e41a38c551262284c4f8897f2b7e126414f809f12ca35fc42389d30ea62522037c01b125a025404e892b002e24cc19380010062000c003801b1262029c4938375047e246c62e891700de1a7c7a995e4813b025400d892d0006001400380011236279c4f189e9013a0c9c53c8977068e3174114829f013e257204ec0050062000c74189e113ba001c4f38661017a249c11f8001123624cc554802f2bf22a0c4ae90691281025600d892d000a00c43308003124e001c000891b00be24cc554848d002e278c4ee94e713c20c64105850912822d142a0895d078a272c33d872e80cb1cfc4f9405d942601144a64047808e045c27840059a5a001200cc05f01b9004e79a816c800b004c002801b000e000448d80a700320174032843903c20c9c04a8289023a) (ReplayFast.packedGroup 6 0x1e615c8b490f663dcc32b821109e61732037c205276a32941a3830f243630948a98268804324b4010805f126601e402ec0170006000448e80bd13722784b4c895d006e36dc5ca890b104e217c415891b178a25043278c2c8043017c4998017001a000c000891d004202f44dc89e12d32257401b89e51396278c6db8b951216209c429885f1bee20ac4bb891b22320ae4108894100a6020a010c05f126600340018001123a148c0108ac700ba270c5048967129604fc15881bd11122eb448d405d9692008426d82b9005a246a010c02100be24cc26d8003000259ccaae805d12fa26040188927005a093c48d8b4912160b0c78d88271af2014c0b4405d9692000448e805f1266247c01087bf09b6017448d82d900de15b4016802902190176000891d00be24cc1268825123e5574010927f00060b0c78d8d7900a60174044807d12ce252c04189d4811325944a4808313a501f6137805f12660004b39891d26a2406456d8c4680bb28244b19019140d008602f893309b6000c00087d5169200b448d82b91e3635e4090828f06ae0084957884d2986247c3f9843f13a1013629383aa805b09bc02689250053000c018800126b6126c291801b0052360402e80a9071200b405183b901ca133c2ce8d4f088e39045dd8611269100b629186a1005a059a02ecd81182615ca026c007124a248402e80a70a46000c0188927009a2fac3d98b7d05ae0b4c33781ff12d2258c4b5893306720d72026c04d1b02245a037c5230936134c8d183c70151013602e80030062249c21c891f125224cc000891d0f8a15c449980a70f4e000448e804d00fa0824037407d800224741a489330a4609bca898cb91826353c99497931af101be000891d017224346608c23126101364b496f712d611f4026405d8a461ebc3538916809b1b6c2144043800205e2009c7a71129001e00180070b42004c246815b0f4e000448e822d0a462b249e98b7d15d6014c1e5866f050a010c43080a71f1d010e0ad817d0f4e000448e822d06322baca61927f0be9004e00385a102fa000c13797d500521232003c17d000609bc000891d000e004c00d802913de26ec4fb87f51d360b1c1878f088053000424d852300521814026802d24d6386c26a863d025212a436280268053148c678801b8006000457d871b03764aac10687e70936148c5ad81f503de15dc7c58e1b1b81004e003815b02fa0004018800304de3a9c755935b1266250c4e68fa70e4a0aa4009871b0fce0d1c9128fd8802727bc29389f71e1e22dc0758186800f05f4001826f0002001c499805f014e004c53c84fd068e54f47f68eab294a0f42009c17d00be5bdc053815b0f4e09bc000891d16fa1aac0ff80132f1e5b1c50f401380be05f45be86ab03fe148c57580a700061e9c000891d045a09bc009801b138a5e344eb9111094d006e02f817d16fa1aac0ff852315d6000448e822d2c5e027a009c26f141645a404f400782fa000c1378001123a004c4f78007128e3aac05592c90bbe25f2003c52300061bfc3e3815b02fa000448e8031124e1f143d3826f00ee02a42b6800706ea20ac18980cb10ba0c64483884d01261f4a003c003055201dc29186ff141609bc4df8007014e0c640b6401382b61e9c000891d124a004c03b82a906aa006c33d80288027148c0be826f008601746788013123d01760218031124e185c18c893100b2233c47295d7298e3aac4e2405992621fbc000891d0f8a09340e593290db60172021c001123a00c449387c510560c4c3f9885d1d36072c49883191099006e291815b0f4e000448e807705520d5400d89c517d6260c6a7824d1af221746c640298a46000448e822d136e2fac6a789751af20934207401b84de02a42918007014e0c641a7891e800f056c3d387fa800b1c3c11c40018002246c003801b000a52b403e802900de010c499801700b202244ee89f313ea257c5ea815b0e4a0a84919870d0ff502260148917003624b403e800112360a8402c804312661e7400b806f0452006c00294ad000e08fc0ad80892f4e198449389e729ce22f4648885d139638fc605408980de016403e804312661e740148001123608a400d8005295a001c11f8bd51d56022449f80310b11022603780591d562f54000891b02b601f41508089000a000c0218933091a1e740148229003652b400385130b7214b427089d7220200c43ae408980de01640218933002e00a40018001123601f411480050036001c4f78a09141627844b1860117aa3aac4e89195128d01660018058808735a40374029800600a448f805b008502164dd81fd138a270c4e3893d136e12648fe407d8006016402f8933002e006c0008005295a001c48d806f00b607944c1898112ee254c3008bd51d5619343c6833e80df00a448f40598052010c48f404783363e5a021c0050036001c1ac968c80530dd401480030086011c21c83272dc1011e021802906ea000c01889270036000400294ad1236017c49980170fe65a643ea89ef12fa2f5424c8251015627444b1857b128d010e0148375000600c4493801b00020014a568007123608a4021805f028e24cc00b87f30f3a5a644f78a0b17aa12644e89101079a324445089631a2a211cb674043805200ae0018efb126100a60158029008e005c4998003010a010c74380588087001c02380171266)) (q (ReplayFast.packedGroup 6 0x35c0698125039d03be06f89330bb600c44938571000612340078001123a24b40778bad1236067c0a28ed5005903be28485db0ae203ac4dd89cd1efe27dc1b9895e81d7176c2b88003091a003c24c80eb13b224fc4db895b1c1e00e47e7806e81d7176c2b88ed51261037e49985db0062249c2b88003091a000448e87bf001e0b34ab182510f66142406f4029801e148c5d6802881bf0074ba6890b121e228c45d80391206286c4ec84992699018e1678af9059e003c0318cc31f8e367c9eb4063817a000448e8031124e1f1400785db0006037402f893118e20b9c7bc86612a9615b401f80a300c616842328dcf0aba3bcca568e9e81471fd468995fc80c703747bc856d000631c401882e7001e017c49889270bb624b40df8ed5124100fe4f289b91d0657e2008c68b0ade318c75285fd13a5003e008800f00be028c053400f801e004401f81a70d0e180c0cc8f3f00c6157cb0240638c06069c343819924d500fe008805f1262003c638803f001e004402f85db00063cfcba080a300622dc45d0806316b20dec48d8e2b068e0c3c0528cf508b6037c075893f12b64c9c23d40eb8062249c33289491762253206fc94115b2272a052c3e70fea0df2046c08d11d200e2051d6c1001d02365d083f5264e11f43a895170db25f4a01fc00f01aa3cfc24d852316922eb401f80a2801f003c4924011801e176c0018001123a24cc00b8011011a27344ee89bb091a035406f87f30626250c4fb851d06f222d445f89071016047c77889f10d3a257a046c011000603bc34a800d011a0ae488c8b4900c5023600880ef0d2a00343438d4b087224cc00b85db0006000401889270ae202341bb893113c61b7c052408d9266176c01889270ae203bc34386950cde352c21c8011000224743df80f701d6271cb60825b011903de01880ef0d2a38ac5a480ca81df24cc00b85db00022474b9580f701de0b345c180bd13722504b08971f0062505c49340f7ae560ae45c1806281df5cac715803116fa032a075ce2b019624cc2ed8571123610e4000891d0f7e0c4c02a87710eee008c07592d3126a494c59740eb8002247443c887710be22b46148f0b0aa1015649985db0ae238ac48d84390006000448e8cbb016a01545ca40cb9266005c0018001123a584481740119e7e24cc00b800f19462772007c5db0006000448e84db01d602f40188927002224cc5548017001e26e44f4955906260624485890f1222217c45d880b216e272cbd889ab01963f2a008c011101a176a008c4db01d6000c07b94b700be00040188661017a176c23280ef0d0e180cb5987af0a862b34359891b00221ea45b896bd0afa2f642b683cb1186440a077c05f126203fc34980ef0062176c26d80eb000603dca5b866108ca00047b9904481df00c449385db0d26136c075800301ee52dc02f8001123a11942de8f73014e246c077891481ff136c075800301ee52dc0188927017a176c232854323625ef42b7917d007103de02f89312f6200c449380eb09b6176c00180011e5203dc1f395590fea5c642b780c30aae271444c8a87221103de26d8f2900be24c4bd88031124e03ac2ed80f7138226dc9ec89b881ef136c7948da700be24c4bd880eb0062249c2ed80f7014e248c07ec92101f715bc23e8a4f0c862592075c03101d503de0008003018503ae06a80eb0f52246c15c920b01aa136c677917b01960b7a06aceb1147e0352075c5db01d6144c2888ca3127d03be24c8d3b22f222844e289c711b60392075c27301d5037e02f8c1501be1fcc49940eb96e2136c075822f0c1a33bc3018c8281d7249c2ed912311522194000891d123638ac614891e81cb12643e285ff2382008c5b640df80be24cc15c84be81b32f546a58020803f1a3400f40d7845e37fc098911281a72bdc12e826281970b0466a40c3ad8205c2060c001123a00c449387c50006022c4f78a0912c627444be894709321e941e685151a2e281c0578a0d091a14541e687a50062249c24c8001123a13948fe88a1141609341738932815f00c449384990006000448e805f126612341269768811724b4018800300022474045895f12f227344a187250622147408480af13ee1fd4a85820506e63bc42b6887b100e1f62057c0310006000448e805f12663e9c24687f31fa1022e000891d0062249c3e280030b461e94057808b0a220f340608931126e017c72c8932818300c44939387114a2a4444583cd0a221e9424c8001123a1f1408480c11266017cb7b896b130a345c30d83f705ce3bac0538c86818314443f989ac8117168c000891d0f8a27644ba893f00be0c4428981091266022c2b887f3191d02be01889270b46000448e87c50fea02bc49983130ae23b5449f808b0a260d32057c73b2dee00c449389210fea1cec2d184990a224e1c23e8ed5114a05442b68cc102121f6436b8e4e8157025c498408389b624b40168083123502660108003053a1ae40d28bc50d561b8a04bc083006224b401096f7000600045e280ef0c9e2b6c053809d0dae025c46c8cd101310276001800122e1020e0108082813301f448f80890062249c4968003178a02644a98975126e25dc2b78224813302f401889270002247411583111aa658fa044c0210006000448e83e72dc208ac7a486b90b521474316808396922df422186aa80fb003400191190042) (q (ReplayFast.packedGroup 6 0x29c0078003005e00c4493808500ca0b342ed8d7316d61ecc33785090a864f1436b807d08ca01bc4ea866d143501f6053823f0bb6000c4e689f113ea27dc25e80799d5a308a037d4c308ca126466d83cd1241019600982cd005e00a400785db000635cc1288b6b0062249ca6180a708720f9c2d4866f010a0a243fa89f7098212648d34055802600a4007805504a2010c21c40558052003c02a804312650156007802f1236176c000891d002e007402a802d13b90156000891d0bb6003c48d801d0052004c017800b2e1a2134001819f091a530ca56823f0a220f3402a825114a101563e3822d019a028460e849908b900764e1894b019a27ca009c02f0052003c2ed800300022474009893300aa0084018801d123608b4037807900ca270a03cc0030bb6003c014802f002624cc02a8021003a000448e891b045a01bca568031124e15c406f848d047e00b43ae80ef026a22bc450855100463fe2037c7f30faa27143008412803b00a4009893300aa5a04426800f005e49fc2ed8031124e15c411f800300422eb4284801d01be0ae406b80d3024a3094187838d0fa50156007892d002624cc0188927001e000400b8029005e5bdc03580551262004c49985db0ae200bc0078029000601bc03e8085139a257c1b9894280df004c49985db0ae210e401784db08ca03ac76a80638a2624fa02ac9330bb600c449385710872000c000891d123600b426d8465033e3b540a24013805e00a411f800f0bb6000448e805f00625bdc02a891b1c5608b402184db125a00b405e80130caa27144ac90c1138d004e000891d045a017c053834900c6056c30f801311c6275c2538a1e80c75d04018892700be257449a895b0cca25aa02ac055045e0ae4017800f00be3dcc3559435098a1e5a02ac05f005e003c0018bad00f2150a017c0630d3e291c7b98e2b005e017c0188bd5019500be0368063023200a4007802f08d6010a017ce2b123608fc2ed80030002247449984390062249c65d80b500aa00bc4e2406d801e24b2031c00f125a003c018892700c612bc00b893300be01b415c822f106e084477b922f00f20802036ca470062249c0318497095e02f4014823f12361e9c00794c300022474116878f10ca22ac46080171266017c08e978d2e623f9cb9640638a8a018c036806f0a6a2eb2037c2b90052003c2ed800313ce26e44a089e312ba03fc02f80a713d2556436c8d5919a201ba036c83700c71514014823f001e000c0008063059a06145b39087128214243308e831889018e48b806d017a2f54011891b001e00a4a6180a701b2018c632867929a1036648d87a7005208fc0078001123a233c46b88db10ca5e34b98977b2e5901b648d815b0f4e000448e822d005208fc007806d069247bcb0889c517aa19fc0539615243a049c467886911b6470455e854f05ba5782036ce2b0002247448d822d0a8a00a400785db0b06217443089071522018c49980cb01ee15c406c81890b89018ea6187c700be029c08e8c648053003c2ed8001123a018c01480bd006e249c3e28101123608b4083805f00da040c085810d13ca26e44a089e92c221a2c3d383c113ba14ac5b3895d2b9a5cda086c10b001e00a401b806d00c6040408381031236000448e89270f8a02f42ed8497021a142428c8b671296252493e89350f4e17f474b410d801e00a401b8927092e042c03680630202041c08187c70002247448d822d0f8a02f42ed8003148e047408682890f4e045c4e08959024e17f40ad8c7b068e39fa08bc7a700be000448e87f5022d043601b81070f8e047405e8927092e017c000891d123608b43e285db021a16849be8c3b068e24b43d381270252048408b41298f4e252420a8934824f1e9c4e0841512b104861a58916821b176c2b78001123a04344e189671436252cb0d865d18d1043624b85db0ade000448e891b045a1f143d3810d116e1764a7d811f89ba2702085c06d00c604045238e2a80db01b4031800b0052003c01b8101020e5c34063406d801e00a401b89270216125c2ed856f00c65d040808001123a246c11687c500da270c34189c080db000c0078063005200dc000891d124e1f14080891b045a046c036810a8237249c4a587a70c4901b648d8001123a176c001806c822f1a8c7c9896a821b217c47885fd2e59042e0148922820f24cc06580172e3d040608082b90052018c00181058f662b6c2a141018572003c014803700c603fc0808103106e00dc14582588207000434f84348203018c014800f006e0ae407f805f210e01e207fc0bd0006000448e89331552005cb4c89b906262e54488880b01be421c63586a51355037e05e8003002e5a64000891d13722e5448788bb0bb6250408494b7091a1762014c0290a6a2eb4007802900c6061400480df008a25c407bc5db0006000448e89330f7e1234018892717aa15c421c8145058e126407788af12161544011974c81df246c2ed8001123a217c45186b1018a34ec415893c81bf00a424d80ef01be00a40778185001e5efa077c5350d3e289a06fc063005214d406f91871afa0f5435b854a81bf00a429a849b1c82062c0018e3d177625c406f80310711037e0009367228100a64b88063001e000c000802901be10e4128801b05725a04bdf80d70256073a06fc02900c6003c00080df01de006c15c96812f7e) (ReplayFast.packedGroup 6 0x7c2b7802b08ca00e401f92bb004224d201fc9c30a1e27042fe83348073007c00b89330002247405e80370cc2000ca5b800d0d72249c2ed856f0056003c0f387c5045624b417387a514f20d1c01c893d138a18040474039845602f43a68d1d1fd221da00fc00d0d7226e44ee801f128100a60098923002600fc02582c30072003c498800d0bb6000c0008031124e030c6d38f29014e00a407e8c3c8073003c49880032a9619042ed800107ce00e43fa87b11e5200c449380c3177e39bc00a8f1122962712025c03f0026003c00685db000600042a187c10096137c06180a52c69012e0018543001e00342ed8001123a00c449380c30ade079c26f80a70052113c07d8c3c807f446c0098003296e000448e801b045602f400688370d723dea015c22b13760c446a8401b801a2462009c00d00264f3c00d802b12ea176c006800f130a11f44bc851100061794b70897300621abc0a88109108e24da015c01b002600ac9e7800f001a176c0018001123a08ac01f843903c20f9c42380312cb2249c00e87c500aa1fd4b8c89bb0a1e07f40eb85fd079a012a02ac001123a1f14007800d000627dc26094c50d4620443d2804b8932307201fc00f1262004c4238001123a006c00993cf0bb6007401889272cb200fc492892109321e943e2847d270e0544453811f0bfa2f8201fc01305821ec433796590f6600c49e7800f0bb6000c2d084651d42373c9db807c80574f3c51f800b005500e60018cd52bf9006e00993cf0036002c496802b8582003c00686950c56074a00dca3f1259004e758891f001a246448b801b001a1ae4004801300022474018892701821f1424c8045003e00864a5827d1a2e252200fc5db0002247418881090a26191a00dc0090026003c00685db000224744bc89431376257c4fb83110036030443c804510a637dc4f8401399463ac40098687000600046e585db003a19bc007800d0006000401081230ada00a4232801e805325e44e689bb12be27d44fb8de713e1007600e80a11285008600780a70002247401889270f8a00340018933126210e4a898214803b14440314013801a105c382800f000216f43d7850900260a346f88735101e4df400e857f0ada007e48f801f001e00aa00fc00f014e176c001808d1261007630185251df1006e3fa8ef08027003c0538031124e00342ed8003000224744998931087259cc246857101b6023401c8617116a22fc02c824d10163bc44a9400f801e1a3400e8bd516fa006c007868d003a2df477380130efe1ebc284803100be24cc00685db0006000448e891b0eae1ea4126894316ae26ea00ec013001e1a343d7803100be24cc00b801d1236041c3d4965c8027003c60a829d00be24cc2ed8031124e15c400b800d0006000448e801312ee5a647c3401d801e305402f89330bb600c449385710586352c06f4013801e1a345ea8b7d0026006e8e1801e8027017c4998003001e1a345be848d1dce2f543d785090b7a176c01889270ae200340009673123a1efc48d80ed25ea07e40c68bc9109a1f4c485891100c2202c4a192d31375003e007805f126600342ed800300022474018892717aa004c28485230a72006c8e1891b295a067c00e802d09320f340578756803700342ed808b123d004e02f89330bb600c44938571001e2f5400680012ce624743df83190f5e1ecc9c986a7053a008400994ad003621343e9890b10be1bcc24c962c802700342ed891f1d62022a007c05f1266005c00680030002247405e8977006e2aa4b4c89b9172a08ac4858853001e2504156801306323bf2009c05f1266005c4dc8003001a25dcb4c80371552000448e80bd172a242c429800f01be041c29591c30041003e000891d00be24cc12688a1006e005c007852f0a8219847419624801f017c49980170002247418c8fcd2e46278a006c5db0006000448e800f00260b3c014805f198624cc00680172d3202f401b8aa913ca272c4dc8b95124e242c451938713ba16fc01040298026003c0148d9f059e3f1c9eb40298052029c0098931001e176c001800d006e249c01f856f13ca272ca73867718e2272caa5866113ba3a0c765403f802609d40068029001e00043378055007e24cc00b806a807f2484009806d18e200340078037000624c401f866f00ca176c025892680cb00a405380131262003c2ed80032ab21fd4144954918e226ec0fe815880ab19bc007800d006e249c00989310052176c00186a1005e248402a95590fea0a2463885171a250156490800f001a00dc4938013126200a42ed8003125a31c401f825313ea1bac4f8402f817a029c4999513002e374c4e5400d8026000c1bb88470019004e00785db000224740178013059a015403780650062249c0428d81170624cc21c809b0cde247c2b8838d0171021601889270bb606bc001800f005200bc03780650062176cba08085014e02d4aac89e5139615544f3894113c627a49a986730db2192205ac5db002600a403780650062249c007802f2e82530c5b5866f092e2dd2042c927138626dc4dc8655002a27144e089c70db22232037c2510025019600982cd005e002c35090d102a90156032805500260b340178029047e003c2ed80030062249c128808500de24cc246857101be1594a8981cb116a2394a6381090bb2144c050c51d139901be014801304a2)))) (q (q (ReplayFast.packedGroup 6 0x10a00ac015005e00840158641006e004c35081a72efa041a00ac02f004200ac3208037124e0054006800100264bd448d800f0bb6000c48e96f700ba24cc173809d014e1b5c49887c50f4e190405e80bf092e128c74587f511b20c445858fe911c900be0158641002a004c007800d005e195c355840305b100be8518003001a0004009891d004200ac3208037124e246c00a87a70c3900ae496800f005614bc49884df007200540078ba12d8200ba020c9330053005c01489b8805f00c44938021002a003c00685db0006000468d802e805700e40108015001a000400992f5001e176c00182d900565564b60920b014a3782015c00d0072004c48c8021017a000448d800f0bb6000c48e802b06920c44a75874d252a21e2015c00d0072004c48c8021002a246c00789b9138e26dc49e89591e2e2704018802b124d00e600689190002176c006801325ea005401096531dca5d043164021923e005426d801312360084320802c804324b42d3801b002a0034000801325ea246c007891d06220a7c01c8021008224b45d089650492176c3fa8015001e215466096c1014e25a436c83f48083176c01087f50026246c000891d1b0224cc3df8031124e15c437b4039801e24b449880131236000448e83110692005400785db0fea3b1c43c88531bee04bcb6080a6802b0034000801325ea246c00785db123a00547b680391946247c1a494af12621fd402089811212259a020c00f001a004c7b680391262246c651891f295e000448e83490062249c97a8003007e24cc020916512a60c3c04f8f0913050106009891b1eda247c2ed800f12621fd40009705123900fe009891b0bb61fd40068001123a1f1400780030ae21bdc97240398002247401889270f8a14ac009891b001a00e44b989b90caa005c49987af1e7e11ac04e866f1386270436b87a70bfa2e4201ccf6d002a004c48d8f3f08d600d43d3892c806b00c4493800d0026246ca578001123a1f1400785db26961fd4496970512a65dcc1c58f928053004c48d8001123a0d243e2800f001a176c00b857113d225dc155895c802b14ac009800d017a00546c086a90092557200ac52b0f5e02f41f080310026246c007800d00022474349869f2aba075c1a48b49006a0b645ad818f0e661b1478487e717ca4164914401380520054257803f006e005c4998013001e0034001800108d62b6c68d4029808200fc009800d005202640108097123d00a60098029002a005c4998013034e0b04257803f006e003c0068003000200e2020c0150bb612bc01f8037124e15bc24b80171266004c007800d00060a247a485a9013a146436b804107ce022444681a70bd9010600a800f001a000cb7084af007e00dc49385db00263d242d49569113a2d5444c8a8715b6000448e822b0a565bec23586b91dfa033c4e3403f8026005425780910b36003c0068003007e01044b9863508b90106000891d001a0054009859b047a12bc04886b90bb65d0405e9012807f004c2cd823d002a12bc048800f0062249c498802b8bb615bc25786872e820034015897312ea254c6b589368057176c00686b9095e5d0405e801f8002404c48e4015802604ec496800f1262007c00a8641001a19dc01f8977005626e201fc01307de00340148031124e003c2ed85231b023ce4499809b009e55746e9402b8bb6004c00a83ef001a007c014894102125d0423e80310582003c00180012cb2278c0158039813a04142d7402b8bb6000c4998aa90dbe26a2014c2c1107100860078930803f00541f786410026003404c800f0bb60224055891e802b005400f93cf1241007e006801f0c820084aae8001126659cc48e87bf001e10e42ed80030062249c2b8824f1222202c014802b1e8a47fc7ea402b8026000c20b858d08122d02014c013001e00344db89d90132025a010c00f0026148c00680031e72069400481df0105007e3208013001a360400f80f50105007e0098d810a46190400787af0d56004c6c08523001a3ac435c8748802b004c007800d000627a4aac89cb0a565bec3d7869f15b6029ca644013801e00340018001123a004c00d822b005200dc49386610f8a0054498801f004227744f28e830f4a00ac4e592791b3e36f2015c9e50f4a000448e8037124e1f1405e85db00060f3433b8ed50a224afc60e8aa913ce0b9c3454021805224b44928013005200dc49385db003e003c00a893104a641ac490401f801e005449882c3002600a401b8661124e000448e801b045602f42ed800308725564afe87f50ade26ec28787b120d6142c33789b701460f3417392bf2a910056000891d002600a401b89270f8a198400d822b001e176c0018015087255642d482890ade007c04787a51d76143a00fc003002a00a400784390512004c30085fd003e0b04b2c8837020a284a00fc003001e10e414485fd0c0200dc006809d124e176c00081e72a920104b8c4015802600a400d801f2cb2000448e8013005200dc49387c50cc2006c11585db000600844e1893d1372005428789c10bfa023a010c013000652dc01480370cc2249c00d80bd00022474010894313ba17ac156802a8043004c2ed84651246004c00d8029003e000448e8037124e1f14330822b0bb6000c2b792bb129609f441b8624803f000ca5b8001123a00dc49387c50cc202f400685db0d72) (q (ReplayFast.packedGroup 6 0xa400880150f0200849ad8f3505da0dec48d830f0f4e046c4c082a31aa1008600b8933001a017c00184af00120fbca5682bd06be2c545bd82ed020a07b40a486ab0326083a00ac0110012249c2b7800d002a0084bea935b0b4200944bc897f11f62602012c00d0012145c000891d0456009440e855c804b002428b89270ade12bc05e849700523a7a010c0090a2e249c2b7800d002e24cc25780bd092e00a400082ed298624ea00ac011124e15bc00680171266017c00184af017a125c00483ef005200043558b150f5e0a4448d92f50a86086408d935b1d16530c04740118012005c499800d00be12bc05e8927092e0fbc01480011bd2031cb7b80a705da246c97a85ef00220054150895f12ce341c4b44015895e02f424b80171266017c00092f50052246c2f780090a2e169405e8b348023005c49984af001a37a406380bd124e125c02f800105da4bd4014891b0bde15bc79a84e31e26192a004c9210012246c00682bd0f621914349852b04cd0026012800d0006002401086a90d261a9401a8011294a2fac9eb89330a12005c24680148023002401a8e6f004a008435286930d52003400180bd0052000448e803900561bbca5b8011004e00bc4bc89372ee62db2017c003296e02f47378027002a000448e822d0062249c01f8947005e250a01fc26f295a00fc020402780022474116800d0b425f54013404193de17ac5d5403f84de4c1c02b953f11524dc486540118012257c24789350022257201cc26f00ce15045754035801a3cd429587b30012009401086a5001a4d6c0538693298614ac5f586a90cde000448e822d000600c449380bd00520a74496802b06f60c3c49184970bde2b84094402b800200ac4994021839a2bcc010402b802e10840644021801a2bb4000891d045a000c05e8e6f004200ac49985a10f625f541698026805700ac737800d15da000448e822d04de000c01880bd005252dc010893300be1ec414e82d3006a0dec18783852d521f9c01b89dd13c625044f38e9918a500de137938f006e1ea461f8949196624d201bc5e713e100d600680031cde2bb401089330f620b4ca5b802b0b7a3a4400a856d14fa00bc4a18bab12bd00bea9f8914805739bc0068aed000602f40148001123a25e42f2897712fa0a44285893716da17ec22085372ee50096006800915121a7c2358aed004a2462013c05f0006003401485a10982123c24580b72182127a012c00d0f620a7458a800115da4bd400194b70c590086a5b8001123a005c24689dd128225dc2a68c4a8037003415e829501e6327a00ac0370cc202f40148001123a27744a0868b16d9002600489210a6a00345ea8001123a000c3228eab17d61ecc48d90db1602328c3d7829d0cde00544f7897913ee250c4af89f113e6056c8cf87a31266385475389f4802b14d400690db122e14d4006864512362f547558beb00024bd45808ca30f660a749ad892d0f4e530c053849b0f5e19bc632815b11ae219414280530a960f541fe8e1b09aa497c013821280130054004800313a100266518535001a2f5426d80290f660af416982c905aa246c00480450f5e19bc0188927000612645068a0912c6281c3c29371128e065c3d18ea704f624ca00ac00d002a248429a8644802b003475585cb09b6003404a89210a6a00540188ea70f66328c14e801b068e29e200dc9271236000448e822d04ae245200ac535001a2f54004891b0f52000448e822d0b96136c014893319460114018892717d612642b885692aba1fbc6b7890b114623c469d875b0bfa252a009cea70221004602b87a901010036006891e801f00b44f9400d8026246c00d829f0002247418880750bb6003c000891d002624c43fa891b00360d2401288791f4a00346d38914801b00042ed801b123a003c00989310fea246c1a488791f4a245400085db003624741888031124e003c0068013000624c43fa890b005e24cc010891b069221e47d280150f52119445b802525ea00a46cf8847017a3b4c008827301a1005601280150026250c0158da7295900be3ce824e8057003c00680150002004c0188931124e009497a8029108e369c5a2809d13ba2edc4f8855d0dae40da014c001123a1f1422e4025802a004c006802b004a00ac000891d0062249c3e2800f001a0054009893125ea246c0148973137625644e087a9093232cc7aa89c48053003448c800f0002247400989310bb61fd448d83110052426448b40298056000448e8031124e1f14007800d002a004c49880290bb621dc43e824d117624cc7aa8ca3014e56dc2bf8ba108ca15b46308246805724b400780311262249c320802b126600fc48f402b8056004c48d86410002247401889270f8a003c0068015000624c401492f50f8e008402194091e1204743c4830f02661c34b8187a7137625644e081d709321052015c01312361e9c3208001123a00c449387c5001e003400a800312624bd42ed84392dc21fd401089bb12b227040eb849902b60a842fe83ac8053004c00a8029295a00ac4964029805224cc00a8013001a00940174029806200a4493402f80620054009800f001a000c000809d1eaa16ba015c001123a02f401889270f8a0054737800d00264bd448d80030c8200ac3e38021281204743c481330e1a00d4093402b80620104493402180620054009800305ce) (ReplayFast.packedGroup 6 0x3e1a00fc001004a4bd448d8011001a2e24018800b002a00241f78029146a02dc330803b0b42007c14e82d52c6a009c1bd8021061e00dc48c4027801a004405b8a35004a2e2401880150c161cac89b81330366562c3c4401f801a004405b918d146a00945c480310016005400483ef0f66150c00f836303661e2423890af001a004405b8a3500162e248c6801500120fbc3d98543003e0d8c3c484712852009401881b3126200ec5d086610832000497a891b124e02f4014803d2b3200842b780510f523a7a010c97713c625744f390d713b9007e00687e7004e043cb44400b8016004400a800907de003460a871105aa085c2a1400b802200241f7800d0066005402f8933002e0034008868d1a222504004800b12ba25dc1578001123a093441f80bd13c612dc340818710aa055c5438719043a279a005c00907de0034008868d1a22002c6f481c8802b00c40068eab00420054014801f0eea008c255955d00be3a9c00180a701e21e14012880311420594376401f802200345c48eab00420054000891d003e017c6bb868d182a1c4458a8933053a142448d848d0b7a213401589790d5e24dc2208c53130500ae48d89270012000448e824d114200ac05d89468057000448e824d11420c5448d892700120fbc0148571018a01fc058401f8006007c012c00d057a00440108024803f0034493801f1d4e000497a891b002a00445c4800907de2e8475580210052247405b86dd0b421b5c015803d003a00d400483ef003a138c7bd401f9236003400f8eab00420024000891d1266149c246856909321fbc4be8947049a14548e9401f802200345c4845d0042004400f8d7700be123400680150d1a2c540b0891b0e221424aae8ee70052000448e8545005e00d64bc86af126e11045b6402f803e017c4998015002200340b0884d182a0a740008070803f007c498402b802a00241f78ba1004200a4071891a803f007c14e9125003e0a740108011001a3aac48b802507a1009e2c58394804b009c006401f804200540048001123a00942848533003e24cc2468031124e00ac23e85711f7635ba015c5d712f9007e0128533002a00241f78ba1001a3a9c053801f00461e140788ae9001200a44bf95d500f1007e0068ea70062009429c85330a1200540108011003e25fc01582bd004f2c541af80b70fce197c0f64025802a00241f78ba1004200340148001004e00940188ea71d56000c322803d003a4bd410d802b9236008400a800907de2e84014803d003a029c4938001123a25e4aea8983126e17940748e0b01c900960138021001200a4000891d1266060436f8979000612344be8031124e072c2b88024804f00544954021802228d40064015801a004434387b900120fbc0198603000224746f484df16fa2c542849107123610341db80f90dae00c449380150f5207fc175895f13de24cc66e8c3b0d0a15a4293817e802b00241f78011001a00cc34387b916fa137c284920b053a2c5448d800125ea37a4301910702ae00c400a802100120fbc008800d00661a1c3dc8b7d09be1424905829d162a246c00092f51bd2180c883815700620054493840d076e03e436b891d050e0d1c0ff82eb1266508c61d879d049a039c2b488a10bf20312010c00d0002247442e824d03fe24ca00ac9790bca1abc49b87a9103e312a008c0310022248c00a892700120fbc006802900020084755801d004e017c75381ff05da029ca61891b25ea24c4015802d0cee119419694bc805700340138ea705da246c0ff94c3002a008400483ef1d5600742e589270052000448e849f130227cc4a58a1109321e845b64027801a3aac01080150b96249c000891d1266009c0158039123600bc4c089f30ab6252a017c021002a172c0068eab1266009c0158039295a246c02d892700120fbc000891d005a12649c388a1049a19344a9402b802a1fbc2e58927005613e2013c927002a24cc2b880210b96123400483ef001a3aac00e8001123a00d401c8027005611f476a802e8073003458a91c306b500d6010800907de246c0078021295a246c4938015126615c42e5848d001a3aac00483ef0002247424c81351142228c483824d116e4b2c85b864d0ad2016c4a9402f9f7a25e2015c009000224744c289f7049a01ca013c927002a15c40048001123a26044f98a1b049a009645a90b6804300542e5852309b600241f7800d00523aac9ad864516fa353c48d80a90cde01a4016856d03fe316c18c8981143224cc50d84f9014e3c5200ac01100120fbc006801509b6000c4f08a090a4600b4322891a802b000c493801500220024006800113c225f450496c913de282c75584990f4a0f344a38021004a4afc40b81ff0f0900960048001123a283402f8933049a255a010ca0900120fbc00683750dfe19dc2da8962802b000c008892700120034000891d13c225f450489ef1d4e3aac24c8933128e1234126851511422ffa008c92700120fbc0068029000224742578017092e24cc001805f002228344be8a092d9219dc00a954b13de1e941e687c314160b9c7488a070ada54d200ac003002225f4493849700120fbc00b8003095e00344998f350c9e282402f80bd0052000448e935b05da31b448d8de90f4e0d0c5034011802e24cc02f8931002e24cc0048517124e15bc006805f000612bc05e849707de))) (q (ReplayFast.packedGroup 5 0xc44938499001214540038001123a03948748c4a8023002c001800501aa004c306400588ba00140088932800b001400a8a11002627cc0078a1b001a002c00183c31412002427c85712c564d5200ac005002627cc006800b00060f0c50480090a22003c50d847d07de37a400c96f7126613e42b88fdd216d004e006800b1796000a003c003001a002c5e5800d0016000c1e1848c800b0054007800907de004c0be8641002e1aac00c89330cf60034005800307860b240188beb000e2d24284891b091a27dc4f78fa70b6e00144fa401580120fbc009817d0c82005433d800d0016000c1e184db0a2a1e942468031124e12642bd8bff12362294725835f0b6e2a440ab8c7b04fd0066001800b001a0cc408987dc802f0034576800a8027004c00ac009001e24c4320800d0016000c1e182c90062249c7558beb00222d244a38f7f126612343f785711da9004e48b80130c8200346f4800f001a002c00183c3059200240188927002212645a4893313ee27bc7d38393091a0132009c0770c820034005800307860b2400483ef00262bb40168b491236257c725822f06be064c2bc801a8027136c320800f001a002c00183c3001200c44938011126612340098571002a17f400b956312d61fbc76a40178ae2003400580030786136c246800f0012285415f8ed4802b00241e68515001a002c00183c309b619040088933091a2ffc4528a9100521e944508aed0cde00c449388ad002615c42a88023000224742a980b3234e41fc39781e908be0572009c00d0016000c1e184db0c8200442468aed0cde00241e685150052000448e89631bd2281c2fe8093234e41fc63d835f12350046005800d15da003c0098002801f00c4493800d00160b2460a800300120fbc78c825115da496c5e583c306b6246ca56800f093200444a480ad12c9003e006800300120fbc0058f1917960f0c576825106b6246c1648c15001d004602f89330f32000448e800d000600241f7800b1e322f2c1e18aed04a20d6c48d822d05923054a568beb0a12123492d8011222e252c4b389f3114222a415480570c42219417082828023017c4998799001a000c00483ef00163c645e583c315da09441ad891b17d6142424682c9182a00a4000891d005a17f41e6907e80070064006800b01ba0cc45768031002a004400182c901c2118c08a80470595005600880dd001a002c1648e2c8023003400582c91246005c499805f15da0cc40088de9010e18c45774011800600241f7800d0016248c00b893317d6150c02f935b0bd1002e001800b002a00440068001123a00c45c480251236007c4998aa9002e25dc210895d0542) (q (ReplayFast.packedGroup 2 0xbac1594001800a002c5b880110016000c00280d5002600241f78001003a003c0538031124e001c5d080151266544c2b88221126100560058003001a0f0c03d8aee8023002c0028a6f001900060058005001a29bc006800b00060f0c505801313de001406a8947001e28340538a070002246c5c480108003) (ReplayFast.packedGroup 0 0xd00120fbc0058003001e001400097d51712))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h60 h63 h122 h123 h125 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u127 := (R (R u2 Z3937 2) u63 63)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,Z1830,(R u57 Z2499 57)⟩,⟨⟨(R (R Z551 u4 4) u10 10),Z3620,(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,Z1344,Z2043,Z2663⟩,⟨⟨(R u71 Z730 71),Z3861,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R Z2219 u123 123),Z2800⟩,⟨⟨(R (R Z972 u4 4) u18 18),Z4057,(R (R Z972 u4 4) u18 18),(R (R Z972 u4 4) u18 18)⟩,Z1612,Z2361,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3428,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1213 u72 72),Z4160,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1850,(R (R Z2566 u18 18) u34 34)⟩,⟨⟨Z571,Z3718,Z571,Z571⟩,Z1377,(R u121 Z2100 121),(R u124 Z2688 124)⟩,⟨⟨(R Z790 u72 72),(R u2 Z3915 2),(R Z790 u72 72),(R Z790 u72 72)⟩,Z1511,Z2251,(R u127 Z2837 127)⟩,⟨⟨Z998,Z4077,Z998,Z998⟩,(R u65 Z1679 65),Z2382,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z459,Z3510,Z459,Z459⟩,Z1263,(R Z1902 u69 69),Z2594⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,(R u124 Z1410 124),Z2147,Z2730⟩,⟨⟨Z878,Z4021,Z878,Z878⟩,Z1531,(R u124 Z2269 124),Z2862⟩,⟨⟨Z1048,Z4095,Z1048,Z1048⟩,(R Z1741 u66 66),(R u127 Z2422 127),(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z507,Z3577,Z507,Z507⟩,Z1309,(R u7 Z1978 7),Z2632⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,Z2185,Z2780⟩,⟨⟨Z926,Z4039,Z926,Z926⟩,(R u127 Z1569 127),Z2317,Z2897⟩,⟨⟨(R u7 Z1113 7),Z4115,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,Z2463,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3337,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R Z1187 u8 8) u22 22),Z4141,(R (R Z1187 u8 8) u22 22),(R (R Z1187 u8 8) u22 22)⟩,Z1835,(R u121 Z2523 121)⟩,⟨⟨Z556,Z3654,Z556,Z556⟩,Z1349,Z2054,Z2676⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,(R Z1478 u125 125),Z2223,Z2804⟩,⟨⟨(R Z976 u4 4),Z4063,(R Z976 u4 4),(R Z976 u4 4)⟩,Z1619,Z2366,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3436,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1220 57),(R (R (R Z1875 u5 5) u33 33) u38 38),Z2571⟩,⟨⟨Z576,Z3724,Z576,Z576⟩,Z1383,(R u121 Z2107 121),(R u124 Z2693 124)⟩,⟨⟨(R u65 Z826 65),(R u2 Z3923 2),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,(R u124 Z2255 124),(R u127 Z2841 127)⟩,⟨⟨Z1003,Z4081,Z1003,Z1003⟩,(R u65 Z1685 65),(R Z2406 u63 63),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3519,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1292 u10 10),(R u70 Z1941 70),Z2606⟩,⟨⟨Z622,Z3782,Z622,Z622⟩,(R u124 Z1414 124),Z2154,Z2742⟩,⟨⟨Z886,Z4025,Z886,Z886⟩,Z1535,Z2285,Z2874⟩,⟨⟨(R Z1055 u69 69),Z4100,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1745 u66 66),Z2430,Z3176⟩⟩,⟨⟨⟨Z516,Z3591,Z516,Z516⟩,(R Z1319 u122 122),(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨Z682,Z3829,Z682,Z682⟩,Z1445,Z2194,Z2784⟩,⟨⟨Z933,Z4043,Z933,Z933⟩,(R u127 Z1573 127),(R Z2327 u125 125),Z2908⟩,⟨⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),Z2470,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1196,Z4147,Z1196,Z1196⟩,Z1840,(R u121 Z2531 121)⟩,⟨⟨Z561,Z3663,Z561,Z561⟩,Z1365,(R Z2062 u72 72),Z2680⟩,⟨⟨Z772,Z3879,Z772,Z772⟩,Z1482,Z2228,Z2809⟩,⟨⟨Z982,Z4067,Z982,Z982⟩,(R Z1636 u128 128),Z2371,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),Z1884,Z2580⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,Z1392,(R Z2138 u34 34),Z2704⟩,⟨⟨(R u65 Z834 65),(R u2 Z3931 2),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,Z2260,(R u127 Z2846 127)⟩,⟨⟨Z1032,Z4085,Z1032,Z1032⟩,Z1722,Z2413,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3564,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1296,(R u70 Z1949 70),Z2617⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,(R Z2164 u122 122),(R Z2750 u125 125)⟩,⟨⟨(R Z895 u66 66),Z4030,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1540,Z2297,Z2884⟩,⟨⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1772 u3 3) u33 33),Z2449,Z3182⟩⟩,⟨⟨⟨(R Z524 u67 67),Z3598,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1328,(R u71 Z2002 71),Z2648⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2198,Z2788⟩,⟨⟨Z942,Z4049,Z942,Z942⟩,(R u127 Z1579 127),Z2332,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z1146 71),Z4125,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u34 34),(R Z2482 u128 128),Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3422,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1204,Z4153,Z1204,Z1204⟩,Z1846,(R Z2562 u34 34)⟩,⟨⟨Z567,Z3712,Z567,Z567⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u124 Z2684 124)⟩,⟨⟨Z781,(R u2 Z3907 2),Z781,Z781⟩,(R (R Z1505 u14 14) u22 22),Z2236,Z2833⟩,⟨⟨Z988,Z4071,Z988,Z988⟩,(R u65 Z1670 65),Z2377,(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z451,Z3501,Z451,Z451⟩,(R u121 Z1257 121),Z1892,(R Z2589 u122 122)⟩,⟨⟨Z607,Z3761,Z607,Z607⟩,(R u124 Z1405 124),(R (R Z2142 u10 10) u34 34),Z2721⟩,⟨⟨Z872,Z4017,Z872,Z872⟩,Z1526,(R u124 Z2265 124),Z2855⟩,⟨⟨Z1039,Z4091,Z1039,Z1039⟩,Z1730,(R u127 Z2418 127),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨Z493,Z3570,Z493,Z493⟩,Z1301,Z1958,Z2621⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1422,(R Z2169 u122 122),Z2754⟩,⟨⟨Z903,Z4035,Z903,Z903⟩,(R u127 Z1564 127),Z2306,Z2889⟩,⟨⟨(R u70 Z1100 70),Z4109,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2458,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z533,Z3616,Z533,Z533⟩,Z1336,Z2011,Z2654⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2207,Z2793⟩,⟨⟨(R Z949 u67 67),Z4053,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1601,Z2357,(R u57 Z2918 57)⟩,⟨⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u4 4) u34 34),(R Z2487 u128 128),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z4136,Z1168,Z1168⟩,Z1831,(R u121 Z2516 121)⟩,⟨⟨(R Z552 u4 4),Z3645,(R Z552 u4 4),(R Z552 u4 4)⟩,Z1345,Z2045,Z2666⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,(R Z2220 u123 123),Z2801⟩,⟨⟨(R Z973 u18 18),Z4058,(R Z973 u18 18),(R Z973 u18 18)⟩,Z1613,Z2362,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3432,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1214 u72 72),Z4163,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1851,(R (R Z2567 u18 18) u34 34)⟩,⟨⟨Z572,Z3719,Z572,Z572⟩,Z1378,(R u121 Z2102 121),Z2689⟩,⟨⟨(R Z791 u72 72),(R u2 Z3917 2),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1512,(R u124 Z2252 124),Z2838⟩,⟨⟨Z1000,Z4078,Z1000,Z1000⟩,(R u65 Z1681 65),Z2383,(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z460,Z3512,Z460,Z460⟩,Z1269,(R u70 Z1935 70),Z2598⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,(R u124 Z1411 124),Z2148,Z2733⟩,⟨⟨Z880,Z4022,Z880,Z880⟩,Z1532,Z2271,Z2863⟩,⟨⟨(R Z1051 u69 69),Z4096,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1742 u66 66),(R u127 Z2424 127),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z510,Z3578,Z510,Z510⟩,Z1312,(R u71 Z1988 71),Z2639⟩,⟨⟨(R u70 Z676 70),Z3826,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,Z2188,Z2781⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,(R u127 Z1570 127),(R Z2323 u125 125),Z2898⟩,⟨⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2465,(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3339,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1190,Z4142,Z1190,Z1190⟩,Z1836,(R u121 Z2525 121)⟩,⟨⟨Z557,Z3656,Z557,Z557⟩,Z1350,(R Z2059 u72 72),Z2677⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z3876,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,(R Z1479 u125 125),Z2224,Z2805⟩,⟨⟨(R (R Z977 u4 4) u18 18),Z4064,(R (R Z977 u4 4) u18 18),(R (R Z977 u4 4) u18 18)⟩,Z1624,Z2367,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3437,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z1880,Z2573⟩,⟨⟨Z577,Z3733,Z577,Z577⟩,Z1386,(R u121 Z2109 121),Z2696⟩,⟨⟨(R u65 Z828 65),(R u2 Z3925 2),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R u124 Z2257 124),(R u127 Z2843 127)⟩,⟨⟨Z1004,Z4082,Z1004,Z1004⟩,Z1687,Z2409,(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3522,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1293 u10 10) u18 18),(R u70 Z1944 70),Z2613⟩,⟨⟨Z625,Z3783,Z625,Z625⟩,Z1415,Z2156,Z2745⟩,⟨⟨Z889,Z4026,Z889,Z889⟩,Z1536,Z2289,Z2875⟩,⟨⟨(R u70 Z1086 70),Z4102,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2435,Z3179⟩⟩,⟨⟨⟨Z519,Z3593,Z519,Z519⟩,(R Z1320 u122 122),(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1448,Z2195,Z2785⟩,⟨⟨Z935,Z4044,Z935,Z935⟩,(R u127 Z1575 127),(R Z2328 u125 125),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1797 u67 67),Z2472,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1198,Z4148,Z1198,Z1198⟩,Z1841,(R u121 Z2532 121)⟩,⟨⟨Z563,Z3707,Z563,Z563⟩,(R Z1370 u123 123),Z2064,(R u124 Z2681 124)⟩,⟨⟨Z775,Z3881,Z775,Z775⟩,Z1485,Z2230,Z2812⟩,⟨⟨Z984,Z4068,Z984,Z984⟩,(R Z1637 u128 128),Z2372,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3446,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),Z1886,Z2583⟩,⟨⟨Z596,Z3758,Z596,Z596⟩,Z1402,(R (R Z2139 u10 10) u34 34),Z2707⟩,⟨⟨(R u65 Z835 65),(R u2 Z3935 2),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,(R u124 Z2261 124),(R u127 Z2847 127)⟩,⟨⟨Z1034,Z4086,Z1034,Z1034⟩,Z1724,(R u127 Z2414 127),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z474,Z3566,Z474,Z474⟩,Z1297,(R u70 Z1950 70),Z2618⟩,⟨⟨(R Z632 u69 69),Z3789,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u124 Z1419 124),(R Z2166 u122 122),(R Z2751 u125 125)⟩,⟨⟨(R Z896 u66 66),Z4032,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1558 u63 63),Z2299,Z2885⟩,⟨⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2450,Z3183⟩⟩,⟨⟨⟨(R Z525 u67 67),Z3610,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1330,(R u71 Z2003 71),Z2650⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2200,Z2790⟩,⟨⟨(R Z945 u67 67),Z4050,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1581,Z2335,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z1148 71),Z4126,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1821 u4 4) u34 34),(R Z2484 u128 128),Z3280⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1207,Z4154,Z1207,Z1207⟩,Z1847,(R Z2563 u18 18)⟩,⟨⟨Z568,Z3713,Z568,Z568⟩,(R Z1374 u123 123),(R u121 Z2093 121),Z2685⟩,⟨⟨(R Z786 u72 72),(R u2 Z3909 2),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,Z2238,(R u127 Z2834 127)⟩,⟨⟨Z990,Z4072,Z990,Z990⟩,(R u65 Z1673 65),Z2378,(R u57 Z2952 57)⟩⟩,⟨⟨⟨Z453,Z3503,Z453,Z453⟩,(R u121 Z1258 121),Z1895,(R Z2591 u122 122)⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,Z1406,(R (R Z2143 u10 10) u34 34),Z2722⟩,⟨⟨Z873,Z4018,Z873,Z873⟩,Z1528,(R u124 Z2266 124),Z2859⟩,⟨⟨Z1041,Z4092,Z1041,Z1041⟩,Z1731,Z2419,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z3572,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1303,(R u7 Z1965 7),Z2623⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2170,Z2755⟩,⟨⟨Z907,Z4036,Z907,Z907⟩,Z1565,Z2307,Z2891⟩,⟨⟨(R u70 Z1102 70),Z4111,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2460,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z534,Z3617,Z534,Z534⟩,Z1339,Z2019,Z2657⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2209,Z2794⟩,⟨⟨(R Z950 u67 67),Z4054,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1608,Z2358,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z1155 71),Z4132,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2488,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z4138,Z1181,Z1181⟩,Z1833,(R u121 Z2519 121)⟩,⟨⟨(R (R Z553 u4 4) u10 10),Z3652,(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,Z1346,Z2048,Z2674⟩,⟨⟨Z735,Z3873,Z735,Z735⟩,(R Z1476 u125 125),(R Z2221 u123 123),Z2802⟩,⟨⟨(R (R Z974 u4 4) u18 18),Z4059,(R (R Z974 u4 4) u18 18),(R (R Z974 u4 4) u18 18)⟩,Z1614,Z2363,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3433,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1215 u72 72),Z1852,Z2568⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,Z1380,(R u121 Z2104 121),(R u124 Z2690 124)⟩,⟨⟨(R u65 Z821 65),(R u2 Z3919 2),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2253,Z2839⟩,⟨⟨Z1001,Z4079,Z1001,Z1001⟩,(R u65 Z1682 65),Z2384,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z463,Z3514,Z463,Z463⟩,(R (R Z1290 u10 10) u18 18),(R u70 Z1938 70),Z2603⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,Z1412,Z2150,Z2738⟩,⟨⟨Z882,Z4023,Z882,Z882⟩,Z1533,Z2276,Z2867⟩,⟨⟨(R Z1053 u69 69),Z4097,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1743 u66 66),(R u127 Z2425 127),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z512,Z3579,Z512,Z512⟩,(R Z1317 u122 122),(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1436,Z2191,Z2782⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,Z1571,(R Z2325 u125 125),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z1122 7),Z4117,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2466,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3341,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z1837,(R u121 Z2528 121)⟩,⟨⟨Z559,Z3658,Z559,Z559⟩,Z1353,(R Z2060 u72 72),(R u124 Z2678 124)⟩,⟨⟨Z769,Z3877,Z769,Z769⟩,(R Z1480 u125 125),Z2225,Z2806⟩,⟨⟨Z979,Z4065,Z979,Z979⟩,Z1625,Z2368,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3439,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),Z1881,Z2577⟩,⟨⟨Z578,Z3735,Z578,Z578⟩,Z1387,Z2112,Z2700⟩,⟨⟨(R u65 Z830 65),(R u2 Z3927 2),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2258,Z2844⟩,⟨⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z4083,(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,Z1720,(R u127 Z2411 127),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3545,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1294 u10 10) u18 18),(R u70 Z1946 70),Z2615⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1416 124),Z2158,(R Z2747 u125 125)⟩,⟨⟨(R Z892 u66 66),Z4027,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1537,Z2291,Z2880⟩,⟨⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2439,Z3180⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3594,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3831,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1450,Z2196,Z2786⟩,⟨⟨Z937,Z4046,Z937,Z937⟩,(R u127 Z1576 127),Z2329,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z1142 71),Z4123,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1798 u67 67),Z2474,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3386,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1200,Z4149,Z1200,Z1200⟩,Z1842,Z2537⟩,⟨⟨Z565,Z3708,Z565,Z565⟩,(R Z1371 u123 123),(R u57 Z2067 57),(R u124 Z2682 124)⟩,⟨⟨Z777,(R u2 Z3903 2),Z777,Z777⟩,Z1488,Z2232,Z2813⟩,⟨⟨Z985,Z4069,Z985,Z985⟩,(R Z1638 u128 128),Z2374,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z417,Z3469,Z417,Z417⟩,(R u121 Z1252 121),Z1889,Z2586⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z3759,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1403,(R Z2140 u10 10),Z2710⟩,⟨⟨(R u65 Z837 65),Z4015,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,(R u124 Z2263 124),(R u127 Z2849 127)⟩,⟨⟨Z1035,Z4088,Z1035,Z1035⟩,Z1725,Z2415,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨Z481,Z3568,Z481,Z481⟩,Z1298,(R u70 Z1951 70),Z2619⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1420 124),(R Z2167 u122 122),(R Z2752 u125 125)⟩,⟨⟨(R Z897 u66 66),Z4033,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1561,Z2303,Z2886⟩,⟨⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2456,Z3184⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3614,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1332,(R u71 Z2004 71),Z2651⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2201,Z2791⟩,⟨⟨(R Z947 u67 67),Z4051,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1587,Z2341,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u4 4) u34 34),(R Z2485 u128 128),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1210 u72 72),Z4156,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1848,(R (R Z2564 u18 18) u34 34)⟩,⟨⟨Z569,Z3715,Z569,Z569⟩,Z1375,(R u121 Z2096 121),Z2686⟩,⟨⟨(R Z787 u72 72),(R u2 Z3911 2),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,Z2241,Z2835⟩,⟨⟨Z991,Z4073,Z991,Z991⟩,(R u65 Z1675 65),Z2379,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z454,Z3508,Z454,Z454⟩,(R u121 Z1260 121),(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,(R u124 Z1408 124),Z2144,Z2727⟩,⟨⟨Z875,Z4019,Z875,Z875⟩,Z1529,Z2267,Z2860⟩,⟨⟨Z1043,Z4093,Z1043,Z1043⟩,Z1733,(R u127 Z2420 127),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z504,Z3574,Z504,Z504⟩,Z1306,(R u7 Z1971 7),Z2626⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2181,Z2758⟩,⟨⟨(R (R Z919 u3 3) u17 17),Z4037,(R (R Z919 u3 3) u17 17),(R (R Z919 u3 3) u17 17)⟩,Z1566,Z2309,Z2892⟩,⟨⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2461,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z537,Z3618,Z537,Z537⟩,Z1341,Z2028,Z2659⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2214,Z2796⟩,⟨⟨Z951,Z4055,Z951,Z951⟩,Z1609,Z2359,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,(R u57 Z2490 57),Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3335,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1186 u8 8) u22 22),Z4140,(R (R Z1186 u8 8) u22 22),(R (R Z1186 u8 8) u22 22)⟩,Z1834,(R u121 Z2522 121)⟩,⟨⟨Z554,Z3653,Z554,Z554⟩,Z1347,Z2049,(R u124 Z2675 124)⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,(R Z1477 u125 125),(R Z2222 u123 123),Z2803⟩,⟨⟨(R (R Z975 u4 4) u18 18),Z4061,(R (R Z975 u4 4) u18 18),(R (R Z975 u4 4) u18 18)⟩,Z1618,Z2365,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3434,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1216,Z1866,Z2570⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,Z1381,(R u121 Z2106 121),(R u124 Z2691 124)⟩,⟨⟨(R u65 Z824 65),(R u2 Z3921 2),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2254,(R u127 Z2840 127)⟩,⟨⟨Z1002,Z4080,Z1002,Z1002⟩,(R u65 Z1684 65),Z2393,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z466,Z3515,Z466,Z466⟩,(R Z1291 u18 18),(R u70 Z1940 70),Z2604⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,Z1413,Z2152,Z2739⟩,⟨⟨Z884,Z4024,Z884,Z884⟩,Z1534,Z2278,Z2868⟩,⟨⟨(R Z1054 u69 69),Z4098,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1744 u66 66),(R u127 Z2427 127),Z3158⟩⟩,⟨⟨⟨Z513,Z3589,Z513,Z513⟩,(R Z1318 u122 122),(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1444,Z2193,Z2783⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,Z1572,(R Z2326 u125 125),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z1127 7),Z4118,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),Z2468,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1839,(R u121 Z2529 121)⟩,⟨⟨Z560,Z3660,Z560,Z560⟩,Z1354,(R Z2061 u72 72),Z2679⟩,⟨⟨Z771,Z3878,Z771,Z771⟩,Z1481,Z2227,Z2807⟩,⟨⟨Z981,Z4066,Z981,Z981⟩,(R Z1635 u128 128),Z2369,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3441,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1246 121),Z1883,Z2579⟩,⟨⟨Z579,Z3737,Z579,Z579⟩,Z1389,Z2117,Z2703⟩,⟨⟨(R u65 Z832 65),(R u2 Z3929 2),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,(R u124 Z2259 124),Z2845⟩,⟨⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z4084,(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R (R Z1027 u5 5) u17 17) u22 22)⟩,Z1721,Z2412,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3563,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1295 u10 10) u18 18),(R u70 Z1947 70),Z2616⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1417 124),Z2161,(R Z2748 u125 125)⟩,⟨⟨(R Z894 u66 66),Z4028,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1539,Z2294,Z2881⟩,⟨⟨(R u70 Z1091 70),Z4104,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2443,Z3181⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3596,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1322,(R u71 Z2000 71),Z2647⟩,⟨⟨(R u7 Z704 7),Z3832,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1451,Z2197,Z2787⟩,⟨⟨Z939,Z4048,Z939,Z939⟩,(R u127 Z1578 127),Z2330,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z1144 71),Z4124,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2479,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1202,Z4151,Z1202,Z1202⟩,Z1844,Z2541⟩,⟨⟨Z566,Z3710,Z566,Z566⟩,(R Z1372 u123 123),(R u57 Z2070 57),Z2683⟩,⟨⟨Z778,(R u2 Z3905 2),Z778,Z778⟩,Z1494,Z2234,Z2818⟩,⟨⟨Z986,Z4070,Z986,Z986⟩,(R Z1639 u128 128),Z2376,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z450,Z3500,Z450,Z450⟩,(R u121 Z1255 121),Z1890,(R Z2588 u122 122)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z3760,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1404,(R (R Z2141 u10 10) u34 34),Z2712⟩,⟨⟨Z840,Z4016,Z840,Z840⟩,Z1525,Z2264,(R u127 Z2850 127)⟩,⟨⟨Z1037,Z4090,Z1037,Z1037⟩,Z1727,(R u127 Z2416 127),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z484,Z3569,Z484,Z484⟩,Z1300,Z1952,Z2620⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1421 124),(R Z2168 u122 122),Z2753⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,Z1562,Z2304,Z2888⟩,⟨⟨(R u70 Z1099 70),Z4108,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1775,Z2457,Z3204⟩⟩,⟨⟨⟨Z527,Z3615,Z527,Z527⟩,Z1334,Z2005,Z2653⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2203,Z2792⟩,⟨⟨(R Z948 u67 67),Z4052,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1595,Z2356,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1824 u4 4),(R Z2486 u128 128),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1212 u72 72),Z4158,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1849,(R (R Z2565 u18 18) u34 34)⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,Z1376,(R u121 Z2098 121),(R u124 Z2687 124)⟩,⟨⟨(R Z789 u72 72),(R u2 Z3913 2),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,Z2250,Z2836⟩,⟨⟨Z992,Z4075,Z992,Z992⟩,(R u65 Z1676 65),Z2381,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z457,Z3509,Z457,Z457⟩,(R u121 Z1261 121),(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z612,Z3764,Z612,Z612⟩,Z1409,Z2145,Z2729⟩,⟨⟨Z876,Z4020,Z876,Z876⟩,Z1530,(R u124 Z2268 124),Z2861⟩,⟨⟨Z1045,Z4094,Z1045,Z1045⟩,Z1736,Z2421,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z506,Z3575,Z506,Z506⟩,Z1307,(R u7 Z1974 7),Z2627⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2183,Z2764⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4038,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,(R u127 Z1567 127),Z2315,Z2895⟩,⟨⟨Z1105,Z4114,Z1105,Z1105⟩,Z1783,Z2462,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z550 u10 10),Z3619,(R Z550 u10 10),(R Z550 u10 10)⟩,Z1342,Z2042,Z2660⟩,⟨⟨(R u71 Z729 71),Z3856,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R Z2217 u123 123),Z2797⟩,⟨⟨Z958,Z4056,Z958,Z958⟩,Z1610,Z2360,(R u57 Z2921 57)⟩,⟨⟨Z1158,Z4134,Z1158,Z1158⟩,Z1829,(R u57 Z2493 57),Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
