import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411765419) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 3424537) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 119860189937736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709622509721)) (node (node (lf 117110136316053) (lf 140203907735783) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 3342663) (lf 15906250925) (lf 15906250925)) (lf 954875284611965122) (lf 123709890928845)) (node (node (lf 120409073901723) (lf 2089175) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 3457387) (lf 29140480991253) (lf 29140480991253)) (lf 113813212455107) (lf 141302345490641)) (node (node (lf 123705863938201) (lf 141304359002361) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311931) (lf 123156577386536) (lf 68723839311931) (lf 68723839311931)) (lf 62128917192777) (lf 1071984270166769830))) (node (node (node (lf 13423149193) (lf 62129722662989) (lf 13423149193) (lf 13423149193)) (node (lf 101716168319113) (lf 3227943) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171361) (lf 136353669906516) (lf 106115557171361) (lf 106115557171361)) (lf 9150562459341049888920)) (node (node (lf 117657945956498) (lf 62129856946281) (lf 117657945956498) (lf 117657945956498)) (node (lf 11879702699) (lf 3244369) (lf 11879702699) (lf 11879702699)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 85837127663781805736280084) (lf 141303956185273) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 3473779) (lf 1515577) (lf 1515577)) (lf 5167996997) (lf 6778806339)) (node (node (lf 11208532131) (lf 141303956119745) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 125356405981236) (lf 139101174472891) (lf 139101174472891)) (lf 1080987069898653896) (lf 66527500738601))) (node (node (node (lf 13825851550) (lf 139104127639725) (lf 13825851550) (lf 13825851550)) (node (lf 96218878664867) (lf 3227955) (lf 96218878664867) (lf 96218878664867)) (node (lf 5033746499) (lf 131956025983066) (lf 5033746499) (lf 5033746499)) (lf 122060556427418)) (node (node (lf 101715094462613) (lf 132507192074449) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737416605737) (lf 3440987) (lf 35737416605737) (lf 35737416605737)) (lf 12101532526851584983048) (lf 123710025195679)) (node (node (lf 6375612447) (lf 68726792364093) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280873) (lf 3359103) (lf 136901614280873) (lf 136901614280873)) (lf 15906480325) (lf 13134568224772871192612)) (node (node (lf 125905424130211) (lf 3482023) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401632412) (lf 1917034) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12544200348022960848916) (lf 136904835915945))) (node (node (node (lf 29138736029715) (lf 69826572574827) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3277119) (lf 3288703019) (lf 3288703019)) (node (lf 55530505183301) (lf 139653278580836) (lf 55530505183301) (lf 55530505183301)) (lf 53332555767837)) (node (node (lf 7969822190145161576584) (lf 9445818464107210014896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 3375461) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 1843297)) (node (node (lf 14966841503) (lf 69826438225983) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550665770) (lf 123155503644696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14027448519) (lf 61029808365607)) (node (node (lf 1324083581899038754) (lf 3211535) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 140200686117039) (lf 138550948364346) (lf 140200686117039) (lf 140200686117039)) (lf 1540282755446358038) (lf 9150666052579047833768)))) (node (node (node (node (lf 1335443) (lf 129758144315562) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 3195163) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11806208974138999439392) (lf 128656283091016) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 136904298930389)) (node (node (lf 954862087250813074) (lf 140203907735727) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8707709976289488486564) (lf 3457353) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964864197) (lf 139103322218653)) (node (node (lf 981886983952629915) (lf 991336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782356) (lf 3285391) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 1008894837821505688) (lf 141304358969585) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570860077) (lf 131952670539816) (lf 68723570860077) (lf 68723570860077)) (lf 114912858317001) (lf 57731273498697))) (node (node (node (lf 147339658756124) (lf 68726792429645) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123428) (lf 3424553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197728417) (lf 123159664394326) (lf 141300197728417) (lf 141300197728417)) (lf 51133398278171)) (node (node (lf 18143619768341) (lf 62129722695761) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 3424597) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 69825498701855)) (node (node (lf 14832345243) (lf 8523849851) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 3449251) (lf 31339638497305) (lf 31339638497305)) (lf 7315529805) (lf 6913024035)) (node (node (lf 1351717) (lf 9482770506747171569856) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 136351522422836) (lf 139100906021037) (lf 139100906021037)) (lf 5704933395) (lf 62129453998121))) (node (node (node (lf 3422724115) (lf 139104396091597) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 3473717) (lf 129204227498147) (lf 129204227498147)) (node (lf 97322144410151951708749891) (lf 125359358771296) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1810525)) (node (node (lf 101715094462601) (lf 132507191877809) (lf 101715094462601) (lf 101715094462601)) (node (lf 11215908654132681343016) (lf 3277149) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128106595147973) (lf 140202833862863)) (node (node (lf 4228112407) (lf 14020088513050138345532) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184537) (lf 3473791) (lf 136902151184537) (lf 136902151184537)) (lf 5436465227) (lf 128108474179749)) (node (node (lf 99517413531813) (lf 3178761) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244527) (lf 2080894) (lf 35738356244527) (lf 35738356244527)) (lf 119311307415701) (lf 132506789388457))) (node (node (node (lf 46732801155093) (lf 69826572574799) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 3408193) (lf 4094042157) (lf 4094042157)) (node (lf 11953940561512800755778) (lf 138553901154406) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 68725718556701)) (node (node (lf 50031738740763) (lf 9445818463007429755056) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564880040) (lf 3506533) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8560262142083443769480) (lf 53332555735073)) (node (node (lf 53328528777241) (lf 14093884496544365527102) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559979) (lf 131951596797976) (lf 105016045559979) (lf 105016045559979)) (lf 14966972619) (lf 13208337187768711561254)) (node (node (lf 127005338443943) (lf 3326223) (lf 127005338443943) (lf 127005338443943)) (node (lf 864796144299262110) (lf 117660629778496) (lf 864796144299262110) (lf 864796144299262110)) (lf 14967054551) (lf 59930565173323)))) (node (node (node (node (lf 1122313) (lf 68727060930667) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 3178785) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744829) (lf 139651399532616) (lf 141300197744829) (lf 141300197744829)) (lf 136903762026649)) (node (node (lf 47830433718291) (lf 140203773485231) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 3195211) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 8265136760400524181660)) (node (node (lf 4093878299) (lf 8121024568) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 3441009) (lf 103916265447589) (lf 103916265447589)) (lf 129207314800843) (lf 9445746397716005191888)) (node (node (lf 1335331) (lf 141304224751857) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 1474612) (lf 68723839311917) (lf 68723839311917)) (lf 132506252353743) (lf 62129454243881))) (node (node (node (lf 13691617436) (lf 132507057873125) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 3195179) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595545776) (lf 131955757547606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 104576584825608357357961242)) (node (node (lf 18143619751945) (lf 13577312605488510795824) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 3359063) (lf 16040452263) (lf 16040452263)) (lf 1035945575865450695) (lf 69825364451359)) (node (node (lf 12684861589) (lf 8523833451) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023593) (lf 3219847) (lf 66524816023593) (lf 66524816023593)) (lf 14027432139) (lf 1876069)) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 1572928) (lf 139101174472885) (lf 139101174472885)) (lf 6107586627) (lf 132506789404901))) (node (node (node (lf 5570224147) (lf 9298240007368016167116) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 3277113) (lf 129205167055019) (lf 129205167055019)) (node (lf 111063963566275) (lf 136354475212896) (lf 111063963566275) (lf 111063963566275)) (lf 53332555816989)) (node (node (lf 101715094446217) (lf 141303419347153) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783085) (lf 3342687) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 122610245099679)) (node (node (lf 10805829783) (lf 141304224522429) (lf 10805829783) (lf 10805829783)) (node (lf 1116998273120764056) (lf 98966247473176) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 5302214727) (lf 1062977070777794724)) (node (node (lf 810742502202319010) (lf 3326217) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823350956063) (lf 117660227125306) (lf 69823350956063) (lf 69823350956063)) (lf 120960776315028) (lf 136905372803273))) (node (node (node (lf 86321931657363) (lf 69826438324271) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 3391811) (lf 7315365933) (lf 7315365933)) (node (lf 125907571876035) (lf 138554169589866) (lf 125907571876035) (lf 125907571876035)) (lf 123709890977997)) (node (node (lf 87421711769747) (lf 811091) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 3424615) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 1585320401457250336)) (node (node (lf 10625756950164884652056) (lf 17249067231) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 104466222637226) (lf 98967321215016) (lf 104466222637226) (lf 104466222637226)) (lf 16040845519) (lf 131407277777063)) (node (node (lf 126455515512999) (lf 3326229) (lf 126455515512999) (lf 126455515512999)) (node (lf 1144019871287591070) (lf 126456722931776) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 14430036119) (lf 109412288176133265261609034)))) (node (node (node (node (lf 145140367032329) (lf 59930565189677) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160359) (lf 3227941) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691323553) (lf 125358553464916) (lf 106115691323553) (lf 106115691323553)) (lf 136903761928345)) (node (node (lf 87421443301523) (lf 9372026984762365821102) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 3342667) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 1826911)) (node (node (lf 6241394717) (lf 16712016089) (lf 6241394717) (lf 6241394717)) (node (lf 103366442524820) (lf 3539313) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398221003) (lf 9445746397715736690848)) (node (node (lf 2886000675) (lf 141304224686273) (lf 2886000675) (lf 2886000675)) (node (lf 95507501207548606221221916) (lf 116560312827956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132506252353737) (lf 66528037642341))) (node (node (node (lf 148439304618014) (lf 139104127639781) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 3522861) (lf 58827831894059) (lf 58827831894059)) (node (lf 9445602263833815416992) (lf 123159932829786) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 121510733373595)) (node (node (lf 10330428900450345598984) (lf 141303419363565) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 26941189365801) (lf 3490135) (lf 26941189365801) (lf 26941189365801)) (lf 57729259987013) (lf 105785658228184424664121374)) (node (node (lf 1302559) (lf 8255266875) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 3441021) (lf 106115288703145) (lf 106115288703145)) (lf 14027432133) (lf 59930162274341)) (node (node (lf 10773132750418941878306) (lf 3260675) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139100905971869) (lf 1785946) (lf 139100905971869) (lf 139100905971869)) (lf 51132995510293) (lf 136905372803303))) (node (node (node (lf 10403094675) (lf 9298226494919463764140) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3506491) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 46734412128323) (lf 128658162139236) (lf 46734412128323) (lf 46734412128323)) (lf 68725718605901)) (node (node (lf 6789122479188201341064) (lf 141303419314353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 3490145) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 8265145767599913156766)) (node (node (lf 12819095707) (lf 140754468700348) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399027) (lf 109961363914776) (lf 34638710399027) (lf 34638710399027)) (lf 7449731143) (lf 61029942616163)) (node (node (lf 1026919682631073957) (lf 3260685) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11732696719620923834398) (lf 126456320278586) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1761367) (lf 9150666052579048063176))) (node (node (node (lf 117108525670547) (lf 132507192090855) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 3342661) (lf 12684992683) (lf 12684992683)) (node (lf 117111747322053) (lf 139654083887216) (lf 117111747322053) (lf 117111747322053)) (lf 139103053766869)) (node (node (lf 120407060603027) (lf 2089209) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 3309929) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 123710025212065)) (node (node (lf 106113677910169) (lf 17114718399) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466155389082) (lf 109962437656616) (lf 104466155389082) (lf 104466155389082)) (lf 62128917192783) (lf 16040911047)) (node (node (lf 31338833174565) (lf 3277079) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356228129) (lf 138551351017536) (lf 35738356228129) (lf 35738356228129)) (lf 136903762043093) (lf 109412288176132714901618730))))) (node (node (node (node (node (lf 548883) (lf 130857723322570) (lf 548883) (lf 548883)) (node (lf 57728186064937) (lf 3490073) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568160) (lf 123158724870216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136903762043081)) (node (node (lf 117110136348821) (lf 132507192058063) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 3375433) (lf 12684992677) (lf 12684992677)) (lf 1026932878649893058) (lf 139103322218709)) (node (node (lf 120409073868947) (lf 1892567) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 3539307) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 123710025113761)) (node (node (lf 123708011454621) (lf 141304359002353) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504365) (lf 125355600674856) (lf 33539064504365) (lf 33539064504365)) (lf 12396644407632502292552) (lf 1908841))) (node (node (node (lf 368669) (lf 62129722662957) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 3309863) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728441) (lf 138552693194836) (lf 141300197728441) (lf 141300197728441)) (lf 9150593986187843141784)) (node (node (lf 117658348617879) (lf 62129856946257) (lf 117658348617879) (lf 117658348617879)) (node (lf 11879702695) (lf 3342673) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 10805813403) (lf 141303956054201) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 3506547) (lf 35737953542185) (lf 35737953542185)) (lf 7315497035) (lf 6778806307)) (node (node (lf 11476967587) (lf 141303419248833) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 126455917625396) (lf 103916399665325) (lf 103916399665325)) (lf 5839167571) (lf 57731139051561))) (node (node (node (lf 1204243) (lf 139104396091621) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 3375413) (lf 102816082665643) (lf 102816082665643)) (node (lf 5570617411) (lf 136354072559706) (lf 5570617411) (lf 5570617411)) (lf 999920078253801626)) (node (node (lf 119307280507029) (lf 132507192074417) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695672361) (lf 3490139) (lf 62125695672361) (lf 62125695672361)) (lf 12101532530700077023240) (lf 123710025162959)) (node (node (lf 2080595991) (lf 1711436586065690716) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 3383707) (lf 136901614280857) (lf 136901614280857)) (lf 15906611405) (lf 13134568226422339960868)) (node (node (lf 99517413499043) (lf 3514795) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298010295745849426076) (lf 1966192) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1531274456545656852) (lf 128108608430249))) (node (node (node (lf 46732801122323) (lf 69826572574823) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3309887) (lf 3020251173) (lf 3020251173)) (node (lf 55531042054213) (lf 128658296356966) (lf 55531042054213) (lf 55531042054213)) (lf 68725987057741)) (node (node (lf 7969822190145161560200) (lf 8892402629997261095088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864788446912544936) (lf 3391845) (lf 864788446912544936) (lf 864788446912544936)) (lf 7969930299079227113608) (lf 53332690051153)) (node (node (lf 8191210140627843104918) (lf 1720444884832075870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665754) (lf 125354526933016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14966989007) (lf 61029808136231)) (node (node (lf 1324114368627269666) (lf 3244303) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 140200686117023) (lf 139650460008506) (lf 140200686117023) (lf 140200686117023)) (lf 1540278906820018198) (lf 9150666052578913616040)))) (node (node (node (node (lf 1597587) (lf 130857655943338) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 3244315) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691421881) (lf 131954818023496) (lf 106115691421881) (lf 106115691421881)) (lf 123709622493337)) (node (node (lf 954862087519248530) (lf 131407411994831) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 3490121) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 139103053717709)) (node (node (lf 1286173) (lf 8121024568) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 3309935) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314784459) (lf 123709890896033)) (node (node (lf 1008911880453079196) (lf 141304358904033) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570860061) (lf 136350717116456) (lf 68723570860061) (lf 68723570860061)) (lf 132505178595533) (lf 57731273498665))) (node (node (node (lf 1417373) (lf 68726792429613) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 3457321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115288670369) (lf 125358687682646) (lf 106115288670369) (lf 106115288670369)) (lf 52232909905995)) (node (node (lf 13745439023113) (lf 62129722499121) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 3473749) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 52232909938767)) (node (node (lf 10805813397) (lf 8389615723) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 3162491) (lf 66524279119913) (lf 66524279119913)) (lf 6241755205) (lf 7181459523)) (node (node (lf 29139809902627) (lf 9482770506746634698944) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021021) (lf 138550545711156) (lf 139100906021021) (lf 139100906021021)) (lf 6107619411) (lf 66527500509225))) (node (node (node (lf 5570207763) (lf 139104396091565) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 3506485) (lf 129205167038635) (lf 129205167038635)) (node (lf 13356277955) (lf 126458870415456) (lf 13356277955) (lf 13356277955)) (lf 53332555817045)) (node (node (lf 88520954912905) (lf 141303419347177) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914795126824) (lf 3342685) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 119311039013063) (lf 140202833862815)) (node (node (lf 6375596055) (lf 1711436585126035516) (lf 6375596055) (lf 6375596055)) (node (lf 136901614182553) (lf 3506559) (lf 136901614182553) (lf 136901614182553)) (lf 5436465223) (lf 130307497435301)) (node (node (lf 125905692598437) (lf 3211529) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 105565599039546) (lf 35738356244511) (lf 35738356244511)) (lf 121510330671253) (lf 136904835899593))) (node (node (node (lf 46732801187861) (lf 69826572574767) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 3440961) (lf 7315267629) (lf 7315267629)) (node (lf 11953940565911115702338) (lf 139653412798566) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 105180088500219139439820828)) (node (node (lf 50031738707987) (lf 1007715) (lf 50031738707987) (lf 50031738707987)) (node (lf 1080969475564863656) (lf 3539301) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8560262142083443753096) (lf 1585320401457348688)) (node (node (lf 53330676293661) (lf 1720444884026638398) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559963) (lf 136349643374616) (lf 105016045559963) (lf 105016045559963)) (lf 16040714443) (lf 13208364209916567142438)) (node (node (lf 127005338427555) (lf 3178773) (lf 127005338427555) (lf 127005338427555)) (node (lf 1144019871287689390) (lf 119859653066816) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 14564384919) (lf 59930565173291)))) (node (node (node (node (lf 40134926082057) (lf 62129722712141) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3211553) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691389105) (lf 117661971955796) (lf 106115691389105) (lf 106115691389105)) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 9372026984762366017742) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 3244363) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 9298167940976811344028)) (node (node (lf 6241361947) (lf 17249018089) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 3457393) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 8302034753247350751392)) (node (node (lf 2617548835) (lf 141304224751841) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311901) (lf 102266661453876) (lf 68723839311901) (lf 68723839311901)) (lf 123709085556937) (lf 66527500755017))) (node (node (node (lf 385055) (lf 139104396091627) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3244331) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545760) (lf 136353804124246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 104576584825607806998102042)) (node (node (lf 31338296188949) (lf 13577312605488242360368) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040583343) (lf 3408215) (lf 16040583343) (lf 16040583343)) (lf 1035945575865442498) (lf 69825364418639)) (node (node (lf 14832345237) (lf 8523833435) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023577) (lf 3375485) (lf 66524816023577) (lf 66524816023577)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 55528357437477) (lf 3195139) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 1638472) (lf 139101174472877) (lf 139101174472877)) (lf 6107586579) (lf 136904835916005))) (node (node (node (lf 3422773267) (lf 9298240007368016167084) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 3359035) (lf 129205167022243) (lf 129205167022243)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (lf 51133398294605)) (node (node (lf 119309428007061) (lf 141303419347121) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030849709) (lf 3375457) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 140202699612367)) (node (node (lf 12819112095) (lf 139104127525053) (lf 12819112095) (lf 12819112095)) (node (lf 1116994424494424216) (lf 1245208) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6375989323) (lf 127558718357668)) (node (node (lf 1026915284316102818) (lf 3178765) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (lf 118761551593620) (lf 136905372803241))) (node (node (node (lf 99516071190675) (lf 69826438291535) (lf 99516071190675) (lf 99516071190675)) (node (lf 90673421238059478307651620) (lf 3178821) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289283) (lf 139653681234026) (lf 117111747289283) (lf 117111747289283)) (lf 139103322218715)) (node (node (lf 102815008792731) (lf 811059) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 3457383) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 1585320401323032608)) (node (node (lf 10625756967207516225564) (lf 17249067199) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 104466222637210) (lf 1376296) (lf 104466222637210) (lf 104466222637210)) (lf 8781650092566125297862) (lf 15638257863)) (node (node (lf 126455515504802) (lf 3162391) (lf 126455515504802) (lf 126455515504802)) (node (lf 1144019321196232862) (lf 128655746220096) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 999917878962077846) (lf 109412288176133265261609002)))) (node (node (node (node (lf 110512261243017) (lf 68726792478797) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 3309861) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 126458065109076) (lf 141300197744817) (lf 141300197744817)) (lf 9150593986187843240136)) (node (node (lf 118207768879251) (lf 9372026984762097385646) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243495) (lf 3457359) (lf 4228243495) (lf 4228243495)) (lf 12027664488512367419458) (lf 53332690034775)) (node (node (lf 4093878293) (lf 16712016057) (lf 4093878293) (lf 4093878293)) (node (lf 101167217803412) (lf 3359091) (lf 101167217803412) (lf 101167217803412)) (lf 1053962173263995074) (lf 9445746396616225063072)) (node (node (lf 3422871587) (lf 141304224555201) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187765) (lf 117659824472116) (lf 106115557187765) (lf 106115557187765)) (lf 1008921229322191048) (lf 62129454227529))) (node (node (node (lf 1433759) (lf 130307900350669) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 3178801) (lf 58827831861283) (lf 58827831861283)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (lf 122610245001371)) (node (node (lf 10330428900450345582600) (lf 132507192107217) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737416622121) (lf 3539287) (lf 35737416622121) (lf 35737416622121)) (lf 57729796874311) (lf 123710025195735)) (node (node (lf 2214846491) (lf 8255135803) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703129) (lf 3473789) (lf 106115288703129) (lf 106115288703129)) (lf 14832771277) (lf 13134568226422340206660)) (node (node (lf 10773348923201055662114) (lf 3326211) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7084401006900703232156) (lf 1835104) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1531274456545771588) (lf 132506789404873))) (node (node (node (lf 10403111059) (lf 9298240007367613317292) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 3522875) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 55530505150531) (lf 131956697071716) (lf 55530505150531) (lf 55530505150531)) (lf 68725718605853)) (node (node (lf 7969714099905612644488) (lf 132506789224625) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 3514795) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 9371954918371161194654)) (node (node (lf 14966579355) (lf 139104060407996) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399019) (lf 116558433779736) (lf 34638710399019) (lf 34638710399019)) (lf 7449862223) (lf 57731273482311)) (node (node (lf 1368103) (lf 3293453) (lf 1368103) (lf 1368103)) (node (lf 106115691405487) (lf 128655343566906) (lf 106115691405487) (lf 106115691405487)) (lf 52232641470535) (lf 9150666052579048063144))) (node (node (node (lf 117110136283283) (lf 140203907735787) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 3162439) (lf 15906218155) (lf 15906218155)) (node (lf 125907840344261) (lf 138555109113976) (lf 125907840344261) (lf 125907840344261)) (lf 121510733455517)) (node (node (lf 120409073885339) (lf 2040039) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579237) (lf 3359083) (lf 31339638579237) (lf 31339638579237)) (lf 12175256455500821782594) (lf 123710025179345)) (node (node (lf 123705863954585) (lf 17114587327) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (lf 53331750395977) (lf 16040911015)) (node (node (lf 31339370061861) (lf 3326231) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356162593) (lf 139650862661696) (lf 35738356162593) (lf 35738356162593)) (lf 119311441764505) (lf 131407546245323))))) (node (node (node (node (node (lf 548899) (lf 130857723322538) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582308) (lf 3522841) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11806208975238779502624) (lf 125357748158536) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 119311441666201)) (node (node (lf 810733705035423890) (lf 132507192058031) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 3408201) (lf 15906218149) (lf 15906218149)) (lf 1026937276696404162) (lf 123709890928797)) (node (node (lf 837756402579759250) (lf 139654621610198) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286613) (lf 3309933) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 141302345490593)) (node (node (lf 123708011454617) (lf 141304359002337) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504349) (lf 126455112319016) (lf 33539064504349) (lf 33539064504349)) (lf 12396716465226540220488) (lf 62129454243941))) (node (node (node (lf 630813) (lf 68727060930637) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 3375401) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557105825) (lf 139652204838996) (lf 106115557105825) (lf 106115557105825)) (lf 1794139)) (node (node (lf 117658348609682) (lf 62129856946225) (lf 117658348609682) (lf 117658348609682)) (node (lf 12819243183) (lf 3375445) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 10537361557) (lf 136904835801273) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 3539315) (lf 35737953542169) (lf 35737953542169)) (lf 5436448837) (lf 7181492323)) (node (node (lf 11476983971) (lf 9482770506747171700960) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665309) (lf 128654940913716) (lf 103916399665309) (lf 103916399665309)) (lf 6107603027) (lf 66528037642313))) (node (node (node (lf 1543675923) (lf 132507057823949) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 3391797) (lf 129204361732267) (lf 129204361732267)) (node (lf 6644359235) (lf 138553095848026) (lf 6644359235) (lf 6644359235)) (lf 120960977551514)) (node (node (lf 101715631349911) (lf 141303419363537) (lf 101715631349911) (lf 101715631349911)) (node (lf 62126769446957) (lf 3178845) (lf 62126769446957) (lf 62126769446957)) (lf 12101532530700077006856) (lf 140202833862871)) (node (node (lf 4228112411) (lf 1711436586065690684) (lf 4228112411) (lf 4228112411)) (node (lf 106115288604825) (lf 3408255) (lf 106115288604825) (lf 106115288604825)) (lf 8707854109071898132676) (lf 130307766132933)) (node (node (lf 125905692565667) (lf 3547567) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808193998979228) (lf 2031736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 121510599237829) (lf 136905372803301))) (node (node (node (lf 29139004497941) (lf 62129856897103) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 3350935) (lf 7315234859) (lf 7315234859)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (lf 68725987057693)) (node (node (lf 1269787) (lf 9445818464107209818288) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328744) (lf 3424613) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560226109437932765320) (lf 53332690051105)) (node (node (lf 1318945) (lf 1720444884832075838) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 126454038577176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040730831) (lf 13208364209916567371846)) (node (node (lf 96218610196643) (lf 3260687) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551866543) (lf 109964048269376) (lf 140200551866543) (lf 140200551866543)) (lf 1540282755446259734) (lf 1925227)))) (node (node (node (node (lf 1597603) (lf 1941613) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 3277083) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421873) (lf 136352864600136) (lf 106115691421873) (lf 106115691421873)) (lf 136903762026697)) (node (node (lf 954862087519273109) (lf 131407411994799) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 3539273) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 139103053717661)) (node (node (lf 2214830107) (lf 991288) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 3375473) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416439491) (lf 123709622460577)) (node (node (lf 1008911880453079192) (lf 141304358904001) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221977645) (lf 138549740404776) (lf 35738221977645) (lf 35738221977645)) (lf 123709085573321) (lf 66528037642343))) (node (node (node (lf 1679517) (lf 110016382146554406048989228) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 3522857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197630113) (lf 126458199326806) (lf 141300197630113) (lf 141300197630113)) (lf 104576584825608357357961290)) (node (node (lf 31337759301653) (lf 13577312605488510992464) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040452267) (lf 3490133) (lf 16040452267) (lf 16040452267)) (lf 1035941177416278210) (lf 69825364451415)) (node (node (lf 12684894365) (lf 8389615707) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 3187075) (lf 66524279119897) (lf 66524279119897)) (lf 7315497029) (lf 7181459491)) (node (node (lf 55528088969251) (lf 9482770504547611443392) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138605) (lf 139650057355316) (lf 106115557138605) (lf 106115557138605)) (lf 5839151171) (lf 108807751488355205487820872))) (node (node (node (lf 1812127763) (lf 139104127590605) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 3522869) (lf 102816082649251) (lf 102816082649251)) (node (lf 13624713411) (lf 128657893703776) (lf 13624713411) (lf 13624713411)) (lf 53332555817037)) (node (node (lf 101715631349909) (lf 132507057856721) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333678124) (lf 3211615) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035271) (lf 122610245099727)) (node (node (lf 6375858207) (lf 141304224653533) (lf 6375858207) (lf 6375858207)) (node (lf 864792845361676440) (lf 3539327) (lf 864792845361676440) (lf 864792845361676440)) (lf 6376005711) (lf 129757943210180)) (node (node (lf 125906229469349) (lf 3227913) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956091) (lf 109963645616186) (lf 69823350956091) (lf 69823350956091)) (lf 120960776315076) (lf 136904835899561))) (node (node (node (lf 10182836931263069331474) (lf 69826438324327) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 3522881) (lf 4094009381) (lf 4094009381)) (node (lf 112713432342723) (lf 131957099724906) (lf 112713432342723) (lf 112713432342723)) (lf 105181121531399715726917660)) (node (node (lf 10404224882845128286226) (lf 1007699) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857203) (lf 3359079) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 1585320401457348640)) (node (node (lf 53330676293657) (lf 14093884496544365527102) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399583387) (lf 138548666662936) (lf 103916399583387) (lf 103916399583387)) (lf 14966972615) (lf 13208364209366475784230)) (node (node (lf 95668787273890) (lf 3227925) (lf 95668787273890) (lf 95668787273890)) (node (lf 1144019871287689374) (lf 123158187999296) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 122609976533143) (lf 61030076801099)))) (node (node (node (node (lf 145138219417609) (lf 68726792478821) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104984289447) (lf 3277089) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691389089) (lf 119860995244116) (lf 106115691389089) (lf 106115691389089)) (lf 123709622395033)) (node (node (lf 1252017190694215698) (lf 9372026984762366017710) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3154468903) (lf 3260747) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 9298154428528259072156)) (node (node (lf 2214830101) (lf 17249018073) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 3482023) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 9445746397716005191840)) (node (node (lf 2885984291) (lf 141304224751809) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 105565196386356) (lf 68723570810925) (lf 68723570810925)) (lf 132505178579145) (lf 66527500754985))) (node (node (node (lf 647199) (lf 132507057873101) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 3260715) (lf 32438613270563) (lf 32438613270563)) (node (lf 9445602264933595480224) (lf 138552827412566) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 122610379350219)) (node (node (lf 10330428900450345598996) (lf 13577312604388730732592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715651750) (lf 3424599) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 69825364418591)) (node (node (lf 14832607389) (lf 8523833403) (lf 14832607389) (lf 14832607389)) (node (lf 66524279021593) (lf 3391869) (lf 66524279021593) (lf 66524279021593)) (lf 14832738507) (lf 59930162520101)) (node (node (lf 55528894308389) (lf 3219847) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 1736788) (lf 139101174472861) (lf 139101174472861)) (lf 1744981) (lf 128108608659657))) (node (node (node (lf 5570256915) (lf 8855504637150434525356) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 3391803) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 46734143692867) (lf 139653010145376) (lf 46734143692867) (lf 46734143692867)) (lf 68725718605909)) (node (node (lf 101715631349897) (lf 132507057660081) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 3408225) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 140202699612319)) (node (node (lf 14966595743) (lf 140754468831452) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120665752) (lf 102264782405656) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7449731147) (lf 129757741613220)) (node (node (lf 1026919682362613922) (lf 3195149) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216705567) (lf 123157785346106) (lf 69823216705567) (lf 69823216705567)) (lf 120960574849172) (lf 132506789159081))) (node (node (node (lf 117108257235091) (lf 69826438291503) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 3195205) (lf 11879686315) (lf 11879686315)) (node (lf 125907840311491) (lf 136355548954736) (lf 125907840311491) (lf 125907840311491)) (lf 123709890977949)) (node (node (lf 120407194837147) (lf 679987) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 3506535) (lf 3959840787) (lf 3959840787)) (lf 50033081278531) (lf 123710025212113)) (node (node (lf 106113677910173) (lf 141304358756543) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844155546) (lf 102265856147496) (lf 855787295844155546) (lf 855787295844155546)) (lf 1712209) (lf 15638257831)) (node (node (lf 1384489) (lf 3211543) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (lf 123709622509781) (lf 109411845445267746617638954)))) (node (node (node (node (lf 11275534473) (lf 68726792478765) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 3162407) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744801) (lf 128657088397396) (lf 141300197744801) (lf 141300197744801)) (lf 8265118743802991411352)) (node (node (lf 118208171548823) (lf 9372022478413690945710) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 3178833) (lf 7449468967) (lf 7449468967)) (lf 12027736546106405347394) (lf 69825498701915)) (node (node (lf 6241361941) (lf 16711884985) (lf 6241361941) (lf 6241361941)) (node (lf 103366241058964) (lf 3391859) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 6913040483)) (node (node (lf 3422904355) (lf 141303956250849) (lf 3422904355) (lf 3422904355)) (node (lf 106115557187757) (lf 119858847760436) (lf 106115557187757) (lf 106115557187757)) (lf 1080978823360118984) (lf 62129454227497))) (node (node (node (lf 1695903) (lf 130307900350637) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3211569) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (lf 122060556427466)) (node (node (lf 88520954929301) (lf 132507192107185) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 3359067) (lf 62125695688745) (lf 62125695688745)) (lf 57729796874309) (lf 123710025195727)) (node (node (lf 2214846487) (lf 114248139091603012690067514) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 3506557) (lf 136902151184565) (lf 136902151184565)) (lf 15906513101) (lf 13134568226422340206628)) (node (node (lf 95119098552483) (lf 3350935) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401697964) (lf 1867876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1531274456545771540) (lf 132506789404841))) (node (node (node (lf 84672462880915) (lf 1957999) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 3277117) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 55531042021443) (lf 136354743648356) (lf 55531042021443) (lf 55531042021443)) (lf 53332555767885)) (node (node (lf 7969822190145161576596) (lf 141303419117745) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030833321) (lf 3162467) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 9371954918370892693662)) (node (node (lf 12819095703) (lf 1153060608667254972) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399003) (lf 117657945423896) (lf 34638710399003) (lf 34638710399003)) (lf 100949364644900102929465414) (lf 61029942616135)) (node (node (lf 56627600613411) (lf 3326221) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405471) (lf 131953878499386) (lf 106115691405471) (lf 106115691405471)) (lf 52232641372183) (lf 8855486620552901755048))) (node (node (node (lf 99516339658901) (lf 132507192090831) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 3211591) (lf 11879686309) (lf 11879686309)) (node (lf 125908377215173) (lf 139654620758136) (lf 125908377215173) (lf 125908377215173)) (lf 139103053766861)) (node (node (lf 102815008776339) (lf 2040023) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 3391851) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 141302345490649)) (node (node (lf 123708011454623) (lf 140203773386943) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 117659019165736) (lf 35738222026805) (lf 35738222026805)) (lf 62127843418185) (lf 131407143297191)) (node (node (lf 57727649128485) (lf 3375385) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010401) (lf 116561655005256) (lf 35738222010401) (lf 35738222010401)) (lf 123709622509769) (lf 131407546245291))))) (node (node (node (node (node (lf 141841429446674) (lf 1071986469458493610) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826474012186542088) (lf 3162395) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11806208975238511067168) (lf 126457259802696) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 123709622493385)) (node (node (lf 954848893111279762) (lf 140203907735759) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906349229) (lf 3424585) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 139103322218701)) (node (node (lf 981871590655615122) (lf 2039929) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 3342701) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 864779649745649816) (lf 141304359002305) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570860085) (lf 128654135607336) (lf 68723570860085) (lf 68723570860085)) (lf 12396716473473078771788) (lf 66527500755045))) (node (node (node (lf 630829) (lf 68727060930605) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 3408169) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728433) (lf 119861129461846) (lf 141300197728433) (lf 141300197728433)) (lf 52233044189211)) (node (node (lf 1253401) (lf 62129856913489) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 3391829) (lf 16040468655) (lf 16040468655)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 12684861595) (lf 1153058409375531192) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 3252619) (lf 66524816023605) (lf 66524816023605)) (lf 6241787981) (lf 6913024067)) (node (node (lf 93469629776035) (lf 9482770506747171700928) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021045) (lf 131953475846196) (lf 139100906021045) (lf 139100906021045)) (lf 5704933443) (lf 66528037642281))) (node (node (node (lf 1812111379) (lf 132507057823917) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3424565) (lf 102815948431523) (lf 102815948431523)) (node (lf 6644392003) (lf 139652607492186) (lf 6644392003) (lf 6644392003)) (lf 122060489179290)) (node (node (lf 119307817394327) (lf 141303419363505) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446953) (lf 3195229) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 123710025162911)) (node (node (lf 6375596059) (lf 1711436586065559612) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184553) (lf 3441023) (lf 136902151184553) (lf 136902151184553)) (lf 1695823) (lf 130307766132901)) (node (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 2064508) (lf 1564735) (lf 1564735)) (lf 121510599237781) (lf 132506789388489))) (node (node (node (lf 46731190542357) (lf 62129856897071) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 3375425) (lf 3288703013) (lf 3288703013)) (node (lf 11953868503918762827842) (lf 136354877866086) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 68725718556749)) (node (node (lf 50031738724379) (lf 9445818464106941382832) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880044) (lf 3457381) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262138234951729288) (lf 53332689952801)) (node (node (lf 53330676293663) (lf 1720444884831944766) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178115550791936065562) (lf 128653061865496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 13893198023) (lf 13208364209916567371814)) (node (node (lf 127004935774371) (lf 3293455) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551866527) (lf 116561118134336) (lf 140200551866527) (lf 140200551866527)) (lf 12617996332616565440534) (lf 61030211084331)))) (node (node (node (node (lf 13020446866) (lf 62129722712165) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335525) (lf 3490077) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691421857) (lf 138551887888456) (lf 106115691421857) (lf 106115691421857)) (lf 119311307448473)) (node (node (lf 1237015) (lf 140203773485263) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 3162443) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 9298167940976811344076)) (node (node (lf 1946378261) (lf 8121024568) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 3408241) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 141302345375905)) (node (node (lf 1008911880453062808) (lf 141304358772929) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723839311925) (lf 139649252048936) (lf 68723839311925) (lf 68723839311925)) (lf 132505178595529) (lf 62129454243913))) (node (node (node (lf 1679533) (lf 110016824868412175078228012) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 3162411) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7121298999747529801888) (lf 128657222615126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 104575551798932480008470554)) (node (node (lf 31338296188951) (lf 13577312605488510992432) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226791) (lf 3539285) (lf 12819226791) (lf 12819226791)) (lf 1035945575462789314) (lf 69825364451407)) (node (node (lf 14832378013) (lf 8389615675) (lf 14832378013) (lf 14832378013)) (node (lf 35737953443865) (lf 3195259) (lf 35737953443865) (lf 35737953443865)) (lf 7315628109) (lf 106993846205060452603936802)) (node (node (lf 55528894275619) (lf 3162371) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138589) (lf 1523770) (lf 106115557138589) (lf 106115557138589)) (lf 5839151123) (lf 108807751488355205353373736))) (node (node (node (lf 3422740499) (lf 139104127590573) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 3227961) (lf 129204361715875) (lf 129204361715875)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (lf 68725987057755)) (node (node (lf 119307817394325) (lf 132507057856689) (lf 119307817394325) (lf 119307817394325)) (node (lf 97318524526761) (lf 3318163) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 140202699612375)) (node (node (lf 10805829787) (lf 141304224653501) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120764072) (lf 92369177608216) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 7449747535) (lf 129757943210148)) (node (node (lf 125906229502117) (lf 3293449) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956079) (lf 116560715481146) (lf 69823350956079) (lf 69823350956079)) (lf 990910679573102740) (lf 128108474212521))) (node (node (node (lf 10182981046451145187346) (lf 69826438324303) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 3547567) (lf 7315234853) (lf 7315234853)) (node (lf 117111478853827) (lf 136355146301546) (lf 117111478853827) (lf 117111478853827)) (lf 123709890978005)) (node (node (lf 10404368998033204142098) (lf 1007667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187619) (lf 3408231) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 12986944728738600452128)) (node (node (lf 10625612834976808796184) (lf 17249067247) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105015911211163) (lf 139648178307096) (lf 105015911211163) (lf 105015911211163)) (lf 16040714439) (lf 16040927463)) (node (node (lf 126455112851618) (lf 3277077) (lf 126455112851618) (lf 126455112851618)) (node (lf 9371810785588751483038) (lf 125357211287616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 14967038103) (lf 61030076801067)))) (node (node (node (node (lf 145140366901257) (lf 59930565189709) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335497) (lf 3293473) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744825) (lf 123159530176596) (lf 141300197744825) (lf 141300197744825)) (lf 136904298930329)) (node (node (lf 1252047977422446610) (lf 8855513644349823500462) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4228243499) (lf 3293515) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 4093911069) (lf 17249018041) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524836) (lf 3506545) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 9445746397716005126304)) (node (node (lf 6644080675) (lf 141304224686305) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810909) (lf 109963242962996) (lf 68723570810909) (lf 68723570810909)) (lf 132506252353741) (lf 57731273269289))) (node (node (node (lf 647215) (lf 132507057873069) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 3309867) (lf 58827831877675) (lf 58827831877675)) (node (lf 9445602264933327044768) (lf 139652339056726) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 122610379350171)) (node (node (lf 10330428896601853558792) (lf 132507192107241) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450033) (lf 3473751) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 105784551419033653416149022)) (node (node (lf 8117414157133615939732) (lf 8255266907) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11511308769138242289688) (lf 3416479) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15906480331) (lf 59930430971973)) (node (node (lf 55528894341157) (lf 3227907) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 1753174) (lf 139100905971885) (lf 139100905971885)) (lf 51132995624981) (lf 128108608659625))) (node (node (node (lf 10134659219) (lf 9298240007368015970476) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3440955) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 55530236715075) (lf 126459138850916) (lf 55530236715075) (lf 55530236715075)) (lf 51133398294557)) (node (node (lf 119309428072601) (lf 141303419314385) (lf 119309428072601) (lf 119309428072601)) (node (lf 132503030849705) (lf 3440993) (lf 132503030849705) (lf 132503030849705)) (lf 114912455598217) (lf 9371954918371161194702)) (node (node (lf 10671579287) (lf 140754468831420) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 105563317338136) (lf 1531963) (lf 1531963)) (lf 6375989319) (lf 1892455)) (node (node (lf 1026919682631049378) (lf 3244301) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11732417495893935505438) (lf 125356808634426) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 990910679573102740) (lf 136904835670185))) (node (node (node (lf 99516339626131) (lf 110620845065368920025317422) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 3227973) (lf 11611234469) (lf 11611234469)) (node (lf 125908377182403) (lf 138554572243056) (lf 125908377182403) (lf 125908377182403)) (lf 121510733455565)) (node (node (lf 102814874558611) (lf 1666398938913718322) (lf 102814874558611) (lf 102814874558611)) (node (lf 11289668610479358230546) (lf 3539303) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 123705863954589) (lf 17114718431) (lf 123705863954589) (lf 123705863954589)) (node (lf 103366643761306) (lf 105564391079976) (lf 103366643761306) (lf 103366643761306)) (lf 53331750412361) (lf 128108608413863)) (node (node (lf 26940786663461) (lf 3227927) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260921) (lf 136352327729216) (lf 35738356260921) (lf 35738356260921)) (lf 119311441764553) (lf 109412288167125515646877738)))) (node (node (node (node (lf 13423018121) (lf 68727060930661) (lf 13423018121) (lf 13423018121)) (node (lf 128104984289445) (lf 3211559) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557171377) (lf 131955623329876) (lf 106115557171377) (lf 106115557171377)) (lf 9150593986187843240088)) (node (node (lf 86871620378770) (lf 1974385) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449600047) (lf 3211601) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 6241624093) (lf 141303956185305) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 3424627) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 7181475939)) (node (node (lf 6644129827) (lf 141303956250817) (lf 6644129827) (lf 6644129827)) (node (lf 106115557187741) (lf 123157382692916) (lf 106115557187741) (lf 106115557187741)) (lf 1080987069898670284) (lf 66527500738633))) (node (node (node (lf 1695919) (lf 139104127639757) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 3309873) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 6644342851) (lf 128657491050586) (lf 6644342851) (lf 6644342851)) (lf 999920078253801626)) (node (node (lf 84122774184073) (lf 141303419363561) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446959) (lf 3391835) (lf 62126769446959) (lf 62126769446959)) (lf 12101532530700077023300) (lf 140202833862875)) (node (node (lf 4228128799) (lf 2072701) (lf 4228128799) (lf 4228128799)) (node (lf 101716973658265) (lf 3539325) (lf 101716973658265) (lf 101716973658265)) (lf 14832738501) (lf 13134550210374361710628)) (node (node (lf 99517145063587) (lf 3449251) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697948) (lf 1884262) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1531270608053633044) (lf 136904835915977))) (node (node (node (lf 1220629) (lf 62129856929895) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3162431) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 138553766936676) (lf 46734412161093) (lf 46734412161093)) (lf 68725987057749)) (node (node (lf 7969822186296669536392) (lf 9445818464107210014928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 3195235) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013001) (lf 9371950412022486253726)) (node (node (lf 14966579351) (lf 2089087) (lf 14966579351) (lf 14966579351)) (node (lf 34638576115739) (lf 119856968712216) (lf 34638576115739) (lf 34638576115739)) (lf 14027448523) (lf 61029808365639)) (node (node (lf 56628003282983) (lf 3162383) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117051) (lf 136351925076026) (lf 140200686117051) (lf 140200686117051)) (lf 1540282755446358086) (lf 9150634525732254580904))) (node (node (node (lf 117108525703317) (lf 132507192090799) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 3227975) (lf 12685025453) (lf 12685025453)) (node (lf 125908377247941) (lf 139654889193596) (lf 125908377247941) (lf 125908377247941)) (lf 139103053766813)) (node (node (lf 120407194820755) (lf 2089191) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 3441003) (lf 33538661834773) (lf 33538661834773)) (lf 12175328519692063703115) (lf 123710025179297)) (node (node (lf 106113677893785) (lf 1153061708313116862) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026797) (lf 119858042454056) (lf 35738222026797) (lf 35738222026797)) (lf 62128917192781) (lf 15503777959)) (node (node (lf 31338833158153) (lf 3408153) (lf 31338833158153) (lf 31338833158153)) (node (lf 35737953509409) (lf 117661166649416) (lf 35737953509409) (lf 35737953509409)) (lf 136904298930391) (lf 130307900137643))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242272cc86d0ecd395e3d089089cab118439d4e538b5a26ba728c6990c79393e198890e9c9b20344ad4e4b8cc2169c2d48cc29c9324ac40a89449c8f26444aa4e4586422432721c71f101e1e6439d4ce7800e287c4d9cb31136526d64da845d19cd334666880389c831fe43f9852309f538fe03283089ae301a46b84e3d8b8e0c7271dc32705da0df41834e398d3219024e9c9d3005138de2d18e3580d216f2719c4630e7538c617889ae9c5f0f1c1b849b19aa21cea4d7c9b1135d38b624a85de9c572cf46a985bc9c530e3c4a34e2780d20c22585c4630e762b9c2dd4877807221dc4f38acf161508ee11b823b0c6218b407380eb09f213cc6614969879a25a2547cb2d151d0efe2268533090d0ef61df802b077935a64cc8e251aaa21246b44e2592b2255c3468dac9b5f165c6d74d55876a3552711c53d0a721d3270fce1f0d0e21344aa4e1f9ad6387a710c1830d121c5270fc95512ae1a246aa4e1d9a12145270dc54300621a2442c4e198a7e120270bcc490bfe30aa301c603180617fc5ff46038c06184c6144e158a7e121a702ce051c2a2de43ce8c049c2b1ea43cd8b829c2730ac3c28c2c9c0b381462d4e0f9c1621344278e0e9c23382c42588491c1f2bec0188e0d876a2562705c95512ae0ecc57d4e098652004c05d4e07986e17e46124e0598161e8c5c44e0399c2301c3d18b8499c31e243c58b7895f719fc67049c78ad6157c473462b938e2bec58d87f10c5623da700c8870b1e239a6ffc345030a03826fec6150e3137ee1d883189bc31a644b34a459bc229126c6c12f0a8636326fcc2e1086137de193890c9beb23a46f9c2a711bd37c60f2822c95132c545444def901a1d326f6c283006137ae5708863138e2d044b64de99286379e69f8b329bcb218c6c84de3901a22c26f0cb37144d377e3518da31bbb34dc2ef4ab596522ad26edccef0bbd2ac65a18ab09bb30a0c18d4dd79a5a2b82530c03907ae27945848a609bab212c1db89569ba712543b24dd1865a24326e7c1cd0f9220c43a749f393e62cb45084d958a9a36526e6c5cb0639372e19c8d7a9abb0ce46ae4dc987360c5a4f4c33905c210ba4dec039137a27a26e3c38706c537166db89629b872bb45a18a82954f2a9c59b8ad49b8321cc4b14dbf874e256a6dec10306f136ee1d089589b7321140184a2d938a28b2514cb29145136de69f8ae09b6b35446944db388fa1d326d8c84911d136be42288e89b5b21246c64dab937e291a6d4c9bf1551369e4318da58e3a1d926d1c6a312cd36864b18d9f9a7e2b4a6cecd9313fd366e157804093872ab44a389c3167933966728b409b33364c5344d978de236562a789629b272cdc5224d919a7e25926c7ca8515c72cdc5714d8d909600c2501cadb1405362e1bd83729b1311e42e64a07965a281a6c3c16107e136164b3855b12c9360e01c80ef13c228265988a089b030ec44ac4d7f8bbe15644b14d7d938e2d044b34d7b85c210da6bcc3a706e535de23f85d51aeb0c543aa4d7388fe00c26b8c5a30b7d28ae1c08946938327045154d6f91ee290c5a18b1a9adb1b3428886469ad7213c0184d698d16255259acb371669359e69f8a429acb0f7c6584d638d3a259a6b0c795121d357e3c3890e9abb0b8421c4d5b86720c5a6acc5130c8d355e3378640949b27145264d55876600c26a9c9c3155935462df8ae795ce2c545554d4f861635365568d4b95b6292a6a4ca851a8f2cdc5534d4599e629226a1c3391a8307341144d3f96862d0269ec64f128d28865938a209a770d84529c9c714a52a2e4e18a8a9a7320e44ab4d37956a2ca45a34d3593c629fe5938a7e8d5716ac35584990bbd34ce324862c8d8b263c2fe86c50e3134c65068a35961228d2697c2ed070e0c1a696cb4315d934ae29f80309a53118c39f4d278e3a1cf2692c07b0ba1348e1d680309a1314d46844d21851a08f268fca8f165a29ca68ec7530e9e150442380309a371d4c3a7854109013466129880a9a2f1c7c40787f29a2b1c7c40a87f09a272d0c57d4d118a6e09ec0184d0f90be312a686c5370c89342e31e8d098a6e2552683c101008134161f383e50081340e47f8c989a032d840348b9e95e72c545794ca7994e001a67fc36f0c8d33f602f85bc99f70dcc67cc1610c8133de0078cf582061902679c9c115cd33c623185ba99df33945584ced8a86200a675c96f12ad33a636a86d30081339e4d9800699cb271c5524ce38eaa1d343e681d09983001c0db8cc099c319f40184cdf87ca0de266ec3ab196d336e402880b050e336629b803099af0abc0d34cd58a1600c2669c88f008133464f08ccf805226d44ea4ccd90be1d9a665c9b100c626be4d780069993144c4044cc7864e242a662c06b1987001c660c029135e2cb44e94cbd997a277a65fca8f197b2cb454e4cbb806232e613d8370996f210441f8030996b1444659c6d30c7932c61cd8372995f207c656c38f128932ae24f8ca98a1a1142653c03913662cc44f04ca593c200e24dfc9bf1671328e226880299431e644854c9f8102174a64ecbf1193732545fa4c999786325e5df8c958f1a2422649cba30f1a2e9a647cc8f190d32461938bb0991f32240e68c8d9762322e1988b7299130c8418b8c8797620c9c5c84c8599063174633878518e9320e6418c570f1a316a641c7870f323192640c1250061) (q (ReplayFast.packedGroup 6 0x112217bca4105ed09ce51c82728243283c090403993ce00e24ecc9e5007100a64ee802893af275c01449bb93b200a2003c9bb000d26e64dc8006936f26dc00350138a8600c211dc93904753c063c28f009b8b24c46e24e898f463a2278ec71d1e392c2e3c48b0aa02324346284efb8f1e3bea708c9991c21403e49a89689f330d2c7cc4f578f0a3d5a7c4c34b1f113a6e3c58e9a9c43266c710500d925232b2805c92912c934564958d149f2709dc7c94f9b932a3e6a7b1c33d1b91348619c8f6284c309846904f1f8a663c7a804c1bf0392095a803c27505cd401641d874ea00705b41928402a00304d434b8fff805e0f127fcc9991ff13ff600d80e09ff7144431e4ff987423fde6c684389feb0e847384ff38e2e1c440c286209fe32d044b24fef8a22200a7f6c17f08713fae2b8856311cd3fa6470856511d13f9e25b88ac9fcb144444588029fc714442b94fe19b3e1bc2580cb1516013f7e07d86409fbb14dc3214fdb8036038a7eccd3f1ced3f5e3ff8644948f2ca45234fbb83961d3a57ecb3715f92786091843293ab24a47de886f0072278459889d51f76207440d80289fab090c15a4fd39076200c299874c9fa304a41b94fcf82b60dca7e6c5ab18253f2e2cb87169f93018405a4d8d92ae36344ac4fc7906a20dc0184fc5996e255a7e1c24b06e1277e4ef80389f8309ec12b4ea3892a3a8a7dfc50b100511ae26184c5087611aa7dec665072e251a7ddc94512860e5c1ca866300513ee635489669f6f01941cb83089f6b047418449db80522b3c4ed4fb392563ec640889449f5f193c60a4fad8e1a23a27d5c8e10a7a239a7d4c5811d6e3c3a7d3c155086d3e9659a8ab29ebf3d7c4564fa3830610d27d0c92912893e7e4e589b39366001a53bcb2714ed3e7654f8a75966229d27cdc3a112ad3e663eb8f978c32249a7cac059024a022a7c9c1a303ad3e4600d80d89f1f15d424584e89f1b06941b84f8b968222ba7c4c01b0c3203827c3c92d0c9e250a7c2c27706e13e0e4818c1a9f0311ec3a84f7f8b261c4a7bec86d12c532f62c28cbd00713dee12983709ef311c43a64f7786f610c27bac39b08653dce47e8c129ed3122c7b44f71829e048c0c44f6f82fa04040b14f6d9d9e2ff27b5c12306e53da62ba84e29d6b22b4576ceb515d93d9e2d58c149ecb268c2cc88e69ec707346e44f61915e3d7e4a28f5d966a2c3a7adc47b0e993d661bc8371024e336a6dcc03913be2722429c8471b712146428802f10a529ee5968a7a9eaf1c7443187669eab1e7473e4f5392ca3d461e68bb09e9f00b401588549e9b19e44ac83ed8c8218f414381271a1200c21f5c3ed00760faa7a5cb3915ae19944a381170dd93d2635a89669e8f23bc4798eff12c93d165c08c4f18aa2f5416383cd08013d0e15682569e831a3434580309e7f1a1c34480309e7b1a84378854b0bbd3cee016802f07753ce62c0885f0f1e20444564f3786360c5c09880869e6b2f6c1c08bf29e6714f42cd4b0b8e3a2c2a58ecb1d11ed3cc60e0874e9b1f363c2604f2f85ae22244734f2d979e2f345e98f2b8b4a33c2794c2ed175d3c9e2fc85d09e4306d47908e9a9e4b1c7438f8c629e47049c32249df965a277a790cd45060d3c7e22685169e3b1d946eb873a9e3704c46d64e8591ee3a142ef4f19807202544f28b0913f13c5e17683069e2b16ec573873e9a931e1423184bf1a9216ea789c0a91ce53c46495881512853c3e4948e629e1b24a44a14f0b858e22d2784c7850e753c1e40f84631e0b250c781cda90b752aa65948aa88bbb17742614ae596522b92500cb2914013bfe77f8b489d331c743c58e989e0324a440f8da71d72250a543cb29150d3bfe57987649dfb24c44b24efb8e3a207c7194ef990ba201277bc1b506153bd624a8ef38bbe1d94778caf3156d3bbe3c28da71d16259a776ce8b12c53bae3cc89089dd32d244598b13962a2c4a773c78f1ba53b962c084be9dc7244c4ab4ee191f6226a76fc4951dbb3a3475d85de9db714544044d4b839a1edc3a94aad955a352c1844ed9879a259276bc80f1da13b5643184951da737744b14ed18e3e1cf24f1c9e300713b3e3c989089d9b1ec43a64ecb89761baa764c3c7085d3b1e6cf86ec9d8b1bcc56ccadb15b13b0e4958811128539ae00581031cd5323e190842f191d3b0640f873a9d7f3aec3764ebd925e0e1c4a34a2b925e28aa75dcab115a53ae66968b329d6f22b45a0cb411d6b2d0c5864eb39136200a758c08101c53abe6f389469d5b250c755cde712c53aa637689471d4f2cd456a4ea590be3a8e39287649d3b017c74e4ea180f60c7274fc34f01020d5274ec4530ba53a6e0da8d269d3306d439f4e77926239da74bc1f7115d3a566968aa49a6b34d401c4e938f4a2422748c16d0dd93a3e034830a9d1b16043754e8b968e2bc65948af09d1306d41838d451a513a1e5a58d530b753a165598b3716393a0e2d1849508c6177c67785ba9d030dec4a34ddb9bb639ca73fc7ab121d39f616388ae9cf719244aa4e798b4616ea73bc86112c5371638f880f10c2371439e4e758f3e2422739c5a30b7939c633989589cdf145c31e4e6d86662432735c5170c8d39a61e68d629ccf260c4ab4a6d930625524e2c9c514d9399643687649cc71a8c4b149bf937e2b92730c5811159397e3c389089cbb12543b44e5b8f06) (ReplayFast.packedGroup 6 0x1c7c86390bf18e62c7c191837d1b2625545348833080243261638c78a18f1c8c39081b505da16ac6d18b47168a291c55a8a550bc225641bd830d1e2e0d8c022832901d243164d989f50129419e0da82ed0b5616d484f906713ce28e455e8e8515a6290c5388a9b168a2c7c2f08bc906bb05241e989630ab227644ef89ef142a430c31886ed01ce0d72861c2ed0ca219344e98383061a3c5c022832900dd419e38e9067218323ec63450678e3e419c6c98b1f217a42fe63990b917f542f685e8f5086bb0d740b783291e2d419e5a2871f17920d5c83390bda1722f0285dc3d312c6156469a849ca1734274346868b216f32dc85acd5512ad428655c8631214218b2859cad90bbe42c653d86eaa15f30cc5be9069173542b65b88e57175142ae5bf9069188542a623490a3800e29e253dc4450a9616f42dd8063096e149453d4f2d85da2af24f9d08311f241844f98bd5179e2f8c5eb8b9317a62f4432590650b4a428c6a38ab91e5a16ec73986310c5a12d422e806b00c642845388ab116962b4c4b389630dda04fc2aa829f214f41d407650a18bbe17848508143157a03b417790a5936e282a851cbcf17aa2f4c2d290650c962acc56a8b450bbe178437586ed12ce258c2a5813d053e26f44ec8a8115462834852863115822aa479685bb214612d423288630b09429609e804d021a03b2851cbcf17a616945ea864b1e5a16ec25a845d093927ce84f89f31721428638e8723211d427e49a893b188d27ce4f98bb48a47154484784fd0f4611842918742a13b25544ac83b5196d27ce4f98bbc94f711a45398a7b135e1ca424e509b8bbe17842a884b70dd62b4c69f896721330f4c78c49f3977227cc5b9509791f62e12848cabd168927ce8308bb713e62eea846cd0908a2150429f8954a0ff23ec62549f38b4a0bb4325909115662b542ef85e10dd61bb42a5813d20fe0c8c19489f30c622b04554908d141d27ce09e80e701d605bc4f98094a0ff152c0da85a5212e1c84391908d154a2abc5378a4d0c6218b478b80e701d6147c83f508d8e461c8438e85bb1ce6118c031908ca12f06d42d282ed141e28e447b8ac11aa62934318862d1ce62c7c78b80e70a3e01a41c1909582de424e4dd8a14a123192c2d282ed1a8e364c55c8abd0b7639cc58f86310c5a1c7439087230e3e118c232806b00d2018c074908f0bbe2ac456986eb0dda15240b784fd152a2852847c551211b1274845c0071501422647d8c2ca10f0bb46a38d93157a0c2c78b87210e4601ac0318383135e274c842c65d08ca16ea841d06d178942064db8a92a0ff0e0c661507d942205ba83dc5a50c961bac3768d9513b228540b7810d022a18c42de907995522b0283bc3cd163e359c4b3507594123292839c5ab0bc141c6486906fa0de0cc41938b70a0df2ddc1958b94a0db2434835cb7306562e42834c32b1219419e8329038963f0df458f5065926a24cc5e95063926a40e2830d06120c630e43568c28a0c71a743518c26a0c3315461b869b188d417e1228806a0bb31443278c42a0b7158c2b684e8a0b3094c7ac50578afe15e4668505589a61364471505381060ebc18c505196e60cd45a9504f8b961134322504d978220545de504b82aa0622824c2ad0562069a823cfc71005411601f856910162c5412a5043925e24ac5ed50418f42244281fc56d0ad2114281ec15f014540ee2b684b29cb31c9472c5039975e40de7a88966a05b40b481acc73102a3182819cbc31cee2f02818c85f0fe140be0ad8104a05b31cc8138c60a0573c94814c8150e75409e38f873aa02f405c636881518b540962b8889b0db700ec36e46d78db600f436b5023917e232c4015021925e24a45f1501f88de138a80ec15f0149343e6878c4ca0371e743d38c5ca0332dcc1978b52a02f204440f8c58a00f2ef45948b9095b73c8456d9007128540562e981330b992c9e33b8b26a00f25141c38b9f0c9e2e72790c92d125e2f4a70fc2e50502369e13a88049687020406e4b2580122c9259bc92f1d7a250c40f8ba0966300b40824b2f90062c5442d4b2d8eaa2b7e0d18ade96571e9c4854b29836a34ba593c6350cf62c540184b2580f62c8e18d83190506074a590c5130a1618d424185cc95b72b6c5e9892d12852c7e1768323163b06d41834b1b8a26114258ac80304f6202a584c16d065e102256fc27703a12b76651847f0a2a200a56dcbd50c9e2f4a0d9c1b31a4d2b3e3c58f20958f266c70f4ac38f0a369a532c2a1200d00a65328028800f299400349fb94ca27ea4e8ca6513a127c653289f080732b3c01c4a97959e2a5a50bcacf142d273e56789ce93b32c244ec49bb961226ea4dccb0913712a565848a9485ef2c9c17b49b7964e26da527cb27149d28665938a1893ef2c9c4fb49ed964e27b24e6cb27139924f6598893c8e5f2cc43974abf96622b1a548cb31152128c65988a3094832cb452049dd965a277252fcb2d14bd28be5968a2e943b2cb450e4a0f9652283a55ecb371639112659b844895732cdc55f4a55966e29524f3cb4313cd29be5a18abc84e729bc1394a5b94de296a502ca6f1409048656d812095372b6c5614a7195b62ae22aecb150ab924f6597893c94832cac49e48f7964a23da51ccb2311ed283e58f88f693cf2c6c47b49e5964223da397cadf0e5d277656e872e8abb2a6c2ae444994e2))) (q (q (ReplayFast.packedGroup 6 0x2f123f4c329057301a46a78e3484e7111c5a28ab9169a08ec39684f309ee1fa44d989af13a632941c181b1057209ca003c44720ee1c7c39189b3000e284c54c816f0dde147c2a484fca237169c2d489aea2332fbc3d98bf0a22f23f48335115a2223142889c7a11c9d16ce2d989b6a2230cac820510f8f56301274ecae31b261cfc74e830aa21b1cac2d88abca21705bc379510983be0774653464d8c9a4412883d06b121544162bd86eaa20706a43a750ff8ea61d3414281d0a1fb388c2cd50ef858e1002869c383216706c418350b1858e2c2270ec8391c3a42be7a08954a15716cc2d880e9194d39ee6368581181138764278957050609e43aa8805101211dc2b58e1c93e72a3c4e9435d93e60d7473d8bc69dbb168c5a38b4b15522ad48598a0e9cf739ec76e8c7d171e41a45d64edd9cf642bc5c8909f20c239ec76e90ef2156434c1768731213e43fc2d58b4716962aa455a8a0f15b2177c87e890d065642c45bd50ff8b56427c4b1885d176a192c819884311be1d342ba84530dd62a9c2dd50e795b21baa76ec7831dba24245d44edd8f06439c76e890918a1439e3c1890918853b7617687830e6216ac87f896321ce217485e8edd2203242463750ff8b562d1c5a58aa9156a283c56c85df121243f661090b18c9642c2873c78312c6217476e907b0f6243e43da886121cd43e64848c74a1cf31bc84bcc091d2631b283dc90918cd3b7641c880312aa255c684907a9cf7418484f8edd18aa30dc6128c47175a192c2d182ed1cf643bc63990c70e4a3a1455e89e7091612545598ad5154a30442f086eb0dda16f42dd85750152114c270861916dd3b76830909f1dba304c6138b9b18521694176864b212e43bc8738c2ea12f1f143d987cb186230b45ff8da190c636847464edda0c2427c76e8b9121de418484f90f905da305461f85a3212d43ee22981a90ea543e617690ef20c2427c2d59081217a2f02877c83912aa255c3a6853f20f704d43484edd8f8a1f2c83d8b99173e2e748778ba7172e168c3258edca0f71f2c3d987c520f630546008c41187a43de2d18ed4a1b734dc4b1507b8f961ecc3e285ab20f6313c625909b9daa300a83dc5ab05da1f2c3e28731213641ec86d85dea0f72acc5388d471696259c4b183cd10c641ec60f90f580d2192c2de50db8b5612545fe8c0b0c96218c4b18b4716962aa45078ad9216141ee5388ab116962b4c4b3896307aa0f4c431907b183d426e2d587b30f8a306c8758c650c963a3456b8ad515522ad455c85bd0b7618c4316806900c603a484d435d93e6436c1ae8bc6a1e727145a650f19daa303a1aec35d179139ee3e287b30f9631e46358c11092a177c7428ab10e4a2b4c6398e8d107239ea1aec35d172143be3d987cb174612545cb507f8e4a3bd21aed061213e0d5c176835d170230e461485ab20fe2fb41e6837d0646259c5a38b4d148e271478b8f450352439283fd0b9189a42f483f50ed858e0c8c20050eb8f661f2c60350e98692249a1aed06106ba2eda873d0bd21110d7684f835d177143365a38b45169a291c52a89c5218b0c241b1900308060434023813b218703bc03789ed1415425e85e88fb18790d7617685ab06ba425c5bb83cd06fa368c5a38b45169a2ad45078a55138a177c2f0836106c6400c222819f01d203ac8625097a1722e1c84b90bd8e4a21b455e8633968a258a1aec5ab05da16d41ae83cd06460df46d18b47168a2d345238ab5141e29544e28f170612177c2f08363200606ac022844501ce43321aed0bd11f60d743928bf10c6635a463246338e4a16ac2da8e7710c22d1c5a28b491696291c55a8ab916262b642ef85e10916430c3198c070c1a11f487546338e4a1cb439585ab0f5218ca861c7250e5a1cac2d587830f96301c319c581092222b486187e901d618ca85ec5ab217a2d1c55a85df0916439c24a88fb21d1439e8738be517e611f43e588390e99439e873860d08fa1f2c875c92709ce0d2400e50e7a172302285ed0bd12cd0d762d582ed0b6a3a1455e89e714722acc56a8b4514862a6c2f0896712c60d740d488fb21ce4394874886318da42e45fa50e997e242e463150e79cee21b463290e59086438e3e2874ea1b7436c8708b71175241c46b48ba70f4e2422861c007135e2a044f5849d1d1a194432690c30362274a870cb73215b41a45e25067a0da2e2a4f9cbbd06ae27cc83390ad21b72eac86ccc7b20d22e32856d0af215a418484f90d921b642aa86fc3d507a6334286dd0db18fa43768348b8ea1b72dcc17685ab157a2d144b383cd20d22fdc86b8e771ad231d286ac2ed0b562af45a28967079a28e454d8a7113ce290c56990d51d094366830909f0e3e436463e8df7217d436638f90d917162e1c85c9070a1b341dc86c906917ed436638f906921af42e463750d586ba1782869cb8121a341a46285067a0c2419c5db50cf81521bb2833d0671771433603789b913dd431e47d8c6aa18323ec5f8508191f62efa833cbbb17222dcc17685ab213e06d483390c1210231fc6d18b470a46283a840c2ed0b5643340da85ab0e3e431c346852312ce42fc6398f41163e32dc521895714de09e431684ed1011148e38f87230e421c742d58b47168a2b9455a8ab90bbe18c431680eb2102148a860c2ed0b564304866cabd168a432e4b38bc8a183192438e90c1218f) (ReplayFast.packedGroup 6 0x177c4f385590ebe11143918ca5217626cc23180630b7d421e47e8bb69f2f0c847058f970d32450c0da87e915c234fc4b283c707da254c8a84f979c16258c5a38ae5228a450c3f4c80d2272452439e871f196e2f02146cb73051a3e5c3f490870d46382c89c8e11227b32dc8ab886111fa30ba843ce0b227e2dcc70590871c2244e465b9032a10f20345a38b4515ca421a3f4cb73051a3e5c17691410d321a8c4b09153227a295c53587e912b20dec8adc36322b3039432047e98cfe1fa41be8dad22b1454e1ab885d05da255c4aa837b1e7619fc78b83bb1486364c13f827914a629a41b180e522a621748ac8bf510c220145f9515988020b1c8ab515391c223943e8859b0abe191a8a0cb731f2e45045b9913d168e40da3f4cdad196e1fa289ecae5148e3c5c1bd837d227a25628a0c35712ae0dec78b8a43227734fc81c4f97836a454c7cb81b5206e1a6435491412276213c57d83eca2770fb433f8dad227545060da81a906ae255c4aa867f077645045f791190e9d453e4318bf0a283255c13f837b12c21a8c0da885d22b2364c5348401229e0b1c8a09156a2b3255c13f837b036206ac0da885d05da189483a830900c6453c8a09157058e2184435840114d229541b183611a6303bc698823ea2af23f461851418f8a238288ccbef22321f144318bf49f2f06d48a98f9707aa45028a9ce0b227f44e47078e11227732dc62d886118b13e5e3128b4d138a2d1452a8b4722762ec23f4cbf310c22fd2146cb731f2e1a6435486a70d460a3489f8965078e0f4c7a982ed1c16454c5258a031c161fa41f651558e3e30ba3f4c64912a62bec1408431086a45340b280690fd202d44ec85a913f2025a8a9c2ed1e2e0c2c1bd806912b245348a8c43105022bea8a6c34916a544fe5a38ae5148e3c5c1bd837d12b2255c89e9151168e291c78b837b12ae20341be895915ca44f433f90d320ea2d2458991490e7a1c7c4068e11196e44fc636428d96e606d414691431ea50a365b981b51f2e1a8c35386a90d32454414651398cfe3832146cb47148e41d45a28a5515ca06c40d582ed0c4a0a341e983cd13c632941f6913d12ae0dec18480632272435a146cb47148e41d45728625229a0a3489e83eca29b2d1c5239075168a2954176862512ae0dec184836300c603bc5048bb1169a271420082bb19493e5e5b982ed12c62d1c5a28b4d15ca291c4e290d31f2e0f5486c914d1e2e0dec4ac89570c92203489e90871dba4546707914f91fa30aa843d1490e7a23c4843514d87aa258c0da914322832d344e290d917613e5e3128b7312c62d1c5a28a55169a271489d8a4720ea0bb47cb8f51228a3c5c185837b12b2255c324867f228245248a141fd915a07f44584f978c4a2dcc4b18b47168a29545a689c52276291c83a82ed1f2e0dec78b830906c606d403180ef141a451417689bb0cba3b748a5c8fd17d13e5e3128b7312c62d1c5a28a55169a271489d8a4720ea0bb4572895912ae192433f913d228a0c2c034914122921e0c6d68e0f1c0a2d8c1a48f96a2931e743c58e11228f23ec632514180d220345a58ad9168e2b948a0874308ca42543765145836a450e7078bbca2832d24589880d1b5a383c62d913f915e22b415e9056a27b203433f8afb196e36b44278bf317ea2fbc38f81b50f3a1cf289dca4720ea0bb41e6837d08023c5c184836306c20aec16081ab00c603bc51aca0b141a28d411f9139936e44de2d3872b141d44d603490031b320c22899ccb7225f0924402512b8b46178286cc37d02ce100a85fc5a3141d41d6176838500d60c22146cb4d138a2d1452a8b47148e0bb41e6837d06c60d841848401008e03bc14690749b8b0d741ab8dc5126a24e45c78c7f184a31cc33c8f2312aa42fc63e8839064641046304dc586ba44ac6e290d8a25b055421a51298612043c1b150d7941228c411f8367008e03ba866c83d0ea942e600984c49e9b1ec43a74dc586ae37145c78c2518fa19e4195895912aa0fb4143904118c2383c41c9129077537166e28f4d1841406e410857f11593e0e0b786ee9e9b2dec19590cd0d463e0c6094dc58cf244b47a6832b06462fdc86b83ed1c1e384434c8c5d18ea06d480d8dc49e9b44b433c8955225e42e434c8f4ca17344b44b383cd226644d48208e0f2172384462c8e7718b544d686b8e111cee31d2899c90d17ed44c60da8742a25f19e44ac837b0c4a2d1c8628a47121a2fdc78b8e0f036a3172896c67912b225541ab8b8b07da24348379117876a355468485410c8a445c2ea512b86ba44ac5e350c5969a27145a28a55168e291c17683cd06fa4312895c35722563c8c612512ba25644b45bd4d838532360a896d0cd0d463dca1f6c95907da2552866c2ed0c4a44b460c8e0f17ce0f341be8323219a259a861c047218544b60da907717ce384460f879d1b8a307485bd09d0cfa19fc85b512b86ae3c8e33c895912aa0a1c7a68f23107221340189129824e04c432285d5224f15a478f51259b4644941b14f238cf225644aa82871e9a3c8c09880311a12191488bc059205d3c8e14386790ba217543068541090600c42268f2286bb0d7488b88fd20da2ea2892ca5b1699448e3d987c51896218c627511786ba445c6a751218cc2197466750d385da434a88bd069222d3e0e48587951f05447e21f8468a23b35141854d4f91fa)) (q (ReplayFast.packedGroup 6 0x206c39587f094c70e1c1768a47061201847db805f1652434c78b83d307aa3af44a2866322ba274c4ed916f13be2c143538a6306ce296c5a6896313aa21a44164a63948e3edc33189d3145e19240d583d9141e16b43accf731e4e2eda372ca47070e0bb418489070c4a1b9459e8ad90eb2199408a86ed0f5b1a8c84347618bf218445ae47598dca2cf456c8b331a7e294c52390d3079a0f4c1ea87590d4e3e5c6ca8663212a1bc23acc387148e3c5c0d58b2905da0c248698a2913b200e44f18ca513de28545118a3f15f2273466790d700de05bc331804b0de6283c82b857b0e4a0b3400b87ac8dcb0e1c5238f1703560bb418490d3079a0f4c1ea8ebd1f7a2514331915d13a6333c4dd8a2f142627bc0b7806f0096277c50786a707b20d9c52c8a5b15b22d346cb43d98fd608fa04bc62514ae2ce45a391731492290c52589c114060f6475e8663070e25147de8625012e258c31286e51b824202372c3d307aa27646528a0d0eb1025e1e983d505da1a9c35186e513b2329450689f9199e09941b380ef012e3f221ecc62522e629244e08a4316723af43318649070e25147de8b4714ae0f341e983d514c645ec1ec89630eb33af43318387128a3ef41e983d505da333c4ea81b104ca20ac135836701de0154000800313ce1cbc3ac8761040945ee1e983d505da0e1c34c86a7194a333c132915906cd45ce59c9172a2f321bc11f517790da0b343d6c7ad03c608228bac5d1184145ce5a38a571d7a198c7de83d307aa0bb41c38f1721a645740d58ccf13b60d9c6528a370d4e08fc4ea8962a2e311f42e6516f9e2e434c8b6c1ab198545ae2d7804d0bc145a623b85cca2bb0bb486983091376011c50680ee87b32d1c56b8a1307b23292531cb4715ae283450389d914221a9c1eccd9502de1bc2146c62505da081c1c3835720420a3462a8b8f0cbe3af459c8b33167a2aa455a8a5315b245741958323065231f447e8c370b4639e473990d1141e10fc03583d906c60d840cf89b7141603bc352813b0dd90f661ec814d142f04fc37643d99ce601ac73c843f21a2168c17683d9052e0d9c0778a0b140e27dc4db8a11012a1c8c0b785e314f61bca1ecc3d914c6285c01c816f1e79457632f8ebd1672291c55482ed070e0d5c810890d1e2e41d48698309165231f40d481ab00c6318447e8c370b4639e45078453087e1d4c4d787cb13a6117c608428d840e0d5c810828d22ba2eea8b3c2ed16722ccc5238a0f14a60d8c1b0819f0fde08fc01181b101de4596031830ca2c70bb41c389d913be28348b18ebd128a199c33489d31a77434c1328d3b1485458e1768b391666291c529915f06c5457617683870cbe3af45998a531a7e0d8c1b0896512ce0a648ae865f1d7a2ccc69f8da3210d4586035830ca2bb1a9c35490670c4a45728afc2ed20ea0c2403180eea2bb197c75e8b39148e2aa41768387194a282486880ef22a701ac8a8c30d0b7a06ac84c50d18b52018c2de428d86ae081c81090d1051a2eea88bcaf313c935fe3598d7ea22b15642ef4ddd8d6637746e0428d96e64454194865f1d7a0e1c5998d3f167a2b647cb8b39156a291c55482ed222e06d41868063210e1a8c2d1828d0bc1445e84386a30b461bac2ef8a7b13cd43465b990d1228a44522a7c6ed12c61bac0b2854f086610dc4ef827f14220f0c085816ea22b197c75e8b3d15b22ccc69f8b39148e2aa41e983d505da0e1c78b907521a60c240d5806308b23e5e3538f9688b3277c22c8ca4840f081c5c850e58cf225544ac911707d943762328cd0a0232e9c4318ba29e8b25644ab884f15f511664e984591365343e391872113650d76351912a840f0d741ab820718a62e046878c171e464342687cc55126a2e04312835721ba2fb41e6837d064640440b88b1f1e2e31240d48d0f12ca2d344e290e51e89343e891874f1072210c47d8d0f189d05c6191837d079a24d41768a431496364c5298d3f1aa629a41b1836112ca259c2018401028e0a642ad810d0582277c65289bd1422274c5048ad102e203bc35b80690b5e39cc29585bea0232e0462a90dd17da0c8c80850dd926a0bb47078c49036a43747088e0b216e313c4068c4d0f3a1c7c39e8ae113ce168c47e8c28a1bb383c88a8c48840f081c5e350c9a24238d484cc5a70b5226ca04bc04d012d37160d28254851b0f5484c42079b8a0bb41ae828d11da24d449c8b8f18e6081c5b7832900d243745258d931aa629a471a8649216e25644aa8bfb06f620cc8648b08a1bb0c24185837b036a34e46304207926a24e46398b8f11da23ac86e8c7d216e2fec19190b717f60df405382ed06ae454425a88fb18d6454c63081b5163e1e2c5678a491496203467989c11aa6255439f864915f6119422e825f0b7a01ac03189d313ae26bc4e681dd002e081a8a9cd3910721f2c4aa874f05062bea8a8d0b70b6a30447448c611a7220e479d895515f609e41418cc909021d5286ec93521b90a361468bc8a26b0df489a51498b4630da89ccaad1ce50a361469139229241ac5c55149a2720a348a2c32b178945064308c6ea27f118c2df513d85260a7410244598b4e11642dd5139851a42ee4868bc49f2f3654375428d96e60a341918bb122723e5c85d86a31c2244f470550bb85da2dcc7cb91451c1644fc3f48ae115d22ac469f8d5312ce0f541e990870b46) (ReplayFast.packedGroup 6 0x2d1419482ed0c1a148c3c187bf0f963a745f84523969a27148cd8bf516922c4c5a38ae5168a0ca417691a721aa20342918bf11b663a765f781b50e3a3a7286ac8ad0aea13ac229847d2265148e5a689c523362fac34e8329168e291c2da89351b662fbc0da8f1706f6256c481864917d2148c86a51a797ea1e745f7847d09d61d34273853d0ac2167a8c4c329132226547a8893505da259c4b28d850d3a1aa45f58c4106fa466c8c4886b14d627645238a0d1c7e0c2403080ee87072f1c8d3862521c216d449a8097132a0e0c8628964a26744c45f74383812e43844ca86250b6a24d41ab885d070644cc862d0c5176144ce33c89671b461a643b0863d0c8217442e68533089a462c03f80751902041401e800f22663c7a1c1c09721c226444ca838317ea38e643190c0870719e431285b5126a43148c4896701ca38e2058c2ed070602c28d3c09721c22f1c4ca8f50a34b18348b85193a32618f28d1c47d0f8e4686418874ca33f1d548cecadf1011465e56f874ea12719840358e729def19448cb464d98de1c7c62e416f8dda1bac09e816f0afe424a235c3290b6a2d2c56c8b47150e291c00985810c9a42e437589d708a6192453b85d508d6017c77b519b879a46661be9002a18b24d419190c4902715f440988ac9c9b0dec726519781ce18c28cac0130981464e0ad86449f07415c7c151918de2149c376518f86562caa8c6c4ed1005462e092805901094626176837d20060d8c52a8a68a30f2ec44cc8bc2a30b32dc4ad4fb585da3ed28c1c83912b53ed61c28fb4a30314bc667517f994a45f6518823e9c7f0bb41c28e3ea26b0bb489a517b84662012885d057221545e61c4894504ca0d828bbc3d507a632928b9cd950ab2130a6c1c82b0365111e1e68446812f025c5c8454f80f204da294c96707a60f544a389430dd63e5c1c4852919a113be298859a888f0e040b68402812f025c5e4420789de18b204bcb73012e081c2238bbb06ae40848278bb8888f2eec223832906460cac190809706ae081c8108d831772193c75e8b3d15b22ccc69f83d307aa0f1c49f83570a9e3d427d7c65f1f5d111e5b98447177545164b3910591fa41826ceca551b39111e04b8357040e4084882904f121a310c223904f228a2ccc69f8da322c723f46135145a09e16d409d5105a20a293459f91299d7a193c5dc5105879a0f4c1ea82ed070e3c5c869830903562ee4327869d1d7a2ccc59e8a6f1a7e2b648828ebd167a2b645998d3f20fb3e5c37689df022a41f2882cd3b00c21a747cb86eb194a333c4d9851f0b6218b284ac12f01c5111e1768387088e413c60a865f1d7a2ccc5298d3f06c225944b38d8505321aa48b1504f8c9e1a7475e87ed9bce259a223cbb5079a0f4c1ea82ed070e197c75e8b3916662cf45238a6f1a7e2b6483a90d3061201a45dc869d0b4a258c3168a0f0aaa1fb4223904f13e613f2827c51f0dde28460b789df14213f260a1804d01dd025e04b8bc89f6f1c743c5873e9ee705148ae4d9d808e012c1b38abd052e0f6204bc09717750a3617683871d7a2514297828d1426046408e8fb71b3a02ea509c66b13762b22146c1b121a609ac522820a812f0a34103809716e60bb41c3835720422ed4509832b0652360c4b38b47168a291c55a8a5506c60d8459a823301ca1894176838706ae408475e8fbd128a19243318265178a365c2e885cd11f623f48278b5300be01d43208645061a003c2b481a90dba069c01d81f09b2f1d844eb89bb13da28346cb4d838d46421c5e24a1394c6284a09dc13b14c70bb41c38d8294271894176838714262ce45998a4714a634fc184836312ce011c35480ef141627b4594806e9427189409dc2ed070e3af44a286631426298c4b38b47168a2d2c5008a4714aa2b6478b830906c60d8466789d3137606ac023915d153e28bc4f78033006a050c09d806f047e204437880b9002616126cbd16b00de03bc1868143035617942f08443136d360e7de8b391666291c52991289a773ef46d58fb696531a9c35482ed070e298c59c8b33148e294c69f830906c60d844b280611b05298e35386a905da0e1c75e89450cc6284c66789db194a2c145318965168e2d145238a5522ba0d8a531c2ed070e21c414c886b06c220b452b8a471651284e1768d3a812f025c5b949f5967a2b6437649d58cc644122bdc9f5142632940b78a6280a317942ef80510129025e1468357040e408404b857b176a0f34194832107a60f541e382ed070e24fc1ab8f5116a61844843892711f61a8c5df89d516722ccc59e8a471a7e2b646e0854f194a19243318665199e17440d8805f061927563c186a306522d4c30883d307aa0bb41c38ebd1f7a25143248663101a17342e8805f13aa258c5a38a4715e20c340d881f9199e1dac24c8ca493ab21744ea886317822f0c4018ca30f8a1f44285848294c71bc479e854b0b5e02542f2481b85be23a2372c86d18cd15ee103835720420a348a28096816306c41864097a176189404b86e5070e0bb4523830900c23edc78b81ab1652434c514890707a60f545318b3b16662cf45808a531a7e2b642788963016245744e98367145e45e44ef40b192c60f341e983d505da0e1c3318f970dda1bac01c8ca50162415c2bd8a23147e2be48bb90d689e30f4c1ea82ed070e1a9c4b089e3194a26dc66790d709e2)))) (q (q (q (ReplayFast.packedGroup 6 0x207c74b8d26a2bb09bc4a24ee99dd225928a5c32f02da101a88fc823115d442e39481dd0ecd438622690d98a66120a862c641231617524fac9f51d79430e0038bc8a133125425f507da1b212fa827c57f0a5a22b2246c48d0f593e0e38e8c6a9ee70a441044e398cf217421ecc19f07b134ee523830885870f541e989df153a199c33490df2252209c16187a90b0622c22bdc1b522ca343a14cc9db146e0e1c176857a82770e1c49a8a43149a34fc59f89631d7a251443486670cd2209c86f4007800e2eea058cd8512ca06ac0a38299194a21848be40978a661912003cb73000e0e1c870893505da025c09d80b1209e2ed432f8ebd1666294c69f836312ce36144b2814714eb0bb45998a5306c20a641b18b39148e00e44ec8ca5146e28348b385a9213203bc0d59160946b1d3c3aa87cb090108d66d58ebc816302c47a841ff8652389a058c99f016207fc5948bb50d3a2f0c17683871d7a2ce45238b3314a62aa435383d307aa24d48bb89e314124544031806b01de0d9c51a8235213226dc5078a63887e16ea51acebd07aa01ac35383d313b2285459e8ad9079a442a278cdab061107fe49a82ed065234ec34e838703fe3af459c8b3b1666291c5808a531a5e0c2486984f083ff24d417683291a76258435386630cbe1b8c7c18c1e8163298c8618e39167a2b6449a8b331a7e2ce452383cd07a60f540ff80b1165241f20ffce39167a2b6449a8b331a7e258c17683871672291c5438aa91ee62ed451a802500d60c3410081ff035606d48a58a75218a45da53acaa914ea4264507911f0b81452e49a91730b7a42648bb4a35926a258c1e683d307aa431451a8bc29ee719947b950c39c722cf456c8b331a7e2ce452390d3218543164399080a1870e1c1768a470612430c0358bb4a18724d44b183cd07a60f5483e8f738cc6197c86f8869183d38e675e8b298cbe2ed2531c38705da0ca45318b39148e0c240348bb494c724d417683291a760f4c1c38ebd128a198c32f864f183e204441390df13b621a451b8963168e2d145238a550af734bc7b98e388277001c1c3893505da16d42bd90c50d3a1aa47a88b292296298c09d8b391666291c529830921860d8a8a5c32317612ca649a82ed065234ec34e8b28a18b16d449a8f51209e43144b34eff90e6124c77f8dc08f5b16b42ef457ba1c21eb42bd51358002011c058823ea26707ec45951298586209c457510d8f2242027c1d17721be39a4161882714922c4c45844f180c206ac278457b800e15ec7c18b45166a44a27c1cf83126a258c431908121c13e0e04b90e1133e2f0a6cbcebd1d4e1baa52cc64f1d791d861848ebd00be19242e8457ba1c2025c4cf83f5000e29647c18b47168a2d245a58a47156a2bc459a8a5516262b645e18935070e25144138ebd0cc619247de86250b6a0bb42bd813b06c6365c2e8805f061a08040fc81fb03564204431876b0ece22cc39385790b02275c53f89b722d6126a2bdc935070e25144138ebd0c92198c7de82ed07aa0f4c2bd8761221915ee1e983d50af544362e8805f06120c340fd905704020434459457b999e15ea86ccab115053e0e49a8963133e2f0c086c8632101008e01182ed022a04341868e3986ce06ac11f4a598c4a438404b899f0b6a001c1c3893505da0ca469d8a59168e2d145238b3514aa34bc18490d31d7a04ec4a281ab00be0184324866307aa0f4c793915d13a60d9c51783d9047e2af44088c310b5a45ba52cd0e1000e025c4cf8625126a258c4b38bc31cee21a452c8a471c7129661948d2f0356434c1c382ed06120f4c1ea89351a7645dc82b8e6921ae198c8738a589c730f4c1ea893505da0ca469d838716723af44a289df0cc6209c4e94383864a44d2003cb7321c2025c1c18007178d34c62d185de8577160443188ac800f24d4176899513220aec6988007079a0df419182c7080229ac5348a67148e295469f83091e2e434c1b1896712ca361408781ab028e1a74435827390c2435c6524007926a0bb45f38beb0d3a16943258e39168e2d145a58aa9141e2ae456c8e351dee18b43188e8d09da03ac0748be504e6001c5f98bef10721f2c8cb88089c731a748a24d31926a0bb460f8c4117ea38e434e85a50c960f341be8b4520ee295455c8c5b06c208ec316823318da13b441c8808857718946988b47168a2d3452a89c5057644345d84a35994a27648908a151f050aee523893505da307c5fa83cd06fa0c8c86c840106123c5c1b1836121a60aec02381ab146a457a698c625126a0bb489991450d521a8c8a583cd06fa0c8c1638965080221ac4308a6b14d2291c52a90d306123c5c1b18361008e043c0d58d30a28b24d481b5133926a2fd41e68da322ad11ae47e8c2c87070e0c2358bc69d3b29bc5694e69865238fc8698cce88d716d48708097132a26442358e69168e2d145a68a47138a3a7486a910d879a43b61be90eca1ab26545d84e9d94aa24d41768c4117ea0f341be8323080610041848f1706c60d84869816b0576011c0d5806f13d628bc4d7910d047d39a687089351cd20f348a24e69812e43844ca893506ae2fac34e90389c7324d46208e6917e9148e1e6896688d7025c8708991132a029c8c48b4d138a466c5fa801d1c722d344e2919b17d61a745fa8329168e291c8698e3f05da148c5f287a908d5148e5a689c52336) (ReplayFast.packedGroup 6 0x3d444d0871083f31a6475e81e38c923d444d08172827700d45e1838705da2ed409d8b39148e0c2402f835b17721ab4843413b92c20f4c1c3893505da1b8475e894522ca2094408813b1f6a044c5248a4315e6294c1b390870d6645dc518823f033e06644f385db0eda420209dca130d5e437a075c93514ae2d1c3f340ab940a2aea01ac387126a0bb43708bc30156259c5a38b451552291c5788b3514aa3af44a2916506c20d8c412881f1022044c4dd89db199e274c5068a37153e03ac32a8035006e08fc88d803310d60a5450780ef0006018c4ee87910ed618ac2c184b70b7d00de52381ab033e0c342db8a0e806b00d401b913501dd03ae08989d315e224d417686e12102284c3c88863221603aa055cbc3015624d45998d3f021a258a055c3d3070e24d41768ebd128a459441288110156196c70b89db13a621a451b8963221a42045a38b4515e22954885823f06ce03ae0758629135e1c9c50740ab926a0e1c4a28811104a459475e80ab07a60f540f186691c4204ec4dd89db141a28dc49a886912c62d245898b4514aa2d1c57882ed221a4204885823f06ce03bc031830d03f207ec3b5854b1165078e49a82ed0dc2284c08e8113221a42044318963168e2d145238af114aa0c34885836722fe07ec0fc8201126a21a44b18b4716922bc458988b30a961dac84040ab87a60f541c3893505da02ac59c8b33148e294c5378d3f1a5e0c2486989631cee06ac4348ca5146208fc1b3810f008e333c86b89b30cb242ac10340ab926a0e1c4a28811104a3af4324916507a60bb445290df1376275c4ed886913de288451b8963168e2d145a48a29148e2ad452a8d2f06120a640d5805f1b3a19544db806f0b6213d450784450e4e15740f188a91156082405585e30eb122961e983d5126a0bb47da81131492290c4e08a531a7e0d9c4b18869114a22848bf81ab03320812877c06b21bd36ae6d58e26a13b1ac43578387126a0bb475e91650c4e196432d8363199e296c6528b4d2369419e86f8385040244ca774d17705da454c86f4e6994120bb401285250b82018c86b80ef033e0d9a101c8ad040622c23f3c3610fce2592713c9351d7a4594710c6690cce437a70bc6590cb6437a55fcb3314de18b250aca5b167d02c60588b7284e7354c51c4173830a1c520b8c3251c4d02de2d18b7a8163419c49a82ed218605cc05b817118ee2fe41e6837d064602c20b8c69905da0d5c4c98171142a185c30485ff0c26385c1398be918262d741be8323157e36640ff4e178ce625544ac8f3b050e0eec093812d0c861c5c702c55f0b3928560b889930d320d5c50a8273210d2afe1e690ee84e724d417686b50d661ab45f583cd06fa0c8c8778a6b14d2299c5238a551a7e3c5c18490d306c646d44b281ab021e09ca0b8c2ed0dc22fd41be8abf0c2e18242ff8b69183e30c40ff86ad02e12afe4c9869906ae285462086ad22ad2856339871512aa25640968287077502de05b8bc68fd3132422584828c5724d465291771dd10d6e33785d0816f268417686e1178618ac30b86090bfe184c50a8e05016e385c5ae8c13036a0ca4034909d061630bc5248cf31dad02de50a862b0c26182430b89a1126a0bb435a86b30d5a02dc1948b6316b62d7c0da909d0b46382c5b387e90e3e46da05bc6e11c42218405b8a491486292c6798b131a7e354c5018ed7236a2d8c60c8c05194a01a471b8813157e382408c866c816f24d41ad8b4715ca3b5c5b18c19016e30121adc861126a46d44b28e69036a3b5c78b8ae106b6344c68b4e6996c630646028ca51cd202dc58888129c4347048e18a4b1aa6388484e8b669c43427460e8c090b4601a489f4a158c5617fc5db873113421ab450a462b934224d41768e210c55450e3ce8ed68c571a645de9143213a1e745e088610e3e203c76b862b15c1470e8e091c3036a0dec78b51c3a13a39c461f51c1a13a31628a1cbb90ce6382c4ac87110a7a3552710c6991c4128568a18bb882e728540b940b78026168c034832905da2aa45008a47141e16fc05b830b1c7e434c22f843f012245b20b9c173178546fe38a871b0ac616720b9cbb1064605ca8d7caf1156a45f250ad067218628548d78bc69daf06d476b51bd9a9a16fa8d7c9a1126a23ec7068bbd036a1e7484e91471e4a2d1c572873d101e2f028a3c9631cee218c6314e0d93422b1e56386891c19285663b915713424274636893505da0d5c50a90bd228d419e8349066a13b427434491aea377390c6db8e76816302c487751b986b625928dbccf313c946d649a83d310d625926b5c84d1ad546ce5458a4aa363117c25f4e7f865639fa710ce21158d46be84e8fc5235b0ecc79f51ab8ce60fb28d4c68312b1463e3928abca0d341a48c78bc4a2c300a4551438585da0e148b051a788ca208489850e58e3e42e6407873a942b168c2d58c1f21ca31022eec6530b7505ce49a83cd21de43cc4b340b99c7e004c86989350d6a1acc85c896510d627646528a151cd205cc2be85dd017142e64b090df0afa22b429690b8816329ac5348a67148e295469f90d31e2e0d8c0588360a1df0df48775197963e30ea834d06918e94626303866f22e145f624a91738eca23c42ef4447865e111a774c86b057a3ba28b3c6650716251a861d0c3172145961c4915f904e2512789cab515523c4c8954e979eae)) (q (ReplayFast.packedGroup 6 0x18f2396c79d0e591576034855ca387240425951c1854e0b927dcc93507aa3ee2293c5250a4e39e208ad1bd0806046408a8e72a37b047c08d8e72806f1acc01b51b785aa0ad2702c1850e2a1c5c30a8e04a3671a6c746517f84a2201276cc9351db11cce59a89431a8e2af439985baa2df24a47145157830a10da8a9c16102b60dd28a8c08f02ca036289fc2e104611c863908723135d44de2318d29061623c48de51359252218c7b04a89892a004c3c180690b4629245218a4b15122ac46a98a03098638b42de8e090aea1a64324816522671c5c48f8712a2531254752510d81c6037c0a8818a9dbf168c76f50f59066200a86bc16d1c6e434e55386eca1571da40499108a13b119422e8cc2a0eb279c599506982ca1bb2833c7251de5418e2b48644a02703647f3c15503153c0635190629dd30a1480945f58bea1742768c1b71da13b5e41e883b00613b4e1a18e9781020c62734c02d00562162713cef10ed1370e6e184c29c431f442754ca7892e12646534e17876e0ee40184d2b92ae25541db83b91a5536ae4ab89550e9e04d46f64d9d9e4619e44ac895507520eac2a080309b2b169487a4d4d81f61912666c83111bd33062cc84e894eb112c2594a638b321c6a4eec85d11c12706094837691570dcc1bc827907890a561b9827906f1066614a8199047922a61b9837705563f02452c1cd0e9d1f9e1c78323036a1ada3b5c79d0e3e218439d87599eaa1cbe5718b0e8e5b1c7c8db8ed68d6f2b94523873d0d5f23cc183465986b619bc8c5864116421912315d00f16823d52301c155030d119e29084668bb746dc39d45c1907a20ec18b831b0b0704c4018457b8e460bbc5074459835e3302164c39510562512134c72305de2af20a6c929103e1c743c28863059225944b1814d0af609a43b28f1d1e022bbc578852b15c62cd45888d27128a22b408f826d13a636544ef426990c624a416489650af6258c3c2871d103e09a45888b0f15ca2cd4693873b12862514295811f04da1162134c92910c60b244b1855704d225942bd814d0f0a1c7440f88ad13be26f454e8a810b821cec6798b3b1286149c37185828b83155c21d852509361a8c2c142c990c61e1438e8929103e2d1c5a28b4915ca2bc459a8b131a4e1cec7ab8e9712862514457826d032614ac147811f199e276c51e8a1b059240340dc426990c61e1438e8929103e09a44b18b4716922b945898fe70e7509a613488630f0a1c74494881f16222c3c5868ae5166a34fc693873b128625144b2826d08c2047c2bd8459999e1162134c8630f0a1c74494881f115a22bc2be84b70e762b846798d3f167625944a189450af6116408f8269199d15ee4318785103e0a6c1488f5715da22ba2aec3870caa0c246a685bc89eb0cec6e4449182ae027a22cc557029a32921c2c06105e20c22161c5d10ba604d46b942bda0a6348a14cc7cf051b006c27342638e4a3332103c7470e921512101c18501c508063578dc083fb1a14340803083f70b6402041f988fe3b320f1c6ad185506ae2cb871a82770b7c21a41218b4a18c2086c2df11c9039e0118b7281630654131823e806f21a42488ed2806b065c0dd40238162430c83480351786008c01b40b99b222cca01bc0b9070e24d41768037036a1e7440f894516722ccc5728a4714a634fc39e8363236a36140a3857b194900de05c8387126a0bb401b8b3916662aa45298d3f06c20d8c8da89651b0a051c430886314ea329431385a5141e067c531872e806f02e41c3893505da1b8475e894522ca42743338669102226ec0148ccf13a6283455190870d6a1acc2d18ca510d60af48da8b47168a2d245788a0f14aa2c4c1b08363006e0a54077800313ba1e44459876b092a160a05cc9350dc202e45a2810d12c902e61c3893505da2cd452a8ebd128a459484e8363104a009e0898a1280472f0c01a838705da1b844b080230c2e18242ff8613004e0ca45ad8b590172389c8bb87a916722cec5998aa9148e2c4c5298d3f058644a40fd9151104a43ba013c2ed070e0f3401380b91b560f4c1ea838705da41d4697830921a606ac0318e211c4e36a422c40b98d66155c2a6860316ba1ea400981ff2366130a013c93516b6304c5fe86ad0f52004c1468b3916762ccc5008a47150e2c4c69f80b8804700d45e1813b070e07e459c8a47166634fc5298b3b16262cf40fe832907a624d43708b5303f62094413881103c6009c357917721be28c4035802301ce0482013c6e103fa07e459c8b3b16262ccc5298d3f03f6209c4128a4712c2421c359802720cd078e34c81e283f70e1c5238aa912c20f4c1ea8935040636548bb82c313be2a7401385a50402160c3d48f61225207ec1c28cce840314942dd402787aa0f4c4de8ad113c60bb41c38a4712c20b0c8bb8aa9126a1adc2d18a0f0402149401385c1226e1cb403189b684030f4c1ea89df153a0e1c16185830f5244a47744027804e39a20fec96107a60e1c49a82ed03f22ce459d8b33148e2c4c5298d3f20ea34bc18490d30356018c100820703fa209440890df0d5e0a62103caa907a60f5449a8d9508b108061768387148e0c2403190d320ea19543338299226e45ba0fcce270d66421a09dcbc3006a04ec19489610d320e1c1768b53176a44340fc8b391676291c58990870d5a2ee41ad866f00be0c340fd88b30aea) (ReplayFast.packedGroup 6 0x1a8c73b532f80120212996c92f070e4732995c08126530cfc18d5327870e2512992c1cd1ab54c8e4cf90e8a5531c7495453218346074a6dccdb900294c7e1298804a63b183c2e8531b8012022a98cc33f0c1e02047ed4f9f802a018c7cf42cb8806102414882caa62f2ae431653158cbe4a92391c72303261cf2989c1050c814c4619d8e96a61f002c042530d901a2552985ceaf12c94c2632f8f0c9d4f3a9c78653078d46168c32f85df1f4a3c32982ce2114ea13a2981c26b04e21022980c9cb002d4bfe38e8766a5fb07640d3520d864a483297dc8150e3e392439e837b03520c5a7f8c8611fe23d5297cc231045e06840eb52f79066255297ac1f3044d4bce8d78b46a5e30a7465252ef8b561ab471652ed80120412975c96702921782450c929154a2aa469f8b3912c624244508f0c87270e4c974c669128d4b9e333845f0b751eb615f87aca5cb209c16288aea5c712542d68a82a5c3245c18c52df81261ad42f051158ab644526bfcab11a7e35fa96ec1c706394b6e5a38962a5b32d1c5a28aa9166a37bc2dd52d7925e0e044a252d5810e0c72969c1a91a4d4b46289863ca0ff1e3c83f52cf89da18f2966c26b08014b2e0818376a593205439e52c793da01b2962c0d3011945868b08584a5872a7c2c252a5903e4a9439d4f0590223c12960caf10ec94afe5798b491e1d4af62d18ef4a5770dec18752b98cbe3b0a719c79b1c654ade3c78e60a56b040c32252b39e72197c958cb0f166a3b0a957c58108c622b4397873aa55b3a2c4b252ab956238b2954c65f254f118c585873b11da4a966798b3b12854a8e5718ab2a54323b44b1529f81c6038402b80a49bdf114c6f78942a53b1614378529b8102174294cc4e914ea13aa94bc83b08ea200c2b78450a52b0e045d7529385c2238292cc7b724b14a461d38370a51f203c3f850d999464362946cb4d138a1002945c00b010d4a261298808a5030c6c18b813125014a1e18b928587460e94018528386360c5c3a7875302621504940c2870061156635189630bbe156424e4cd78ff60a1466b8f58a4f749ec31e86410a220404020927d84a20dc41598804a4f749ec128927d0c7614441b9927f82c2010293ec8030c8a15c4683527b86ee18ec40452799286251c412838b13a542ae1b98379026a09e401845ad9a5a2ac48b985df0bca21cc47885ad0b5e42aa8b9cd2d156245ca93bc3410686007293ac39f01f604da939c2f1198549c630e926f803a1392936c33d229a38dc5c8526b95362d2a934c2b307e600f444c4e33901e38ca933c5f90b9916ce2a18135006116c62d885b2a4cb2ae4499862d0242259c2aa8145008e043c14f89d913c6329450689b71a1e03b41798abca4c7497c3448f3f1b5a49861d48956a4bf25644aa83ab1b59497665b83b912b1496e2ea874b063939565728a470d5e1cfa581c5990c0e1c4252fc8291ca915de4cf8577086605d40184577933e0b7c21843d7870e0e541eb8a5f13a5045e4ea86eb0dda15dc08b8cd094b7266417088e8846f1c7c40c82370fee0d9452d8b02852725946c2813f0526329292cc7bd10b5495e2cc89a30e352c1e0148b071059495639a86aea4a701ec0418106a0c7418c3204aa780d6493c5538e72952b13f454a8a0ca4a315fc32e9228a49f05ac33086eca44f04c4042521f89b238623d6c2c519a110ee21d87aca19301a40b69227243e02ec86489cb003149362a08482a49724cc3568962a493183c04252478c1e036a922c5330a29490e13f82e6a483049c082523f903e349a91ec27704a948ee1d8812f12b148e60958434a46f04bc0c452358252041a919c13324630c6418e834103a548be4ac922d82660c62915c6b507a225aa914c6a30dd51166232845d08b144f60c387168aaf178c2ab85e08367349c0d992288283077c89e8766816b024c2f08141016948a60d68cc2a37b168c2df81b5244e1174185830f11e60bc48de873d136e09c44eb5227835e0bbc18552258b461e8e03487a2a4471f4c4934235846a34ba910c88d22fd44de45d87169aa31e743f347a38f46118c6a89136a43f0e340db830ea43b125490dc5ab0d36177a90cc78b092a118c8ca521786fa0bb45674065872e019418746b38d66370290ac17d086d48462d59210a26f06d489b88f31a51484e4368efca4231ab42f0520f82da02d2906c65f23a623d471a520b879e48261e88cd0a40f24cc3568966a40b16ac34d85e0a40715bc4bf52018cbe39e28ffc63d23fb15c4401413f827e05044b351fb858e0e3c7b051f9925e25128fac92b128d0a6e14d91f4a3ef066c0c98306a3eb0a3c20051f38de615342c251f1923a0c6a8f7c3a7063947b63248710a31f24ac8c751eb8caa24b44a351e98b4a19542de51e78b0222ca859c38d216547961f28370a3c7197c75e45fb8bf6174a8f0c38d0611477e50c81baa3bb0acc1f84cdf84a2337a8edc38f080145b60d8916ca3b3218477e51d782a202928eac45d136d474e1c780690cbe0c245258a471aa62ce42de88ed1c5147461568378955b01a45568e36a39f267c3e88926a26f06d43d19136a39b13c44a251cb9332255a8afc39522bd472634e893312ce18c41e380e506e5471e25384e49bf326646fc42038c2e080a205c31b08160c7252ec43d09f515762d2855c942f1a9450b4399937629741cc51c58daa))) (q (q (ReplayFast.packedGroup 6 0x2ccc59e8d3f15b224346d183f90dd9232e46c88cb0511100e1d78d228527190431e80fb19a904661c7892914d62ce45a391db08064034714826b052604648c0430788023664183545187523f0aa27cb5306662ec2301c71b0c061c42a26c939126e2f4aa25ce25287e255c4aa868b1c2d512613c8258a88f0ec418b89571b020a142a18854a88b07043a94eed90da3bb472c514b858e452aa21c1bf062d51064ac8955287f212470b543d963e1c746b7543b9d1a2ffaa1cc01d09c550de1278040a86b235c38a543386ee05640835431873e0e74018542f87560ea4018542d92b225541d58d6aa857260c92f5263932e498a966c271259950a61238370a84f21f443f80409a7b18947908d3ca84b01d498e5423a8462e0c3ca8c56a8471e1c3d08b84a84331443258c42873309c41cc523586ee0dc40ac9234a83f129c3c05037966634fc1fa90371791507633d86770061506e0968e96a5931c7c96454198506075aa0bc3250709505670b895728270a1418e54119366333c17790b2a81f3d0442b540d839a22943a985412501502e38a87190a761672a04c287050a0c7aa03c65f1e21501665b8804a80700c457d85070c7944de45c9136a8033d7445653ff82524da29fecbbf178a4fee64a8bc2a7f3015c04f4fcf82c23f3a9fbc00b0012121c01781d6a7eb25ac74592fea7e719dc32253e9a7d231fc4968c46a7d324a44998c44a7cf31dc4948c78a45f49749f293e7107220cc4a98cb7108204a409993e9245e0ddc18e832104a6074c9188339067e4fcc9fa93f7194231e44998c40a7ef310c4998c7ca7eb31745f78e6d16c54fce4198839121e23fc642490f921e2f129f4d25d27ce20cc41c93e927ca41945f188f911fe2f7c9f7cc8512114fb64048803055a09529f3d3e912ae0e9c92e93e520ca2f8c70b8535100621ec9f388ff17b2325447c8bdea23f0b1488f53e9a4ba4f9449d93e91c2e254c29a93ed27de310a9f8c97910054fbe401893b213e23fc61e835710f632549f353eda4ba4f9447c909ea7d70aac12a53e9927649749f2835712ae20cc9f38d391876427c77588f918854f9e5ee893b18814f9633e867f1c2e3f1292ed25d12a948be1d3922f1f894f8e4ca90b69dd311f48b8874d0ea6405477453e1850a00c2950caf316922bd453888630d464a8471653df8d463b52911c347133e488a9eec00d0a1e095a9edc50b006219d407a86408bfb1c5438b85fd0b394da60ab9368a7b31c544688712a7af05849e953d58caa3c329e9c1590c814f4607d8376a79f092c40253cd8f0e2e8a9e5d1bb17494f264368ba4a78f1f549a253c580364a7a9e1c9a325254f061c091eaa77f061438c53bd8036187a9ddc7d511d14ee600d84e2a76f0b7c21c53b582c21c5a9d9c15d00b94ec6406857511bd4ebe32f86a31d06168c4948b47168a2d2c5548ab5166a2b6473c8e730bbe3c344a3922908ca046c24c882b22c13a9e47388e10aea203475386eaa60b4c149d6c22500394eae1a58fda89df157c2774f078b463c1a9d4c099001d4e9e2ce87109d5b24a475653a5a1862e4a9d1c14d174d4e86470827505c54e7e38181831f8e23929cec2330fe54e6e76c8de725ad4e660f3822ca703118c9c0539792563aac78853958ada366a9c9c19d047d179e35a89670292179a9c8c495271f21b478e538d8a26142c07d81030062335c007538ba5ae4e266f38522a0531c7c81453878fa2166430991cf0e220d241a3801d1c4213a42258e14a70b118c9c1c49527031e2478e537f8b462c2a9bec7d10c2613829bdc5350a2d4de634d86eaa6ef168c9bad07512854dce5eb81b516e9401e8038b72a6e30c8c5b9536f82ba0fa29b6c6470c7a04a4082536b80561a5a9b4c05b02093b963cd84631dc94d9e3c4878518154d965e7806916a94d8638e9360a6c71c7478453618eca1e2c3c28b88a6bf3ebc60b865518714d7654384be998b169c0d78cc4a6b714ec34b53598abe14c42cf5357877e191c31e812926ab14fc34b535382da434c71a520f80d20c94907535183160634095801b01bd41f62d18785092a118c2c0907d1c594d3e259934d89ce13a429c8486a69720344019016a693114c2735347803608c29a2c01b045d4aa61588040a54f474c5ae4d519aa22e1253dc8f114f50f5e1c783d6a47f1e24953402383ea008a815c78925511dae407876a9e030fd478040e792be039a003c2f9000d3b463f2902a912b1e1491f489390323b42349c893007e2252347c68f005a1a4a850c5ab21410f5e1cb83d6a54f1c7495352af8f364aba011c95f004541de49a9076a52f207c7b04f0592563c12073c2f901cd45e64979178800f257c00350bd926242f283fc85f20fd14062809296846f24e411b455d85da15727a9c9351ea54a3e38f928e8a4724d429152178646485a8e9c32523a542ce19190b2a2cf24bc8b341f9908a07e28d3c79d234d459649791649def24ec77b508f8882423a822c571208939963928e64a64f24bc9934d838f16360a894c78f225138ce38f8e32840324cc1004467887a119a9a1c8f917910f6613283d89b8b0aa46e2523d834648f2248c05b09214d064758962a67f11f42ea533d8012071c79b533b8d46125425f917315054ce634e864f0dd54cde6a38e78a66b3c7c31e533395be0dc275ac5810f1e217c75a9128a663) (ReplayFast.packedGroup 6 0x2bc439d8c592a3330ac62b91291809545e1a08316aa2b31546088c7318d640b43978f38a71f405c63c8c6518da316c61894fd271d38163b894bf11f6418c1b5895b01f60dbca63803f007a003400484530f0618f427685030a22120c01888fd09b2136c3eb85d12a1206a40e1808512260fc45e38e052a222f0c792901719422f248a38b47168a2b9457e874318b221843f85511aa165444a89cc7f186a1a8c62955119792543ea86814d29bb5374615550d98961a8c616550b98f230c43518c4eaa1300fc01e828905d2104c20c8f63253e0212a5fc771007e0034a5f87cb0e921ecc3e684810a6653e2a83c495185d53eea7d8c36aa0b31fc61a8c7118a631a49509128aa0730c4833cc7918ca31b4a7e886d20cd540662a8c11184a31ac32f8edea9ff31e46328eed18d953461e38ca129a253ec4b394c996922c4ca6454fd98ca125460554fb982231e4639907f18d553e632294d386de53baa5fc771298e00342298783090e0efc242802f0a7213243df87d729a652faa7bcc7718fe30d46388c5f18a6203c39d94f59b6e4cc2792cf2518b21c9462b54d38d7a1b3434c9289078e19141b794f1035207646df8bc7202e3284a6994cf12ce53ce5a38ae50e862ef2a78c03f29df07c40d354eda28e533ea678c36994324a44958c728ee3531c01e8ca10e921dc4831847d08fe0dbc1b580fb034e00c43ba94b105120b6c3f0477199421d24a6387710d9a15a4a75d4eb12095316a628c74a9d719143ba836f034d1dc665094c722821dc43da8904a9bf242463d54cf98aa480461254c598de3084a678c50a97f4a2434985728ee345043a494c7001a12043bb85332512190c349836f0ee2069a8a0c749007e003431e86411206140c1b784811f53069c3e781f09943531c00690631942140c31d855f090613647d487110e261074a5f4fa9a98e418c1b7836b19420034281848301f600c47d4851112b6114ca6287c329b6450463d8c5f175644445c654cd98661a8c6285141a02e53ac1e3878322821dd40d381a929c2537ca6654eb9712316c63a9111174d3ea601f803d12061f6c1f881bd05b60a22650cca120c60dac4ad80fb06de531c1e38453251218f434c86cd0d7a3ea423c803129b20f1c34c8783202e53aca7254c5a98a1f6aa75d0170d320f1c3c19141a28206a4a7094e98e86539e4848c5ca2830a2415b94e1205a24a44b38b49162624248a088aea9b7070ca6d54e598f231b462d93e70e3e259ca71cdb70e753ea63c187d90fc6079c0d381a921f23ea463d8eeb18bd3ea687c94e1202e40b4a66874318b2301462488611f5153865708d3f121231bc8ec8c7c9943531c0068453090e0efc242802f1941537e816874329bb1a8c6244ca1a51218f432286cd0d7a0dbc1b58ca11209535e32f8c48a9ab0c5c18e833f010d328634c83c70f061f0ca6d81d91b7e43e4a6b90f929aa534c65085a3121230ca650c5bf0b76017c32f831906423282a6dc775034d536663b94d798fe31ec63891bb18bd535660c8c25183a307c8dd8c20a9a72a945558d3f19e640b44948966994331246508c50a99b30cc6158c311c8630baa63c6d3299a23e4a6354d19852304c6188c2f299f197c78254cd8c7a140ca65d42f12b5531ea6387492996418c23e847f06de0dac07d88ff0fc2069c01882150511532ea6387490da600fc47f94cb0f9e07c40d3836f0c81532e00684810a6618f2a64cbb317862f045df8f3917751dde3a4800d090214cc29c86430ae60dbc2578777034d531ea63836b20c5531e369897311fe1f6c3ec84d5298e13643889356a98f418c23c836f01f600c4a62c1bd051208540d354c392122f12a60c65f17d952fe320836b12b6244c4d354bd875600c2a5dc4d3297314e424054b781f604c41bb46d18da20102a5ac0310a16411aa59c805106a3f1c9e8d28527a152c615783f0a95f055c02d80a4a95b31a432a8c3ca95712542d184bf151628e2a54c02d005e0f0aa53c1cd06720c7a0d5c9a30355529629c853f0e35528e17087bd045d331669490d10b8633142dd54a1a0c63c7c322549f8cf23d144aa88391ad6049c098949da0c6191478f85d4a937239446f82a104ea1f2417150d9a08e3f1c86c54999cf216ec2d28c26a92f11b4272853108a15256018840319a9524e0df93989bfb16646fe54918f925032a43c607290d523e17a89e6a91b072418f45fb810217eaa45c2af03d952261df84e4a90f1ed47745485a286203c3ac5483870e4c9c50a8362a903274c50380eca8ff174c80a8084a8fb19242e6547b85aa089aa3cc38316c951de2898802895712ac00754758b3a1c6aa39c2a511c951c6446888b008151be47388df05020b8aa36ca1913ad51ae440898d12fd51a628993eca73b4e741b85467858e3d82a32c7a71709456651583630c924562a31c01d09d10b9e117822d04fa0b9aa30c03108fe1732a2fcb351f0d517613e82e4a8b7182c0fe85d0a8b3071c18d545786360c6459182070805515601080e0a8a7073c9408754a7b712942f951db8d824f6a8d8c2d711c546062d18e849fa30a8c1724cbb8a8626547e88435025e32ea7e8c54305023f440184d99868e10c421982db025e00c2691c5272361335603e831891b30e9c6df831900fa36b21fbc9290cbe23644a3890d0d460fdc1fe8ec71b45236632f89290d46)) (q (ReplayFast.packedGroup 6 0x4f5c02092fd07ca52841b5895b19423c7c31e869907b60a94159800d078e114c241802f0a721d0c47295770dfa56123a1c1a919421e0c3f18bc9037e55ec4b38b9126962d1c5a28ae5166a1d0c8068beeab0b06a434c83c70f061ef40ec95238ba20204ac2952318f5561665095711b6f317463e8c6f12ce36dc964555f813e4f5c02082ab1b36557c3a481a695db2bb463d8c0f1d9e31a2576caed21f1557eab1955e8dcb1b94a90558395ca1cfaac0c183006155fe4089326aafb43cc223555f8076088c004955f09b2174410a94a0aabf027c78f800d2abe120aab0d0172ac2317aabdcc7b18be31c48dd8c76aaf3405c3a1894517ae0e1c5d0557783520a9415983c70f061ef447281d913521044988952112ce548c5a38c5d18de31ec57292c88ee325ec31e4223813e00343b882230e92341497e80410202058431f8f1f0a16094c24088050f6a1f1c44d52fd855e1dae12681a684471dc404f800d078e114c3c18487077e1214016802f2512136426d863d02c201046cd824d07b60f943b582230fae1f44aba8dbf25f955d634c956f99423c945e48bbd12ce2d1c572873b202e5586638880f18ed088e0b0804107ca0f6c1268d9b00121e0cab08dbf0116069c0ec82230faa55bc05280df2ae72f14ab8d44f121555be35d8645135a0dac4ae5561a5120f1c3c1955a8ed71e0c3dd87bf0f8654844848c7518ba2e2c637876b17ed39767928bbd0e7e55845708c711cba31a2ab0c73f15c234fcab0955d170955860a6921318d955766328c630ed62fc2650cca12ab91dc604f95610e921dc478f956300820584ab193d3008155b6861910717bd55ae810893517c155a64b389652a16218ca86556597be37445aa556385660aac40247718ee255940b09562aacf008c5d44d61971e31f45d6832b171e31ac6b08c7caacb18fc07a95638082366c15581a6aac3003424383bf2abf00b43b85297aabe2e3c63f8c6118d62f8c6398bfb18f20b1c42f8381252d557e810955daa6631faaadc909298d55664d188e4a98f531c63e55579e4a1a643c195570e7e2b8469f8967171e2fec8898c7caaaf1b94630555595c234fc4b3890b18f9554e5b9914b16a51dc63b8955182c2056431f477180121dc2aa6d54d2a9f430c5f0554da1862f8c5eb8bd9029a2f7210ac1250209027e01e809f007e08541f955418f061f143e690c3179a2f8c5e88bd917b62f545ee849525423992989cba317362e7c5d68ba7172e4a8410c4e5d9a7e484a12ccc3718d639746084215a626027c01f803d00121b4c65a863d20c6140c082802b024a049c0918259042a54e626c85d09b8f0bb46e354f9a02e4c9c5ba913117ad085600684830e9253e447f88f9042a1f82576c90918ce30346378c3318a244a45768f3884332e8c5cd8ba522522e5a10ac1a712e6086410a843907d14c4e04f803f007a0034a9c87492a82140c288856909021ed43e79312aa97037c070812b011546666258bd917e22e8c8cc8b64aa932f745fa8ba7189e0e0c5b4531383e24c4aaa3c5a3176d551660f85a31861550e60e872518354c4e00481a704b200ac9895541813e00fc01e8cb307e55406a808c36aa7f2f442d18bceaa7b38b4617553b8e76250ca6bd4d7183154e604f803d077e00240068487005a1dc60828644813f00fc3b8906306de027c3a494f98f921ec4a77409fa0c60dac4ad8771001a0f1c2298783013e1f443dc84830a664a24659863d0d321b34a7c81a9179254cca9a95379e4a2b94578873f29d553e63dc87d3007e53e2a9acb4712cd54be5728af129d654a67928776a9d731646158c57180a3a7e24a8e648eef1cfc7688ba5036a2e1a04fc77720c60dac4ad8771078e114c3c18e9f013e15a4944952129d61ef448494c6a9d71ddc831836b12b6027c2b492890f061dc474f86cd0d7a54842b18571078e54bca9894eb035254a4a958e97220d40a66378c5d205231eaa99c929126231c2a98c41708262392a97c95b007e0034a79802f090654b63dd8904aa57548ca94cc6f18ba31ec6198c5112624b246db8da2aa474144488409f8ee21ddc8318e9f06de00343c1863d0a06159c288848309b21eec3ea8453013e2412a63cc6f18ba319c63d92131b6e3b4204fcf25007e00f400483c70be6174404f81f10102069ca6381a9220e31bc62e8c670e7e36dc90946e59e4a54a448486e518dd450662c886d18ad3a7e83180fb007a00343698cb30a06157c24184d909b61f544808e9f13161c4274fc03107be062c2e88e9f253e462c0e192868eef1dc400687770fa21f1424247778ee2548c3d8877722821b3448254d3a0de24428a0c7712a4600343e384810a661ec43e48749007e534c32147778f8e1b4c44391410eed548e3b8800d077e12143dd9522aa532594a93cb4715ca549639f94e6aa4718f436686d3120954864848c7caa3f259c5a38ae52a1324246378ed118b953ce17189a911c9531e63e8b8f18c244445d64e05807e00f418e808709ea0fc23b8c03f0ee2418c1b788fb1c0a1d24a5fc7cd29dd38163b894bf11f6418c1b5895b01f60dbca63800908a61e0c70286990d9a15a435e92892a3e136426d87d708f21744018950903522f1c5e1901719422f24a799146aa3f1e0ca8ed51b2a09510e1a09442aa0b303ca828c76aa373c9480b8ca1271e54548a38b4715ca) (ReplayFast.packedGroup 6 0x30346288c67256631d2a74c07700b9465624a9194a9cb31f46378c0d1866319c909849529c33a2c73254db98e6204463c464d92f61932a6ccbe917ca2fc48948bf4a79700f478f9550a2230bb41be83628ee330845ef8c6f1866319c5d482ed0b461c9484892128dcb2fcc9098bf08c9b190431e81591e3e00fc1f44303813e0f1c3c1864d27ae0c0ca50810306d603ec4ad84110c7a1dc41ed83df0fc61b9472190298d7a0102721c69908a61e0c36e800f0ae2158c2378473006223ec489810d2a3925d60e495168dcb328434c86e48fc71b3402047718c9a0c0c04f94a10206104431e869906d6256c07d836f27ae0f1c229877107e2477401f82a5001e11bc2398031051225d436e87e311f606a4650878317923c944b38bbd2b062d1a3f1c6990f06556c72187e303922e4464895549c871a643c1953d0f7a06a4a9181d492eb1aec48194f911fa26a447287d88dcb114c8144411889a003a181c64d27ae0c0c4ad94a112aa08542088e3909b2438431e897507d50c0e32693d7013e0f1ca6d957d22220fcc15782a5266a1b941818d258c1255ba181c6992ac2114c3c194e51c861364237800f1a4a0c0c5e44e438f06114c34c956129b2539482187e32b3e390c18194e10b9253a2181d04329b2259c5a28b35168e2b94aaa95792b0e0c0c5d493cb1741538694d85d1003e01ec0418227001e072423980309c87538472146e5a7ae0fcc01f86dd11fa1b92a8acc7f2a2a31e2372d3d707e600fc36e869927ae0fcc15282af20860f1c22987832b42136c48187db2b3e089c0d486e4ab43240c3ec559f864255529b9d373172556763c19028aaaf2f6c5eb8bd117be2f545ee86a323754f269e48ba2a22319349eb94db07e60acc99a9111054a555aacdcc5d18de31ec6068c3318ce4e4640a9390ab33318463f8c37182240d46359597892a3c72888d57d29b619349eb83f3007e0acc15295970b924442acbd3d72add565643692f312d940a6a908967168e2b944849028aafb536c1f5556f8ba20854a505557aa7a528410a835aaa7b1bec37e88e4aa7755f42915335807e4cd2a74c33906320c6c1bd81a9202e561c59c8ae529d154c659d890925ae2fda888c3c708a61e0ca7c88e52a62247c20883192b32430c5eb8bdf16ea44445c9553798e254d64368c68a9b725eca6d54f989aa14e42cd54db8c9a52840ac82150c7a14cc226953909051936a7c83bf0c9a19141b5895aa17334fc558896711da24c4604953d18c5193632683c708a61e0cacb94db2a6a42e434c88fb2add54d604f94f90c9a536cacb8ca1077e5544a8f83c708a61e0c3e887d30f721224020802f0c7a1b342b881d30d32244c47282e31ec62f1c5e4952f2a69536eacb83bf2aa20f1c65087832172562c02050b9877e18f2326d4f9077e554404f83c705660f6c1f282ab054a191431e810306d603ec007895b0c9932466488bc48c9b547c2298783217211b401882890352536c32687bf2ae9193634c864ca9b732843e887bb0faa555a85cc6990f065654a9d864d11f61e0c85c87dd1942536c4b39517168e06a4a9b50b998e631e4aaf8c3718d630445708d2d2251193665090b912121932a9dcca10d321aec481953aab2b1a643c188e5122626a435d86fd0e0a5554aca95998f7a556aacac32100424a7c80c957117ed55566509555121640a2a7cd4f92b29565e1df9551196556561df955107e60efc659ccb30081564e62f8c710e3e53daac8c4952301562e34c86bd2a42259c5a28b351212308462e8c6f18f6501c62854f9a9f2562cac68e0aab1f103c38d558d8822256aac5c3bf0c7a53e4ac583eaa17354844b38b4715ca242462e8c6f217231d249cc939126a24c45ed493997c624e46394e4398c231cc63c8e4318f9562e4ba8954a9f300ec1df809f0c8a2cc431e8699078e114c3c1958d12f6563ca7c87bf2add53e601d8b3109b21a6401f951f078e114c3c195910dba562caad803b16621f0c22994d9208608541e3878316462f244b38b47168a2b9459a910729f22ea2ac5c4172b15085602c8214ab23240caad558f877e18f44bd83eaa087410c5f0893918e153166108c7b1866168ca62558d80762cc415282b32a3e0f1c229878311ca25d43dd87d11cb6531aac5c4150e3554ee792958512ce2d1c5a28ae5166a562480b953aab13317c63890b918ed561e80b8944ab0b31846128c1118fe31ac81a902b18a955ee0a68c74aabf40b463f4b31890a12240058b30aa3f135429c8488a69714e44724743805a00bc1e042238992112c242409f813e4f5c020955f0e86558c11147438e924bf2111d55f013e088c9eb804107ca52841b5895b1e3e18f434c80fb07b60a9415582b3078e114c3a188fb2696536e7928ca10f06536c3e9951f18be31fc6388c7712ce203ca71551fa02e547c4b38b47168a2b9459a873b128a55de5f7838f1741547e6308bad18f22fec81689bf195d536e6508bc71792259c5de8b4715ca54a29a5c8fb001a244c6db94430fba11e401881c3051136de3e888e50a72120a3a1d55f29420dac4ad809f1e3e18f49eb804107ca0f1c3a18783178e114c65086992a3e2f223a1d55f013e088c9eb804107ca52841b5895b19423c7c31e869901f60aac1e384530f064bf40d4874308f21eec3e180311792536cabd91071b6d1d0eaaf809f0446))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30940738b9899a704d418e497d8a7e28d4a6147ed930e383a181c98f277d016e02d80970fda18d4181816119a60fcc4be8b2699a73854006904500811fb63f6805b012e555cac785cb08de334ca96941d2a5600f401d936f2af644baad4c279101154b63e8952ca6df0574ad44cd3812e016caab958f08de172c26a853f0fd24dbc1f183e119a63f8c020536fa83a25e49b753f1870e0e045ca536fa25e4fc4ab1863926de5672adec92f0e3a4a92ad4c1592b3b0174007558d97ae28ac5f747ed9202016c04b87ed02c218d418183f28fdb016c04b853f0fd21fb426c85f302ba54aeab183f28fdb14fc24490e10cf61714adc405b812e1fb4337805b2a560584aae88fd2a561a6402d80970fda19e482183c708a656721f7c3ef135251ce1599472aab7100c18c552b80b654ac26d83f2aaaf14fc870958d090554ae04b803f1e3e5634a95410d933e0432a95c0970fda19bc01f8f1f007614fc3f4867b0b8a016cadd86790c92114c241952b0fa21f5c3df891b0c8e0414592954caa5700ec82183c70f0654841f5955b1e4a1eec3e195570c8e430c08295a908064c440d4952aaab71e0c1e395270f76556aaddd5b90be63c7c0ae9554ab7317cc9b4864680b725ec02d55b7aac2410c4a18b3915ca1cec5de405b812e016cac9c00b089a4f4a02dc7ed09b6025ca0e86790a7e114c24184d500b6564c47c90430c921e0c1f495b52a4e23fc79255279212549a67bd56119ed56d64c68887021954c64848c5d17be31bc63d88152a6233cc76855938082136e01e81591e3e191a02dc0970fda171426a84db0cf2172c33d866f0c92114c01f803b05660a941f08f1f0316191c082805b01b6410c3c1897311fe23e44728f252ae2549e62e8c7b254a31d23f6c0970a7e114c1df8e150016027c3f686730c8e05844bd95272b1723f4aaec6dd2aab00fc1f9552792f605841f9867315f61e0c34c8161007e1b744818f25054a0aac49c83c707d6355414481a92a42549c4b34e058b463c526f5cae91aa624246108e7918651fb604b853f0912136c26c8e152a3e0efc32483c708a61e0c8218e052b6a05843f680412b161af436687d10f7e564cab093348fdb1a648218649078e1e0c3f687d10f7e2f24792955518ee56246f58c68aaab558482183c72669405e5c2955d18ad1fb63c194df054a0acc01f81610d3219241e38783202e1b7437b88e52ac2250c3f69520a02f1a6432483c70f061aec4818697026604bc99a94c72aaa405c19087d501c64142adac0972b1f0efc70a958d80164f4e04f8646a66b3c944a18b3916662b9469f955f0e7645044b24e058016027c4bd864699ef2b8c59a89432b11027e09481590209025e04f809727a63814ab1933508ee4f5c67b8d25001d55ee3b7889aa66b025c702956327a6027c99a81611a4a55ecabec471001d55ee99a8161012e558cad1880329a315c4020543ba50a0c72702d4d127ae4f4c99a8e051a4a025c04f943b08de003aa1dd0e1287554e69688cf6a9a34f4c04b83bf287720241b78644a7a7025cab1809f266a4f2e822927ea66b025cab193d31ff73fec02050b98c7a190487082152a713816ab180968fc72684ac7464d98ba31f463d957b18cd0c0e1598802812f1934181895b06d60ea41d5809700610c0e04f83030c9a1f8c23b94a11967040c00747e3813e0c0c3a4864d266a4f2c1e384530fc61f143d987cb2b4632cc02087710d7a1a6436695af217254145528ad3177653445da92010cbe50ecaa24aed9d16484a3f1c09f06061d2432693352796114c3c18aed2afa1f8c3b88d250822003c02084750c8a1af41b7836b01f63814018828905be0b6c88394c48fc71f8c3b8557d95da4f2c1f85335807e0aac1528f1f256a1914007836b01f611d4abe4d25808215a495a4aed87ca33a43b8ccf5082218f2326c64d0ee256344aa4771a7962bb43b8933507e600fc78f863d11fa349436e533586061dc423f847715da410c3268749013e0f1c3c195b5001e56a499a86991792259c5a28b35121255fe5ef8c6f18f631d4abf8ba8a66b2bb49e59334ab6b0c0c3b8847f08ee19343a4809f0f061f2400795a92b67441c5e255a988063a8299ad33507e546566048b8718c630bc8ca8b6681d7484c5ec82ed070e03ac993477195da19349e583030e920f1c1f9803f1e3e1dc43e287cd0c8a039410a840b2b5155beaa285a32add56c64a3865f183a3ec460f55af98e631fc6128c1118f231ac9598c54ab5356a4ad6cb912b57039c5d755a9a0862f8c63f8bad29b6520e17694828ee32bb49e583f3007e3c7c32683030e920f1c3c1863d0c8a085420587712b4e1edc48286bb2a39569e8839566ab4b2f8c63f8bad29b64c9aa8ec7832ada1f3c6b0c909184231bca8e8c7a8ee3410c3c187c90f6255b435d8d61220e1dc2a72c90929c9559e5ef8c7d2ace2e2aad1c533089a1202ad0cbe118fe2e340118baa95db19341818749013e1e0c1f0825d2b4211f423f94a111fe25e448088f912f625cc31e8f1f0abe104407c8031021a1f8416d8289081e1c5c57655a188a61e0c48088f912f625cc31e8f1f0a6611342af848109b21f1c388959f92125312ac1c4030639193632683eaaafb0a24018557997a2039c5cd556f902230baa9ecc73182231e461b8c6b092a168c392885f1de5548e1c18b6caa3b) (ReplayFast.packedGroup 6 0x58261c38366ac0f50dc4025605838653bab01c249101157ee07a80ff2bf5398e5fd8be917da55ac731560180f2003aafdd5fb006157fe31e95f10c8957f63208c8100b257ee897800eabf3085418e55f7986a31a47168c0eabeb3ca45c855f3985e3134af08da2abe3056c10a490f8642243aacdcc911721475e484959a964b038c59291d701bd557e6308c7318fe557c4df8f10abdf136426a8710abdb2ef45e0904d204d57ae5eb83cd17dd531e48494c6abd3438424195e78a7e18f2af2cbe1079a2fe2af1c86d1db1531e5ef8bf7079a531aaf0cbdb079a2fcaac6c6791c29532616c88e49fc719bc70a4f058c7a42e401e8f1e922324446374e43a89e357a04bd58d128e3c4479a405b88a61e0c1e380970a7e016c7ae8fe3089a112ca6884db1c861d2423884770f8a1ecc47c86931e0a00aca64804107e23e6c1ce869719421af4323857306de15d414482b711fa2f24aefd5c912ca3a2caef55c9ab92218c4308c62abbf25945a48b13116631946058c311d4631b2ae4cc6510da31b2abac2191d7255b2a64c649078e57641bd836b0752191c6508699178e251c99acb331a7e432a782c649078e2bec0188ca101f604cc33a8647287656bc34c8967168e2d145548b3517762f1cab68e29266a0f6c02086cd176a4804782533596962b645e18e8d17c9390e02d8fe329a23d7404b864908a65324337867908de390c47c8ca12ac20f1c3c188fb266a23f4a824e4380b63d747f18097299250742e5866f29a2136c00687d311f255d41f8839d1c860754a73c33d0631390e04b94c9283a016c7ae8fe329a2136c226844b11f219bcaba83f111fa19e433d800d0016390ca73557592265722a64c05b1fc653442268f5d012e14fc22984890fa21efc3c188f9299219241e38ee32ae9577635e8572aaeb3284ab095dc9dc70ea477154c9878e2bec01880fb2aea191a7f1cf5d00b6025c29f95db29923f8c3a487b3146a507447c95ba9fc7532404b853f1eba576c02d87e9090e120ca0e84d50f7e56ec1f283e71fc60102a64c0970a7e3d74aed83c72bbe1d243d987cb146a19bc33c88f9194223f4a828bc9299255a2aefc0970a7e3d74aed864908a61e0c24384830cf21efc47c9561078e3284aeed335178d576e3e287d10905576615582a5051157464088bf4a9cf191c1b7836b0512236cae854d1889a2024ab18ca306de191c0b094d0a1cb37aca73890918de439463a55d78e7633cc5718b3b161e22bc63b8f1118d95756ab08deb0e76539aae9c24b10115746465828928e6230cae7c57300813b066308c791d8231faae6c7c90faa120aae5c3f109b7058426d5155a2aa30aaae4c03f29f251caae3d285287609dc0e195c599660ddaae1c90918de30346338c75186631ec7618eb922513f8e369888f1fc557065c88c911e4a549c4858c6f125631eaadfc87b100956eeab1824b100a2024ad3c5111135564e0ae804088172f044088bc287df2f1c075d10718de2e2c6338c7517ee2ea4495881110be47ea02dc0970a7e016c3a480eb2ac654ac1f78f5d0f9a28d433785cb07d6102c9e5d0c3175d0fbe00693cb07dd55e6abc8c36aabb18d440185711135487e2e2921ea7a73c3c5e84e7f8be62412256c27906390fbe005851327a503ae02d8749012e14fc32483c708a612b40b083ef08e211dcadd8e7f0f8a1ecc3e688fd2aba1af433a8673008200c415582a5051203ac20183eaaabb0584aae4e0f932a383aac5cb8f175a07fc5b7551da1862f8aa72cc55184a2eb45fd935316dd39feadd805b07de11c4ac58e7f078e1e0ca724e7fab76016c2568161012e1d2429f8e7f2b262bea73fc4ad0d7656ecac5805b07de11dc23895a71cfe1f24a8e55a7812e016c1f784770a7e12b435d86970e9225f2ac5d5bb00b6025c25687490a7e1e0c3d887b71206569c0b083eb2aaa0fcc20186dd05560a941448f398cea00c2782cbff185230bc61692b318610fbe2568161012e3c1433795bb2b1656ec782805b08fa0f1c3c195bf29ca56ecadf80971e0a19bc33c85cb00b611f425687490a7e1e0c36694f91e7205843e483ef081639faadfd5bb012e3c1433784ad02c2240caae55bb92f612b2782c4ad02c2025c02d87490a7e1e0c70c8a350f6a1f3c3e3897b1e0a2bec33995bb2b4d564e1f583f31c1e355420d9592ab77385c69589ad08360fccac9c2ab05113c163c195a71e0a2412ac7cc230b4630d2782c6bb12fa1a5a256c0972b2612b2075d5a126de3c14abc8e79154a2aa469f8d2d16720864abd80eb17b53c166398c3718f2168c7824cd3983a334c612557b9d7a55b65d38ec31749555e6108bdf18de30cc6338ba90b4639e439282ed04e5550663d8bab1ba22db2669d213183525f60998cd2895b016c3a4809712fa19bc23e867b0b961714a9595572ada1ecc1f59555081612b4add9540aadb19e433785cb08fa14fc3c1956d1e731f8479c83eaaaab00f4aaa556d8cde172c3a487830f6e0fac205956caaaf54ac04b897d0b96016c23e866f0e921f243e28e7f08160faa73fd0c317be2dd45c98e7f179954ae47c8f5d8f06530a79cd52b121231bc63d8c51181a319c63a957f1eba3ce210cc219174d54b66388c0f186a31a48948c76aa57100ca53497d80b61d2404b878312f9105e2018316882b105420b8718a77f069c007536f979e)) (q (ReplayFast.packedGroup 6 0x25dc3698971001e2394a4d804121f30a8c0d34d619cba36fc3a4805b2a364ad422987832d461f842408d21005a14e4a6a837b2d7235844d3961b0e22180c34c86bd2652017c95596bd2b9232844b18b47168a2bc459a952d21f23ec488056bd9006590444d56b99cba016ca8d92b51b7e5a8c3c196b91ac33584b5dd289001d5ae602d951b2d6b1afc31e56abacae2f12b51c74908f64a14a1d837106e63204af7c247001d546e29983bf250a1d241b883732876040c6408247082139767ae84171cba5634b594e5d9eba23ec72e5457a18659e4b3d8bd716ea2e4c5e58861290939767ae8e5d082e546ca2b46db807e1b6aa8dc7d121c2546caed4447888e398caf9903910da5432a2bcf5d1cba105ca2b90e10906546e29f95eeaa1f5454a82938f2a1e546aaf7c9192a9b57fc2e854579eba1f5ca959457082e55347ae8e5d2bde172cb23d41d2c43246cb568283063157f60a68bd6abdf136472e85d12bde5aa2223cbc7168e2d3457289c5088e3b445de55ef9cba11e47ae84d90ba2020c018807b28ae105ca9595fd11fa003c812912ea8af3d7472e860906b6105c7f194570fa257baa2bcf5d1cba18241ad84171fc6515caf7d0e12bfd515e7ae952b0fae5a9472e84791eba18241ad805b010600c4a2b833d08062684218827d062d515e7ae8e5d0c120d6c04184171fc64a6c26a93159226180a72ece5d1eba105c24287d70fa25aaa72ecf5d082e12143df87d70fa2121c70a952b0f06515c22983bf1cba0cf498a95ef2bfe0c62af7d56b06f63accab08bc7128a56de59c8ae52bd94c566308c7f18d631e46128c550e3a408498a4e5d805e1d0cb5181a903a6068c4048f25252e2f1c72e95b71ea259daa2bcf5d082e12143df87d70fa21364243802d077e547c70a952b00b658843eb833d134257bcaff864528ae002481756219c2a0efc243802f005a1d0c17596a303a6068c0d080091012591cb1086930d7a0ad402044179eba105cb5a8913293d5ade5e18b7321da2ec2b5ac4171eba1f2c70c96b392262552b58d5c91ea65a9e5a38bbf2a0f2a1c5788bbb2a0e3994b5394fd18615a9e5439098aa7b54f461244179eba1f343a4952b2d4e105c2e5866f2d5a4f2ab57d0432a0a2f24ae48e63168a2cd479a56ad92360c6a20bc4171eba1f343e296abaa565a92b54d5ff29423c7c01e8214ac53039c5c84417ad4e11fc7ae87492c520cf420b5629ad4e3d743d987c52a5658a475991932d513aceb2091ff1d6558a67ae952b0e921f143d987cb2d4e11fcb148f1f007a5aa6a50821512321742b14c5110b3a246447e89131236174494d8317010658a41e086030c8209e48128804ad4f3d743a4952b146a1f2cad18e190f9a1f143a496a72d4a1f2cad18749067a57fc18d56a78f9a1f143a196a32d4b56b45e456a3abfe0c72b50cc57170a2fc458f8ba2ad3f2c3c457569dac8a306ab25d64b18695a6e63b865f189d5916b228c68ad330c7418b8343010d4e269c48a2aad2f40844a356959456379c76c5693a042251c9f88be3172645bc5e55691928e4fc45c98e2917955a3e821952d1e6b251c4a18f3510222f745158bf4ad1b1dbc401568b926a148c8a78962ad13039c76c8b94abc7312c5ea95e317d9111e5ed8c71189a2fcc5c3844716cd5a1e46d8436aa43182c94d4e51aa42394483d890918de30346108c3310da1c9495e568598e230bc626920118395a0e4b395e110da59d2955cc6b184a304461b91490b7e4aac55256818d7618f2b3fd327174559f640888aeac37269c35d863f0e221804b0d4d5b8806356ab3dcbdd01ce2e9ab3ccbdb01ce2e92b3bcbe117aa197c5e7567597b20f345f8415782be055ab39c909299b533463e56719e1e2f520abc1570c7d45268a48c24acdb1b04b36863eacdf58f44b153d38e0610d2731ce631db22f849e98bd4acdb053c38b566b80fe516a8ffc51123fd598e1688288a86f50dcb3151fd8a2247f2b34c6a317a1453e8a78bf4ac5358a410a566784fe0f0ab32c5110d7a18f2b31c80525524efab30c8ff27f9541e6318c091cf6541c25f565f86c20514077426b916609ac456423f86ce0d8c14b823eac1324bcb04565d97a2592c75e51c58daa00f48e286410a663c7c43d95faacb7589c0185659871e2f2ab2bcbb32cab3b3c5df565390f625fa84ccbb317762edc2c0909893c3049c4f05651976638b45df5099976642645df564f9836304c7168bfca47304c491c564d80ee560ab25cc290cbe304ab24c431086a0d147b85565aaca2e4a0dcd46d0371015e02b800ea3772f245de8bc1178a46ec5e156478d825882b22c65f1895590e19c831aac233064b088c22ac83200c1568808ac7f0cb45a9563d977e58ee4318bc29f07566c4854ec198c23e0c7605639848a58d40075637a64e2ea2b1ac1e5034d58ceb03800eac6330d46118bab1ae22db2b17c9090c9958b60de81a6ac57491c06f8345031558a601d889b2bf557f631e85110ba242e4afe803b113556f648495bcac4f22441228804ac4b03fc00755bd97be317463d8c672b7a31d2b11c81f264d58863218713029e0412b0fc9bf264d58760e48316ac37269c38b814f030d58665de9617829a2f0ab0ac14d17e9584e9938b9eac23307c0a68c1aabe31ceca6b4f059e0a5284af885d0ac1f15ac78f560d84ee2012b05c17d24ad) (ReplayFast.packedGroup 6 0x11cc01882d30486239442e96b5030e54845e395992a5e4b6ab69c44d0c8a03ec36086bd008226743e296d32a3e246438d56d3933a1ee43e9800d0c1211cc38d803103de236c4608fd4abf34904afc5435a86a1c4ab5fcbe318fe5afc1c08bfaada3197c9c45683ad06258ab65cb99036a2deab5ad43106e1598e1219662ad4f07bc15a53919846304c5fe9391183556269e4886d18d20e3c5f85535a8ce54d2ac3c5a31c59084e1218213051154b65e28c8d121550a602082e328514d2e150934aa9ff0a841b854f7a85209d41b854bf84860dc2a14c5630ae223929a5c243055a4d2c01851ff95e2374a6b0d19323fe35827e1c2d52d853ae67ae8e5d1f8650a475c863d0c821dc4b468f1f06da23ec141803f297e57a43eb94ee9d733d74b598eb8a9e330ac6028c5b18c253ac9508c48a77f318c6398c09185e313463695c92542374a75ccf5d11f239747ae94291f86449c322837b2a5a23ec1b6869908a61e0c9df8eb929db328479296bf2b92258c5a38b4515ca2cd4ac395889d7332841bd87830e921ecc0d381db1d7143e665094ff12ee451c87c8bc0a77f3f0c72e82231eba50a4a9691270c8a0db407d91930f8a1f4c3dc95db005e14e41e281d929e2267c9df54299f863d7472e822300b6256ca76877128525a32a76c8f9224e191407d91930d32114c3c18ca12d9654b41b88247049a00c402086cd0d7a23ecb5395612a1e3c943eb847929ee5ad44a194d725c61ddc5708ae91a7e354ca7656a78062328422987830f9611fcad795c92d4e258ab65d12723261a6422987830f8a1f443e987b92a360dc412680410d9a2f1c5df8ca1179254bc5a38963286f21b45e04fc39cba3f0cb658cf50c7a1904149810105061444a1b800ead973d74b598fc31cba5b1cb65805b1cba088c299863b077e4384a1884d90ba25b3e09888aaad97016c72e8f5d04461f2cb6395a30a6618ec1bc943104962464455813105853f0e72e805b2d963f0c14956cb80b639747bd96cb2a355b368c98040ad9718ec1b956c982620172b63c64506da2022b62c6d50206337c69256c383ca0ad2b60c37b12125a7ab5fcc6118e6519c63f4e4f9c9e534c637946718f55ae65de8bc728ce2f02b5acb3916662b9469f902d2d4757244b154c991122634a64569f98de31eca338c5cad3753e49df568d8c7a190429980fb0061586e3c1824706e20e747c1cf83178954b6893951ba56a003aa79c10106f13e2e73b88611f1552ee1d4895aa8b3091c0d353df9786450c5b94e95aa5a3a54b185315981231b49ef8c4c8427084c15a4ff393463fca971d69b183d3e161c78fb09b6f59445db46fd84a60de2111ce5d00b6088c37e853f0b9650743b7d2851f0a50ea37ecf5d12323d7447d82230ba201ec7ae88fd001e3d742298e5d044636fca2c86fd2536016c2e8876f2bd21a6487088f925124c54041904b090600bc8c986dd007e15c46db4f759812318c5b38b8725c646526dbc7d31226246c6db8f7505c54c566508f250f065454ab095c912c6538c5de46fd84463d74304835b00f6020c02d95211cba516437e90e1090657a48c985390d7a003c020824d06e20e6c98a54598e9211fc48d9286921f0e6c9884775921e0c6a3b7c07b01061bf623c9285006257bc1b842239cba016c111853f1c2a3864942837302065a8a111c05b1cba546c6df92b504461364a5d848509021d24016802f22021dd437e87b30f621edc30d862105d64b5447f89a7001e516438b86bd0edd516606780d728b11bf672e805b2a36088c26c87750dfa246430d47758bd218f237ec22309b212143a48e5d00b6546c95a86fd124a185c79b46fd80b63974a8d92b504461364242874929761dd400792d50dfa18f2955c31d01a60c5a37ec6bd0dfa4efa3bad681095e4ad43f096bb001e4b54b5a92aa8447397402d951b256a36fc22987830eea121c242951f044600b40178f5d0fa21f5c3df94f3001e4a24b4f837b07363c94ab0961b0e7633cc5718b3b161e5a345c68c6918ee31c45fc885f1ea95a7e1b881a32d315a36724894b2cdb2eec32f8c1cac373c94ab08c5718be316c5c18bef18b2535c495885f058e33dcb4f54f3a56a36fc47c92d5001e4a247928ca10d265774020824d06e20dec1cd897705d6572480b82b503b61d9c5e38aef166a561a3b7c04103d609343b782b4a8cf3b444df8e489c9f31745c18e4f17dd4efe020876b20920a8c47252ab8d26577495552d582021b0431f52ab8ed6079402047759cba016ca8d92b50e921dd43e287b3146a00b4b4c837b256a36fc47c96bb0c8a0db495581db277d4aae3c18ca11d733ae45e051c595e2098a87ccb47168a2bc459a952d1cb23ec46324eb9977e2f0c5e382631d723ec24bbcca118fe31ac63c8b8f17f631cca6d885f28cd1dd63a48e5d00b6546c95a8dbf12ee3d343da8481005a14e488088ff0eea5a3422987831206567a728c86117851dd63a48f4d134e397495a87112cda1af43ba800f0ed71dac0204d61ac8201024bbc7491cba016ca8d92b51b7e1e0c6b087c70f921204016802f0a7244044bb91c52556394431e86cd21f22274824800ea1f326a4a4d94f311ca43e400752aba56a5aea8e2ce5d00b6546c6b092b50e921f1c240802d220225dcb408904a2030e6c27a92d492ef47143e384810a721d2472e92b50c7a))) (q (q (ReplayFast.packedGroup 6 0x5734af782950206393e007824706e20dec72755efa83a092cb4754298d9a19e474f866f283a0754324805b08a61e0ca14844d08de191c3ef95ef23af475caaf55ef85be332481182792c9150a6366941d0a7e016c72e943106e60dc408195ee9d3f1b3433c941d0a7e192402d87830e9211f43e484771cba088ca1494572d1e3284a6f837106f6251c59c8af129a6319c63e8c33181a3a7c637568fa83a2024acac6390529515e16f9431051150a623b941d0a7e091c65990aaa1d71f143e8848883ab3d7447e81d48f7f50c41ba41d59eba23e40ea47b3979a2f545e78edf17b107560ea8f5d0d9a18dc29f805b21d62bec33986790db61ecc24487d70f7e557414a8e0b27234b6c4898d2aa5b7515ca8e4e0b932a382a3d9c6cd21d619cc36d867903aa3d7434c84530f061ecc3e5955d2a7a4b6c70792f3ad622eba96dc6cd21d64e4457d50eb83aa3d7436686990a7e4b6ca1486db25e6121c24487bf2aba43aa979cf5d11f64bcaa8ac435124210ba979d4290d9a5074979846f25b6075434c864908a61e0c81295951e4a5414a8a93bf2b924e5cb42d4f118ad4bce366863700b64bcaacac6cd0c6a328c403824b1cb950a696d81d51eba1b3431a86990a7e192422987830cde541c24496410f7e557c7928ca12d4633dc5a252db83aa3d7436686350d3214fc3d987cb25b64094401942921d61202a14c6cd0c6e016c23b941d25e70a5472e52db9eba1f2c3e687b303aa1b3431a86990a7e192402d87830cde19d435e86c10dee1be424080312d7a0104006953d19421a4cb518b47168a2bc459a92db2d1e0b4421a81ef04f20ad296dc7cd2b2907567ae88f911fa1b347ae87c50a7e1f44244866f0cf250742e595db001a1f4c3dc86370d32016c22987830db64bcc855825d2c4250a40ea90c305be0a24aa7837b25b54bce3668f5d0f8a14fc3e884890cde19e4a0e85cb0fa6576c3dc86350d32016c3c18ca3199247f4811885d1186092c13c82770dba055421a96ad2a3a430c7318bcd17a24bcc5ec56638c6e42aaaabc1671949543e4849556a72318dc02d8294a06f2ea463d8bdf070e5a7a3f3c7e716713c1681189569d733ae44858c7a9d73408475c8be317f640dc5154eb9a072242c5a38c0d18ce46bc6194cc79d7231ec5d58cc717f13ae68109693166634fc484896318f91f0612383788d9b3ae42268f5d2d661b3431e47778c224a6a368c60928691b367ae88f90f821ddc75c844d1ac23d7402d86cd007e00ec36893909663021c59146d19e0a1b34226800b08a6543ca8f8b310fae1efc32286d12cc52cc601d8b30abe33c94b69550f8d9a1134006800b08e211d401f859d0f9a1ecca8786930c8a40bc015825b05d65a9aa87c6450da326848178e470246249438d46cd8d32541c78290eb0d9a1b42782c47712323c12a83c6bd0d8201023e0cf5d11f21f02a6cd4d917e51f063e08eb9089a464c3bb8d611eba541c34c844d2326010436690eb08a61e0c23b846f11f6543aac8d589001a07543ee846d2b09541e01f939191fa1b72594cb29177543ae47d8bc91942114c3c196a3168e2d145a58ae5166a2b645e390eb2ac23c94af88f0ca1d71e0c5dd845308e2541c63290eb183659147464f7787360cf4ac847c19d7211348c986bd0082358402d8f5d11f2328435d864501f61ddc34c84530f063ddc9c896850fae1f343e095611e4a54f4b518b472da72b94578873b29d55a1622691930d7a010447c864501f6114caca88fb2cc544c689890271749598e5e490172b332ef4b0b8bc6ab2b00343d984750d2607bc01894f784860ad4a76c27f06e14e46229878308ee11bc239803127221f04167869304260deca76539191f61f727bbc69908a61e0c4d0958927221f041a382d51eee53b29c8d39129ed44c68139131170d56461b882a1086153deac4800d001653dc1cd910106e209dc0e954f7ab121a6400681d511f653da912cc09170e30bc5d28c1d244a2d9aa7bd58908a61e0c3ee94ed08da0deca7b55898e9211d4ac2d43129ef598c018539188e65ad412180308eef3ae422687771eba1f443e2800b27223d7448c8f5d1d7211346b087770f8a3c12a14d6bf20865654a978b472d054e46244802d205e191296dcbdb28ce2f5a723c9e1205d1dde7ae8e471eba1f143e894f7091200bc75c844d232623e496d877711fa1f4c36e803f122650a23bbd2db1eba1ee43e887c51d7211346b094f711f21f4c0068489005e074c22987831ec623f4ac28ca10d322f1c792952f16722d1c4b1914127221ddc5748d532d0a21b4a038c4aa9ef3ae4226864501f611cc0188f5d232623e46b092db00b6114c47e95911792257c3dc87d30fa21f1434c87830dba54d4942891329ed54d65de9533178e54bc5a3896317825624a9a55918062267ca1882df123610c296dcf5d133a255475c8f5d25b65642acacc71181e31a461a95e52b29564622686c10fa21f14ac88b3196621912ac8c6092a994e469c88c1ca697301460c8c2b2b22315a96dceb90d821af40208f5d133a113432280fb2696016c47c96410f721f1435d87d30fa21a6400684530f065b4c38192db091200bc0e99599030e5b541a18b2300be2ed45db85a30b7e2a945589650adab0f141b855999942267416c81851ec6239442e959912c62d1c554952f2c614b6e650899d08a6) (ReplayFast.packedGroup 6 0x574c323810109121364a8f87e900b61e0c2f982e90c9a1f6c34985730082242c1678213074650c4acd42e98c8e124400687830faa07bc5e287d9117e37f405e876f220d03ae7ae88f90d9a22d4339844701d6105c23881d51eba19fc226864711fa14fc8758e0b0f9a002c082803b05d2003401e8afb0e92114cb5e825d0512385ca8e878325e522d67ae88f90d9a14fc0ea844701d6105c22684711eba43ac47e800b0c92016c3238129020a00c434b803d029e5af445a89a128162494219827f086d22d649c8bc9178e3cd4ae48b3916662bc469f94d91db22eba3f0c9191226502a3e0cca3199209e467544d59ea22f22264ce17255504ee09d803084470c8485d40eb81d623e4366805b04462beca28805b0d9a088c57d82950c7203ac3f0822309aa13243668afb0752075429f805b19d60dc42b982430f811f8611186cd15f603ac3398fd5088e075429f805b2b4612042d0844b0c8e04041d48ceb07df50a41b8422381d63f5422381d50d9a14fc02d84530f0622d426c84d508e21f3c480822307de25dc3f0869692ef19d475c803087df0fbcacf94310cea00c44c7830306e20d4c13a8430916b03ac7ea844703aa1b3429f86490f06568c32381290062574c48095c281d73f543a4844703aa1b3429f805b08a603ac3e687cb146a568c005844b0c8e04a408080312ba639fc45a83a912263d1245ac1290016022c3498031004219243c1869711fa52bc4bb94312b0a01042b985750e0e1c2c06d951517860adc74a8f83116622d4ae494da9f072c445878a87166a3b0c8ca4e7fa50a5a624bbc693001a07bc005808b12ee15cca7b804092ef008432485750e0e1c2c06d8bc31d2a3284aba90f916722cec5788b1329b20e3c4bb95c9115a20445e040eb9faa1d2422381d50d9a14fc02d80eb15f619fc33983a91e8a26b4ac28f830992135475c86931cfe1f062388e6b0f813e0ead184810b42574c22586930c8e15cc68340eb8d9a14fc02d80eb00621f8607d90aa81d73f540ea86cd00b61f8426484d51d721a4c0758e7fab2a15ca075c05b0d9a3f543f084711d72088c3e7802b0e92075429f87831cd6537c07595850f83010408087c1001d1f8602d86cd03aa111c29f802b0d2e568c2408fd50fc2574c349829502024714005844b1cfe3e0a8e2c44b005614fca18958905b601042b987090e1610d27c1c7831f0543e64a389432ada3a7c1c795d09fab111c0ea86cd0a7e016c3e287c90f8e43e4ad18481001a112c85588d703de04a40808041006222241698fd4a1f3111c0ea86cd0a7e1f1cad184810016112c323812923ae39fe3a4943b250e021c06980c11cfd40de3c195b29d3f31cc5d2916f17e51f6632381010fb239747ea80409cbb1644aee47d991b60b4cae744478fb223e42234cc783920c6a223c7d903aa1b3466388fd0cde111c33c867b0c92114c3c18e9f1cba002c226846f0c8e041401e96bd1e4a3284a82938f254a5a1274fc7d90d9a331c47e866f088e19e4324805b08a61e0caf78f251942557c67b8b452a225a8a663c7d90d9a19bc2238679283a19ec0ea853f0c92016c3c187490f9a1f2c23b85a11cba3ae43498ca1052a040c31c810111fa12bca828cc70ae6003cac282430ed60dc40ed837b177e43e44a3950b167247145e04cc78d2612bcae744478fb20754366853f0f8a23f4aed800b0fa21f4c01090e10cde19e4a0e85cb0cf61714324805b08a61e0c3238cc719423a7c9b48105007a00ec0a794f9113a036c08684472d7d3a7e74f876f17922ef45db8bc72a5e54d459c86a31e22313274fc99f05be50c421a843106923dc2663c7d90f8a1f4487081d50c8e1b3429f88fd0fa6576c3378679283a172c324805b19463324b2095d310ba21f4461827904ee01040a79515063a331a727c71d1ba5331eaa7951d20425a446f38e628fb31b3433c941d0a7e192402d84530f06549c66387d908de39741118e9f052a040c007824706e250c4ae04cc7998e1b34a938679283a172c22987831c9e11bc3ef95712b6a40dc0e496432a6140de2298783121240daadac87b194555c602d81d5198e1b3429f95270fd2393c22688d7283a11bc3ef82dd0c8e19e422987832ba6040402088892d82084a46bc88712fe235c2b94e4f998e016c366853f2a4e19e4a0e84530f06397411184832b9a42ac26a81030c720404ae98e4f299256d40205527998e1b3433c853f0c92016c3c1847d08ee240472e95272b863a7ea0e8e9f2ba5549e23b822323af1e0c3e495b2998f1b3433c864900b6114c3c18cc723ae1f642378e5d2bde3c946509526a8af0794b1651d78d9a507402d84771cba088cb0d8cb305293ae6aca95d2998f1b34337941d0b9619ec2e281d50a7e016c3c18cc71d721fa48eb844d08de191cadc87df0202515c7c181c92875515e16e94312c920dc446b88bf2853090cae751d78d9a14fc75c8679283a016c22987831cba42ac0818639001e574c123837106f65ae275cc6cd0cde19e4a0e81d50a7e016c3a487c908ee397474f8647020604040078247034e515c0f889a9007e5a6a74fc6392155331e36686791d3e19bca0e85cb0c92114c3c194292d1e11bc3ef91d7089a328c66495d310ba09e413b8cc7063e0c8419f8eb92ae25332663d673198d5a3ea1486cd0cf23a7ca0e853f00b6114c3c18e5d0446)) (q (ReplayFast.packedGroup 6 0x2a3c88d84ff157a0bc44db848f0891575e1c495d6addf0b8419c89a3080610c2ae7c5972b9d543ea8784faad7f224c4df82c8998b118c5718d471989232e41b96be8d4f24a435386a922ce575c4e988cb12c959ceb398646addb0e8cb0e438990560e247d056eb92864c9cb3b56e98592274ab73cb0f2dce0102a34c00d28d15b9e43f9606adcb268c6ae56e397aa3af45cf41bd837a092414456e18a262c52b6fcbd914562fc2b6ec9a302fa3572b6dc12d0e2d5b662859288a7673c149d98040adaf144c5878cf703a95b569168030ada703ec32356c1a7a2142c40453d1a7a200c2adcc5972b715afe1d182dd0496072414456b99c2e2562b59d24f0dd6333c2a586ef953e1bbab58c04102020a549c75477a0b251dc00756ad82fa0102b53d2891ef6142ca18569f92522ce408c8ed1879e3b42b4dca4702315a3e43984990ec95a161ee80408ddf32942c281670ddd59ce9448cb2a727360c4df95cc86cb2b8c52a8d8313b6333c51b8ca5028e0d949c98362ac875074149562da8625702b0dc8350a16165423c86770a8957be03a800eabbb430c5eb54bdab825144a5e55db9c2e256a6e0cdc121be259aaebd16721bd575694295c186e60dc407d95c0ab9f20d412e95b8ab9b20ac1c88fa083bf077c43a92feab8714bc39d55c1849600c2adeccc9001d56e641a850b2b6f19c42a255b595f60a4a990c50b0a894ba61cb92e892ef181c4bb520984ee4c82768c393241127ce23288290e7505ae0b586f284db154c52e411f9262258c5a28afd166a2d1c572939725923b447248d150a5609b408f855113e6297297dcae3166a4beaad9c9a3030a37f2acac14f2b23048c0c3558f8cde2c0aac4c1b525913cd657e8b351e223cd468a54538942003a199c02f28a50cc61988333169d56165ec886d17b555d603d85d4aae355c40e78afb230555c61418839038e385c28593ecaabf2bec4ad554f8d821902a9acb01169154c6334866713a5549e28990e525a2191c0948ed6993f183c64f45c18e8e1702a92c07d063d3f5639387649df3020c7ea44c1937a2a8c2604a5794ae2d1c1b0896504663be27b9c38705da0d822c3c1df1ee5130626084c30a4a161aa88c66f2a41543e548917680b71d1402d55098d320a4aa7cd66f12522f1aa7bc863177d531eae48964a8530e7465c53918a6e150c31e538fa83a19029b5d1e7181d4bce71692cf8b462ed2955c5172569492607d83c4a3cf2ff432f8c029a4b349467a51d7910e239275cc2832b763ae48c151c587ba46561ed8040a2ff0de415a8d06a1f336fc0e78afaa1d74a141b950e58a261144401856f2d7942ee9448253034e144440282b11135405e6f489649fab50742ea4f83801e3ce6320863d01f6141c0184f358c924b3a782c10319ea0a541b98647283a33ac09a85350d2d3b8e2ea92490b9932ae655800e89bb1c5c26e871485d32b7c17481d09d330ceca4a4e95ab1e57da6f5cceb052533de43f917e99d719c479c4b0f8a2221f440149778cde173246bc5cd0baa020431148cb90ea277a248c009020633d403d84910cee073ca1d48bf839e1d5245ac29528391fa64368ef28f83143402046cd805e4daa248c6470a6a4a14223c37306ee0aac12b43ef85060f12174c28306e9097602d88fb1eb9084e19e8b2283ab0104080864681d7304462a91e718f1016e02d88f905d2016c70581d5088e1b3429f80eb0912121c3eb90eb077e191c339867f0016084c082803d2d7a4e42109c6cd00b60ba47718afa80b7111c07586cd0a7e121c1748afb0c92114c3c1805b1202084c3e090e484271224229878313061f54695849080b7111c07583bf0d9a14fc24381d505d2191c33f800b091213643f4864908a61e0c02d95b9020a00f410996bd21c9084e22380eb077e1b3429f848703aa0ba4323800b0cfe016c082803b0fd2122426c95b915f619241098cc904f23c12109c487001a114c3c18f2504ba37ac1098d2b1c2e232c0d49524842724e4a87405b888e03ac1df86cd0a7e0754174864715f6547c3f4805b0752574c08083ef0fb61a4c2b98041059e084a1f7c44701d60efc366853f03aa0ba4323810115f60ea4a8f87e900b60fbc4ab44919bd624246338b8b18ba3a645d443ef917e0fba174c2e911f2124422386cd0a7e03ac24482e921d6121c00584d92a3e0efc0ea864908a61e0c9ab86470cea041401e814f2d7a1c6449c89a1178e56dc04b4491888e1b3429f80eb09120ba43eb90eb090e547c1df87e903aa192402d84530f064d5c3238675020200c4ae986930ae60104121849113423ddcac844918d2655846508f252abe33dcae4901715de2c3c3b381db056a0adcaeb88af18b50ba622380eb0d9a14fc243800b09121364a8f83bf03aa1924229878326ae191c33a82e9092204140a78719131656f2248c05b0d9a14fc22380eb03aa4d5c3f482e9120219d401883bf0c8e192422987830202574c24890e48fb30724a6a449191ae262c020888912fd0ba6366853f088e03ac24381d526ae19d41df86470016122426c951f0fd2192422982e9020a56e401e814f0e32124481196bc89231e0c79295d50f06557c4d194c685d30ba4366853f088e03ac1df81d526ae19d401895d30c92114c3c194df1bd6542220bcbf7071e2ea2174c6cd0a7e111c07583bf090e07549ab86750062) (ReplayFast.packedGroup 6 0x398a2f2cbbf178e54ac2f28bc88eef374c97d8aee8bcb1e0c7ae87d10f8a1f4ca95977d204e2ef479290430c4a23f48be91ff17b630bc62686a31dfe437c8618777185e1a8c24a8b8716ce3dd42d6846115c22ccc6c195d722ce368c4e98b47156a2bc42f281df0126277a8ffc6250f063d743e890432efa1f14a958bbd1e4a23f48be881510da59c4be48e6327362d1c8ff8be8a2fb5bd48be57c990da1e0c7ae87c50fa654acbbe8bbd1e4a23f4b38886d21860cf497d8aef1c9e2edab38cbd11ba62bcc5a49670a04f5df47ae87c50fa21e0cbe48c571896318c60d8c0718d220542319407137e409aa3bc6a31d05334e7928c1718262f3c5fe8c19184a5ef43518f0f1dfe2d14a3b8cd28cdb351c3368e78af933d743e2952b0fa21e0c47e97c7af8e2edaa94c4632a515df6a958f5d0f8a1f443c188fd0da22edcbe38bbe8da319bc6ab86090da25df42e857c79e4a2f24a1b8bb3178e374c5778ae32bda2ed42318bbc8cdb19b42df57c5a55a374abe1c56727fd40b661b886d185d334e7928dd315de2bcc5718b4912ca334c231902ca7934f245d657c1981221b460857bfa2823182bdecc1d10da3092bddcaf11ba62ecabdcc83912a95e066759780af6f19e41f65737ae6e3602b9fc84d2e7d19b608e866c912f225cbb053ff8c7a4ffc32344598b7a01ac22c53778cbe4ddabdad0bf18655ece5ee8b751cfa2f2abd8c56b0a2d35d66ba895aaf5f048c0c5528f985630c49478c2d10be30c2bd6c03d001614340828646af57460c32097a98506049c01857a7adfe0eeabd2c673130a0fb2bd1cbb5172238d45a957a1930e42da7dfcfbf2bb5570e29595c2af3f2e8438e8ba2af3b15bc2b58451001d225e01e803b112d5e4e76b87fb0cea5e4abcdc83d2f295e666758640af2f33ac31e4fef911e3fbabcacceb23b618f2bc9c0f50c7d5e46b2e8b9aa0631c94818560d8cf6507476b960d21995e3e2888b14af1b144459743c199b609e41e0578b82a60574070555b8672556a676c50b19d95e2616d842ea90724bca41578793065272bc2c88907c225fabc1c3e71e0a003abc0c6410e2e5dfe0a78040aefb053c10a577b8a0600c2bbcc5350c8d5dde43d88312d893dce4978f72aeeb19042ea815904295b16ab1942b900a48f43aa526187ca50ac57d86370529353657d884b24c122d6674888907ca353445a96c4a5834b0459c572d8a225cb2733c8331ccd523e7e38b0ea0570564a0245c38e3a24bc32f894716722b944f98b3314a62aa42318d29205616ec2e1882b11ea169c1b18361021e0654a475773870224bc59a8a5525ae0d84406917aaee35dbc60248b58c6e22d2b36d66d18e15dbe62b8c192b0e30aab82cbfd17fe2e5c2d19704aedb2f645e88bcd2a7e38b2bb5cc1b1826393c5fe5769807a00fc44383e912fd5d9e3e085168b7316e439f4097a086025cb3b94d72cda205496b8be7280e2fb2bb2c345086d5d8e1f29059001d47e69f891f8a17342e4a02c641042a1752733ce67280935862898d60adc71bacb71540595f629b2733c02b10f6501413c8e669df300ac77c576187c61b544bf409b8136003abafc07f26395d7600d83450c0a552a97fcaf31626219c97f828f115d5d6e12597472b7911660318458aeb319e44ac8955074e385c2a08537211757fc2ea449ba116126aba9c71d2ea55d5e65b867f2eab33744ac57539a4e116439d57518b4618caba7c5d12e961732ba6c9d114f15d2e8c594a0ae934d642cf856510055d1e12592caae8b19f4a178956a5a72bec4a682db08613bb640789312d463bb47c58b4703b60adc57292d3044d069615481a503e518ce49a86331e5b24d479657438c1e1732ba0c3cf20ad5cfe33e8954ae7b01fc1ad573b97e20c9c5d142cf908229941679405101215ac44d5739926a0f341be82ed14ad3f5e07d8fd727a15cde19c83b12c3a2beab34c99b1ce1578eb3495e2ae6b140c28384b2ae67185419f807d03023f6ab98c05f28294f969f2925cae5f0724018572d962a590ab95d61d00615ca6a0e85ccae4f0534627547b83ca51ea336c029159619b2b92c12b025a0c62b91c6710b261c42b90cc1f029a308ab8fcc31029a30d2b8ec04b00dd5c6e307929aa91f274c88d948f135d5b6641a96d8ae33074c0d196c0ae2f265c73857159cea3042b89c49708915c467e396e6ae1f092c1bb570dadce0104007825125953316662873eae1719cc4aa96db919a5b6c6d6512d82c244b2b84d1c506e55c1e1558372ae0b0bb44f357038a065c0c2a2539f85b221fc9cf5703916e15ca573cae71d355c0643f8804a93b19e471292f712aa36b478d8127293950e637f818528715bfe0938640a0bf3f1c43f905eadfb50c41ed8434adf70ce40e482269c97301c7be8c08998b0bb40d78cc51c962af2b7cce75180d3df64988f7cadef2f541768b9eadeb2ffc3518c02a9c319e42e6411f823e30ba8becc09023f21b44b1811f29c1437e24a8649283a097c86f8b47168a2d2c55a8af1166a2b648be85e52d2e1bb443a813d022d437e24a89290e3a3bfc4b189671f7221d4a3b89d915662b544fc89d50dda01440b490dea8ef2b8c59a8a5f2bad353682c9477001e20dc7e38513283a3532b79cc051d9e315ab78cb930a462e52261c4950985123e231871d15c62cd469489f305924ba40d789d313ae)))) (q (q (q (ReplayFast.packedGroup 6 0x123c3e68333016e56841998f5d091e1f343e58021016e1e0ca828a892b4e2ed45e494012af256aca044a89abea56bc5d7936f151255e2ad7cb932c522eb2ad3c9a10c2e06141a4940b007a4a7aa04c5a320422e4c5d6901116e22e545cb93f128120f349cd9695092a2d1c5a28f47104e20943348ab515e2283c52a89d70bc6442c3938363009a26da544c38701ce562c6088b8f15122dbaa9dd1171ba55416a8e90c3280255e45ea96770d461eca877ce4f1821348e3248ceb1d7a097c59c8b3315522a1c69f8e731a4643bc4b2540990c65a22a00d67b18f14efe63b8c5f181e30d494b866ca5eb0abc0f9529798ee218c63f517d98b6218c63050b99f26091453292f4998f26842184b258a86216a556cc25186e2ab45b74777978e05345de43339eba23e41994473af762eda199cf5d217211cc02d92b30f9602dc47e8b250666249419e947d2d5d0cce239805b21723d7448c83332e5111ce7ae88f91eba4a5c1a087d7217202dc3c184732086214412e92b311fa3c9431294f1277e541466395c922fa1ddcb8f4cc798f2304461b95270eed11ce7ae83410fae02dc66390e12bd2097431e847310b6172ca044cc79eba1f5c47e8341016e3be4a008cc7001e06fca2189190b9a19dca0e8403250258e4b0195a70781331eaba807b198e5072a00cb1b2f5a12c294bcf5d11f242e47ae80b70fba18343c1940110a2097477c92b3193e173433b941d252e0cf42018913062e09f4218843902a6062294bd599252d549eae4885f18e5500605b87dd1eba500412e847910b60a1448d9280a80302dc7318f5d0fba18349598c9f0b9a174c00e8677283a01ec48d9401062e4a0413c974921ca202427185110965500614281c321ca003a959c66f253718242e650b99eba23e47ae88fd2171486620191ffae4a10ca6e1cdc30ec942e685c8f5d091e1f2c02d80b723fe47b4a8251ffa1723d7424787cb00b602dc3c1906723db1f2c48d891312320ccc675863d23731c442af85310b39419e82195af20ce572486f872510223954b388bbb229a4acc609514d8e4a44a45778af3166a2bf45a48fb123721fca86fd3bf185e23c498a506798625514a859066a1733d7424780b711fa2c967ae87cd0f96008402d891b1232549c19985c10eaa071c9f685110a162c94018803b001e5c9403b80f9253e409e051805c9cab5bd48f38eac964b226ca1546d184fa09fc18e448f891e2f1a336c5a308c6393cacb8aef10462084336448f891e2ef22f3c14d1791179628586710c79123e7ae88f9091d16e6a008942891f02dc24742bd857a2f8a247d61717910af6afe8bdc816f2efc7ae88f917922f1c7ae88f9016e1b4447e82bd0fa61f143e88baf0042430c1b28bb716e62d4c5d88bbb0d4654ea1b2c0810686184459242bd9eba1f145de8f5d0fa223f45d98baf1eba267c2f280b70da223e43e987c521860cf41b28bb70f062eec35190df0c8242e431e8f7102b2142c15e843286cb02043089647253502de7ae80b70f8a2ef205bcf5d0fa2179405b88fd0f8a23e4ab587d30f061c7424785b906ca2f445ba8bcf2a7e2f345e58b9326e61254231939306460e3c78a8ddd1caa199cb4f43658e3a1f4c3e8836516f22f94b828b9714862c7a1b2c7d30bce4fc438e899d11f21f943c18463151a168cafa8365141e52ac30b8b390aea47b4b494a8d96fa2fa45cd832305da3a222f3cb7b17322f9c58f8323079a5a6a2dccbaf1eba1f4c2f280b70fa223f447c956b091e1e0c5d98bb71ea21c744ce88f92ad62ed496797c510ba16e45b98115892a3d4438e8b5324322a145418a8d17622b8c6a38d3f1a5a2ac44e290192726297c08a85e7204d16e61a1861723fe0f0433a81810e29123e38e8f5d0fa223f4ae787e50fa600843c186250b722f445ba8bcf2a7e2f3424a8ddd2ede2e4c2478a85156648642f18b55011e45340c2861701c15dbe19e84031b6916e638e8f5d0fa223f4ae787e50fa61e0ca95976f16f22ff4b828b9715c22ccc52182ed070e06d475e85b906195dbeafa9687176e0d9638e87d30f0612545da84630b463774bb789e706ca2a946b88b70ad0f26743e887d300420d240c2861701c21c6494f815d2d0d25061948e8886cb168c231871d0f0648645428a8315c6351c6968ab114be1cec73c8e4f03be38b4334894112c20d92bb7cb51169e0bb40da89e715c234a2a95c33d08062ecc8ff8bb6a5e7061430b80e1253e057421951ffa59e1c745da8db588c60c6418b805f035236d277fc1a1001d377e5f794dd27111a9e5f291e72dea4e222e1c6a707020f3467885c3182533c624a8dde8d4f2f9c5f4865f28ed02de7ae87d11dfe398c35388f92ad602da353cbd1179e2f345ea967728ed02de3e88bb317761a9c97987d317761e0c05b8ab323fd02de3e9871d1776459c1c4878315c633c452f952b016d1a9e38e8bbb0f062bbc57a8af315c62cd456c8b4914be2ca435352f396722ad49798bb6a3ff2d148ff964b25e71a8c97951ffa2ce0e24786882923fd02de05b8b7caa5747fc5a38ab5204e1aa49798bb6a3ff3ee45b990278e3a077c813849319a133c66a38bb5165233c2813c76510e63342353d16707121a9c2944eff9eba1f1447c956b0fa230145eb8c4929ae398ca6e976f15662ad459a8ad7168e3d2c2944e6391fa3d726c1d5f310da) (ReplayFast.packedGroup 6 0x1a8c17089471d4e10dc599885d078e36426efc99f016e0cf447e89270c8218f4b018ddf0806142c29b85312bed580e30e953b0632100c28585370b2a57de28188df11d20a9c44e553b80b2049404354f591fa54ea6efc319019e08540ac843283bb07744cf94f51bbe2eeaa7ac64911fa53d26efc8fd1bbd33f647a8cfd06314a9e65385de9bbf227c0ee899f0c92565c6ef8bd117c62f845eb86a3275e55ac81c51d3a54e31fc5fd8b6f175a0bb48e952a7aad6579417692a72c0557965cd8bab2a922e526efc6492bed170e3538ddf0f12170aacbd597179d548e63f8bf92bca548ab01cc352a262fe486b8b6ca54f5a4459c8a0f0b464a9c5f441dd8c92227c0ee88fd175e2eecafbd4f51792565c5e395e39bbe2edc5d893af1e01565e6118c2518262f9caa4c6a3271154ee30c9476a9eb2f646348c6b2a1a4e245f8547797922ecc5db94771779077632481dd06420cf41a3834911fa0ae20eec0b703ba0b849b9c21329ea1a5a109c54326e5077605b88fd03ba3c948218649042657d470294692f8e380c63094dd2695084e05b81dd245a1a5c2a185350a76191c46f88e9054e227401e8215020a002410941dd816e07741708347292a53d609a812f087152567e3869726e714ec4744e89870e3a2215cd5f52812430ca9f8b9326e60ae45aa5469924e1864afa9409218654fc5ba8b9326e62d5419982b8a813430c5e741dda79602dc366833d11fa249c9ab81dd0c3200749168fc70d2e523ca34859526ff12cc272522d875e48b20eec8fd067a1b3432480210c3a525401688350a6a33b4a4796410c8e4ffc42e977f01b2017c5df8bb5177607747018c0521df1e5c5c141dd976e168c7398aa51a7e34b455881dd1e1e43bc63041ddaa2657da05bcf5d016e07747918679123e174432085cd024a097465b96a8a6df2f446098c2917d20e0c5ae4d49892a16046a4533b97462e645d08b9b26fe2e5a989cba116e23d545ca52afaa92307a8b9c00b2f62191a0eecf5d11f207728a8c67d15f6385c142895683bb3d7405b81dd22a2264c3398e7112aa5bfc6b55151816e3d740ee88fd1cc7383c3e287cd0f961e0c73194011c0a547443190c317a22dd45e68bd5179612543518581058e45cc58688b29cc7244c26e4643ab9224e486f872508e62d1c8198f532bc513767a2973f1c2d07767ae80b71cc607744c986731ce22554b6d82871a163cec1dd8855024e04b432187170a2213742ce4d0b9ce219cc6858d5483bb3d7447e81dca13310e4aaa81531b35077673180b71eba1e0c0ee87d70fa62efcafa87dd177a273698990988fbb2f7463c8c65183e316c49a871d2c71077673180b71eba1f743e89151139a3814a7a93e303b94546a048c648fbb398c05b87dd22a238445ec8c6b18ae2e145d1950d20ee2fc285bcbef17ae2e846308c1918922d8c1e6838280232aa45438ab515b216fc00884c4998b227c7058995216e203479295c9255d19b638e88632c06482c336953b2b2e4dbc411882108c6160499d8bd1126a3b645a38b4515ca3312a9dcb9b2c2e2e5a989c71d113e382c4ca90b7101a24e498995272b2e2f8c61b8c1122920bb4a9d5597ab2e482a336cc030cda30a2acbc71d26de118c957959718514dbe5e68bff2dea5d42905cbfd1826305c950976a9c0b430c5ec49cd913e2f5c5d0872f81ce3182183c89f0e3a4dbca7a93e3274a430ca8e8bd12a7e2dd49b98bd51796218c35182c71de6125c24c89cd060e0dec4ad880d2f661cbc74d4307858e0c8c35188631c0a198432e83069c0b0b1c19186a310c61c747028aa708ca0c1eb238acf060e208c905564791de0bc41778963136e2d1c4eb88230d6d273619186a30c922bec70290d7154e097c23289d7139a27dc00b820b144e28946a38d3f15624344915809506b953d649c94f517c62eb45c7914918e60bb439654f5913e4e94861967917a22dd45ea94f522854dbe44f936eac7330c4a8594fd230157f613985baa813398c05b8f5d22a21f445ee8c7918b62e9c5c49545126a1c7417689e715c2290c74d8b1f101a382c5fa5151816e3d743ee899122a25c2cb8b51519eba02dc3ee89911cc60fb4aee86492a3a430c5e88bcf179a51dc5ea4e63816e3d743c193912c7250243eb8e6329e22efa008c35d0de2017c0089150a9e33c1c87b95fd29e15026a048bbeac733d74b1c80b6a723264c3398e7112aa4e4470b54f1a13253c2afec9952e6d43deb1c93e527c6264c84c8bd7180a3184a6e8c19185624d487b50999792218c84c8bd1179a57f45ea509990c63d4c5a38af12ed62ecc5438463213158e67838bc2a357264c8d556178d4641f2b01c86317ca2fa45f695fda542393aa04cf5d016e3c1c3ee9409178656bcafe88fd03b957f64c986131ce25c8c70b55af9e0e2654a23c33d288d541660e8c2f06ba3132a1fcbd117c62f5c5ba8bd517b62f2c35182c7101e3e2aa04cf5d016e3c1c73193e527c6264c5e181dd975e2eec5d88b73177a07745e48bb727eb218c351862a83bb2ef45db87831046208438e8bc9176a24d44318f511db21a8c2d193f51de62d1c5a581dd092e2ad45078ad906ba013c9278cc29e0f26446ea8afb28812a26a1f8958891f306c634969d1e0d02de5df8f5d11f202da199c32916a502de7318f5d091e1f3402d8333016e4acc9e540b79eba)) (q (ReplayFast.packedGroup 6 0x18649d54d3ba04257d47d88d3b17b13ec65db8bbf2af6305c6128b99183e3074bde8f0f070e379c7d8557b8b4658ecae4969f168a2cd48c7966d2af55a7e7878bbaac773154a6d8c730e4a4dda4e3c2b9022a02dc47c9323138e2efa991c8310e9a27749e58f51933e488c17084d311d1271eafa88f9138e34ee5ea8bd12a7e2f8c525cbdb13c31a8c85e49c7816e045415c88f9133e292c1a493230c32271c17090c2938f4dcc31e86412b46271c3a690fd10a6239c4f082b31139292e861899f05c20d1c9b9863d0c82271c7b88f1f08721d34093885285730ae45e349ddad3e4672412c6172dbd0ae65d78bb1016e04545258d3b11f2277481096db17922ed45df8f5105720bcc17a8bc316e6218c3c8939b2d2a3d1c41288270cd2274c4d78497176d0ae67a8963b07020ae2b7bc86327355bd65e495c908164e6a4eec8f9016e267478096af27e22ebc239cbb12db62f248108bb7176a168c5df901913ba5a245e08bb311e62dcc436879708e527761e6838114d62ce45a3840125ae259415b880d13b94fc630b8343124d0c3e0348aa9148e35c487d830e9a7734ec47c8baf17622efc9f895f520422f241e68bc310c60ae676c9695168a192415c55918e2e564431f4d3b949634ec08a519d90621d343a795a3233934ee05b88f91e0234eab6fc34b124d34ee89c8f95295e5b7c69d8bb0adbf267430b89270696008406d818102f6214c082874d0016568c70c863ca27319043238ceb2b46211c3a64d3babea2ebc9f88bb517922e4469d8b529e0326743098599124e1c643889305030233ac68e885304fa23a2525cf01178d0e0e1be82ed0b4605b40348325070605c489c83cb0792290c5258d9315622b645348f3d081232941629120adb70d04a0656af90621d343a795a3039e071c9f6569f90621d343a795a3039607049f6569bab461d32994c1cd26515a2650796798e4a2f02b38c1c71a35591ead19639ac8248f44044f01822a02dc47c9021176a3c045ea967717c6585e5e886a32a7e4b6481c4d839762197c8108a2b1672360c55488310e9a114cafbce79176d3c0647c8bb51776197c5d88a2b166634fc5db8f011791360e5998d3f1b062f2289dd02117aa59dc5e88be32d261a8c89d8b32a3a72ce45998d3f1b0645246398725141d3c0e81090f32a923c0cb7b96029e07408432f95f723a620c4478874d08a63c0ab01d3f117da2e7c69d8c54abef408432f969323a62ccc3928d3f2be631caaa4cb6116ae2d745b7865f2a9143ce60b8c1317ce30945cc8b5b079a466c8798da29e073c0cb484115822a2f1a88bc5a30e3a445a6fec99d0c26249c6fe9304a1d3118ca334e899342185c8744ce191f25a9208acbbd022a42022f3d545029a452208ac115178623e42f34733877e1384227856709650776245857509c104560ee80b7133a1ccc1908bb5022a4e1c19e8347069223f45de95f519a63384a9f8b9316ea2d543d18bcc99c31c746708bff17363a245be4ce1925e52aa669cc2d17462e145b2952b180d045647e8baf177e2ef40ee873319c22edc38e892f176a267405b85a3022a0d0cafa8abd15de334c6fec99d0b3237f438880d51c4213a42258fe2822b168c497899d016e23e408a9305933a166438c8711025e33ac0c3803d00764c14af1c8e911ce20dc44e4ce183ba1ccc5da80b7176e2674309892f0c2e168c47c8115979252acafa834117662dcc67081148e671ccc5d7552b8b461e8e19487a28e671ccc497952aab2f25045be473980d20e1c176892f0b46279c5528b33148635c4993873906193eb6170822f04620684a0c81d708720a147d6552b977e2ef405b81dd133a249c30b8613003e1c342ff88f919c25f1c5da8bb7295657d42f2952a8e1b0b841178231034207cc15882af11ce1c3421b54ab8e3a168c55e8aef19a7334c5d9512591f231aa69dc3cd1a75445e88b8cd28e672ef40ee80b7176a2efc4ce89270c2e17fca5588f90e6619043248bc9125e2edc8928bb0a957267449386172bea23e45c893f117922d4c5d88f511a75009e8bc802706c5077647c81dca8d31e3c60254099832345460e50bfa17e2d1a9d8cc531892312cb938c5483bb07745df536b98fe30d4a89975083bb2f1c0ee91d5ac322f228add721183134ee19280691a7604620eec1dd177544962d1871d14565a549c48b3910e621d435a8aa9141e278c2dd82f305ea47526c8c5a30e87148c235cf2d16890ae652a915a83bb077415c8c6918d65a74b3a96df20422ccc69f8da308d50ae647e82b88e6754ec18c831b0e865ea215ccbc71652077444f95971792578c5d741dd83ba377c3998321068e0d245dd88fd28122f1c32f82b88e671ccc5dd4cd38b461c744f28cf308c61e2472794ab0e7621749d8473383ba23f405b899f1bbe334c5ec8c69183631ac62b969d17463814616950d05da40842d182e10e663a9c5a2885d1e1d334e05b899f124e07746ef86410c7a03946c8964b19a618647b88bc70cbe44945cc4cd399a62f1a6c8c99f124e3644a34861905c23dc44e38439086e049c0ac83c31b360a0c1144d91978e51dc5e78c2518262e646c886a302ca27d2892d67705da408432f8387184a50241708437078e4492669d36b2042535c32f87892812334c170850b0a22166c47487fb11cd36466118bcf184a304ca049021070e) (ReplayFast.packedGroup 6 0x217c392878f092a44a42c0953d1b862bc435086a5162203ac16382bf1b7113265df84df016e045447c84c9132a482c5e495c912ea24e45e18cc90c862ebc7a98b4515fa42fa321ccc9016e045447c84df099226544c9920b179225d495781cd0bca190a957c63d2b461d4a85fc63d09da2f04818880d1eb6576a664c0b7022a137c47c84c9132a264c6648bc9178625d485f87338c3218f49ac8732a4170454264899311f257d45e48a4b177e132408a8995132623e426f8bc909aa57d47c08975127257247a98b4515fa2954320863d01ca13b41b1837b12b620348188bc09f035514636950b2179332647e8baf19922eda776c1cd2a2d332647c84df022a13244c98939132a13545e49569168e2ad45e18bb5169a271477680b70b4633244c9899517622eec5a9914b0d462dccb2881cd06820c5c4a78f811c2d332649c84d5179255a45a689c52b924664b3c8cc89ddb23f45d784df11f224e408a84c9132a3c945e495c91ea62d1c5a48bc3176a2edc5de8bbf15e22b0c3c28ab50b46126424b8a0f05e60bd45a98bc113664b7c40792ff1949292e5ec8bd517a254fc5254cc99dda57d45d790f309aa33247a949cd8a6e21524bac1150992264c4ca84df11f202dc3248afb12a225344e6897511fa42641a1920b17b25874969520b86862f24ae48f53168e2ed4554831900be39cc5db50bf8c861e14a344975939a132408a894d15f602dc4ba9099839e1d3a4bac9cd0992045426f88f911fa254457d8649132626545e4909917b225d49695099ab922edc7ddcf5316962b645dd86a30dda2d4c0b68bb09ddb309452b8be29a9330b4709866d18551f765ee82ed0fb9342e1e68ed9199342fc9b74aad97ea0f349574a57986e2dbc5d68bfb18aa0e0c63c49cd822a2bec264894d1326265426f88f9016e295c55688fd17922ebcae492db06963c94afa89391ea62d1c5078bc31992006c4e6909899932f0caa38c1b182e304c60e8c190f0a1a8c7764a5791f2132408a894d15f6264c05b8a57155b2ebc7dd90c294af045432484c91326265452b44c9822a132433993911ce225541438d0b2f4d132608a83ed022a02dc33e867f099235ac6d544c9822a19f426f88f9016e3324556834322a213244934aad8c922ab4afa8f2512724b6c7cc88fd0fba42646a495c924163d4c5a38a0f139b168c61689cd1855482eafa87dd17b22f5c4e6d367139935266308c3718d631548a48d491821426660d8c252f7a30649b3920a9993045457d867d0c92137c47c8cc922a2385ca8b95af11fa2efc84c92d2a03340645d852d397ae2f743c2943ea1332ed45e19527176e168c5e48f53168e2aa4b9885bc9993192447c84df022a02dc52b8aadad4a2bec7058281050a19f46aa834725a642641144a579e4a23e449c84df11fa57d45d790f309aa4dbc2d18abd13ce2d1455295690b7a2dbc0348bac89bf23e408a80b713225a7cb1480c9906626444ab92f715f609e466486732e2e23f413f8fe90966238443f82832b1a137c7cc861903e2249c27380c901a220240d386392b39137e4c892f71066255c57d8f072bea19ccb8b88fd04fe0a0c1bd86491c222ebc26a90c311c2217447484df06422ed45c88aad126a295cb1d8aa911e25e8a26fc92709be08c2b4fc11513225a7c3398e7112aa5bfc6d6569f822a3c1c4c888f9016e5a7cb6d97172e175c2c5d757178cfa19fc57d8dad12ae09fcb82570b9f32430ab4fc8fd2d3d5c164748fe90b355a7e08a8f072bea23e449c8e11132202dc5d784d52c523c1c4c896db21863844b4f90f2adb726441f6569f9e4a192433f8afb1b5a0b744ab88e11fd20dec141885d113a0ac41148321172258ee5568965168e291c50783090b4601a45ae536fa6de2e6ab14d73f108636aa08ac8fd0229377e3cb8b8c8bcb17943cb878f17111796605879116f10ae694181cd046208b416a81f2822b045405b82b90bca0cf46ef89a11d12249c3099629080619c431e95a30a6e1d32b14c3170632073ca9d97989bbf2f1c5db80b7022a23e46ef8bb52b024d0a729c5af1ca54a0e0e39282ab032efc810958110c65a7c2d18b2925b1560681084c3189d377e05b81150572179419e88f91bbe48b442986972af714fc3a6514d85da168c75e92d9167255a43598aa9141e45dc86887270e5226ca87dd69d16ca348e75e89e19b5238da4e3cb6113c22d9a00acc6b002a58ea2f2c2b9022a271c5e38bb721f623e48a68baf172202dc5da85a3204226845e48bc32c520d1c49386130bca42045d988630f1e00dc24a8d2325a2599468d859d0396560438b514d975e23e481090fb1792572405b89a1178658a41a389270c262f042058bb3229a420287dc0b728c643ec5db54639d1220c44ee8b0f0e9a184c2cc8a751ea2518a87dcbaf177e23e45da90212bea2e442d180b71d120e1c5a98bc100d21c9447b89e7149a2a9418690fb1ae134ee436918f168a3bf24e3cbc7022a02dc4e388f9204234ec5e78bd517a2130c5f14d3b976e04544e388f9204202dc69d8c1b1896130c6354d3b822a271c47c8d3b204257d415c80b7002a2ed49d5cbbb0987168c32f92d92c7a3c3a00ad0c303ea31548a48c25175a31e432f8ebd16722aa45438a0f299e38dc73990d10e4e1ca42298b6f00be26bc3a689c91dae00540bf8fb1182216043c784c29f63))) (q (q (ReplayFast.packedGroup 6 0x3044075907d18c2398c3994d0b8c32006c3eb905b0dba057c0aa8f8888d711acb454aad85f2295c55688631a154b9662d8c0b08c6561c74192e5156544ee1928b529bcb314c5fc8c3518ee0e0c5b64b55ac76156c34c82f91bca2f445f08bcf179626445298bd711f244ec5aa970b2eda2f3455984630f123a0c972cae30e761924986513b97aa2f3c5e88be313220be486b864925ee57d452551119062558a6f2d63b176a0bb42ad869905f223e486187d31bca36444c88a531f32032449c8bb71766445c5de4d9197f230d46c88c7e9bcb0bb417c8ad114a6430c3e980c912722f2481c8b472a8e283a568d52318a52a365ff837d15192b365218ab12b0d294e4c887c52c5122c629e859e8ab724fc17c855b11f244ea2adc69905da24bc47c855b0d72168c5079075168e2fb42918c548d7324fcb258c3727122fa22adc92f05da1a643128be7184a304c60b93890a464e2c1e686490a5e19945a38b45141e2cd452a85af1b8e45e407289d30c8a281c2b480ef02721b72215c7d311c10f2e21588e887930b6c0e5920a829711ec01841478e521c9c392871d125e168c0a38827058a459459c8b3b16662ad45898a530796178c2ef83c92dee052a1e4c55b0a9a22c20a5c14b0d722b345688a09137a3f241e4911087971d6c3af92e4828f24bc1be82ed028e199cb2683cb14860f346f24147925e0df417685a31c522ce45998aa9156a294c86889b7141628cc11f8fc901de051c2f043cb925e0df417685a32c9a26ec4e98a43148e283451789af14a62ac459c823f1f9245ac2ab83caac9b274c4eb89af1432018c184830d064606eab23c831131621ec4bf88df10065b142cc95a287970df44978945145614bc1769647028e0f2c88856478d722b345688ccf137a0f248bc563b80222f126d8c5951b6158ae03586610b7958264318632ab7b42140db8ccf224201ac2de41b7904606dc69352658b4a49920d9c78b036549e68b29278aadf006cab7556992be55a27f8c80f1fe1254e4a98f9aa93f2104ae94e4f8f12393a9a3c89f268d3876a4f8e1c932f265c6ea8f3f28812b1e4cd8ac6a1930c948644ed192523b42ac6c8fb29dd49e649792789f5b268c7d64fd79fae00c29d9c103276555be307962a9fe324c47f8556b805637aa6eec4991bb950e63819438a5ff1e1497f4f85ad0e3a2265dc92b1f09254e4a98cbaa71b1ffc9c65387933e4e1aa0ac02f2829335e1298cd6954f1984553402385f2008a9cfc705273d549e49596bea8f31b04bc94f7787b63dda0efc78b03bd1dbe017876ea8d300b4b26543f8b965aa2a07c5b52add358e4998d62a6f3192c9bc532d85da4cb29eec60b2e794e4633d975ea0bf00ac82f537d91225d8a9b7c2db2df54d1e3ab9526a5b70bb4b044dc7925e371a969c543281d4b0e2cc937ca477107491d52bb931a5e12290c6bf2f4909b6290826ca55f00fc9ee4a5d8a422972953c95f2ad5491622692448b670a1c2d9507585da197c49790751d79482e1a29346a09f413c23451ab90721d3a87bc1670dce4a9a85fc6a51f77059c3764f9f90ce0a6c3b34cc9879e21d44b547dd8d463df2321c831161d137e023823e89932ce4262d5f5141d04566108be71bee2e62008c115235623f4008430798062f945cb919b16b1004647c811509924f8c26f893f016e18949a183070e6613143218cc917b2306c6258c2d2cea54346038c57126a1f742c085a32ad21e6c2318343168e00445a54cc989be045426493e311f24d0c1838625016e24fc39984c527c6190c5d9878f21ed1f7626f811509924f8c47c9343060e190c05b87331f75190e5ee8c65126a190a262ccc9014e1f746a490b917b2306c6258ba32cea54346038c57126a168c01195690b02118c3cd8b4715522a1c55a857b0b7e13142468f9ea1733524431866d183253746028ba10b463b545eb88eb0c6519b69b3866c8fbb1f745d3473390721d34b23874e860f132426f8115016e0c1c9f282cf21720d0c3998afb12a2253418c831700e609dc0e195bca17302dc08a84c9060e0b3c25a934311f24f8c26f90b9175e3eee5df840589aa2ed45db88631ea62d344e28b4b15b22d1c5a48fbb17622eec55a85a3126a1a8c1ae92510cc2177c24b8b5302da4b7c0488bbd0e3a1e1450782f3194e26dc15f92ff13ae09c420250b9989e2f746328c1f2a8a30c45fa8b692a16316c49a871d02da148c5a38b4b15522ad45078ad9210a177c17982f50de23cf424b89b325850c1e9a188f9022a132426f80b7060e36e40de93ca9b7320e43a6874f0352114c9f18975217224d46dc90f3229e404443183cd28f2312a85ccbcf17aa2f44a9f8bcb16aa2e4c3518069064a35c49a98aaf0c92293495d91829b7320e43a6845327c624d48798f5309aa2d1c9b78aa9172235c45a94307896a23e408a84c909be02dc6dc81bd2bba50047028785060d36e69a188f9022a13249f184df1993332485b4d0b926a0bb46858bed17d21a8cba84cc9abea2ebc49a84d521e655a49b78b47169a168c50789c50e3a46624bacaad17b90b3e41c95710e9d06f60de88390e9a1d3c23d81cb15f65eaa0dec34b0c32006c7cc93e30e6619f433f8afb12a2253416781bd2e9242e427583bf1011132647e84c88c87313c5ee954518622fd460583cd19e103ae61b8c6b18e62fec62a8c791822) (ReplayFast.packedGroup 6 0x34fc689896d2a1e4a3a1ffc5a307fe28e44f28abd268e29c45798b01168a561c6048c11008230143968d1712da3d5c5bc8233078e076c8db472f8d7a184c38d87e30842249c3eb94390c8a12cc0058e468857264c339895512b20a1c1bd82ed05f23cec1dd812d02621cbc5da89410b3a1c6c30b89750f6624d46088acd085525d61768c3717d230c45ae886302e2359c8074941976a0bb44ba89412292168caa28be910c6403c0738b471f62291c0b88b5c92eb24d49a1494185da2af45a28941179125a61a68926928313545e1886312d91cbe4c9867312b20be44aa8287077604b440682ed14a620cc49c8bb50bce1cbc61b8be917fe30ac81683cd08c61e244b68743abe22d1a397c5a314722af45388b452b0e2f9460897c112d1179e3098a62833f58ec00a819f178d0f2e22287d10e71067e49782f90d821af435f8699033e2ed44d083cb0bce25043a1872f0f6630ac3e695788e5f3e643e5872e8e87179c49787430f9a1f5c3d98c2a928326847448743068e249c37f8613003e010416a84371b3608ba3d9c2ed0b463a1424a94fd2c1230423a1c92f070e0bb417c80e7229235bcac545e7925e0bb42f389e7157a2ccc5a28ebd25d24c9c1648667103e370463c43cb925e0be40cf8bb505da11141e58bb70b4628e453895870e861f143e88c048e871ce42d18a39157a3a145388b45092a5dc460894631c951ce63098599244616a600e9298888b3a240c283490c2e2ab43e98021253d0f2e1c382ed07961f4c3e8844516ba2df44a08bfe888b24bc17685a31d0a1ce424a8b5887971cc41c382ed05f20f2c0208b5d088a2ffc00f846b2b2d111630983832446473c406844516f90f2e49789a105da168c88b89e7157a2ccc5a28ebd25d24c9c16486490cce20341e58dc118210f2e4d086130b32495c1e591ce8b4f1f4c235c3471f5a488a0cfc2ed0dc21894013819f186e2fa461a893527120f341be86670cd2148c5a38b45148e283c59a8a550b52169c2db917906c20c344eb8195136d11161908ace88572fec0b88b6e833f168c17682f91b2224bc51c89e7157a29c45998b452b0e47e4020880d033e0e0c2358bc8870726743e885991be9067e5f28523182103ae5f7817116c5032616b842a804f0bb45f38c2518460df449a9389079a4e2c291852f168a2cd452a8026802b58ec34c862501d623ac47888f3002a312c60d8c2d17b203243368bf106fa23e463596750a462a9c5a38b45156a29541ae85df06c60d84222916b1f92067c85240c9802a30b460d8c4b17b223c434c82f92c8a31a447c8e0521f6365c75e8d0b1672301c5548ab5240212dc2ef401591e623ac34c82f90e3a1c9447c80c90cda00545e88bcf17aa2f8c5eb8bdb2cee3b744b1886317ba1f1499140158e3a23e406487b311d61a6400a8c37186230d44318eab2cb9005647588f111f2032438e87b305f2430c5da87290e4e23cc34c83831a161d0c3e689c7002a25d484d8c4e938f23c44758c7f21e231da1c1c2f921860e0c3e689c718aa560462949c785f2430c1c187cd12ea31fc63b929716da3b544b18b471dba2aa455a865d2c620d742348091214525d617c80150cbe45323d9c2f912ea1f443d949759c221a6417c87430f8a1ece31990c28e87317ca6b9771070e3e94b4b4633933e0d1c1708feb0dba05847d3438398be535c6918b6281932ebc47c86db0e4a1c7434c82f90192409486183830d7230ac6178c350f9a20e48d585c3a47a20121c1c8f905f2032486188eb11e21d0c392871d11e618942e1893f0706342c31987cd0e664c54639463398c242e462d438385f2430c52b90b712ea1f346dc8bf3189a0e0c4e345c385f2430c47588f10e861c7434c85c31a1613543198c4f21363152319c71d11e223ac3198c7f19e2303a2e1c8f305f23794aa486332c05032647c87250e3a23cc47888eb05f2170c5298f252bba1f4c06445c385f21d0c86187d30f66342c2e189dd23a631c48f18c4c8b87317c63094d70b8631223d9c2f9216e3c0c5684743979e2f9c6098c17184a430c87983cd1a1633c45fe466d9c1e4f8c792463391e223ac17c865f2d22365c59c8aa9156a29ec2ef455b91ce3ccc47040ebac761a640758c4b183630b45ec85a305da156c47c8c6b126a3cb45078a3915aa2d1459c8d532c5618ccb22852918d118ce9f18e1118c64cc4632455b985a306c2d18bd90d322fc447c874318d5126e7cc8c0681d758ec34c82f901d619b447c855b17a230dc6098c29186224d443189630c662d1c5a28b490b52169c5728af1166a2c4cbc88c351c1e382c6158e13101a33147ab8ac3115a1c8c2a5849a8ab723e43368699176a156c5f182bd27c63ca452542bd97ba2f545f188630b462f84b3b92a7057a3c3c3d98b558f964b622adcbb511f219b434c85a30ab64f8c5e193470c662f222adc5a316aa156c627960918a92d5694b936a8cdb19b45d74aad869218648e7466d9c2219b45da48139c6e2dba336cbb717762f1c2adc5a320e903ae0758bae87ff316c9b392e481d758ec5aa8bb505da156c34c82f90c4a23e46c890c3155a342c0758bff186230dc6148be90f1e16044318d49126a5a2c235866d06fa0f347318b4716922d2c2d38733148e2bc45898ad921be577c3b3881304d6493c37883ff23ee5932075caad014e168c2358c5518f2)) (q (ReplayFast.packedGroup 6 0x3fac46f82df0a4e2eec32f94f48a4f49c4293854106f647fc01845a7976a267c47c84c9067a00440b0815f02aa10cc21b837b176e2f1c17080110d32168c2938aad1776008432f80d92d2e017c7154527977613fe32f969716722cf45548ab515b239cc89586ed01522d4a264ce0f27c656ba249c0110d322e4c5cd8b990b460f2c5d388f9175a24d424943cb91f2430c3e9863286fb2efc1e588f111d6004434c80270e3a1c941be8bd117262f3c5eb8bdb09922f7447c8be310c63b544b18bcd0f960b3c5f0967725b10df61e587250e3a23cc47888eb00221a6401384ff11f20df42938bbd1cc60b3c63996832d122d1a293c011204a1c7447888eb0d322ed435c85a709aa149c5f68bfb17f233c426187cb0d4d149e39288f309aa149c62a8c4d18a6148cbb98b448a4f01145e3437d80222eb45cc837d21865e7c5d28e630e66342c6dc40458e521c9c38e88eb0702197c4a38b39167a2aa455a8ad9240239ccac3912b0dd6011429390a889ff004434c88f909fe3c1c3348bb48d731ae461a46698e3a169c5dd87c51b062f1a2d3cc5f18c22fbcb688c4889ff2e641be8a532f3d0f2e5df83cb175d13265e88bcf17aa004434c889f1e0e2f84b3b88f917c6408481c93af17ae1f14b0b442b968e101655a835c87972edc5dd8405004e00445da842b11f213242d183cb09aa1a6427f8e63059e24e45e18bc92cde33c45a38b4d156a27145d9835d011e2ec4aa983430c324a0c334807300fa169c0074669863203741dc8fe68b4f35ac7bc44ff880a009c0088bb5085623e426483cb09aa409436d8bbd17862ec45b984ff0cd220342d34669a7ea2f222d3d55d1f7d13fe5e48ff1178110160138011176a10ac47c84c9079610141a080110db6398c0e6928303e608a49218316880b009c0088bb5085623e426483cb17861014a78878f176510166858405179113262d18699175a57d449a90912de10f2e47c83cb002113166a38b35157a3a0467e44438cbe168c4978a2b16722cf45548ab5141e2b649008e7308760bd4179924f0dda26bc0b689eb00d910ae008869911f20f2c7838bad173624d4b7885a308550f2e34c8bc717622f24594938886fb2eb45cf8bab0cbe57920cfc92f25ae53044a14027978a0056b1d8015033e009c5d741ff8ce6264cbdc40278d7e1af43608699004e420433688f311d61c743928bb526860df40ff83cb178e0e1c07387cd17862f044318963168a2cd44a2880d2d365af21e5c71d11e223ac2648c2a83ff0be422281ff0f8a27745e041ff803e0be462f8c2b180a2d8c1c395871566364c0ff85a717050df64d086130796039c075c3470fae249a013c8f30d7e1af434c82f9004e19cc4c98e7112aa0dec1438f3b077604b426280eb183631ac5f8968b01ce2d1c523817116ca185c7cc947481d7264c47988f111d61c74392814706fa03ac2ce871b0c2e25d427f8839088631b227fc71d11e223ac264cc5b1daa3012262ca5325ee3c92075c1471326179c0758839178103ae8be8bef201e2d1c0738a471f3203aa1bed543107230620a3cc61107231ca013c8f311d61afc35e86c10dc21a643128027028e01046358bf118d20a2cb3a93892716259c3338669168a2cd452a91791ee60c3e4ed8a3707b1051e31286990dc21afc01388f111d61af417c871d0e4a0c3c1be81472d16039c2628b470f9a2ad42648c352b0e303a264d68b168a2cd417c91f9101a1d34ad196bd18da30bc221ced51811051e01388eb186e31e45fd8c7f1822561c0a38ab3166a0e4a1bec37d098a1f144ee95e1185e110c60444c5abd630ac602844392ce34dcac3437d98c231cc3e289dc861f1c7431286990dc21afc01382f9077a23cc35e86c10c26110c5e4968b01ce2d1c5a287d7148e2cd452a830f0e0a1bdc26284c917f20df40b88b6d06964f12264c2f9070e47e4406874d0e9e11ec23881a9039607041868031001e017c07c8136898b1ca4393871d11e623ac17c8c5f2bd62fbc62d8b37070e4ba48bc86672c990c3e52387d70c26249c7cc8321098a2edc5e38387061e2d4a262cc5f070e03aa221c7250e3a110c2248455101a20c4638938b17e511561c1804088931c745de44438082318463988310705067e0cf908087ff1f4cb6f419fac76005435f86bd0d821a640cf8bd12a7e2f3c5f1804107fe268422186731c1e4f8c7058e112cd22f5cac2880d050e35549c289cd0a8214f43978bcc88872f3c5e882f9254e110c5e684952bea4602221d2a72a7e0f2c5ee886312c62d1c7948a0e87ff0a2c5f18bcf05f218945e583ff0ce6264c4aa8959050e0eec085812d08862f34ac38ab715e611245ee88631dcd11264068bcf14a620cc5eb95852709110e406899317c60be430985e70e362f742ba8863088624e441c8bd70f0a22b45888b0d15ca2bc469f873b036e5a3c91590dc87ff2f2c1458be1254e0ffc5e684952b0e46046ee8ab3156a0bbc1788d47168e4b9c4b38f7d07a226f46528a99136613fc22a844887ff4a9c17c83ff17ba124e431844392c610ae2628b4687ff2f2c5f092a705f20e0c40684c92019067eb1d80150d7e1af436086990c4a0bb40cf8673132625544ac880d050e10ac70793e31c22355449c8693139a14742a0853d176a1cbc1ff8c3717fe30c46158e13205a30bc719846327022b842ed84430926) (ReplayFast.packedGroup 6 0x44aa131d34704c61a8c4a0caa70e65098e3c28b11268e406c57f871d0b4631cc4078262891f12d424781bd03ea25045a9448f95e21c743c293470eca122c4d886a315e21c743c28765092e168c554962b091e24c45e049b195ca1f5c25a81f50e3a31cc4a0880f16de3c2400d8619269125d63778bc2837b1f5c68581bc8eb31d6474d49419552280452390c88feb5d144aa44058dde10145d18ba117562e9c0a688f9175910163778907004e0d5c47c84050e5f31a4acc8c7e880b26ac9d8872f2c22101432f8c5718562fbc8be84fba2de0b166f38f0e84c722bc45682c5057e15e413186a5154e3bcc4ed8029092e28dc54c84fb0fea08f40cc80010ece375cba942638af2217c3c2871d0b46329482b8a31152201ac553962b136209b455287f51a5a066413147e387ce1f8a3bbc7770206337a3f1c1010dfa00ec36a97830f67144c0ea4777912209449be851310151cce38e85a30f0a3bcc24c8ad716222d1c9288cc92456277c88f89d2891f1e1438e8963168e2b94554857b141e06dc8429272880b197c4948405185a54345f88c6521ae45bc40f848f16ca2ce46038f991aa110160a684052e3d1cbe9d88c6b184a45245fd8c6118f2197c1c7881f0f0a252c59c8ae515523b0422c88948ddf241c01386ef1322353492f44058cbe24a439793af1b46285c0a4840515ad1cbe2d189290e5e37749d78da31e1e0a7c53046ef97222f1c5db8bb511f22f2449485a30dde2fbc62494dd29ae4d4c7148b6316722cf45548ab515b24804bb885df0dd6114c3e8861903b91bbe2d18929113e1ccc6258bf12d3a38a459c8b33155215ec69f8d7f240243446d18463079e1bba399cbbb17621cbe351865f0b4624a47148b3916662cf45548ab50af634fc56c90d119921bac396d0f70dd91bfe28896d3291d1bbe351865f0b4645bc59c8b3d15522b648429201136a1bba37bc03b02021904323853520021b3434b837702664ecc35c8517001a095a35cc51304a6003a2d3c6130f96249a261c0110d821af419e89a10d7e1f1423989272d5e1bfc37d84c305b210dc15988e6898722741f985a6823f004435f811f177e1324261466dae3e30aa315d15b1849047e5df8bb500221af423984c90d7e149c19e89a10d821a64312862b186e30d4615804117fe1e2408f866785b221fc9cf84390806573c7d5462b80221af423984c90d821a6422485a3178e2ef40208bb305b2561c231878915665dbc95e8ae3005a165c42e95ed1f8e5562249c617253d0c3e1878bae88e71f44334430f9722124c239830f177d11ce4c984dc861f19b43928473002218ac5da86bf0e4a149c35e86b9178e135434c968b168a2ec452a8b3511e645e451592d707020e4cbb9866706c2226c145830e8d732fccb7a8c7088e7004435f86bd133a1f149f886692d5e11cc638466d8cda004434c862b0d7e1af45da8bb70d72168cb458b47156a561c5a28b350a4e2f0c55e8bb1178e2ecc17a82f314564b5c1c991650f96199c40689d70e9a5af44db845309da5c4a35cd68b168a2cd45d88bc708164b5a336c0110d7e1af44ce87c527e219a4b578473178d19a64ce86130b32249c93b92988c57004435f8bc88aef0d043e6940c89272efc5c880110d7e1a645da84931e0e19cc4c9895512b249744068f4f1c2e24e42a0853d179257245db84d512da2d1c55a8bc32b0e13545d88bbd17663bbc315861309162dcc9dc860289272edc00886bf0926149e497893518fd124e00886bf0926130a27fd61517dd130e5e187771791124e5da80110d7e1af4360869909aa2f244b38b47176201045e38ab52716561c406838317650f2e32f8d47166a37bc900438b867250321bec7cf28190af60e6928302ab08c411682a303e5016e4c18dd515f62a245364027978a2efc1be8027057a19b45e3802706fa0af41e5838b11f20044812866d0db61c9447888eb0d32475402d8c371862592c61788631d5a20348fe96bd2856328c402850b247a28d202dcbb51776004481286db0d32055437b8bc310c63b5498a84c31caa016c406942a82ab409436d833d0f964a0c2618c73281a387c8228fd30dba100c0b08155085d0e2e013837d057a0f2c47c871d0cda23c447580110d320e2c5e88bd52cee2f8c3348bd68717009c1be82bd0796124c47c87250e3a23c44758bbd176e004434c833d0f8a0e2c55696af17810e2e5dd865f09fe4b641bd838b0632017c2de8d4715522b5459c85291791124e47c871d067a0044aa18c191062190c3e2874d0dba5abc23d8161080615da1e5c2bd0cda23c447580110d322e8c5c98b9b17322e7cbcf83cb17562e9c32f8edf172e1f2c96c88f9175a404478742bd977e004434c8493099223e429386b917a20af45e746b989922f1c5db892f11f20044293902509921b6c34c91d5176a168c35c87830f96016c37b8bc320ce50ac4318ed5101a395237bd50118f11ae649793ab179119a65e7899f067a1f1449392d90fba3c3c4b38bdb10ba0f1c41896af0b4e134c3a64527976e13242938bc68b4f1f144cf833d11be211490c88528a4f169c00888f90db60fcc36e85710ac615b45da899f067a1a6433487c50c66249c7f588df05be211474c85268cd32ed447c86690fa22eec353c65f28ed19a65da85a7002223e436d83f30dba15c42b1856d133e0cf434c8633124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e440a08005176a08245a38b11003202ac5e48f0f1bbe09aa055c4b514a61a842f2858104d622cc1638b8e8033082400c8b4717923c3c5e34019800a08245da8141120e009c35080190f222dca00cc93f168e2c4456b8a6b003202d43b18b1115ae29ac55380bb064a05b405590d70de2464404986490af21eb44578e4d081102ee5a38b11169e2dbc73e87dd12d605ac4068b67078e15d4a2894bd15f611ec99040b596f230445ac83231cfa0b1c351922b199205b44598aa72606415a00cc731014e2dcc5e483231cfa0b1c35187dd2456258c664925111662a9c47785790072277c582882f216629140d84005972205041048ad7176a064c00288f90f1e1a842d187631c5a33bc5e3865f240212f4375400591f2064c1048ad714d62ed40a081bd16a605b4192806903ea168c3988907000a2a945578ab1140a3cf405a80bb003227244e789df15f21ebc15f8407079e2f22002c1f50e621d8c71b865d1ae2168cb15816d064a01a40558091053602ec39980051de210ea14dc9ff13fa364c558843b08d242a453c82ef23c200a2002c0190e6627244e58005092e1c9c50e8ccf0eda0e3414d81e0837b05041048b4717923c3c3ee8bc714a62ecc0de8bc083272ed41048b47032623e45e4826b8d464d0495e4193976a05040fa8209168e2c4456b8193014e23e421f8aa51a5a2ac45e485a30d460d7491585df12c6332424c88eb04d510fe0a08bb504122b5c5888b47032623e42d18bc90d4648ac4b18cc911d63bcc24c89e314ee10fc73c85bf0c92017c4518bb2887f08245a386a312c623ac5da85a31de6125c4778f0f162205043988453209e10fc7c08c0b037a31da135c03913b21d9c51189f903c2000404a419383ea23e45a98069064a05b41358aa5155e34b45028a4d0aae483c05d8091003227244d7872905de1d9c0c98e8e84d72d4c0b6832500d207d4398826b156e2aec5798a050aae15fa135c4fb03ea168c3988b5300d20c940b68e371ae21974229843f1e7a1b9c57a8a030176006439989cb08764484371826b2a151b9e2d187310aae11a453c8bc90d464b7c66489bc887f294c3778c7f0fba31c2104c20917610b1647c8bfa84132e445dd82c504121e4421f8b728aff38dc6b880bb0cba1cca21fcbb50b462ad416282090f1e1e0c44f88f9028210fc5e486a306ba177c047848b17660d2c00d86191f120a64274935108f600f42cf443f976a0b14104878f0f2223e455a8a01155205043988b5300d20c940b68e371ae202ec32e87330ec610ea104cbbb176a0b1447c8ab502822194410873110ce168c554962b15e2155c5148b7304120c8c163910b0cba10fc0d88ccb0b7d155e24b8fd4836327244e980170362082a21fcaf1148e1cc421f84690dce29e417890b3005108265788b7322160b1c19185a3156a2aa451487310b76434421f857f135e26e40b389c913f2005c04a82090aae4422433cab515522bc45008069064a05b471b920f1ae202ec32e8091087e219cac38e090d462e3a433c733221642a2432cbb511f22ad44108141176a0b1444f88f910ca219c1a587cd15e22ad45d98bc9037a006c30c835d1782023c72c8f8926a2076c01d82e691470d2c00d8d0b0c321904a5780de90cf26ac7cc8bb290cb07d45788ab514022aa43988b5300d20c940b68e371ae202ec32e843f0e662086ac387638d462f22399c0192e9a11a22bfc9af14e642a4827857f1d8a2c5a373c7312152442c5b9443f892e10fc3b242c5976a168c0a088f9058a2e7c5d38bad0f8a294c5d5865f1e1e24a496c42c597762ed447c8141058a1a845e342c5955224fc1c7865f2402114c37386ef27ce31e416289468ddf1f148d046e7871e24fc6508947166634fc7878bc88d4b03ec1bc46a194a62f0a27dc65f241a13ec5b7448f87a25d02202c98107f73d14131d73f285d05065c8814117790966163879106462a9c2d18aa9148e2ad457885df2216125c12c8b4916962d345898ad9138a22cc457925104c64b3498190b3079e0bc487b426393b6274c58289af105e0bc485e4259893248ac6648963194e329447790d1216644820a0c141176105a60b486ec82d72d1c5888ad702d61bc20a0cbb702824202102c1670de105ae4b583fb116505065dd8975176a23e42028907004e123c0a086a310c62a9c83e816b0e65050612c84b5028105ae5b98323058e1bba0a0c93f06ae18945c78323058e1bbc5358ad71622098c3f281410d421a941028867194a24f437388211046228c890816b199d1b9e16383230f0a1c742d18e9b1e162b8457486e30dce279c6a9840905fe39ca102c2c706461e143ac88b3101a1b9c204840706f60f1c4ad8f7b2eb62bea0a0c323058e1bbc56b81b50b461e14553814110ce21941028e9b234e06dc4518ccf2aae1bc2102cae115d62ac451685df0ec608120a0caa706460b1c3778b11036a1c742d187850eb2406c4598ef3104615e424b8ccf13a6272c5208941144e2acc5778141041644ac6528093002d250655e82691c611bbe0da85a30f0a2b945548a29148e469c8de95bd041601a4980448f976a25d447c848f1362250412cc71d0b461e14608907d0dde1a843528a8515062b8c6a38d2d2b7a09649788e4e93632a1c5d986ef892a3b92247cbb512ea1bbc47c8405091e2f244a0c6a310c62502055d20f0156) (q (ReplayFast.packedGroup 6 0x13e202804f189a2054629404f880a32842d18f2505f2013c81a8815105220ac32f86a317e6131474193af15662b5466496b30bbd013e65085a317f231fca898c712a6e37744b190bd1032205c5a38b4516962ad457e8ad906ba177c927804f092e275c4e982f7151e067472044059942168c7928c4918c2317cbdf865f080a3c3a2bfc8f903aa064c399857f120e009c00283a70ebe1ba45e4475f801219fc57d81c32d311ba60c9857f000a241c01383a728862eec35181d5176a2ef400680091e4a36fc4068f4f2d3206a40e181a327a2273494885410a7a0f1caa883f10dce00fc5a384b315ca2ad4374873d0f06138430c92708aff07540c9857f0e6755849d8862b19422f1c32f8943166634fc5e486a329f11b9e35186e68e5331246278c4d1fe22e02374c5a30bbe1cf4a7e87850dc71e6c603457f920e009c00283a703aa15fc08192cb088e22a413b86a112ad15fe4838027000a0e9c0ea81930afe2ed437180fb2d3206a490481d325220a141e38dbf12ae003c32486391776245c591805f0ec639cc4108aa51556122c69f8cf308a2114c3738c6b18c23edc5c746e7ab9225aa371c44706ee00bc01592091cfd15fe4838027074e545c0e48afb09ba111c6df85410a6e040431e86e3001d07564838027000a15fc36688f903a91b361298751296621f4020810106ee5b6494241d5800a15fc7838193120e009c3a8873303aa040c3d686e7007a1d7c3b380770d9a245c374891b2e8e0dcc171949527ad1b363a887ad007a040c3af876700be4a1c18b850b06f61ebc95a41d58e66241c01380050afe1d447838193001e144c3949193007a192436681d503a60b8c34c8fcf12fa4a1429f8b1b091612c43e89495122e2c8c02f8bb51043168c6ed4733920e009c002857f0ea23c1c1a088cb0e66040c3d6803d0ebe0da43b39517250e017c1bd88350a165b1c3d7c649176a39cc5548b39178e2f2449489468f5b040c1f880411a4a0dcc2d98b0e86d3040c01e875f0ece0c549658fcf06d11d9e081805d207a4eca3afc07301320172399c907004e00142bf8751001e4b3c399475190fe0944a5947338a2600142bf8f07120e009c394803d2326075432486991f9e4a14676853f10ba2c6c24584b11a16177c55a8ad7168e2f1c5dd86ed1e1e2fec0b68b6e8e5301041f8948f005a57522bfc8f90afd1c9e3bb86f78fc60102374c103250a0c4c285805d207a191a373d20903a60a0c9654579874e15e435cd747001d15fe0c98907004e00142bf82530d7242ec0d386e703e20abc1588f588dcf241c013951707460e942d986e719b518ae3158c1a8d73241c0138005032615fc35c8253037e070cb8c93d1164a14dc68c86e7a04a0a4a35cc25300120e9c948944306ee03ec65b96992b765c622bfc907004e00142bf86e90dce0c5c18e83432a760ddc1b9824b04a20fc435c803d001e4f5c44d807719da00c2373d2850746142c35c800f02061b9c32391fd2d791ba648380270dd2074c9048285050656ec1b846e9920e009c1a081c90d72003c08186e72d820da48fe86dd2d7a3f3c28592848dcf216c5928d0c86d3040c1498f050c8e0da428596d48d73144c35c885b164a150496891930dc740fc36e46b98a263acc87296412aba4d5a2bfc3a727ca15fc350c917062d15fe2bf81d3050a56eca28457f839215e657d8dbf107e3f5a0c9c8f903250afe4228f5a837b00b401588568327241c0138005032606f43e284fb057e00340e38d1d005a25f41d280fb27a20dcc12683f1007a145caa842bf89f60afc26e44fb8056073c68e44dda50a00c407d8446887f4a149438319039e54ec22342bf908a0afa203c5a3178e2f045df865f25b21f72202c4c516890afe3a68533057d0b161638f8a8327241c0138005032606f43e286430dde20c467b874f038e073c16295d5250a00c4a6883f11f9e003c03b93b2858b142c15fc4750a7e546a0dec005120e009c0c981bc85370d0c104426b9076142cb2096bd1d665574280967284134a149438319039e01f401841bd978e2ed45df8bbb17922f0c32f89290b461a8c76a94f916aa2eca0d8c83b27a1064e26e83a7080a05040c9894d0cfa19fc57d90f92d324a1c08192cb124235e412195cb0ea1064e1d38dbf1ad6213442780fb27a235e4454824d19f20fc20a0c83921f202ee3aa825d0e9d00165db8005210102d621d80ab85de42a200cc6490802101c1bd86e91bc6256a002c141120e009c00280ab016a006442e8863224621b46278c4d1062190c3a78cf710062014020827702021ae4a5a86f71f9e057cb6440b5920e009c0a0800501562ed405a8bf9172a23e442e85a30e622fec3518875125221b48a7911917e620c432186ef19ee200c40283cb0082114c55981390d7248042ef8043154a1d7c65382ef13cd02d647c8bb5000a02d45e4887310ea2e44351865f22de435c59c8b3d15522ad456c90d106ba42fc78c40b5920e009c0a08005178e02ae42e8a53080a02d463c95c9107202aa05ac40514a62174398885f10c64d1c0a380ab8156200c40295a30496094c6714005976a0504483802704122d1c0028bed016a2fe478782c4816b2fb4529840517ea2fec99886a317e6258c47580ab17ca1e3c95e40ab907210143e591ab0e9a11ec75c942f2abd00160028bba803323e462a400591f2) (ReplayFast.packedGroup 6 0x3c14ae095d51402003c37e80fb1dae0fbc51a4a018a264b4467585b32ba527fe007851325a219c42448b2f16365e7425849fd98d630dc608938518c113fe27f8bf093f32ce45788bb722522eca10cd00d0431277e37e95d5052a0de43ff8ce293bb00143fa803d02021904323867119d642acad181530fc227344ecc753050a1d324e7c1012a9d272e6348c5f26ce272a4e6cbc92b322efa4e5d3bf18d127263d981011e0a1bf400747b3807600f43d949b9852a33acaa747f5932619cc73887f51b760eaca17853d1a121c5c38892d50c2e061a4dacba3175a2eac9d18ba0936301a418649ab8206010402e88a302624b124bacaef1cc9254e2a188569283006c905822f1f260684a0c8370927b07cc117416f932a05ba002c8fd0009232eb4c80fb11475c1c1bb487391d2237c15382e290cf19fc6d64865928e3e84b36881529ad20be16b822e904f075c0aa48179bae39623d7cf0d22de3a7c40a8ba08f5b32844b292131d3e54da3d4c4e909ce14e42cf4767a28a2eba3b1c7cd06820af22f2c5e518ca2e143d48c068ebf191c9bd86408dff57243318b4716922bc4589936117e21bfc6314741901a253c9ce473395da3992397d5c90dd22ef237fcc65170a203c7aa46e997222f045d88bc3290a2dca373cbbd1782203c5e1408d82620232331cbbf0c673df45e0457f97222f045df8b531efa359c74742c597822ec45e182c516e513c649f89291d5e53e2203c287078910162a08488873b5d5c3fa43019d660bdc3224005800a2eda139c4f1128d01ae1398e34800b23e40024067a4120dc2002c39d000a0cf4483802707360c6402f806b1c22267c0338c1b189631ac634969d2a1a39cc2028d47078e2b54834843280cf2ed41ce8005067a241c013839b063201ac4cf8f771ec63844033840718923154629871d06021a9c626837710da2054a9d9385155a300a180c0671892241c01385a3000a0e747b1806b0d9a0c042bf81d31c06300c017976e880f168c1ce8005067a241c013839b0632017c035899f1eee3d8c0338e110cc61a9c1bb83712a760f1c55686330cbe39cc5528d3f0dce101c2028c108dcf5efc7878c608d4f4024904466387363d8c366830103a620dcbad463398be101c607457f867a0e6c18c8f63155a54ec1bb83012411101e38e87891b690e7647c9081080e00140358e1100ce2ed45dd8bc71792197c2d186a7155a50dc1ce4407977e2ed45dd806b00ce00147088907004e2f1c5de8763133e1a9c55687d10cbe168c44f8bc912520e7442e8ea705be52d4016962d078e4ebc6d1439d9e1e2d1c1b4caa92f450c06708899f05c21f4c1a3863326e64b4437f82930c8220dc1ce81012e1901ae47c806b000a0cf4483802707360c6402f806709920c0431593b118ae31946358c692d3a207c7398da926110c06033800500d6132431593b1067a241c013839b0632017c7b181a905f20fd41ab83010cbe39cc5528aab155234fc6798b3906d222549f389431052542c59c865f128e250c7a5839886d331848be8f0e8603001403584c9178d01ae47c806a82df254c6dd406b80ce0da479284072ac205bc9d8862b00d632849bb86630cbe250c59c8b3315ca34fc2bf8bad18c231e418087850e79101e5dd8bb5000a241c01389951b76382c57d828106d22f244ca8dbb0c92101c4a983c70dce2d1c554926c880f26546dd8649074210c421c83c702ca1a8c76386e686d323e4033800527c601ac5e49619177d01ae3978067800a241c0138e0f00d63d8c1cd833d038e073c20387c5133e3ddc033844709ba040c422874d08ea003a033c1cf038e190c377883100ce003c1b48040880f23e45da80051c1e241c013806b1ec6073c19e839b0632101c5e38ca100be2eec331c65f1ce62a945548d3f1672250ca6d857f8d465a8a203c39b04d657040188c8107ba0f6c099819300811016494865f0d46259c0eacce51ce5064e288864480d723e4002806b1c1e241c0138193176a2eec65087c5080e2f220c9c7c50c861bbc4188cf70e9e064c8ce8adf057e11c4a1892cb0082003c1ee96a68327267c3e282e11ea243f4474406b91f201ac5da416f9942312c6328c6b18c631a4b4e9331102237a2035c0051c1e01ac5dd8ca117921cc4ae486a312c62d1c5a28aa9166a2f1c32f95b12ada39cc17f8edc80d723e45da8bbf17922eec00283f50326075403583c7120e009c135962c80d71a8c32f85a32ad233c45a38b4516964b645548ab5166a2b643e58e7306ba4c245cb8c0b00d601a4413816e85ef03ec76b41d5832624a45e4419d8c8e03ec34b4193800a383c5e34005800a2eda033c47529a25752002c0051769013e97d8b44800b23e40ce8193000a15fc783889f03aa241c01383570c4a2efc5e38ca10b463c945dd804f06862ef432f82f726ee250c59c8b3315ca2aa469f9201210a39cc22e8049080a2e3c5b78067036510163ee8bc085ef20545e0419d832600142bf8f0703aa3c9447c8ca1033a306c60b8be718323094bde8c1d18461a8c7878815272e2d1c5a286630cca2b945788b3515fa393c4a295cd28120dec4eb951714ee06a42338740833b2efc002857f1e0e07541a08193113e241c01383570c4a2eec027cca10b463c94202804f178e197c2628943168a2ce45728aa91ce6017c18d81a90e7a2f24983875d1e1d))) (q (q (ReplayFast.packedGroup 6 0x4044ce87d3104a498c2a6cf050a1b02840b18177115510fe00280b9133a1f1421f86bd0d8214342bf80410a9a1dc48ee82a5055636bc470884727a11dc63b880fb2a76214c3b780310b2e37cc6d7477186e60de494282a11b5d153636087c5133a25a437d854d23ba1d8e15288e68aff1434002843f0d821af405c87c5133a4fc48ce80410a9a477415288e71b5e238437a885301f61914ad18517001a43fa2a6d2630a9a03ec68e83ef2665153645583790cea093432295a321fd143605c800524c610fc36086bd133a1f14412801f0ec601042868ca105ae36bc2a680fb0cea1a645e4877123ba52c4064822f0456203419081a90afe1914276889a8ee302e40029263087e1a644ce87c5104a007c3b186c10d7a01042868bc919420b5c6d7854d01f619d43b8880d0c8a0de427695a305521d4c11781a9064215fc44dcbb511e62edc5df8bb31782561c43687f115fa2aca2bfc57f17691dc64ce91d1019114364188cf6887f02e43e28005133a10fc286803f0b220fc444d87710df219d467588531fd2232e13a94ec913716443e2899d104a1be433a8ceb10a60b747f446f98e2e5654320450d800a02e421f850d0df21dc444d8041119619c433a8ceb1cd627e2465c99d19ea281446581c7039e3e0a50eccf5049a090c7c14a05a50a0e942cb913c91371dc43e29263133a01044b4913901f6214c68e874d07de2b7cad183710c7a1c1ca39477180421f14931899d0c2e4fc489c80fb295e3e544298d1d01b61d341f78adf2b460dc431e91dd07e20a9438588e68df300143e2899d104a007c02082d71b5e153433a8fde8a9b0b5c3e28853006203240e592a9045514364ce86ef1062568cb6b8e190902165c38886172b2110fe3e28005020244e210ccc35184631a46078c712a6e01045c68b6d0b461254392828b0f2e004c7328dc31de62bd42a686b51516130205cc005120e02e400a830f1722086408f84c904b72f5c5ec8be317ba05345f04219800a241c00a830f17220cf44d080110d821af434c8e0f13ba007c99e87630bca2ed410c8939087e5724a838bc704b6143415b8cc7078e28144b6450d887e14346188c2f10223e2a286c43f2b92168ca819147168e2d2455a8b132cfa143212dcbb5087e572434989390bca07bc1bd83ad04b61be415b82b5078e25b45a38b45156a2cd45db85a30a1a3ecca8146f9887e1be46168c31185e204489a46f9887e57242d19503228e3d845a3881105a32ad4286421984320b4437c82a52ac610e40c18ed68df310cc2188183054e0a8476b880485a30fcc44d8e1f0861086620183ad0a1620ec9f640b9800a02e435e86c1043226843b886f90ce233ac02082d12df91dc60028219134236ec4e68005043226846dd80b90d321dc45da843f19422f0c8a38a05968e2ad45db85a32ca127767448349030a185c94f87cd0041124e1a481850925272e09584388ee3086405c826b000a1b0435e91952c591bf64d0834925e5086600280b90d821af434c86e10c4a086432486370ce61dc4020862b13961bf4278837b11451dc600282190ce633ac05c86750c6a1dc43fac24b1dae202210cc0b90d321fd421f8219177a27744efcb470cc527765da8ae517822f0c7198bb28feb086400287338602273237ecc6b186e45246088c7918c238b49518efa8603264c1ce421981721a64002826306022f1c21f95c929f208645a38b490aee2ad45788b130bca2f0ca6c8bb70a1a204473e8b8516f6561c5bc450d983a318cac38c08887f31ac6088c790f1e54f210ccbc71942102c10c4301800a098c05c86c10d3209ac18095a30c76277c1f89563114620341bd8bc929f22d1c5a28ab5166a3e8474a4219ad462d1c5a28af1166a0862131c99304c6256205cc0050fea273437e80050a1a26843fa87330ce233ac50280212b4e10fc502864913ba0f1c05c4a05868e1f3416d81cb1d1227fe00f823093bb50c44d08d9928520dc413a8adf198e246c3a747338c8218f407d95a30afa24648dc457d93b233643a6443f867a4cf421f40b999422f1c5e4857d2b9202e4aa289431d86503c60e4587a59e2eda2becbc71942161c5e485e52b922f0c5d9840b0afa16e22c3cbc7179217945db8bbf17862ecc5e0840b17222d4c5b98495225241fc19980130e662bbc57b86b5166a28b47d0858707ad1bf628680050fea27744ff864102021bf24ffc6250dc218ac4e586490ce233aca1889ff07ba0f6c02083c70c5656ecbc6880d10ba27f4494901693ff33acba38f7b13fd19b63368c2c94072d945b4814d16c52776002850d134209ac4ee92d109020bdc288859d0e2e1c440c1891913b200c217bd2d119ea5aec17b863e93bb09ac33a8ceb1dae092cadd95d30c721efa286c0050fea14344e646fd99ea18f4b32829313fe010466b927d050642ea286c9dd000a1fd437e850d0016040c7828cf50c8e0fc4338803f0a2d143600287f513ba1bf43b8863d2b4614345028a031791281600681c723da346a501c4ed178e3284ae48bbf17862f0439288110fe22bfc5808af11676086610c94d88a1b00143fa89dd0dfa1dc4052850d001d1dc6324877093f3073c73f4771978e2efc5e18bc113f23b0a286c6410c7a1dc479c80fb0a1a27643e687e123da246c48c8021030e3e5406f46fd800a1bf41f89563107a37aa37ec26b000a) (ReplayFast.packedGroup 6 0x121447388df0d320a84286837106f608640eccbb3176a076470186cda1de315a0eccbbd08c62edca338f748233019c05c800524c610fc08c885d10fe2f1c5d98bb5177a2edc5df904d2709046603380c901720014931843f02321a6436683c7054a0abc1558bc7179224a446d878312ce2d1c5a28ae5166a07645da88050e0f1c1c5d941d98f062f2401f84b1101a3e841bd9577259607645d9952917690766ae7848903b1236e0029263178e1a64010899d11ce238438186fb101a25a446d92cb11cb0dec3d7c92912ce379c7d046cd82321a6403380c9004202e40029263087e267436687030b2e1bd437d87af007e25a444d88db00164aaa46dd01d01b63e5404581311145226e1288f588d9b046434c8067019202e40029263087e267436687af8f061eb45e38bc917662ed43318707168d1eb6128850d10091b3647388df0542143435cce69113514363528fc68233019c06480b9000a498c21f899d0d721e0c28683c7178e2f24366857502311b365e483c728e620342bf8bb3176a1c1c3668bb08a1b1ae43c18067007e12c406480b9000a498c21f8f050486236c2cb951f0a1a2f1c5e48bb3176a1c1c59c8bb10f5a19243d747ad807e287415a81ef001a39ba383cae515e254a4a754243933a1be4675824305a623942d983708d73019c064802101720014931843f179212142ba86b9078e04665d88b9126e20462366cb47167224a465693c912c9076601d803f163620dc00781d90ed51ae600284850b2e00ec931899d1e0a029435c86750e161c1c04580db12d11ae650e864101f600c416988e1056a101c7c681ee8a1b416458d800e890b267447382d319d61be2033c0c9087e02e40029263133a541c242850d0d72230436683f11e0a1be43388675250a019c73f46cd916e0974460803d140a12c444e81530d9a573c58d9133250a003cba38cea8d73001405c843f01921434a8384850d72165c2c88041250a04044e783770cea33ac904824b1cd65a6235cd263133a1ae43d683f11e0a232c37c88e50ce219d46758919850a39fa3d6c99d007a1eb40a991330e3219c433a8ceb0c2e24947358e7f03862cc23d6c10111960dcc14a837911ca0e946758d1125a91ae636695cf0afe4a1447296d70d720b8a286c0050172541c242899d0a1a1eb446083f102a6246438c47ad8a1a001405c9263087e0324a838485178e0fc408081530f5a44cc5168ceb04fe09d41bb47ad819210fc05c800524c6541c2428bc7179214341f8815302ba00f41e387830042165c46689cf0c9219d46758707279e39ac5d98bb5177a022c23180db2a5e334c59c8b470f5928b6002899d22661c6447286490c2e20345d98bb5177a48fc669450d800a02e4931843f0192541c2428783133a14344608a050df219245e3804110fa2ecc5da8bbd08c654a45748d532bed143600280b924c610fc064850d119600145168591008128b60029507133a23942bf8e69080e288c1b846f98df2185c3884a239f82344400680410f6712bc72e457faad63f1a286c0b9000a498ca838f05090a040428680050202185c0bd94350ce242aa242c0c9087e02e40029263133a15fc51183f1007a0404516889d0f661b3424293d7001e56e467592852e8d28b6a378597250a0ddc9d0827b1489288e00280b9133a15fc9f880c9087e498c78288cb1446281402085911fd221f437c8e6919d6021c3b74a239f56238494295d510b239a414296988aff032405c800524c6267451689690afe0fc401e81010c82191c675870728de578c44e880104fe0dda2bfc8cb0afe281402085911fd2288c37c4a53986a308c62f8c0f17562e34a958b6c949730d46118c6918be4e146074a2d8192008405c800524c6267430b8bc7145a0f1c1f8803d020205ec0ae864101b61924338867519d6022c73597471f8e0dec13f88e110ba4d0c518c929261528b651688cb91960b8a516c57f140a01042c88fe90e22288e67585b31971281601e89c9113915fea378fab0b22341c51440c9817200144ce87d3104a007c2bf86bd0d82010416b80c90682249c11786fb0562239a064c0b9000a498c4ce87d3104a15fc35e86c100820b5c00f843f01920f1c8ee94b111ce08bc2ba832102322f22064d263133a0322455c28503ad032616b87d3140a03247d58a2d11560de41288e688aff001405c899d0fa6209400f92630afe00ec16b8a31068208bc11894b103ca07247828a22946302e42bf82d7007600144ce87d3104a007c21f926314624774a5880c91f5608ac1428a4599d60a4c42c4a31817215fc002899d0fa6209400f92631461290681a89fc94630b5c3e98a0501923eac5148a2d81f600c420394be945342ac3204a05807600fc15692a906f20dc411580fb07dd15fe00280b9133a1f4c41292630afe0d044938a0507e23c1479b81c9037e288e6758f82940b00f4080864119d61c1c16e95e28aff001405c899d0fa62094931857f07e201042c886f90cea33ac16e8fe904f6226e20383708aff02e4002803d0afe227408087d324c626744e7867519d60b74470877184f6101c1bb457f800a02e42bf88372f2904665db8bc7176a2ec45df8bb3177a2e4408c849508c61e249ae457f800a02e42bf83c7133a1f4c21f92632f2a0b74470885d26862edc5e38bb5177e2ecc5de8929295612543c48f468aff)) (q (ReplayFast.packedGroup 6 0x558c406883d1dae33ac07d86410d32228c1bd87af17910bde00280a104c70fc4360979b2b7633ac4e741d98c26006c1a5978b07e200fc0ec41ff8f2247ea086d5612b9204344948965168a2d2459a8b131f4255dc0ff838f26262e9a0ffd61517e104366348c5f18ee2fe45d5875917190286033800501420434064c0c913990436050810d1399076630987d7003620941a592990e1e4a7a086c0a1000a019c4c9839d1f321cbc5e440c98c26264c3398959075650bc2c986028143001403386130f9608640508263003a25a4086803f25321c243808cf50191043613180a1000a086403387cb03b207c40ff80410d7a3c1408641d9800a08640ec42638142001410c80670f96098c01d80a305ce040c02e808d11450b9e01d803f05ce003c0f281c10ed50b9e238874d13b220346758f390d322f24a7c8bc7168a2cd45d8900d1721098e0338005014208643e581d903fe010435e8f0504c60bdc0e081bd05ce1d4c7c6847b28b200c217bcf3104c50b9e0de840684c755f465541ff84321b04080854c83b302e402086bd03b102e636089c88143001410c80670f96028405c81ff007e098c064800b0206228c14a8379078a00b4675851706d90326168824d06e20de406480fb080e1d3a131c03f04a2226c15882631b7a0b42131c2631ef50b46abe90fe84c703243b541ff8f96086405c81f100821af478281ff02190866339826283ff07fc13580412b821af42889665140216cc78296ba83b3144417b86750fea33aa086c1d90432090c238847b0e9604340074243a6661d4a10cd3330e9d07660ec87530e9a06f41f741d988e211ec00780c90e9e0436a2c885681932b7c35283ee817304044dc40a18f960014309801b104a0d2c4c980a100764a7c3828f05014a552a050c2e703e607047c692430461019e002890701722674033801500220c3c5c886990d7a1b0419e84c3023e2f445ec8bcf17c62f340208bd70f121c7433395852579019e00280b900ce02847b1839b067a0c6408681d9003e54ec1bb92090fa603220ecce890dfa1f4c010410d933a0cf408683dd07363d8c4ee81c7039e54ec67584470c8a568c377410d873632c421981852a75028603380b9000a498c4ce80a107ba0f6c10c81d900422f1c21f80412a0e2ed4121887d0afe043408c4243895e2f2437282d0843300144ce87c500821af408c856b04323fa4423885319d6060c89b41198b221af447382df083233ac38b40a1817200149318067014200ec222811903b2294c5da824310ba21fc16884af9c061b3460242d19e4a2ecc5de8cd32a522b846968dd3176d090e05c80670142046400281d9007611149318bb514a60b644ce82d10f061eb46508243101a2f2437c8431064211ac383850d095e076c11982b48e0f45044368cd28df32f2440694310b6614dc1b682b503b61434372c6e5228114365d9850d177a334c40b95288dcb50dc669450d98c630bc9c28c5886db0db4322424385b255642cb824285a30b644ce8fab11ce090ea1896fd0e061c2c50e837082330b64002899d0f8a04646d782ad2d69028605c800524c6019c4ce80a110ba090c0ec8021178e10fca838a05008216442b5887d19420b4445b88c304ba56dca188431064211ac1b88233176a2904257cf25095e2bfc82687f285a302e400292630142019c121899d03b2008421f9507140a010443e8ca11e4a15ac5e3885d04323fa440682d108620c84235850d15fe4e72286caf1177a380cbb589fd095f2ef4701870688d7489462c42d18b6618f2121c005133a1f14744801f0192467444e86bd0ad608646d78fe928623e8c429421985be5e5a050c0b9000a498c033811903b2008410c82d1087e541c78280a11ede01040868e6914465ad40178671048504362c8899d021a09746758f390e2e12bc0c19703006110fe7c286c109250b46ae7962c8433001408c9263133a3a24a838f05043202847b780410b22239c46f82df19d62164121cf390a061eca10cd507139201042c8857f11bd07664ce87d308d6209400f4119800a26743e28e89003e032408c85972862076499990e283b3165ca18884710a62354675818301f648e409b411991ce237c16f884510a633aca18818301f604dc38b871b0866553c04493f90d7a26aa064c99d068e1c34911406781720014931899d087e03240338119043221fc15682b3054e3c941b8837b250a165c33886f90d3207643c182d083b326749f888e9179220340ec850c8433001405c899d087e032408c80670516498c10c83c7054a0aac12187830ea2328446d8597119a4a149e8825f2bb206a45e38bc91e4a2ef45d98bb51a522b845748cf31a7e354c59d8967176e1b946c285a30d6a0e4c9738cd091b702e4002926300ce046421f80c9133a086415582a504861d443c19473101a39a446d869917922ef45d98bb508c657c44ef48db8556236c96588a32d320a1467587110e2e185caca48dba50a0dac2d98fdc8a1b31fca9b8a4a84873eac470928527a24b2c015891884330014242837b250a165c121869904321e0c3d68f2505a314341688c25182231848748c7285a32ef45d98bb508c62edc331946705a22d1a286cc35184631a463f8c0f2a6e4af210cc005090a4a142cb899d27e20862242c37306e203ec08192092d3108665e4803f007600144ce889f0dc2) (ReplayFast.packedGroup 6 0x5b3c1b94a5d91f2204c5e2446788ce347c52e4a6ba50a1e6a531d5db1c2e504a52bc44f207514ae29585250dd5294e2518450949758fc48647db8fb649ba522c02d08f23b8a2e7c0750c1e173a211c42308524a7a520c74f11c60a8491e4a2d87c222444bf44ad9dae589a239d12f007e1444239800f100e01ec91e84ac81eb4b4431e86410a1603d47e395fa94470b9cb214a05839e4332501c679108252ea4f0c9e111fe301c7498c6493f3438424188070a7227e2500c97111cd27f6446890893f30a8447141738c1605ca4f0c90913bf1e343c98c0a93bb5cec48649b9931a4aec1ef897f110e5ac24dac8f9178926ae16e81c904612616386890892332424486973b0f262f941938b9691b7040c13591730c8e157c471827504fe4b2a466c01f045522de01080d881a740ac4c697870c8225fc443977f280a17542e680f52316034c3a84899838a1d3a446c7870f26301240bc403262120566b5803112b60a0c3a7481391f21fd647f93ee8f675bcc72f96f88f5b03ec09888a319d11e8616e8231050a238a3cdc041049a34141b8476b9cb627623b1c8f911fe5aaa3acc33f28191d462199667086d1d16643890c8e7303fc3af4733a89e2432397c7a518091c3e3cd8c5c8e1b2ecc3cf8bbc8e1731dc3cc8c5e85130b6c217820f05111c2663b8b8d1cfa2fe2383c74504b91c164c297b68e03584c5ea46fd80f61ae210cc21900811be66378c5d102a31ea374c79f0f422de2372cb1f1a8a450a366d3ff0a2e1d7c01693688d7350ec1d1827706ed1a962e3805c8c87190c94f466d94ea1ea2334c323169d199e369888f2e59190e0c5812b025e1742315c92b10be3d7a2d4c0750ba5169e2d982851b9915fe870880a8a9b0d04b76450dad422f62264cd9d29c1130e33c975912b2367491385d4810b48e404244819a3643fc0e8802f09011226289936c890b223440544738c8e18f409497ac88ab5c940c544458a76167a21fcd09256910564948eaf12c50fbe29f848886db48241bb436b91f6019a187c0d500390c0674489a10c2613a4075801c85ef30944098c3685cf092c41b880484d7040c1358cf485a31df447142b5805a3ffa135d7791cd5098e45193b284b70acc44c422592620892121ce510dd108963f895351df908662548ca883b326546dd411f983230ac63094dd1a61019e47c8066821b1f5c1a59344817326743e98824811b159c270406791fa004200ad17f06e20de413f9248802300144838067011a0054008830f17221af44d0833d099211cc2d3811f04b5023600280670c26023408691cf155a1f442cc833d0e721af49c3841501710436002808d1342019c30980eb021a3d8c1cd833d1eee51742d38439063248240c2953b06ed0436002808d13423fd40338613021a0f741ed821900821af42c687110e321924675818503b22034add956083b307644da421987b60f744d086130b4e40a41ed83dd082a163402041ef9342184c0758e890b510436046816f021a27320ecc62b178e2f243368a0313c23c32086c005011a2684033861301d61f2c744801d01721af436092990b261c0ca18843506e20a8402040b98c2626843e580eb2e4650c4514824306e203ec2388adf006250a451a408d800a019c309808d133a1f442cc8927021a02e433493f10d7a4c12086c10d0d82054c38c40b9817200140338613011a1f444ce892724c616640f78dfd0d7a1b0494c81d90fa2089402088e711d20ab435c41ef8fa2267478086bd0d821154423885319d603ec2f380c9825a0dca05cc00500ce02343e8899d0b3202e40648dfd0d8204368ee876307e103263e88f010d82032205cc00500ce184c04687d1133a249c9318599017203246fe86bd253204340ecc96901aa179c3389662821b1f44112804110fe239a064c64310621152046c005011a03244e689930ce60e9c4ac40c9811a07640648067000a086413181bd021a4a1442b89f904f64b2a086c00500ce023408681d90192098c4068bc90ce214dc31e869903dd098e3e582b483df098c5e140c9800a0c040f780c904d64a1442d802b2e8e2462135c6710a164b548ee83f10556202a0f7c26b019220f467593d104a21ffc96a83f083b3043404681d9090a0e9c4e641d9821a023400280670c261f2c10c81d90d26328415a82d10b2611ec275801d03de2f22168d2851972215a15ac74f0e9a071c0e7847b09b907beae487cb000a0a6c1a1802d005e19c423d928305d615f43a681ef0c7a203434c950712c60ad45a2823315fa098c6328c6d058b1c943f942938f2239f2131cbbf16e61e4416241d984d65752086c08d000a019c30987d70682249c2bb899313990326ab195bb07e233ac36082928143141c2a2408d80ce001405083c7011a03240ec826305a204345e442d1932619cc4ac8955285e0dac6864263800a023439940c9811a019c0648004811b02841e3800500ce184c3e58219011a2f1c5e4892904c60db4a638649168a273c59a83f1007e0aac205894506f64b2c168800d25fa12cc45181c501f600c42c9847b09c1098e1e382632ac6203441e8ed719d603ec451837b2a121eba046c0050432019c3e580a1078e07645e382f719422f241b68649139e0fc405182ab05ce040c965808d00b90db6a638b45166a3a7c786956d1c52574217bc00501420f1c10c8bc705ee)))) (q (q (q (ReplayFast.packedGroup 6 0x90433d941d05a60ad44c683e11eba23842d9843514ae412a15ac0150ec623e452b824c8483032c36986d5002a0104444800b11f20624120898d05b23d747d585172115090647c8763002a173c12641898016032cbc3876302064ad41f283730a2e165429b94c9056900566748763031211e423780150daa1b4c36780cb11f222240078a6b287e090433d941d05a6070c333958304ba238c7f3901d09ae491c12642418da61b543b1847908de003c535943f224e11f4065978711f25284b8d902f24825534afc8e690632134c0df94c906a9062667480151df21b543b18c9f031223e40658241283a0b4c126898d07c20eb421a4241802a3be436a8763193e062406585d50482263416c83e1086e0c4c21a4241802a1d8c06bcc9f010b23e4126401599d21d8c042846f08fa23e406586cf1112003c00a867b283a172c12080d711fe0f847e18bc5069f508c88340d79fce035c12640158196222404291270ec611e423e978711f200544c682d907c23d7447388e109a62164a14954c802b23e400a824d8e662f1200ac08529421d8c237800f224e183c00a954c81af183c80e80dd248e006c1a740158ec6183c06588890daa1b4c367978711f20f943cd80fb049a101c1e28fe7002a097416981e511c60d3c26b929e810b33a436980cb0ec6035c3e38ee91b661d4c15f89d90c1e2034429941d0baa462c3228517001a074416b8467131a0f840424467a83a175402f88f901965e1c3d690432bea1ccc23340d78196222447c84730cf650741698f5d0e0a26341f088e10b6610c421a904b01ae03342e9470591f21d145e245c7aade0d3c06e44ada846534a239c0cb2f0e1d8c47c85cd1dc61754307805f244e049445188ff08e6263416c83e1247111ce10b8ba917be31ec37c8bf716d60c94996421793ba530c082c7871779032e10b86bf0ec6355c30380cb00b20d6a065c0cb042e1afc33788f90ec646243828d57196a181c2399511020a053c47f8715190a263cab94105820a0102239c0cb042e1afc6ab876323121c143378cb5020a12b4229804111fe085c35f8705019619bc65a87e30ec6181c6ab814f0e2a263c47c918908e6321453c44ad9026085a082c03b11222abc0824489850e0a14750447398ea317463d881f08e50d4e1a9842e88e731d45d48bdf18ba31ec633961f26c5085e47c8763042e23fc23e83a2842f032c3b188f9095a25dca0e86770cf223fc2448c9f042e002c03d85d30bee171c05b89d9190a199c3ba87db111e11ca3edc59f09661f6a3bac07b03921dd2333c5b32825171e3bb86672765085e48087630912327c06584ad12ee23fc33c8677283a192447c8a5d016e1bdc4ec859f1512217456684e10b8e085a566cc850916242463a8bdf18ba31ec633892f1577207c38e92c11285085e4ec8b1b09ca1f6c00781c904920c6c10b81a69513507433d96e1001e12cc0e1824909c2336c71e4a5d8cf2032c3bb86a494af183c2d44489895a25dc47f941d091202dc4ec8a5c8913032c2568977091219e435246f7807a14449b646a58cce1bda244c0cb11fe19dca0e8763007e00ec3bb88910b3e02dcb068a570912002c4808b15014612cc31c86a509c11226065803f00761ddc52b80b7048a22443b188f9091251fc00785f72c0e12cc14282810fb65b0c0f283e106a208a252bc0b70ec6183c2e984e100ea12248e14977895a032c3b188f925a218f4320850b15125c6c77c95750062041400788ff0386092486694ef1ab62ef45e28e43177d041601d8777020912b625680cb19d2224459344ad92ee1b3c065876311fe12b4b8d8ef92aea1754aff85130a164d6452b8031140a032c3b188f90fb633a4007824528ad2abe016802b165e216c2899632895b33a436788ff12ee1754aff8a5726b2032c28585130ec623e452e8aaf00f212b40184aaf8b9a183c0078aab003a40dc2724aab8f9e5112539d63f172125de065877719d10e8e64294c281971d8c1d1866f0d7e181c6ab91890e0a18f442889771e3e097401e858d0ace1c4438984e9131e048c0c380cb06b525de1d1881392ee1d8a233cba918f6105c64891cc874723e45e288f90ec60e8c23e87f48747119c1d18a7310263be447f80b70afa2764a0e863c88cf23e45e2876308ce11f44094467874629cc3b184670922507431580b713b118ae3da89d888cf0e8c3b184b511f216d43128a890c9219e4ab09043102631bc63a8c5d175231ec5ef957f070e2cec58088ff190a319c42f90310c5615242334a8f8ace113c3af4a8994e629ee24887628ed70d147fe4491ae8643121d1ca730ed6297424888ff151250741d18295150e29ec0204a8994e629743b5876308fa23fc248863d0c8217540808a89005e0e8c5438a7b2ecd2a2664085371f06071c3aa4a8787ca52fa541ca1d23c91dae47c876b178929ee01f876308fa32ac4ec81c5048e3ea23b5c76314e6297423e8a7b0ed65072233c92b0e3e3b0c9528b3b1602119c68a4a7b8c8233d407d8ee2852b0f9c080829494f3321c4854a7391f22f14539941d14ba1d8c23e876a94ef40f402e4a738ec6297423e85d514e63be453b95ff1cb615f253bca5d14e61b543b191710c1e11f477c81890da629dc1ef839b06e201041508971086929de52e876322e2183c3994a7394ba1d8c8b8860f11fe325c5258ba694db) (ReplayFast.packedGroup 6 0x197494e40a191fe005436780a1004e032400a86990d9e23fc06b811500b60284013818905f2242408b8bbf0f2630245f28bcd181e1c94221411798961e4c60140a181ae045402d88ff0d9e0a2c34c818d014231bc6288c3317ee319c6068c7b0cbe561c4958ab3156a2cd456b8947217e0e4408b40c9985a3b3c5ff40a1822a0f9400a80d70d9e23fc7ae86d50da61ecc4868321250603246de837106f2003c942863721fa211423a80a081930f9415482a10e6635040644217911a301c3cf8c56831b005447f8c2103133db460d41158d9e23fc00a81151232009a08ac8ff01ae1b3c34c8015022a49843a28c6f18a230cc6338c0d18f6105cac3865f1f4a47d20a7c88907ca040c6de837305424a142ca88e30b6614dc95a413b951a2e6a064c0210c364a7c0c58123019103fe47f806681eb2ef45c886e516e5035e47c966081a730b464a8c30819b325460d40cb921203164ef8c070f4a319204fcc4b182e300cac38c28810b305c8958c28802b1d8c06580150d7e262cac740158196005443d88f91eba021433d941d1f8e027c4c680c4813f0214a0e80cb002a21ec33d8fc7225e5b8404f97870e0a033400783c1100a48f475040cd8196005404f97870d49021600a809f010a032c43d80f51ff5027e3b180cb002a586c04f867b01ad027e4da87630196021400a92d1257600ec0698732810b005436986d5013e0212062c2df11c1027e47c8f5d0082032c4c687632c3621ec16c83e101fe239c33d92390baa134c2e8408599d2005406580c5010a00540658ce9013e0316a0e863520bd027e065876311f23d7400a961b10f625c407f93910196005443d87632c3623e47ae897101fe5e1c04f83bd019a11bc23e86d5031a0d4406288ff001e5b9c406813b1e5e0b5c0f284d7045d04ee39982b481ff3f1c01882d311c1035e7e3965a81a750949c89711001d033606588f91eba005447f91a1042e2f12062c0f90a9d027e06588b50029023621a80cd0861005606597870ec623e47ae8015011a031495d898d01ae11f4237847901a6100c120863d0c8e507416f8e0103125dfc04f843481af005406580c5131a4aec04688f90ec63d74bc38c9f01ae1924a0e82df075a380407f8223008221741f18435086205940a7832106722764323801d151e13942ba890d18de314462e8c7b0de63cd456a40ff875a0f7c14a92370869035e00a80cb018a26343b1808d193e240477c92bb11f23d7431e86411ee2035c1119775110203fc201813a81ff165429b973511d21394170801c81af1d8c64f80cb131a4aec1ef839b020227a4a35897f086a1f0400e888711924dfa062c8f9049a005404680c5283a19dc3b180d708de172cae388f9019611f42e280ff1102583c44488870c8e4ffcbbf8b4326320c841898bc481ff0234062941d0ec6035c2e588f901963d7407f858f0cce1b4447140ff802a0234062941d0cee1d8c06b846f0b96571c47c80cb1eba1d7c146803b11fe03fc0a7800f2632070cb02944906390a3623786cd0b96507433d818b0082491c33382d309ae238a06bc76301ae0232062c08d010b1d8cb8d8084811b005447c876301963d74bc3808d08fa11bc23c80c52576263406982410c7a191ca0e82df1c020104bbf818909b6003c21b946b086a512414194ef068a0b72120c98d2c1e3c7c2c78e0111be0b7c42c40d39372032a062c08501a602342e2867b048250fc3b1846f08fa005447c80cb1eba5e1c47f80c500360a3401e858f08ce5f0c274428d8ebe1b34233814f248d09063b1808d08f223e400a8f5d01a619eca0e85cb08e6090423380848483032cbc38901295e02943b888da81a700543b1808d08fa23e40658f5d0c7a3c7c2b388ff0b1e093430784e9003612b45e2408d802a23e43b180cb1eba5e1c1208489011a26341118881110e034ca0e82df00820f8c4ec828d05bb2f144868909177a58fc9e6428dabea410c30781790ba610dc21a805f06420d141bd834f175231ec37c91cc81a7032c06986408447032c4c687632ec25014a0e82df1c0201020c4c739008102360428189283a23e47ae89d90ec61224120801511f2032c7ae9787011a00f447f80c5051a006c0658189283a23e4bc38489018a0b741208f5d120212cc00681f3044608ba046c7630c1e032c020808d14ae4db2244c241002a1d8c0658705131a0f7c4bf88870922507414a804088e704041f390aa811b163c04644678316183c2e3428d8c1e0a32062c4ad01890906065801525761c120c4c01514f5031637c82b4802b23e43b180cb1eba1b4c36a8015008222241209127018a01ec233941d03120b4c333898d11c1062647c81890499119e23c94a1256a553407c803105a6122482a4189802a031403d88f901961d8c36986d5008222247ae971b283a0b4c333897111c1031612080cb0da61b5400a8041111223e47ae81890cf6507431b85cb05a6119c4c683e111c216cc21a843100ba0314825446791f209340c4867b1fce032c36986d50082507416982410b8a1d8c44486cf11f23d744b888e709ae088c94f4313a846242a15acba917be31745fb8c67242e2e2a0c4c0cb0da61b5400a80410ec6090423c94a101f200c41698189224e2224aa684d309b22802120c0150d9e1d8c120957500f6327c31b8a768483032c36986d5002a0104444876311f2)) (q (ReplayFast.packedGroup 6 0x1e645de4115867e0df2082c7b7281902de5e194c3177a1e645e240258e3e203ca718e76802b23e45e28115004a1afc1698115020a09ac01286bf002a28b45e1887b2ec2010200ac115020a09ac01286bf11fe0d3c05b8015178621ec4bf964706a25e541f482a511ce16643d94351906e369c470434f869e1c9a169c03f111e0c4c288888f004a1afc68c8deb0c8e5b8465941198f6e229208acbc505a6009435f8105022a23fc05b83511a06221c08c897e86a30b4c01286bf020a045447f97691931045647f8115020a0d441c8439d839634721c8c0250d7e01045d883e3112e05f4bb0890d064210dc46482df2f010d4616988ff004a1afc1fa80b7177e1d141fa890d0e66397c645875917790b4e08a810504d60b4c0208bc3004a1afc7ae8591110e237c473828119d61c5c31e864102465dea19acb77066a2d5a169c0250d7e0f9c0808a290ce2190208acbc5004a1afc169835111fe02dc1358bbf022a4aec5e14115993222244bf82a511ce166408a89fc86a32f1416980250d7e0f944bf88891a050d3e290802485a72f14082c8ff004a262c64c40a982f25d92012c8f90049016e4be9698804b2404012402798ea319c62e8c851575009600a8105004e041402d80a9004a0b4c44783138a225e3c40586f700120952169c0a905a60c4c1f180408627016c169802511fe0a549fe42dda2ca54c493c42d381fe041447f8bbf004a02dc48689090e66321c3ca875919162dda14ac98d2ca5041602d8025020a25e414a851119fe202a14ac10507ce0a52082c05b020a223c7f78cb50b6633b4ae04105820a009402d89c9052b02a40204105804a016c1ce95b512e65142013c8ff004d016e5e28bb711fe009408280b700b60a5405493fd05ba2f1c0698bc10b4624245df87250f2a2eec5b98baf05a641d45c842ffa4160bae0d081f285bb00545da42d385c20ce46a1928303e50416012805b052a23fc1ef8f0501520b4c5e18f5d131a25fc44382eb05ba04143a642dd87be005416e839b19620dc407d86a722010bae00a8f1f0c8e18f407d935485bb2434484870d064241ac5de82e11cbe2504b1f8ba285a723fc44f93fc857b03bc1b34295852a2f1215acc4b1cbe312214ac8ff1eba034c5d88df71722243439987591915016e00a88ff00b61fb414a80271c224fba14ac98707be0e844ab942915f636ea146c27704ad016e02d8bc48517073419f831684d723fc64b424d835202ea120c7a50f4e2de2111c14f18ea067662d879f1815053e0a7870f181902a647c80a8831b0e048ac4189877e4d6406493bd09c1053e3cc872e815302a44808bb681532f1447f8025015202dc07f966125762efc08ac7311212243439987930f2a0c84643811519162ecc09ec01b057904564868321031a2f9207fc8ff01a502a647f8015015200fc012877707ca340c7ae80d301fe04143a68f1f0a7e0672082c853108a03ec51440ff807e190431e80fb1e3e15f2069c909019b04145df40af9a3a072c01840a9802a176401288ff01520334057802701a61fb464e40d391fe176400a80af004e009405493ee815f009447f80a9019a02bc5f88c9b17ed02be1d080ae815322247ae80a8819b2f0c00a85d911fe033464b8026819b2f143fa802507ea03344b783fa819b0fec1f28777007e09ac05789510756253c1d48a1d2d1a500c3aa800f034245fc0e082ea8153260c05482a511c2219c1f640c9a6b25222057ca83150e2bea054c889130625fa012c6d50da60094020404590f63332012c8f9004a1ddc367801511fe009c02297a107c2224405493fc808b23fc02280150d321b3c0128777004e2ed45db8bb1175e2efc0578909121a1d6c1938188815f34c45598b35178e2ca45154045804a399c01288ff112201143c18c851fa620e44b88daa808b23fc00a80250eee1b3c4848026804b005407f8bc5008a0f8405786cf004a23fc0694025808a0f8401280af9c222224054c98d05b23d747d588e11c8a028621884372862100c143812d0785009647f8015008a0fd4145869913c212d405080c90152313c63692e318ee31944848c850f2a2e240668ab315aa44ac69886ed0dd6243424c813d015e26f45088aa3004a1612066c5a31a8e2cd48c78e7323ea017c1bd82ff294e324a054c0a9192a318a054c9090f1a1e9c6258c692c8a2e1495c8b39167a2aa455a8ad91ce644ac48686ed00be02a4047832102ca3e445b240c9808a23fc3f693ee814300540668c1e808b23e43678bb711fe1b3c00a80c9004e028406b8f5d0d3204540a782f9176a24344848321177e397c3ca818d03122eec5e38725008a2f6a0c6cbef16ee0b5c0e6823100361cca0c4cbbb178e110c5d7414f802a23fc36780c90e8a009a08ac8ff0d9e0054064802700b7035c02d87448193028425a86cf11fe035c7ae8015113e0a2c34c9261029e31bc6288c3317ee319c6108c7b0e4a197c2d1892b01922ea408a8c5d280e2ce459e8aa9156a2b648428d310dd642fc24c8cbc8193197c6338c331c522ce459e8ab52f6a2b640648d3082cf397c615414f81ae0f9405086cf11fe3d7436a8745029e045448689090642508c16b8733014a006c9e389ab04620aa40f284dd06e200b418a9012822f306c72f8c18822b1b5436982bf09f629ac26e40c9892e126417882ef194e26bc85f8167153a) (ReplayFast.packedGroup 6 0x556236800e811b02641a2801b01be37fc2e7876b00be0204039816502f202341d184230c9a140c0aa8589057200147ae85208b13108c04c876b02f2006c1a287c30a9e010215cc2b90a434a6427387a90a7226ac01842b98f9e1f543eb85ea82ab026400d834501be01cc1d1876b02f2108c3268503011a0594040805f0b9e37fc00784a3089e16240aa87d70c6d055604c876b00360d1406f80731bfe173c040808d0746108c0bc864d0a06003c251844f0b12059402f929902aa0ae40e480310b2a14842f54589800a3d7431e935b2531140ea2985f288470e8c04c93db0cce0e8c00d83450132037c04085cf1bfe108c0028f5d0d4a0b6c01885890a06579c27546a58cce026400d8dff068a037c04080051eba01cc2e7822f2416068400781c9093e525c01846678b9e006c3e184a709d21624018842d83920b6c9054423807e02643b58179068a006c33387d71f32108c21694431279199e04680990ed6059400d834501be01cc040805f1bfe18dc33387590bd5199e1a2801b05c2163c117920b09d2068424f800e8bd7030c64285ea8c6f1e0c3e787d5018617ae4848c21188630cca1081890d36434a1d1c01b0bd60e8c82d45eb81321dac0bc801b068a037c0398dff021a1934a29801b068a02643b581790c9a37fc2e785eb0c6d19360df947b008118de00d83450132037c2f8c073001d17ae086800d120623f47ae8155292e5cba086c6d9002a1b72046c5eb0132006c1a280df00e602042e780bd001e1dac0bc849f00820b5425084a3011a0f846cd810d1209023604c876b00360d1406f80730102173c05e800f02f2127c02082d50942128c1d8808d130e265448245eb80360d1404c80df00e602042e780bd001e0ec46ff85eb0fb200c22f5c46d09ce138c3ea8589116214ec4ad45cf868a01f42e3c17f1fb50eb69b78030813302641d1c7d71eb906260ab83ad0b79055e2d285a3184d030e6288c4f1dd6312205ec1bf0762535204cc09901860d1400d80bd007a02740bc82b92632055c006934e82af030c1a280bd02f23f6c03e809d0132006c15c803d2532057404780570312055427381a903920c54227803113d2164c29d853d02ae256c1d1852191f227321d1c4db27de148205ec0270132030c1a2801b010201cc03e80bd0746015c0c484e7094202921d1c00d037e4a0c6f88041014a12949a6418980ae11b4201803105b60e8a04cc0c3068a006c3e1854f01320104253818900e6240c05240998f860d1400d9493018602640ae8179001e3f6c251807d09d2139c29c84032f1200c22a7c1e905aa08ba206c4a7018f162427240c381861f0c20640c381860d1406383188a4331d46218c6718ba30cc62888952546481226dcc6918be397c63d431f931a3572063c31f002a006c1a284e1018e183c30c837b0762136c0d48f5d0a420b844c68e01278e372c1f18d9a8a433214484907b18ea30846218c7b18ba22544df91ea89b70d14061831a881b030c013431f80360d1406184e10c32136c206831f0762145a270c7cf0571136e17087d5081a482a214c3451bf510360e680c30c320d146fd85170faa009a1d6d35f0c9631121d1c93d041b00fc01d82d5045e366c2174189868a006c7ed84e909ce05fc29c80b7880652340184027868a006c18c80b7045e109c2128f991fb61814106890500360d1418c80b7045e109406c82d5281a37ecaad839b063606fc170840d084e3e6498c8fdb041a009c0208605014a002c0c4903b2405009e64286150c0a02640af8905001e00544bf949710ba122ca6f8c851e424d7c4848026841b0d1418c801b016e08bc2128fdb0c0a185406c9319084e3e6416a82e1063606fc1cd837b2ab637eca0688ff09c20834020809909b6003a106c4a70b1203243c084e510ba222c2b8845327fe567ca6290610e164d7c20a40b7868a0c6c0df83190736556c6fd940d0036083405b8fb11fb618541d188ff03d21dec3bf9497001e13741f98041086e16244d284e50a8241521d1c345063606fc1d1803b03e502de1a2831b041a06fc18c955b003606140bc840f08523e641d680df0c0a02dc0f9803f0562241400a86d912fd145e9f7864c816f0d14aad831b041a0c64214940d1f321dec7d580b6875b006c06383ad03d21dfc020858909d10eb60f9803f05623eac3d485f10966002c05243a3868a006c7d880d91fb617ac30a890503e6005401f86d925760e8a0c4c34509ba0c641d6839b1bf6503400d82e105aa109c21280411f324c6406c8fdb0b1232142f5861509ca0624229854127da567a270c34500361f0ca4984e1001e128ca4b955a89c323ec1a287c3281a318400d84dd1bf60c64aad8c7f06f60e6c81084e103d201042c484a709d2139430a860f0c0a114c62a8c25299e197c4e144e198fe31f43e194a3045e31e415b82d5103e1e647b0804110ba507a26ec09902f23e4226dc4a3292d0e5e57192c9035e224c59a871f1e223924ae182fd072e2af44eb85b1142513663da874c895b15942b8871889130cf482944738f96119e3068ee88887020c1a186112836038a20bc2e305420a941b843fb876226544ab43ed9326255c4aa86871c2d0fa618c928701064f821f2d0391bce5a4a1e0cbaf264e2e421deced70eaa073c0e393ed0a6a00c21c8c9030c450d3e1358bc285a708f43fb426b9212))) (q (q (ReplayFast.packedGroup 6 0xf44c885091dc2200a3ecc10711460fc41b947ad874e1eb23e0c0830ba11eb6a1992908f5334fc53791c88f372b545698ab91a7e47223bfc3a712ae256469c8d6b109e04a44be81c7088d1df634e85228ef720741ca8fa08a5714ac2dd4777802613023bac85f05251dc641c919e84cf099c0aa47638b321f54274475f85c21f547b2426799ba099a3adc2ed28791ce690886ad21b51cbe2d589330d5a3b52393c65525b11c8e3e888fb0c851c3e30987d119811c3674489a123160cf4493470b8f6a1e02383c49525422b0a321c61100363e641a58643007a00ec94c88dd278e0bae17582308e0b04d434a45398a7214fc38b46f98d023dfa37bcc250cbe31fa372cc11172e2f942da8b5906d630042d2864b0d3a4d4a36ec93324ca258a36cc08324b51b561d8884323951b4e47e8e89030a3e14249803d0fc11b465a3896c830f4a6401e905b0e221c6409781868d9f268430980ea8d9b16cc09a87550a7e1134ad480308d4f24b435346bf8d461a6c353cbc90d4b00545dc4697a1ce2d2a333cbbf1792218c34e893312c5193649488630f1e173c35188f11da918de38392b28be7057c07045eb806214d42e645cfa57e374a1adc60906b516a65a98b91176a01a48f4858986d62ee21bfc37b082908de1bf82368a432ca45e3436d9322497c1d389571b5a25f4094836c8a2f1a8c6d18d371a61140e8a4801502ad13865d89295178d13761bb837102b24772267c3c706e2136a0abc4cf02ae304a26dc4d5175d133e0ab8f6689972d746148e9117d111b65fc865517cd10b65f3816d16b510a61c0894881e303c4a744423a7d231fc94b8962883b4cb4b2c91cc883750bc1b9437d86fa2eea1d1cf53175d0df65c88b531762466c5d742d18c92499a15cc931126630fa15ac6110b51099e4ac88411e7d05a6328816883ef349c457872304ce07dc0dc4289a84230820ebd35f188a314c3258c2282cf264c0aac95712aa0ea479f414b9cfa2d047a9411782be0432001c9bd1502168c89585df1e32000c24e40c98792052a05bc01b068a153c064860f0c0a185405b40c9af16010205bc0b700360d142a7804102f2032416d920b050610e2064c027022e006c1a2854f02aa01041ee825502b205841f180b71f3202343bf877b01921394405864708a641848dd4155845e08b416d81d6822f23fc1e491c50036031c04683450a9e009c1f9817902ba05840ac80d900be003c0388031018611ec272848b08f613642be8ed70a8618fc8308117168a40cc5e44117a0c2351c59a95a5177640cc0c48b471826305455a921a816f023400d83450a9e009c20d841d045e482c020978b02ba0f8c30c86150c1e03644d280b703ae030c04c8eff018f128c23884e4818700c46b58f5a816f00ac0e5808b27ee1dfc272408d80360d142a7802705c2528c90581e7008205e404680b700560a1413b828303960a2421c978b02ba0f741f189991346183c30280d900be022c9fb80c30efa132c3d040c38d2e13942ba88c5078e20149eb8bc9208641844b38b47168a2d2c5548b3515b2030c611818918a5030e9af96e2816f006c01382e1068a528c90581e7011a05e401881d701323bfc251847109ca02dc054843902ba04c406c40b791a2136204cc34500e21372046c02d005e16540eb847b10a60b442724027868a006c04c8589016e1f0c2a79493018600c401382e12946482c046804102f2036403982b909463bfa046c595081a220c2a088e2804f02dc3e1808d00e6009a046c589018600c405b834500361f0ca498155011a128c007408d816e0d1400d87c32926003c046801b016e1f0c30786151a96032452940c3816e1f0c21640b7811a18647ae80b6817b142440140b7816e0ec42c4808d0c0a183c30c83450036031c16d82d5006210a403980cf017a003c0618905130e0f8c21940c7816e0d146fd920b037e0d1400d822f016e0ec404680cf041a07ca05bc08d0c3202dc02f85ce818711b4020849f018d02de1a2837d0132006c1a280b702ca0364039808d0c32045c24580c30a2e16241a282e10faa4f1c15c920b001a3bfa061c0b702ca0234302860f0c2a186400a80c305c21f540b340c3990a537c6428909018631d46108c4318ba207c0c48da91f0d045e05b8165011a183c30c86050c2a045c00a83a302ce0b8464280c309b624247d78c2118860ad461943a38f061f5406189091842310c6199421056b1a6c410416788460bfa08bc6050c1e185430c8116816f0234302860f0c2a18641a2801b016e122c26784cb09c20e8c1708117131a3cbc17f4117822e30cc0b38c2c822f045c6108c7b18a2533432f8820822f045c48482b50b46140c5598d470b7a5a7432f878718bd140e08f8d311cbe1a8c63540b7822a02342c48521016e00fc28145cf9eba009a2c4c099068a01f40bf8f908a430d141be803b011a140e302860f0c2a18647ae82ff05c20e8e2f58c85002a58ba17fc34500360bfc11740b7811a18641a2801b074601cc02080b705aa3d7411792a927fa1654471854109c90e8e046861907463d7402084238132006c1a280d905aa083418a920a85730d1400d89ab057200c21d1c01b068a193404686050c1e185430c80cf09c202dc1d185eb0faa0ae21d1c6150c0a0434307861900363d7415c80c9001e11b431e853b09c90ae600d859509ca) (ReplayFast.packedGroup 6 0x126e6258c3d174631ac632869d1266259c5a38b4b15522b646ca8e8d09362d92491c69d1d59248633d80668847182446285d122d258020c4c42318d1027e55a8aa902ae027c0c4964e92334f546d491e891bb094c1bb48db8c9e2afc7c348d787c60f8402048c988fa2aaa462c1fd28c122d60a88712915f1d3c3a681cf1ae5225604187738d0a174229ec28503a512ae601869d18210aae9f582ab2d09087e10f843889532ee43258bba833b0ce444b85410a6e14f42a19575033a0ec418b8e97037e003c5298451003e12a425587730a9e010444a88fb11ad22564cd817d276a10ca268c86118e9067644b85410a8655d46a58339112a079c0df81a7045221443fe88fb0b9a06743e1822d09a21e02114c7bd05c208a244ac8af112e15046a585370672003c529889501020c5400f88fb033a1ef489f48af912e150429b833906320c5c03d81bf001e11443b988fb112e15046a583391d2e14dc52985430b9a0c6403d8317037e1144255801f0a9e12a402088af033b2f140a7c909029e0672457c8fb2dba188a44bc33920a6100cb95489586720c64aad85b30a821752449c879106a238c2988802912320d42cb88de911f5c54630488d81061752440c03b04aa50c41ee843485d71f4c308801f05d608ba433cc210caa310a42fc88511060102420c7170e2a1664310481393363554219470b8a22222c7f284a72f1e202c76b883b0e163714b1680fb078e3784323480782ae257c8308bbd20ca3ca481c8b47141e1c7484047f784ea0b923b1c61500361d8a0f6c1a103d91fd69038d3724211fb6a0e971a8fd35074845429f92c60a7c4b347e3868a35ea3e0c7cf1b651eb65d9806717722f245df872f210d1dbe0aa8d6b0d120eac4ac47298d5a1fa237fcbc924962eda37ecbc91762138426d928d07451ae619e89a1124d19b69f89521010258840fe45d79072167e4aa874d0a7e36aa224cbc3177a1e145df444182e22ec21f4c9590d123f1210acbeb232e2dfa084c449141d01ce47c8757008601cc1f4803d042a04221f4c75700e6020c1f4802f1da6167c22083172c3a0a1400e895712264a62220c75700e6020c1f4802f0b3e49dc48d929882131d5c039808307d201ec76980430212003ca21801d03860c5c19e85d70cf2172c8308441122e255a220c757101a21045de8bc90dfe3da422045d78eae25644ad9063124220344209061177a2f2437f8f8f08831d5c3b395c916922c4c5e1878511590fa67a080310fda256a084c75700e6020c769846f093e17347a08109062e5874142801d12ae244c273410988de010c19e927709ce407c3c189210aea255c7e2880d17864d1c5e48eb7074501ce769804306320c7471c85d10ba649dc7a0868d08de50540e18921001e19b402dc03d0212409a021c3a70f5a264c4ca89811322016c004800b00861d5c1f486b900e601ec47e8319246249dc4908923005e174c37e848301fa19b40eac03f07e101ce1f486b9078e1eb42bc8981132a264c03985d700be0752043c96b010e259a0eac8fd03aa11021f4c0430eae15e402d800b00121eb44c88981132a264c03983a71dda0fa400e88fd0ede228c1b98729230620e4489891507e21d3401e866d1c311dbe3d683a700b601649704729874e0ddc223802b0e51010e47e80428e5300bc13d86911b7d175e2bc805b00121eb44c983a7246200bc015869114c5010e0219088888330dc613893318524184609864b099635f456940438f5a26542eb83e9008643021f4c05b0f5a0e9c03d8ea10632073c4918f410ba1010e1d380730f5a264c4c0805b0af24184863804313220d5c1f483192a760dcc1e384408baf1eb44c989810af2016c4c8899500e60e9c86a86b9078e175c5e4457980b6002c004836b0fc233d495a95750af2449a35cc05b00120e9c6bc80590ede48c22ebd06100860d5c2eb84419776055c2208bb88baf002c004807b1d420c649188341124600bc14282770d72174426e80e501fa19241f8803f0a2a201c3948bc1178624c49988b45169a2ae44e285d716fe16ac31845d79fe2452c5b144419266481c5a38b4516962ad455c8ad90bbe2ed4927864b26f242fc318862d0dda152c076844102da282c5b48a7f2366127202dc7ad1302264c03983a700b60fa418c805f2a760dcc1e3836b11fa2edc0eacbbb17922ed45dc864b03aa481a1f4c9170f59021e49988631881016e02d8dbf0f5a0e9c0438d6b109a020c1f491ef12460aa63a585d6810f021c02d8dbf0fc60aa43d68dbf13221f0442a87ed8a8217323e0c7c1196d0aa63d68991132a299403983a71246247c306831707d2007c0d19209107e095c154822e8fc71eb402d8dbf074e4a441bb8159122e0c641f492530a821f6e48a94e08d4317342e885411901021e02d8dbf0f5a0e9c017891707d1016e3d68073074e25343f0923500b63d0413b86a080b7016c0d18277010e04cc9704087810e00c418c92310a7e24843a647ad874e25643ed87ad0fc319e41b547db874e255c4ac85430efe00243ec8fc5006222a402c94148fb300ac91947ad874e255c4ac85430efe48d413d8f410062016c09981a3246101ce1d383431d2e0c5c18c836b00fa01cc3d6827700621f644ab854312b11f661d38343063201f474b836b00e61eb418b81a304ee26544c087d90076095c65b800f0062)) (q (ReplayFast.packedGroup 6 0x4bc09485b30c92114c2028e1509a6163c26b800b001a249c3ec934303c6033c04388071721078e21a82ab06ee57d449c95fd1769033e792834d01b6023c052815d215657d426d8939021228e44f38b4714e2290c4b6950510da143202dc2a3132225544ab837b026a23e447d88fd00b634ac29f80311aaa50bc13c828304fe57d426d88e911c23fa442e80cf293a17143419061248a09b4493970510120c849a184d7127225b41158b47148e167a067c53f07de00442cc869080b723ec47c899112aa255c09a81e3005e342410986870cfa1a2c29d88df054e107c1fd804310e60d044938bc900b611540c7803d019e2274b1c831a80b723e447e88fb008626444aa867d20ca1a1c83083fb09b621744b68b47176e2ad4554834100862554345867d02ae1a1c8308d0912ae04d432485e10bbe023c245908d00b6017c7398bb480b70a9c18d9639037e087444e800f01b2016a20fc99111fa055c47c90610c920a8c2a98f9b083e0b842128927179241948408bbd2bea23f438e8a391aa629c45da85bd00be2edc47e8d310bc2122c047861d155a49ba30ec8b70c39154e09a8873010e0eea0f1c8fd11f623e44c8895512ae04d41bd82a30062385c6aa942f04f20a0c13f84db2bea23a44708fe910ba154c34186730b32055c9a1906504da23340848b4712da078c514871d157a2bbc5d98e4f176d28a661686ad1879078e0f18c3a821357d452381090a19233605c88cc84db09b40f9889d001a3b6a2a9c99111c2217447c84db11fa0a8cb8285530d224184306892706424d0c832896d168e2d3452389c514521c8c1be4a29abea167e5c88bbd163a2dca2a9c8fb1322527400242a390861f144c8859e84db0ac415188e0847b52145c840398aa608f451b8a9700721ac41364a21a81600b409793a6943b06144d18438857f1f1c15f4a0185b20f8421b442791c6109c46f49fda9fe0b921d9c3b31e7d278642e8a3093bf061492b945487670ecc9db49dd867e54924e5c99b12b920964c9925d07d216cc1f646978d2e148a215c42b26611dc64c988248d9b1dc436649c980fa42524e1c00d2ce126e634e8da0930f49ac31649838f9625bc22283b912a1253e0e681191ad6253ca92498193260fb44bb83b91ad525e647c8c788eff0ec46d688cf13960c621dec77f1072497469c8d2b026a0ef24bbc95712b2213c79f497180ee003a4b7c84f2131131e26394b88ccf1b243334951868633524a4c83121c525062198439054a0b92411c34106311b3641c8d3912aa04d401882830d9a28d23b8c83f12aa342429f87708f372d044b146678d9601022a8c56d02be010229bc74d0e9e58e456f849ba48a15ac402445ba3b6464a222c7cb01850bf655f894283ab00f40ea42fb9366116c667415990662f1c43d8bc910f621e44198fc710621fec43f887d00820bec0ac87fd09360bf40a988bd117221741e383dd087214dcafa8baf088a20342a8932717411546190880d1abe15441a396368aa320342a8880d264e2dc22a8cb91070e2b3a29bc92910ba20341e3901702a605840ac8649026e554489b808303ad126e0a98159117a22e442e83c718ae0bf41ee84390642111424d8d5d067a2e148208c6689372f64406967e888b2ccc69f900a85fb0ddc1f542fb90ba20342d9955127d20dec1e382fb128a2f1a17dcb331a7e25945e4423b900a202c29b851483ef177c34d8bb8837350bc4c8868b24bd037e30883430102037a0cdc71d08ba119457885a512663d5c4318ac3141e258c0cd8b4515722bf4090862d00a615444db8a33152613f44078f8b1a2e08ec130414783361e1438e86530cae07dc4eb909d14421cfc0dc82fd028d07de3c281b7104607da0a3c19b03720bec7cf81e0810f23f41b5868f028e25444c08087008619248308157088a53943338be7182e305424d8b5a8ccf41844a48bba893705b43cd86ec888b0dac3478043172223ec333836b0d1e051c4a889811322021c3248bb517761114830849b176625045df47d786ee0dc40ac83f0888b0d2c3eb801b0c32111401e803f07e24a7cbd78372888b111494c449b8fca41846138c29186e2ffc49b96a31b3e126a4b5c8632495199e5da836b0d1e051c4c0815720c22644043864906ae2eec5e18bb117722edc5e4894d11f6199a4a6c933154e2d1c5a28b4b15522ad455c8ad91cf2434421d81210c5a494485f86eb01da18ce2a48a94828f2eec5da836b0c921a3c0218087028e18cc4a4c94d176118ce5da836b0c921a3c0a3894911fa055c3e98f9911f623e48408bc928ee2edcb2885d7156a2d1c319494d97722e445a985a526a5252647e8bbb176a051c043836b0d1e010c324894d11f625224a6cf9916a62ec45c890d7176d25265df8bb5028e19245d98bb712833b7c5e1449b9d1a30c20a3c8f906d64412043c36b17722eec1b5868f132a3e6c2a183a11b320f7c8828bb5028e0dac324868f0086265447d8f9b0a860e846cc83c707be0d1c348812f08720b8424d8941168e021c5e44941814e16941b4493d95b23a320a3cb53176a0dac324868f0086265447d8f9b0a860e846cc83c707be0d1c348812f08720b8424d8f9911fa418449e8b471282253455b8af312923a0c4b58147225231e24b5c93312da45f469c95c8929b48744a4c087182125060438c36927b1694495cab51b6d) (ReplayFast.packedGroup 6 0xc945bb426d972a0cbc5b8422b81e60de20dcd0c316e904ee24a8e271c59016e3568bb8802f016c4c8944b002e2ed202dc01700b606e45da405b80b61ee45df8017176a0b8c20282a700b61f4c5b98bb9175e2e4449d875b1ad22ec200bc40500b61f443e982a3069a005c2da826c802f04ec00b805b0fa21f4c010899111fa06141a484930c2e3e141d9815f13bd04ee47c805b0f72005c3e882a3132208ac47e83490276255432482ac84570b8c1a685b5080a016c3e887d304550d3602d80171322105a160d0790c5904ee42488cf1aaa3fda035cf1b0871005e47c82a700b61f440358be51802304400b8b590276300c255864b02da1b94376804315a62f3469f877c8277016c3e987d100d60a9c6008c1112661ee415184050275005e02d87d1054e01ac6008c1112661ee420287d30546005c09dd263132e0d3200bc0a700b61f44153806b1802304449987b9180e0a8c602871d17ca1f4c5bc84050f06227c60184ab0c9604ec1ab836d172e23f40da8bff1e2a3774553845d08ca005c2c2937915ae2b545548ab521a2428200bc323153e2a8c66789d10582005c1058a271a8e364c868941082772f946018c07180a1c745bc8bcd0a4623f45a38b4b17fe2ad45788a0f15b21a5c0ef82f505e61cb2035c405054e016c3dc813b00860fbc61e8c4700d6419447e8997184e33c461c43ef82760b8c0218405054e016c3e887b90f06264447e8bb1132e41845e483ef189630a438e84951d061ca4324925d18990fbe2da864b1e562a9469f8ab10efa5db209dc405054e016c3dc87d3054604ec5dc88fd20c2498c1fd90650d5a0fba20bc33d07621dfc4ab4405854e10148434413976e10162d58bb885c70a8c5de413b91fa0a8c5de8bb700b61ee45df813b0372016c15387d317622e445b98baf177216ac49d875a82772ed402d87d117660a8c5de89910276497c324805b0fa20a9c0ab87b908c652645528ab11b6d04ee153815700b61ee43e887d305462644afa8bbd02762f3c5e88bcd080a2f6209dc15705c604ec600893b06990b8e60a893b05c504ee0ab8bbd2bea2efc38e840502762fa2202c71d092a3a0c742864925ee078a1fdcbad18c22f8c5fd8b8f18d6427c3ad43ef98562f445cd8be916fa1d6c616434d980a2e5c5e68b7917ca1d6c60342e398322f3c5bd8c1b17321d6c5f342a780b61ee44c8949d00cd09b65de822b97222dcc5da8b530f462eca0dcc99103723892067c03d00762272035cbeb079a2f4a02dc0cf00b636b44c8806b12b204b478d83b52882497c419880d054623e447d88fd1272136c115949d0ba2183430485d5095e2f24229874304d908aeafa88fb1e4a23e426d893911fa00445db8157141e23dc4f28b47149a33cc2868bc904da179c2578bb3177a1cf488b96ca819f016c419899100d6497c47c8939288257d4151884b12b23c6c15388fb1e4a23f40088157141e2d1c6d683b509b6033c3b8822a819f016c419899100d6497c47c8939288257d4151884b12b23c6c15388fb1e4a23f4008815711ee29346d683b506f6033a153c8fb0ba218342ea891d0c22007c926800d104d033eafa8bb5172211045a9408786fa2f22035c8f9019e016c6d6813310963d0457d82a31066386c2d988fd00d60b8404384db03c6055c15188fb10463c941f7422b84da2f22035c2a300b620cc4258e1b15f623f47a08157019e235445e8dad026604bc09485b30c922124406899111f601ac18c9277067a2474171803f25320fea035cf2520c2055c324834d00d6078c1158abd13ca28e499d84af26962acc6798d530bb61cf422c964e80d73c9436b906102ae1924855841711460ddc20983dd04ae249c0208009001a029428d861d0ae6186424582a705723a14035434dabea105c451837306ee0f1c20983dd0466095c49380092102029430e8619054e10145e0406b9736304c5ae915500d50bde1f18434855b2efca3b8bba854f2eb45c78c6118d62b9c17b41e3a89a2f6c49d8c3e819f016c6d6813310963d0457d82a30b661924424880d11f623f40ab80cf03c61f644a8831910460fec006801d123a121c71041e39322033c473805b10963d0457d88fd054620cc70d88f911f636b4099812f025216cc3248849101a078c15388fd02ae23ec79288f9069a227415982ad114610d4267893907df57d420f8bc883c7055c83082a31e4a264404381e3127257d451c8a711b6d033e02d884b1e822bec47e8157054620cc47d8dad0c9221244068991019e0fbc1fd434d91fa055c47d8f2511f20d3421c81d5215624e4afa842517910d3647d88fd02ae23e48308f2526860d341a481d5215624e4afa842589b6107e848826c869b23e49a1832111fa0d342358435078e55541bb823321021016498886d12da54d416243fb976a2ef45df8b0b17650fbe02d884b1e822bec47e8157054620cc70d88f911f63c946d68133025216cc324880d1322163c0f182a70fb2254418c800d003a247425984e6854f23f40ab88f920c223ec115837306ee0f1c1198bc9057223ec79288f904da2d1c5a28ae515fa2ef484082a71d362dca153cba527921fca136c8f911fa41844b68bc110da4202115cf25127257d45078a39168e354cbd18aad09b6432a0f1c649010e3e6449c88232bea28e46a997a2819f23f40ab8e1b11f2418447d8f250266))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cd458993270e024adc5cb41eb92c623f4121410399d6116a02ec05d107a33ac76b96810d76040c320851301f303e400741278a4e40845f0405d8012005402e89048207002402e883d19d6021400a8ed7107620e441896810d7659948ed87ff0c8201046408127024617f44d381eb03da093c0e38102849f069cac182af1fa20d4a0f6c1c12c6907ae2fe89a71d321804389859d02060d147ed419396562dd202ec8310012021402e81930a221ffc0f6804103d600540d381c70382040a0f6c193107a476a0c9c05d107a33ac042819303da5b3435e831283db222ca3c80408327093c242405d907a33ac0428ed700ba4f74044800f01f201e46ab85f514ed022628984770fd10176004883d19d63b5c02e800f25a2144ca838645024e048c042883d0a2612149f58bc50542323c486405d907a33acb328ed701f2190400480150c8a1fec34c88391062021441d880d00ba1e0c92c87470112242c63d956718fa2f7ca34938b17ed02264188015010a0c842e0906b2acd017607c8ceb0c821b0402080150d761a64044807700ba028c0c08e990eb204dc26d837b032606c6646890c832731ec3d78c7c811302243c081e9020741b4ab3408989162f1c5db8bb51a622acc59a83c0801320f467580890012108c1b540899dae040c04488fb00ce020c1ad4103907a20ec640835b06d5022641e8ceb1dae190434c88fb00ce4f741ad8ed70256017c41e8ceb2cca021441d88391062203404491a50c12167438d89a12686040c5d58b9527162e4a081d2a71e520ae420e8bc6810b20f476b80fb032602141b5941d03624f741ad842300f2489c46e4085802a2f2408180850d821af476b80fb107a33ac02086451076228ca18819310721a641318bab18f60526648890c810b2f140d881ed1072040c04280150d3220345e4892912ce2d1459a85211e19021676b80fb078e362c418819302061a6441c801503da06c45da880d06f22ccc59e8d3f15b202145d38bad173e24a432f89090292258a1bccfa112961bdc5dd408590623b5c081883903da06c45da810b101a4ff434c82c31f422ce45998b3d156a34fc56c8084858700545e440859ba224a44b1829f010a313c9718df70dda3e5c09fc13f142102167498869010a197c4848149914e1baa042c7571ba2240c61480850292000a131c80d0ffe0de41bb83c711c906c60818ed701f620f40d841ed90722f1a0d8d41d0c8a418c3ff837906ee52dc0b082c30bd20432081ced701f6040c46e81350c81040e76b80fb1ab220f441c95390206003c2d9813304c5064e76b80fb107a06c43ff8647107a06c43fe8ed701f620ec94288a3002a3f3c0208d6d0882064c2b68d21245a25f40f6833d0e8e1e0448241b183625b02220c01523fa20ec0ea95d4820754e428886470252040c0188501001d10fe2d18d7e884b183c7744421830a1854389436591ea16f218dc3b11b02255c09991511ad60a1465b85431c364b4c348430b861616fc21d916c854b0a94a2e42b582d648bc366415180fe19ec2e840df91fa0d240c284930be61b4a052c0810686008422180a511fa0d9423f8e971bda0c6a052c0df068618447588151056a17ec052441f8c9e248a1d4c41f07523374857441f92b21a347e2441787720c62208c61100ea19e471c807f23090f5e351865f24022a946a38aa91a7e2b5459c8967053e27544a38a1707ad1016a0e85cd0ba2528423c8c8087df0204886432f865e1f4c1b58609133a249c1b5834b06820d321b6c7d3068e488c4cf82e10c1a0bac01f855a869b0d6c959866f2e950cbe03a801511f6273215ccb5317220c945d8424397761afc5db418b887210c40a9923680eb01d41b540c1a3b257ca05fc13105060c541dd407580ea3c8c05f943f122a38e205fc0750fb63c8a03acbc1065e15e406088fd0c2238e403a80bf002e062c62d871f002a31e42bc8ba7065e264c33c816b1862542c47d96a318ca57245a38b4515ca2bc457e8e4f18162914a17895b101a3a6c3f88b8909da342c31e418b8cf2062c30885cd1c7201fc1f7418b8af20cbc060c9150cf25d3a05fc32f122a4d0c19789930cf207642bc801702d6173471c8453294203ec080918b03160fbc47d80bf018223f47c490e10c7a1a64b518b4715ca2bc4a8c880f004a4d8c37140c184862ef205fce390af219e42e694a1231602fc060832f132604040ec80fb031623f494f416b91da0ae400a8ca11272005c021836b0fc216d40ec832f13262eec1b6834d0bf2184448f860d11f605ac4988c791c0e31aca7d8c110d323ad431e8cf5218a203420890e111325a320b5cc6d18e630bc6318c091cf65724351878f235e05aa1a6c2b9002a328449c87e103b20db4021832f13262eec1b580170b9a38e422994a100be03ec08181012316062c1f7834d11fa23ec9a1893118da31646178c630e0e30240528f88869b0d3447788eb080a31b462c8b87036a1e7439f8323223910161a688ef12622e3c63c8c610646203c0da879d223a44c21f7c47f1ad6532a1b6cbf312622fea1a6cba512622eb2197c7e106d613244ac8611285e10fc26142b991f20ae46398937188d0b8e4c9876e855f0abc0f842ad8dc2430ca8e9401179a26e45e94273abea4e94861936504e50a9ea5484210e0a51d2151c4ff17f109b61368b570cd22d42136c26d0652) (ReplayFast.packedGroup 6 0x20c407883130f5a2f0a078c839178e23e441c88310bca01dc00293e9101a2f240788967168a2d2459a8b1317763e1c6208c3d05763002078c005220901de0ff88f91072001402e883d1dae20ec41883c705520d4c03b80f1040650c47bd89fd21fe1204ad1844b1792048c0968917085d048e2d081d727d220340b2812302ea1efc12887fd008215cc34c82731e1a31dc6348c0f1b42314a139cb3d15b21bb45dd40f180ee03c41a982a9078e07fc47c805d1dae20e4418880d1342060c0968bc72b5a0aba096c83d107620c4a188f7b086a43fc17291c10542568c405407781e20d4c15483c703fe23e402e8005107a3b5c41d88391062203403b943113fa3daca8a4077878e0de4096820303062504a8a892505ca00fc2ce8a210e361a6432493e9178e0abcb378de700ed080e9f482ac825b0de49f4837b0e0a04b410184370642249415381d704e62f1a153c2a70e36158c38a42038bca0adc172803f00761674101871b226617fc36f4203aa3a3814a009135178d03c641883530bca008415483c703fe23e402e8005107a3b5c41d8839101a2f0c0bf834901e20dbc1bc80a108660adc1bd81310406547470291352b410de69f489a1055b075c8618e05055a2f521b7c3492862244c4a040f183fe0d2476b817f06a6008415483c71072001447c93e900ba20f441d88311d1223f434781d720c2055c1b7943101e210bc7ca82e505421efa1b7cbb52a3a568496c966e86a71f2c1e381ff00ba20c46708ed7107650c47bd837321fe03dcabe42a988e620c441d8ed703fe0c4c47c800510722034154431393421a143048183237d0aa62f293e9055231dc63f8c69188a4a5c607831318a50aa69f482a917910c4e34e879b1cc10aa62f28bc317760a961528c071802218c20f42a5854a193c61e864d22c50a962c089430b722cf44b0893c83ff20c447c883900ba00144068bc3178e2e449f48bc9177e2ec443181ff16e507de00684b282ef2e749968bd282971a1421140f1826e52bc06c405d91f2017203bcf211285017603b805d0aee20ec0028ed7107220c440688fd01e2052c5e48bb902ee07b63568bb682ef2f0c5df886327d259bc5a28b49166a2c4c5d8829302ed06269f48bc317922efc4318965168a2d2459a8b1302ee1e44149870917d64f545f34177971a2dec9ea8b7e8297020c3428609055250ea078c0771076017441c9285029623f45e3800527d220f476b880d01e20dcc1b88129190203dc3ff86d92876003c0eb81570e96250c5db845116722eec2458ab503ed03c602e8077107620e4942814b11fa2f1c418800527d23b5c40683c703aa07b412887ff06de0fc40ae815301e2003c0bb943b010606220bbc839178e0014830883127d23b5c406874b0e8e114424584b108ce1a3c0eb8177026e2edc612805f104107b61e3883b00ba20e494288fd178e20c400293e91dae20341bb81290db206260bb8bc88297094c0e38f7b25fa1f5a04fd06129f22f2203bc05d0aee20ec14d9285107200149f4883d1dae20c44068489067a3d8cb92933d06321d2c0f5805f00ee32044d0800f06ee0dcc0eb87ff055623f42289061093e027c59c8b471286062203cd3e9067a136c5e48bc700f202645da865518822dfc3c88c4116fe2f4c5f5886302950266a568c1a80f358f480b405d907200149f48ed71062203447e805d0c9216cc0998319067a136c5e48bc3178e026480b8863145101760028ed7107620e4418880d00ba1704940874b111a5c942bb88fd00f2100c0f589a1178e2f240eb906102ae4fa4b3792d9176907ae21c82a5086505deab481d71bd101e647e93e917922f1c04c869920c205dc2ba8079178505de38b89150e250266b378b45166a2ebc96b8bb080bb15dc47e8839000a3b5c418880d06860cf493b891d1236245c5e4805d112a2f0c5e380790aea061c388871b138641140bb86de80f301e45ec8a2927162fc203cc86307462d145a48b3516262ed445693d50f222dfa02ec83910622f2426d800527d220345e38bc32ad22d1459a8bb717762efc32693091766119c5da40059dae017403c809903d600144908ef901061d2c8f885d083d723ec04c4193832659da0cfc3c70865064e96b819f17cd02665e28079106224341908bc312121e0c3d3940d16e501e60f68099107a50744188ed700f201fc98e8bc5010b2ecc7498bc280f30054042883100ba01e4a8e9567218659ec828819280f320f404c941d03d60174042883b1072496403c81c103ce240c3a981a708fa1ffc311954c80f320f40428099011250740f5805d1dae003c03c85d50ba211f41c842af97c630945b78b8f175a0ca4034932c83db23ec0f54099813207ac093c8fb178902665c88839178e02145d78a4b03d6005441c805d218607b441d883d24b2203404281272dd62cf456c8b331a7e3b5c4868909064e1e945d88bc917762ca48da8f971f720c9c19080a702162ecc385801b1422153c4fa80410486026404e975c83db20c45e141eb9062326400a8839106201740428127101a07ac63b8c7918ea2f745d39327166623f469f950b2cdd07ae0f58067178907ae41c883100ba021441e880d283a2f1447e9081002a2f248d28015024e093c0f581ec849f218c6299513186a303c4e392a11dcd07b65f18bcd17aa19345e841eb90c646940f58b451692)) (q (ReplayFast.packedGroup 6 0x488c5b988fb177e1e2c00e908711f62efc43681af27062bd42298a7125664bbc5dc404f91f6267c5df804f0f121e2c5d98b730c1a03aa027cbbf17761c7c0278b7324460db447e860d11f221745db8bb30b9e2f22027cbbf1776013c47c82911791013e5dd8bbf009e06b45d9404f91f218348e78bc9067a2e441488ae32b1100e65de8bc10e3e02945a9816b209a2ec41a5804f16e600e45dd816d11f62efc1658bb311f218345e4829115c62cd439d894308a651f2165cbbb035a0a445e4801517720e8c8434291968a23f43ee8bb6835b2eec38f8ae3166a06b439d8a5f12863e1c5db824308ae19945dc81b3002a16bc5e4886d1de900e65b9801d00722ec20d6cae3166a1cec4a1845305a100e647d8bbf0e3e23f447c8bb7179221b49c9939b035e2bbc5798ae315fa2d24964873b0fe20b147be9213035a0a5c01c41af90da3994751848b0e1e2eca027c04f06420d2c5d880a516a62f045de889f0b6a05ac82681f506822e440d78bbb11f60cbc9a188fd177e2ee447c886d072e2d1437f41af871e1c7c0b69527195a2ce459d8b3f15ca291c35b8b01138a1ceca0b81af20060b2c2048a3b147a0a4451789af05f610f471f82d2809f0d2c5d88bbd178205ac826804f0fa623ec5df8379177623e447e8bc9176e1f745a28b3525f632b45c84379933a1824493404f96e623ec0b58bc1009e2ec41bc8b91210e2efc5d98bc1092a23e45e492fb12e9013e5d887d111f2183447d8bc9124e2efc1bc88fd133a21b45c88bb71776013c787434b977a093c1a5878317622ef45e0816b209a0ffc47c860d11f623f45e48927177e2edc4ce886d1776090c9cd8f0f272e2ebc5a2864f166a2ee465684050a9a2e421ffc3ff17790d2e5de834b07ff2ecc3c4908086972ef4127834117222ec482688f9179240345998d3f122e23f447d8bb70cc61a6435682432b1e2ee2127cb730f164202052c16b209a2ef45e080a506962ab447d88fd177e093c3c58b7286971f445568bb111f22f241ff899d17760d2c47e824f176e2dcc1bc8b9125f642045a287dc86970d2c1a184d287ff18441ff892711f62dcc1a18bbf0f16130a052cbb3177a2f0438f88fb177e1e240528989133a12da052cbc1177a1c7c5d988fb177e1e242608bb10c2205ac82683ff014a134e5b984c386f22e42260c8f9072212de47e8bc917762edc43685ce89631f442cc861311d2249c9d6818687df0cfc1f7429d8ed20a743b244af84ba4aca255ca8b16921acc3bb449fa2c21bc2247c9a305c2123a249c1fd1605123e2cc93ba890b532444485990fbe2382234c59108d1120632a882088db217c6cd878088d738543884469931a475a233c8e11fd22272231cd371e1d08a60df822888b714ec2cd44598c2a495a22ac6b525d511462628ab28887268c20184330862060c16f80308883199c4bf443991f6019c47e88f918d631a404c95c914523ab217bc17d05ed10a63de82e12526238c4d184ee87a31ac41e88966884706144d187e2883b0f2c56a4411858e05b458b8b1915b227143788b0922960e3424743fd83420742102c6a904090f9603b853687771f2c6d943a38c9e1a6c75f921c873312542d58a851566178c355809309810e463049223155a008406f427f9326511a0a8c69d0c9616943c2896b168e2aa40cd85ba817f18440a8834b00ea104433c94e11c72553465b80bf0776097413f91ab0462006c87043798fce32b2189c7d51e5d078e18981e28237046c1fe830507310dbe2348f9d0b090d4e1e88f488627005449c42fb9a1e1cf439d81af05f50b965de879917850aee76b88ae856f4c9c50a8f72855f17dc77442ad896e16ea09dc71d02750aa64948528831b24bc0c642a7a0420f92152caad0c85064e49f819284e754cc4324097927e025a0a6c14d275d093e05c8722840721fc4fc41d7802a3aca0a7c907029d06de497842882ef1e140db40fd90f2411a008c015002101ee9f18074801f01ec00740f781ee003a045c0fd001d01c6038800e80b30164007400b8016022a083c00b020d04b65ad8b5f23d62db2091cb7f0caa2dea078c46d17d5027e3258fba80b7001441c8831101a017403b80f111fa027c47c8bc70f9a016c5e18e8917224fa45e48bbf10c6048c5f58be908da1ab47564123995a2ccc69f86ff1771016e9f4805b0d9e2e445d88cad16722aa42d4405ba7d22ed45e4805b184e2d7448c80691735016e0ab805a813f23e40eb93e9178e250c5998d3f013d03c647e807701e2001441e8ed7107220c40918bc30c2201fc47c85d128b64fa4830812d18fe093c634412d8c9220345e48f0d166634fcb37412380ee03c402e8005107a3b5c41d88391062203410183130d0a18240a585d10d4223e402f813111ba0ae49f481232bea4d0c20e8177025a16ac5cd420380ee03c4002883111f2080c6278c391896300c614872f18a9080e4188839000a01dc07888f9024641849f4880d03fe193c7c38b3916662cf455a8d3f15b21bac5e4807701e20014418880d2ad2258c1018c6518164bbc6184203914e0a920ffcc41188e30f4600864d184d04b65db805b80b659bc5a38ab52ca1048e63b8c7f18d23114607872f186903c63e6846680ef23e45e4880d1062001441c88f927d201dc0788bc708e62f0c5dc8bb5177e1954431901681e307fc47c8ed71076) (ReplayFast.packedGroup 6 0x30e460b8b6118522e7c9258ce51c6d09d64b18ce512c62d1c5a58ab515b2132c37686eb0bbe15d424584e508a616ec216416f83a2013c1b580c10f962f244ca8f9b02de0e840ec85d7056a23f44278d6b078e192409784c302ae41844b68941168e0d241b441d1809e03049e5404f8f96264c706804e81831f2c02180c1059e01d2060c7cb12de11141dc80c1062e25f448b895881831f2c4b78445077207444c087cb008606dc4c188fd0181074619e899506360c62060cbc909862ebc80c84db126a2f0c0608bbb16922d2c5a68b1315b227145da8bb103a2192c00c82c716fd074683086ed02da2d4a0dbd1ab107258e43a6924508f611c401f923d00b906261a180670fda02046ec8e96830f0a3c414882b13ae276c51f82cd071e0e148fb89b6830325c4a7340d58b2e03520aac4951492364c579829d073104263cb8d8f1f6d041eaf785d081ab1a04301405d900a20242b58514809f034402e804f02aa0fb4670404f91f6034447c804f020e019a027d34301a22f0c47d94f7177223f447d80d50aea04245fc8b8d18d230d41638791009d042647c93e911fa23ec0848157176e034447c924b139a1c9c5da410981a223e4083c473139901e68f58bb4809f013c459405d81a201749f880d50b2623e447d934300f2273447c95ad04ce50bc0b58855172209ec26794c7177a0b4c5a340f58992019a03cc8f901a201dc2798b9105c656aa02ec80d01aa164c30989270642034447c805d11f625a4b5c80f508e601dc033885700f2062413d82871c5d03d6406885110b600ac142827b050e0c7426780f506e213743eb837725fa2c5401d8059271a041a07acbaf17922f1c15182cb25ad01762d9801d01aa16342c98613124e0c8406888fb12d223f402e84e70966113c07a89d900ee25dc4a940f5801a16cc324880d11f21f6429e8031063a09ec94584cf0d06214458a84dd175e2f245e382a3059606da02ec8fb0b66164c47c810901ea1a4c02e83e9090e169c59241098b660034238846f0fb214f4945831c81eb23ec07a84df1302385207ac58d0b2603d4239807700ce06f434a40f590a22c947f1851516290356309818711f603440e888f901aa03d402d89cc81eb13cc42840d58c26249c06a87110e360c3c0c040d591f2184c49393f111fa03445e181d10b663cfc33986891f8a25dc13d80f50fae00fc01d81090dbe035438c40f581ea2eba0e8c613124e03440e882750e221c64324830f09d613a422588fb0212159c2b78bc307f61a0c6d58e1487f713c45e342758c26249c13a801d24ee035438d88fb01a20fec0aa8ce087f7034447c86491786184c5e383fb0ad212b4278c803065d0fee5e386490d324d0ca7c8929168a2cd4b498947065e0dec93e83839f9e010213ac61303010746309892701a223e413a84eb003a49dc06a8bc30e361c6432486870a6a1a6447d96a5178e4d0c01784f1065e2e441c79289054607448024275805a184c493853f294a1c4430180d50303416c084c61311f623f494c40d18fa226742cc827501a200bc2a0887281a309d4068851b0c261f444ce89270b3204242f3871101aa05ec0c0905b0e1e0104225838310a6121a084c27501a2184c3e8899d0a364fc42cc801711f223ec47e80670e0a1a54015818110e61c6408488310a5251bc256889c821300ac43993e9090e39a4084800d208a00fc7f581d51195042634c81570dbe00ec7e7946f07f621740844275a58626742cc86130fa2249c28d8e2101aa1c642b686990e3603449f8801711f223ec47e806720764d0c9f481570dbe003401d816102b643fca37885d113a042427f88352155042626d81090da1034628d86130fa22674493859904ea174c0688e2084eb26743e888fd11f6146c30989270b3223e423784790a4e1c3c06880d506b6516c38c82750a5300fc01d86de84eb51bc25685152bc6227445e82751011149e53a803f0ade51ba28dc599133a1f443098187803a23ec47e818689ff16644ce8383119623a2279c4ff0b6a13cc2c4450180ce0cca27fc473176913ce5e184c117822f1c32a8ec3166634fc47e86fe809b2eec9a1807517721a740268fd9154901369a18731098205ac2d2869d0c9623f44b18b45157218c431684f309f22edc2158e791dba013405544df8d06264c94d91a907da150470b44d797722ed4bd18e7926f2186400d84530aea13aa269cd31266e2aca228c65508a248421a9c3531a6e4b7a261c8fb2b9103d65e080f51761130647d84c10986572489244c391f24d1a260d5c912f112de4df8f0c84cf264c133440997862f047528bbe880b21e4402440192e256721ffc3ff11461904322856900810ffe0808cfa872b0e548ae86ae874701bc00084de872f25ac7458f5687030e5c7a083b707010e5e1cb8d6b01060ee492d439787460e5c6ba43a38baa0e5e23f95da87033d040e7831d1e82073c3468d6b0b961d521a5c69b219e4812199c32f177219545da432f97622dcc5df8bc108164ac43ba42fb8cb6275a169cae527be2f02168c2b32b250b2e1c08b3f138a2f0c20082c716e50a465d18c3d183615745b241af86662e420d6cb5f00d23052052c0e71729013e5a0924a807302940b5904d177a2f0401c804f11f618245df9223003a2dcc3c588f9179221b40d68bb30b321c3c710848b08a63c720d6c04f0c12))) (q (q (ReplayFast.packedGroup 6 0x18243b08171013204b40ea895f127e23ec4e6860913420c8449384730f9a008406f81ae8133075409681710c1202646c98b35125e0e1c17c8bf5264e251c40f880d0c922fbc8b480a501ce1f343a782b90382041a052c2f91a5e06a43a787cd0149075604c8bb102e204b43048d93070e0bb417c9223072206bc69783090352017c80386090f8a1dcc68e41af85f206bc5b94171977605c459a9327101a07543e2910302e2075459a892f070e251c3249327101a04b46c982ed1e2e0c3402f847305f217542e8847f0c220ae43e2899f2e0a0b8400341d5977a2cd41c383571a7a2ee459a9327209a24bc1c389470c9220340b8812d1b260bb41ab8d6103aa0c3402f85d51e4e174412e860d0906438410195e9005a00bc08693f3232615c497682550afd07560968099035206d40dccbb104da2dca0b8cb3502e2588c5e1418d806603ba0b8cb35125e0e1c4a393270a5e203409685b51b260bb447d817118963124627847322be001c60187cd11fa1d3c61481a9061a04743978a1282e323ec59a892f070e257c4a38649264e20340968d9305da0d5c69e8bbd08e6001c3e688fd03fe07b42ea847f08ee05c4060874f204a1b6c2e14171966a102c993412d86d62ee45da8b35070e47aa04cca55166a24bc176900d079a45bc4068f731b8e08cc0ea80990e62413409688fb02e2306c033871d049a30520b8c2ed166a45bc806880d14aa0f347b9823303aa0264398904d025a364c58f8dc7022614bc8bc895f05f20d5c10a862502e2284c37081b882e30f3452a8b35201a0264398904d042a0bb40c68dc701ca45bc3248645101a3dcc11981d511f6364c3e986990e620f341fa838705da0be447e88052e72148c42e942715e22d3436089c504ea1744590805f054a05c213ac3570c1a18441838bb71c9e466210ac2ed166a45bc806880d14aa0f347b9823303aa0264398904d0c92364c1c38805101221f492285cd0baa184402f8171a2760c22096c3f51b262cd41c382ed0b6a478c0b891eb025a1014033412d9b262cd41c3893f042a30e405c812c8133075444f8b3522de29541e68dc702264034297880d05da45e46c98387127e09d4697830913b606a4582882d0fca41347a682930b6a16dc0338d3b01310a4e59a900d03aa227c1768a55079a45e48b7852f1b8e044c6c9827513b62c144168d2f1ee61fac50d8195037607d40148acb051f2cd48b78a55079a371c089900d0a5e24bc1768007157a1b84314866a84eb4dc459a916f201a20340ea8275064a19241768d93070e2d4c05c8bb5177a2eec3088a59177207b42e84275864a24fc2da937116a602e429041d5966a45bc52a83cd1b8e044c806852f1ee60bb48bc8d93125e0e1c0ea804713b6275c4e98a1b146e27b45038bc3195e09d478b832500de4f042db80ef00660f6455e4275832a06ec8b78113079a0be41ab81f52cf632ec87680b114ce00cc4358d3f01de189c80741d586120c3419181951786276c65781d484db488c3e9834705c2184430689fe84b33f84787424d8c522af20f6c05f049a0c3201ac7350069077ea0e867b0739030606080ba83bb3d746d9410da326043431e409f8d3e027a0eaca1b03750746baa89548303142c41f867d2d8d05be33789ce82470a0c2c140c18382072c01880f9271d02d605a896280ef077c43a83cf2559013e41484b713e5013630986b880330064279836b009e01343e5833d250623ec03b874f0e9a073c23d847108060604018404d91f61f2c03b804c809f013c3e5836b0182013447d805a8183006447d8123018205ba027c36b11fa013a0b7cbc70a023102091cbc70666307a060cbc70caa0cbc5e1404f80322f1c5e18bc9009e02d60f68bb8809f013c5e4801902d640cc5a28b35176202d4060812316922c4c2618811052610e2060cc3f0caa307205ac40b1285013e47d804e8123164c23d84ea809f01dc3e5874f0e9a073c0e380b508f600c423881d5009e4a1407b8372809f013c00c8090816b019c92296bc81232ebc0338bc920322f1c5d88bc301222e1409188632d29024616394f70df9013e00c87cb09e6013c47d807700ce1d3c3a6847b08e20a6c02e9639007f48f401f9244809f23ec00c84f30f9601dc033804d8e9e1d3456f847b08e2017200cc8fd17921f2c060836b03a20a74261816b009e05bc39884b502ae4184147804d04da09d400c8c391702305c5b08c29173e340492587390ca6195c5a380911552291c55a830b016a35c200cc26d02ae24fc39881dd0cba19843258beb16fe309c6208c3f173a2d7c0d682c708224cc42158b47168a2d340488aa9148e2ad412c8afd138a0c2c6b88c3d003223cc22984d9078e1d020eec26d02ae307c5f38c1d16f62e646098b5b182a39dc163816d06a619445a58b4d08222b644e286f1216200641c69740809b0dac02787cb01820a7425a81dd05462ed45e1864b187e01345ce42a385462f0a0eec04f0f9603041b5829d178612d40ee82a3976a31340268b9e853b46ac41c8adf0e9a126c40441dd8c320dac02790610f962f248198b4716962aa455a8ad9176a2edc73c84530dd60774698428f86d6013c83081d101821f2c39884b51792175ca1682b50c922f0c8198b9117762edc142cbb501572d2c56c8b47156a2aa473c9251087643440558edc84eb41840ab801d04ea) (ReplayFast.packedGroup 6 0xdc59a932704de24bc1c389470a5e04b417d406181b2037430a80208097061450e85911fd2239c7f585b3226d00de6c982ed070e0c3478b802314aa2cd44979327128e14bc08e80370e62012c03089bb160e28344f781ad065a2af43f5836106ce0514023806301dd01be05290ac80c3364c1768387061a2cd44978947023a4c9c78b8079014a2954132917906ce0514023806f0caa26c40778a0b149e02b463e83cd00c102b66c982ed070e2cd4497894714aa45e4037865f078e00d478b8e3b01130be4044906a80df364c1768387061a24bc52a8b35264e09941b3804722f205141e38947023a00d478b82f906ae06b471d832d20d601bc4f58a0701de34f4044cbbb1762108cb1f4061a15a0cda025c0371b260bb41c3830d166a24bc4a3811d0c924c9c297880d00be3c5c0528a5506ae16dc025806104be2074132917906ce0514072862901de282c50389ed158a01bc33580a7065a0ca43708c6f1842310c5c580891eba45d405d8db30c82070431185ef2b39018602585b7023a14bc4dd89ef015900de6c982ed070e0c3459a892f128e047478b80a5006e16dc0258061015b01bc1968bc480c32cd44978387128e4c9c297807914aa0bb44f589ef140e26ec164826522f231841b383d50c5203ba01bcd9305da0e1c1868b35125e251c08e93270a5e3c5c0528abd006e0cb40308c5d0e425ba201bc2ed166a4c9c82687e51b260e1c18680371779018e8f5806e806f2cd44978387128e0474993852f14aa0bb416482691376276c50689ef146e0e8c11f865502e100d65e1802380f2029452a8d93166a24bc1c382ed264e251c7d9915f101a14bc40f80630b6a0524312865b00463c5c186805f199e26ec4ed89ef146e0e8c19680ad065231f462e905d17161f040838c0d186616ac01b91770fe9008e0a48a55166a0e1c03c889f1f6624bc8af8947264e14bc32d89db146e03c43148a1b05da2af401a80231791052603185b5166a24bc1c38079128e4c9c297915f1b260be40a4818d03ea0cac8618fb50dc2284a0c6c149032e2cd4993881f125e0e1c4a3915f1f662954126414986ae0be449f8b35014a01e444f9327101a207c4978387128e192403185b50a5e457c7d98a551b260bb4621957f18ba559c6b087c11eba1d3c3a681ed035211fc8ba830d018204744dd89db142627bc51b86e10746029c2f4862280c72cd4052823300f2227c61082dd145e281c49792e918fa05241c38947264e29546c982ed0046085418685b700c605c455e818d06c508ce0a48b3500f2227c993881f125e457c1c38fb3128e29540cb8233184a008c126c21502264b6c078819523be28ca10acb35264e207c4978387128e14bc8af8fb314aa0bb44dd89db01ce283450d8a37157a06ec0788055042908ce0cb8b35264e207c4978387128e14bc8af8fb314aa364c17692e905ba276c5038a2f143603c40b88309065606ec0008215832a597a0b8cb35125e4ba41c38947264e295417685b700c62af4077814502e1065e59a892f070e01e44a393270a5e457c7d98a551b260bb478b830d065a04744dd89db141a27bc51b83a30b6e018c55e8171179206361e983d507b20af20b8cf731b8e06341ec4149966a24bc1c380a500f2227c4a393270a5e457c7d98a551b260bb431291eb0cb6219c61289bb13b6275c4f78a37004604b478b830d065a0e8a096cb35125e0e1c4a3865b264e14bc52a82ed02e20522058c0b11ee503c6497838705da0d8c96d8297016101e659a8015025a01e40d6890d125e0e1c4a39327101a24fc17c832720de2fd4078881f17de1f047498be48293039c55e41078c9217d44334079814a2f141c3892f166a041c486898f05f20c84835894700f2199c1f082d5086e0614b1f40798c92263c00a963f177205cc03c412d820e2cd4993880d029204b43f2904d035a24344c582f9064241ac17087c908d22384444804107c648520a4c1ad0292085459a892f070e251c993852f113e29546c982ed064e38ec55e83091f6a0e5492a819713ae2c1c39587eb06ce011c4db4149814a05245fb4215802a08545f585ab12022fa210acb35125e0e1c4a393270a5e041c3708015014a29546c982ed042a219c1938e3b06123ed413785b7046508562da8901020e1b8400a80a5042a2cd44978387128e4c9c2978a551b260c9c71d8fb504de08ce509817113ad085662185ab1865080e4c5897f11ae11a42c882df083207f438b41ad814a2f12096c2031782041c4c5801512be029455c8a551b2624bc1c382ed05f221ec40184ed025a23fc48082950882085434c86c929920b6419092450dea1bec24283090b9a0d1428181ad05222af4316871d0caa306210ac87b13160a54220939f1401080e083898b05f208541018bc0842b041c4c5821507c60f84020866708d2164444382df0832237c38b871903fa1f1c3aa921f2b46112c2b94215820e262c49f8215257625fc44380410eaa1d3c4c5817d0a72005446188c105ee1c5c38c85c50e090856083898b0d92199c44494c905b21c0c21b88e106421e0c3aa8015014a49144018910840721ec4028adf03ff1f2494941d58ad249143aa41718c5216c40ca92da820f041c352412d878e45ec7b94107966a0e1c1ab8d3d1775039e137946d0069026604c82c2814b4d0c04ccd93166a0e1c176812d02e2)) (q (ReplayFast.packedGroup 6 0x1645de80390e3a3f1c03387830fa212bc5d98bb908261ab49778ef51566217455c904721b213b4699929a80cf00245e1804d0c12225402c80391f8e2ef44ce866d16a61b8447c8bc9125223f45db908111f60de435c8341176212c406a824f16e62ecc0188077092a0d4442e94271b4a04e457a8af3095501663e2804f90a622ba004c04d127e23f45db908111f22f2447d889f2b3211cc5d9864d177618240048b91112a23140e7872f1772097c1ad92b30c6e02ec8b482bb0d720a1c13d800f287e23e43eb92fd06e1002602688f9179223f45db9081127e227cacc8473176619345dd860910c624a447d82f9009e2ee412f835b256618dc8b4847f001225944b186990c821c3402c8c81024a136c1238899080e133a004c93f210223e45e4889f2b32013447e8bb708e62ecc3268bbb009e2ee4959847f06b623ec12f878f092a2d1c5a28af1013210245d780090176048c93d404f809a23e45e488fd176e420449f889f2b3211cc3978bb2809b23e45e48929127e23f45db908111f6019c5da8bb90caa1ab40b88bb3009a56645e180190f9625ac4318577168a10545c883cb071e2eec3678bb0809b23f447c8bc911f6019c0b88bb3176e2ee43568bb50caa055c4949081009a2e440498bbd0e3a37740348bbb029a41d44b3829f009e298422a8ebb142d01a65da87d100ce2ee44ce859901722d4c083806909162464180880d096102e605c8aad01a1024e0b88bb30fa223f447c8bc911f6019c5da8bb90caa055c49492d911fa2edc47c8bc917721ab484088fb24963df442e8bc10dde016c22988031cf213b4160404d82e22ecc3e888fd11f22f2447d8067176e2ee43568bb50caa24a40268bb127122ebc0498bbd057e15dc14d80d116a62eec20e8e908127420438e804d176223f447c8bc911f6019c0b88bb3176a2ee432a815712522edc0278b45029a13145dd834101a1013e4948ddd0d5a195492589671efa0a7c1e889bd1532013c4108d3109a62acc22e86dc809f1c74356865512521d7424b804f09fa0bf4316882b15362cf4768404d82e22ecc3e888fd11f22f2447d8067176e2ee43568bb50caa055c494908107ea2ab4026833d16a62eec6ee819f177a1c740a684c508a2259c14f8ad5012605a43768a611e262ce4154419f933e1f4419e88f9179224a415f84fb25b2100c018896729ce04ac0cf417191fa2edc47c8bc911f6019c5dc86ad176a19540ab8929210212547419587038a134c5598ab508be2cd455c8b470c62043c35689290e5e251c4a18f7d02e1071624a882082df2edc05a8f0f02de2eea0adcb7311fa2edc840893f10ba23e45e488fb08e62ecc3cb815b1776090c78785cf168e23c4495415b8c124a6c2e8916908fe29b402c8c81048e0714824958c81c312b436f871481bf185c010899d11fa005c47c885d007a033c0bd826501c2246c06f87190e2a22ec12f93e902b625243a68adf248a202212fc66f0021056e47c8bc9177a23f45db8bb310ba2efc7278af3169202d206fc9050c2e008406f817b17921a64360816102be056c9f480db14da136c4b68b47148e2bc45db8bb307ca14347278bbc81c305ec4ce861701c2097c493426582f6267430b834327e2038412fc8c102be1c620c9c19312850976374910f1705093649a966e847f1e5463242338be20c6210ac2a10fed077649486a6832f07744848e570f061e9c5de8197178507b636186c7008107760138b728377061422c41ada25a1c620cbc2bf032b13ec74c418d90fa41620b8c271160d052e182894681eb019c304899301e9052607c959c8283094c125808b01e61424018412d802e2f1208ec7d52525044e0bc93a90ed5041e5db8b53176a2ee403486ad090103de34081aa81df0b8407740f18f920e2a077c345278d039e1b980e581ee00c206ece232e0902c64c683b11b1a0c7a056c7c91b5d029e040932b0392516a03cd1ab00f225bc41c874d2c7206dc29995a31e82576a03cc1412ae101beb12954e80c747cc376405599062422002c00503b900de16d8030806b03ec1ff40338e9a1d3c23f81c10396052c018402387523c8a003c853108e59aa000c07917920004011800705f241c2000cb35125e0e1c0528007128e364c0fa800119223ed2000cb35264e24bc1c389470a5e00dc1378a5505da26ec0738a0d0001008e59a80a5000e4c9c4978387128e14bc01b826f004629541768bf7079a3dcc6e381950226276c4dd89d3160a2b2401a8abd0c52446c01981f5051d00d613787350fd620b2003c037166a4c9c4978387128e14bc13780ad000e00d44dd8a5113de029405383f51b260bb485680e7066e0c2455e85b72e3900d6052802318ea29546c9892f070e24fc17682f906ae042c33281131f6a31441b18321134606141e38750800f0fd452a8d93166a24bc1c382ed128e00d4003866502263ed41b183c70111001e59a9327125e0e1c4a3852f006e09bc52a82ed13762834037800703ea039c000cabd00c600cc000819506c20d9c1ea80ee806700dc59a932704de24bc1c389470a5e276c51b89d7143226ec5068a5505da06ec724823f00aa03bc0198145016101be01b8b35264e24bc1c389470a5e09bc4e98035015a295417682f90dc2268c0c2806f01ce243455e906b0fc60f1c7b98dc7032a18a488d8a12815b02945258bc480c7) (ReplayFast.packedGroup 6 0xb9c80a85ea80a7001c5dd80331772193c47e8413005242040098bbd0e3a01340048bc3007223e45e4824312522edc02c8baf00b6092c128804102720174823803110ba14747878415168e2d145078b3515723e1c318882b00a60444a40405d805201340048bc3002600e402c8baf00b6094402082530496001c5dd80331772193c47c8bc9125203cc02e894706f60dcc1558bb1071e2e44041923080bb001c5dd80331772193c47e841311f22f240268bb721022ce45998ab51a7e29bc90e91c9176604d4098860d0ba1016e404880b1f8e0564115942680b3001c5dd80331772193c009804d00122f0c01c88f9179223f412188fb27122ec402d90c300b212247e3880880b70db4911834705c221fc30682ea80b323e45e490c32412122419e9047062e21741bf40338052004c5de804d00122f0c01c88f91792001c5dd8929127e23f45db908100b200cc42e8f0f168e2d145788b351c9e2ecc306805b021a2024324941d128e092c2708baf133e03ac8e7833d2185016e0268013006600245e18039284e200402d93d700ba53cc5d7405d809a004c02d806500122f0c01c80331002144c47e8bb7177a21748408007177623e45e48f0f168e2bc47278bb32c362d2c56c8b45166a21fc38e824311f600041c491671722003c041818900622d4c0e181a703b607c43b681f5093206e40b69191093d016e02680091786004c01c8033100223f45db8bbd10ba42040038bbb11f22f247878b4715e2393c5d9860d168a2cd4494893f0c9218e44a3837b06ee2ebc2708001239e0cf45c8403380b2004c0268009178600e447c8bc9000e23f412188fb100a200c2858513006600c4897827704f2092c5d7805b00ca0c7432490c306da0a9a02dcbaf1792003caf78b91218602941b68a6906f900ce02680091786004c01c80591006144c402802921022ef438e88f91792001c49488fd176e042c33d805b175e00cc414882b13a601740c881a31ca601940418b912bea430c50781f52e7206e2032c5d50ba21834870405d8cf600ac12a80f90db6190202dca2304a6045cb00814880b300a4009804d00122f0c01c88f91792001c47e8243101a3f1c33d810d0ff600cc5d780fb04c500ce47c8bc9000e23f412180091786013447d938b17620db424490c2805301340048bc3002600e443e8029161e523cbc78511106a19ec322863d190203ec35085d5208a1834006924c805301340048bc3002600e443e854721022ef438e88f91792001c5dd88fd048624a45db8bb90826193c01490471006042c4068f0d26ea2ccc69f8a6f1b460a7c318835f00a605148534029800e2eec5dc864f11fa104c02680091786004c01c887d0a8e2ef447c8bc9048624a45db84ed0a1e141431682fd15722a6c4148b45167a368c4a383c72bae0dec5d782e7031a039a009c8fd000e090c5dd80091786013447c8bc912522edc84088fb08e62ecc0098bc100b600a4587887d1772104c40192ef0c9e13b498b8ab2805323ec0098bc100b600245e186ef009a11cc5d987c5000e2eec47e8bb7210223e45e490fd006600a42bb80592132020c33d848910e624542e8403397722b74977885d08c500a602680091786004c5e086ef08ee23ec02d89490f8a23e4003802903be50748618adf11320a0cae28bae805301340048bc300262f04377847708fe23ec02d894911f2001c47e810d0052430c56f8baf100a49eca13943127ae056a014c0c10396070408b863b00625804ace4013800e2eec47e8bb7009a11cc5d99081092a00245e187c511f22f2412189290e4a21b43ee85cf168e2d145a58797156a2bc459a8afd15b22dcc90e848d0eda27542bb8bb91722077c04c8fbd0ef6276c0148a37153206643fc8e4109da151c086400780122f0c02688f9179224a447e8bb7210223ec304899d00ce004c019847310a6016c0038bb30d0a2f041a684950ba21c945dc8413026204ac35693d90e363a142948591070657d2019c01300ce00245e1899d009a182447c88fd00723f1c41b8685202a174403f813102564f6438d85e70b2222ec92686590dbe15fc00685291f9e0952009c0091786267402688fd11f6004c01983bb0b3202e4258803911be21f40f740338026019c5c880091786267402688fd176e420447c8bc917661254032874d0e9e00cc229847f08ee2b7c5b9879700ba2f044368ea315de2bd40528a8b175e01a446f8575097d01a63a6847f08ee01743a7899d0c1223e447e88fb019e01a40fe88c50ba252dc09580e080d323e447d828304fa13741b883db08cd017647e88fb00ba201412f942700de226408140659766004c0048bc3133a013401c806500d222441a8803080d342045de8789009a00245e1803911fa2edc24a8067172223e45e4892910ba509c6d28aef15e600045a4816f175d019630488f911fa00b40158685202a174424190e102620494095800d1ac2328c9f6837301c2058438a401380ce2e440048bc30dc2013447e8bb7210223e45e487830fa61f143e884af16e62ef401c8bb31772104c356801307222ec483b8baf00d20b9cb35806480d323ec06f942680cb436417381fd2535004e35684950e3a2dcc0da8929035e2d4c0098155021204ec74285ad00ca118422b82f115c228940d981870415019e0048bc3009a182447c8bc9125223f45db9081112a)))) (q (q (q (ReplayFast.packedGroup 6 0x521c0068853005611f46a588c9055e1d4c315880d03be124499f86990db6580409582570946086400b8bc701d6133c04982e1086a083c45c878081d74cd41e040bf8f6a36cc42188ff1942214c0fc800d119211f46a58ee90c1e521c157862b0ea620341e380a3267e58042518a53017e11b428c8161092102feaaa92af017d028e324867b20c22f1c99a8942805704c42d9933e801b1ed4774860f0c1a521c23e87531b6600340fc88530056071c0d188ff014602fe05f85d50b66270205fd18b02460dda051d0c32ac900ae3da800d03f23ba4307860d08fa43fc05f8bc4801b1ed4774860d1b6600346b5847d0c563d042ea8083210500363da8ee90c1e007401c860d290e0abc23e862b0ea636cc00681c7005623fc15d883b134a020c2ea85b3025e04a418c959d01da03ac10a83551102028a076d48b1fa210d41aa4039a90e11f43da8db3018e294c2af88b080571ed423e8753038e18ac6d992d3037a17542be802a801b1ed4774860f003a11f431587531b660ff487f8adf001a03ac96981bd007103ae3da8ee90c1a521c23e8db3000a03ac3c084a7047503ae44588b10ef21392073c90d20ba2ea411a8bde81c307043db939881bf057c45a407f901a214c7868f87078201fc0bf864924ea2ee206dc2e11126225a06ac2e108623574949815310bd0346828890c819f23fc5df40c1800e530a05fc90d0e66225c82840bb839a35ac70b89dc81730c84a068331066902d64a18947072609c42968b06815316442cb89a32dde100c6ae81530306366c1d640a5800e319a04cc3451fd9024e21788d30865011e023810f01d9022e095818e810f022c1b94081968a2ae45a38aa90cae16f4087863080f70f4414f8ca480ef11343a64075908a55ea039c3e3015101be539890c80cf01fc03340698f8e1092033c3450b8d01960f981a52e01017600d833f13920fba02dc4a70b1e13a202cc22d04fa08ba029c89b088101360998416808705ec9d480da80734cbc2ea403595722aca019cd55139500be34c863f20c100b60b093948057294c007402981024ca2012c083117e00c200cc4c10031008e8268942803313446374017801a00eca0e8257232617548a98507285e04c4a1883c48027314461994cd0d3600546214011a0d62f12004c1c709e9001e47c8bc911fa23ec8408007178e005c5e1886300122ebc009801100f601d407a867900463d4c4898915169a5384aa689c5089a00941678019164257a2012cbaf00f6135400b8b91010e02fcb5b401391fa2edc47c8bc917721ab40048baf2102001c5e380171786218c47d824d168e2ad457880131776264c0128bb3092a1e3c727958708122ef470e8bb4804b004c5dd88fd176e23e45e48bb90d5a104c0048007178e420401289810f9657d40db90bd178100960038bc7002e23f45db88f917922ee435688fb00122ebc1268b45082642045de871d004a3cb45c84025800e2f1c00b8bc3210223f45db88f917922ee45de839711f611240098bbb0d5a00245d7824d169a27145a48b13168e2bc4572841310c6209426f827f17822ed45d884d5217a00947f8819b05ea051a009c007178e005c47e8bb711f22f245dc86ad11f600245d7824d168a2ae45a38ab508262f0c84086e1243a3bdc5d98013177a00bc5c8801902a22ed200cc007178e005c84088fd003218341db8e171e82362200cc60d00e5004e5dc88fd176e001c5e3801711f22f2435688fb00122ebc1268b47156a420490e8bb30dc22d2c56c8aa9082611cc3e58019176a15dc01a4009800e2f1c00b8bc311fa2edc84088f917920024016802b00262eec0198bb912d62d1c55a802911f22f2484088fd176e001c5e38017178600240198bb912d62d2c56c8b47155223ec0218b91021600b401580131776104c01784730f9600645da80358952135a017cbc3177a1124017403387561f8401a402f8e3a218c499896b168e2d245728af1141e15ec58981770aae0bc480d8cc28027005c0b3826705c62152004c007178e005c5e188fd176e420447c8bc9001219240098267230a07445dd942f122a06045dc84a912d62ed45a385cd156a11e4014d21d1765004e0038bc7001219240ec8bb100862e4484088f91792005c5e1886311fa2edc47d816b00ea2f045dc8413016a1c945a38a0f15e20bc417791291766004c224804d0aae339a009c4450f9600bc40a4009800e2f1c0218b9106ae005c5e188fd176e420447c8bc911f6004c0148bb90826002449986ad12d62d1c5a28af115fa00cc5e09129217a13e45d982f105de26dc4d98a33143e00e47cd816717622eec026873108e60a12026cbc1178625ac5a48863177a1b9c1cb823d25fe078201ccbc310c620346b582c5089209847c5403391fa001c5e380130052104c5db88f917922ee43569081002e2f0c4b58b4b15b2010c5c8835711f61f941338cb7293e2eec4018f9b2d7a00c47468bb10aca2ecc4a68bb50d1611e42a24029802e23ec03a87e1196e075a009c007178e005c5e1908111f22f2447e88fb09da002400880750a16280c0184009976e2ee420989330d5a261c4b5400791fa2edc84088f9179224a402680091786001c5dd824300262ef401c871d005200cc5dc84130c9e014c27692450c5a2b0455c8a9b156a283c5a28b3d243a368c787894717660d6442e860d175e) (ReplayFast.packedGroup 6 0x4d642ba801114e6006c003832101c2075c0ea81d283af1764370808f295e090c8958ab515ae4de437586490349075600d8471001a03220e9c01b01c21f3c3709359029a294c0068e23006107462d5893324960a7c22a8559222a34d20c0c9b7154105ee0bd81810061073e0be885e815b268c05641cb8c5a3a74376400d82fe00320a3c7b7110a07a416b878111c6051c3a641c788ee1d32052c12701490426a9d8108802f001c00b81b282130ddc4518108838b09045c487ab181502562a585ab093a29f45408a9113f602548b586310c5e24dc28f84fc8387103402041bd94e6108c00841b9a75201020dbc011131e0f8416a81b58642455c53941b39916005206ac7bd01a903b698f80ec835f029c02e41a98c4a1a520d3c6250d2106963228bb8834719045dc40f981f22ee20cfc6351771066e33b8bb8833319ec5dc41918cfe2ee20c7c639177103ee07d8bb8820304045dc418d8a0e2ee20c5c67d177106263608bb8830f1aec5dc41818cea2ee20bdc671177105de3378bb882e314445dc416f8a262ee20b6c50b177105ae49483d680f724cc03d40d5867203520b4c92d11b502de3e180b682cf24fc13940f7926603da040c5a50101036e3ea80da8097268c02540af8f9202ba0adc52506dd0226193808882b324cc1e8415793360eca0aac33f129d03263e780c8811b1f0c046415192661ce2033c60f00cd016e3dd805a829b1f3c1e440c78f6a031a0a5c2e5002905260098bc8828f112c263414588e20a620a0c63d177104f63238bb8827724d44b3413991c6237c16c80e4826b04445e38b29128504be01889712b06556c0e94007800e566a008c007002104b600388408257001c1114129800e3fca092c0070c35045e0038bf681e7001c30f40eb800e31ba073c0071349039600389a8816b001c6064077800e188a029c007186501160038620807f4b5c7c38bd4802726d400980fe806b001ca278bc4802b001c5e2401390f6005441881171006004c4c5803503fe00fc14a84410ad21b2ca64924501ce2cb201fc87b0026262c01a80771062200c079977712f6080cad140358026262c43d88311006045c00a949b0b22491401a911100820f9cbbb4035800e004c43d8831022e200c00a8053007e1e0c3e4952c802700d403b811704a221ec418880300260f9c020855f12e6526a009c007006a01dc022811710f620c498f880301ca240400991a10eaa1f1c3e4802105d20dcc1889285074a0c5429a910d01d6186a009c03500ee045c43d8831263e200c07280130a6643ac3a24077822e21ec418931f1006039400a83df131a07fc6b2829505d20752022c733002500fe418803e806b21ec4188803022e005401a87c7007f1d3c01f91a0806b21ec4188803022e13bc52087831212004e003887b1062200c2768731002a1f9444f80130f8e468c1448c21120200d40968045022231ec092898d15822a6c5fb8aa9167a02d4a4c403590f620c440180130f8e0054298855f00ee1452009c87b1062200c0968901000e30342768015177230cc00985ab11fe319c7168035024b001c00a8bb9186616ac009811118f641743164117906256fa076c0ed1009014e4c58052822307745e3410f91120102086c18b12b904260d1828c820f087c0f540f7840201ea075d0591eb220c407b80ea8207284437940f79aee4a1207ad53b23dd00ce4d18fcb006502b617080ac81e716643e388de81d703ac40140ed81ca200a075c37301cb094412581410082141495780e4806f266c6aa88130862060c01b40e7934616442cb804108064aec1f082d927a502fe17083390861028e0c2860b01ee205a037c7b70715017601380398c1e0174b8d402f8c16061400d87c300ce1be402c80308057052c739401985c2287200bc33f0f9e04f2006c34500e20362002c7b51b66203415794871dd2183400688c9002e20e40028ed7005e580499f8019078e23fc9f480a2803300bc3da8db3001a005c76b802b106220ec41c847d1dd21834a4382af0ea6203447f89a5003100be3da8db3002e20c423e8a530ff600e200cc00527d203ac4649601267e04bc05180e72156136a00bc00d119211f46a587b51dd2183c3069487055e18ac6d9880d002e4b4c99f918b017e03b4b0088ff0afa030c650802f179203cc1b9837b2a8225145998d3f12c601bc00c40f38f6a3ba4306847d001a352c3158db3002e4b4c99f88c901da580406180bf0afa546ca4388ff17920abc307918b005e328440683c712ce2d1459a8bc7128601bc82e40ed817e1ed4774860f08fa00346a58db30c56005c969933f23162324529930f007200ac7a1856b06ea23fc12d40bf817e0f1c006847d1a9623243da8db30c56005c969933f03c63ba4307918b290e0abc40688ff24d200e4b0080310afa030c9f9802f266a2b6c5e34039801a1ed423e8753094600e4108878081cf10cc10d8434817f1ed4774860f08fa00346a58db30c56005c969933f23161834a438753035223fc05f80310afa030c9f980e6817f00343da8db308fa18ac00b92d3267e2324774860d290e1d4c0de802b2c0204ac4ac8039135a088410e842e802f003423e8d4b0f6a3ba4307860d290e1d4c0d48db31086214c01580bf002e03ac1b980e781ce2f1a075c129024a4cfa073cbc514e6039a00bc0bf0f6a36cc42188ff1942)) (q (ReplayFast.packedGroup 6 0x2f1c0888b91065a0fd41bd839f128a2ebc59c8b33167a2ad469f8ad912123ee450889e313ee240c0028bb3002a00343708b91065a2edc12186f109760142006c01500662f1c0888011001600bc5e187c9000e0b845c88a7306422eec04481851346287405683c728620034afa8baf00022d1409d900b0d32217438a817303fe180440688310b0e0f0415b8bc116721fbc507403392be0044005802f17861f2400382e1000a00545c88a7307ea0c848c3884303aa3fa40338bbb011206140198a1c80cf1b8487e403b82da0502019c9a31aaa0ed41d08dad235a165caaa947324fe00ca017c00517663a4c00a402d800a2ecc76780148057240c5db400d86f619240ab85b3178e2784470400b977a00145d98e7500290016015801514e6002c008802d177e240c1218bb70f8600341bd803b17862eec0178bc9096a2e44196800707ea1cc40a68005176a019c0888bc70a42228420a8ea90156424c4358869027d019e1da80c2805b00b400a405f8c920502016c03b27f50036003801514e600340bf81790022006c190802b029a1f3c0648031005a017a006c00d00bf005401d8c98801b003401d802f002a29cc0058bbb0022006c00383210f86240c5db802b029a032407080050062103406181d301ce02dc219402b802a00ec1a7400d802a00ec5e1826b002a29cc003801100762f0c00d83210f9e083402f8c97002a29cc003801100ce2ed401d8bc300162eec0178bc900360c8448180e1176e074c0638071001a00ac04793a9085601045e0947100d305c4401405f802a29cc008803b1786006c190880d192a2efc070801514e6002c5dd80070022019c01d801b12062edc121858703a6031c038800d0056023ca5785e1026e2acc0c88b35026900ee00a8a730016004400d8b91000e0c8417087d501de08c40d0803b00be214c3a5817f00d2024c04c92f511a2471c0464069802a29cc0058011007601a45c88321000e017c421880d026a2ce455a885302fe2ed40988fdb1f2218140479547176e090c2f0405f80d2053402c87d501de006c170823103422eec0ff88e3133215d42c78595178e1484046803125ea05fc2178131073e3f6c5d786050486365a01dc00700220054539805906421f5400d82e1177a00ec97c405981de1f5417082b105fe220c046403b80361f543d0858f011a2efc72f8014806f05e442f402f802a29cc008801b000e0c8406b82e10faa03bc4c680731c0208c49548fab1b36068494980a1108622aa016c54f038500ae0058bbb172200441908fdb1f22183c302808f176a2edc121864b240a017c5598111178e351c59a802a8017004400d8015000e0c840c28615005a002c071806b0b2600dc0178bc9131e06d421982db026250c41e1402f802a002c2c6802d00d6004400d80070c2a37fc0c2832112be00bc01d8903013a2efc02082d5020d00ee4af802f002a00b40088007064201ac0058593006e185400d818501c637fc5db803b00b227343e78145045a070402b4059803618546ff8185253e057ca57808f01c61f0c3c0805910ba00c40a88133034500ee008801b0c2a0c840038185253e00540168bc300161334116890902961e340e08bbf0946044a017c011000e0c8400a802d00d6002c2c980370b1a006c30a8dff030a00bc020809d007602440fb81f28077004400d80070c2a37fc00a800b0b1a0c840c2802d00d6164c01b802f008200ec3e181e709ce044c238834e807700540168c98805f006c01d81e903ca4a7c4e680df0135002e539802d00d6004400d80070c2a37fc0c28321036e2f24017800b00760b540f481e5253e10dc5df809b1336566406fc4a10289002e00d86151bfe0614005815f03da4a7a005c61500360614071800b08421c64099899b012207cc4e688c92635024630a81850036240c0f384a302264a7a017c615003606140718dff01222efc3e189030a9e016427484eb253e048c2a880df005e04cc29f81a902f506de5398007036e199c18140918c2a006c0c280e3020e0b6c09195990f9e0244274822d09d600c40e0844b00e1048e4cd8f3f0e35041e11784370f9e266cacc406b8c2a0c84008801b000e06140718dff02ba4a7c4818bbf00d6048c36284e909c6002c5e487cf0d8607b4acc8d9b05aa266ca5281068247004400383210b26163402088d705aa2f246cd8107845e089c3e781232b32266c083400b8c2a006c21084e909c604cc2e587cf00163852035c011003618541908007030a37fc0ae929f12062efc25084a50bda026c0208d9b11ae0b54a3d8bc9045e0704266959913361c62016ca730022001c0de95b30ec600b4077405f802a396c035801514e62ed400880070642017c2ba81d30dd60b8456b8ab51a62242425c8bb301de163c2ca920b011a35540d092f51bf1017e0358453002a29cc5da8011000e0c840ea8bc31d262ecc00d84e5091634c44108ab500be2b5c3768909192a05940a58bbf1f22129c2a780e1018e06e20eac99905c2296c4248dad1aaa0262035c01514e62ed400880070642242473c84d30f062a946a3848b15622b5489586ed0dd6023c0b2857509762ecc00d8f9109ca07544cc82e100d6296a0eac01514e6004400d800706422f0c0a5878d03aa03845df41d99d7648120e9cbc303a6075e7498bb283a72ed45e18c9512121e645de8bbf0dc2) (ReplayFast.packedGroup 6 0x3fe40a98dad005e000c17089990faa36c40028d5502190166015801480af000c4cc884301b9014e19d817f00fa038a028c47701f10126481807680570124001806b032e0d3c015804d838a2422024c0d1069e00ac0354047832e053a019c5a50c961ea2015c00307624c9200bc5a51f99000e0018014801b192c2dd85bd0d36486c9029379069610ec156809480072ec400180170019000e47f8002801b2ef40018e5f019d001e2d289330d3a192c00383cd0efa1a5c4848049168a149425e8ab90c5a10f42a484fd197e1612003c64b0d3a16944998007168e2d145a58aa915722b6403685bd0b7618b4090809f0dd610f43198046800f192c34e85a5126605646b1829f12c6001c1fc88770aaa072a001c01500d600540468003001a373c0d8400d801a0234001883300a6016401d802b002a2f245da8bb10b4a24ec5dd8bbd1cbe1a74325877d177e2d1443c8ab9006500ee035801480674634316402b802a2ebc0468003106602246df83a7001a014c02c890d0642014401a8c89063201340df81a70be214d405e80fd00ca231c9e387b2801b005402c808d00060034019874510660ef403c87c7204605b4ad195db140a00aa006c00d002900ce0468003106600ec001808d1066002c019841b2ac6361a019c833001650bcb8780328077062c03840338076068c015c191006100363a280d3011a000c419805310f200ac87a8033100a05b470b95db0322067c0c7800d0022092413b824507d60c7402085f100ae022c0b1406d8cba14aa001c0030029001e325869d1266358c07b81591412001c56a86ed07f22432003c5a51a8e001a024c5a51ac6192c7434003976201240018017921a1ccc00b96568093000c3a2808d108604640d84003802a2f245d880031266023c046889f00a601640248c4918323164325890d1212169403d8b47168a2d2c5548ab915b216ec31686eb087a13dc25e815a80932f0402c808d011e000c4998bb51cda169444f871f0122192c4868e75064e01ec5a38b45169602045548a0f15722b642de80870c5a1bac02484f70b0a01b44f88aa280f7192c2d2893312c6259c0ac852310de0fe403d86ed14122b5c56a8aa9000f2ae42de80470241000e0698bb1177a0264048808f12061d5c046889f00b239b473a9113121a24243998bb316e60c84003832717821e0c5db8587003624c438f89ab2926026c26d8baf2072145c5a38b4b15522ad45078ad9210a0bd4179924f211e000c11288190e6e275c96385be80070d744378871000608140a1823722c1026e46c83a7088e062c6408318813301645da408f81a6240c047409180a62eea047c053048500ee0c5803a811b00545e1834f121224343c187a7000e02e404688a50361023642680bb16e502261d3895680a700540358997011a014c0448001006a0454028408d811a015400a408d869e049a044c90d0029014e00a805317ca3a4c5fa40539786014c0a788391d2624244868783038a0c9c4528b96810f169423285dc801b32dc006405380a6425c07540539792014c5e181d71a9d014e0438bc3010a02d40298861022e2ebc76c8b4715e244a40524087802a01ac00a80870ede016448483a70f06071406289c302aa073408c80f51151021e09580c080ff357c5df407398921e7c601407182da002c0d24059802a0164035c001121901a66b192071851016600a80591219019e12e890880bf06340074059802a00d402881af07022612028c1b3191a045a025c16d101100f62148802806705bc401402f9332103caaa83f312ba116ca39402da4424c7c401817102de05b48e280412862021a015c88b00d1003600688028023200c173800d82da00c2005c101284e03b2002c0590239000600383f500220c8400a8b9114e60cb4005802f17860b843e4800117921a94009898d178201cc002880d1086214c42280a102160f1c1ef83e1175e01042a3888711ce15d4006804b177500365e3864f1f0e2cf415b948315b208e40748102800b263417092931fd2043a000c011001600bc5e187c9000e0b84002800d0dc200ac000885d11c600cc5df802d21f900ce00686e1000a00ac008800b005e2f0c3e4800705c2000442e88e309de21b44018bc0805b00ac008800b005e2f0c3e4800705c2000442e88e30ac2158c2c5803d001a1b8400284ef0aea2ecc00a8033178e29cc5c8832112061e045db8ecd1e9a02bc229821102fe05ac94f8bb50b8a17240a080d92672023c0ec4001805600145d98015001a00cc5e38011001600bc5e187c9000e0b845c88321005a01441e3900b168a2d2c0008ad91d9e2ebc5df91c507ba217c48188e308522edc2ba856324524ce402f402d802a29cc003817902ca00ac0028bb3001a1b84019895f005e2f0c0058011005a595402087c910be051c09c81f90b3500b6015800d0dc200cc5e38011001600bc5e187c9000e0b840168bbf1106240c4718bb7048615d412c4051978e04441708b91085e01441bd86e1002a258c20a8b45165200047678baf177e07e4a1840518dc2005412189032ca900ae00a800517663b3c5df802b000e0054539800b005e2f0c019800d00ce2ccc69f885302fe2f1c088801105c20c847878da300a23b22033c80d0dc22f1c03f813480a3001c00a802f1786002c019800d10a620c45e0886d177e21c4437810b101a))) (q (q (ReplayFast.packedGroup 6 0x361c1f8813d02ba20040b787ff01760042009c03b001200e45da400f84a6237494288350095003601d800106f64a142ca8001000a20d40b6807111be04f4324885d0d321052004c03b001200041cd800d051600a2004c03b001a00041cd828b004a0cec1048319001217c423a88451d9a023a006c03b008e00340128066801b00ec0138057007600041cd833b003200344878027176a24240568073042e003c2d280130006223c3d48b32802700ec2d280010736052401e87a9101a2ccc9ea400f807600041cd8027121e0cec00c800d1212085c03980ad001600bc59c8b3d156a2b64447890300ca53746028ecb023d003601d82e1073635941ef898d2c910006486800f006a24340078c8d0076003400081150109003600080b5121900064868001001e3232000c985069e00ec007807700021a940098099209a017401f8b3916662cf45548ab514de2b64069875712060004352801700ee0254121807f176e41cc0a18bbb001a2ed2007c90d001e414401d800f032e000447f808e801f00ec007806f01e23262007c0ff000324340008c8d0002243401a803b121a0c8400781050041003e01d800f003a04540654001800224340159050805b1e34a32402b807600040078029832e0132000c00100de0086007834e8003003c00080cb00761f3c1c5401d80aa003e01d890d0642013c0078c8d020a2434007804f003a323401a8985003f00ec3de973300863f1c02c401d80762434007807717923234027801d1206090c01489850ece04645a2880d166a023200ec03b121a32343de8077006a0c84481805d022a006c1218091292626ac3b38255168a2cd40468097101a1012007c03b009e243419080b7003a41440cb800f0146061400f87b1014a4a0c010888310be00ac2cb884500ea3b34094847502be17c4030402b80760614221803105a201f403040218f62268c0108597108a237a010c03b0f62065200fc03b121a0074828819700cd003e01d801d121a41440cb8021179201dc0278321016e2eec007812500a624243c1825d014a4a0c42980311d9a388c23a85f10466038c01b8426801f00ec486832100ce1ec40529283001e07e404e840300622ccc119817f1a7e071c04983c700d1007601d80b7009e243419087bd05c201044d1805f00ee007400f80a911ce23a442f80b3033a150c0be80450355007601d8049005a268c04f848f0ebe00741bd84030a86217442f802b00b6028202fc03b13460b843de80270146108c00c84030b2e3eac109885f02c204a2020c04f009201044c2405780ae39d4035405b9bce1bfa020c03b009e012405b890d064212d40cb8bc900ee2eec02f80f300b621e4020405b921a2eec03b8bb50cbe2ef444f904d00062ce459e8aa915b22ebc5e08b530e3e018c0408bb6808300ec17087bd1126100c020805b09461e04108831680b70b843de88930162012401d840301560c5a020c03b05c21ef444984030092528c04889ab00b63714020803102ea357405e84a3100a121c46884ea817b13a446884048177100401d405f807602c417080490f7a067406d904d112e00ec2ca847911c6217420f819b00bd02e6441858b11c502de481804e816300ec0f38228809f243419080b1191a013c06940298076243401a8c8d005200e44c240b58642013a058c03b016a02c448640b5807603c406940b38076100cb7796e52aaa0accb5640b1a0a2065c047c08f1211018e47a82f505e60d9484285bb016611740c0806280df01bc01d4083878e01ec5e4404980761ec41c5400f807607e420187b1014a00c404192dd001e066418c85d106760122057c897007502b6a6b879f23cd025632a8094807b21e401e40ab839204ba052c4fb0075016601d85990c2a045419f801b135613ac2a08058808700ec2cc87bb0c2a0cfc00d87632926016c25180a50be2010a052c85f23620102050c9a302fa0624096409f80761d7c0e796e4803b00ec00e819d091d00fe01f8f8717d9027601d92831f0e34f4406837b038e08ca04cc03b067e262c2cc87d50c2a1d8c00d831309d6112c4d58667092611aa028c03b0f921d62027d491007500960cb803a801f01440278853001e00ec23f84770e920262007c03b02ee1d542ea8025001e165c0c6820680a300ec0bb8183075e020c09b85d525ba0142027c04f0075017e2a2805f0ba9026e11f8b88811f023c60387ab170902660079582812b193c60b409183d220ba047c7950f262de2011c005027a05c4b8440038006008a046c0030325022e00184548113000c21f408780060a7a000c00113990206001937680ff000c318407b8006259a03cc00101c901de0008bc680d7000460740598002216202bc00118bd00be00189428057000c4a2401d8c0e1eec2cc801d005607f4143828111ce217c0be81ac80172034005904c805b1ef4406904d10f24f0a015c9a30f7600742cc881b03f900763dd86070376582c00e885f00b607ec7b2400b90f200b2002c0fb1f8e002a001c11100030054001802b00761b540008b731cae2ef2000c00300022b1c00180590002210c3e48a5b13320b8402b8db12169000602c8005132e0002002c0590002000c0588004800300bc00a8001177a23fc03f402f979201640178997007501963cf8bb2805f01644af803b000b000c170899907620ce46ae80bf2476) (ReplayFast.packedGroup 4 0xcc5dd400b8caa16940008357029224345dd80330d3a2a945998ad30dda01b48f491eb02363c32002c0010026003404f80110012002c594802f166634fc00280010026001c00e8109002d0026004800f800e1cca004c009001b001c39980d3000e000400f80d08013000400980070f7a02bc17080210172009c8e289a300120dca002c0010026001401180190d32020a004cf710035001e0068009000e003c012834e801324240038449018a00a4016809a800f00240038051036100a608a803a804f035401d4025820a00ea010c19d0075007e690803a803b372401d401b93d200ea00cccb10075005e18c803a80270e6c01d4011867200ea007c33f0075001e07f800700a2003600481b0800f00240d88077130a001c484801f0199001e4c2800d1792002425a8909002616945de8787019a240c5dd869d000e4134a2f816917822acc5a284f903a22eda003c89f0fca24340038bb0801b01dc4c2803b001a029c19f801b0faa007c30a85990ec626ac275844b02f60efc007903b0281003e0c38140801b26145e4803b0faa0cfc00d89ab001200e403c800106ae2424009800d019a240c048949304ae1f5c1bd816716722ccc1218ab51a7e2edc5dd807b010e168c044808b07ee2982006c03b000200140078001000a00341bb88a306e6)) (q (ReplayFast.packedGroup 1 0x400380d08003001c0008003003e1cca001c34f0002000c00f800e8007003447f800f130a00040068009176a004c04f80050caa002c0018b331792) (ReplayFast.packedGroup 0 0x1500ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  intro h27 h44 h58 h64 h91 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z3434,Z966,Z966⟩,⟨(R Z1609 u64 64),Z4104,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2256⟩,⟨⟨Z463,Z2837,Z463,Z463⟩,⟨(R u70 Z1099 70),Z3651,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u66 66),Z2366⟩,⟨⟨Z622,(R u123 (R u121 Z3037 121) 123),Z622,Z622⟩,⟨Z1277,Z3806,Z1277,Z1277⟩,Z1879,Z2469⟩,⟨⟨Z778,Z3291,Z778,Z778⟩,⟨Z1485,Z4040,Z1485,Z1485⟩,Z2028,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2765,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3501,Z991,Z991⟩,⟨Z1625,Z4120,Z1625,Z1625⟩,Z2273⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z2860,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1139 71),Z3691,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1774,Z2387⟩,⟨⟨Z656,Z3096,Z656,Z656⟩,⟨Z1375,Z3839,Z1375,Z1375⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z821 65),Z3309,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,Z4056,Z1511,Z1511⟩,(R Z2063 u72 72),Z2662⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2788,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1031,Z3557,Z1031,Z1031⟩,⟨(R u1 Z1653 1),Z4136,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z556,Z2891,Z556,Z556⟩,⟨Z1174,Z3737,Z1174,Z1174⟩,(R Z1823 u44 44),Z2412⟩,⟨⟨(R u7 Z695 7),Z3178,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1416,Z3880,Z1416,Z1416⟩,(R u70 Z1950 70),(R Z2566 u58 58)⟩,⟨⟨Z875,Z3335,Z875,Z875⟩,⟨Z1531,(R (R Z4072 u27 27) u91 91),Z1531,Z1531⟩,(R Z2142 u58 58),Z2682⟩⟩,⟨⟨⟨Z424,Z2808,Z424,Z424⟩,⟨(R u6 Z1060 6),Z3610,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1705,Z4152,Z1705,Z1705⟩,Z2342⟩,⟨⟨Z578,Z2907,Z578,Z578⟩,⟨Z1207,Z3775,Z1207,Z1207⟩,Z1846,Z2435⟩,⟨⟨(R u71 Z732 71),Z3231,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1450,Z4024,Z1450,Z1450⟩,(R u71 Z1991 71),Z2607⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3384,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,⟨Z1569,Z4088,Z1569,Z1569⟩,(R (R Z2193 u44 44) u59 59),Z2698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2751 u113 113) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3443,Z976,Z976⟩,⟨(R Z1613 u64 64),Z4108,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2261⟩,⟨⟨(R Z471 u66 66),Z2841,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1105,Z3656,Z1105,Z1105⟩,(R Z1745 u66 66),Z2371⟩,⟨⟨(R Z630 u69 69),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1292 u58 58),Z3823,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1884,Z2475⟩,⟨⟨(R Z787 u72 72),Z3295,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1490,Z4044,Z1490,Z1490⟩,Z2038,Z2650⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2770,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z999,Z3510,Z999,Z999⟩,⟨Z1629,Z4124,Z1629,Z1629⟩,Z2283⟩,⟨⟨Z528,Z2871,Z528,Z528⟩,⟨(R u71 Z1148 71),Z3710,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2392⟩,⟨⟨(R u70 Z668 70),(R u57 Z3106 57),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z3861,Z1389,Z1389⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨Z845,Z3313,Z845,Z845⟩,⟨Z1516,Z4060,Z1516,Z1516⟩,(R u57 Z2074 57),Z2666⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2793,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3568,Z1037,Z1037⟩,⟨Z1661,Z4140,Z1661,Z1661⟩,Z2329⟩,⟨⟨Z561,Z2895,Z561,Z561⟩,⟨(R Z1184 u8 8),Z3746,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1828,Z2416⟩,⟨⟨(R u7 Z703 7),(R Z3182 u64 64),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1420,Z3884,Z1420,Z1420⟩,(R u7 Z1962 7),Z2583⟩,⟨⟨Z882,Z3351,Z882,Z882⟩,⟨Z1536,(R (R Z4076 u27 27) u91 91),Z1536,Z1536⟩,Z2158,Z2686⟩⟩,⟨⟨⟨Z437,Z2814,Z437,Z437⟩,⟨(R u6 Z1071 6),Z3615,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R Z1716 u2 2),Z4156,(R Z1716 u2 2),(R Z1716 u2 2)⟩,Z2348⟩,⟨⟨Z596,Z2911,Z596,Z596⟩,⟨(R Z1214 u72 72),Z3782,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1850,Z2450⟩,⟨⟨Z752,(R Z3235 u64 64),Z752,Z752⟩,⟨Z1456,Z4028,Z1456,Z1456⟩,(R u71 Z1999 71),(R Z2618 u59 59)⟩,⟨⟨Z931,Z3390,Z931,Z931⟩,⟨(R Z1581 u91 91),Z4092,(R Z1581 u91 91),(R Z1581 u91 91)⟩,(R u123 Z2202 123),Z2706⟩⟩⟩,⟨⟨⟨⟨Z141,Z2755,Z141,Z141⟩,⟨Z980,Z3469,Z980,Z980⟩,⟨Z1617,Z4112,Z1617,Z1617⟩,Z2265⟩,⟨⟨Z478,Z2847,Z478,Z478⟩,⟨(R u7 Z1118 7),Z3663,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2377⟩,⟨⟨(R u6 Z641 6),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z3828,Z1306,Z1306⟩,Z1892,Z2482⟩,⟨⟨Z792,Z3301,Z792,Z792⟩,⟨Z1496,(R (R Z4048 u27 27) u91 91),Z1496,Z1496⟩,Z2045,Z2654⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2780,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,Z3519,Z1003,Z1003⟩,⟨Z1635,Z4128,Z1635,Z1635⟩,Z2299⟩,⟨⟨Z538,(R Z2883 u64 64),Z538,Z538⟩,⟨(R u71 Z1155 71),Z3716,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u67 67),Z2398⟩,⟨⟨(R u70 Z676 70),(R u57 Z3116 57),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1393,Z3868,Z1393,Z1393⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨Z856,Z3318,Z856,Z856⟩,⟨Z1520,(R (R Z4064 u27 27) u91 91),Z1520,Z1520⟩,(R u57 Z2081 57),Z2674⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2800,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z3585,Z1045,Z1045⟩,⟨(R (R Z1687 u105 105) u113 113),Z4144,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2333⟩,⟨⟨Z567,Z2899,Z567,Z567⟩,⟨Z1191,Z3757,Z1191,Z1191⟩,Z1834,Z2421⟩,⟨⟨(R u71 Z717 71),Z3200,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1424 u91 91),Z4016,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1971 7),(R Z2590 u113 113)⟩,⟨⟨(R Z892 u66 66),Z3359,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1544,Z4080,Z1544,Z1544⟩,(R (R Z2166 u105 105) u122 122),Z2690⟩⟩,⟨⟨⟨Z448,Z2821,Z448,Z448⟩,⟨(R u6 Z1077 6),Z3623,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1722,Z4160,Z1722,Z1722⟩,Z2357⟩,⟨⟨Z607,(R u57 Z2926 57),Z607,Z607⟩,⟨(R u57 Z1226 57),Z3787,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z761 u8 8),(R u123 Z3243 123),(R Z761 u8 8),(R Z761 u8 8)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4032,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u71 Z2004 71),Z2627⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3420,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,⟨(R Z1585 u91 91),Z4096,(R Z1585 u91 91),(R Z1585 u91 91)⟩,(R u123 Z2216 123),Z2721⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2760,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3491,Z986,Z986⟩,⟨Z1621,Z4116,Z1621,Z1621⟩,Z2269⟩,⟨⟨Z501,Z2856,Z501,Z501⟩,⟨(R u7 Z1126 7),Z3670,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,Z2382⟩,⟨⟨(R u6 Z648 6),(R u123 Z3086 123),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3832,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2486⟩,⟨⟨(R u1 Z804 1),Z3305,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1502,Z4052,Z1502,Z1502⟩,Z2054,Z2658⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2784,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z3534,Z1019,Z1019⟩,⟨Z1639,Z4132,Z1639,Z1639⟩,Z2311⟩,⟨⟨(R Z552 u44 44),Z2887,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1164,Z3722,Z1164,Z1164⟩,Z1802,Z2406⟩,⟨⟨Z686,(R u57 Z3123 57),Z686,Z686⟩,⟨Z1412,Z3876,Z1412,Z1412⟩,(R u70 Z1944 70),Z2560⟩,⟨⟨(R Z866 u2 2),Z3323,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1526,(R (R Z4068 u27 27) u91 91),Z1526,Z1526⟩,Z2135,Z2678⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2804,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3595,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1698,Z4148,Z1698,Z1698⟩,Z2337⟩,⟨⟨Z574,Z2903,Z574,Z574⟩,⟨Z1198,Z3762,Z1198,Z1198⟩,Z1839,Z2430⟩,⟨⟨(R u71 Z726 71),(R (R Z3207 u122 122) u125 125),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1429,Z4020,Z1429,Z1429⟩,(R u7 Z1977 7),Z2595⟩,⟨⟨(R Z897 u66 66),Z3376,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨(R Z1559 u27 27),Z4084,(R Z1559 u27 27),(R Z1559 u27 27)⟩,Z2170,Z2694⟩⟩,⟨⟨⟨Z454,Z2833,Z454,Z454⟩,⟨(R u70 Z1091 70),Z3641,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1730,Z4164,Z1730,Z1730⟩,Z2361⟩,⟨⟨Z613,(R u123 (R u121 Z3026 121) 123),Z613,Z613⟩,⟨Z1269,Z3799,Z1269,Z1269⟩,Z1869,Z2465⟩,⟨⟨Z771,(R u123 Z3255 123),Z771,Z771⟩,⟨(R (R Z1480 u89 89) u125 125),Z4036,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2019,(R u123 Z2637 123)⟩,⟨⟨Z953,Z3427,Z953,Z953⟩,⟨Z1593,Z4100,Z1593,Z1593⟩,Z2252,Z2726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2747 u113 113) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z3437,Z969,Z969⟩,⟨(R Z1610 u64 64),Z4105,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2257⟩,⟨⟨Z466,Z2838,Z466,Z466⟩,⟨(R u70 Z1100 70),Z3652,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u66 66),Z2367⟩,⟨⟨Z625,(R u123 (R u121 Z3039 121) 123),Z625,Z625⟩,⟨Z1280,Z3809,Z1280,Z1280⟩,Z1880,Z2470⟩,⟨⟨Z781,Z3292,Z781,Z781⟩,⟨Z1486,Z4041,Z1486,Z1486⟩,(R Z2033 u8 8),Z2647⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2766,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3505,Z992,Z992⟩,⟨Z1626,Z4121,Z1626,Z1626⟩,Z2274⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z2862,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1142 71),Z3696,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,Z2388⟩,⟨⟨(R u70 Z661 70),Z3097,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z3840,Z1386,Z1386⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z824 65),Z3310,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4057,Z1512,Z1512⟩,(R u57 Z2067 57),Z2663⟩⟩,⟨⟨⟨Z368,Z2790,Z368,Z368⟩,⟨Z1032,Z3563,Z1032,Z1032⟩,⟨(R u1 Z1655 1),Z4137,(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R Z2326 u125 125)⟩,⟨⟨Z557,Z2892,Z557,Z557⟩,⟨Z1176,Z3739,Z1176,Z1176⟩,(R Z1824 u44 44),Z2413⟩,⟨⟨(R u7 Z697 7),(R (R Z3179 u58 58) u64 64),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1417,Z3881,Z1417,Z1417⟩,(R u70 Z1951 70),(R Z2567 u58 58)⟩,⟨⟨Z876,Z3337,Z876,Z876⟩,⟨Z1532,(R (R Z4073 u27 27) u91 91),Z1532,Z1532⟩,(R (R Z2143 u44 44) u58 58),Z2683⟩⟩,⟨⟨⟨Z431,Z2811,Z431,Z431⟩,⟨(R u6 Z1063 6),Z3611,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1707,Z4153,Z1707,Z1707⟩,Z2343⟩,⟨⟨Z579,Z2908,Z579,Z579⟩,⟨(R Z1210 u72 72),Z3776,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1847,Z2437⟩,⟨⟨Z735,(R (R Z3232 u59 59) u64 64),Z735,Z735⟩,⟨Z1451,Z4025,Z1451,Z1451⟩,(R u71 Z1993 71),Z2613⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3385,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1570,Z4089,Z1570,Z1570⟩,(R (R Z2194 u44 44) u59 59),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2752 u113 113) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3445,Z977,Z977⟩,⟨Z1614,Z4109,Z1614,Z1614⟩,Z2262⟩,⟨⟨(R Z472 u66 66),Z2844,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z3658,Z1110,Z1110⟩,Z1746,Z2372⟩,⟨⟨Z633,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z633,Z633⟩,⟨(R Z1293 u58 58),Z3824,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1886,Z2476⟩,⟨⟨(R Z789 u72 72),Z3298,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1491,Z4045,Z1491,Z1491⟩,Z2040,Z2651⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2771,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3512,Z1000,Z1000⟩,⟨Z1630,Z4125,Z1630,Z1630⟩,Z2287⟩,⟨⟨Z529,Z2875,Z529,Z529⟩,⟨(R u71 Z1150 71),Z3712,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2393⟩,⟨⟨(R u70 Z670 70),(R u57 Z3110 57),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z3865,Z1390,Z1390⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨Z847,Z3314,Z847,Z847⟩,⟨Z1517,Z4061,Z1517,Z1517⟩,(R u57 Z2076 57),Z2667⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2794,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z3569,Z1039,Z1039⟩,⟨(R u65 Z1670 65),Z4141,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2330⟩,⟨⟨Z564,Z2896,Z564,Z564⟩,⟨(R Z1186 u8 8),Z3749,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1830,Z2418⟩,⟨⟨(R u7 Z704 7),(R (R Z3184 u58 58) u64 64),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1421,Z3885,Z1421,Z1421⟩,(R u7 Z1965 7),Z2586⟩,⟨⟨Z884,Z3352,Z884,Z884⟩,⟨Z1537,Z4077,Z1537,Z1537⟩,Z2161,Z2687⟩⟩,⟨⟨⟨Z440,Z2815,Z440,Z440⟩,⟨(R u6 Z1073 6),Z3616,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R Z1718 u2 2),Z4157,(R Z1718 u2 2),(R Z1718 u2 2)⟩,Z2351⟩,⟨⟨Z599,(R u57 Z2923 57),Z599,Z599⟩,⟨(R Z1215 u72 72),Z3783,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1851,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z755,(R (R Z3236 u59 59) u64 64),Z755,Z755⟩,⟨Z1457,Z4029,Z1457,Z1457⟩,(R u71 Z2000 71),(R Z2619 u59 59)⟩,⟨⟨Z937,Z3412,Z937,Z937⟩,⟨(R Z1582 u91 91),Z4093,(R Z1582 u91 91),(R Z1582 u91 91)⟩,(R u123 Z2206 123),Z2707⟩⟩⟩,⟨⟨⟨⟨Z161,Z2756,Z161,Z161⟩,⟨Z981,Z3470,Z981,Z981⟩,⟨Z1618,Z4113,Z1618,Z1618⟩,Z2266⟩,⟨⟨Z481,Z2853,Z481,Z481⟩,⟨(R u7 Z1120 7),Z3665,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2378⟩,⟨⟨(R u6 Z642 6),(R u123 Z3083 123),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,Z3829,Z1307,Z1307⟩,Z1895,Z2483⟩,⟨⟨(R u1 Z795 1),Z3302,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1497,Z4049,Z1497,Z1497⟩,Z2048,Z2655⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2781,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3521,Z1004,Z1004⟩,⟨Z1636,Z4129,Z1636,Z1636⟩,Z2302⟩,⟨⟨Z539,(R Z2884 u64 64),Z539,Z539⟩,⟨(R u71 Z1156 71),Z3718,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u67 67),Z2399⟩,⟨⟨(R u70 Z677 70),(R u57 Z3117 57),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1394,Z3873,Z1394,Z1394⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨Z858,Z3319,Z858,Z858⟩,⟨Z1522,(R (R Z4065 u27 27) u91 91),Z1522,Z1522⟩,(R u57 Z2083 57),Z2675⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2801,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z3589,Z1048,Z1048⟩,⟨Z1693,Z4145,Z1693,Z1693⟩,Z2334⟩,⟨⟨Z569,Z2900,Z569,Z569⟩,⟨Z1193,Z3758,Z1193,Z1193⟩,Z1836,Z2422⟩,⟨⟨(R u71 Z720 71),Z3204,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1425 u91 91),(R (R Z4017 u27 27) u91 91),(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u7 Z1973 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z894 u66 66),Z3372,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1549,Z4081,Z1549,Z1549⟩,(R (R Z2167 u105 105) u122 122),Z2691⟩⟩,⟨⟨⟨Z450,Z2823,Z450,Z450⟩,⟨Z1079,Z3632,Z1079,Z1079⟩,⟨Z1724,Z4161,Z1724,Z1724⟩,Z2358⟩,⟨⟨Z609,(R u57 Z2927 57),Z609,Z609⟩,⟨(R u57 Z1234 57),Z3789,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z763 u8 8),(R u123 Z3244 123),(R Z763 u8 8),(R Z763 u8 8)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4033 u27 27) u91 91),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2005,(R u123 Z2628 123)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3422,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,⟨(R Z1586 u91 91),Z4097,(R Z1586 u91 91),(R Z1586 u91 91)⟩,(R Z2218 u105 105),Z2722⟩⟩⟩,⟨⟨⟨⟨Z187,Z2761,Z187,Z187⟩,⟨Z988,Z3495,Z988,Z988⟩,⟨Z1622,Z4117,Z1622,Z1622⟩,Z2270⟩,⟨⟨Z504,Z2857,Z504,Z504⟩,⟨(R u7 Z1127 7),Z3684,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u3 3),Z2383⟩,⟨⟨(R u6 Z650 6),(R u123 Z3087 123),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3833,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2487⟩,⟨⟨(R u1 Z806 1),Z3306,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1508,Z4053,Z1508,Z1508⟩,(R Z2059 u72 72),Z2659⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2785,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3545,Z1022,Z1022⟩,⟨(R u1 Z1644 1),Z4133,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2317⟩,⟨⟨(R Z553 u44 44),Z2888,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1168,Z3724,Z1168,Z1168⟩,Z1805,Z2409⟩,⟨⟨(R u7 Z688 7),(R u57 Z3124 57),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1413,Z3877,Z1413,Z1413⟩,(R u70 Z1946 70),(R Z2562 u58 58)⟩,⟨⟨(R Z868 u2 2),Z3327,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1528,(R (R Z4069 u27 27) u91 91),Z1528,Z1528⟩,(R (R Z2138 u44 44) u58 58),Z2679⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2805,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3596,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1699,Z4149,Z1699,Z1699⟩,Z2339⟩,⟨⟨Z575,Z2904,Z575,Z575⟩,⟨Z1200,Z3763,Z1200,Z1200⟩,Z1841,Z2431⟩,⟨⟨(R u71 Z727 71),(R (R Z3209 u122 122) u125 125),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1430,Z4021,Z1430,Z1430⟩,(R u7 Z1978 7),Z2597⟩,⟨⟨Z898,Z3378,Z898,Z898⟩,⟨Z1562,Z4085,Z1562,Z1562⟩,Z2181,Z2695⟩⟩,⟨⟨⟨Z457,Z2834,Z457,Z457⟩,⟨(R u70 Z1093 70),Z3642,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1731,Z4165,Z1731,Z1731⟩,Z2362⟩,⟨⟨Z616,(R u123 (R u121 Z3027 121) 123),Z616,Z616⟩,⟨Z1271,Z3801,Z1271,Z1271⟩,(R Z1874 u5 5),Z2466⟩,⟨⟨Z772,(R u123 Z3256 123),Z772,Z772⟩,⟨Z1481,Z4037,Z1481,Z1481⟩,Z2022,(R u123 Z2638 123)⟩,⟨⟨Z962,Z3430,Z962,Z962⟩,⟨Z1595,Z4101,Z1595,Z1595⟩,Z2253,Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2748 u113 113) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z3439,Z973,Z973⟩,⟨(R Z1611 u64 64),Z4106,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2258⟩,⟨⟨(R Z468 u66 66),Z2839,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),Z3653,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u66 66),Z2368⟩,⟨⟨(R Z627 u69 69),(R u123 (R Z3050 u91 91) 123),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1281,Z3816,Z1281,Z1281⟩,Z1881,Z2471⟩,⟨⟨Z784,Z3293,Z784,Z784⟩,⟨Z1487,Z4042,Z1487,Z1487⟩,(R Z2034 u8 8),Z2648⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2767,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z3508,Z994,Z994⟩,⟨Z1627,Z4122,Z1627,Z1627⟩,Z2276⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z2863,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1144 71),Z3707,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2389⟩,⟨⟨(R u70 Z664 70),Z3098,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z3841,Z1387,Z1387⟩,(R u6 Z1918 6),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z830 65),Z3311,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1513,Z4058,Z1513,Z1513⟩,(R u57 Z2070 57),Z2664⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2791,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3564,Z1034,Z1034⟩,⟨(R u1 Z1656 1),Z4138,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z559,Z2893,Z559,Z559⟩,⟨Z1178,Z3742,Z1178,Z1178⟩,(R Z1825 u44 44),Z2414⟩,⟨⟨(R u7 Z700 7),(R (R Z3180 u58 58) u64 64),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1418,Z3882,Z1418,Z1418⟩,Z1952,Z2579⟩,⟨⟨Z878,Z3339,Z878,Z878⟩,⟨Z1533,(R (R Z4074 u27 27) u91 91),Z1533,Z1533⟩,Z2154,Z2684⟩⟩,⟨⟨⟨Z433,Z2812,Z433,Z433⟩,⟨(R u6 Z1067 6),Z3613,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1710,Z4154,Z1710,Z1710⟩,Z2345⟩,⟨⟨Z580,Z2909,Z580,Z580⟩,⟨(R Z1212 u72 72),Z3778,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1848,Z2439⟩,⟨⟨Z739,(R (R Z3233 u59 59) u64 64),Z739,Z739⟩,⟨Z1452,Z4026,Z1452,Z1452⟩,(R u71 Z1994 71),(R Z2615 u59 59)⟩,⟨⟨Z925,Z3386,Z925,Z925⟩,⟨Z1575,Z4090,Z1575,Z1575⟩,(R (R Z2195 u44 44) u59 59),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z3446,Z978,Z978⟩,⟨Z1615,Z4110,Z1615,Z1615⟩,Z2263⟩,⟨⟨(R Z473 u66 66),Z2845,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z3660,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2374⟩,⟨⟨(R u6 Z635 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z3826,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1889,Z2479⟩,⟨⟨(R Z790 u72 72),Z3299,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1492,Z4046,Z1492,Z1492⟩,Z2042,Z2652⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2776,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3515,Z1001,Z1001⟩,⟨Z1633,Z4126,Z1633,Z1633⟩,Z2297⟩,⟨⟨Z530,(R Z2880 u64 64),Z530,Z530⟩,⟨(R u71 Z1152 71),Z3713,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u67 67),Z2394⟩,⟨⟨(R u70 Z673 70),(R u57 Z3111 57),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z3866,Z1391,Z1391⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨Z849,Z3315,Z849,Z849⟩,⟨Z1518,Z4062,Z1518,Z1518⟩,(R u57 Z2078 57),Z2668⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2796,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3570,Z1041,Z1041⟩,⟨(R u65 Z1673 65),Z4142,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2331⟩,⟨⟨Z565,Z2897,Z565,Z565⟩,⟨(R Z1187 u8 8),Z3752,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1831,Z2419⟩,⟨⟨(R u7 Z706 7),Z3198,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1422 u91 91),Z3886,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1967 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z886,Z3353,Z886,Z886⟩,⟨Z1538,Z4078,Z1538,Z1538⟩,(R (R Z2164 u105 105) u122 122),Z2688⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2817,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z3619,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1720,Z4158,Z1720,Z1720⟩,Z2353⟩,⟨⟨(R Z601 u5 5),(R u57 Z2924 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1223 57),Z3784,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z758,(R Z3237 u59 59),Z758,Z758⟩,⟨Z1462,Z4030,Z1462,Z1462⟩,(R u71 Z2002 71),(R Z2620 u59 59)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3415,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,⟨(R Z1583 u91 91),Z4094,(R Z1583 u91 91),(R Z1583 u91 91)⟩,Z2214,Z2712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2758,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z984,Z3472,Z984,Z984⟩,⟨Z1619,Z4114,Z1619,Z1619⟩,Z2267⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z2854,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1122 7),Z3666,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2380⟩,⟨⟨(R u6 Z644 6),(R u123 Z3084 123),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,Z3830,Z1312,Z1312⟩,(R Z1900 u69 69),Z2484⟩,⟨⟨(R u1 Z798 1),Z3303,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,Z4050,Z1499,Z1499⟩,Z2049,Z2656⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2782,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z3522,Z1009,Z1009⟩,⟨Z1637,Z4130,Z1637,Z1637⟩,Z2304⟩,⟨⟨(R Z550 u44 44),(R Z2885 u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1158,Z3719,Z1158,Z1158⟩,Z1799,Z2401⟩,⟨⟨(R u70 Z679 70),(R u57 Z3118 57),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1395,Z3874,Z1395,Z1395⟩,(R u70 Z1940 70),Z2548⟩,⟨⟨Z860,Z3320,Z860,Z860⟩,⟨Z1523,(R (R Z4066 u27 27) u91 91),Z1523,Z1523⟩,Z2117,Z2676⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2802,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z3591,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1695,Z4146,Z1695,Z1695⟩,Z2335⟩,⟨⟨Z570,Z2901,Z570,Z570⟩,⟨Z1194,Z3759,Z1194,Z1194⟩,Z1837,Z2424⟩,⟨⟨(R u71 Z721 71),(R (R Z3205 u122 122) u125 125),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1426 u91 91),Z4018,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u7 Z1974 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z895 u66 66),Z3373,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1550,Z4082,Z1550,Z1550⟩,(R (R Z2168 u105 105) u122 122),Z2692⟩⟩,⟨⟨⟨Z451,Z2824,Z451,Z451⟩,⟨(R u70 Z1086 70),Z3633,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1725,Z4162,Z1725,Z1725⟩,Z2359⟩,⟨⟨Z610,(R u57 Z2928 57),Z610,Z610⟩,⟨(R u57 Z1235 57),Z3791,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1863,Z2463⟩,⟨⟨Z768,Z3247,Z768,Z768⟩,⟨(R Z1478 u125 125),Z4034,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2011,(R u123 Z2629 123)⟩,⟨⟨Z951,Z3424,Z951,Z951⟩,⟨Z1587,Z4098,Z1587,Z1587⟩,Z2250,Z2723⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2762,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,Z3498,Z989,Z989⟩,⟨Z1623,Z4118,Z1623,Z1623⟩,Z2271⟩,⟨⟨Z507,Z2858,Z507,Z507⟩,⟨(R u7 Z1129 7),Z3689,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1769 u3 3),Z2385⟩,⟨⟨(R u6 Z651 6),(R u123 Z3088 123),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3835,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z809 1),Z3307,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1509,Z4054,Z1509,Z1509⟩,(R Z2060 u72 72),Z2660⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2786,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3546,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u1 Z1647 1),Z4134,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z554,Z2889,Z554,Z554⟩,⟨Z1170,Z3733,Z1170,Z1170⟩,Z1811,Z2410⟩,⟨⟨(R u7 Z691 7),Z3129,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,Z3878,Z1414,Z1414⟩,(R u70 Z1947 70),(R Z2563 u58 58)⟩,⟨⟨Z872,Z3328,Z872,Z872⟩,⟨Z1529,(R (R Z4070 u27 27) u91 91),Z1529,Z1529⟩,(R (R Z2140 u44 44) u58 58),Z2680⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2806,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z3602,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1701,Z4150,Z1701,Z1701⟩,Z2340⟩,⟨⟨Z576,Z2905,Z576,Z576⟩,⟨Z1202,Z3765,Z1202,Z1202⟩,Z1842,Z2433⟩,⟨⟨(R u71 Z729 71),(R Z3210 u122 122),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1431,Z4022,Z1431,Z1431⟩,Z1979,Z2600⟩,⟨⟨Z902,Z3380,Z902,Z902⟩,⟨Z1563,Z4086,Z1563,Z1563⟩,Z2188,Z2696⟩⟩,⟨⟨⟨Z459,Z2835,Z459,Z459⟩,⟨(R u70 Z1095 70),Z3644,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1733,Z4166,Z1733,Z1733⟩,Z2363⟩,⟨⟨Z618,(R u123 (R u121 Z3028 121) 123),Z618,Z618⟩,⟨Z1274,Z3803,Z1274,Z1274⟩,(R Z1875 u5 5),Z2467⟩,⟨⟨Z775,Z3257,Z775,Z775⟩,⟨Z1482,Z4038,Z1482,Z1482⟩,Z2023,Z2639⟩,⟨⟨Z964,Z3432,Z964,Z964⟩,⟨Z1599,Z4102,Z1599,Z1599⟩,Z2254,Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2750 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z975,Z3441,Z975,Z975⟩,⟨(R Z1612 u64 64),Z4107,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2260⟩,⟨⟨(R Z469 u66 66),Z2840,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1103 70),Z3654,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),Z2369⟩,⟨⟨(R Z628 u69 69),Z3052,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z3817,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,Z2472⟩,⟨⟨(R Z786 u72 72),Z3294,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1488,Z4043,Z1488,Z1488⟩,(R Z2035 u8 8),Z2649⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2768,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3509,Z998,Z998⟩,⟨Z1628,Z4123,Z1628,Z1628⟩,Z2280⟩,⟨⟨Z527,Z2865,Z527,Z527⟩,⟨(R u71 Z1146 71),Z3708,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1778,Z2390⟩,⟨⟨(R u70 Z667 70),(R Z3104 u122 122),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z3854,Z1388,Z1388⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3312,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1514,Z4059,Z1514,Z1514⟩,(R u57 Z2072 57),Z2665⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2792,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3566,Z1035,Z1035⟩,⟨(R u1 Z1659 1),Z4139,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z560,Z2894,Z560,Z560⟩,⟨Z1181,Z3743,Z1181,Z1181⟩,Z1826,Z2415⟩,⟨⟨(R u7 Z701 7),(R (R Z3181 u58 58) u64 64),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1419,Z3883,Z1419,Z1419⟩,Z1958,Z2580⟩,⟨⟨Z880,Z3341,Z880,Z880⟩,⟨Z1534,(R (R Z4075 u27 27) u91 91),Z1534,Z1534⟩,Z2156,Z2685⟩⟩,⟨⟨⟨Z434,Z2813,Z434,Z434⟩,⟨(R u6 Z1069 6),Z3614,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1715 u2 2),Z4155,(R Z1715 u2 2),(R Z1715 u2 2)⟩,Z2346⟩,⟨⟨Z590,Z2910,Z590,Z590⟩,⟨(R Z1213 u72 72),Z3780,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1849,Z2444⟩,⟨⟨Z749,(R (R Z3234 u59 59) u64 64),Z749,Z749⟩,⟨Z1453,Z4027,Z1453,Z1453⟩,(R u71 Z1997 71),(R Z2616 u59 59)⟩,⟨⟨Z928,Z3388,Z928,Z928⟩,⟨Z1576,Z4091,Z1576,Z1576⟩,(R Z2196 u59 59),Z2704⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2754,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z979,Z3456,Z979,Z979⟩,⟨Z1616,Z4111,Z1616,Z1616⟩,Z2264⟩,⟨⟨Z474,Z2846,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3661,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2376⟩,⟨⟨(R u6 Z638 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z3827,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,Z2481⟩,⟨⟨(R Z791 u72 72),Z3300,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1494,Z4047,Z1494,Z1494⟩,Z2043,Z2653⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2778,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3517,Z1002,Z1002⟩,⟨Z1634,Z4127,Z1634,Z1634⟩,Z2298⟩,⟨⟨Z533,(R Z2881 u64 64),Z533,Z533⟩,⟨(R u71 Z1153 71),Z3715,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u67 67),Z2396⟩,⟨⟨(R u70 Z674 70),(R u57 Z3112 57),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1392,Z3867,Z1392,Z1392⟩,(R u6 Z1925 6),Z2511⟩,⟨⟨Z854,Z3317,Z854,Z854⟩,⟨Z1519,(R (R Z4063 u27 27) u91 91),Z1519,Z1519⟩,(R u57 Z2080 57),Z2673⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2797,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z3583,Z1043,Z1043⟩,⟨(R u65 Z1679 65),Z4143,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2332⟩,⟨⟨Z566,Z2898,Z566,Z566⟩,⟨Z1190,Z3756,Z1190,Z1190⟩,Z1833,Z2420⟩,⟨⟨(R u71 Z714 71),Z3199,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1423 u91 91),Z4015,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1968 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z889,Z3357,Z889,Z889⟩,⟨Z1543,Z4079,Z1543,Z1543⟩,(R Z2165 u105 105),Z2689⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2820,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),Z3620,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1721,Z4159,Z1721,Z1721⟩,Z2356⟩,⟨⟨(R Z602 u5 5),(R u57 Z2925 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1225 57),Z3786,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,(R Z2459 u64 64)⟩,⟨⟨(R Z760 u8 8),(R u123 Z3242 123),(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1468,Z4031,Z1468,Z1468⟩,(R u71 Z2003 71),(R u123 Z2625 123)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3417,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,⟨Z1584,Z4095,Z1584,Z1584⟩,(R u123 Z2215 123),Z2713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2759,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z985,Z3473,Z985,Z985⟩,⟨Z1620,Z4115,Z1620,Z1620⟩,Z2268⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z2855,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1124 7),Z3668,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,Z2381⟩,⟨⟨(R u6 Z647 6),(R u123 Z3085 123),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3831,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2485⟩,⟨⟨(R u1 Z802 1),Z3304,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1500,Z4051,Z1500,Z1500⟩,Z2051,Z2657⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2783,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3524,Z1013,Z1013⟩,⟨Z1638,Z4131,Z1638,Z1638⟩,Z2306⟩,⟨⟨(R Z551 u44 44),Z2886,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1163,Z3721,Z1163,Z1163⟩,Z1800,Z2404⟩,⟨⟨Z682,(R u57 Z3122 57),Z682,Z682⟩,⟨(R Z1400 u27 27),Z3875,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u70 Z1941 70),Z2553⟩,⟨⟨Z863,Z3321,Z863,Z863⟩,⟨Z1525,(R (R Z4067 u27 27) u91 91),Z1525,Z1525⟩,Z2124,Z2677⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2803,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3593,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1696,Z4147,Z1696,Z1696⟩,Z2336⟩,⟨⟨Z572,Z2902,Z572,Z572⟩,⟨Z1196,Z3760,Z1196,Z1196⟩,Z1838,Z2429⟩,⟨⟨(R u71 Z723 71),(R (R Z3206 u122 122) u125 125),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,Z4019,Z1428,Z1428⟩,(R u7 Z1976 7),Z2594⟩,⟨⟨(R Z896 u66 66),Z3375,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R Z1555 u27 27),Z4083,(R Z1555 u27 27),(R Z1555 u27 27)⟩,(R Z2169 u122 122),Z2693⟩⟩,⟨⟨⟨Z453,Z2829,Z453,Z453⟩,⟨(R u70 Z1089 70),Z3635,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1727,Z4163,Z1727,Z1727⟩,Z2360⟩,⟨⟨Z612,(R (R (R u57 Z2929 57) u58 58) u59 59),Z612,Z612⟩,⟨(R Z1237 u27 27),Z3792,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1866,Z2464⟩,⟨⟨Z769,(R u123 Z3254 123),Z769,Z769⟩,⟨(R (R Z1479 u89 89) u125 125),Z4035,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2016,Z2630⟩,⟨⟨Z952,Z3425,Z952,Z952⟩,⟨Z1588,Z4099,Z1588,Z1588⟩,Z2251,Z2725⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2764,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3500,Z990,Z990⟩,⟨Z1624,Z4119,Z1624,Z1624⟩,Z2272⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z2859,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u7 Z1130 7),Z3690,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2386⟩,⟨⟨(R u6 Z653 6),Z3095,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z3837,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z811 1),Z3308,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1510,Z4055,Z1510,Z1510⟩,(R Z2061 u72 72),Z2661⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2787,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3550,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u1 Z1650 1),Z4135,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z555,Z2890,Z555,Z555⟩,⟨Z1172,Z3735,Z1172,Z1172⟩,(R Z1820 u44 44),Z2411⟩,⟨⟨(R u7 Z694 7),Z3158,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1415,Z3879,Z1415,Z1415⟩,(R u70 Z1949 70),(R Z2565 u58 58)⟩,⟨⟨Z873,Z3333,Z873,Z873⟩,⟨Z1530,(R (R Z4071 u27 27) u91 91),Z1530,Z1530⟩,(R (R Z2141 u44 44) u58 58),Z2681⟩⟩,⟨⟨⟨Z421,Z2807,Z421,Z421⟩,⟨Z1057,Z3606,Z1057,Z1057⟩,⟨Z1704,Z4151,Z1704,Z1704⟩,Z2341⟩,⟨⟨Z577,Z2906,Z577,Z577⟩,⟨Z1204,Z3767,Z1204,Z1204⟩,Z1843,Z2434⟩,⟨⟨(R u71 Z730 71),Z3211,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1440,Z4023,Z1440,Z1440⟩,(R u71 Z1988 71),Z2606⟩,⟨⟨Z905,Z3382,Z905,Z905⟩,⟨Z1564,Z4087,Z1564,Z1564⟩,(R (R Z2191 u44 44) u59 59),Z2697⟩⟩,⟨⟨⟨Z460,Z2836,Z460,Z460⟩,⟨(R u70 Z1097 70),Z3645,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1736,Z4167,Z1736,Z1736⟩,Z2365⟩,⟨⟨Z619,(R u123 (R u121 Z3036 121) 123),Z619,Z619⟩,⟨Z1275,Z3805,Z1275,Z1275⟩,(R Z1876 u5 5),Z2468⟩,⟨⟨Z777,(R Z3261 u125 125),Z777,Z777⟩,⟨Z1483,Z4039,Z1483,Z1483⟩,Z2025,(R u123 Z2640 123)⟩,⟨⟨Z965,Z3433,Z965,Z965⟩,⟨Z1604,Z4103,Z1604,Z1604⟩,Z2255,Z2736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
