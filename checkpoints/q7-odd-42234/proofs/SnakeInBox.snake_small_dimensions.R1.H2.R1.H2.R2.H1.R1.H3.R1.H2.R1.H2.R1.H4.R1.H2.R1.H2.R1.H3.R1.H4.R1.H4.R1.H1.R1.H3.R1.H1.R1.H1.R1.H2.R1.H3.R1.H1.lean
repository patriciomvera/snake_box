import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192074449) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 3375461) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100905971885) (lf 15704342600) (lf 139100905971885) (lf 139100905971885)) (lf 1794139)) (node (node (lf 1695879) (lf 1720445434923434078) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12080685108) (lf 1417261) (lf 1417261)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 2214797333) (lf 3293453) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827363070096) (lf 196625) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 12819095703) (lf 3473717) (lf 12819095703) (lf 12819095703)) (node (lf 94300641436780481776779288) (lf 16107503656) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 12396576851988690042896) (lf 13355938164155175485482))) (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 3457387) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956063) (lf 123159664394326) (lf 69823350956063) (lf 69823350956063)) (lf 14967070923)) (node (node (lf 5570207763) (lf 70927023841345) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 15301910628) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 14362001425) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 123708011454621) (lf 3162431) (lf 123708011454621) (lf 123708011454621)) (node (lf 1116998273120764072) (lf 136351522422836) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 3408249) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200686117039) (lf 125359358771296) (lf 140200686117039) (lf 140200686117039)) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 141304224751857) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 196615) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835849238) (lf 16912621692) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 66527500738633)) (node (node (lf 1351717) (lf 3195211) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 61030076833871))) (node (node (node (lf 1679517) (lf 1711438235534327868) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 3383707) (lf 58827831861283) (lf 58827831861283)) (node (lf 70922862469153) (lf 138553901154406) (lf 70922862469153) (lf 70922862469153)) (lf 139103322218653)) (node (node (lf 47830836387863) (lf 3195139) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 15033171975) (lf 35737416605737) (lf 35737416605737)) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 1966104) (lf 35737953558569) (lf 35737953558569)) (lf 7449731143) (lf 1080992019110461608)) (node (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810909) (lf 117660629778496) (lf 68723570810909) (lf 68723570810909)) (lf 8120967255) (lf 140203907735727)))) (node (node (node (node (lf 548883) (lf 141303419347177) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 3506533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808194401697948) (lf 17046683720) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 51133398278219)) (node (node (lf 927837191354318982) (lf 14093889002892771967038) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 12885991488) (lf 7315234859) (lf 7315234859)) (lf 141300197695649) (lf 123710025195735)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 12080021521) (lf 3557187603) (lf 3557187603)) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 1318945) (lf 3408183) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (lf 132506252353741) (lf 59930565189709))) (node (node (node (lf 565253) (lf 203416228479026) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 3211631) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705583) (lf 16107880534) (lf 69823216705583) (lf 69823216705583)) (lf 1810525)) (node (node (lf 5570256915) (lf 70926889590881) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 15704563818) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3490073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 15033573472) (lf 101716973625493) (lf 101716973625493)) (lf 5436448843) (lf 130857454854342)) (node (node (lf 2617548835) (lf 3408193) (lf 2617548835) (lf 2617548835)) (node (lf 33539064487963) (lf 105565330604086) (lf 33539064487963) (lf 33539064487963)) (lf 5704933397) (lf 132507057823917))) (node (node (node (lf 237585) (lf 2089147) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 3506553) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 105181121531399715324264476)) (node (node (lf 83418980732527781374738436) (lf 141304224686273) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 12080021511) (lf 12819243183) (lf 12819243183)) (lf 954875284410613892) (lf 1013431976714698912)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 12080021528) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 13282196222757367775272)) (node (node (lf 55528894275619) (lf 3359055) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311931) (lf 117660227125306) (lf 68723839311931) (lf 68723839311931)) (lf 12617996332616565440534) (lf 69826438291535))) (node (node (node (lf 385041) (lf 17249050845) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 3506559) (lf 96218878664867) (lf 96218878664867)) (node (lf 96718788228420168508112928) (lf 138554169589866) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9298167940976811278492)) (node (node (lf 84023517438318590189256710) (lf 3293443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 15435874311) (lf 132503030849709) (lf 132503030849709)) (lf 127008023109831) (lf 59930430972003)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 98967321215016) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 1925227)) (node (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187757) (lf 126456722931776) (lf 106115557187757) (lf 106115557187757)) (lf 8120885273) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 3424615) (lf 127004935774371) (lf 127004935774371)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (lf 50033349713947)) (node (node (lf 663569) (lf 141304358887647) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 14228168788) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 123710025162959)) (node (node (lf 50031738740763) (lf 3490067) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 12482723857) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 61029942616103)) (node (node (lf 35736342732825) (lf 3211577) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 116560312827956) (lf 106115288703145) (lf 106115288703145)) (lf 5839167571) (lf 68726792429645))) (node (node (node (lf 1613957) (lf 141303956185273) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 3482023) (lf 57727649128485) (lf 57727649128485)) (node (lf 96111964126363120197550110) (lf 123159932829786) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332555816989)) (node (node (lf 10403111059) (lf 14167680482238152835136) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 16644087928) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 6510338081)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 15436226662) (lf 101167217803412) (lf 101167217803412)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 3422871587) (lf 3424579) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051498) (lf 119858981978166) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241820693) (lf 139104127590573))) (node (node (node (lf 630789) (lf 1144052859522465978) (lf 630789) (lf 630789)) (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588751548574) (lf 128658162139236) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709890977949)) (node (node (lf 117110136348821) (lf 141303956119745) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 12885426183) (lf 16040452267) (lf 16040452267)) (lf 1026937276964839556) (lf 1153045214430625952)) (node (node (lf 12684894365) (lf 3211559) (lf 12684894365) (lf 12684894365)) (node (lf 101167352037526) (lf 589848) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 136905372803303)) (node (node (lf 55528894341157) (lf 3162451) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 126456320278586) (lf 68723570860077) (lf 68723570860077)) (lf 14430027926) (lf 132507192090855))) (node (node (node (lf 385055) (lf 16980353213) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 1089543) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115691389105) (lf 17047617662) (lf 106115691389105) (lf 106115691389105)) (lf 53332690034775)) (node (node (lf 118209782210711) (lf 3449251) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 1966087) (lf 106114751766697) (lf 106114751766697)) (lf 4899528773) (lf 57731139018789)) (node (node (lf 86441664369572614550798358) (lf 3211569) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023605) (lf 11274879016) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 59930565173323)) (node (node (lf 8412526037914533249156) (lf 3277149) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 138551351017536) (lf 103916399665309) (lf 103916399665309)) (lf 8120868937) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 3178857) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356211759) (lf 136353669906516) (lf 35738356211759) (lf 35738356211759)) (lf 12765561280206010400794)) (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 14630821978) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 140202833862815)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 589841) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 13208364209916567371814)) (node (node (lf 87045020344130017658339344) (lf 3506491) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864792845495992488) (lf 125356405981236) (lf 864792845495992488) (lf 864792845495992488)) (lf 6107619411) (lf 132507057873125))) (node (node (node (lf 581639) (lf 16712007864) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 3473779) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200686117051) (lf 16107913306) (lf 140200686117051) (lf 140200686117051)) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 141304358969537) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 141302345490653)) (node (node (lf 2214830101) (lf 3440927) (lf 2214830101) (lf 2214830101)) (node (lf 30239992635415) (lf 1966225) (lf 30239992635415) (lf 30239992635415)) (lf 100344827939109294114947140) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3342661) (lf 11208532131) (lf 11208532131)) (node (lf 11584834533905444192282) (lf 128655075131446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14765695124) (lf 9298226494919463764140))) (node (node (node (lf 9887797121271134814212) (lf 70926889361469) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 3473789) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (lf 123709890928845)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 14228185172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 14832607389) (lf 3408169) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 15033171992) (lf 35737953558581) (lf 35737953558581)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 95119098552483) (lf 3375445) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311925) (lf 138550948364346) (lf 68723839311925) (lf 68723839311925)) (lf 5839167561) (lf 140203907735783))) (node (node (node (lf 1433745) (lf 2089087) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 1089560) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3178765) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 16912449543) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754491495030974873608) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3277107) (lf 14966595743) (lf 14966595743)) (node (lf 35737953443865) (lf 123156577386536) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 58830516477995)) (node (node (lf 30239321546787) (lf 3342687) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557138589) (lf 14630469704) (lf 106115557138589) (lf 106115557138589)) (lf 6510157849) (lf 141303419363565))))) (node (node (node (node (node (lf 286727) (lf 132507192074417) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 3391845) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100905971869) (lf 1966152) (lf 139100905971869) (lf 139100905971869)) (lf 52233044189267)) (node (node (lf 1433759) (lf 1720445434923434046) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 12214255621) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 1677893641) (lf 3326221) (lf 1677893641) (lf 1677893641)) (node (lf 3691421747) (lf 1187864) (lf 3691421747) (lf 3691421747)) (lf 50033081278531) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3506485) (lf 14966579351) (lf 14966579351)) (node (lf 94300641436780481642561560) (lf 136350717116456) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 123709085573325) (lf 1071986469458493610))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 3178861) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (lf 14967070875)) (node (node (lf 1812127763) (lf 70927023808609) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 15435874309) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 14362484822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 864779649745649808) (lf 3277119) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (lf 102157552558725185994768402) (lf 130307900350637))) (node (node (node (lf 40134926082057) (lf 2072763) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 3424633) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117023) (lf 126458870415456) (lf 140200686117023) (lf 140200686117023)) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 141304224751841) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 1105944) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 141302345474257)) (node (node (lf 6241624093) (lf 3359011) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579116744491030) (lf 17046683665) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432133) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3293515) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026805) (lf 105565599039546) (lf 35738222026805) (lf 35738222026805)) (lf 5839052823) (lf 61030076833839))) (node (node (node (lf 1679533) (lf 14020102025498287898684) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 3408255) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 96718788228421268288241712) (lf 139653412798566) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139103053717709)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215841098488869093392) (lf 15033491552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 16643981336) (lf 35737953558553) (lf 35737953558553)) (lf 7449862223) (lf 1117020816129425576)) (node (node (lf 125906229436579) (lf 3178841) (lf 125906229436579) (lf 125906229436579)) (node (lf 95507501207548606221221916) (lf 119859653066816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6510272537) (lf 131407411994831)))) (node (node (node (node (lf 548899) (lf 132507057856721) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 3539301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298023808194401632412) (lf 117661971955796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 51133398278171)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 589829) (lf 3288703013) (lf 3288703013)) (lf 141300197630113) (lf 123710025195727)) (node (node (lf 50029725442067) (lf 3260687) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959873587) (lf 12080783412) (lf 3959873587) (lf 3959873587)) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 35736342749209) (lf 3424567) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 102266661453876) (lf 106115288719529) (lf 106115288719529)) (lf 1008921229322190992) (lf 59930565189677))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 3285391) (lf 1384489) (lf 1384489)) (node (lf 69823216705567) (lf 136353804124246) (lf 69823216705567) (lf 69823216705567)) (lf 53332555817045)) (node (node (lf 82814444134824463330082835) (lf 70926889590849) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 1966085) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 15301640209) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 130857454854310)) (node (node (lf 2885984291) (lf 3440961) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115755) (lf 12214403126) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029) (lf 139104396091597))) (node (node (node (lf 368657) (lf 1925339) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 3539321) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 123709890978005)) (node (node (lf 99516339626131) (lf 141304224555201) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 12080701492) (lf 16040468655) (lf 16040468655)) (lf 1026932878448541828) (lf 1153045214564941984)) (node (node (lf 12684861595) (lf 3227941) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 12214255640) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 29140078370853) (lf 3408207) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (lf 122609976533143) (lf 69826438291503))) (node (node (node (lf 647185) (lf 17249050813) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 3539327) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691421881) (lf 139653681234026) (lf 106115691421881) (lf 106115691421881)) (lf 9298154428528259072156)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 15436144742) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 57731139264549)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 100066832859176) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 61030211084387)) (node (node (lf 125906229502117) (lf 3440987) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187741) (lf 128655746220096) (lf 106115557187741) (lf 106115557187741)) (lf 6510256201) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597573) (lf 141303419314353) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 3457383) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244535) (lf 126458065109076) (lf 35738356244535) (lf 35738356244535)) (lf 12765570287955625001034)) (node (node (lf 1319057) (lf 17114718431) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 14362001413) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 140202833862871)) (node (node (lf 50031738707987) (lf 3522835) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 12483436602) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 53328528777241) (lf 3359035) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 73735) (lf 17181909224) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 3359091) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405495) (lf 125358956118106) (lf 106115691405495) (lf 106115691405495)) (lf 51133398294605)) (node (node (lf 84672462880915) (lf 141304359002361) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 6510321697)) (node (node (lf 1946378261) (lf 3440925) (lf 1946378261) (lf 1946378261)) (node (lf 103366241058964) (lf 15704342545) (lf 103366241058964) (lf 103366241058964)) (lf 6241755205) (lf 1908841)) (node (node (lf 3422904355) (lf 3490115) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455804051482) (lf 123157516910646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12544200348022960848916) (lf 9298240007368016167116))) (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751483038) (lf 16107995236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 121510733455565)) (node (node (lf 810733704834072708) (lf 141303419248833) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226791) (lf 589831) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 6913040483)) (node (node (lf 14832378013) (lf 3227943) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 14227767320) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 132506789404841)) (node (node (lf 88253503491431971867082756) (lf 3227987) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 128655343566906) (lf 68723570860061) (lf 68723570860061)) (lf 122060220711062) (lf 140203907735787))) (node (node (node (lf 647199) (lf 141304224653533) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 139269) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115691389089) (lf 138555109113976) (lf 106115691389089) (lf 106115691389089)) (lf 53332690034767)) (node (node (lf 819742003734659206) (lf 3482023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030833321) (lf 1966215) (lf 132503030833321) (lf 132503030833321)) (lf 5436416069) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3244337) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 116559507521576) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 59930565173291)) (node (node (lf 8412526040113556504708) (lf 3342685) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021037) (lf 139650862661696) (lf 139100906021037) (lf 139100906021037)) (lf 5704851481) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 3359083) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356211743) (lf 138552693194836) (lf 35738356211743) (lf 35738356211743)) (lf 12765570287405265141786)) (node (node (lf 1543675923) (lf 2105473) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 15033171973) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 1187912) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 13208337187768711561254)) (node (node (lf 87046200935750735069642768) (lf 3522875) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1116998273120780468) (lf 126455917625396) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 140754200363192) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 3539315) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372719) (lf 136354072559706) (lf 106115691372719) (lf 106115691372719)) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 141304358904033) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 139271) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 4093911069) (lf 3522847) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947558) (lf 16643981329) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 66527500755017)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (node (lf 12685107371) (lf 16107618358) (lf 12685107371) (lf 12685107371)) (lf 14295793812) (lf 9298240007367613317292))) (node (node (node (lf 1286289) (lf 68726792364093) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (node (lf 70922862583857) (lf 128658296356966) (lf 70922862583857) (lf 70922862583857)) (lf 139103322218709)) (node (node (lf 30238247673875) (lf 9482770506746634698944) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 14362001415) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 3424553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 15301640216) (lf 31339772813353) (lf 31339772813353)) (lf 6375989323) (lf 136904835899561)) (node (node (lf 99517145063587) (lf 3391829) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311917) (lf 139650460008506) (lf 68723839311917) (lf 68723839311917)) (lf 8120885333) (lf 132507192058063))) (node (node (node (lf 1695889) (lf 70927023726655) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 11274616837) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744801) (lf 69825498701903)) (node (node (lf 13745439023113) (lf 3195149) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 16912539772) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3375413) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023593) (lf 125355600674856) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 56627600613411) (lf 3490145) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472885) (lf 15033172040) (lf 139101174472885) (lf 139101174472885)) (lf 8120967193) (lf 132507192107217))))) (node (node (node (node (node (lf 548871) (lf 141303419363505) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 3424613) (lf 56628540203047) (lf 56628540203047)) (node (lf 7084401006900703232156) (lf 16643981384) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52233044189259)) (node (node (lf 1695903) (lf 1720445434923302974) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 12482723845) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 3825410069) (lf 3162383) (lf 3825410069) (lf 3825410069)) (node (lf 3959857203) (lf 11274616849) (lf 3959857203) (lf 3959857203)) (lf 58829174300739) (lf 129757943210180)) (node (node (lf 14966841503) (lf 3522869) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 138549740404776) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595533) (lf 1941613))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 3309933) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 126458199326806) (lf 34638576148511) (lf 34638576148511)) (lf 14698504347)) (node (node (lf 5570224147) (lf 70927023808577) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 15436128358) (lf 15906250925) (lf 15906250925)) (lf 97322144410151951708749891) (lf 9371954918371161129118)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 14630469649) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173263995074) (lf 128108608413863)) (node (node (lf 1008894837821505680) (lf 3350935) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638710399019) (lf 139650057355316) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 756683911430455428) (lf 2089195) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716705222823) (lf 3449251) (lf 101716705222823) (lf 101716705222823)) (node (lf 105015911309487) (lf 128657893703776) (lf 105015911309487) (lf 105015911309487)) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 141304224751809) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 11274616839) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 123709890896033)) (node (node (lf 85837127663781805736280084) (lf 3457315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091751) (lf 17046839422) (lf 105015777091751) (lf 105015777091751)) (lf 14832771277) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 3342667) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026797) (lf 12482838586) (lf 35738222026797) (lf 35738222026797)) (lf 52232641470487) (lf 69826438324303))) (node (node (node (lf 918828892453732484) (lf 1711436585126035516) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 3441023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 96718788228421268288241696) (lf 16108044394) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139103053717661)) (node (node (lf 47832447049751) (lf 3227907) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215908654132681342992) (lf 15301640199) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023607) (lf 16912449560) (lf 66524816023607) (lf 66524816023607)) (lf 100949364644900102929465414) (lf 1117024664621465768)) (node (node (lf 99517413531813) (lf 3342681) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714830349899919622172) (lf 123158187999296) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8120885321) (lf 131407411994799)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 3359079) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298010295745849426076) (lf 119860995244116) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232909905995)) (node (node (lf 270353) (lf 17249067231) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 1089608) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 140202833862875)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 12214255633) (lf 3691405347) (lf 3691405347)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 3473719) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 105565196386356) (lf 136902151184567) (lf 136902151184567)) (lf 1080978823360118928) (lf 68726792478797))) (node (node (node (lf 1220741) (lf 70926621024313) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 3309935) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 138552827412566) (lf 69823216672815) (lf 69823216672815)) (lf 53332555817037)) (node (node (lf 10134659219) (lf 70926889394241) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 1966213) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 111063963566275) (lf 6510338141)) (node (node (lf 981886983952629915) (lf 3195163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524836) (lf 15302008932) (lf 103366442524836) (lf 103366442524836)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 6644080675) (lf 3522881) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115739) (lf 116560447045686) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981) (lf 139104396091565))) (node (node (node (lf 630801) (lf 1925307) (lf 630801) (lf 630801)) (node (lf 128105521225897) (lf 3187075) (lf 128105521225897) (lf 128105521225897)) (node (lf 7084410014100092207262) (lf 139653010145376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 141303956250849) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 12214255623) (lf 11745452199) (lf 11745452199)) (lf 1026937276495052932) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3309861) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168998) (lf 12482723864) (lf 104465954168998) (lf 104465954168998)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 55528357437477) (lf 3178833) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (lf 14899929286) (lf 13503516619794991923246))) (node (node (node (lf 253959) (lf 16980484317) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 3178881) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691421857) (lf 16644964472) (lf 106115691421857) (lf 106115691421857)) (lf 9298167940976408625308)) (node (node (lf 118208171532435) (lf 3350935) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 15704342535) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177349128326) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3522861) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 102265856147496) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 6641602578041397330052) (lf 3490139) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472891) (lf 16107700288) (lf 139101174472891) (lf 139101174472891)) (lf 8120967253) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204359) (lf 132506789224625) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244511) (lf 128657088397396) (lf 35738356244511) (lf 35738356244511)) (lf 12765570287955625000986)) (node (node (lf 1450129) (lf 17114718399) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 14362386518) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 123710025162911)) (node (node (lf 10404224882845128286226) (lf 3178773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 92484965266054652776169490) (lf 12885426193) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 3391803) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 119858847760436) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443) (lf 13429720636300764741676))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 3391859) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405487) (lf 126458467762266) (lf 106115691405487) (lf 106115691405487)) (lf 68725718605909)) (node (node (lf 1220629) (lf 141304358969585) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 106390194929471084095471648)) (node (node (lf 4093878299) (lf 3490077) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 15704662122) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 6644129827) (lf 3178821) (lf 6644129827) (lf 6644129827)) (node (lf 11584834534455803985946) (lf 125356540198966) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330671253) (lf 9298240007368016167084))) (node (node (node (lf 630813) (lf 70926889492573) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371810785588483047582) (lf 136354743648356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 139103053766869)) (node (node (lf 954848892909928580) (lf 9482770506747171700960) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452263) (lf 1105992) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 12684861589) (lf 3309863) (lf 12684861589) (lf 12684861589)) (node (lf 104465886920854) (lf 14362001432) (lf 104465886920854) (lf 104465886920854)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 88255274378863047984037892) (lf 3277139) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 16107651130) (lf 35738221977645) (lf 35738221977645)) (lf 122060220711062) (lf 132507192090831))) (node (node (node (lf 9961593105864873607174) (lf 141304224522429) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 1187973) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197744825) (lf 139654620758136) (lf 141300197744825) (lf 141300197744825)) (lf 69825498701915)) (node (node (lf 963857191810515078) (lf 3547567) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607917) (lf 16643981319) (lf 132504104607917) (lf 132504104607917)) (lf 7047028805) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3260721) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 117659019165736) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 59930564976683)) (node (node (lf 8412526040113757855876) (lf 3277151) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021021) (lf 14227767368) (lf 139100906021021) (lf 139100906021021)) (lf 8120868889) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 3391851) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956087) (lf 139652204838996) (lf 69823350956087) (lf 69823350956087)) (lf 14967087323)) (node (node (lf 1812111379) (lf 70927023841401) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 15033475168) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 140202699612375)) (node (node (lf 120407194837147) (lf 3293461) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 14227767313) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 13208364209916567142438)) (node (node (lf 123705863954589) (lf 3277117) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116994424628740264) (lf 128654940913716) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 3252619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691372703) (lf 138553095848026) (lf 106115691372703) (lf 106115691372703)) (lf 68725987057749)) (node (node (lf 29139004465171) (lf 141304358904001) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468971) (lf 1187847) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 141302345490641)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835947542) (lf 16644186232) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 11476983971) (lf 3375433) (lf 11476983971) (lf 11476983971)) (node (lf 12819325083) (lf 136351656640566) (lf 12819325083) (lf 12819325083)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 1679505) (lf 1711438235534458972) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 3539325) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738221944865) (lf 16108011622) (lf 35738221944865) (lf 35738221944865)) (lf 123709890928797)) (node (node (lf 47830433718291) (lf 3162371) (lf 47830433718291) (lf 47830433718291)) (node (lf 26941189365801) (lf 14362402902) (lf 26941189365801) (lf 26941189365801)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 1302559) (lf 3457321) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 15435874328) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 125905424130211) (lf 3424597) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311901) (lf 12885491776) (lf 68723839311901) (lf 68723839311901)) (lf 5839167513) (lf 132507192058031))) (node (node (node (lf 1302663) (lf 70927023595583) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 11275378728) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171377) (lf 69825498701855)) (node (node (lf 1677910037) (lf 3244301) (lf 1677910037) (lf 1677910037)) (node (lf 8855301943827497320592) (lf 17046683655) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033081294923) (lf 130307766132933)) (node (node (lf 12819095707) (lf 3391797) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023577) (lf 126455112319016) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 30239724216359) (lf 3514795) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472877) (lf 15301640264) (lf 139101174472877) (lf 139101174472877)) (lf 8120770585) (lf 132507192107185))))) (node (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 3457381) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808194401697964) (lf 16912449608) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52233044189211)) (node (node (lf 1695919) (lf 14093889002892771967038) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 12885426181) (lf 4094009387) (lf 4094009387)) (lf 106115288670369) (lf 105784551419033653416149022)) (node (node (lf 84626873552489231146975240) (lf 3211535) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187619) (lf 11275477032) (lf 3557187619) (lf 3557187619)) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 8191210140627843104918) (lf 3359031) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 139649252048936) (lf 101717107974313) (lf 101717107974313)) (lf 132506252353743) (lf 68726792478821))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 3342701) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705591) (lf 128657222615126) (lf 69823216705591) (lf 69823216705591)) (lf 999920078253801626)) (node (node (lf 3422773267) (lf 70927023611969) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 15704342533) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 9371954918370892693662)) (node (node (lf 120409073901723) (lf 3424537) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 15033171985) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 131407143297191)) (node (node (lf 1335331) (lf 3375425) (lf 1335331) (lf 1335331)) (node (lf 34638710399003) (lf 102266795671606) (lf 34638710399003) (lf 34638710399003)) (lf 6241820755) (lf 132507057823949))) (node (node (node (lf 79174032212100) (lf 2089179) (lf 79174032212100) (lf 79174032212100)) (node (lf 128104984289447) (lf 3473785) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309471) (lf 16107962464) (lf 105015911309471) (lf 105015911309471)) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 141304224686305) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 11275395112) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 1153045214564942032)) (node (node (lf 10805813403) (lf 3522851) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 11274616856) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 66527500509225)) (node (node (lf 29140078338083) (lf 3490125) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222026781) (lf 116560715481146) (lf 35738222026781) (lf 35738222026781)) (lf 52232641372183) (lf 69826438324271))) (node (node (node (lf 253969) (lf 17249050861) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 3473791) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 96718788228421268019740704) (lf 136355146301546) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8265136760400524181660)) (node (node (lf 84022336846697872777953286) (lf 3260675) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 15301927012) (lf 106114751783085) (lf 106114751783085)) (lf 127008023044291) (lf 1876069)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 17046683672) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 1117024664621449384)) (node (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187765) (lf 125357211287616) (lf 106115557187765) (lf 106115557187765)) (lf 5839069209) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 3408231) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808193998979228) (lf 123159530176596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52232909905947)) (node (node (lf 401425) (lf 17249067199) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 14227767301) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 123710025195679)) (node (node (lf 32437673615379) (lf 3326223) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691405331) (lf 12215001142) (lf 3691405331) (lf 3691405331)) (lf 113813212455107) (lf 1892455)) (node (node (lf 53330676293663) (lf 3522871) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297257) (lf 12080185396) (lf 136901614297257) (lf 136901614297257)) (lf 1080987069898653840) (lf 68726792478765))) (node (node (node (lf 1351813) (lf 1693423836756508728) (lf 1351813) (lf 1351813)) (node (lf 57727112241189) (lf 3342703) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672799) (lf 139652339056726) (lf 69823216672799) (lf 69823216672799)) (lf 68725987057755)) (node (node (lf 10403094675) (lf 70926620958785) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 16643981317) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 8657838175)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 103366442524820) (lf 15435874321) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 127558852591782)) (node (node (lf 2886000675) (lf 3547567) (lf 2886000675) (lf 2886000675)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (lf 46734814781461) (lf 139104127590605))) (node (node (node (lf 368645) (lf 1794235) (lf 368645) (lf 368645)) (node (lf 6789194545579406164104) (lf 3219847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371810785588751548590) (lf 126459138850916) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 139103322218715)) (node (node (lf 117110136283283) (lf 141303956250817) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 12482723847) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 1153045214564843680)) (node (node (lf 10805813397) (lf 3162407) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168982) (lf 12885426200) (lf 104465954168982) (lf 104465954168982)) (lf 8707854109071898132676) (lf 128108608659625)) (node (node (lf 55528894308389) (lf 3211601) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (lf 14899929238) (lf 13503584176538449985582))) (node (node (node (lf 647175) (lf 16980484285) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 3244417) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197744829) (lf 16913399932) (lf 141300197744829) (lf 141300197744829)) (lf 1826911)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 15704580202) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575395639430) (lf 59930430971941)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 105564391079976) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 136352327729216) (lf 103916399665325) (lf 103916399665325)) (lf 6510256153) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 3539303) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956091) (lf 16107864148) (lf 69823350956091) (lf 69823350956091)) (lf 12765570287955624935450)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 14630469637) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 140202833862863)) (node (node (lf 10404368998033204142098) (lf 3195157) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 12886089792) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 13208364209916567371846)) (node (node (lf 53330676293657) (lf 3440955) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 123157382692916) (lf 136902151184553) (lf 136902151184553)) (lf 5704933395) (lf 13429788191944845393964))) (node (node (node (lf 319495) (lf 17181909176) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 3424627) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405471) (lf 128657491050586) (lf 106115691405471) (lf 106115691405471)) (lf 51133398294557)) (node (node (lf 15944596496403) (lf 141304358969569) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 123710025212113)) (node (node (lf 6241361947) (lf 3522845) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 1966097) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 87650737709102135901454371) (lf 3227973) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584825526706189451290) (lf 126456051843126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14765695172) (lf 9298240007368015970476))) (node (node (node (lf 630829) (lf 70926889492541) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371806279240076607646) (lf 138553766936676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 121510733455517)) (node (node (lf 954862087049461892) (lf 9482770506747171700928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16040583343) (lf 14227767303) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 6778806339)) (node (node (lf 14832345237) (lf 3375401) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 14630469656) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 136905372803301)) (node (node (lf 88255274414894044026257412) (lf 3342675) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977629) (lf 136351925076026) (lf 35738221977629) (lf 35738221977629)) (lf 6510272597) (lf 132507192090799))) (node (node (node (lf 1302673) (lf 1153060608667254972) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 196613) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691323553) (lf 139654889193596) (lf 106115691323553) (lf 106115691323553)) (lf 53332690034719)) (node (node (lf 963870386419851398) (lf 3383707) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132504104607913) (lf 16644104312) (lf 132504104607913) (lf 132504104607913)) (lf 4899512329) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 119858042454056) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 14362001480) (lf 106115557138605) (lf 106115557138605)) (lf 8120967241) (lf 132507192107241)))) (node (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 3441003) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956079) (lf 119861129461846) (lf 69823350956079) (lf 69823350956079)) (lf 14832853147)) (node (node (lf 3422724115) (lf 70927023841377) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 15301640197) (lf 15906218155) (lf 15906218155)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 14228267092) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 123708011454623) (lf 3309885) (lf 123708011454623) (lf 123708011454623)) (node (lf 1116998273120780456) (lf 16107601972) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 3375481) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117047) (lf 139652607492186) (lf 140200686117047) (lf 140200686117047)) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 141304358772929) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 123710025113761)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (node (lf 11437233557518980268054) (lf 16912449553) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738507) (lf 57731273269289)) (node (node (lf 93469629776035) (lf 3162443) (lf 93469629776035) (lf 93469629776035)) (node (lf 855787295844155546) (lf 138550679928886) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172) (lf 69826438324327))) (node (node (node (lf 1417373) (lf 1711438235534458940) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 3359103) (lf 58827831894059) (lf 58827831894059)) (node (lf 70922862567473) (lf 136354877866086) (lf 70922862567473) (lf 70922862567473)) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 14630469639) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 2214846491) (lf 3522857) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 15704342552) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 1117024664621465828)) (node (node (lf 99517413499043) (lf 3424599) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810925) (lf 116561118134336) (lf 68723570810925) (lf 68723570810925)) (lf 6510272585) (lf 140203907735759))) (node (node (node (lf 1433735) (lf 69826438225983) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 12080021509) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171361) (lf 69825364451415)) (node (node (lf 3825410071) (lf 3260685) (lf 3825410071) (lf 3825410071)) (node (lf 8855301943827497287824) (lf 17046757502) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50032947060803) (lf 130307766132901)) (node (node (lf 14966579355) (lf 3424565) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 128654135607336) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412365) (lf 13355929156955920744490)) (node (node (lf 56628003282983) (lf 3260771) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472861) (lf 15435874376) (lf 139101174472861) (lf 139101174472861)) (lf 12691792315561036808216) (lf 141303419363561))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd440e4e4b872a20d247cc0590a16133c47c4cb999721bd2724c21d0e61391e10e872e9c8b231c59c4d2b882e34aa4d6ca6b08ca23d647a89ac9c871efc38b4e4191822ce271fc679110138f64678b389c770c2c19e4c87990e281271cc389065938de26c871a9c6b1efc38c4e33896e1bca718c59b11bd38be284861a9c5b1e1c4324e2b81c638a6209833c9c4f22ac7114e25918e21da711c78710bd3886100871a91c3293c4704ca5832e11a2471c8e3096a3292650cca100e9387e148828b08d13876181833c9c371efc6e44e1981820c7270bc3c308c938561b8830507860c6a709c8f900b13846337888a9c1f1d0464ec4b90de5237e46f8c9c9c1b10fc24a4e0b87b222ac4304e09818a0c72703c0750f9a24344fb8a2c9c0b097413086150c26043408985090a02326a4dfcd0f0de9133e52689be881312a429e84ce880f102402f84069c071b4c36a8c5f0fa2319a700c86114a223dc52f8c8e9bff0c7c19083570782125a6c6c5891b1937f610b82569a370ffc68d4dfb8a8e150c3824df98fba086c3954df787160d326fac1a10cc21b2a6e7c4e91b9d37ce08e86269be315242644def89ce37b439485d50fba1f6c07880889bdb007c27387290e5e1f741104deb8a92133a6f4c7dd103d379e04980970d9e2ca26f2cc090e8a31626f1cddd18a53786399802f00622a343a287091541377e1818305174e21245e04ddd98061d145c04ddb9bb22ffc3a28b7c9bb31cdc39c8b709baf05d40c084929bab15cc2b3881e9437219452888f7143628cc3bd860d105136fe3ec872892fb36fc4be4dd38d221b1a6d5ca47105d26164c28dab105d374610b83509b9f1f6c3944dcd884e35fa6e5caa70f0e2a7a6e4c41d1105371e1ab88369b8b0d5c41d4dc390ba37066858a509b7f29544ac4dbd8cf236e26ddca61140136e620e88848047009c01182010e7e08e24efca4513bd32f665e82389b6f28345004db58e661d443ab8db39546340c54f4db180ea10c44858a2b134536be0f487590e0d36b626c87168aaf07a43ac87990e0d15562aa85569aab0e446aa4d238722348a6d5c8f5149536a61f3832c9b4f0e4417b848c921f27e4476c07511da243a6d2c3cf0765368e6ca88809b43129c2764d9f8f9222026cec303063d366e1c488389b331e9c032495f91ea257a4adca4512b5365e4428d959a1628026c9cd8910c1364665e871a9a0700a40138d029b1f1eac3d6814f00c936363d388209acf1eac6b34d8b887e34a26c4cc8712fd361e36987169b0b1b4c38d4d8388660d3a6c0c2170e5535fe33c88849afb280c4ac4d7b8aee207a6bcc2d3011135de3ab88329aeb1d444194d738d061f144454d71871220da6b7cd6b1351155e2ab88809adb0e4c41b4d6b94aa25f26b4c6890b9d280e52a8a029acf1eb40324d65992a255a494c9fd1251358e3df871e9ac3261c53089a69abf23c4521492b949a24aa6aec18508a9356e44285631105241e03a8117120e24b6527892c9ab3143c2564d579a1a22126aac2f70929354e509871a9aa3131c0324d4f87120d3a4aec3c910c123ce479895c9a9b20a44bd8a611465352e26085b68f631ec40324d498eaa351e1cb88349a8b06ec13c4d4390c235065208d3f94aa294a69ec8d1106534ee4458d399a1625ea69bc6950b9d34d61c988349a6722d44194d31992a25ea697c8ef141d34b64518d2b8cea2212694c385069d349e34985ce9a0334044ae4d258d3e1752691c2f7092d34863de872a9a3f0f0c1d84d1d91ea261268dc3fd00c934665208a5512fa0c7a68bc38706a13456462883693b729544ed4d13872a20e2688c6f71a1f281c4c04d0d947e342e5308a5e9a13283451f4d078c5e2182682c4d70e2d340e36986f69a0328c45234953947a254a67fc38d106933f61d8899391ee264a67dc027004a0c7a67cc38d106d33de1c988cf106926ee51e89ba99eb1b6c4144cb7996e25f2679c593151d33c61c4835099df1d44676c8cd106533ae49889679456259a674c305079e0c6a673c89d105d33964bd8a0d94c22832671c4b90ded338636986f499bf22dc41b4cdd819e16e266dc3f700c933662c9882899af0c0c52f8a6511ee23c44bd89a713160c7423280f906793356158826299a726fc52689b499a31c24383854b0f520192667c7090e0e152c2644cc18aee3302666c7e90aee0222665c89d1105332636a87870ef5331e36a8787197e1dec662ca511987298450d4cc185ae022265fc3d91142217a65eca0d197729844ab4cb9940632de52a8a40996b2d640628b9699670cec38c8cb1931a284e5188a12995f080c1028c8b99160032503c8f3140d32b60e78b789957038c19e4ca984020cea653c8ef12fa0c72652c8e10019328e38587050eb607b2650c907193f016447dc8e311f5327646e800c9937003402c88dd149a23e264cc33b192f28fc64aca61130d324e4df8a4d1399324647b84d9141a1c5a647c427110532361ec885e991701d44708a4f120d32264838074990f23c452b4c7f842e1cba63ecc7f18f932161b88ba898ff31fc64281e917520dec5b54c8598fe0da41b281e916dd320e6418c210bee2fda641c5e10bca2fea640cbab0bca2eba63fc357065a31f663d8ba906e22e2263dc35f06ca2e3263ccc7918f6302c2f08c0e98f717b42ed8c2098f3306461585d71891) (ReplayFast.packedGroup 6 0x1a442e64eeb89c61732774c51d095936662cc8c0c8b8f171c19f47b58f5236623d9c7b300c61ed2773c6f50df61b5c25e4ee5919e305a771c21706993b86185842707653b7e64788831dbb105c5d44edb843a0d52228c181030a173a227c4510106113a76cc82500ee220a76bc71d1423284476aca451da729944414ed189d615a42bb881a9d9f111c6604ecd996e0c6a765c6650cc60192764c65f0cc20192763c06100c61012762c18508a53b0e39a882f1a121c6a760c331065a055406a4ebf908e213c5ed4ebd987e21245e54ebb97a60f245f54ccf999e3ae601887089d6f151c2c54eb5915a3a1a759c3611d630c2c209833a9c971d747254eaf946a20a2659c6db19653ab60ee87069d5706042e74ea98402017438b4ea7916a35d26bcc03f1af13a9601680310b753a865e38bc50bd62f3274bc30506062e9a66cc4b919b21bcc5038a389d27151440e4e51839e39446dd4e838da61b5462d4d7d9afa08e2482ca4d12093946687831a9bcf12a42904b238e2e36dc3794b13860a0c6a02eccb10675016e333805b0caa2c7c02e864f1ca1281652b886480b7199c02e805b0c962812587c78710b9016e34e805a93bb29144ee4a059652178c5814927948a281202ec05d1082199a03dca45124d01de74b8a6680bb199c34e8b4100ba226c6f3889f00f5017603b8b0f16822c8c7528b3d0cce1a7431485cf01b201745898b0a966b22e441b4b31883a29d2589c84b109e2cd4589807b079e380421387bf14ea2ce45988b171c7b233c6ba4abf873220e202ec66700ba192c5948ea5167a1a745918077160601ec5878ea10b9e03645a08b39157e2d164678d6c957f2c3c58b819706c6213c58983c9061611946b0833c80bb1a747528b3d00b7025c049805b00ba3a0c3364a7586063a1c1ac8e9e80ef3a9459e869d1d262c8c7528b3d0cce1a7402d805d0c5219b42e785cd01de38f403b807b908e2d1203cc757107101de5a0887916062ca458b819700f201dc55f807b1d4e29d441b883911b61d74276801f04460d34427845294eb016c53a8abf00f60e240698da10b753a9e43c8b1700f201dc53a8abf09ce008410e884f1626114c4ae83c9082e0d34529835714aa331271ec38d1c7a20da752c667160617ec2fa8b290c962c7a750c4271d413a8e36d87bf1ccd3a864278b129d3f295c4c5833c931f26bc4c74e9794261c5a737c7171c8b134c2e6486d83d2093a333c69d012e024c02d805d10da199c3358e450d9d21b64368b3d1d2e196c7374e4d9a1a2202720ce81110921b674b886d107a2d12436ce411d2e21e441f886d1672025c04a807900f635d47264e419c823a5a74ece5d11013a6e108872a9d3335044174e9780b60174334869d1d262cf458d8e958bfa2c0a749c09701263a0e74186ce9d1f10441a64e898e9a1caa743c3d910c13a0e4668b389d0334344174e7d8162173a73cc4171105398636a86f49213242403a4e5f8e961c1272bc7bd1039394e731833c93f727f44fd4d91816a16ea662c9a908c932ee662877c965b1314382872109592c1e3c2870694bf0f3c43048f7838238e2477c8ef14a6217234ec69d16462c0c2f38b1a91e320a411c8cbb14651a7672f869d168a39f45a08e57161e23c444d889d11422cf459c8b1710661d743a88d6d106e1ccc3ab8b0716622c6c5858357165a080436981cf160639e402185d10472134c6c848f19d0623c447b8837167923de7418e57161e1a7473e8b41168a19bc3148e8111ed23c67418e570d3a39f45a08b451cbe19bc314835711e22cf447bcb39012e02547298733105e28fc52088f711de297c529888110ba1ef43c2881c9ca7025c04a8e8e91e32c3c4198e530ba2134c73088f11b723a1c58b8393161523c63998a6511e2284459c875d0ea22c1c5988e218da63882729c8331ca639e2743c30306ae025404988851b72104458b8493072e0f045838861039e297468e831a9d071a7403d80771d053a061b58b029caf1a745a28e7d168219bc3148e81167a227474383571cae2c5c74480950126125424b841107822214748cdc110c13a1e7438b390d3a39f45a08e81167a2d1444e866f0c52025c04a8ce70e663a24747c821103e1e143de8e8d90ba3a2e6e088809d133a0459e86b91cdf39bc5944e8796721a7473e8b411d022cf45a2889d0cde18a404b809500f601dc51f8a4111ee23bc52f8a53110221743de8785103a3a0e35c8e829d032c0c74088370d722ca4742c5f916353a0634e8b451cfa2d04337862900f601dc1c68389071e2c5c5858b0711420f644308a5114ae23dc4788a5f140a22043de8b391d022334741c61d0d493a0604b809510661ccc3a8881d0eae2cc43c28dbb165939fe4af823c9cfb397c03d80770caa196c3524e7b8db61c5a73cc077157e017453a80f3003a02b426585ba9cef0c0c18d4e4f89a6393a73ac0b51ce139ce06783328d3b016c02e86930d3a20f43344e71895e16ea6ddc1cf19c1261e6dd89869cdf17dc58d4e6d8f7a2202735c7850de539a6062831e9ccf080438c4e5f9cbe2c7a697c20110521c646978a349ccb0cec731ca65131729144c54e5f9cbe2c0a730ce531659397e2f98b1a9cbb299472dca45142139660e7831b1a1e338a72bc37d160539560e783229ca71d5c59c4e518bae2ca2727c7bd0e2d36f64538dbc9c9b)) (q (ReplayFast.packedGroup 6 0x30da575ce5115d53abe20b8427175139464428add1db92bee57d8e2198d61e1c62c4aff95ba2eea57dcc6b15ce316257bce8315e71e1c3794aef98d631645f983c91c452bae5e18db9174d2b9e36a86f295c731943c38c52805f00bc75c4add884e221256ccc59170e318c7108bc095ab020c3534acb830603d2563cac7159617dc2fe8b5895972fec2fd8b50958f31245b185f9180929866418a6095872b0c5b58363168d2b0e1bc836116952ae66208aad8bf62d6a552cc410c5e30ca550cbb5149a2e2253ecb5701c62ec2518ca3114fa217254eca950cd216da54ac5bb02ae16da540c0ef069d29f642f83cf172e18bc5ca4a4580362912530cc491856178c5b14a5580c204a2527c041007e1cc2519c1bb146529360e78ce8948b033c51ec331065e0a9c0f74a319462217251dc30506da073c18d4a3988260d842314a37832e0de42344a33853607b2518cbcd0c5e2f2a515c1cd19c127fe39c8e5093fb227c71f4021955a00824fbca9513f927b654889f693d32ad44f649e7953a27a24f0cab113cd275e55c89e093ab2aa44eb49d3951a27524e8ca8113a5272e53c89d093932a944e549a59542272204aca7d134902260178f0480770b1404a402b805600ea023c02b008d006600c8088802f005c0444015802a0222010caf3004127f656e802093ef2b6401049ed95f600824f4cae30041279e57b802093c32bfc01049d795de00824eacad50041274e565802093a32b0c01049cb95d600824e4cae700412696563802080ff01fc010407d80fa0082020c041004100fe01f802081030204010403d807a008202cc9a500b100364d2800c80eb27dc03a48e993ee23a24e1c9f7138524764fb891c8dcb28ac37248ff945623fa475ca2b11d5239e51588e692eb28ac4ba493b947a24ea472ca3d11c9252e51e894a924328f44904919947a24624e0ca4f1381258e5278962922f293c48b4945949a25124d0ca4d134125865268960929f29344a7496d948a25b2252ca450949271e52a8eae936729544f4499594aa26524b5ca6112d5159653085649227298448949af94c2279a14bc9af052d24ce4d7893282e326bc0b84145935e0512055c9af0155266e4d7899a8a7327f429c493793fa24da486c9fd1219240e4fe8902936327f44f6497993fa278249aca31126906de51881b6905328ec414496d946e20a24b5ca331051251e51c88288dcb27fc37245a393aa168a4a2c9d10b45250e4eb85a29277274c2d145659392159249cc9cb0ac914e64e38538894b26c425249379366129218ac97906290a5e4b68296926b25ac14b41b7928a06da499c947036d244e4a181b682e324ec0b84911927205c20a2c9370289243649a8144921724cc0a240ab922602aa481c911015501d6486807491ff242c03a40599206016247ec8fd00b123ae47f8058801b23ac00648e991d20032473c8e700192396472800c9da31cec6014cd98daa336266bc35d19ad39663a28e5896471b4c5914def803237ba6f6c0191bd932be01b8cae9d9f010476848dd804e2372761c6d31d85358e36d8d629beb01047674d478eb6351a6ddc7391b7533364658df48b03010466640e9806a03a2172c08f05c90b8e04782e2833302340cc419b811a066a064c0250191075e01381d683a7009c0e941d5804e0752073c03501cd082601b8208840f00dc103420b806e082a270c03909c112fe01484be897b00a425e409181221602782c29b1e093bf61c98da8812b02547a44eb787223bf26f8c0971d6d36860208da09bd700c46f8458f806237aa275c04109d513be02084ee89db010427644cd806213322c6c0970b1d162e04b858a8603025c2c640d3805a034a06bc02d01ad035601680d485f7025417d42f9812a0be217fc09505fd068e04a8300808b024c0d1403b80760112023c03b008d33561418cd4834b024c0d24cc180823302079c03d01e503d601e80f481ef00f407b4227807e089a110c03f0441132601884c885fb025417e41f5805e07d2112c03f044908a601f8228844700fc11144cb8062132a268c03109a107ce01781f283df00bc0f741f1805e07c20f6c02f03d93be60498ef89bcf14f46f34ebd9d7e3af2204c03108113d2e3ad883891bb1b4c36e86df001a075446e8a4d12913d2614c82fc9e8f065c1b784649e8b018c2074f43919e3bda67ac4e90e6128d652a8a3519e93b5634886ce94873b545214f41975a0dac5a94f3f8af215ac40f4f3d903215b44104f3b9e46306279cc35d19553cde253872e944328c45104f358d5a2202799c31b12ff29144bf4f318cfe303250eca5514393cbe2fe8bf49e5b16243664ef19de23064793cf2717e93cae3cd879d00c9241648280749e530a7c13c4f278bfa2d4a792c69711313c8e2fb8bf49cf7136473d4f218bee303a78fc6411e3b0f844304f1b85860b0419d4f19885e3c5e33e88849e2b03041f0831c9e27050418e490180b227dc4804f118c5e3032778cee51de2351a787c8190a8e207a786c1a109253c2e3698c1091c3238400648fb80b223ec4b849b7947a26da784c2b505660cea783c0b506393c160dd81f29e0718bc42e4a5394aa294c42f4f0184061b7c38c4eff8f7e220277ec1e91b513bee33785cc9df305cc0a381a49def1d7441a4ef58eb620d2779c3c110bd3bc63ae8c169ddf302c2f48b529ddb) (ReplayFast.packedGroup 6 0x390c61a8d751871016e4a2805b0e6620cc62a87451809016e4a28aad207625645318d3911021efc81f87c5110a10a421581cf0daa016c4c0897b140e26bc37a86f70f121e2c3b68029095e41042db88370c523f1c7d586171aea0434821cb2f15d2328202dd03f11021ef4442842908560c14589831f079602d482085b91d4a16ec41b86650cc6016c76584cb094e3dac2e681830d4a15ac7e38d751ace207417a8be8a0832bd459d8c0516c601d4021897705ca08f281dc945155a40ec81fc357207b0dcc41b8b62a077073c36a83051ce93ebe7d78bb0955b2ff42fc8b5a928b0c142d285c106ea2ab433a8c33152e2c9436a81cf0e8620bc5208a031ad6271c37a86f706360c7c05087890f16127c1e689451c2540e60e78e74955b2ab43a190378e8e2ff2556c375060a16942e0882f148228fc5018d6b1a162214440842b08521f145568c3315be2c945fc86d5039e23fc4b586f7063e028425885a2955b0dd44178a411ad626cc5018aad06ea0c1436a81cf0dea0c6c3c2876d07820e9c43b86290c2d40d660485f916cd39d65018d6b0dee39d418f4e719ce21bda819c5f717f106de52081b7148d40c6370902f8b3e271a0dbca13060a1b6c4e385a10b3e40b438c87c31212239413081c3036d40b60ff81fb191540ae63a9029a04a3132813c3c3063940962fb8c08a0471efc726ce4d105d40863a38bfa9ff73fec563501f98e617dc603501d8bee2e3a80dc83f17d540660e08706a02f17dc5ff50158e121c14809c2a903d940466fd858aa01f16dc43b84c71a3540361e5900783960c6a7fdc59b10661d5c63788330eae3fec6389005987219d46234ffb90661d5c5cf88330eae311c419875718e20c1441b835710661d343ab87331ff629945318a6b12fe396c4ca88f519f620fc7f890050f7e3f3436d8e350e2e00dc26985cd0ba2060c3528551200e105c1e1831d16260ec41d9846303520ac4232808f014212840af8c8aa01716842cf81111915401e41b90071fbe40042fc90099f4e2d2a803cb710bf22d1a802cc01200717e45af500197ba0e345d54fff899e384a7fec5b90b6e02d437e831d078221da7fdc8811f861efc62e4ff9932e27ac70283b09fef221456e8417171233fc5c64fab910a3eac20b8be29feb17645fd4ff389b2300a7f8c74d1f2f1d5c62e459b8b3629847cb8fef98963e967d28c2c9fdb3f7c5df4feb91ea29aa7efcadd084e0d6c1008fde9fd31d5c6374f979f2e3f9e6268fe5985e177c6044fe38eae31c27cbcf971fc32e5c7d1cfa317253f7e7318f6c9fb71d5c5cf4f979ede0c147cb8c31184216647ed4fdd8eae1c1a7edc83f188a3f346218fd78e9a20ca7cbcf6f1f2e3f5a7ecc42719513e5e2ef85e317f20c142cc8f971f9a20cc3a68bfe9faf35dc6144fd58eae30a27e9c31d07663d1c2328131013a057c7e8c117019224644974fcf884e0cf27e6c6db0f7e271c7e5ca6311013f262bb84ea9f8f2bfc1c68bec9f8b20fc6004fc3907e31927e0c83f18b53efe3a687288bc331d462685e1185d3ef626284ac9f7715a42c5459b8b363ee66208c230bc62d6a2cdcf7f0b3629827dbc6f519121e2464f4fb5910a22043e287890f160f347d9c42b085232827cdc83f18cd166e2d28f6f0b3630bc6168b7515262b6c60f8b931a72073c1828be1107e309c36a8f9b14ca25fc4c5896d0b42167c7d98baf084e0d6c19d833d16260c7c0fc83cd11be245407e80c89f6733e45f04fad84723eb411e4f9b95ba22045d787bf18520e347d48c248b3716947cd8c3f152e2b7c5bb8b95187a34e40e7830517c620fc61b86d51f5629944bf898b12da166c2ce8faf1762109c1ad833b067a2c4c18f81f901c60f347d8c0c911ce246a7d7ccf917c53eb615988fb05c93eae56e888117621efc61c838d186a3ea63a888349f373e6c6258fa58bbe301a7cdcf9b172e3e8e2f18b489f3716641828fa50bc63e8c5c38f9b138e298c4428fa9082e3e9a7d1cb67060a34e47d38fa914ca3e8c4b64fa987463c127d3c837071a2d3a7d2c305189a20fc62286d5138e298c44087bf126b311c6ba8c42878b07341e282e104ba24d27d1c6d51f2d3e8644087bf173e3e7e3a88b9a9f3b044c64d4f9b8daa3e6641f8b7e9f2f20fc5af4f95923223f27c9c75118dd3e46213883f17713e3e51687cc9f1b1d446214f8b9882308c3388c329f13263c19d4f87860a271a7c2cc1b1896175c6164f759eea045249ac78b12693dfe7bf8f83981e302c2f18b529f0324844844f7f9efe30842f78b549eff17742eb8b589efb2b747bdc9c714c53de636989c69eef2e543388b929a73105c51d8d3911093dd64968c889ee73dcc1bd837116d13dce5b7837517193dc67b8836906ea2e227b8cb6906be2daa51dc3c314753dbe7b78f71186219fc6104f718cea19e460f4f6f989a30bc3388c3e9edb0c2c19d4f6b8b76129c2e84f69989218bc61d4f6788260f242314ca596f22dbc6528b469ecb03441fc832e9e0b3c145b34f639ec62dac1bf8b4a9ec70dac1b48b469ec32ee43c38bb49ebf2de47aec5f716e13d6e1bf804304793d66626862f187d3d5e62c8743170d3d560bc81a49ea71ed403284c70e153d4616882d5037d3d3e10d87309e9b15d42b884ac9e93010401e85d09e0b2d3456e8b4a9dbb065c35a4e358db638d275ccc450c5e))) (q (q (ReplayFast.packedGroup 6 0x416283ac21d09d24162839c08b011e08f2838c2b7058208d27c0c33d1e363e04074506fa0ca0992358c6b108c941b62f78b4ea0d717bc7d350699f4e2ea2833c757106941962ca90638dc225b2830c0c51e8e417e6b7831ca0bb038c5a34975813a045c498897505c5407e18283cd018e0c72251c05b0946210480f505b82f2124a82cc019002a00fa82bc31d02660eca3c0c77d0a5e1e02809c7090e0a06e48094b418f32414255ac7bd156a1efc5a08c6f18c203343a5872b0e120874262803ea0ab1e8c3854b4196822ad43df8c6f18c2414e3da90518e961c1a827c84b18d1413636a87890ef9406e0e786d31b761f2c80d4fb78daa1f1c7db4985839e1d0c4c28b129fd3073c37d4fd394ca3e4e4bf8f5d863a251605a85b88947016c4208c1b170a31dc251866f0cf230b441985cf01b225147f48c56928b1ccc41b8f5d060a073c4a28bf1071a2efc213833d131239d43698f92928b105c51d83c31ad626a47a38b64894725142514f5d86b60db47ae4fd194d623d4531899514ca25fc182841707863f4a7aec3731f4e2efa4a2cb85183620ac41989450e663d747c9cf9318c1273615e8906833302747e8405b80b606645cb8b910bd62e3a49ac9cd0121066602d8199126a412e6248c0f209317d45ac500d8fa21ca249ac05b0332303c6188593126a3fc66208ff1106524d65bc8305201a25ec4b586d3126940360e78dc7060a0c7c0628b589fe31d5c623419980b606647f1cca518393f1e62c8fad9fc620ca652c5ef16cd066602d8ca51e4606627cdc3751f230c148064f238bda3c8a2d7c31f052f208c2d786f683330a5c60d8c3d18e619d40cc888515ba3c1620b8f90833319d4315859315662be41828a6514c629a44b689b313f617bc3098615021a044c08881990947315c7f48832852f0a5c7f884a3183238162f78b628947221420b83a3094617bc7d38f048947221420b8add17be33e45d642dd8dee12dc7d6429794c626cc53283051f8e30645578af5167630ec2c9862b0cea25b430a8613021a044c0888f9b0946298c4d98a6b1c0a1b8c28085070ee2238446f8e1319120f2c0e582dd052d06662518d390daa1b64470800d127e27140cc86b50a52154c2864fc79f8e3fc633a8ff09f8f3f1c7f8cff1181940ee2ca859711bd3fee419875718713fc62f78b569f8f3f1c7f8903b1ff617bc81fc8331f4e2d6c5a5874d1fbe2d7281dca6b11ea298c4d9899514ca25fc182841707860db47a383b316260c7423283b108c633ec08681130386072c04682df04ca25a44b2891d1202032431685930c2625b425188e5107e2bb27f8d03b060a20cc41b903f0b263f342f78ff0a08f2f9c3a68be8a07f30445ef874d071a304c7ef8baca07729ac47a8a651cb625fc20b83c306da3d1c2318b13046208b471a88331fe33fc45ad4fc79f8e371c0e78305207e40ea822c733106540fe3698a6512fe0c1418f903f018a41062f58b50a07f304c6ba8c16a077298c4e385931ff720fc60a4fc794c60c1436a89c70b263f1a7d6c97f12b62c4c1e683cb1f593f1e69c8bdf106620dc1c68bad182e3f7c3a88c129f8317b45c14ca596e617bc5a3459b818a2d1a02dc59b1ff6016c6258b7918822e5c0e78305194a31241ba8743105e290441f8c450daa39d2652c8371066329441f8c44994b1ccc1ab830516f2073c62686d51cea26245318ca517ca0e345d98add084e0cf47c6c66f1c5f03642e74ca5989a105c4418c470f7e3e3202dcffb206a016c5cc8ba3172a329441f8b9c994b19d45b48ca517421d0c717882f1f6b0dfc5a44e2f8e86390436a8b09159229fc2d28a41148e28fc50188f31a162214440842b08521f144848075136e25dc717800b038a1bd437b87890f1612f41728f5b169138be4d98fa1104e0c4c1d68e2f11c93e8681889c71f3316844724e41882e0dec7204ca58cea20dc4198fa106ae2994493898b1cb63e646528b8d1f3f0e345c484271eda08045cd8d75173d3e6641987330daa1bdc5cf875117362e3c2788e42994b19d47d0841714d623d45328e5b0e660d5c5a4819708ce08b45cf8e351f3d016e81a8ffb00b632947cc8fc71f82073c1ba83050e8620bc5208d6b063628fc6858885074e3ed47f68c3ca0371bdc6448535193d3fb66b5831f016a26cc2dc8e750c52208c30a4fb5839e0dd43a18d6b063e02d44d985b91cea18a441186151f691e5e3cb8059144d3e667cc8fc798ae3eae41f8c509f333f047cc87330e8a3f147d54fc18cea30f47dac83f186d3e667ae8f9918e631846ba8c6e9f333e6c7e08d751f853d7669c8fdf1eba31cc7c8cbf119f22efa7aecf9b0da634e40e78305106e0d5c73a8a63110a3e441c6901a994b016c7cc8b8480b740d47fd859b00b62dec5bb8ca50e6620cc5c1874116e1329633a8f5d170620dc6528b7d1aea2e02652c3570daa2b1453d83050f7e3f3444085a10b3e29945318a6b1316396c73a88f51c6a1c5c0e484d311c217444a880d91f9e0d5c5b58207071a0acc5b783c31949016e81a8ffb0b36016c61e8c570cea25164a287330e863eae4198c72928b34e45f88ab3167e2be4637894518e635d441b8c61071a3fb24a2c1cf0daa0dd44178a41147e280c6b58d0b0dea3ed4589405b860a251402d866f0cea30cc61d86d5039e20cc2e688370e66134c1ab8e75141e) (ReplayFast.packedGroup 6 0x264c4b34a31948228fc4ca89679a160ecc30388848947109c20b8bb317ca33e4624896718921b941e78b1303860704182831d1f2231244c28c4118622c9c54d8ae1074628c452f87850a6e18ec4808969144a40cc251909d20621e52819ca4119ce1ccc38344a3932a128a7d7c00500b63ebc82b90d3152e2b7c5929033187640fc4bd8d1d1a16297485c8884a07f434c526903f186542ae4428a631a7e3f4a81fd0d31ff53ebe2138417158e40fc68e8a5d14be18bc7d7503f958e105c21390d50cea42ac526903ea1ab105c2138faea1a718bc33a8a5f1b8222120b2c1650146045a868c3cf060a433e18e80b514be433631485b8800b001481ad0351899432e2fc8c08a0431b4c39c86f693df0c147ae44a3813a02841db89c7057642a2002c4a30c02016c0028b7920424284483cb2715362b8418283cf13de31248648a5714a225fc4c98d0b063a0ecc44188851ab604cc04e90a302d2241a864c305079e297c42f853719fa402409b81410766430618e903d92fe265a4f7cc0f164e2a6c18283cf13de40f452889931a160ecc0b48884a07b0c141e78a5f10be18a429b8cfd1f2640244cb813707654086850841717ca109c5d9842b13de33e462450098c8e23ac4f8497d83963e44147897d047927be4f786e594ae357c37249ef981e0f3c4c28b2715360c1452f885f0c523e4c4cb800902820c744b3cd1d14961b968108ce6801314dc18283cf0c8e27bc4f989f1125601647c882890f1e25ec68e83b71496045c6738007001202a439e86e512d50016251860100b64024002896706ae27364e68f3b86ee2d1a4e6c8371705259e53d8b05060a0f3c82b8967110a2994531897f1a7e2654589831d14be0ecc1d882850356027431f88fd120223ac4a589691262075408b8e2300e209924b3d057158a2c1418283cf0cfa19ec8608a5714a225fc4c98d0b063a0ecc1d88883013a2732002c00506ae0dd481e493b802e2782002cf3b0c020c141e79057158e3f4c52b8a5112fe264c6858cfb16263e4418e8a4d07660ec46bf8883110a070c04e82bd0cfa045c49789311232259c06482650f7e1ddc4b6893b000a42f45958fd7165d3f4e18283cf14be18a48608fd31109431e4c489950765415e18283cf20ad43063568a5e9e773cec86090c586e62d4a860c305079e43045d690c520af3c7c52b8a5112fe264c82b50c5963a2a3c3008305079e43144428a6514c625fc4c58d3f132a0cf452f83b302ca18fc2d450c595ae2c745478601060a19e485c8c0b218734fc84050c195ae2c745478601060a43044428b53217e42f2860cfd119f22f7a85fcf1f1b123c5285ec67b0cfa0c141e790b914ae29444bf89931a160c741d983b1110642ee05c89cca17319ec33e8305079e297c42f863f19fa327c4808c89144a42e44418a6514c625fc4ca85a9076542e618283cf0f8e0af41d88795132e25fc5264cfd860a33f27cacf95019142de67c8b82a16b1e4c6088c1721671d5c67f50b186ea2d8a857c7bf18bd42b64a28320a0132b1c20b8427201242ae2fc90aaa013109c20b9008a157400441b50a98ee60992853c5b9183142962fb8b18a13b2c4c7c890978386326a7e3c4c50b6d16a61828f91063a23ac04e8931022d168e003800b0b45128e02d84a3189a2e1c2d48fc186e62d9a2d4c63d14be295c4bf85ed149a3f1c63a44a380b6128c2d48b79212e3f048508305079e42744428a6514c625fc69f831d0b62297a84ec305079e05a41d9899712fe3fc65268ff09f83425c5bc8601213a42845938a9b060a0f3c8518fc11105428e18283cf0f960af46238c4307621d444cb899b12fe29745898a4d10be07045838c40a13b2de45938a9b15c2180484e90a186e62d6284fc30514ae29444bf896d13260ecc1d881b50eee099402981cb022e02fc190509d860a0f3c7028d5b1f832994531897f1a7e265480f8f9114be0ecc3218fc11256384a702c305079e23fc48289311c0a297c42f86430c8a384c67ecf91051233f44bd4e05860a295c528897f13263f041d945a9860a0f3c31e8a5f14a2264c68583b30762220c442867d1c0a17ac2f78b7114ae18041e785a906b60db480445a9857a25fc1828b131f220c747e081c30b5224c44b6896721371ddc132506b818e0c82702c5ed1c093f06182901f063a02fc08b44a380b6109c20b84a31f8241ac5d950999426251a835ccf917c941063698e589f83105c2138fc120d62daa7e0cfc106e641027e0c63d14be295c4bf8417084e0c141e7831d018a4022251c4a31f822de2251c4a3212f41246244f9b86ea0c141e78a41147e34fc6b5899514be217c7cd8b13203e0c7429b81c3017e16b470988fd11ca25ac49589610dc2045c13283b68947128c84ac37521270dcc5b144a38c7a297c52b897f060a0f3c18e80c50bda2d8a02dc05b094621045d150918daa2e72471d08f12d61bdc18888e2a11f1b6436b88e08947016c251884118954236621908b8f7e311283fc36d0786105c182897b1ad6264c68589a907660ec4441888508ca05a415e856302622414476893d13f2066c2ee86868947128c83f90898bde2d92843c5950b2e2382842cfbf09ce333a841c1bd04ed42064c48a63067a3e34442507f9082016a830c3c320c141f62c88c2ea0f72fcc2098bc0a0f325ac50086f4a0ef41d410e85d50d36)) (q (ReplayFast.packedGroup 6 0xc74232810116b142a61b68417079e0c148678884a13f06646234e05879e0c141b990ff12f634744c98a5d0766297c0b486351c0940fe0da90a89fa30c1431486070b720ecc05a90c09e2325fc18e4b179182311a0cccac7000a06647888b73162e2e044678b6f09462d1a788c199207e2b1c002909f21a62ddc5c088cf16de3f444428d7f0cde2dd45a385cd06de2c2c87a89a90c523c427e8c8cf16de2ddc2d283cf14c63f4469f835710721d5c5bd8e2310962dfa855cd3f1311427e5638199000a2c5e20b8b6f119e2e020ccd03f079e2b1c1828005033243bc8698b17119e42ac85f863d14be29444c98d0b076622146ad888302d2427a85fcb5321570f3c18290bf06e6434c5ef90ab1fa2221258bd0d3079e440458b867d0cf6441431e8a5f14a2342c441909f95822c041828a5113260ec415e83b314ae25fc87b807511fe32244b48931213e165c8438117038641aa882d10116a52c5e4428a631a7e2c5a881c4c90e1544061e783052202221485590bf8c7a43fc85ecd8914bd42ae1b990ab060a42fc8698a8f15ae42f2880c305079e29944bf90ff182d43be1e78305082e43bc5ef863d14be295c4bf8b4f21ff0dcc70450ef919e415a86dcd89063942ae2f78b1ca0af305c7e9c5eb18052c5e52f8a898c7a305a0ccd03f079e214c5638305000a169487788db215619bc33a867d0cf22a2458b90db20ae3f4c52b8a5112fe264c18e81990765436e1b68b4e962f0dcc7e9830506e642fc33a83cf14ae29744bf88f521ee2c2c58a8ad121792a2620b8a89162e2f8c5f085cd169e43d41b986290cae297c52b897f149a33a45f381c10eae3342855c5a5079e0c1485590ff21a622145328a6321b625fc69f8a5f0c523f4c2dc8357016a0c840e788390eae2f9a87fc417169d01de3e484d700ee367a855c3732156105c87ec5f917b943ee6d085baa1ef00940138320a1eb173c2dc80ad21e943c63178a5ea1df2b1c00290ef119e2d82867ca6514c625fc69f90cea1df2b1c00288cf217543ae3a68838a17717e460144a386de128a81fd03f000a2b1c5c288c1170140fe5638005207e42ec60d90ef17e2105c1b684a316c942ee46288c116c20dcc60b8bed082e128a81fc3050b4a40fc85d8af9156630f433a90eb17e2105c1e1836d110a29945318a6b12fe265447a8b13063a3e441d883b321be118c0e1810d02260b7c87850eba07e42ec56390ef000942ee2d28ac7000a231446090eb217629945318a6b12fe23d487b50f98da625b287bc995060a30e45788aab17da105c1e1836d08ca118c18e8b1307660ec47c8819505be02740e190f1819224544b088df2062099285dc00521762b1a876c417110943ae0028ac71182231485d8a6b11ea437c5f650bb918243b44428675187140fe56385a5000a18048758841207e436c878503f96ca221433e8d5b11062cfc57c8601060a0dcc63788cf17e20f0c86f903f135626a44bf89950a0a0c7485d83b0a1d700148758ac6a1db105c46290eca1d7105c87550f58b7216dc82580d3094e189c030884b21e715bc29050f197e243be4678c6ea1d743ac5f890ed91822fb2875c8cf118a31ba874c7990e09439e1bb8375168d43966a08a5ea1c71d2c3d28706a1c3319c36a8c54a1bf105c86ec3c31e8d247648e8976a1b70db47e850d99a3a1d1c525882ea1af412c2dc50d58c2a14b430d40e781ce172285cc17f01653ede3e28fb6956b02d418f81c1039e2ad462b50b791fe250284ac21f0e61418610c834ca097052405780d2a07f0c141e18f47076640764ca89a89fe31cf4100882f192e3db2789c3051e253ede0e787431f6d3c4e1e68f129f8314dc64f4f9f92c6099270cc1c3063d141618283cd1c31128e182906080b7284c38e400580b600145d28b69172e128c5ca862f1f5e14145328a6313163e7a282cb97172a19d480e44a3800a016c5d28b09159229fc5cb8b690c023f042518a6514c629ac4c58d3f132a28747cf863f0c823fc45c4830b084e40cc64f8e13125625845a48367067a3db406f80db02ca07e40fe83b30772237c644885b04ca1b843e285050ef540ce1e8885f05120ec27f8c8f516923fc441b5025885610a46444ff186ae0e344b38b8c9f3f34fc4ae8b8d106e0d5c7cf44a3800a016c5d28fc1172e128c356901c89472e5c5a484a314ae29744c588f51fe2407656e88851712105c67c8b8c9fef1e4c5154ff18cde19e45c985cf106e03641ab8967171a0e345c48fcf86163f3a4b3c4171615128e5848ac914fe218442e895d07a20f4c5c6896715ba22147fb8b89085610a42518c9f173e32243a88d9f1735259e4ae8b8d12ce323c67c8b889f8300147d7cba1203a2e5a7d6c3b1076a0c4c08b496790c221741e883d312cd2c2e1e4819708c927461859080939b2c2c00a8019002e27424b3cb970cf619f45848ac914fe27346448c9f0f1a259a4e6c7c712cf212c5ce44a38f222e648598b9e800b016c00284a3170e3f045c38f5914be295c4bf8c4d149a31648128fad18e9128e251835712ce2732788cd3f14bd259e2518357106e425425146e58c7a3c42251c00500b6128c5bc8b7721a6109c20b8b6b16de3d7c85b44a3800a0c1402d83cf1f5e30c425186e512f634744c98d0b14ba0ecc442860714bd1b962518ff118620c141e78c4920961b9452f90d112f6) (ReplayFast.packedGroup 6 0x29c617a881c93cb0dd420b8411060a0f045388abd13ca357c41787470e863edc5fa50cf918e21dc3d28b5a9f8b14047d94fb7980e231c32d88770f4a2ff255ec37515662a3c67d88c70cb6347443b8a4b0f4a20bc3a18a9e94e329c455e8af915ae2b44463865b10ee359c2dc8e19829e2ad6249880f0da12796532888113d60e9c1e583cd07820dd4214842b0d5644c45a98ab5105e1d1c3a191371f8a3ecc47690d513ca16642ff4ab5878244c45a98a65110227ac1d383cb079a0dd41828a411ad62ad47db90251f66245c86a85a10b3e032470c88e09f6f0dd43e2855d0c2e18a48888b65118e21dc3d28faa956b29046b58a03084e0f048988b5314ca22041e583cd06ea10ac1829129219e3edc8969135156a2efa867d0cf16c944c65328881143e27ac1d283a707960f341e08375085210ac899882f0bfa1cf43a191311f8a3ecc47690d5145e208c89d4fc58f8a3f12898d131226f44a489b513394ca220450f89eb074a0e9c1e583cd085210ac1828a3f226644e48128fb311da28bc86a88230b42167c47081c3122640b489dc7cd0a021dfc29b8616a273299444087c50bfa3f167e28c06a26744c48999131225229046b583c106ea0c1418f81cf0bfa44de6039135918e21dc42087a5186544ce05a912ca263306c4208c0ca25f082c1728234a25b16e4894c65b0c9630f2864c1b5170132de65b831c99fb06ac14282648eef06b40ea41b5836a001467e8776a13b04dc804506f83822c1a832cbe322562ec27e8cbdf22562eb27d0d0090d063eca67ecfa1225e2cdc5558af11fa244b41e7830519fa295c528897f1326342c674831d1f220ec41d988831ab6070c05f8169057a242403a88e512d241ba67ec3cf060a297c42f86430c8a33f44808c9f144a41943ca8a4d12f6264c68583b10766220c6ad8169057a3222832c30520c625fc832831d017e4272831c99714ca44a27e8d12d182e2cdc5558af1079e0c143558fd114ae29444bf89931a1633a418e8f9107620ecc4418d5b038602d404e8169057a242403a88e5224625a461c82650c1e418a7e8cc17166e2aac1e78a5f1fa243227d0c3cf060a1aac5788aab166e44bc4428a6514c634fc4ca8a5f10be40cc1d883b31f4244b61b6835b22593e8609b85371202289447e897f079e0c145268ce9063a1e540e1809d0ee623947d09065201144be2138417225b2eec5f6912b91a233e2894c3b10ede220a7cdca411a7e297c1e7885f0a6e35ac1ba8f13132a261421584291f661a0c7cd80088eef1ddc0da511b8c7218ec7d94fdf933629727cfc113021a0322704c08501e91dde6368777182e17d45b0477786ea0f3c1828e09063a02d42dc862914be300c52b87470eed38261ba8d1d1496339c57fc74718051dde6af8ce6836b06d45c042dd86de38220dad11b000a0b7457f8c6f17da0db41e18417166e2bc4182884118721a0c3428fdf12f635ac4c98d0b13520ec41d9888308c6183c15e82e112d632243bb81b51f3d3f7e461883306da0f0c1828a3b18a63f7c60b90ff16c12bfe57f8c6ea24f16e42dd8659224b129c26551238c9616e2487c90f0d0d433e41f8841186d2bfe468883f18ca0c1467c8bbb084e0d6c57f8c53039e1b544688cf91776109c1828b61224625ec6b5896b219e42046145123860a0c7c05a80c5222a305a57fc8d119f22eec337883f18ca210461c867f106630a4399874d0b9a317426986db0f7e3aa216ed11b000a0b7457f8c6e9ffb1b2c368856b06013f7e32d8ffc95ff230c5f6841707860db469c888518a62994535897f1cb623d45898463046208b4419874d18ba38d47e142dda2360014468845918de2aac59b8c03107e319469e873316c220dc1b98043071a2bfc5dd8a651fbe249c62e874d18a6073c36a82dca2431a543489058a01f281c4a34aa9806600dc57281cf0471024e3378093107e025e60085f11829024e32d8aa90126025c3664aa9907e2aa48078ccd0f631ebc3d8511fa0e6073c5955117829e1b42807c65b201d1a7634e9116a23b00b40188a910cb616fa34ec093012e1a74368511b98da446660185fd16c1445e04980970d9d445632d85b8a22708f411c82b305c941ae18283cd20d544460e78945063d442e2fa8c16a19f16644208c38a0ff0dd41b68bee9f5f06bc1324005800a41fc5d28b69172e433c7d7910b119e2e34889866f0cea19e45ca8b93222a25748888a5ca22b18a431e8b9121eb43d42e65113919e2e3420b8b9716d22214535911191ea44345a4510f8ea220e2359c6b308c944361bc8966a21741fc5cf51098c820f4c43051078526217a882c2e5051e44061e8885ea1df08ec11c828b05c9433e83f800517463ebc4608b9ea1830de40cb8466a17f08047b650b78dbe07ec38c50a38b6e427e254853d09953ebe7d7907f833240d2702c9fb0d692c5e0cb80c8920f1b8447245a9816a16f20ccc305000a2b1c0cc8ae115362c9c5bc8b1718960f3c84f88cf17ca105c1b68907181e16a44428d5b1106428c702907f14ae294452e897f132623d480f83b308ca05a4854d0b7033541fe593836d079e2b8452f885f0c6a1e1483f8a3b19d231040e08fdc8b530db41e7830514ca298c535897f1a7e265447a901f14be0ecc23286350c86057c2d4490786da105c1e783050b4a42a44838fd114be295c52e897f11ea)))) (q (q (q (ReplayFast.packedGroup 6 0xebc0168b5316a242c45b1803114820e9e69f8d6b21a100c63a38ce6805b0ebc1b983a7005a00c45588a910b7e18a46f08fd114bd0e9e78280052192234c1d783a71a3a297452f8629079e217c3c28a4b12f6342c1b986e7060a1aac1d1911d12d644440218fc50b7216dc82584c5098e436487b873319ce25f45578af5167630ec31d8fa0a1ef010c1e78d1d14ba217c3c28a5f12f6342c1b986e70e0e28cc2fe8aaf15ea2cec61d863b1f421e3c4be8c6721ee1cfc62f50f79b9e147c87b4fa18a6e24047d08a2511021dac3ca51118cce3864828874b14661c1426285b92096444288ec3af1a3a297452f8629079e217c525897b1a160dcc86480050b7216dc82584c5098e4474399874b19ce199c62f8aaf15ea2cec0218fc512fa436461d86031b3e446a86cc68921b244a62c386c6a23b412c1d783cf1a3a297442f878514be18a4525897b1a16264c1b990c9060a00141d18707146644447e285fd223a374e2c38dd2a23b1e1431490d90a3e30ec301860b11020edc3de876f0f06319a888c853180a199c2f48bf71b9e436428f885121ef1f443c150d98d12435642590cf9bce189a826c5d10aea36827e2c5fd2099199e6028bff0e7a339a1d3c0052192234c34e8373075e0f3c20883050d5633a487b8f91063a07040e180b501723c1433383a720a216e42dd86290cba196452f806514a20bd424986bb0d8a1c1c40e87331f8a17342bb8da0a09b179c6154fc586e60c14685896b1f8a179c6158adb184a2c8467386dd1f3623846cf90249fa335046734fc5980a3cbe2f48bf6874f234c34e87b50cba0e9a782cf2f1831199e469869d079e0c1489185b90c52197432c8a5f0f6a019452b8a5105ea357c4c98d0b09260ab4362825b104220741db87330f7a339c440860f18750ebe8648005005e0ebc46684271e090ebe1d78fc5082e199c1e088cd084e44746ba8fd1209a3abc5f48fa710660dcc3ab8be7039e2c4c4c08a072042419625785b6a09b233434e8d1b0b121b4423f88369f8b105c2138fc5075f233420b83051aea0ebc7578be91f4e20cc1b980c50eae2f9c5ee81cf09723fb618f86339a1e40821d7c8cd1aea105c213830519f22b345418b0d176e210441f90651772164c36d87bf1f9a25ac4b6868312f627ac50f90251b8e3e4480f8c9f0c6614043c083af0c313f16466869d223a3f4488a865b10ee359c419814f1caf202c3684e19898e397a55ac6831101199e32d865f0c9e199c5488d1b17bd279625785a8836f19fc611402fa19200140db802f012730142f98b62805f024c2fa8b6506ea0f042fa8985005e2d6a241c5890da100be438830506ea17d420b8b4f118e1a744f2882f0e6600bc68d85891b1a120c36849e5918e1e9434e83c1148228fc6b58d0b0636070438580311a36162436386d10cde120c72b888081270dd404989850bea2d945ad830506ea17d420b841113ca2d3a54cd05117d1279646387a510ee1a742d28e190e6620bc5208d6b0636070438580311bd6444425385f10bb619bc2e68bf68127024c471c5f516c90e9e46988e30f69024e2138429082e0f2c1d3809291c7068455a43a786ea0c1437381cf0e8620bc5208a47147e280c6b588f319f60c7c55480bf052e238c4e3895112e21b64369912e8127231c34e89e5012617d45ad409386ea105c2088093148220bc2fa87331c322d3a049c8c70f4a21dc314883f074e0f2c1e68417060a35ac4d98cfb0bea2a642c986830c32271c0498b1515a23f145f540938d060c1467d88c707960f34214842b082238643a580930a021b6c8214e19918e1e9443b802f1d920bd424986c510412a663278b5693cb0dd44f2882f0bea1ccc5ad841708221e940179111169d279646383a707960f3420b8411060a290451f8d6b1366342c67d888113ca18a43278d8f18661e9454c4d8f8b26185254ccbe3153244424f2c877108220fc3d28c3318a22b9459585930f8a43547d941b7882e109c20890c9000a06dc5588b3d18e630645de8bef118e196c2dc89e51a360ffc2c486d108fe0d3c58fc0ad01a5279646388771c32359a0dbc417219200141ba89e50cde363c60d8b1f15222f7c4638ccd1ace3fb44c28c11036e21c468d85890d8d3fb660d837507820f341e583a5036e30443a1882f148228745478ad7163a21fc420883f181a3054341904d1f6506de463841717be2a4458f8a8f15ae2c741ba842b082220fc4208c15181a21dc3418ec905ea124c36288210e661d2c41781b71825363e3378417060a3fb46c78abd06ea231c32d911d0d3a1b1c2c485b91a3602d45ee90d906393fb61e08d8f8cde2af4463865b223a445434e86cb1b1e21da4f2c37521920c1400289e5167e2c74463865b10822c947f689851656433c3d288769fdb0dd418283c1074e21dc3d28b2b039e1d0c7f68fb7948220ba4f2c375082e109c20890c9000a27944c28fb718362c7c5488bad17be304446387a5107e44441fe8d1b1d92162436886c708fe120c1a68d8d103a1c8c16a85790fe9444646388771d920bd424986c5103a20843de87331c993ede1ba90c9060a00147db90cf157b2af45b250cf918e196c88e869d10de3e4c2dc8a65016a0554440831d0f7a3474525882f0e66206440b82a30b1201927dbc375130a3edc5b2865b219d3ede1ba89850bfa3eda55ec5fd180d) (ReplayFast.packedGroup 6 0xcc419687070e1205542a5920b85560192904c7551a25481e1ca802aa40b0b5c22b80850fe1480e2a6815900c93e662cf8f98a403189c4278173028e04a28ffc7db0d2215ea7bac61b0c26059c09b8f74a3fb249c4bf90b30ded47ee3a991f9842a1caa719c7911c6547de46782f5091d26861e783df0862268470951f5917235228f9c8c905ee2082358c6b10d5a2182358ca5d11ea1ac28f8c8831ab6467c15b8c88a3df47b45f888a518ed47b644e88ab17e547ae01480270df547a602c8a270f29479e37690b2a3cb033c068812a93972c0c00b8019002a272a8f1c30306b20cea8f0c15501a5477e333833b067a08040718b5c8ccf309485f8bc8801f003c3335131801e44c2890c00f22410ebe00783ae8f63003c3d847a3801e1e8a829c00f20a525f6007897ca0eb003c83a5059801e416283bc00f20ed3d4e0078f5280ff003c03f407d801e01f201ec00f007902060078080807f003c01f4f49801e3d22020c00f0081293e0078a4e9d97003c76547b5801e1ed2764c00f1d913cae0078f2a9d83003c7604d67801e359a68dc00f1a3533460078cd09947003c6514065801e01928eec54b0995476e33f8880a3b314f428f51d7829604a28eac27f0559474e14d8276a3a3053c24951cf82a60692766c35f06063b34417486d872221b28e6c32f06660e540f751c999c228ac8e451cb839a47260e28c9aa38f0724183831ea38b0e2c1a94ef781e20d3a752c38f1ded003e0078ea4a3871d7467650bda17a33a28e0c67f1c8146fe0bd80f4a37b1fec36651bb8ea636028dcc8c3106505c61ea81d106450516088841502e1030e0c880c3028946de1e191b5860a27fa8d9c685110946c60788354a35f0f840608322a35b067c24a51ab8922123440988d4a35305d424a51a78f7e220a8d2c4b10dae1bda8d1c587102d468633f8884a33f05840b18884a33b0b2417e519b808a1b3a8ccc2d30445465e16a8222a32b217c8c9cd3f135146460fb8354a31f18a442e518d833e1b22159c2bf0565462e0d881a906350ace1598462a3130c3c2cb89c6a30f026c64d518581c60d028c1c6290d8d460631a8860a2ff23046ba517d94ca36f2803c3d5200d45ee1ea831b05170a2c23151798ea61caa8bbc55f0e2d45d64148f8984023e228b9c6290d9545c61ec841d06060d645328a6b12fe262c47a831b067608b48b7c3d91142118a84bc1cb212d385e1ac84131c2d45b64b782e2a2d71d5441c4a79910a356c4874013906e20cc3ad8398802326fc18f400f8026003c00889d30be629e28b4d0db10bd459e1108730a2cb1f1448251638aba186a0b6c42f067a05b444251618f223fa48afc53310b9457604e8114a2b7192c2de5159885e037c19e499d87ca23ac4ce4ea58022003c0098ea4a2af0cc42358332a2ab12742855153931e0cfa8a8c4730d950f8e475899d07c5453e2158f16a29b119c09d8462a297085417582d8a293084c21d8352a28f07441ea831aa28b10b478d8882a287107419d4cb98e86073c65c882e9d4b3a944f651419292074a89fc729227b1cbc3ee8220a2771b5c36c88dea27323446b65137818e12ec25a8c9aa26b25ac5284e6183a239823d1c7a30f420192899c06100be1ee226ec4dd09be322a898c40108060192897c98f105144b62f38b66a23b17745b3511b8f7a2062653cca71311444615c81af04c544160f48706a1ef0f641b681cf21b13a7e20e83031d3e32fa86cc92712fe434637a90b3904a0c6a0bcc179008942c629584bca01f403c379505383d21e8c3d0832d0662055403249e79652005c00a89e69fa3220c747c1f71d1d3ebe1ef879310bd3e8636c8307138d3e6e1c4834c9aa300e464f8d509f2705ec0794d518abe05bc6444cdb867a0afc19f4ab181720c2418e4a9987b20dbc4bf892706460c6c06080b9104a0c1c37a86f70f221e4c2588c9a951b233c859497d8b7216ec0ac8d508ccf3d9466d44ff8e8620ba252c66f0d8d0ebe00b80190079002600483af079e25f2004c00916c60024782837500120ebc5a984a514ae357c27f44a586ea129468e8a4b09ff00c45a844a594be0f3c314837513dd002654c90c9000a0e8c1d788530012101c469869d06e60f3c1828667155e2ac457a8b3b183230145468a5714a225fc685850519d23e4418e81c1038602d405c9123187616e42dd865d095e1ed48288c5f1bc240947d988e10b3e13fc26a86dd094937863418d9e951b30646028de11f89199e1b990c9000a0e8c1d788530012101c469869d079e0c142fe85e9151a2fd45fb8de114ae25fc6af8f9319d2199c32e81c120a537861e788530746297c42f86290f0a16e42db815501a6103405682a70b9e174482886911b4100260048de116c63c162f88b509bc3002454cc5f50be630124c2c375130900b63e8872a80130ebc1e784170856432400286ab005a41fc58a8ad117de2a1c4c28be717ba00c43a38a41147e34fc6b589951a16297c42f8ce91f223c4c004911b0f0a3e840e08f9b00ee2a62548c5fd17b900b61d783cf005a25f64be8b5b216226145b1497d875e105c214897d06e60f3c182898112f63474479899314ba292c52f885f0a6e2a445578b3b180a315402181cf1c461d143c98239047a44144b7897112c2327c09b8faf076d2a461e7898500622ff24bec373149a31542fe8bfc805b)) (q (ReplayFast.packedGroup 6 0x1ec634e87b08f471a743d150538d3a414a4bec69d12f941d634e9074a0ef1a7483b4f538d3a3d4a00bc69d002d005634e801480331a7400c4ecb8d3a3b2a3dac69d0f6937d634e8df49d931a747644f2b8d3a3caa6f7c69d1bdd359e34e8d669a371a7468d45818d3a1602668c69d19a100ae34e802a808f1a740234cc18d3a3302032c69d00c94da614a83e299331cf41008c99105d4d9e39a81d119c20a5418d53658da61cd437953638d3a195c3298064a6c320f44208c3ea4671b54919535f86de2ac29aec2a9066524ee34e801912754d6e2ba85791c91401e4708c9f060e401a9acc69d1d961eda9abc69d03d24414384854b24154d56638841d17d94d4e5068c952662209419f535197660804621534f8d961b3c2a28300a41f1a74907534d92ce4d2e8c99240a69318f458751bd8ff246f29a3c89f16514b1e34e83510e5e4b1c395534583d20cc2988d31116154d0e63688a9188d4d064558beca67f173c99ec0ad01e535f66be9020a6770b5411053398d3a196432e8064a66f222499ace5d24cd47be8f78c72a6672f0c4528bd6a663080439f871a9e870e5c7a1532f8ade12ac28f532d8eaa1caa995c0ef06a94ca60ee8f50a64f020c04384eb264b007407a52d982f64b62406c6cb101a1b228ffc4e90b0e47fa991c14f00894c863a5872aa63f18d442e531d8f7e2e7298dc36b17114bbe0c292eea633234c90c494f929e25224e6c44b0892273298bc9611c25457630c861302d2457298ac2e910394c4e076807ca623464c4ae530f94c6323a986c42706160d0a985c3010d8d4c260cf86caa60f00145c553058d3a1afc0d08f2b10394c0e1098df6a60339e46e09240a5ff084412a52e189724b8297ec21f0e554bee4e392f994c6222a97bce8b161d4bd62ba8d78a5e71364978c7bf16454bbe34589cca5db4904975cdc121d94ba63df925aa5cf342c4d788851102184c161855d1c0d4b9610f838d06992bce36a8af2a5c712e426c92e18e6e2c8a96fcb8b06162e22714c3591c514b7689a885ca5b72f3c0e78b6c95432a845b552d9816204a296bcb8d17122d245c592d586c6104c58552d38d3a00541d752d19826310c2f78b5ca59f1ce45c046e58dca303c31a8c30a0af415c62352cd84260d32653cca719554b2e6a68a3aa5931a7400b8019002a27a2963c18119814b1616a9058a58703c42e750598d3a4162017c317005d26861ec89a080130c5c00441b5845606d2864c8792191434e44f90d283330c5c0cc523d86c648f2842c74d21092bde3b48af69cc31e2c73047ed8d3a052403247eb8fd6021c3f6402f90f200ba4d0c3e1134100261158008836b21e40da51cb804e472a8e0c8a52381137601c84dca1930c5c864419990f20662816c03720593a7e1ac8e9e99730dd465c510d914e44324b3c8ad12cd2c2e4568b0aa0872a8c82151b786da46da803c36d200d38663d38e18a1bf229c86f4a2b8e7228aa7adc7471eb5390e36d8e429fef1ce47fb51fb8fba47ea960c8a11d0d45261c59148a1631274858503f851240fa841c2cd210549562b79254a3a706ec8e94f9381623e4a4e4c69d002e005400c89c8a37f02c48df52bf8d3a005400c8017149d4af65c1821718bd35e634e8d78a0b3005c82c52bb83da1c2a95cc4271ed94ade00d81e31d814ad61ec8e7786b239da959c31b06460c2406452b180860de411e52af8036034a956cec12476006c90a52ab8eae33da954c7571a654a9e44f885ca54b0f3c8b452a3818a0d7418e52a1883a335c6dc529f8cf6367a94ec3cf10bd4a6e1c8832ca53316e405685cea52f10748f14d2183ee348294ac30322a7454c50b5293917220ca948c35b039e3fa46878b12a51f06ec0f7528d87b243dc945ca5710bd36ae5038daaa513083c1a65287882638ea868ca031ad64342942c75d1a654a0e0cb83d92503119423482b505c549fe00d81b91d8149f6181833ea4f71b640d486f4a4f3007c2755277887e37da93ac7cb19960afc933527394061bca6b2c33f1aca08e279cc3031e7149c66b680d2a4df0074069526d99f203ca935ce9111053a163ae8838965318f442e4b0381ea48524a8c95104151a7634e8b291d0a2c0a146c28d05c549a607780b2a4cf1b4c38c52658712443a931c7870daa388c37a926187820704196525f8c5e2c3a92ec1b903dd496e20e86d30e7208045088718a4b3229c3178dc324af229c33a8db8a4ab12ac27652538eba344a58dc63d12b91a7634e8b1a9d2b04f42324b3d87b22ce6181831c8d3b1a7459c88cd1d2a2cf2928c3dd249f1914430524d86ca0d02925c74d106949261b180c507b20c0c653923ca48f0314191524587163b8a921c1e3066549061e4885ea47f0f6c231523d883a32aa6abc4171aad31fe3a78c7ea4770cc40568ec0a4730a3c231523786aa09241a7523583161192919c7870de948c64e78090a45f284c53389fca45b464c232522b86b627fa914c30b2131489e4e39225931232aa911c5991ef64682910c8e70629487e37b8825063d3516219838500be48740a4814f077e123442682c51a8a0cb290ec385065d486e1e48ba6a4330bdc40c49bf8e8a073c4df8a3aa42f2e9c5ed8ea317a548561a89199069d484e0ab8deb203b007406a4a3988260c2c51c901d0761482e198832d02aa482a908c32d241f0fbc1f88064a41b) (ReplayFast.packedGroup 6 0x4d6c2f09471290a233c41b4cad913e423465694909c6f30bc6318e371811531657d9493113e3102a45cb97113e2e922f0c7330bc251eca4554c3860a3692a60cae3253a2db47f48bcea97f31945ea8c5318de2e045dd94bd8f0e52ee1e79290a93b007ca4e8511099111ee363847b0d9152e636d8718a96f2f545f68b9f188e128c5b054ad982e164461454a7982a1b6c60954a1a6a22de2a4ed4a10e02213c0438085003e211c22b94a7293a440c03194ad0cde1a2c425827b037e07dc42087570e6631bca309464a96b4e2c60954b3a73652c61c2832ca95f2f242c88bc6a94b007c2649379294952b604294ab803e006c31394a98252018426454a78e02021c00f884b043a1324a52c1bf00c609eaa4ec84f003e1324042801b2939528e4548c4ca943007c266549f8de62174a24d44918215276030812928b6189a846d08d2937518ca4cc9271cb61bdca48549798122e1c6358c7718b230bc6318bc116ce136457b820101c60d9c9a98a00a11b2994442888b113e4232a4ac9271cb65244a49d463291952466288c23189e2ff4a47c4d91c85523637b8af7173a073c5bf548b99065202a44cf71105d521e6338c5515e631caa42c47508e22072a3dd48528f631caa42c89d1146312a8f7d1ed23dd520e63491a718c152066338c5518be31cc8d38d9515ed42be8578c66a8ff31443df8c4ea85f50bc60e547da7163142a3dc89f189151e66338af718a951de17c88d9103951d6100938aa8e71ccca38d2f118dd51be1ca9386a8db0e5419652f195c631c462e8c6518a630a47f992f0a8d730b433c8c4aa897512c6115469988619e4612546798e230a433c8c46a8cb31c462e938b18c93fce7f98c5ca8c73a0c62886db189d5186638889f188d517e638945d91422fb2a2dc69b289d51662ee8b64a8af30ac33c8c48a8ab1b5465c545398e2319462986d528a322146ca86f2a89f1a2c63c544d8c7a311aa25c6791881512631e8c408baf175c623544786e20c0c64c544597be510e2fa8b4ea8831c940df543fa68631baa1ec543099150ee18086c90a424802a1cc6570b7150de6308635186936fe3a88dbea86b0184031840ca867073c1b68238a8631cd49338d09105d50be2f68c4ca85b17b42ed8c4d0d1230baa15c423084a3222a14c1ff284f1f0c38c49d7802e275a241c8d3090550962a185490da1508e175942188761252a0fc2f70ea6095aa0ec81d102e0b1414c875905f1506e1e0939b10c247b68f68bef114231d2a0cc5430601505e189896aa82b03b42ea54138e9e1caa7cec10d1f3950461698220a74f1a8c350889711264e9c95f540f988e18bc61c540d808612f29d3c21f06aa4e9c2e58f4ea817005410f932aa81300540105407879e4a74a02cfdf0765500e3fc8706a803011c12753ff8b762a5406953fd8d7216da9fccd41248122569fc93a7089222549eb8730a2f31f648bc53fb89ce01029d3d3f906aa4cac9d393f300793c162fa8f04a7f3112c8d853f787b211929fac3a106a14f96274843d08764f929f9c4e70e614fc610b838b0ea64b1c92253ef859220724ebc0150032275a9f0c21d1c8e1cc42bc93ef1db6060c96993e11ea2078c3b353ef8af2061416b8016a7db0a2c170823ca7d70bc413d53e9887a35e41c2843b25a60d429f3c4e927cb005c9eb53e38fca1f8c96953e18fb61f7496953df929623f29eec7b510354f6e3ec88bd11314f661c38ee2a7af139c274801500814f560a88044a7a7006400a801713ed37461c38dd0a7a3005400b8020a79f175427492bea79b22ac6304f25843e41643f38f24a797087c83a85d4a7931f7c962538987922c2c9c489a8a78f055c06a53c584ae095415082fca7870e1c96653c1a782055c99c80d4a7834eec06a93bf80ca4ef626385b6a77701840a793b6a773102c030815102b24ede18086c8a76b2ff46038c011c4e2f729d9cec101aa017c0f753b19a7e3c0a17dc2a105f54ebe2b484eaa75b0be476753aba67216e29d4cd4112b94e9e3f387e925a54e960f5920b0e154e8e16382faa2cb1f1c8b253a18ea647ca9cfc8a303314e76409880905594e6e1fc83f700c94e662dc85b702aa152c03251878b7230424a7c3d90566118c18d917b045a08244a781d49f83228420e87130dba461a147c3d9114226ac52b8a6522de119465f8e87051e47c409e8fc0a2e70f644d58a5708ca3a1c0c49172a72f0e3c41c5395a72a2d3c1b28b4aa72b0df41b58ba8a7272d7c1be8bea82f31b440bc86c6a723083c01f50f1915a43c28c3c3d906b20c0c4418a6514c629ac4bf898b1a7e23d419d833d1d0e32348bd831d2316050429b9186a71f0a7413d538d8726337a9c5c7bf1d3a38d29c4cd3f1a0d4e1e0ed832ca70b28ec3698d4c9f931cac7e4872ea707234441b53818c7632829bfcd5f105d09d613a8016a6fb265c1d8537b810e3d442758730a6f308741078764a6ef1b24408c8110d954dd62c386c887eb0fac1f4806487e70fd41f98064a6e714046505371873e0cb265dc6d51c461e1c65d536f88660d32703c8831ab6381a91cc29524710a2e148828aa6db0d8418681f922854dae9b58b7b0e7a313a9b5c7350e862df2901cc570e862e1234ec69d2405481e34e9206a4171a7490552118d3a4842906c69d2419003e34e800ea2631a7489851218d3a44821d7c69d075d))) (q (q (ReplayFast.packedGroup 6 0x1cccaaa86892aae1d743a888cd1ae234e4aaf9563985a2d942f38c06aabf557cab0cbe711423162aafd46329262804685955b1142222caaecbeb0f7e2fa2aadcebf17e62e946048e21137e2e1a69cd55b17b2315c5f88c77174634e45c2555baa6e2214a4a8a64aaaf102486a884708a60b5c16495510822113c04395550d1219bc1699556aab352748915557a3de12bc399945b06ae16e41a880ad01e9555633784af0e66550440e889b11b21d743a88aef2a01400e2fc8c0695df554c5778af71802400c6225553979e2f9c62c8b7b18822d6ca85d50b21d9435604290d4aaa3102404380832a9f379caa2d5450c4d5536398954b894e13aaa3cc89d28f151560028bd3179e2f645eb8b6d17161e1ca2a554998d2551e3df8c60aa8b52742dc554397da22b462354bfa97e2e7aaa0c5430b1510264278408a9831a2ca60553f83e20ab28b3c75522cd50263459408a9b322744f054c180325022642cc85177a0d645f74c8598f63212a43c5db0be22fdaa2dd4d92a4e22145328d5f105e521a204c841081205f452a5383a5a61fd4a42835088134e0c42384090c4e061422984570496516c1c6866f082212bc39984cd09a20064031868b2a7653bc6388c6f293e22143aa8a6514c607bc4938d3f298254e41e0832d260d54ee4678cf8a8b70614a2d8019099954d6464881caa3311d4a9d549d815e5272a7bcda5133620a2a17c0b101e94e0e16982d701065494a8c8411108e2104398942f2a6a53dc21d9383113653bca9ec8372a7711cc368552b983a53e660485d9185d4e0e25787332a5619bca7c83972706527ea31952f110a299453189271a7e31bc571949ea9ef210442394fb29ed54e6571885ea9ef1ccc25788412a6e211c227951905a60b5c398946301061024208876114aa0e3c31383510cde534c3448aef110a299472d94f7292154de42088471d7e31dc5f98e212a4e321c9205535a85e210416b884705925494125875d103a134444d88cf119a20c4031951b03de0cb4a99c0051d4154c62f78b4caa5f3074a94cc092a4717ac626542faa320b4c16b8731285e1d7aa6dd4db18d950be420951905a60b5c39888470592020ca928411095e1ccc40e889b290254a4a70952b0cde50bc4428a65124e54b4a918096aa5b306c2f68c4aaa472bdca91542f908e50baa95c40914aa189aa94c733095e211c420889b2902102446c8a550c4e19bc3448aef2a4e22145328e5b2922025c57b8c1b0bb630b2a93cafb18ed295626684d1003a2952a92c54309a1548e60885ed1881548616482d7273611bc2a1881caa3f4804364551da4760d42a8dc06100c6102aa8cc4a70999092e427824aaa2f544c6375515924e1bcaa89cae318e222145328a63124e34fc379885f2a232f9c1ec8b98aa1f077c15654ff94ca357ca4454e598e6178660385e51859092e2f090d5002e0b3c6bc824b0e0206faa6ecc6d18de536e44e8c70a9af538c4428d0d29c943560c2817d21a9092e425824aa9a710ec1a3949b91b620daa4ccc230bd22d6a125d4d70bc2379c42382c905ae020c00f801b095e132c27680610a8604a431394d32932526c44d881d0ec2092c41b549ba932070433782c905ae104439994ff29b62214a4d8a64a9b7070433794630e661a24a6e875d29b553760e088410e661d8440e88cf2a0253745e78c4f17ce31446208b7b16b654368d3950b9fd64432a80cc07189617e45b254dda8c65372a7fc1c11082020c00d8ebf18b231ac63b92330f0e281c52c9241253a2fcc5d2843b03b603cc2e89496a9330704337884128c60b2416b84110e661d7c3b1881d03b6226ca4094990d12236421d9501110a299449386f7179e2ed462b94ff17315266a319509110a526453255099812541e2f28c2ea9af17846f3884705ae020ca6b801f0036104425787330996018403194d30252070431388410cde3d3c27586890b722b1c3a8875503ea0ca441b889b18e253d46cbcd972a0b1bec629550395c61bec42f8bcf079e2e62a80c8411d7e31d45e08c77174a53fe1e78ecca9fb09cc0df54fba8be31baa7cd46318e253b44428a65124e53de37994f595c631baa79cc2b0bba2d8aa78d395105d53bea308c6ea9db2dec6278c51176a469ca75ce5d1d4553a662e91a718c9539e46b86c6a9cb0014a448bd6a9c72e1c63a8ba506ea2e1c6318c7519322f02a6bc5e129ad536e4428a65124e536aa70c8d31039537e6858885285b50b460e54dd95de1bdaa40d48118e9536e37b8c5295df21045008a071a1629644428ebf15de31daa6cca01140e342c5238885105e31d2a6bc01f099a1324380853d29a7534ca6ac18502fa189aa69c0171af20b3c0df54c98896112400b549d829204a22f0c085109e021c423845708a652742f08701098e52cc42094c90d361a2c53094d18eae532e3ad94cea993212c042808708ae4234229801b2992532c9bc875b2256533e6379461299b00145ea5379808e4de2a65c087010a114c3ab8a610b0e234c366920108ee15cc40e53eb800a2f629bcc76526f20e2c0df93eb049d532686b8627298f15bc2e654a3a8f631d4a518c76a6b7342c8d3508d810e021400d884b043a06fc9ad827b00be04a4313856f0ae639222f0c085109e021c423845708a6007c00d8411095e1ccc26580610a7a150c09486271096210434d868b0af2) (ReplayFast.packedGroup 6 0x549e985db13d9513ea27959f8fe24afa9c1c4090b4e211cac9824b2ad637fc21d87590e96088c9c1543d8bca274a9c1d56b087629843458019287a4e0aac9c5a70876211cab584090e02104439995952b265674acf94dd2b435624777d4871ddd567e53088d30d8e150c2c38019099156763a5874f2b2f5374a958c6d2b1e17942ed8bf4a2a311d48a85593aad6169c125843b2b26544cacb559b8a7a12a426455138b9e544c2e65599881255ac2d3824b08761d64acb8ac70b0e234c3668477034211cca7092150ae64b643135597a5a636842ea5595a9660e1429e8331293a189aac9d56b27ae1732ac5cbd918ee2e140da8ba2aaa32f5c63a90c91741199e5d7866716e953e69cd83328b4f21042d354cd9ee620baa2fcbd717420c141d945a7aad6211c229824b05920b3c20487010b4e1314263807f276f16e42e1c0cf019a101c15680648b4f4edc337956b108e114c169844f08121c0420887332aa21d5c3a6875b299a169c637945f182e562ca7c88852b1e29942ec85c31cb62ffc7218c00ab1753e44428a6513be563c2c8958aab1f2f248648b928b4f33c41c480d9065a0f046b8889b18de305ca7c888514ca298c4ef8d3f10c2169cac5cc291fe61722a69ca3f1a16221463854cd85a6113c34494ef29a633c4a665551a76e19bcab5884708a60b4c16b80870812104439991ef2b16563caa587312aa2555c4428a651abe20bc7b98759173e5646a43837117bd563eac58847276e55ac22982c905ae021c20486892a82236440e8c6f0d1255ac229808705920b4c38084110e66563c8f78047049e00145cf8bc317ae0dc4ac8558f889e0d1cac75591a3de536c0028b9f105e2a145678b111786357c147558f87421d3c6d085d0ab17211c9db84092b16563a720c66f285a521c5e38bdf1c822dcaac7d56b08a60b5c16980872a961cc422791ef0e021044399951d06ae537aac6c0cb0165537e3379589105e537c51f558b8d122b1a9dbd56b108e114c0438de70c4e2104a4e85b9276d562663a8c67180a30ac62f91a709b2561e72e8e42ab0b179c5a65583979217a45a6556f87922fb2ab5c0851bce53529dbc847089e1024380824b0822114c04382d705a6379c3138109293a4edc00e80b106a2173caa587312ad6440c67894d11062150c363556b86ae1c0439995690666546c2645569a3de5544aab882f148228fc6af89951a16220c86a931d27ea2a145678b11051e2f629fac30507860eca9dbc453010e379c313949d05a60b5c380807f240204a425384c302961cc419985cd27ea1d5c9db94d0a7eb114c043841123de5544aab93f511ae0c043668c82a7eb114c169844f0eb24fd2aabcc1917ae319c6158c5f17420c142c88f7b8db63dec8d35551983a30bc2ed8c74a7eb50bc9fa5503973e43245ea54db800a2f6a86acbeb234e2fa26cbc0870899102642784089a73179c5b249a58f7e222a204c841081243541258411108e34e44d2956908ae481404382d32aa2365c344954b29b623443988837072e1d82a6dc66f29ea12bc3998c6f29b6514a6cbd0d52ad2540c22b80870d4e16e420884af2ade53bc33794f50e661d54aba8c712ad6365aa81d0d52ad2115c04386a70cde4354ab484af18de53bc22b82c905a61044399875f0ece31c44428a6514c6249c69f95572aea540c0e09400aaeb16e499e80cf27f61742ab4d0d5087655a4a609574ab031d54a385575aad243546ff866f095e29841c68cf908de51cca7794f508221ccc3aa8c71110a2994493950503820cb4ab5c00528ab4b6c5c54dff887655aa23dd0d52a8a379c2b3847a934b34e4423840921aa1044257873328aa234c4d28457010e0b5c16982c92aa2207433786890d7e5534aba875d0b7202d489c8837292e0d5cabb949514ca222ca3f94931416347498e8e971bfe0c741e792daa63b4c745cd55758812435442389a508ae021c16b82d32aa2515416486891a72234c40e954d0d7e19bc2578733224655d4aac957d2aff31546338c73180a30ac62f92f38f0e4bcaabec89d0bc155ee60295799f8a2d8aabbcc69177e2e8c6168c6116ca1efc79c8e63111555d616482d7103a150c265801d082212bca2d8357092e54848f0557397820d7c5d25559985e3024a28c5e518e92696a2a8d39108e43541258411095e1ccc21d912b2ab219bc34589d70032005496489a51276275444e86d50f0e5142aacc40928aa435484f95590c4d55c626c8b22aadb0e1451e54559a72211c20490d5049655b422b808705ae0b24aa89541103a226c46790d508ae021c35382d305ae51542dc80872adf368499e85d0a8ab1d4c2dc8731094e01040679454aadb34e420490d5049610ecab69568995b5314a458a011416283468e8cad18b22f6c5b38b8706e62932ab6d56b2a762982ab5c69b003200547a45569a1aa16e4a4e909f0c4d559e2e795658b9a4b4ca89c0ef09c6010269cc8470812435420884af0e66114c227808705ae0b4caa8866f1a72544c344954b2aca1cc4a3195672a2f53eca8b55678b7233c406780f4aacb021caa587310ebd544e04388db0d4e544c3af87612abf0e3c41b5513a9de236c33784af0e66557c6b8875518de554ca8980050daa2f4aaafd4ef0e6619bc25787310b960d44aabc35728b534e686a884708a6554433782c905ae021c2278411095e)) (q (ReplayFast.packedGroup 6 0x1c0431484110e663b04adb85cd29ba5624ad5951d2b66297c5cf55b78e9e56daadccd790e6156de2e69596ab1f31c4a8e958f2192562e5c885d9171d53063de8730a90f5374ac54ec1a40a3b048ab844e9d83506c2ea83471d81506ea6f9487182d466606a83328cdb11e404a801d1082211c23584c5094e1c042a4862908221ccc3ac874b0eae19b43289199089e455c2e694e32b1253047b895ab2a3a42fc7f88a5f14ca47565c4931d191d455e06a9156a3331044336865100ca007c8cc801d0c52506c00f85cd23aa226c8f782f5087610f413f8019055a161cadac46d0d9d475620895892b565474ad988610782502417a843b23a954765e38bc50bb22f22a0dc411283617541a3951ca83752cc8f7958901aa506aad9cc1b2b63301c2ec8c2cab572944685952b012e521cad2d1a71825506ea5991ef06620ccc1ab882f148228fc69f8d0b283631a463091a718ed19b633695ab240b055c0ac833288f311ac38080950a92569432585b50caa211c90295ad08f2113c8ab94d088f31c04a65959d08f1115e0428456ab5f0e1c19855ad8c962b1a902c847012a569432a85b508d6192c38084110eb21d2c3ab95ab240a455c22752058822192c32a95ab0a92567490255aba94600145e98bd917a22f5c5b68bdb17162f143df83751106343401852058c96195490295a98b9a2982902c4ed010a15a490255a79792038c5a655a59bd60252ad0d39b0659566623984750d9d55ce5cf8a5f17a94d069a08c6caad731b49a08c6e88d7212c235555f830254fe0be80b300f9534e7ef83b0a8130f3c1e48b8c9fe32f645df8c6118e63fc45c253ef979e25745f350bf9316357c4178bd71706317c85f8bbc88d7025430e846a866b4e6c19a520588a62364581c2d727dd11e6227846f91b635c2235d4d3160602542a491252812211c2e6865526c616d43258629095e1ccc265801f08d6557ca38827f0eaa11bc902916688df33e4ab6847908de54faaafc453089e236c04288370fe20d141c787310ec111ae13f87330eba1d448cc955f05ea233c41b8d6d08d654faaafd4630822114c227818119e254f473e955baab6312c4538bf0aab7228444f8be49cfb00145e98bcf17b21e1c73e553d98b2556c63b54d3a81202542a491250b9a4bbe3258a60960702542a491252812211c2e6865526c6192c3148411095e1ccc043808305ae0b4c164954129a6007400f873114c22c0c97788cf14e12c0e2278b030ec2236caaf4b038eba20744188b02a9a70254a42c5490995115e0438456a907231467c543d97da22946365409812a152426852efa9de31bca7a8e7da8c6217452b8a51124e342ca9386f328fe220a4fbcc1b185a176c6394095909602524a7d20f066521b61b2882e8b4f2ed41b58b5a812b213c04a447b9cba469a204d43d13ed092e8c5894e812b21042d3956b08121c04125884710da131426380950eae1d3423d8457010e01fc6f3830109da55144eb86a711a254f24ebc5b9015a174223dd59d289d0256204886d098e131442385a72ad61c0412584110e660254a6e847b08ae0b4c164807f1ce6275c33794d31cfa31b44178357280137fe63a9573105d275e20485a710da092c423956b012a275c23dc4c52ad610ec23d8dff2812298223dc43b2ad6559c23d4095881221b426384c5108e169cab587010496104439987590e96025422b807f25de19bc73994830d1255eca42954faafa5422a42d485298139ce9cd8e72a5df55ac4ebc457010e553a04ac84708121d2c3ac886d098e13142d3956b0e02092c20887330876566433792c92b3a275c4428a651abe37fc2089589105e298434592ef002a0dd404a49d797b6275c3458004ab3b0e14007832cab3310243a5886d0b4e566423dc47b14c153fe8d38bd1060a0f3c831929ca7071dbc1d8486d908e169c20487010e664e0c43687570e9a1d6c20894ff2b3a533c3448ff2ab3b0e4c196846f1ad9564ea778c71110a29945318e5b1a7e311c544952198d22efc6308ea317092a265448860a9ff55ac22b80871b42379c2088627293a455c2e68ff398e231945ea8c29177631745c08b9f1fe60c1436d87bf06b63aa2a6bd50318e1501e18294069cfb5224aa8486d908e4e0c2d384090496104473e866f10da535ca6e8733173e31c44428a651abe31b4417835f1775535e33787330eb21d2ca41868929c6535aa79d57d29bf53cc60c54d7a982555ca42d4ff1109520ea5194d7000a3a5c5c5486d849610242d38847270639f4ab58457010e0b4c16b9483290a0b241698765008e21b2a42c8472ad64e0c22b808705ae169c204870108221ccca90832d06ae5214aa0868929be538eabd85e1113a54aaa41c731094e13ac2e58d69158d39f6ab58457010e379c16982d70e0210443998627293a455c73e948329ba5684a6ccda10b99520e6f38da10b9a298446986c70a86132400e92010d953696ac494891482291c51f89951426342ca608883263a3a5c90b8da52905485e5e8921716d953065ed8bc10616538a73ed59d0e6239f49fd52c9a9461a2c4eb8019002a536496453838b4e10ec423956b08121c0412593830eae1d343ad959b2b26568ca6094d0ab470e349565593871a1c04313949d0662513e89594d0a707169c21d88472ad6092c20887332b2637fc9c194dd289e562463c868b0032) (q (ReplayFast.packedGroup 6 0x1d640428de72cc202541aa822300362044530565f97ae597cac448118d1e4804408868f2a3d38de5098e36acc72f645e6863d178d597e20b8beeac972f4420b8be8a883212c0428de72cc2211c6489441098e0c04b2f874f09da3494b31964b14c1598e46b965d14c159860c19662acbf212c0428de7012a32444239441098e1c043b296672cbe1a7c3138df3024a05ec032807d0baa35a439288d52cc20a740df565f94c20214263965eaccf3244423884b288202146f384c70602235cb2e8a610d3e189c0bd85ceaccb10745e15457a8ae31d2a20c0851bce51043a784ed0992150cb33964b2cc927f64fe8bccabff2f5caff9588accf235cb2e966598f21a7c2ea966382f6189aa20c0851bce1c043b284c90a865104b258ac6a0fb41f460e54418106018c13d88d72cba31e434f8627024a05ec03e94410ba95976347965d0c4d59863138df3024a05cc032807d09260a640df54d38d7e124a71fce3f1cf22f64a698bccacbf0c04b25564d9ee600145e68b8b17b62e9c5e1964d07b21074358565d82e61b328d5d1ab049a124ab2dc3cf191e2e2264cc30b06d232628e2c03d007e4712b2ccba506e22fcab2bc41717a9595618096538b724c8c3685651870e0cb2b27ce4d18e159365758c7085d70e2c00a821305d65002b25c68f231959266218dad17f5591e77794deac8b0edc1d982bb04c9590e1ec8bc2ac831f4c44c563f89b24cc2b1ecbc9175e2f842098666a3a305548e84a899512311ab1dd3df03a558e65f68413177558d6b1a8bac9e9f0c2c5de4a4fa57e3d3c5274c919082324265bccb7105d58de056803cac6b104c5ef56339776109c5ea4c9190963242b18c63d188558b61af83771695589e5e78c8f1769582e51f8d0b18e257a65dd8add17a950be5e88add176d083610681bea72307640df502b824a01f21d7c3af042650bc1aa4c9199220254b139485099a211c9c8902aa903079419654538d1217329c8c4cb00c2150c9c8540b91ae57a436653918ebe427ca6e94f5095e1cccaf6866f0d1e1a2c3448c6f2b3e552c10a87310f7a4e44aac888114ca249caf99452a723491446b81789cdb39b4a404df7a46e37dc0569390a057133442384af099658b4815875f0b72502c53056079b2a57caa05c66f00c22354a6e87330d3e1a6cacf940b2c16581c1ab8f55272a0bac24a540ba7b2502c069562d89960184423875f213e133431392d92c5958be94e8b96ac5b189c2dc95450b9e02bc04280832a9601f43f882110e6158ae2c8900eac5307dca324243a46e0e1c1a68243041e00fc05695aeac4f32443b356258ae6379ab11c1df037e0a741995621949e3d3ca8f868f0d16005a240c3310666546c240847f0da132464258c90ac3f2f0c20e8ba6a17f42fc532561da9460012b0dc3cf076d58662e880ad1e9132662138c98ac2f0e841a64e3f97e62f8471f8be4a5bf52741994e979d2e4b7ab0ac2011779584e6138c452bbe35fa648c841192157762138bacaa8f50b463a545b86ae4dfa964d2d3069d39b6a2d882f2bbe57ac5208a3f1406342c57b95471101324642395dd158e1a243378095095e1ccc26580630a8639b4964875328c65564640889b23de0bdc40e87bd2c222274a3c8c0518be30ac6488a00ac23301c6308c2d2bf236b4aecce5d11153206aec960719020dacb07cb550bca2d42964c6890d161a3c33787330ec65564b0491ef2c1a005c964560d8fba0bbca705609ac12582e5eb8c5518ce31cc5de878715ba365457356099ec6581ea2d882f2bf2290450195f29cdb1a24345868f095e580c3b1866f0e6648dc96982ed042637dc1a691ef06ae54dc5659481003620bc13e8a3f05b2342c7365605843e0d52b01d603075f00541d7905906a9580e3ee821f2a99580634d869f0ba22a0496990611e9131ee63d8c85171157fe2138bbcabfb00145eb95fb978a17dc5e655f997b2109c5df55f3abe2109caf9552798b231ac63b9527190e2c3aafbcbd918c231a45df95f58f7e323aaf9d5f3179d57c6af88bb4abe72bcc5e955f197723d8457355ddabba163c84f84cb099a150caf655ef979e2f4ca2a86d50ded57b631386c902e65512af5cbcf082e2f9aaf4c1730089579ea3186f31ec2574457b885b1dc22f4aaf2c62725b248daaeed5dd14c1578e5ec841717e157863df8e78a90347bc5eb8bef082e5202aefcbd3082e2faaaeed09f099601842a495db8c4e4b642e755d997ae2ef42139480abaf073c5d155d585de20722c7c64b0b1d3fc65ec8c73170a2efc5f8836908263fc2ae9c41317cd57469f78861161e3aeaae7cbd918962fc45d190dd16c9573696b8b96812b213c04a55cb9806572661485e716c1571e62e87bf18c95716345857aab8708045c055bb8b9a56ec2e855c18eae132aadfc2cf05920ab2adecbb506be2e62addc69b25a556deadb8c4b18e622bc5f855b7ab6e2fbc4568c48ab6f22a44558be4ab670604969409590960252ac7cbcd178a177c5e454d393fa2f22a1ed40929a6297a8abcbd714be2e82235c3691931025604a861d08d53fce6388c47114e2fb2760d43d18e119b6328806488f3301c2fb8c4a88d711ac380809508221ccc23c801d094e131442388410cda3b043a6875b22ae1734ac7889b29f633e47f95157a40a455c22795ab87124ab2ad2cc152b4a3072760c841108e) (ReplayFast.packedGroup 6 0x19bcaed4e379c6e2f445db8b7d285e109c1b490be9c6f32649c58f23294132665e98b7f19322ee263ec4c900c231d4a168c7c88132984399884b19220ebc3a58759108e0d4c4d18a4f0992150cacd8811012a1024a1a957d1c6e234c363866f0d164b2271bc9a3149e52245238a13242e3dc47208eaf0c4e0424ab44a4f97ae319c5c18c5f18322ef4615830b1d461b6c2c8909888131ccc423884b19220ebc3a5875906a6268cabe8733108e212c64883af0e961d641a989a30992150c4088a4f11a61b1c337868b08120bbca7087bd1ec63932527c4c92b361c04399951b149d268e5ed8c6b18c62e1c5e0907d0616080436d8e37128d0d4e423884b19220ebc3a5875906a60254380881118f6268a9bccc43179a57845f249f597a631a46228beb16fe44345af49a38e6613244d1866f0d121a6ca5184ed13ea0014a6d8bd720472f4c5b68bd117160dd481149f580c24ab41c2951b0ba203bc8cc49a389920184acd94ab0c4e4b642ea835509da021c1114353908e32441d7884b06a6268caa7957a93471ccc380874b0eb2131c9bd95591e5e4de2218c7bf0db6390c71a888100720afc2af816f11fe27d44d18687086236b45b88009171d4deea5991ef2ab2597c797d60f1f8a3cba240cbc5082e2f721a9ca6119220ebc26485432b36211c3a587591022212c38080950e660d4ca1a952b0902234c363866f0d1653cc964d52b25924de65eb8b832b124c260048ba0a593234c20482ef29c2123c3de93088813005c00a8408890354ac26480612b361ccc8f7965f1ee620bc5238a3f1426342c240866f1c9a4646442848b8916577a240c7330c4e042496c95692bbe592c3df86db23221c621a9c481293a189c345952b06a647bc3f54353870a4b2417794e1258a3d44b1b83528fd73904b2f448b8f7e592a1d7c8111096211c6488095075e122c63d87eaa53717448d5c5cf0aea13b28b8d633110531ee5638a898d125514a638de68fd7122ca6e87012b36132403087eb18f6423446a8c7118da2a24a1a81a523552a261c88c7d065a19bc1e095e914c634fc544952ca11b1a24aed4c7b89920184a6e873318f631c463e866f2bd229946af8c6d105e3d7c1b48bba98fb566caed4c7b8eca132403180612b3653743448627293a4b64a5485d500361c9439093d704fa0b64a6b847d866211f419947eb8a86566ca6e87010e66546c3f58c7d18e21d3cae38c6d149e31ec4178a3f1a163b7c4419665177531f6acd94dd18da31c452794872c3a2e7cb268b6d174e45c45e14a4f865a0d5c4178a3f1a162bac33792df0c4d1fae46b86890d8d122ea6e87010e661faca0d84c718fa1d3c63895c72bfe2eec53085b9211a122c3378e4d06be2e7a245d08d149e55146f38567010e1b240d084890916034c023824f003608a2846d39b253531f653087eb0e021ccc6368c71098e5374846939b18fa19bcaf48a6528b60cb2846d4dd2a0531f62638e7327365514527943b0ace1b24244832c8fd71ccc3f5874f18fa131c53094dd18e257fcae388d7149e19bc9ca8e4c949f293c3634c7da9ba31c4aff95c711ae132463c85432a361b1c3378c7d1c991fae3f584c718da298463894dd211a19bc5758a651abe53c2846d4e7149f0c042b395448fd713242a18c6d18f2235ca6e8e410d8d0ebe408884b108e32443808095075e293c3b287eb211a0e2c54091c520c24de2846c8d7158e448c3449077a6461b2a3f5c7652b3613242a187eb07162a048e2906129491fae03087eb158d293e380809520ee03bc01e908d1bce567c7a88a4f0b965514a555077ac0a41dc1aa47eb8d12502c31345c3ab8e39321d7c8471022212c6488701012a170c3a787eb075e37dc2dc43af98e2571ca6e873311ae597c91b83af14c21a2caa285672ca50ebe6f392d3075e084c313834d0cde4c261ab8e4c8fd713bc3f5959b0992150c984923726f65714530537b87160bac969906123894c260308c712b8e5374399951b2ca22e7cb2f93090cde5792984d5911c9934265f085db17bd170e42394dd1022212c6488701012a342426385c32b3a535a6d2cbd321922e72311c66f0c4d170e64880950e02211c42588111a12131c3b28da50b1a170c311908d0c4b58dc2dc46239bce1a9cacf8627043e4dec058c0b10079170e76d960505fe567c13f808106aa170c392872301661894311857a9b4b211c64880950e02212c4088d09098e1d94a6e8da526121a2c84680812c6e02c431396250ade1cc41a4833129ad4c2646b96551a11369664880950e02211c42588111a12131c3b28edb2c0a0bfcacf827f276e0202684c7651b4a3424acb83851a52565419886a70aea4f84b1b4d098992150c030959b0eca53743998d0925b2189c337868b2a96567c10f87310f7a0d341ab83852c9e5542684d6051a12567c345834f09121b226d2c4c911ae546c53084c90a860184acd87651a124b64313868b2a96567c10f873105a206fcb1b83332c2d3426b02959f0d161b1a408c84b192202146f3966128821d2c2768d252612020c64894410eb21d2c423884b010a379cb3084ed1a4a1ccc38088110fea3424313868f2a8251dc46c881d05464dc4b0e958e9a1347bc04182270212049403e81bf271e4dc46d2907b2bfe3abc7b9882f1a12485a83dd07b17b54c26530868f11a64c22408c0830e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5626aeb8b84aad3234c363555397d210745db5505943a1df2a7ec84f01a953b65da8be7083a53b2a73cbe70f0e2faa9e8c63d1829498657b8c871c4549766128b7517c2309c9748baea2fb304c5b98bdf182a4ba45d649d7a6aa2eea266d4fd002d0d4e5ff85e51849035642080d4848757aca7640d58042211c1a98095099a035412187510eaa275ca674e09a9de540ca3749d7a13e132c03085490ea21d54257873329de16e4067884b29ea3824aed869f0d363d24337959f04363e6c4eb839318e257a46378ed794ca298c4938d3f2a0a0704779832c93af212ca77946f13ae31ba704c5b9109653d406794ef18e232b41c98df71a9e31bca3395e914ca298c4938d3f2a724984a824df7acc203d2656c8db1ae231bca3389d7a9ea53bcaf4955314ca29ac49388f515ce27d2121c0d506a613340108847012a12bc39982430eba570484f80610a9237dc2dc884b13ae233c67c9271015e382489686272b1e19bc0028ad59dae563c44f8cad084e2eca4ebc5b915aa576c34d84ed13ae034a56ac84b28c654f4aad8ad525920014a4a8bcd17862e9c8be8bc895ab034c825801b015a189c1aa8223010e2b526fbd5c10eba2d142a4806300c2427c257951b0b72033c6fb95db0d3e1a6c27685d101e60e24b004df790961ccc6fb8d71292e188eaad86229bef212c399889b106251bc196925d1f36188e2c78e3f2c262bac3df9468848703541a984cd0042211c04a84af213e132c2a482430c461d8439985b9109637dc70494708c47236c3b087330b7220dc1c78e092096188c9784243a13e132c0308549095e1d8439985b91096090ca7394708c431884575458fa592299453589271cb623d490b89f515ee0cd206ac353099a00844238095095e1ccc2c793d10ea21d5484f84cb00c2150c42595ed2ad219bc345868f2a96567c06a957d225652fa6d2cda52bd155f63a8884b29ea1d5439994fb28de411c5758da59b4a299449395ef15ce43245cc5047a08e54de10f834c81ab448c42595ed0d161a3cacf866f29ea035406791392c4201fca7d8f51038251bc5758a65124e5412a37c84b2a6d4f461a984cd0042163c42384af0e664f443ae95c1119a427c03085430d8e1b44ab4866f109620dca31835702f20e4c8958487292e53843de9611292a299444595f31402282c5068d1d242e109c55053d186a6133489180210b1e211c2578733213e132c3b085432bda55a4337868b0d1e4f44a3792f111a2545e1cb8836a5e3212c63894632a2e4bc4af1546f819e44e403f951b28dd55de445952d9cea298a9dbce751311133601084cc9daf57e4abb4335976a109ca7640d580c60e247cd913924ba546c196402190820d4c3ad874d0eae1c0442380d5098e00842da83350c96534219ac7331dae0e4c19a4ed78c9653bc31488db1ae220dc1ab884b276e18742e685cf09a6036463895c72a5a2db45e88bc3174e080420e8ed6aa5b571ca27cedf14ca262c7e78bbaa76f53bc6378c712b8e38fc310d3b714c5008606a83530e9a211c010952d0b72513caa886211c13412c7048626aad31a24af655518eae572aaa7c6270d8e159c6f3512da25a30baaa0c5e7169144b68968c08aa5b00841a9875b0eae211ca8fd4fb29ad42368648b9e8c43495431085cc8043035426383530e0200846f5c3932b41008606a83530e9a1d5c3808847012a37ac846884b0e9a16e4068802129cf576c704c69f0d364cf427685d080431d5c26391030e9a53ec3ad873300423822881c301010a15acaa24021898e16e40688065019e1d343ab94fb0e021ccca8f81790cde20c4196829d004258a40df508d812a0d4c42387010eae1d3406a8deb0eb61ccc92a884b1bce02142b885670b9a53ec2dc80d1008a1b24704c8db106e0d5c63895c71c7e29944c58e5b2c7a485c5dd8eaf061632ac5b04deb9a9e0e2419880cf109635c446d8deb2cc22a2407a4deb9096188492a8de70b9a382206ac3530eb61d5c3808847220637acacd806110960354a67908d298f1d5ca545047906205e206ac54300c2566c6f5875b0e9a1d5c38086e70e66411c1c9832d0662568c89c8c710782035405786270cde58ccac954ab884e2eea823c0610e6653eca8d919906660cb4057835710620e240bc862718e219bc9648aeb14ca29ac72d88f5188e485c5dd89f516c2259c8238ea316dd52a660b8c030bb230a2a52d5031345521e62394779852516e2f18b60a89b313c5be8be914762e6a319c1cf0c6628eaa20cc870de550ee75990ab12b950b6aa18c6ea8374f84609540b982e513463753e1ac6231829dbcd3f10214bae975895ca75317342698e42a71f25746e08e7886a70d4cad68deaa6ff2184a048bdb17164b045e14409a75210222edcbc70bb62f22204c82f06f61022759c2011d654dee4309409179a2e2c75a8bc299235024b218b8a98f7295c7b9937e90232f544ae8bec88132dd42ed8b7286a721041a943afa1da2fb21a9c84719221ccc4258811075e1d2c3ac835318f61022964d5211cba57da63dcc7b2ab23cbc5eb8c67180a2e0c62f8bbd185613643df86db084e0c2c7548e4186ce2d8a63ec0e31f9d10261a98c91075e1d643a5884b108e1cccacd84c900c2102484694a318fa390485fcbd718ce2e0c62f8bbd0f7e3c8e7518e5d191d390663e959b0992018484694a31c6e) (ReplayFast.packedGroup 6 0x32044404db5aaea3696a7a8da518e136563ff808709820c0426280830cde007425787330d1216e46da889b10622344a378d950eaa57fc8eb92f114ca298c4938d3f26113656399946f0cde4bcc0688d9514ca298c4938d3f18de1ccc984d5391d76498c62952f38e6651bc344866f19022b2c1a795e89b6b36d436847ffa5221ffc7bf869b0d3e00623ffd29129de19bc25384a9003e00742578733098a1ffc979946f26121d5463795ff18ca29944938e5b15ee5242984d2df29de1d848b38acb1a9e540a979c7ff0e6656043ff92df0ec2459c1c68df7069d4b7e2bc87f0a5231a2c3478018a113306c8448c4aa3ef0e3c9665049a7a23112823c5eb188d3656aff90472cd53206a7a8a65124e314c530ca6115ce2e72530cae71fd22dfa409c26b00c9163e420884f14c2025c3a8875d0eae53f442584a7003a025425787330b1e226c423926d102613440308c81183a31ac63b8c09189a316457d87870c7a17645038c2f14b21a6c34f8865003206941e082ef09253206936889b1ada49b444d873319f249b444d866f15aa1a7c6404813908e49b4253801f003a13043ae875715de211c44d8cf90eba1d5c257873310262f6c6358c7718b22e1c5d294bd17812bbe9cd839323ee07bc196481391361d443ae87570cde12bc39985b920920bbc56a87ff8d3e56ea3f5d191000a299449395ee8b1f025c04a94fd003e212c530884f25221d443ae87570cde12bc39988472c02163c5778d711f361ffc4098223010e55543f595e295df4fac3f5d60115de4644aef8d950fd5163eb00858f15d54a463a8875d119e4a4442388370726536a948c66f0e6621e441b8cf90726212c0028bd317a22db4a3a8ba6a4db556c63b8c4d115a2fca640d26d0ba1298642094fd0d1e1a2c00c884b012a025c42387510d121d743ab866f0e66213c53092912a4a134403088cd095e50940229463119a0bbc89c8cf929c2268c74b87bd19025842948c8470ea21d5ca3188cd0eba007425787330b7236d4368881520924a44a9e8d71292d4a468eb88a117ce2fac5f08be925e62f728ebcc69180e318461695e30f7e576473d51b591422f9c5f58bc317d22dbc5c68787281246d2530c8470ea21a24466868f0eba1d5c00e84af0e6629846da84d100c2011489c8cf923ad36d600e85b9029e49c40224a618d1223343ab866f1b6a29828ebc9a325923a5c6404db5919a1aac3ab84af0e6618042d285b90da22054824946f0ea246445328a631a7e265439987510eae396ca48892728c61d746da86f30dee0a4c8eb8d712a42579c57b95d10f2204dc5999008a3af396ca4894952b1141268e892709c6f38dc811c5d91e4317745a84e6d97fa308c2f38b5a9903518c58d948d140225ac64085911c6f2fdc2f98b549903412460a4b1b97fa30442f98b5a94c354943684a4f91021efcb274097a9fa025c5278a61094e56a2530c4a90c4e213c00e920114c2320404294190d91298625384c50b9a591a527d4fd0952025c4208847003a4804527889b0d96528a527d4fd012e293c254884f094e2c6c3138a61190352742dc8a54963712a4423884f0c4e129c00e87010eb257f45798a61acc234945304af3a3ae4b7a527d4fd003a12a404b920126ed1faeaf58af32bc5025e420884f29fa025c3379629108e212ca5186890fd647bc347868b00320bbc44d8095095e1ccc52787532c1a580c3ee85432a4a1afcaac954d2cde12540fb83c127360d5c58d889d17ae319c62a8b83177a2e843c3929096373a5c63495f9177e315cac48ba30daa4edc19d4a4fa3de1ccc3b193032ab2518cabf889d18d231843df96108fd71314a714097812e2b1c3448f2f18d9025e04b8ac68bdb17b47908bf4812f211ca7e884f1096025c2538095095e1ccc3f5946f0d161a3c00c86890cde1ccc52787532c11293e39987631cda32041ab92cc8fd753f4423884f1096025c04a868b0d1e0064344884b108e19bc25384af0e661fac3a996092ab11fae399876326063204aac40978cde02543998701098a130c3a58759012e551c3f5919114c634fc5278bd718e630645f78b1b1891293e8c88a651abe533471b882f06ae4ab23f5c7eb17ae319c62f8b83000a4e2ca5996148fd738dca5980052045025e34487eb2b461a3c00c8689003a0bbc04b86bf29c203d496283552a563cbc527409791a6568c347801905de1a24337966f092a4e6c1ab952b2612393404b87bf06a54c265eb955726122e0ab38ca0715cd574eae98bceac1319bc34580190fba4254b04560197b631dcb0083c917e559be469868b09260bbc00c47eb8fd654aa8c8d1911101228e4518c7517de229c62448a3acde22944518be4acdf31344578bf2acdb2e440e78b72acd7275c4425669977a10745f7566797ce36e45da50499836302c5fa92f3182517b62f69048acbf2ff42f58c40acab073c5c156538ad615e440e564f97d636e45dc564d8db658ce72d8daca98b58cc6db94c4ac67227c62294a11c6a310ab18cc270bba2d7ab14d4dd0d1a50fab10c2f91039583e5be87bf16fd580662c8c6b24c231daaffd5c7110157563f088bd2ba957966338c7324c23152af0cc1d0bea2d9aaebcc270bca3002ae2cbb9083a2faaad1c69b0d162982ad0c35b0086038c6b2559f8aea15e4398559b899a086c00b559584de06faac8c3031775)) (q (ReplayFast.packedGroup 6 0x285c4c78e41067527060c88ca0874b0f441e983a50f023eca4d0c9c120491a1e85f86871ec6339a343c3170c0229045238a3f1abe34fc4ca8a131a16325490b89a10d0e2cbc5748bff18b62edc1858369084e05b4647833b206645940fc894903ae27e4831885e93f3316c51f8d0b176e323c5748b2f061626841b48c9502da45944b787c71482265469f84272066291c47983c905ca3d6c5ae468799323a8c3df86db1c86469c5668b0d175639ec440942909ae10ac47689f90bee1a1a63dc6fd004126865be8b7f2bea2daa477c5fd16cd035606a8abd18e510c62fe8b6481ab16dc218402f805e528c3258f8901aa10c644e8c5f18ce2e0c6028ba117ae30643df83cf060a10c450780971cf6134ca298c2a886335ac87f8b62805f18a40178c7517b631dc5c38ba514be0dd474c402f886231846398bd918d22e145d1802f06ea3a048d344318c5210c462f8c6722ae2e0c5d08bd714a200249ad44319bfe0cdc31486011342290421888ee9343339c4d0837516e23d7c2f8864b16e526865c58b8f2c3a17c43258b90886331ec22c8a41148e28fc6af8d3f1426342c430843116fa316c5cd8bd1001253fa218c9a116122e2c5ce961d0d5610c24d0c3cf150a2c445b68bd306ea1efc21886db0f1a50a48d38e4d0cfa268263dcc7b26fd37fe3148dff2946192c7008f89abc231d2700ce9700ba3dc4656889d142e31845c28bbf2bf23e2202ece9718be319c5c18ba1177a2f5c1ad8ea30402109c02e4dff9c022f6c63b8ba521ca37fa700d2c928d6522462f8c6717422ef45eb87bf079e3802a35ca41148e28fc69f8a131a16218490b965b079e4c72a23ca1d0ef55066b348c74a7a3301c5fa863d17f54ede3ef881ca6131f7c44c52f3888e111400b52f184023a8c1818cb12285370e6e18882a5df4d8c2de52e5a6c616da242c6c7090a1b2249dc015127519b6326866ca46f07ac4a751f7920a25bc1725199812a3b5e32585b69a4b14544f0491383860c1c0fd89129a132de46228ea3176532b644e9520886310c48d34655a1aa220c98e8655234e2cbc5748aa3051e318232acb3315da2a9c1478c688c9f31845c28c7317e22efca238ba288130a9c20740d59836238c639409798be390c63340958e6612bc04a8549012e008406a874d0ea21d546929125099616d432a864b0b9a007c423884f0812533c1c98a3c8813211ca77884f109651bc65694ce81ab211c04a80d50caa1524268809501aa195432740d58042025c04a8549109e035425384090b9a4662204c01d0a9218a439987010e961d3c26294dd1a12565c63692051dae10228ccd2ef09a1090e1218c588c4759b460840218c4602542a4802109a136965f783d9174100866d28623109e008425380970b9a531a76bd39b233131e60ba934e8c9f193c63c884f0042025c6844e7d9d5e41ea6d2c623109e008404b8da49bd7238c60d4da5ac8e342625385cc93ef2dd46128c27175e0804a5c4409881227da2edc8010d9d10262ed84091a112b56362849290ff2dcc1008bac8fd752e438e84d91801188e42380950caa025c2a484af0e66188c6f591250b9a212ca3846239b4a025432586550b6a025c2a48629095e1ccc3ab875d2b82449400f85cd1096213c56a926d28de1fac51e83890c451fae9368ed70fd621fc73e4ad5919e33e45a294972b1e0014a62946b15a9475e5be8c632aa6477a8b3c6d31b593b5e93693eb29b64dec6e08e3e9b4b025404b85491b4a37ac89285cc9c131e1c5f34deb898a53f26dac041007a174a6d2d2ef0129365617a83f5055934963a684d095e72e0462e8bbb04025192577cb8118de314c5ea8b9f16c2073c1b990bc8baf175c60b4a55978a2dc45ff8bab1d662f72353c2d1059a1cc230ec7e12629163e5d08c7317ae0f3caf240978c3a025604a94fd003a007c25484a7012e212c420858f0c4e213c42386a715de36545798847095e1ccc52a8085010659843f88d251b4a1d5491b94671bd536963b094cf1a9e459a579c4a70952007438094cb15e659846928f7e9b2b211c427862724021ccc36485cd0a860c04a928085010e1c043a6875b15e6088c6ca94fb294a37dc1aa4d9591a21b2a577c6a70952211c00f884f003a480425384af0e6613142e684c10ffe560439987612a8a021404196610fe2459c1a78d4f071a38223ffd1030d911a9e254884f0c4e129c3ab86a714aa5494b308d251efe2334b2e46a78ea21d743ab84a9108e007c4278627003a480425384af0e66173426093770d4e49b4a3795450106598411183550c451a9e3ae875715de435a2c7c847109e163c33794fd1096025c00f801d012a1ffc3538d951b6a12bc39984d11b4a1d548fb8deba9de31c4637949f2c0e57fa6d2d4ef18e2018c03087330ec207bc6d2951b2332540a6d2d4ef18e231bca7a92e51b4a0e4c76b95e89b6b1ccc380874d0eb6130ca658deb2b5631c4a7792c92bd2299472d92171d5e55bcac94d958d4e1ffc337801f003a1a246ca9525095e13446da875528e536d603187330ec207bc6da94fb25ca44e4a5f4db580c236d4a8d91992af936d639992e5227236926cac689298e1a9e3ff8083010e19bc253801f003a12bc2628d950d4e17446da92f123ae236a978c837071e03ca8ebc083260603ca6dad4ef01061ccc3b08db5043e31c43988f9b0f7a) (ReplayFast.packedGroup 6 0x1efc3c386d309724b84a3c84d709aa28045038cc314b21dec3be886504ba191432188f89e5b0fa41fa866d1e5953f601094a321ca53f4344957aa60b0bbc3eb9304a9fb0084a51958f0c96439463991ef005e315462f87330ec630144258c670f7e213c5448c2b2afe39ec2578a0f0b7a287466484fb0c4e5274a7e904aab1f4394049c093183145d61859174a1cb210487280209513192c2e7937702ea192c54485b687fb1eb41fe887693cf00644f3558787ea10d424945af940635ac2d789c6ab030e440f2824ea9e725848884021908200828e2c38b25122a048e24e9d87860dc42314deb979a0c145cb49f997ee19e45fd49a1964e243a010c02f0e661804010884b13423154a798c729343212c010802f0e6618044fc89a1189e51fc5fe8c511102299472d8e4309a617dca298c40934300bc010884b28c63a74aa48deb08f226844404e9d9d3a3e267c48bfe9d3b18043998021109655d42fe8e9d14ca249c72d952515ee55f62788e429d3b22043df8b5e93f317844fc947f1d3a52424fcc3532aea17944fc413d827a4a024fccc2715262c844fc557595162c6460089f98f7e22044fc95869343299449389a0a51f2e2c8768b8c934339ac76b48ef839259122c7d101251d146617b839111a64e6c247450b8b121462010c02f11de1ccc300802115ea2cec62f8c55180a31cc369884b18ce1e1c3df95751742213c5eb858f253a12dc2588a5714b2294472d8a211a16025c3bd88830abe268428555799cc2321c7d7557598be1efc6398787109e2f5c9808bef072227a45078a631c6a220c64781f7082255be1a68bbcaab318fc3c8885c857f499c15f8882aaaf0c0c8404021805e0084aaacbfd0bfa2d6a010cabd1e4e212c017955526c616dc010854b0f71555601794630cde018ca5e8021224a39ac84f87851016281c52c885d0c52213caf695a8aa9b0fbca4051018f264402aa3c37716bd549660085fd16bd54867d78e12aa1f234c69145f18be22e42a7fcbd112ba2fa2a7ec8d3033e348aa6dcbc512ba2f724e7c9cf29b553ce62f8c670f7e2cec55789f91102397404b4e8f941e298c71a8e8f234d46263c386d31d46283c5018d3f23122bdc25d8b0f096a19148e444df8f92137c38b54e5870a0d32a71c447088a24eaa6dcc890122063c35a54cb9fee321c91f54c784e2543aa62c0d10b71525ea4b8be4a97f17ec5a654978bf62d3aa3ac08d011e119a947d1091f65498e3eb82ef086a4c14249524fa0e2332c15a82bf046914663cd80950a3148fe3c983db10bd48060ff87cb24cd457e29b86f28a331e6c28c864d0a9d3a5652588f5148234fc1ee8e9510c1456e69f8a030f22457c9b2501b807200dc38d4fff8bea2d22170c2e1247d3bee1f0924e9cd71ccc2578e6b0041349614d928e897712ec3c886f2993321046304b298ab645524fcc88114c6287469f8a65124e4bdc9198af71c4633242998291028615647ff915493d3280c69f926287db0fb443b49e187ae11920a3c173028e0112477c02f0ec51fae3df8a0f14c6390c440868789a63bea1d2c7c92035043e0e7923281ab38d40fb9616805f00bc656405d91de3022017c841109e212c63d873300ba528ca6e91ef0eb200bc06a89f9292e0e149d2866d021e3d94a3a87b500ca3d4c2a781e31a49043e44d920129e503563ac8c7b0e66227464c8385292e4e94336810f1eca51d43da80651ea6153c0f180d4821f19b41c2889b18f6539434486cd255a4adc0d086ff242a01942a780ef01ab14544f4402fa94600bc06a405da97e017463640ab8f7e295c5288e5b1a163f44a5c405d909e52fc5eb8841109631ec37387330eb22e0c02e868722b60e149d280ab1eca4d8ca3a80651ea6078c90a89e125b214547de86270b9637da055c73318f6212c42094bf109e2f5c3ac86e700ba1a1c5c1915b070a301462f8c670f7e1b6c6398b3b15ea2abc60c94c5189218f41d28a6514c629ac72d8d3f216e50a404b94b910c22ca488484d509ae07dc1e083d10f1a23f41a8832f193e384c47280d9016a322481d8313021e02aa1d2c7bf0db62204441867b08221fac5078d3f143a0e9443054c5a97e210463d87331096213c5eb87590dce01743438b8322b60e149d28c0511a6525cabc92018cda0e1434492b70d9a48540d080ef00ca278428a9200a2b7301462f884b18ce1efc36d884f17ae21046398b3b15ea2abc5f783c9082e39e45328a6314d6256c72d8d3f11ea50a404b84d716c6010c1bc93ed08ca062c0c88c89193e1e3442f46879706317c63387bf18e62e84b0e83cf060a00244418a6512fe456a02ecc730d0e0172a5fcc7b1e4e52f6ad685b69e4f3c1479354a597020dfc5b0549f98ba38d4632549791a60e142c488150b0e4e6c9f4848ea92b4fa41a753a580c64e923f5c34d03ee19bc4258e350e3a1fac26985cd184d52365e887bf17a552261bd837d168d51d606785bca8e72f1c73c8bdea8e3571c8b8546b9442299a46ec8dd138d414e0f490530e154d6e37f87a124154bbe06892eea2b72d8c1b990ff063a306405a915aa1cb227455e50bf96e217945ba4fb5879e0c141d84f898bfa2d72720c3751f6938062fe8b489bff17f45a64cad981223bc63a4c99970a2f646308cad177e57e450b83690402263c7b649f997ae2e0c6338c5f177a0c2c7518201084e))) (q (q (ReplayFast.packedGroup 6 0x3b646008481234d36de62895eb234d122e12190892b261d5c12188470eba1ccc245965f0e66564c3ab875d108e090c24584591b6e2dc45458ad3163230046048bfb178a1e1c44f93472312001452b8bab2002249c95681c1246536de39995930eae1d7442382431efe122c6db8ed99db217ac6224ed98f0e1efc72292e09b6f211ca91448b981e2f1c60a8c1116e63074b4c889f000a0e4c4f48a0f14c63a8c71a8fd11759090e121864b0d8e16dc4058094848748a442395930eae1ccc1218bd1189e318c62d8c1317fe31845f484b911420f249304243ab261d5c914884728c61d7439982431db217346b884d32a7a20dc1ab94bb09162f646038c57170a2fc45d18655860a0f0c72c448ba8c646d42458655292630045ee8bc52d3a36da32acc5117ce2e64af58e431cb645ca245ca01124e342c506865509161c5a76cd4bb2b623b646008c0917ba2f14b568bfc9db352eca3196ab18b2308c5f3969b292257ac2c884d91142283c76c89c6ad5752ecb5585d9184d5aae3c385d917c230bc5e496a52ac152ee60d8bdf178e30546088c1d2d325aaa6dbc7872601090eac98757108e518c3ae8733134617342698db704862f646038b8517e258545df4243848652ec6008c0917ba2f14b56d69d2d571e1cab0c8a1260152ee12194632976553a121d561048552ee25c94baaa9f2f4c5bf8bb92c2a2faaa5dc78715ee2c8c50087bf141a2b626dbcbdf178e2fd45d6961516e5268e4d18db6a453564c3ae87570e66553c9148bd116fa313c62d8c1317fe31843c39139097233e45cd94bb176d48a6ac98cf92452564c3ab954f108e1d743998db7227217346b488371d2e134c06c83572d5e5aac63b8c6918362e145df809717455aae74b96af2d565ab4a498b71180230245d58097171d5abea318c59176a2f3c5bd969b084e3aa2a49c4b929255ab65008a0b141a325468e921715b23f3c55056ab978e30545d68c1116e62e443c3922a9b6f2fdc6168c271816308cb5284b913ee36dc57b56a389da5a260c095f3803a03ca914d5930eae553c423875d0e6648a2aa7c64b0b7244e42db904b2a9d48a6b5196ad28c648a45b88c0117ea2f145fe85912d120c14af956898f0e25ac5008dbb2be744e45c75229a8c648a46d68a0f1406176460a8c11246644e4b3652298bb25a624d1d4632d52268cb4492292bf236b45078a13140657ccaee859109725aac4a355ddabba2f1ab56d45918355aa62e0946313465a24b54922996e230045fa8bc5175616449148ea2ad5336b450b8a13131e299c44585d92d515aae5da830b179d5aa65e38bad10fe0c2c1a196a78b8a251ab44d6992d3a52343df859109b22dfcb448bb8ad4b30bc3df8c26ad47304cb50c5d917fd5a7e98e8ba4ad3b30043df8c08ad3751fc62c5699982a1efc60e56959316396cb4a569797b2301c5c28bf12c2e2efab15d46317a2316cb158c60ad2b36b452a569397be2fd45d6961716e55a4615082a709255a3e5df88a917655a365ec88a917995a2e62188a918c1003e0079480ac57313c6098c2517fe2edc3c384b9061658aab44c30b2d0f42649985685932e0eca49dc441088624eaa02c30b079249042099404ad0707ac385568197be2e347348b4eacff2f5462e967d97da2eec7598b80acf7316c5f58bb91d662dfab3ccc2719562d7ab3bc1e92b5d59d620096689b2f02146cb4ceb99d6045a8afc53322bd59ce5cc86d3173559beadf844cacd30794b2856638aee15cc25680808fdf021404187eea0a70e448295603a95a580c5dd566185e21232b2ecbd524822fb2b03d60718bd596e3f0962988822262b0bc4d92c2b3acc6589330a7c3304c9f094feac232f1c43f8f6d175958262a585b68cdb0fbc336522b86160f3c91556079d662ef2b01c30b138d58063f092d289bb0dd452640e581ca1372515c78b14550ce638d833912d541268248c68abfb021404387df089a2262afad5d12cc65124824878724822f7c9a48be4abdf2dec5f38eb31769579e0d086ccabcb47442dc55bba812217aad6cc5719c6306aa6dcce92b994bbe02f92eea7a3301c9e894daab53536c60355a3984230b45e48b0b17c1565e5f2895d1799564e4238020935b26b48d3558f96ba17d4609557f97160ddc5a65569859a06f41145017854e0a8c127402fa02e310a010c021005e1d7aa7ecc290bd22d82a3cc84b2a71505e1af8e1ca73b311c2fd8b60a293053c0a8832ea1cb2d345a7895d16c9416e05080c8804300846564f2da076505c46f4a898bfa3022336c26f03be4e72010c84100410bae0c2905a812f0c0c36981cf06b63a8c2d78a0e804300bc8728c5518be1b4c0108733294647bc63994fd0cda19bc344868b0d1e30ac49d82af0ec6301426c884b18ce55fc04b87870f7e12c45078a131406287453392330efa222c0e0828503562a245eb8427177a0bac565914895132bd455783a307ce098c5d0896911d21674184894691f30c144b5466da9fa0f048728c73004247bca51802f18aa317c3698b3b155e1ccc3008c051096319c3c387bf1e5a067c3368bd711f230643258a89185655fc73d84af141e16f450e949d28f119b61f483f50cda1624ab44f2da1ca317c4258c67005e315463980211136528c8f794fd180a0f0459d8aaf0e6618047968bd711f230643259376a8f31dec27d862691f3) (ReplayFast.packedGroup 6 0x2fc4af1943b1746128c5b2543b8da62f641c48395177e2e1439c8eb3040226345098e450e3533ae7bf92ef2a4649b4a1d9531194a49b431e937b14ba23d41ab85cf01b233ac5c68b8b12ce2d22a1dc35707120e54ad0906d17b62f3c5e18ba716da496c425948ca0db18f48368bf3178250ec5c3506d8c7a41b44ae8a5714ba262c47a896716963acc5a355a1a21a2f1aacec96d051d55d61479571931638a2aa7c36f018a3c46788828eaa7b0d648404a7581b229d2a98c84b2975548e00788cf1065522e467948aaa271ce491952ef801e20e2675c6012a2654c4a89835724da00141c792ef0da633ac63b8bf3178241ec53a5513a4da544c5e354db97ba17cc5a7501fa4da2f446308c6318862fa4b258b5d29fe464c5854ceba4da3abc6758b6517e2128c5d14ceb9d5e3a5c9bf940914ae294452e897f12da342c4c988f50b2e469c8a7888307620ecc96b94db0f9633f480f8ceaaa27306c60e8b5317be2e449bf919321bd443660d8c1d2c6a2dcc5a98bdf2c22358488652e9988231345bc8be5188a4ba45d954eb978e304460586d32d25025e6208c0f189a2e5c5bc8c4517661ce404b54b7801e20ca72cc3cf1cb1524e44f952aa917003c69a53b98e7e2dea007c841001d4d467f98c1713ae52da9a4c8a720d94bbe5f38bcf173231646088c4116b6105c25152e5979a229c5e152e1979e2e6462c8be71882229c0cc52c9983a303c4538bde801f04a40078c5ca207440caf6500186b60dcc5a5400f908e003c800959325921d6c094873325c23a5c2e6884b09a6535c44d883706ae2f546388b8117763194ae384270db63aa2970c00f2b264b243ad8129299e44aca8f5001ab264b2463d800f20023b5ca685099a13236b2964d2c925c2173c007812910961ecc04a85bb015a4ffa970c847025231bc964800f02521ccc5ea884b0f6653d404a8ed729de31945cf929d14ae396c6148c711806571c73d52c9908e4b22965c6d317aa52b45c08b9f17da0c1496552c9825240042e6884b09a649c6a7a8c5318e2305c60195c725c146d65ec8c1b18ee312c5b28bf11746578c251518985961fca577d4fb15dd003e423800e9c7f396cb4a89f6801f1ccc71f9593001e1d6c094918918f63b5ca77884b2369003e423959324e20e548c4812910961ecc04a8ed70b6e20dc3299363001e236a938c847231204a471f873310961ecc04a8ed729de46d2914d62718b146d66389171ab8e45c271fd1892b260e2471f8c7b274a4b9271fd593231204a4423884b0f66025476b873318de53bc71f8c52a313211c425959323121d6c0948733236a31c4ae39229227253ec8b85229ab8e53bc8b8cc6517022eeca759170a36b564c80091890eb604a41c495ab256e07ac90a80ef236a0e2489c951327724f0419751b58252415a8c4c12918de211c094959317aa212ca7a9057227253ec5f68c6518e21efc9805047a08e300a8b9c395106d38fe71f8c70a00304a4a544fe597022eecb018bed13123aca76cc393166938fe1c48fd118c904a642581289bef35847594db79cc60d02522c5f916a927f62f38b46866b1b4c19a448b96e62eb443f8b912cda56845a9433584862dd46058b5517260c141e783731cb1090e2ec85e716a504a6ac9875d0eae211c094889b119e23341218bd116fa313c6218c6318b631845f487872482297447a910d16b9090eac98129119e226c423875728c61ccc1218bd918ee31a4603954917e239e45328e5b1c8636b426985cd1859090e0948809012a564c46688cf1136211c3ab875d0e6636dc2db8629206a090cae88a511a16584c3df8e3e8487173426995d114ae297472d88f51c8627d2094c8472b261d5c3ae8733048604a45e88b7d189e310c6318c5b18c21e1c44f883706ae0cd45cd83cf039e4a7486c8a56866b0d5c44f839317d24d345ae41298486211cac9875d0e6604a45ec8c69180e312c19a85df18590cd663b85cf0b9a20dc06c84d306ae390c50b898f1f9e2efc1c68d7124da0012094c243108e564c3ab875d0e660cd40948c4d09163f9227dc9e9141d122e5ed8c09170e518c2e684d3091638845c3953d174a33e49158bc089172d146b88bf32c2a2f02094c7332b261d5c3ae88470486122c19a94630c023b6427d8129184e177c62241298c021cccac982430eae1d74423848b066a518c76c84fb0f0e1efc4fe812924da38fc9808a652c662f8227dcbfb13f2227caba41298f7e1cccac987570eba211c121848b066a1e1ca318ed913fa400444f8b7918425924ab88a0f142e284c2578a03143a263c53392331b7633240e0948b09f60e4c52292ef02524d445d9842706164c34b53888a8253567432986271bee04a40be8d4ea0031efc002839313d23f44507916713ed27f65e48dad1426299c4fe4fd193d2283c5318e35234e07dc2088f9a9db3173c2e684d31db22f4c622889f000a35c45a2954f18013b663c387bf1c862c8c50784af1a7e16dc54a85bb0c5202b4953885d24e222845f2433598b22f3c620889f066a35c4002448b8486211cac987570e66122c6278c4318c6316c6098bff18c2227c3c384b92692321c573448bab261d5c121884728c61d74399848b24da54bca5d8db718d2301c62b95e325924fac8d3838914ca249c67181c1255936deac98757108e49b4a9794bb1efe57d45288d0b1b6e)) (q (ReplayFast.packedGroup 6 0x22b45a755f797be22b460755818946591aabac41527e90e9639c83a4aa9f0f64aa75283915a4a0a8e4c739239150f618b943c994f0c0c653515b913a456a9cfc6ab273d48fe450923ea2cf1cdc8b353998d3a4e626a2c3f11a89163e44f858ea5070dbc94151c9a3d64722245c737091555c620e95748fff192c3ff550b90f259aa7e0c0371f814e2645693888d6322a435851f1811e47c2773d1eb1dcd532e44f950aa87b0c14a1e4d7d8e7235f29a6c89f2699002643c800893432b844d051f7811e47da978c36d25e14eee45094caa71f139c2e6535391424e3a975c8a125d5055e0ab93baa5db2284976530584024d4a93ac73524e906d618b81b48d831b0498252018e7248026cac0631b2950a636d9428a54b0c149524e29860638a2178c2f12b01244e36f8912aa630c14b0d539985564e62a11c38b28454d662a69358a0eb087c83a4e7d874639f2981c4592c050ff646483fca42722f4b2d4b2988764c0a295c52b1651321618b8c849e5f20ac79751558a5645528ecc5b5242512a625491d88d3b0aac34e5523a26a297aa5bc08d011e11a2a56c7c3040a52e2a27c6791dfd502604e9644a6f3302c5ef8b531c562eb2977cc2f17b62d9c5f9907d17820c2c8978e2aa2e331c48b88c5c894721042514097812e310a757cb97171a229c5d24ceb863a23e44bd45d7916620ca251c00f0bae128c4238d3d106620e42e7889b119a0d5c06c8ceb0712212c63895c7289e2f52675c00f094620e441988cd1136211c675838f29ad33ae2eb84a30b9e03640078833119a226c41c8d3d108e212c1ab8e9718e22f54ae38eaf1dbe2e7c53295711775128e00792ef09460e4c1cb8ceb1066226c46794d6a41b32c438e4fe599623a8a750cc0f113e3072675c00f2525128ea5b94ad25de52dc44d8fe50712128c00788b5109633ac5ec8bf118ee57dc731940899d7003c25185d725de52dc42588b50b9e036444d8fe5072a0e241ab8ea119d64bba750d5311d422f0c5ed8bd3174e2db420e82011b6e469a750d5231d5e3a84622920d1cc64de2750c63d23263a82757ceaf17524354ad0ce631f9d464e4ae919312cd54c6ad08c0eaa472fcc6268b6720f62f045c38df7161552be0cb89ac9fcb003c4198fe5295b211c46d4fe5801e20cc44d88b5109646d497785d719d6173c06c800f1066226c7f2838f2a5e524e9838199178e52b45e64fe59d2e54bca4994ad179a3f945ac54ad8c7a17bc7508b4ca9272f1c5478b1d15ae2f7c5c88bad2bba55d2a45cc030e7e2e02a04cc612c2e4c065df8eb317094836621961723af2ecc7598b789d432d3c5af87bf271d175e00791d71d420e4c2eb8ff591a220ea2ebcff518523fd42eb4e3183d259422cec59d1c6144760f1920c9feb475ca458ea1a3ae128c7508a8d1852475c00784a31d4233fc4688a8d0bad3a868eb8ea1001e34f27c2d331168d329e062835d194d3a867c28ea11852175c750d1d7108e3d0c75080051fea524c6104ff5a23a4c0444f8ff4a603303c5c88bad2bba2d4c44f8dcd1cc63ce28ebd1d72c6a31ba8ebc00f295e366c7bf952317aa3dfca918bed001e128c7bf94af2a62548c42594ad29f6317463895c71cf24c04532878517760c2c88294089c7f38fc88dcbe1169e179c5ee4e3fa596585c8968ac32236262cb1e96130b2238fc5db830b23ad585e0f48395241938fe56196172236262ca048e2b2cf629544128b6b0f7e1cfc71f511b882e22841e489ab14ae2994231924111060b6c3c2911aac2f2d7c5a58b51168e1b6cb0b56139826392cb0954afac6a2f54b2f800f295e58d4b19511da23a3072b19cb9f29f631c49cb90c8a95f58d4b2f8e972c662a145888bd1159e52bc5e18bdb17162e9c20e9692ac672fb4b199695185158ce5518ae9165e58cc6095695973e305c2c88e9718e2105c5558af1166e2eecb49c359051e262c4b68fc123c5597ea988f7eac6b548c7bf56339736318c9248b5cac4f1efc84c5613a94e5a4a924c4172491580ea0d8363169150ee1508820a813262c4b686db2cf53f96a048a9b15c22c9c5f28b9728763132251c4a31fca003c6768c6eaa63003c938c8b710653f967f285cd09a654c4425884724e23172abac30b06b255d27f2d53118a654c45ea953118ba128c7f288d1001e33fc36984a31fca2344a98800f10760d5c1c983971d2e52b45cf88291a3a547e5268b809fcb54c462995311fca2f52965c38910693f96a988fe518b949261e483052a9d38ae18583631c553f962519531001e3f9492488b710720e3c1c4951ea49354c4007883b1ae20e3c9654fe5aa6230a436984a32c0654c400794b7116e49246898fe4a49331c45f68b61177649245cf5603aa62305a72cc6d320462fdc5c98e5916e957b636786c702a656ae0ba8044aa63128ca91c8cd296d090e5fa82431815533e466883aa877105caa7541b86b20d745a7509da06642741d944a3908e128a9a8c8b9106944362ee8b4ea0db0c2c5d48b0b1695407e6088cc91829128e25192ef203e33ac637901f188e53bc5ea906d2a3e0e3c9a8506d86ae0e241ca906d2219407e1c98397299d128ea91926d25de33ac2518c4b15362b845938c0f179a31345f284170792407c5cb8deb2a9e2d6280fc389072a212c9744ceb86ae506c80f44a39efe4bbca91926d19d62f6460d8c5718ee) (ReplayFast.packedGroup 6 0x4ee45fe56dd83421b429dcd3b9189d5b6e4428dc110bd5b665f388a129d938267b095c5083a3822b6bcbdd11425b22b6acc1b180e17cc5b256d397be2fa45f08bdd25c62f9ab68c2a903e55b3e0718b4e9663228459856bf803e4052173c2e72b0d5ad6a9987050a820192951c30325455ace8cf8464aa671c2415487049b932fb4ae38dc8994b0c0c1ac90da8bd707ac1994097908e212c42785eb20ae21047a196b32d6a2d148448097194a54cab5ac5eb2a76415ab59c5eb27d6415ab15c3971e9556b65ea83cf173d54a6177843b2c55524eb4c8c129d2715347494ca59d42227c65253eb919e35da9f0caa715da2ccc65053d1953e2b945958ca0a5c30d74734504185da084c12b45eb909e128c337884125c241042f5534984022dba977cc7725de4c067318aea8bd749b4a978aeb14ca298c4c58d3f14aa17ac9f08c608bd72bac532898b23ae17acaee8bdf16e62eb41b09610a3af2f348eb8be4a5df2f649808bf0a083415c9299040a5c3415c820884124da213c251866f0712494c42592e128c64ab40e088390e664bbc8c8952ea5df299453189271a7e57d4ad693d0a5c30e2403c5041909e128c3379041108249b4a9791b52d6a2bac5318a6b1a7e23d49bf863d2d654b464538004a083213c251866f20ae4b44425904124da5b049f595f52d9e54ba820d2d1109e415cb5f9533259254a475792c925c24d245e68c4317ca2d645bc8bfb1bd60f0c1bc9040a5a3213c977884110964b2c9f5952f29264b42b67ca511a164b4477f8c15188a17bc5af56cd9042205c16582f8ad935b245fe56cb98862de439f8d0888f731845f88b85180e55246348bbf0e7e399c20e847aad932ffcb4e8b7124b62eaab63d6bb16b217cc5fd56c58f0e2e72a24c0f125a54126430885f20921e1ca2456c398c2312c5b28bf1177e31a40cb8363083a26b2b60c38f1d095afe4608ea4ad7b293caa98884ad775ae45fa85ef16a15ae62f596b78bf22d4ab5acc0f15362b845938be518962ecc5ac8b97083a553e181954eacff262cb3f5665867a3f3cb3256b3abba2f7c5a98b9121ba2f1a811c75b072a408a9e2ccf11af2353a82cd05927893bd61c78ef4ad632fa49c58beaa8fb51f462752cd888a4b32b57c47b1c855ab692d8b80ad57316c92d8b7ead530d641b08b68ad4f2eec5cf96a186b23872b4bc1e70e195a561818b48a917522c62e569383ce1c1ab2fc2cb04ad58d6155840eac6300f401f8350ac5712542478151034939967328882a1b7436c4305067919e419a7e8c7391fa1585e45a8e4aac270c3c47255b1a4da2202acec44701d6353aa95c06100be1edaa75c05f03d63342a5dc75b2c2d51e638580950e0d1e061318780a8b34aa462e52ef908249b2965c38f1e9544363ab90e88b2f0c0c1ac859713930c0c20e83592b39268e18192dc8d1b0e4c46890668a1752a442084a30d1e1a2c895839311a21a344e4850b2c561ccca67468da256090c251868b10821a341c988d10d1e443461193d317ee1cdc28589a30eba533a285c2ef0fae1b0424b939b0a163c3a886c4a30d1a54ac2ec839311a2128c346868b0d1e2eac4e98427299e0bbc399875d2d521b04285939b092d38fe79594e093db27b4a8e4c9986c2450a4f6d58113da210464c8c5d10823264251868d18c223343ab910d0ed238fa64ccc990db6443460b8c030bb258d2886c4a30d1a23343ab884b1c7e31a264cd4a909461a3446687572596212c71f96170b2927b64f68be91932313c251868d18c619bc97687871096316a4f6d5811082128c346868b0d1e19bc4f68c2f17c230b461193d325da22848768c290f0a1e1c53288cd184e262c3eb96131ae22dd47598bae93db128c34689ed0cde443441286d30db62f9c62b8c5916562a7c97592ed082e228487686430c8a298c69f8995206647a2886c4a30d1a19bc88692ef18de53ec1d78a631a7e2fb41e49478a5df128c3468c70a21b27b4251868d0cde23346b892ef29764434a2c54bb8b223df42ec8baa93db2104251868f0d1627b43468c1d17be19bc60d94bb182e4bb446687d70f0a584c6b894eaab03562c5c94f7d86163df284ec989067d408e0f4911d04b2095416382289cb3283c9984d3ba5aa2d522cad69718590cd619a85950db6090c42596308b2f3f048a14335866a165660996a118490cd6a8e88412b023dfc12195b10d1a19bca548595048634ec3ab875d0b2e0f3c18283171cb20cd45fb4e598b2217644b58b5116e225ec87f4d3b879e0c1472c9023185e2d546118a8d10962ebcb5284271a764a8a72cc8d1060a0c5c7a1883b06ae39622cbd0231845165618286ab0c024274b2f8b21185e2a4c56d8be1185a4bac20b83c31142190c32290ed14ca298c4bf896d1a7e26542cb85950b5a40cc1d8832111fa06ac472565f8b22597cb498bf118ee105c7c38a631116212caa456938b220c141e7896b12f65a4c886c8a122195a4e5f982dd16cd597e2c88305138e298c2ec8bdd21da3022b2dcbe705ba2d6ab09c2ed2c2542761828bdf163a2a3c60e8c1b07862284975841725da43b429b8a631a7e265484e56359096309a6f8c81f1be22062b19ca6321d93ec6752800493db005400c89ec93a7005400c801713a527b600b89ec9cef0d6473b831d03923ec2b0dc3c3060a0b7451d8b46ac271d7440c560396b2)))) (q (q (q (ReplayFast.packedGroup 6 0x16e4b1881e703ba01940668f48ac63219c38348739d9621ccb4955e9931623d4aef533780825f542db8ecb10e65a5a82fc3c320be385a07ec0411a2620e41c797d511660d5c46188c511365f2cb5885cf0cde20fc421963118e22d8407e8bd5173e2d84af48a6512fe3a5c99b8bec9d8b3b145d955df9d2e577abe8c18326795ac606c80411a2620e41c783572faa230c46288b311365f2c41f88432c633a5c63895c72c625a9e76f961f110558c65328a6b131623d4aefc8752cca3b165c48b4b1752437c5d34875972e2f9443a8bb2910f275cb538bec90eb1074b504041afaa010443485b680831d54bea88310eb64134be8888700823b2c43a948080835f5445988c510621d5482680ef01e201042e688c30b720344762913128fb52040324ec58a96130404a88432c621a9494480871d8901062538da10082021c944884308a5221e3aa904d0eb65f4407788870b9a4494030866301a616e2443c75b10821d5482697d101e25f54418873311862314459889b2f9619bc3528087110e21a42dc533786de409a443c0ef008e034c030805f09960bf400f884303e6093c0fb883f18e251f4ae396b1266e221c5ae5337a716577c99b4887ac96310c5cd8bd1110e3fac86e57d5906620dc3ad8755072a0e3cbe9d7c72fa2413682685ceafa35f34be7c08503065362be6d33d01e616e400e866309955f2e3ae97c9918220cabe3c5bb27fe02b400e929aaf8b07ac03257c3803e5f060dc8fc8af7f135426b8c8a81f70c0c5008a0b192a257c68e927d047203ec18f462b8dca30f4625862b18355ef67d083070f2a5eee37189c6af733e644844f1187b23c42bdbc755106937ce3138df302424afc10d803eaf6b15bc29057b388c6119416f89c085e30bc403245918b26164460f57b183b6083c12a57af86ee0c2405c831e8633280c91981c91cc234fc36a8b0f1c46457c18c83e1138e23f47cc9008af5b15b42bc86ceaf57027c09f8c9aaf5317e462657a787263d92bd2c5e7185d5e8e2c98c3eaf4323346384fe3994e35a68b58096994f0e3c1cb8fe3109e41ec5f98395174a2f0460e8b6717b60f0c6538d69185d3f8e7f18c3e9ad32e945e0830317e62d9c60e884f17b60f0c16e897b192a38a406c8d692a5d3f8e689838f17820e5c1ab8833174a0c0c60e8b67018a2fcc44d8fe3189a230c63b83d90c6a436abcfcaeb1b824dfa91ec36f083a48f4bcec98b051d5e6e5d3929d17115e665eb92a51741008642380212e6616dc04b4a43883a290c436579789a607dc38f579583ee1cb2bc9c2630efd5daebb58c18af23506c19d578f86c62d8abc6c2a50556124abc5c1eb0e0d5e263a79104a153057c09890a8af0f1cec5ee57858f1a1e3c47e49d58032005400b89d4af072dbc1bf8b4eaf03078c383577f8f52206abbec74b0e515dee1089178aef3475c6214db5802a36d2bbbc11703560edab20c8bd2c815dd60de8220aee7045c1db576197d61b6cbb0429b853609e2bb8c21728255dbe5e984131771574eae98bb4aedb31b4629874118055dae60284b918a95da666881e700c95d9e3a68572aecb1d548fc5763891e12541fa939b05560544206537b8c7a4deabb0cbc311f22e32bafd73917fe5d763a08c4eaeb70f0c4c25721ae42312abacced118b95d5e62088a918ad5d569b5882eaea72c2488f8b04aea30dbc952535d9af24494398469d8d3a4d7298dd62d26362d22ad6c1e30e154556ad68c6e99a742c46699154ae9f31a436a8c56ae9b0b148e9574b83d64152ba4ce6717015d1e6109167188116762ce89c6ae8b1e143c15743a022206aba0d7390e761cf43cc910516e14f369e68be8ae7f0df45b0573dae622e8a837d06f19d15cee0f08706ae731cd439d8bfcae6f379c2db563f98b6309c600963f16fd5cd662b8ba319722e12b5ac56f1bce1c14a9596b4ae671bf404a562fac5e2f32b98cbd927ea2fc2b97cc6718aa1e1c639572d8e821d0c5b8572b842a504ab94cbe10bc62d3ab93c09510821eca967d2cf18b95c961b68b46994b0f6465257239852597e2f38c02a0b34164962965eae4330845d98bcd16b238ac529c3c914a62622b89ce9714ae29744bf88f52e265732b8fc3952a99358619e8d6127ed5c76185970eae3722b46208b79179a26fc5cb571997d22d3c5f08bdd16de5c3c5d45717988622b45f445958b2a3182b8ad44d17a15c4e1ec831aae2310fc1c6834eae1f1364100836701c6454c99851f98fca47e2b86c4eb0ae55c2e10b838f1dc74b1c77157098eaa4e5a9d9d3b314795c1e3f384e50e515c164678cfeae07262cb5057019bf2005aac3c6bf2b0d3a467488880adff1e1482856fd97e210745df56fb97464a5c5f856f98aea15e439456f785960b1c39556f5859a0b4439556f38d7220cab78cb9918462ed479c8b5aaddf30bc5d28bc11e722d9ab76cc172dd72d84b74c5f318053d160308f44adcf236c41956e58ae635e4660872aadc70b5c3f856e18ef651ac441403f807e010439756dfa5462d626dac019002e36d2b4ec4e90b9958d65cc83031769560660e8c090be62d9aa8ec72f0e520b543f845738e5e4b14394456f8ae615bc39449ed8e5615dc39744a38ad21b3a19ad69d17fd025e04b83350d12213c251468d8db61df2285d52b2c690cd604b94a9109e0cd44f695810d1a142ca8e53b99bb6) (ReplayFast.packedGroup 6 0x4baaa62c5f917ba464c5e2546f90f239f44298f6f15d6298c5358d3f11ea4394ad485e72b4550e612f83b0a76731dc33a8c3ca2ff2f945d98b591c562f32117c7511b3608ba7accf5918ed3b4e6108c2d0c5e307a6f2ca3d015a4eca117c7511a261d446998629282a45fc1178de51bdb400c5b24de58c525054117862f1bda08bc3a88ed30b7216dc6f280cf227e00fa6f2d10f06ae45fc67780ed0ea233dc00f8df91f9207dc6f28e6ca39b179c6114de5a4da16dc25791dd0996018c2a182f910361ef43e8884f1cfa47345c38de528dd4736b538a6514c629ac4c58d3f11ea44f48e68d991c453b4e60f85e316ad37b63149415045e18bc3a88cf719de45fc93680ed1bda16e42db80cf01a212bc7a48df923ba427c2658dcf00c6150cb8082f910361ef43e8943918662ddc5fc91051d721d145738927187e03dc7695439909e1a7caed51cd93ea213c61b422f8ea233dc677917f24da03b45f28b79176631046268c4b045e10746f685b90b6e033c2578f491bf22fec8ee84cb0e8a018c2a182f910361ef43e88883188a299436a87872a2944fe253913e8f5b230443b87ad1ace1eac06885bd239a007c2655415ad765052824c84b209126865d9830b17ca0d8c90d92eb26a6295c2b1898b22b23c6c4d0541599de4c46b638c0ea437565c587907d909a311283dd07d108e16426cccba924362efa2c8cd990b22302a73ed07b1cfa587a902cbc311422f627b0cf61177d44f67b695a7068138867108c76a20b30cc61e8787186d42162c496cc81ef2ec420e8be281db35d446680ed03c641443a88cd1240a1fe407b94c5210903de90294c51efd03b63a88d9b01da03dc2738d75227a23347bf40f78ea25df488280f69b3316446cc513d81da1d44a758e19098a2a54032508997e218d45ef4df39cfa3db2076c75101da20ca092d6f71bd103de89e977c81db03b43a8803f297603dc0428083024a5634075822109d61cba092c0f70106021445a88c101da1d4401f94bb29d61ed403287050a7a13ac806872f04425674092885081ef03b43a8803f297653ac67b81211be603dc3da87052a963b3c04382f89be71cac4f687dd00290486bbe87db2ecd03de3a8803f0196018445a88c101da52ec39390eb0712088407b80872dea02cc08f81210a3e21443cc878281db1d4401f8dcf29aa03b42b980152dca4b14b7b96f5282a1e143d287b50f321e9cbda8ced1be2226c45a875119da032c962907503ee33dc88783572c8603647c985cb2d622144a1c8df30c525c0c988908917e22f945e18bdf1f9e42ac9a35089883a0d044c48d3f21122f345e3934717b1422684488638792218a988cc7717e63afc6268b6720f64c42b81cbb317522f045df8b4b23262e9ab58c3f1077d590e05985cf02421a92a0ac81b1032233480840ed8ea2373ca5d94eb19ee020c07682f9282a34dcac6901127b953563a8803f0e561cbc3ee93d701da34dcac687b529a9563608c958ca9ab1d44b21910ea82b03b43938221282a06146a7412581d604946a780b329aa032c2a48064a20b392c3fc9104accf179c5fd422f906623348bf8c4b1b362ecc41c8b591842038c6998c4d07262f9420e8d1316f22c9c5708a9b06ae226c62096670f7a1f441178883188a299453187870daa262c69f8dc32dc24db4655923f1c46050c299849d061e326ab33c833119a45fc41c839317ca366c699835711362ecc5ac8c2101c6313420e872b03ee0d044c58a651b723dbc6208c4b1096213c62287872e4108be3de87d11106311453287870daa249c4c58ae70df208bc1a05643a0a2373c0f18329007e42e400a87dd2dee5d0a85cc0ed2172173ab18c6930d8d57a68268da1010a4cf282fc30320bd577e1099276a6d34a94b219168a5072174430852f026a4da2434cdb9083a5c0c53242419d2e21a433785cf01b24a0c9bf86290b7243d405a824101fa34c65d9867517610906aef8d3104814a0e52b95e914b921a643480b50b7218a4bcf4f6b98ee312c5b28bbf17462fc45ec80fd21bd034e06988fb8b7216ec2a484cb003a129c7b588b381e6060c2e640d3916619bc2e685cf015a4ffc06984a700c2132a459c833113620e41cb8357008258c447d8c7718962d945df8ba317e2065c20e88b308c923eeb58897f14ae25ec685804110720d5c1cb8833113658c481a8833113620e41cb822b2f96599cae78faf1b7232fc7438a83161a2d2c5d987910c8223ec94156b190720e5cb588b4f17ca20e41cb90fcad63010441c8357016a5f2c45996b106395f2e5c78b490bf22e5ab18c0b51356269c4bf8d0b10e658c45c68db9171158c6b1896b186065a5e5d58b4b2d2717e45d95631816a26ac4bf831d1166573e5a7929997ba17e45f248b387b25402439cbf3174a2f0459e8c7690d33a5c43489ab01fa25fc5c48ba9204e2e9a434caeb14ca25fc12095e32b9d090674b95cd063a0f641e78bc280835f54434804081fb269c68589ab13162bac7c69664808321cc02097d5116620e41c788c301fa011c1ab8d13118a226cbe585b70b7221041208f37094e13a4265806100c6034c94c866f0d4a020c17e825303ee210c6388e972a162994535898b11ea3b148a1833b084e2f0a79bc5d10b9a060cbe6424184824cdc79b84caa66f018403180d3003607ca439c0412faa4cdc26384c510e6)) (q (ReplayFast.packedGroup 6 0x6fc44a535980c6024c56380cf0b6a01f445981bd04d24d642748301302b0054c09c6950b9e05d436453598b9a1cc434992de8dff024c9e08f2f0dfa1bfcc0785b7297a033c9ac854d30230a7c459807d27f612b42e685710a4522ce0df821d0e4a22cc2e853c181262b1c7979663301a1e8cc0780cf0fe21a4c69385cd27f613a40f193c10e12018c2da83010d921b1c0ba88bf0089603e2dc869d26b16036383870503d6131c032566381a219742dc47f181262b1cb31807d03c6447438484c70fe21ca439584e9043a084410d801506020e7c34a94f9033e16d436447f19ea24b7c3f8980b8aee1732b31c01f098a598a0f7c2a903dd6026b7c8572b00f1d3c9ab58058cea303ac01cc59188219d46195801a3d62a7abffc4370029598e9fd87292cc65472793c72b13da1fc2049cf2701255ff636a8c6486d72eec1b58b6084a31d4c17b8250a7d34fa49ec57fba8fa5fe62a5854d0b6d51f61c88f65273651f2bf9c7d100c61e6c40d853b2fe5294e5298df2afef17a461757f3909a5fcc3c157f587ea10dc24957f3a10600b2bf8c2170ea600b2bf7cc190c6a30eabf6c7dd0fb60052bf1cb8917163a5cbf1896aafd722e467f57e997920c2c5d757e7ab6e20f4451519bac62349c349865d01e2466abf2c8bb0d262262727c8bb0d2617347278898afc3342c64a97e115b95f8e6858c9515ba17147e757e19f1a3f3abefc5e517b95f762768da127ff00749ff5117a22e05e2bedc1750b9d5f668a48044ab4f569c36357d78b9e1b3c0ba801495232a445a757d58372088284ec0d921395f3606c8d26af3f164c96e57678bfa2d3aba1cea319620da27cac1c9000e471c18d813f1f295c865f9884717c53306bb8803f042e31fc660818106a11a8e35186a100295c0e73196a6adf700d401b927d15990b0e44082c311095b0e3ad9350ad63044cb2256a18d260c5c45b969d0b9a20cc41b934f0e421d541cc8473113142662cc90989fdb073c32d91150b6e02d42578feca7a7230c9e9965b175a196c88a88370f5b0c9c3d6565b9756586e2f98b4aa7a7230c5dd87570f4a53ac38388351d920c9443b53b38eae2eea9c2cb7f071e2ee2977cc67108a31d292fc44b0029443618b83c306364434b0d966ca47b2f8c5bb8a3b18654436b2d8c109f4b12e45a8408187120cba03fcecb0b7101f6040807f00fa00527b5c743021d267618f831b027e0a544ce436986d2080495c455f9b3e1f242af871c9e932094183830911ca40b448487cb0e31293e219835485fb0a9417e49d386e20a3a4e5c7bd11050a6614c825293071ef43c149039152497a434c8831fd645ba06ec3050b32044c06e80b91562240c4c14019860a4e1200bc303247900564e58015002e00647a493d30bce274a3c0c41d06b20c0c788447b90d220da1eac3d508f613f6b588c6e87ab0f541ca925329350f5627e8c4b1f4a2fc45b28197177e0d8c63b841d24da2cfc5598ba31ed6004c18183a311b61d5c41c839904565ac463092ef13165becb508203040a03642e7866f221a31a4aa496c3149e1b6c84083d507ae29ac50e88f508ce0b8c4b7897112c21e0464f510da09a4432977cc61177e107453291a7209f213463444fd89fa31843aa88332d62236a434c8390eba236a27ecc570da62efc5d18bf106b249b46258b651f4a3dac1d1904f04060814427830306b231dc20e8b3f15f22acc61e93b324ae42044e3886919ae26cc0528f9901be0f541eb892f121223f408a862d09fa185a827cbf1177e312c9368c77083a5bec4c58a6524ae469c8278c3c88f7318493692ef18c231dc63486db08f54bbe9368c4b109a4bbc42593b2ad9b16ec2a485b8a0072d9467690029ed749b45df8ba306063daab58cb6519de400e8018c4a99bb060c66e80f4ac87022401d824eac3f359c0689114a697172c0c185729ecf4d2c7b3533b9f7e4cec39755db904e0ddc18e532b868a26546b584111c2a0f0c18281c107620c7412d9329816a06fcaaf403f98fe139c10b874f13da5dc4995803f1db64ca4a2455a98d8e1b3cad3c1530089478632d911523c221daad1c5070f821dea6a1cd43105d56761c8954ca8df2c944238b42a7db19e43388bc1108e2ec2945c5b90b76131c334522fae663b5a90dd22f1b59432e86c928a845f33bc3a8822f219634cc62650cb845e486c75390caa43708bc7538b669617017c33449a18bc62f82117d10f072a0e2443c8357045e33bc076875119ee26844278b0b15362b845938be518822ecc5bc8b5917f630c420e921b00861d1452b8a5114ba34fc493895b1316342c47a93ed1b72356c3378f6f0d0a173c06c9081068220940fe8e3319125ecc1ee8c9e96171d4467b80ed045e443c1c489a1109e2134556946f169e2d5c5a58b0b16bd51bea37958d8bf22eaaa37caad28de53162fc8bf8a8df51bc92b90fca8df298c69f8b0f0bf230026bfc5e316bd2c2e3c392589343443c1c48357045e33bc076875119ee51bc30089a11afe2c2c836cb4d0bf22f126bfc22f01da1d4467b884b2ba12c2e43c8e7d14a2297469f8d0b11ea35fc8368b0b16aa42045a54b0b90f239f44298b0b2b4642045d449a19882565c5e68b5914ae26844c5917ea8df21e488783890ea233dc73e8357045e33bca3794c52b2e2f345d995159a7e2742a62d4c5169e2d5c5a694d58cea) (ReplayFast.packedGroup 6 0x4b6c75792e52a5a4a647d3552d904e208c453841716f231046218c45039e1efcabb52db904e208c002919117162f3c96d952cb09b20f481a5621afba449404385770ad2018c3d596209fdb230465e8d7111822104be487510eba60bc41b8357309a209c6118bf716ea30945aa8b931fda3aa62fc8c20997b2304be48751305e1ccc3ae8823108632f44208fab30a25f4c41f883d1cfa20dc1ab8f3709a61eb47548bb317522edc5e0985317713aa6754977997fe310c2fc8b5c9d5339f441388232ef22dc419a8ea88f5b60bc32d87ad22295de673e882710463424abd8ca92ef261565b78b7f30a7229cb574d09931a262c5098a6526622b646848b7724ae2dba79bc5cd0ba23cdc0c1933d0b7561465f08baf16ea30945e48eb3131a284c733883d107e5a9265ec8412f921d443ae88c1197a3eacc278d6d1725613ebe48751305e2d14be94fab904e208c2cc8bf916ee2d5c5d8970f186932f641e883f10825f243a8982f062e5f4c8968cbd175e16645d84cbd904e2104be487510eba1ccc7d5984d17ee2dd46128c2716aa073c1ad8043040232f4751584d8b322fe4c24c5e716ad44b66178599187d199e41e830330925f243ae88430e6620fc3a8982f3096283c90b898928c634541ab912d1f9e589c21380e30ccd5776aee8c1cb097518c4e34fabb05e5f243a88c4f0eba2dec1ad82011f560cec2138843179d3eaec1797c90e661d44627875d16f626345098ea31f55612646097c9308f1d741cc8836b08b308c5e48b9317c22dd400c8c24b0872ff45c78bc516e22f7400c8bfeb08330445e38b7318262e4400c8bdeacb7596c5d6583f97f22d5c2f98c0cb07b2e542c98b90ac4f2d345aa8b5f16a22d741859626b077021404187f4b0732d3c2f98bdeb06f2f8c20b8bcab06b25fc0e78b1321b22db43a28bc4a91f2dfc5b8948f16e902ce059807ca12342445cc579589a65e528dbcb9316ea46dc5f058338886124a075cbdb060a2e9201ec0eb00795e8ebd18c1c934b109c4d25831984a19fc61a41b7836e30ca89ed13d1d8960be4608d76aa530b5416388189387156c1318969138601d4342852aa61750948924153a69e01840a9930aa183020ca944cdd8a9a0aa479587b50f7107be21f834d03de37d444c93db0fbe4b14111819f03721254a5992ad100e196436641ef887e362c17792132182418424786930d7e054435d95d519ba1ed40f7923aafef0bbc2208494a8a334fc4d988610c2a0f0408483bea8432dfc3c38b7aa78f13143854f3b9e762da2860c2ef28413e967d28b529c4b196c7124feb882e34ac7f590c0a6c30fec99dc8cb10ed3dde5c98f770cf2211c5d2532b898601928d5c2a105f102b69e3801d015a46acb0c5329907e5a62065c0cb00f937d634b8df499332dcc5d6887f1931433e253933a9c4f1e647ee4df58d3200526bdc9b1133124e627593af1af5184686785b684f71d4c10b8ee3071e2d9c13d835518ea1cacbf680f12fed09eea28982f1dc60e2c5f9838f18ea0d5c62c8ba52fe231ac36a82170ea61044397872b13da47ecb7287bd1bea2f6c18283c326564ca43088e15063a070405a955f037e09ec02381d88c23134c63586d516862bf455b898112f625fc510899314ae0ecc1d88e2704c2097412f8c7726c2402c2cf860f0c2224e47ce85310ef54ca61e18305082225b44b5899712f60ec470a831d04b60704994532b86ae4caa771c2170ea63b8ac17c2170ea60e1c96393d8a8a31d4c10b872f09ce30bc60494510ea64e5a066cbdb019a20cc44d83172f420012066c83311362f6c9658bc1305a1c1438384c7098a07040f381dd00ca01f406685b90c52199463b90bd06ba2d9ac16c79918e15d3640b88190b0e12a4ba68782ad7f27b43978fc92a965afa3ebc7d50fae0052c15c17702ea0d52c14c635187129f653e8be31d3e2ec24c3c35b130d12ce47084b3193d261e1818dbb130e32a2c13c3cf13fd6096185912f1ed9608e618889f187d33d63f18cf4a48f0f6492358218716360ac0fc4e92df21732c0ec085010e114ac0dc67f1871606644f86751d19605e0a68064b0234efc2dc8fc72bcf033403e52e186064b82abdcc6317e62f045c38eb317b552f61c49215010606041118f9aa29345240d253c18f9610a4441539191a6579a9acc84b265e1e0a817c6dd205d4d2e221844100290a6623693d483b3076414c9390a4d331cc63a8bef26a62f5a905c015043609d43f282d8a31b1a548c64f5184363d4439550b989ce3f162e68691116539ce031826f241e0efa459c5d1269617323f8cf2f2af51bfe04986ff1c321d2ca7580652cc62b1a37fc6ff16c6024c5638c052cc63f149df806303d622cc3f885bb0e121c2ca5e80cf30211fc637f8b63012630147e288b3158e598c9df81eb00c61314739980d301e0a7c15282ab2416033c3f8807d1a4e06fc10e8211073e03cc45f8dd69ce7024c26286ff16c630147e288b3158e598c9df81eb00c61d3cb9993589167024c5639663277e07ac031884b109a1e8c82a978911661c1a37fc09327821d3c5638f2f2cc64efc03181eb0dfe212c42690551167131445980cf1ce642e4198839f025a49a2459c07d04e222ca9dfd339277d1bfe37f809327823cbc563874f00c607ac3858095098a4d669ac911529f2253c198833310a20e7c14e8d270692))) (q (q (ReplayFast.packedGroup 6 0x589cb848e7d1d2e35a43aa88412d760954762c1f719da49b4a9791b52bea295c52e898b11ea3b14bc895ccad7735a404b8755047e4cb4402883a9fc7211c7f14d699ad25aec42094f52c4e213c6378b9f182e2d840628bed2ea22f526b4c3971ad15aee04b88471082226c6a494faac4f482404b562189d654728e7c497091e05dc8e755dd89ce1ca2202c155054e0cac20255a7907a31c2a9accef173d54b66778b80a993233c4688c46a95f0e5c8b550d3884e434aa26c085033e1a549a753d3a6225eb42b695a6a6f74c440bb934ea6e74dcc5a7972516914dce9b9837306de2dba9b9cb8d06f22da2988d34f02a60112981d4db17bd4b962768569010a56a232acc130caa2ffa968d8471065475ea6484e91c914736b5d9310a25f22e467c4feba606506c5c64fe5808e408a7e9c019182d368e02080191fa6368c60b4fd38eb646e472bc019188d368e00c8fd2997b19d477f4c998302174a460c01917d91eb65f88bdf17ca49b49bd46678a0e4dca00cc8c10cce33e400c40dd8bce2e4a00cc667118235c4460866701ba20f465e97c90ea21d74c1788430032304c5ae8be917a251345cd8c631ad65f1c4d4904d21be03bc0788e571885006642188c10cce037441e8cbd19322104be487510eba1cccc179841106e5f1c1ab84af209a03bc078883f2c42173472b8da30cde23c400c94630f5900665f18b9500322f2a6d1cc5117322f3c5ad8be7188231641e18417114e52ba3d6c7ad11e125465a685f9179923c65b68b6f170e4b445bc47ad8f5a51540e78b49171a3abc5d28b9d172e4e2c1168fea8f5b1eb45f98ba517b6344451d47ad8f5a52349728da30ded1eb63d68b9700322f923d6c6f7000a2804453976081bb210c3d680dd2b0a2f2206ec7ad10820374c248c1e81bb1eb44788667066e3264be487510eba1cccc1798451fca2a8c6278ae916fa2d745f4944d1736010c0e78373130234741e1830511e620a406e943325621b6484782df12a13f96c1797c90eba1d4464c87ad11e2611446086670bce34265ad8b471f4e00645a448f1918235c433347ad8cce3264be487510eba60bc4608d713085199e47897c90ea223043338cbd18262d745ff88370f5a17e462148f18cce210cbe487510eba1cccc1788f1107a20fca3195351cfa34245d48bab27a62d2c5e08bb91766229c2f396af30a2134c79b4d098cce54d4be48751107a20fc421875d0e66342452a8b7118123f946004d09907a210cbe48751305e20fc64c875d0e663424a31952d225e30bc5ed971d16cd44be10094632c4e0d9c89784d91792109cc12512fa8c64cc4507984b0bce5fa2684d7c90ea260bc460866711e220fca31883d108621043ae8733309e20dc79b8e7d06ae1eb42698d092af6475cc2a820126623db45098bc31796299c92b48f1908632f464c97c90eba60bc6088b73175a2d4c5e3887f0da60d9cc12883d2bb9199e4218cbd19325f243a8982f11e22e6c5db8c132fa6199a478ce97239a32f464c97c90eba1ccc369912f17ea2dcc5a98b912cda21fc1b988f0a25f5f243a8982f2fa644bcc1ecbab30732ebc2f38b4aa25f5f243a8982f2fa61d7489797a396e254b64fe8b74a25f5f243a8982f2fa647343698e9719320804a968bf7171e2d44071835b225e0cfaa96d7c90ea260bcbe991cd0da63a5ca968b492d8f5c3c5c9552daf921d44c1797d31932199a478c04311e1473665e97c90ea260bc5fe8c1116b65f4c8e64cbd99325f243a8875d0e6660bc2d28cbd107a54b4b638843107e3a5cc258989141e485cac092db1a2a0d5c2d2965b084e32a4886d10d16e15b1e65e9535918235b2a96d84d19794b6e96d8bfe95970d3c1a68acb0036088a994c2ef2a6919565cd8c4f17d22df45e8836d0ca945d62099824997b20f4be4875d197a2dc45ee8b5106f230243a88bff305e2ff43698c991182210c5e28481308635c48ba8baa997b32f44608d71197a4ca44218c992f921d443ae88c11cfa54b4b4c93d3106e0d5c2f98b5d168e45d45a656998b4a5b1aa96c6d325b54ca64218c992f921d443ae982f265223046b85329989e2f3c5da95ef0616262441f984a997b1694c178b1b2f921d4465e92db8be62d7265ed7c90eba32f4886c5f3168d32f664c85a5307232f42f98b48997b17cc00c88431699326664c8593108232f4c1f4c99a21a5f243a88841197a55dcc1792db107a1d743998c9917be54b40e0966d07260fec1964c99975a4784bd18827104632644c68a13265154b665e97c90eba1d444209577221a21fc5d6952d23c220f441187331fda0d9c021823912ae2834994d3291ccd44364208cbd118244346b8983ca21b210465e8fed2f9254b4c1792db0eba478441388230e660dcc0e7910d19c6343c734510daf921d744208cbd23c23fb41b9984d0ea255dca96982f25b620f4bd1882710461ccc5478b1d15ae30345ef859f10862f1c8868417137e20fc4c0897b182a5a645038a13132628ac3c490b71f3a4fd2c26c8c119f16016c028c0caaef30d42c98c12aa5b2fe42c98bf4a5b730cc2c98c10a3c32ddc2c98b729fdb2d4c2c98b56997b230465e8cf9118232f4be487511fda35c4be3904d01de03c496d8e578cb644548f093231cad4b6e65e8fed118260bcbe4875d0ea235c4be38843106e58842e6866f107e0d5c41e8733309a) (ReplayFast.packedGroup 6 0x1e9468d905110ee079c764585d8f96616a650d15b24ea3282c2dc41f1105530633785cb29822202999cbc3266634cc5ed533388b24814999985980322f52c2bc9550411615684786f50de6072425958538f466032690ca5714a2262c6858c8f1a424c32c27c16902de517a7efcfdf1f6961360cf86cca8730c2c47288e1121250aca1c5327a64e0d52aa2c0852a8a4c4ac1ac03d2f6704640594eed860215a477642e78cb24ce435c86bb05cd5eae1bc97b281fb0cdc07e51e386b2478a07dc36701f55b2643c96c89ac30c0c6b056d790f25b5aad8c8792b6157d642995f4ae8708acc1a5741804a5eaa8c9c89f2325417e1ac905eab4720ac0044df3866e37ca89fc01f227d4c0e9819592a48f1cf4ba14d2b86de491a095c6db2b45048e4538d2a819f5d04768407d819e01f208fc11f00f9046608c807c81df048c03e40d781de01f2057c0af00f9026604c807c803b0074095401b8036035ac23c01b025503ce00d80f281eb006c07a582d889635e2b3fcb5316ae46045b24ffda1122f8a53ec1dd28011e8642294dc8f3f0dbc5b040cdb05a1d6cb3f87a30f320334be392cb209a21149f6865d0b7257a499e86950b990336c16875b2cfe212c3d187a10f3e1e643c298471ffa4b2c938884d29f631bc0668c29309a19fc53e8b94b09b59ac5318d3f309a179c5c78c8d17b961365a48c8d169d60b63cc879f0f421e8c422984d309e60b4b3f9851909a540ac27d4ef1ffa53eac26c799182e1e645b087992dd160b6422982c9ffb234432e81a11ff95bf6b7e8c76aa9f35a45c4535595562bc459b8c6f18e22e7c5b08bbb26aa2fb4aa78c16b0932f8c2c98bdeb08f1e64a4358458cba6042c20c413271160fe5618b4f16de0d9c5d4563998de311c5ea8b6117da58e49c48c38acff2114b3f582f83c606fac14c67f175e10745f0567f909a1e8cb3f97a72cfe1e8c3cf87992cc6236c41986fd1529606631a8c16acff1e7c42587990f0a52ecb3f935b107159fe1c9838929f631bcb3f9829182d50dea1b8c12acff2174b3f8a5692a325445e24a8195024a2403e40cba23a032c197420d83ba0832066c0cd174916ae411885d0b561bcabd6c5c10d5619c4bd69466b013226c41957e998ba08041ac830318060f6431797c910c230a452b904d13165f8e06c927cafa71a4c2e657c989b2166472cc6db146a3962bd6c84718715e763179818af370c0c369835b0e7240e22afc739040225644c48a0f14c608d40b692010abe47dabc8c593182d5d860888ca0a81f211c45b940eae4b18bc62351e3af3a478a072c6d32342488c532830d061e262c72d834101ca3612b13c3610606589a89bd13706455c762cc8c38ae2701c403987ccad773194b40c5990daa5892b13c1cf1e65589618181cf20f157364248bd4aa2b2f54a8a88109b27364c18d5557909a3192799c28f07b23ccaaa2c4e711654fee3148944a7972a049fd49edadca27b4b7c93caaa5f4f9421e872f30124f2e1a593caa9a31c947cd53fba7f6172c76d53ff830a5b929f6c0412369422e04b88391082211c917908b109e53428b8c84f001d422e04b88392e6616dc9b18841108e20dc845875711b63d2c44d873307ee07ac71c8da922e14c0e8488760a117025c9178b2f119a1d8212bc25718852cbe8e1909084af422c6264255a1221d7412b8255108255243df8aa3165e2ba49818c43224623347a180b51d4a20ec5f48bb7072a1e0498e5303908e095cb4d88412a921e1c3df90910eba227c7a18be9260630949298839263a0d5c1c78cbf176e554c69f9556a607095c3df92918bc62d72848c25704aa21043d9929126061ccc04a884710823b5c62394f521224cb461485b70c52217452b8a511cb6342c6388c6518ba4dfe77f93698d0e390a996d46318e2571c601921b18b94c0e42082550f664a44a7a883906ae0e541cb838f173e2eec1819303224602d4637884f26d14c0e420884723694a46423889b29de53ec76b8397012a20ea87ac64b0d12344c87a51b5906620e41cb88daa27b211c6385091908231ba7f5cb5906ba2eca7f3d7ed0e593b167f58b4b17120dbc5d44d69971a10745d2461197664fb45d7425784ae1ef412a87551066226c8b5838f072e0d5c9048841108e44f41ea88db0fb635a4308872f1d8a3f22308c84703ee18443378fe7109e39f474b90911cca3d84bcd509197e62e947108c8c9fcf294468595b11fcd18460fb88470c2218a4427909126fd18462dc904b0c2144f612b82550eaa48248918ed70c96412cb1286272df21a3c344954b3011424673e8a5714ba262c47a913d2ddd095e12a8d6904ae08549964d69a2d60e3c9048755108e034c344864b21e9095e12a87551066226c8b5838f072e2104904884704ae0f5446d83570e561ca41228d69010a13ac762d54b27fd35a642380152df215bc2728ecf109e1e148ee8e972a8a16ec31480b526fe4da45288ba521225f8c5c94257a2463b5c325904b213e189c94896f90d1e5c3212acd691e86211c42780972c4e5c2473e8d690eaa2104023825705b609541ab8ced24da54bc8da95f514ba23d4ae6916f2605095e0238ec5108e213cb1380972e123a5c6b487551082095c1298357038233b493691b52bea295cb89897f2d013b16423884f012e589cb848e7d1d2e35a43aa88411d890956423884f012e)) (q (ReplayFast.packedGroup 6 0x61ce3c28ae33136025cc3998aeb123213c07d5873a33233b2069c75d24a6034a6b2d879318a5b1442998912e5e62d457188cf313e626ca318dcb31621e147a18cf9284261cc9dc8f6104020c0cc63987d106661c4be38043012a413488280d924fa35944c481cf1ad6271c8178ae516563c542d09096b18f630cc3c58c595c6214cc488b452e5d630e2f39870b1830c0c0e7979b0abd62fe5a297c69aa31e3c77f91a71aa2390a78ec63b1e39627ec4d989eb17b18a46a158bbafba17329dbc587276d62e61c882f7087e2ca4706986d069a067c9e441ef870a07ba6a9cd53131962de39c8303039e0c6c4c0897b14263254733887b195162d6c38987b0be661e2c51c3031a9a4a8ac4dd89b15c6214cc4898a2b167067c46988070b125fd234cc699311d62c63c8878d18a162bec3885f930fd62a6c549870b15b0d2c39858ab8d221a5400a58a98bfa5cbac4dd89b30fd629e1ec8e90b14b03bc1df58a399de5cbaa0fc047283d5d76b9c975ca76f22f49db4d59a8fa2ca41c58d29251203c406b801509c613046ac58a190323cf43fa589f989e1e1c62d589da72e0902c4dd8790bf261c2c4cc8b50009373663e8e631b9962565719895312f1d4469e5895963644e442998951c422b8c7a1942130e644ac7b09871189e233c6289635312e61f42f39878b12f080441997c70e66413475180d922a562568959871271a61e42f38c230d261734be395e9224a624e32c85b8a82b505404b588b85ea4ce28d1c8d32fda468cc455891b0f217f4c38588f88864f6ac46c8d30d221a54c45d7ed002a0bbc40c588989d203c4b8080d6b10f17ccc3d57bb861a5eea128c1db04a1621635c85b8b0ff61fc6205883b10231443c993e0b1031e3c3c393d0b0ff1e1c622587d984e1e1c611587b982a1e1c608587998021e1c5fe5877919e3ea2c3ac43b087a0052c39d875284261c41bc94e730e63d84c3a987128420dfcb97953b29e95b16b628b98b0eb61cc7b094f5170a2d941b9837906fe2e8c5f8972f119e35c2c39d873170a0d9c5b25873a8420d9cc38cb5f0f0e2d6ac37c8d32736124424781a105ea0192c36cdf5113161ae1f38d45070a10cc6c1834d30d20efc16681bd053636a2c34d86902f6611ac34c0b102f60072706c8bf1c19619e35b954b0b6d60ce0cf9832a2ef028458b4d9f9b3e1f248bb52c7a58e0d32c32c35f060605b2c2cc7c91a095f3620e89d2aba31a142108884a0ef0f648c04ff5871a3fd207dc0fb20ee2542ac2c32903d61c0c99c85bea8ab1c1cc0681eb03c661129c0ced7267221440ef8271037d4cce0c080f491ef23dc37d5305a0ea0d52902d1390b6e598c0bc85431dd943d60dc81ec9cff39fc505507799de2f52836cca9104a399a07dc0fb12a22f54591c75719d9118606b904c81f72c8c07d846117aa35b645a8ea488c303ec591846117aa22d4b0b92d088c341dc07dcb23179e2f445b6873920da2f345a6883d17b211845e1912b22722e9c5c59455040203ec422810f17a511865e79863164641b45e6883d17b22d3466f8357116e11845e88b6d0e7211644228bd30f0e2f549468b8b178a0e245d385e717921a4c69385cd2bfa03642698da1260a16dc52886292ba12f2e3149064924741342dd446191362c8c2308ba7225e2f0c4918bd5179a35c4c318b4d164644bc5e285e717921a4cbe3919b0b9a161c6d04923915a6162230c89b30c620dc1ab8b6d179e2f441008461179a2f5400c8bd9178a22b45e18d6d169a515402185e71afa2f2425797c688c32f545919863178a2f445b68201066e226c41b8357179e1ce45a6804308c244e474b945517965f346b24461978a010c5e88201066e226c5e185e717921a4c69385cd2bfa03642698da1260a16ec4ab8923016a08ec230810696472c8c5e5cbc92b0a2f12591cbd500322f645e88bdb179e2a145888acf16462f2c87a92052a762f0c4a888cd1ae23a945e293b9171651545a6937316da2a6494693bb14ae299414787911d0e3784210841f27014a9e1c7847aa40b226c67c9204a1eb618c5e78bd500322f445ed86d3174e43d444d92051e8635b49dc97c716da2d345c59455095e080407d86f6a1eb2f3c5ea801917b22f6cc318bd104822db439c90f4848300649298f430eba3b146768240a1eb2e9c5918bcb30c62f545e88bdb179e080487a866f0cea17342e78bcd09a603644668d85106e283c50b83572f36263c5c58341227239f287acbd1174e0804c318bd517b62f3c87a80d90ba2134c6c28a0f14265e6c5338b8b168a2baa87acbd517a22e9c1008bc5045643d44678d6d106e2d3474b945506ae010c6b250f597a22e9c1008bdb178639f457583611b6d2c8ec318bcf17aa00645ec8bdb17a22c8c5d390f516da1ce410092a7025219bc3448bcd113e4e2c4258bd2a54f20e441983571136233c73e92a71b0a134c2e685d10cde03646db8aeaa54f285c509898f14ce0d047c68aeaa1eb00645ec8bdb24a63d0c3ae8ec5266643d41204b2397aa5b04c318bcf17aa00645ec8bd117b61b4c5b6873910962f4ca468787254e16dc25786f31646280468584d328a617345e6866f113e3bfa953c7870da618a43258bcd113e4a9c97b8a570cde396c7375863969a2f1c2f98bc4b0b361645ec50779e862f522b5c301010a15ac83b58618ac60adc482585f9b1a) (q (ReplayFast.packedGroup 6 0x4b0e34995ca9a1322646cb937a99f322dc41b8399139b249445b88490872211c422883d24e220dc67c838f139a112444c869301f633e41c791b728c642ac68492c2a36f30946138c2d0f0e46da684c5991a114b0e5fc8be3220a26fc5bb4d0999f2518c07d8d0918c22fa45be8bff00da26fa684ccf901f634242f39842a1572d245c985e7171d27366fa986d08960054ad485870ec10d1e4248e97107a209c4928439116e211442480fb060a2e6c5ce8ba3106e33e43c3838f16922e7cc21834708925f942f391b6868f2e745d187871bea61b42258347139a173c2c391b70d8e1b3cac5865d008924964228cef107a319445b892519f233bc21c90ab108a53d45f686d5109203ec5cf89bf180524964928cef1775249649290aba4e21d54a964925866e2494a9a8cef185233bcb504925aa6a20f44228439108e49c4677873329ea5aec61c4439916e10e4a1092c3116e20dc1cb8b7b225e2ed4492963524e21ccc3de90ab108a211c6198b99109220f444980fb18ae62541e7944f19de1fa49a796b3833e0052a27cc51189e518c7338a0f1a7e287451a915190ca18243bd50ab887222dca274439a5864e342208df5108a110c00a843901f610fc2088925173222dc41e8c5729ea0f3c41b959922a215a431485cd10ca42acb78538d8882110c00a8df50b0e566459a52c3916e4b0c9c68449089637d400a8c5329cf161cad4538d916e4e34a27c08730da1f7c629538d916e4e34a10c8990d2639b29c6c7bd124a2e64961884901f60c144228847186649c43998c530fc21f6400a8c4f28c62ff4571909918454b0e4928c53116e4b42492cc53116e35c45ad913917fa179c4928c229bf737ec180521b98262fd460694a7172246a61829098a00340045a48367171145d697e986ca1b32d5c0628c0c8b8f08042e3871ea18f08048ba50c1985a00646144fdf916e20dc938876102a64d3c1cb804499bf1d546c04acb9fbe297a4e0cced18a50ad6a9d81fe81eb1d44467838d218210fcb88834d1596088c44c80f5100646a20ffc06d176a2ee415a89c119be2f040ff8baa99bf3d0c5b58cef176e4e3442490c719bd07fe5a589c11e862dac0218cef176e1ce446784590f7e179c5d78b45106e2e24be38357039e043c2578a01141635f4661895f1a3a07fc346823d149a0a0c88882e51ff3258c4b849c1919e35d45db89c10e6e2eaa4e0c9c11e862daa4e0cbb717663fe486c8bc1113e270286cc8cf10922d1441b90c781f63a5c5c48357304d3fe65db8a031b762d145c443c59406043a15acbb517722d2c0368ff9218e0ad41e29693175527065318a0f26fe513c5d743c596d62ea45a583c511422f045d58bcb124b34cc67788cd1092349c34995fd0b9a13b4af9845102ea176cbf243c599de2edc466835717521b545a58acd15062c344298bab00862f2c86c8505124a283c531937f1782211c4248d270d262ec407d95fd1b3203642e698c7248213b493085bb14b257cc25b80b514420f140ae81070256270286ccba903fe0b7c11d850512b12f2e2f38bae8a0b280c69f86f31796217215ad0c706ae3fe45d48b4b159a2a0c5868bb9176a01b4115875d072a2e2415a8ced17650ad61ec86d5115a065cabc8c8d14ae296452e892712fe436451088f50de64d7c0e48f47250211a44b78971056a258446f9855093a1414bc950c796962eac41b88cd2d253fe65da8b4b17561cdc5db8cef2d253c5e3df921a80db01b4c3c4e0988423c5a6e5c3dd0c82350a571c69525851a1e38d82c10e2d134621096b280db214cc548d6529ce2b8c42998c330fa61cc882806d1ec261c41b184d12d8a0f6418186870b2661ecc3f92d11b9622d4710468790a63d84b6283031aca539c1ec98713136518c57198a312da61ec52b987f1d0e226c96844d190a601b47b08d6529ce61c41b19873220a630cc3e989f15c6494ca1084d130fe1a1c41397d307ba372c710884901f63acc209810d218d372e4298f611aca539c4508e0921862182343d8c330fa214c03684d130fe3d84c4f942104023594a73987106c6626ca318ff90d0e0f740c88dcb109238844508e09245b48b4430587fb136609631497d18b7216dcaf4904d2fa21732be9d8712842010cc4d93b910a601b47b08d6529ce0d8cc399105318661f4c4f9463104e167c2d098251c42212407d84132c2a4e2426997d330fd60964298f61313e50841008d6529ce626cc5896d922861e1c4c68aed166623ccae9d1cb04713fe6429806d1ec2627ca1082011aca539cc38836330e64414c4d946331621a1c62887931b96212471088a124b638243e587c927c21a1406f8db71b71372e07d976f30491a1ec4d93b92842214c0368f6130e64414c61987d1aca539cc4f94631b961e1c5728b2b2db2388442480fb2ba63acc1e4830b2c2a262c3438ff889a3621cc38406d9aca539cc5796c507b2630cc3e98c530e6627cc4d94631b9662c4571885330e20dbc2fc987f119a632426584d1209a20ccc6388371d4a036407883470e6619bc3498691069250847108015008621444508077055e632c097865d310616e4033806d0842062c05a828f00f6041ac65c06524de0ba413585b905b218a43de8e90b19301842c4854902f1631e2e684a725c96316c5798c330fa626cc3897c7310d62be5718d71119a62bac5ac3892f8d) (ReplayFast.packedGroup 6 0x522c5cf8c7118de2fb462983d924c2614463242cb816a226c02388310d4e4b34109824f173e2d8407d964305b60b2c3c194f50fca31dcba88bf28fcb0c145f683c3082e0dbc18e8d6f08c51a9e82580b526e61d8484a86a70fca5b8c1df8c6f29ea1f9c07d4487890e17342e886950fd2113c99e98928fd3121c2e686950d2200542e888330e6620dc0d1815322560e3c1a487610fd218a432e865b29f61fbc2dd84af212a1f9464094c12a4d1fbe93792af2c311fa62db85b926461b44a128eec890f20dc41981a302a6449c243912b071e2b8c3b0932309d21c949a780150b960d5422287e9261616da3f4c6290cb62bba243c83706ae20cc39981a302a602d43f484af094e476489295e923ba018403194250a861d5427487210e4a200c0bc86952a32121c23f801505b221dc12d87ef0fe72134a7a8b8118a629845058d1d173e073cac8831e8fdf03ec5c08c711d2e314c5dd8b9f22aa109c0e791fd26f91fa641b83571066068c0a997c71dae16dc54a875509d21c8427386290cb24ce432d92af0732147cb1b944d0b9e0054173885104da1e0c3c28b8118de314c5cf91552e8628123f3d2a5173d068e0a981a3106620dc9028d71072a196499c865b0ec2113c89284e70e4a16ec03e83292b2a4e02227c5cd0ba21a5417ed33d2be6132c2dd41a3acc6011c0d185cd0ba21a4434a86b927fa00542dc933d0712366c17e8761043e54dc7ef873085fb084c9e182c9049e07940ed80650982035a0d1c8c3113644e40a981a31b3620e468983571bc6113c32a862905fa21340a98d9b11862eec44d913929ea2704a318c6f18e237242828a628cab16dcaf485b8889f068c41c90b909d2113c2db85b909960ca403e85430a973d44c0a444fa17220e41ab8d9b1186226cb31913902a618a432586b90cb24ce42e784cb30d216ec03e933f08a239cc17ece7d18e231bca8a8bba8347230cb31804702a620c40d193fd0b763b5c2db85cf267261a417e8ae30a961d84b4e84e70e4a0054227807d088a4e022a5d481202e084c107956685fb3b5c32c932f2cc6173cc3480d92672230c0a98831113644e4023933f010a020c228844f0ec22d84276971f03ca007c07d8229049e0b6c2a587f305fa00ec3c1454b977653d42a58c7717e60d8c7b3454bab8e2fb41b197031f9d113e99c88c302a6139c392807d1ce64e020d1c7331186226c89c8153095e449425380630cb2150c2a585b9233201f432a866f0d221a542e584ed002a4f143aa87210e4a068c227884d04e61334a7a82d90382104462986fb1402342c44281532f41113e227920b10a11956b3191390b9e56ac3644595860610748618c8c89470a7c1df4347a9f659ac532898b067e0cf420e93492aa50c0631d88fc82a722dc0a98b230602572c34985cd09464d3a180c30102a644bc45b88371fae2c8c239819f068e2264ae585cd0b9e15dc7b04439acbe2d821a3c15316464b0a180c84502a622dc7eb8b2306021a4c42483471a121fbc9e943478d26054c45b8b2315c6173498885692b510c060a98b232b950bfe2f38b5e82a722dc21c83470f7a31e432a91391ae249c441b8733072a1654422884919de1fa43f380fb05fe37d441e94f50f662494a5497fd02a6200c03187f70602460a492c83d18f2558a449cd3918591fde3fb8bba9007019499c86c70a8616da3fbc30b0fee21941e4911a8fef0d5c52b8a59124e262c51086f50de6070425785bb064e0ab412d877d17d65dbcb3c45958caa22dc41b839506ae49c43998d71227231e41a387bd0872211c3b080190fc21f4c4008df528c61b1c314884901f6165403687f703fe273467c47f7ada60f244328a57124e262c3798a5509724de232acc79068e1ef421c88b7108e2124422883d112649c407d8733124a518c86387e10fbe1d743fb88011006005436386cf033e4b4420391b73056088c0de81b9055a4ce4b6a8655243601b49718f20a18f31e4ae54fdf85ae56ca63cc8b7068e49c486386931fbe1fa43f38d2718f200527efc8b7068e49c486386930b9a15dc7ef88450fdd431e34987e10fbe2004beb4d97afb61b3a1a3c8b710920d1c89c8d711b2e1a4c44c85cd1a1257f42e78cef2d453d86af984ec9b2f365c45b83471ae260f26cbc3472272446c45b8849068e35c489c843924e220dc1ca884706ae273467c8cef108a03ec614971d16c2104c18592270daa179c6004cf997fe336461249cd81f60c2c399870f0da61d84b8c8019082616544e68b77168e122c5ba49cd8792104c369870f061608048ef90c7131226347d58a03132a23cc60f8bf716422b6c5aa8e330766167c2d08043021a574a245c599244d0d1e4e68925116e212407d843924e20d1c5cd8bff09162fa467c8c250d26349c44c883d0302365c63088451fbe627ca31875d137e2df267cc925068e2ffc66cc5e716b9122e4238925068e27345db8b9b24e21ccc45b883708720e5c3b08b7d00324e3463088452fca01b4a318c251f5658921a3c8b7106e0d5c9388733139a0d1c492884901f610e442386d319f20e5c3b08019271a2114bf2937b1f0a2eac5d88baf177e2ee47b082b519b2122a7c2cf8516ea30b46b2922a9f0b1b4c7d5894712d6284c4bd8f8516e229346034f8589b2179c7c2537b97122e3c5a496c716d133e645b9271139a212467c875d1a12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a346c98a570f260c24183897f226e47f2690d26d00323fca22fcc0916ce117cbd44d118726236a651d0eb01da38f41cc4c799c7a62fa17ec5cd0ba2060c17e490daf36283a22fcb87181231c400c88cd18ee56046778c630e7e24346b88bc104022d9c02197a506ce2d145918bf32cc6316436985d7089e134c32a8ad92c2a18a45078a1701f6213469f895f00da08ec282845f10c9175e2c485d6921b302448697a516cd24365c38ba518e25604676875718b2073c00c8c7719de318c4668c09106e0d5c5b397c7008612bc6be90210402282c5038bc11a3a29648958a4d17e603ec1ec884d064601b4443c0b50fff433443246f1833e5fd22ebc65902f1082604380830d51068e0d180b718e2175c63782092fd620e44248c78841302dc0d18c710bae211c0a98b612526212410446258b2628d22a5c39326a108265dd8bed06c658e20d1c01718de2d8405b91b90c490626b849502802f5bb405b801717da34f4684401790a6571c43c80b70f7a116400b8b9f107220cc46d818918525774b31803b1f7e51549df84e92b0a603ca998dfb0b6a152c03e418990f2116400b8b9f016e366c4eb8bbb2b8e20e41ab88a116c21ef407181891872166433f91a114ca262c4ef83412f2a17220c4c84f10f2214c22c95c7016e20cc46d8ed7002e2e7c6cd89d7177620e41ab88a118ca03ec1e48fcf1a42262c71189ab14ca314c2328e512d6a131c0c4866f0ffd005e5b0836f07b2228422c8c650f8e21e459b8aab15e2571c38780b71072068c115838f1776275c00b8781051e478c61480c112fe462c104859512a65e120d1c459016e571c41c854d109e21e4429883311b62d841ec831711421ef41cc86f11d1208740d197228f6703e49fb40b7adda02dcae38c030e9a2d844438d088d4f42ec5b040b7ab4e02da0a2c153290d03860708144816f1a9c3a680b718a631943d994f50e662d84601890d15ce12e460b919919012436353874d016e211c63787b3012a53d45038a59121a53bc42e86290b6e502a486c0b70d4e300c5b0874d0f6646646b740b798ca31bc60180b719462d8205bc0b70d4e1d34a7a87550e66314c6388b6118062e0461c8c81121a28045038c9514b234e431a8d109a73300c5b0885d10f634e46b7c5f3182d34e65b0912b00762eec89c8c291e722e7a486c10f22722e7a05bcc6f17da1a9c3a68d0902a6314c399875518ca1b54a7d94f515e22aac59b8b6118062e0461c8c710f8e1f1469c8a5714a2296c4938d0b24662b9c71995d1111a07140e684b11212384c47283dd0c76064408580b7121934e66018b61263e34464438c169a1318945b046a7ab8e2d843538c709947054c640c5f9188d31e62a68389173d2bbe643885c956b0e247e84a058b9a174434a95f2939b0f3c95149c18e9a1c12492c60b076d22de1ef910721652246348801490d31fccab542df86da0b7c20f87c710d12236ae8890522ca2ad2378cc6518a61b5444686f118dd22368958bed2372196c4618733106e210c1c785b701f62e042578a3b039e3442378cc6518a61b545b0912b17da0dbc0a98c710fe601b47118a57124e25fc44684af0b7602d419181cf0de22e041c7970901563172446c6f90de6073c39993971701221e01d85e7185115365b0854d0d4f054c312d0bb188d153607d8305062e2fb459b8aab15e22d841ab87f318e2105c864828f1e220e3c4c58bbb110e31f407c8c2901fa385a0d1c8530a9a068c7e386248a9b173c2e885750a9a1314263904d008e1d347eb93ff112216e4af38065111a236c69b80152c0a1a9a448c74d2de619a446d805f2a561a8c44887072e5607b22a6c5cf0b6e2a5445b96f30cd2018c2a68ca2916f1d34be341a3834616ec54a926f2c6d068e06c8629098a035c0d18bed0eb60b2c3a68e8714ae262c5dd88871702319461c81532fd2311a0d1c4c501ae004c76284c70a4a214c0d188db109258e20d1c4c50c52054c99c865d2de6068c2e64809866207ac4be832e8fef19c433c97208fe7214ca7d81532a851fa6064800728111f9e76584011d9607ac1998ecb03d619943d885b50e151ebe03187af25750b2e1658ba10fcb2d242fe8b8e85970e64165910f173d0b2e1658b910f772d242f98b8e85972e245b48b8d2d520e641658b9b04022d245c785e717265f1c8268839106e03643b08809119a22d404a8b97174a553c5ca87a39b6e495a165cfdb1071068e023931301ae3b143538c7118de036416581a3173d0b2e1658b9e8d4f1d3487593d72dee0e6410a848783ce094a165c9d729d229945dd898b1c39068e3d1884d01f6101c73e943d217a096c0e08783055a15dc9f191888077068c243803b0d72196432e85cf0b9a2c7c89285ba8077068c24388c311a2226c02381530b6e16e405a904b0596129c265806100c64cdc7a292af2c6e173c8268d370cde4f5c35387552e125d9410a8ec529ea094c8ce803b077e03ec74b87bb2a162994531897f1a7e56ec5d1902717e11eee63b92a517491a9e2db82cb094e16e40d184cb00c24abcb1b904d090e054c6f18c7111a24dcc2e78d371186226c35395030b7202d42db84af0fe51a9e348907506a20d5441893fe8597068c2dc85b7213e12bc24388c311a2226c0a985cd0ba21fbc348869500c2017c0aa8015267a1eec265801f03e60b2c41c88b3071e) (ReplayFast.packedGroup 6 0x3b94925459d8a760a5c04b859d0f3e30443d6c74d1a791e7e2ce853b1ad6305c7a1859b96a6166c1b98b728b3b14ec14b80971ad616744688305079e20d43a8875516c243fc5c0459d879e0c141ab8397071a33a418e859b038203144e68b5a8a770a5c03c88791a7e214c18b83a30f5a025c6778bec852f01e469f83cf10a60a5cc248ffd17c62f7c4328a5f0fe6371403c8a8715a21e7a14bc07910f234fc1e78853052e18ac2ce886514be227c750946115c22a6c2c9879f1b890a5e14b8d6b079e0c1429d8357072e0e3467481c10b363bd44e6c74d0e12333c00f90ce8b370f3c182831d19d20c5c526859b2cd914ee14b89cd11a20f3c182924b1dea3ea469f83cf182e14ec5558af10c6a27ca77acc111e0e314a4e6c8d11ad630341e7830516ae436487f831d16ee0d5cbdb429780f221e46b58d3f079e0c1414b906b181a30cc5f1859d11a22d5c4e690ff17623bd45bb459d90a618ac2ce506b852e01e48358bdf1822305c3ab8a8d175a434c69e8c0ea0d701e443c8d6b1a7e0f3c8c08dc50fe62d84a3089cd22562eea6e2c3cf1a7e460444d8635060a37145f38f079ad63d0c5bd90ff16b5371669f83cf10ca1e146b587570e0e07046e28b12852f34fc1e78853052e2a8c6098ae9186a50dcabb89f390ca1e7e3c387910f2617bc4ca8d6b079e0c147c38fa10dae1bb47ce964520d64c5a14bc079079e0c1436989c7309214ec6068c39052e3d0c8f0459db046297a14bcd6b1406073c39c8297064114ee6b583cf062e164c60b8f432cda2dcc8628b1280f3265469f8305114232fc20b92c10f0a3ed4a61825b0f3e01e4373806d13e614ec2ce8c13012e1b4c8838c0c8b3b34fc65f80790dce01b4425859c9da720e42dc8d7786ae3c1a2cecd3f258232fc3c28995082e3ed412d879f00f21b9c036853b298611642ce86e71ad60c1418b83a3247a44dcb8a459d8f3e22841d1875d1aee33b42ce4d778eba21e4c4e459d8f3e1d7469f92c108b221e44298f6f1da64a9c45090ed14ca262c03c8d3f2582265420b94c3026e32fc29b8fb5060a40cc2f78d6b079e20e41ab8cfb19d2479cb7d8e130356167229dc8a108b221e442983a30ea21f44016900d0f06212c25593590ade018cbf9853b058e205c17c88cd2fe218ac12084ea93e735ac1e783050b4a0b744258d3f079e214cb3f40798f3e34fc9608995082e530c09b8cbf0a6e1e1418288a1206617bc6b583cf10a601e467d8ce9063a24040e08a250f2a1da4036905113e616942d680971ef650da4f9cd3f197e0c144ca8417114240cc96085370bde530c09b8d6b00f233ec4808a250f2a33a47da8773129a06ac0ea822b00b227cc323cd3f2582265420b94c3026e32fc29b88a1060a06644e386ab0c16191a03cc79f06ae0db46bb807916f535de3cf83571d091e7e1828d6b079e1e7c511cc1705ba2d823cfcd3f25820c141e78d6b27f61e7c18e45ef9a7e288c59d8d77162a430c2f78b36a1872d0ca37815321e22c9a2f7cd77162a17bc58e8a23167602346b58d3f079e214c1828879114232fc96087850c52430c582875d0b7202d418e905f06ae2c34a6792a6a187105c450806b00d2019c026808d0092012c1e78a3b06da2cac67481c11c4e41449f089ad208535de5118b3b1ad62cdc46790c319d23d0c58281cf1aee2caa8aacb4302a62c9a861cf4316020dcc5824a239ad60f3c1828a23016a430c18e513d92ca591289bc6d3220f182c4e34a23879e34fc51185ef163a16e4314886514be01b4866c89d108a2d0a863c75324312aee8668860944717bc58e8d6b1a7e0f3c1828a23164a51bc44e929d10c21e1431485b9016a0c840e0947893df18a46b589ee944734fc1e78a73164e288c59b4a739152341a511c5ef163a35ac69f83cf060a288c58a83711c164fec18e4a239446166459085ef163a35ac69f83cf14e62aec05a85b90b7618a499c8a5f05ea22745a18d270d264edc90985cd25a6623c6d04abbabb62c02539c7850f521ed494e93390342227440686931685288e2f78b1d1ad634fc1e783051446219431490c31eb9288e3c28305138e1b9c55d806b00d2019c0268a730092012c4ca8d6b079e2cdc8618ce9038206b48289043205e28d43ca8a2312c25ac446f50c386ee2c022f7c5ef21862cea2f7d0c7164e17bc58050c7a18e2c942c98d3f220e01ac0348067009a0124025830502a62d0c9608b15166e44dc82189c70da62cac3ab8d3ca26f34fc883815316864b0458a8d6b079e0c1458090ff295e2c12863cd6b218d441e6b58635164a430c59d90c7a18e031458050c7879e0c1418e8b010b4a025c1b989cd160a5c2458650c38bea2c023bbc6ed0eed14ce29a853310c942ee31d8d429d333a6442e5027908e31c4423845f0eba3f8c423864b189a006463b902708be18a47a18bf324da42ec1ab839516ce2e940cb83d9109e39f491650bb908e3a1422f5027908e117cb60913c9fe70e3c9ab4fdb8792350a7e8c5b510113efe3a595929ecf1d4cac94f51879a591279cc6d91e630c444b54f219eb2218463b4e7395c600526a8c78d1aa12bbe153815500c903de44080f71105284690087cb083e284225dc79115de12ea70ed08d01f537066e0931e9c2f19fcc5340f7b05203da6fdcc370c6a30526dbcf31181535f698997b29a73073c1b683d91d0e)) (q (ReplayFast.packedGroup 6 0x32d43c287990f4e219475c976320620e2c5ac968f15623c1c44c881f1e7e162a783ca9b15c21ef43ec87df0fc2310c4f3812b0d1a05741309438996b3f7465a8c0e8eeb0f3c0e08aa11625054605b89cd115205447d4440d8eb248620a8cfeb0eea0d5c69f83cf016e211c4e68d470c5e219445488532b6e4d0c44d831707461e343c78f07127641ac24a848f02a20a9c206506b86ae0c5c17b82f5170607b41ad81b92add3c1e2a680b718aa211c4e68d472686226c18285510fbe41a420888990d4215d4615977d1e0d41a605b8aaf15ea17bc4ca8fb52986097c08697609fd71dd469f83cf016e211c4e68d470c5e21943c2854d115231547f59342a09330ac783cf0718bd3fae38387591fc7424c5c14775816e273445487751f53211463347759a7e0f3c05b8847139a351c31788651ad633a414981c10f0a15344548c55155e2bd442995b72686226c2f789b3132a1e347d485930b3e168460c8fdd1706070c7ce88e12a621dd430b825f0cee19cc6444fdd8eb20bdc3868f3d1042131c2c54fa99ad633a40e083cf060a34fc05b8847139a351c31788650f0a15344548c55268641447bcca3518bd3b963ac82f7071609626a3cc3b115230c24e6c847016e35ac69f83cf10a60c1443086290c563da44e68f5d108e0ddc5ab49cd908e02dc69f83cf10c23da4429862b1a0e2734550c37716b127361e78d3f1a0e2a6c57088610c76169494e85370bde26546b5830519d20c74149890111fa25a448c87ff138e06b45fd882d0bfa1fa2416c99520621dcc55047ff8c163e640d595308a9b211c3738d3f016e153461d8c311152351a2a6c6e71a7e0f3c2a6862f0ffd153605b89cd108e35ac69f8a03079e31242a688651dca0744589882d1cc2211475c4ee59a7e0f3c2a688650c7218ec54d8ae1108e17bc50e830511fa211475c86d5138e18247cc82610efd1536373854c95433e741db49cd8dce3b9205bcaa1016e34fc1e787ff060a0f3c6b589cd1dea226c31485b91aee20da783c59914693bd655080b71dcb34fc6a3c54d25391dde14993df0eed2a864e682b9016e01e469f83cf10a60c1422f8aa11e42470c6384aa188be316444d88330eba1d54a77803b18c644b47bc49cd857201e469f83cf139a117c61f8c1d2302226c638875d194e20ea4e6c2b9016e34fc1e7885302a618ac3ffc8650a9b211403642b980f2211c22f82b90eaa3f8c03c884708be0ae43aa90271ad60f3c1828ed2857302dc03c884718b2409c6b58a03079e0c1463180970da616dc7358ed2828b5be49ff40b780f234fc05b92cb08be211c0a9912f028a1d5c5f68c4721e230e20a2c0b700f24b2c22f912f074620e4699854c816f35ac69f80b7106620e444d835720de4a7205bc0b700f234fc1e787570eb61fcc22f8861281e02dc3ab83a30a9a20da05bc0792c56117c45c88330eae5bb403c962b08be35ac1e78305166a0d5c18e80b51a7e1ffc3c280792c56117c45c8fd710661d5c62e8d6b166a0d5c67481c10e661c2c0a28845209a02dc5dd80d92b86317493e898d142652e4632429799520804906414580f2051422f4079852e273403c912b11a23bd47eb8d6b079e0c14550831d016a448c6748cfb057217bc4ca8d3f1066351c3998ee5187231740e581c316c22bc45dd8c03205e2ac477084270402010c7ce88e51f6a32a431c8965131a2194479878d04760ac467e4ef59542273403c88d1057235ac41b83972a3e314a550c9cd00f244ac15c8bbb06ba2d8203cc2b900f22fb215cc9cd00f20ae45508b2317cd2a864e68079057223346b591c316de29341b9835b20d10ae64e6829719de17bc4ca8d6b079e0c1418b912b1e8633fc674831d038202d48918ee5149a2c8c6198ef515ca2a84770842705723ed277ad02f2062313c7138c5a857335ac8958f4319fe0c7404e8133038602d40e08cfb1a7e425c47285270c72259443287850f1a33f415c82bd0676262c532888b1fba448c89581b7224e0bf2772cd6b079e0c1467f831d19d233ec2f789951a7e2dac5a38ac516fa2ddc7708427017240bc7da828503563e7446f8639129221943c881d499ff0c5c8008b6b06ba2d1a4e6c0791ad60f3c68489cd17ca233c67f8c411dca2c4c8508b791d4a3faa772c1cf1b8b3d0c5bc4cff9a1201e44e693eb17c9333e5fd89f396b2179c61049cd9a1234fc44f929d0f0a27343ab90191a7e0f3c44f88610c520a5c6b583052159273669f83cf113e2184314929d0a6e1e1478f8d071a120a5c03c85ef132a35ac182806d0ed227345f38c33153e233c8f4829320660c8421380b5176a16f404a8cfe939b34fc44f929d00da1da41e788610a6e3c7c6838d09052e01e42f78faf139a2a5c5f1890111d6233c4b4891b13e6073c7a18b7693e716944ca8d6b079e0c1458983210fd20d741b98bb11d4a2dda4e6cd3f113e20d694e879f909601b22cec35d2b422b7229dc071022d0a5e6b58d3f079e14ec2ce879f052e273441a8c46939b18f444f8a5e906b310454696df17650a5e2ce853b10f234fc41a88cf1a7e21e42ce8297106b214ca0594ef14bd0a5e6b58297012e34fc373859d0a7620d444f8fa91e860d5c5268b78906b0f3c42990488f3f167429d829710f234fc1e788531d421e7c37390488f3f34fc1e7929d0f0a025c6b58c110e9a1c1c0e08b1306ae) (ReplayFast.packedGroup 6 0x1ed4a3145479bea11042a3880f0d7e3ae23bccbe90db61b4c3bc879917cd3ae645d978d2bca0192755c305044e049445581511a7e0f3c3c28865089618a46b589d51d561a5c6fa8eb91bea22ec8fd83171e0e3dc47ae4f079e4a4c9c84a4eb9a3f64ffc220874b16de13745f34eab82a2089c69f83cf0f0a219409288ab13aa18a445d8a912426326a226c9950822530c09b8847016e10fc3118a870ef218e42264c9ba25200524eac6991521049618280b702a234fc1e7878510ca112c31488bb108e17bc4ca8af5155e30ecbf786390c761f4c44b8125010661b420888451f6a530c633826104ba044c8188c9a912f317c6a38c67138e1e643698c54824b211c05b8c3b02a222ec4ca8125010e1544c3688450822319c7da825d20d104960a888bb016e00548fd8b83112e0494b72872930ce226244bc879016e280c399874b18aa043c97747d391761a4cbf28d272c6217342db81810b0e202cb728da0889718a445d87d30fb21f7c3f087fb1bea0054366819d0f6a612a113c151108e02dc182831713aa089c3ec844b18be351c51a884718761f7c3f08df50fb2164cc5d8c188897089c3ef87e1002a1f644ea8151108e02dc18288ab08963f7c2218be9146a349c6bb444b9156089c4ea8769112e112c54881510fc237d43ef87d90f7a211c50e8d6b1a7e0f3c18b98bb1fda0ddcaed8ce921b203140e085db00da407c3048864912f089c3ef87e1002a1f644ea876902a222ec6b583cf10a60c1418b8a3530964f340cf85db03822c4c1ab8375092a0bdc79d45db8fc237d43ef85db0029112e455822713aa211c05b8d77108e16a43b48599089516a65fc85fd16ad112e0a887df0fc200540cf887920f637d445d8d6b1a7e0f3c5aa83772bb633a405a81c10d9e16e440086290e0e0d4e0368864844f27540a8884710f202dc6b583cf060a089c2d4844b2fca225c6a38353146a41ec5508d778c4616645f04d47a09230ea44bc45911564124311444b82a222ec21f84490896225ca73801499172bd45578c8a8c4730ec4558be28b53089c4ea815111760d2c2d488170e5645d42c3982c8b5346ec3b481511176211c6b58d3f14060f3c18b87330e9601b46a38865300218a431a86390c76113444c986d0d2e54dc84a954b06ae33a42db8622889b17bc4ca8411087e11242258fb52986005412f825d0222154464f9069191222ac568434b8d265f94224844b23ae4f3c1a58894844f27543b481511176211c69f83cf0746089c34997e50b5235dc3a5875300da351c43286290c6a3aac75c881d16061b3423b844c9d730544bf28eab0d2602dc6b583cf060a0c5c2c38589257e4d749098c8519d20c7405a85bd0c453aae0a88db58302349a6bbc1510d265f9445d88191b9e5bdc75580148b5327544ca8151044e5f942088fb504ba0984a618847016e17bc1e783050b521dd650e899515ea2abc61d8bbd18be40c408881131f3a50e43c6812a8b53054411397e50d2622ec4558a912426110c3ba8db4844f275405b8305044e28d42d4835318bd16a64ea80b7060a089c4e386d50ed2054445d88471ad634fc1e783170b5235dc3a5806d18aa30ccade8865063a18a431a80b5230d35de40b88190e561ca42c396f724f208822d4c75322f2206490c823f20a231544558be6844f054445d884710f202dc6b583cf060a41ec1138d77102e206439587290b0e5bdc275954b002a007c34c8221190a0bcc18e93390b5135de05b8d6b0e961d4c6a3859918562dd426e8c229a8f02dc6b58c3b16ee1374619422790f241ec0a88d6b079e0c14550887920f627543b48151117602dc4ca8d6b1a7e0f3c4298305062e0e8c2038c8519d20c740e080b51a8e22642088fb52986096c08485b90c524ce4432966f055a56fc036818105e61c2c2628227037e02ca6a3c87920f622ec6fa85b90d6e4c5499c4cb5915630aa550c8bb13ce37d4aea86b70d7e16e46bb97f693cf22ec44c934b276e161c17a847726721b324eac0b70a9a21143bccc6711562faa2a6c151108e02dc2f789951ad634fc1e783050a9a2114633806d186e2bb45538c510ef213744328ce916fe18e431d81d111fa1ffcc258753139b1a648d1454d816e35ac1e7854d03822c4c4228779aa8e319a2a6c151117615342218441002a37d43bad3b70b0e11dc367454d82a222ec2a692132c8222643ef89d50bb71c1c45d819f0bb515360a88693016e2114aeb8c6682a305442a68845188915363bc8d6b079e0c1405b81511892279c5bc8375063a33a40e18f91139a4d0c2a68c410eea2a6c57088471a8e17bc69f9031154221943c6882d138e168484b80c116b12a8654d8ae10bde265418286390c7623f482887ff146a310a3bcc15113ce2de46b580b718920dd467481c31f2215346208a9b15c2211c4e68d4710a656dc9a185ef1366265469f83cf060a1e143cc87b510ca3ae40978639206223f47ce87ff076654c451a89c708225a2c3bc93db0cde186a4f3c0b702a231242a68c4115362b8442389cd1a8e214cadb9343113617bc4ca8d6b1a7e0f3c182875905ee2a842088443087e11047da94c32d1e279c088811306be154479e8ce90f0a1e640d588651d7240c4a1c4aa190a602dc4e695b726860bdc2a6815118821d646b58c490eea211c6a3889b0bde28744ca8d3f079e0c1418b8aa1063a))) (q (q (ReplayFast.packedGroup 6 0x47a4498891b07020ddc4e3877307620edc0b3809d0c46045a1c0c5ef1a7e0f3c430929d0a6e35ac1828321004a14ec3738141051247a42a68003016e265463a8697177a271c21383808d2f0c1405b854d0bde34fc1e78861253a14dc6b58321004a14ec3738141051247a47bc870f044e2c4c1ab869717de2d8c1b98b83257a507a34bc003016e31d457a85ef1a7e0f3c430929d0a6e35ac1828321004a14ec3738141051247a4709854d044e2c4c1ab8995082e0db47da94c31ef62e0c130809d18be4af43ac88df198212647e445b19a7e4a7405b8995060a271c00483818ee63ed2144cd6b060a0f3c1908d3f10c216c46b58305079e0c844ca8d3f253a0a241db809d021240cc0b3878f0a7621840a08785044e02d4589831707020dd470a83771e76032448a892b022e1804683962d16a61d641d187070e0a077426280b3007a2d645af8b4f0fae234cba643819ad60c141e78321132a34fc94e8289076e0274819886102822c4c00180b718ea306421384170d2e032448b899100120e0234bc2271a7e4a743c2853b016e1e3c6338305132a40cc0018c75082e2fbc2138bbd085235ac1e7832105120edc04e810902ce153405a8b1306ae17bc1b9804717063b943ac97f103ba1c148208c5f098a271c36f86dd191602cc2a8803d002915366b58305079e0c8469f8861028218a494e80b5162602dc2f789950b5a028434b828920660edc0b3860b022e24bc48c854c8d2f02842d681410c5214dc05a802511d6246c2a6c0c906ee429a29dcd6b060a0f3c1908d3f10c205040128b130a7616b4050854d020a03222a6cd3f079e218494e8537000617bc4ca8305122a246c49588eb1f5e0a248198c59076e10ac30581168a7735ac18283cf064234fc4308141253a14dc0128b13016e17bc4e3853b06ee02e457a8c552276548229dc305138e34fc94e806d0ed235ac1e7832110c2050429b8227004a2c4c00180b70bde265418b853b18aa2b9462c91e906ea56f414490331e765fc41db8c4f013a1b7c36e88e711d224c448d89690a9a188e8c080c88a7734fc1e7886102824a7429b80250bde26541828faf1f4223ac4808931123625a43f496450c6a14ea113c3cf1ad62c4c05b822718d914ee69f8efb079e218494e8995060a16b405f89c7022e059c29d454d885210ac81f97728a773ed4a61853b207d06b669f83cf10c218ec94e85370bde265418287ff0359112e67e8fb4835b1ddc4e34003800602dc0d68c6c844f0ddc5b041ad80064462092c5ef1a7e0f3c94e88610c76112cbc2400382a2211c2f78d6b1a7e0f3c1828125253a21843c28537035a15343b4878f00da089c3118cfb19d20c74789978500b2289c34b80030ef22b7c8c08ad68ef30c142258c0d0b5a02fc48389c680071e3c29b80032f7a112c2d68c0c8d2f054469f8125253a1e140d6854d0ed201b411383a70c4722ec18b835706ea3cec17b8759276e20643f08015088646b2225c5370bde26541e7830508961ffc4e342279a7e049494e8785035a15343b4806d079e21843148151108e02dc6b583052fde3d741ab8227089b2ef41ae8b62844f22ec21f834d0c46211c6b58d4715422b8c9e441ad816e11340d682271a7e0f3c0928861108e02dc0d689ef2fdd089e1b78b62835b11341138d3f079e0494430929d0a6e054445d85ef132a35ac18283711c2a271c67d831d1e2622dc8f381ad11fa47a43b48a350dc21dcc03683b1076e1044209809d11ca2ba456686238fb21d2c8ba444d844e34fc1e7812510c24a7429b88470bde0c145438ad117c6271c225884517d5112e371878f1059089e69f83cf024a218431481511176211c4ca8305044e2f8c2cc860b17c20ecc3498d27082258c436597e50b0e05d4b0042279a7e0f3c0928861253a14dc0a886ab108e02dc2f789951ad60c1411397ef06e2385467d831d1e260a4c2d6900911fa2b5c3ff42279a7e0f3c09288610c52054445d85a5044e1a4c69386cb02ea4c8c2dc422782a21aac42380b70d2e34fc1e78861253a14dc2f789951ad60c141b88e1519f63c4c149900911fa166456d87fe824b054442380b71a7e0f3c113878510ca18a4092844b089a188c2cc8541196a35da2a0c8bb0fa61fecb18444d889634fc1e782270f0a219431481511176214c1828317074611346fa844105de151c1ab85408d2f30ec2cc8c2a8a8f123ca1a97628a8335ac7ae444d9a7e0f3c113878510ca18a40a888bb2426326c909844c8897049469f83cf044e1e14432862902a2211c43c80b710a641ecbf7869311563ff4909844b089b1f7cb5991bc8897211c69f83cf044e1e1443280b72fde22ac0a88879024a41ec4ca8d6b2fca2114208844d2986182c5d88c0d25463fb2092cd3f079e089c3c288650c5205444238853060a112c09288ab138e151c34997e50fa621147fe8eab2426110ca1b92bf23fe4e3c2a085248a8f0c141138125138e22ac0a88d3f079e1e14432844b0c5222ec4238853062e151c7fe8eab286e27544228dfb0daa1de4990874b2efa1ed475c86971bea5c048fd82ef043e405489f89389d7322ec44c93910b0e5b92755c6db0da637ec3cc8779982218d46194547860a089c09289c7115602dc0a88d3f079e1e14432844b0c5222ec75587790a8e484c64dc8990886326a2a3c8bb1bea151c36886c10342) (ReplayFast.packedGroup 6 0x27c405489c70c1640ec038822b0c8d02a614986ed0ee61e52038c2271a7e4a7414983cf10c214dc2f78027120225a447e894b11d624c44ca830503aa388cb2280a9022e01c40b3844a80df000c05b885300de53746368af116c206d40d685f5024901be05b8d3f079e214c037947b018a06641158165050a341c57081ac850b2d5c2fd8c3082cb01bc05b885328f6066469f929d0f0a089c0e08f670e0e34fc05b885300de51ec41a41259a7e4a741e788610a6e089c14980270bde35ac18283771e2a17ec80440c59a7e02dc429806f28f64a741e788610a6e089c01381c1000617bc1828b631ed2312430087791e3e03145c1877705ee271c09283211779049611380271a7e4a741e788610a6e0a4c2f788eb126202dc4ca831707463b84054811702ca613c2ce40c5862e08acb0e406f816e01bc1808b63018a02dc1e78d3f044e07040e78c551ad60c1487f8373063a02d45588f150bde04941428c3b0c722c1c43242859832192c85341259832073c62a8af5004e070484b8125224630ea092d02f2062317c5a08c66818b02dc1808b6300de04945c18285177a0d74062428591a60e2c31140c59a7e0f3c18285ef016e089c092806f060235ac5b18f1515620c740628c19132a2ef477084271f6a06ac142888717060bdc57a88d303821e1490c804704a64b140ae83a70f221c1c62a43a7804e23ac47e8777126223944e3859f022d0c0603781250d5635ac69f83cf113a21840e5830105133c4c144430191a60c5c1ab962d0c463cea144c3050bde089c0138d3f079e218494e85370eee271c14986ab1ad60c742d69009035a0e9c56b41cb844e34fc44e929d05260f3c4308537004e17bc4ca8d6b060a1374ad1837529860c7478991e90b6216b434b406f8d56089c01385ef1ad634fc1e783050e66072c44e929d10c214dc149806f09ba568c1ba8f1319ce47a46af906280df227405b806f15822d1c0d68f6716ad06b61138d3f253a0a4c1e788610a6e009c2f781ad060101be1138d3f113a4a7414983cf10c214dc01385ef1ad60c141bb85f51e2a1b7480488fd00de06b20e5c733024a089c01380b70bde265469f8a03079e0c1457a8b630ef230ec0e58b830eb21d4c62a8c0518be07440e4902f0da6271c7198f991f3a259447e96450c7638b20e5c0b7044e1de461d87330bde35ac69f83cf060a073c1b98c551e2a2ac43a58547180a317c299863900862194298852f0396135c34187c90aca26f427c41cb816e089c3bc8d6b060a0f3c0e78c551a7e30ec2f783731e2a2ac42a3863910ca1e140e0878d18ce1c2c25481cb004e2bd40e1874b18be40bc4728965132a591408888e1180a010c39988d3204a40b46458fb5055e0ac43e5825b002a08ec3c1819f12ae2004685888b0cde1b3a092c6ab044e02dc69f83cf0aa20a24092853b10ca1dd461d87799f7e3d9cb2a8c548eeb02dc57a8227004e17bc4ca83cf060a18ec31c8775076654c41428fb28eeb18e431d80b715ea089c2f783050c16044c2a38b830eb21d4c62a8c5f03a223722a3caf5004e073c84b8c550e9640bc62f453b91a6161c14486ab024a1dd405b8b6315ea15440428d6b079e0c143c288550a7630ec3bc810d0a8e1e343c88c6718aa1f5c3ac8a7117060dcc87f831d183202d49d54779844e009c2f789b3132a0f3c18283b32a6221f4215842903565ee430a4547844e0a4c3c280b715ea009c2f785468eeb02dc57a8551010a089c01385ef1a7e0f3c94e88610f0a14dc149853b187618ec2a3cfb320d2319c8f487d7039e207417b8b82824b1ccc2a88227004e02dc2f78d3f079e227494e88610a6e0a4c29d85470b4a1b745608b57024a18ec8f488fd039e06b236ec2271a7e227494e8293079e218429b8733004e02dc2f78d6b060a0ddc78a8ce72012291c5188a13085600247d984290eee406c56287532085151e1138d3f113a4a7414983cf10c214dc01385ef1ad6214c182967f06ee17d478a8ce715ae30347d98a308a773efc3cf42898b0e234c69f83cf0512227494e88610f0a18a4226c817070315e43634289844e070405b8d6b079e0c145b183811832031487f831d17060d5c17b8288870302dc5b18587010a234c11381c10bde26546b58d3f079e0c141c08bbd1dc2109c1ae81091f6a06ac142853b089a31545268b8305ee3754410881f0f0a1f54bf6886518ce18a431387748a771a443f843818b0e234c0e083811706073c62a844d0d1615e43488c3b102e30ac2cc96f9112d11362c388d30a763cf438682f5098e4ce49c8806487030bdc190c38b0513011c12c4227800602dc6b583cf10a60c14589832106ae089c144889b23da528c1c0844d16c60d740628373177a30645c182f70eb2188c79e8f3f0b0e14ee3d487b526724e42226c003016e0f3c6b58b1305120e0422680b700060f3c6b58b1305120e0462a8fe3000602dc18283cf1ad62c4c19080b5044e0a241c0885329461aac8f6889b004a0d5c2f789951a7e280c18b83a305ee2d8c06280c1183214ec31185871e7a207c3c285470faa380c43286f90822319c4e385331f6a530c12e86978c164022311c2f730ea12540cf80150a9b011c820453b94061ccc3a98c5f0da639c21c0c377113a2d9a144cd6b060a0f3c1908025162617bc4ca8d3f253a218429b81410a761b9c2a6828911d6)) (q (ReplayFast.packedGroup 6 0xc0459d84dd00922c141808b3b074e0e54584838f161a0c0c580835703e22c5415483d9009626ac4d4897f1a7e0c7416e80b515762c721d3c3011676012458288390eba2cda0f8c049160a0c040f88b3a85530c0459d84dd06022cec0248b050a7207c458a423386b235820f8cf43166d06e64698493103e067c046408f8f4a346c712408d8b0e0052045c659090502063f385bd098e44c4199407b83d20cb2035c2132242559a034c7591b19019e45f843f2bbe61b2026c73d105d012626b84dd00922cda025c3d9296d012603d8b150102019c034804b00d6012402681f1208654ec586820116120c0c1ad88cf011e022c58c873f0476255c5068c95067e03640468b210ba220cc26987571b0a4f42046c5e71601020603d8b45162901ee03d8379160101ee1d38b090a7207c4115807b296e51d41e083c908222c440408b0d083a0aa2040ce3901023e6c6a781b9044652f4b1b82cd077e213c0a4801c80f70e9c584853900ce01a4025806b009201340f89043011e022c4d589a712b6342c03d87330e722cac6998b43011a366c0e08b0d040208ca046c06700d2012c0358049009a07c48218e2727c2366c70d8b0c80f7256c03d8b0900ce01a4025806b009201340f89043011e022c0469073047607040fb8201161a0e24678833101b202d40838b00874f14e40338069009601ac024804d03e2410c115831706da0f64a5b89ab12b60e9c9e887392ea50e9e1d38b3307b20db429c94b71356256c0338069009601ac024804d03e2410c71381c120e61cfc58c43a787b20db429c94b71356256c0338069009601ac024804d03e2410c298878531021d5c58c873f203241ca0fac4e7140907c62a38b3f00960134033806900d6012429d93d10a7a2cec3a1845f038207c40fa8b0906ea13e488f41f58a8e2cfc025804d00ce01a403580490a764f4429e8b3b0e8607c49f086d508be070420d889b03ea2c541fd83a720e6256450186f50f0a429443b8b270cb6024a20dc04b009a019c034806b00924f443a1841a8a8f012c026806700d201ac024853b27a214f459d874308be07040f893e12466282c4af83a720e514f60f8804b009a019c034806b009214ec9f08b3700322cfcc408d7500322cfc44d88cf045e2c542988b088a772cdc1808b3b0e9a33b41808b3b0aca117c0e0853d01da2c242a3853a8acb03b4584835706da492c4678b148a772c9c29e8b430a76023c045823303ee3a243de80ed1612006459f8e3d162a0f64a5b89a9134e34fc6858f352581151e5938b4300322cfc4ac8d3f00f22c444278e3d164a2c5431792c08a7b1d34699441b874e106a22fc45f09ad13e64ac8843009601ac02680690092019c9f086d514061bdc2578d6b16220c142d7831f1b222c7222fc45f09bb13e459f445f83e2117c584804b00d60134034804900ce4f8426e8531162a38f459b453b966e1d44c04453187b20db42988539915a22848aa4531a32a52da26ec06b00d2019c02680490f0a62043a6870688bf0c0459d84dd08bd13e600c8b3689bb2cdc00c875119de33dc59f8b27115a2c5222fc30116762cdc00c822f167d07d645581f5167d0c86349921327ce17320fac8a5107a2d0a0f8c83f167e0c840f881f508be135e1808b3a8837106c417445f845e2cda0facb3f03ea2c5443488ab115a2cec6778b2683eb226c69a90cd167507c659b81f103ea2d0459542a990922d0a0facb09107e2cfc0fa81f7055225642f7884d16210aa60e7808f011608cc1b98b0083eb0c8401641f1864208ac519845f03e207d40dc806305522cdc3e893590e5912a63cc844b21d1117e1158a330642117c8748b3688bf0c843818b3708971f4442587830a7a4cbc806441b9a0241ca20cc1f700590e9e1bf8b0086430c0459d8751166d0c0658c85fd16010a4e00183751f6d0a2603e85b8850b067c36287d729c1089e1c88da88397072c31d86391201072e430885d07ba1e444804125824a31c20dac7050e0e131c0ee81e7308a0192092c1252386117a0d6ca0114a21bd442f81c1078251b20b2c12502ca31645918c7082cb049422f86e710962cba092cc71024a117c3ae8ca7107104960b28c4d08be3d0c5f98b67032e34845d281ad204e16e405a81251d7d06b622f8b672d822f04181801918ee3d0c5f983d906de31340cb81cb18d634841158ab715fa2d0c61f8f59036a06b4790922d1b26030452d8a5d0832106c47a84691c3e16ec1718667095e25bc4b88905193e15fc3c685388397117c7a18d2117e6006463b8c4d10963d645b38165032e2e941b796c107b248b44268e7c836b02d40d6c0191eb2117c7a18d2117e631dc0b28ba52d8232945e04165a4a6117a092c45f2d82417c5e040a992ee0b8a037c65d19a1000e001806f16ce02dc001806f151231d2038c37716cd01be03880a91a7e0f3c05b800300de47b44308d6b062e4e7c7b9819903960a22038c0a91a7e0f3c05b800300de47b44308d6b045601c478980c586ee0dc45a740719a7e02dc001806f23da4a741e788610a6e089c14980270bde265418288eb0eee24c44e380c50856105c56881ad00e2001cbbb40c59a7e0f3c4308227132a3ed4a6181ab0c1601c2054cd3f016e000c03791ed253a0f3c4308537044e0a4c01385ef132a0c1457a8bef082e3ed4a6181ab026e24044758e13144a) (ReplayFast.packedGroup 6 0xccc4a7808129f20a741559789301a51e43a687250e42588c9ac8851112a0e7a08cc0b30296046419987012dc930fe2f18c4096872d542fc8bf6967f516c6234b3b91ca22da12cc32b064e096259bc77917ed2cce7858c12959f283464a906c93d727ac52b8a650c2a184c56e8ace9657237c3fb4b27980600646034b25912e1fda590c36120d927f67d584d913fa179cb4386db16bd2c764fe8b7081cb1b4c100983f09b2558c9988a0f1406340c2f38b4f16ae10744508a1101c92c665498c2d0f022e4a58ad5d924cd117ec0d8c2883975524450955c8043008422f40498092072a588c04919152c3602491e89613008402497cc960f01246a84a798042012453c488d804201244464b058092008469c4b0180426302333c0490042199a57ec0490042615257cc049004261822afc0210abd2bd601080491b612bc6024802119412bb602480212c4d2ba6010804923c52b9602480211e65039602480e49387008402489c28967012401084b295c301247ca4adf80420124bdf4adb80420124ba04ad7809200847a449d3809200844e94781804201243c04ad3804201247884ad180420124bd54acf80924a0a18cc04900420c624cec04913392b36010804921512b26024963a958b0124bc24ac1804239da3cbc0490f2d2aee01080492ae1272602480211391165e01080490b2d2aa6010804924912a860108f2c8b1f0124010858e87c701241f14a99804247da4e7c0210092273a487c0490042243a544c0491f8128c602480211c0d289602480212855285601080491f390a3e0248021051d2816010913a93df0084024916493ab008402492e6937b0124010900692f300840248f7492cf00847cc495b804247c2498c0210092472a48ac04900424722484c02100922a62483c021210d2416010908e874b012401083a492030084024902491ff01240108fb291fb012480448ed804201247c048e9804223a2006c0210019239e01088e691c3008447048eb8042012480548e58042239246fc02111bd23760108049191122de01080491211225e0248021120921f6010804911d921a6010804911fd01d6010804900e920ee02488ea906b0124480405980920162416c04911f91ffe0248c9e8fef012470947e9809240b23f3c049195d1f4e5f287f717c11e8e72e91668f3f177c3bcc5e316a11dde3ab87b530191dd639f8dac8e07008491046edae5a40dc5bd46dd8f0614fc9ac46a189da173234bc7e12fc9191e40e8b0305f1188e1a89333069917662ec85b68bdf5f7c5f045d9b192132a2d8cbb3175222b42d7cbbb00322efa2d6cf4f17ad16765f48be716de544c5f5457fa85e318a2b2cc7517ae317c62a8bbd0da63df229dd01d2c6d13e60248021132a0c2c6478add084e3f3c8a2816d0ac63e0403a80a5014625a44e38ee107720a1c84d44dd83d63f4438542338d225a72094d5e7275500e6af3811902b50086569802100722bd201bd06515cd00d617b875330bd00860108ae9006a35d457840358a762b042fc8ad28067212c0d14021825200848228129004200cc36984f915c900ce80d8a1712be159401984dd0066406c50b898f0252008401a883b0eba2bc201ac357071e5bea019c12900422b248b981291592406c50b8021158a00cc6b88acc806704a4560898f12be00dc019803506ce0cfc1a082390616070407d8efd15a2107411945658252008427cc4f91065151e29c97e50fc239ca29cc6a1261114c632d961f26c101ee1c8807b0eb207a41fc8cd089af454c38d423390922bf2010c02102532bd456980398bfa2b02010caf1025214e40108ae51136006446788cd15c22b4457c8afd006e00cc01c82331b0a285c4af898f28664a5c56292a7159908ce01a87330e722b1441c838f15822b340cb841d046504a629c8afd00422b9444d803700722b2457888cf119a2b4457084d70f7e2bb40948d850e6e2b4a094c01915fa1c3c01b8035142e284c4c78a67109a2b3c8768123261a19bc56f8acd0252366a26bc6d3006e00e438f8a1314ce39e444080fb0cea15fa010c5650042135c44d85310a8e21e401b803915e21d5c676800501f616746b1884d15d916763ab8ced15c22b245688af9141e34fc75a862f0aff213c56f4021804214c457c40218042159629c8afc8043008429dcae1119a2bc2010c70f0a762b7c04b8ac10aca0084418973326c65d2c8454565806e00d401c88391b360d5c1c98acd15a210741a0898d1316284c4d58d6312ce2bb429ec84d01f514ee01b803509f220e46cd835707262b34568841d0f45135e26b94bb1591135e26b8adb1b462be429c8afd0e1e14ec56b809715be18d429e8ad10a8f233c578453d9b462be401a8b3125962b3229dcda315f21d6c01a8839259658ac1ab8acd2df62b441818b3113120f643148d6b1da514e645a8af08a63006457844d78a62135c57a45318a6214e46768af08a732b842f18ac08a631c3c01b80390e6614c457286d31b0a283c5018ad30bb22b5c29c8adf1cd63b5c2ef8ae08a73135c57a8ad3007200dc399853115ca361450a8979006a16642ef85c915c219fc0a981248a63135c57a84f98eae2bc226ecac515520dcc56044d78bd22b0222fc30d2c25106e630943729fd0e9e7bb8b96860330e400c8c3a855337c42b4881e83e3323c308888080972f947a18c468093)))) (q (q (q (ReplayFast.packedGroup 6 0x49433c806d04aa558261ac84f01f60264308830b108e1f4c09284170d5e214c46d804b17f20d844fc822f28d208047598e65131626ac42587bf13e927e60258004813302644258678813330d45fc87d3108e049442780fb082e0f24025866f186e003ca3486db0f7e469c5328a631cb634fc0018e23074e512c1c4911d13f24854a5e873f0eea4c94b5790b728522a4c61080990cfa2b7a61bcc35108e049442780fb0d5e214c46d804b24ca06641d34c358d5e214c42388db0fa6049442780fb082e0f24425875d008e211c092804b0cf230dca3491a714c634fc0018e23186930de1c7875d1bfa201466f4c35874e3fcca2546af8d5e20ca618d241280a295c307896c983f310c3388c2497f32de43388b7497c723a4c2b4679988a309c338c6790ce2049442383008d5f1abc6c68be31ede19bc3a8917097c71abc42383010ce22d0a357c6af1092213c7b746af8cde1abc7b7800f0ea2519a357c84718422fec2f38e708097012c3e98471915a308445696672c05012e5f1804b024a227c667404b80961abc610444388864f6a025c4710cde012c9ed8be3108e0c0449cc671188d012e5f18847060219c442480fb1886381c4228847060219c46228459009644bc308404b89b20c042cc86710616012c72c8b7888e32f8c42480fb087e18441858847060219c42388c431c0e2114622884706025f242f38dc516c111c65f18847060219c444d8c470887110422180150ea236fcc3b970708e224e25f1cc8305550aa617b875305521ca25d8cbfb2e8e310a5cac4e31dd12dde5ee88a518112d5e31489e486eb0dd40e78d1909fd152e41a89768a8b15142db43019872152c5ca8ecf16ee2d5c1b98019187a03941808879024230cc4228ebd186e2ad65268d0f021d152e5a280e5116a2f8c2a58d711761152e55a80fb0a9630d400c8c3d01ca054c6188ecf16ee2a5c5ab4ab581ca0e8c7724a979bee4b522a5c019187a03940a98c310ea2152c11788ad17c50c060908ecf16ee30cc3a28bf881cb2ad407d81251d9e2ddc0908c3310562a5c1808c3d183e2f8cc1b80e5172a073c182836d15c903967888c311d9e30e460f8bf917c620ac1808ab501f62ddc0908c3319de30d43698edd181a387c5d880e52c2a5f442698659089d3b765ab85f317f1307e22c882b060230f461c8ab501f63c4461881251d9e2ddc0908c3319de44e48958c35172a2ec41e7855f8da6073c181835b063627fcc5b8d6b0f26157a378d4e10b0e16243788014956b213455a40e5983e04945d88f1118623b3c5bb8121186633bc7898c3501ca2fe255acf1118623c845ca8ab522722f8a55acf21172a30dc76e8c3d1e2230c409288a1156a30d46778c389e433b740909105186e30f47888c31024a3b3c5bb8c3318723c4c0878a0714b23c8465f8be29e4304846198edd187a3b3c5bb8f11186230e4789810f140228340928cef186a3a8c71a8bb103ee0e349b74f139d9e2ddc0908c330e7233bc61a4f11a98a2d5a783c89f2ab12ad67678b77024230cc3df8ab524b62ec2767cb57298a30c47838ecf10653c2e99a88829d9f1d7461c41219ff63c1c78540ed8eae03b48288a33095221440908ebf043a607c65792f3236104860769051146607b415382a10242111cc5241218eae04846578ece9e172d5ca628c309e0f233461c4ee590f23af276ec82b06013b4e45b8953040d3afebe0870689531d2c254489191224cfa75cd053098e51f275ac36719511c8e84187830e46465a3d7c061098e1ebc95785bc9d57346c99d4e89ac3e389273bc3972d8539ce6c68c469ce32d5c3388b589a2343ac6888fd6868f21e406c83470cde57b2735c575267d08a6042808309da007c1144e39b03e084410a9121002a38b698985ce9c4f0054222904b1c4e579c0aa8273077d389e3f78b1f260a13b26a7c38903d64842678c5cf19e2353c2e8818525e9387e4668d709c37035c90a4e13af9e413217ec549224a0bf251cc3c91471381e5fc867117f5380e35294d8926b225c49a4b0b80c62c2a6fdc1db2b5d3756a7d8153285936c604380832e1936b64198041107223141cc4d8daf5a30a24e7c261142921d65ac8c211766038c43a470d89ce3ef22a9c4c70e1914a676e85290aa617e43ff89ce815301d405441578b9e055c58f4d619ac22fea6bbcbf70e7e30926b0c73f1885354692b8e632285121e41988cd1a660f52152c2a5090d351e1a480b29a73017cbbf82a119a134d648c882c9a1b1d64683c38726ad3406be294b28893112492f4cf79a1a323a660c0d12d06019265ac5d101b23f3a657cdcf2fda4bf400a4ca7a51e2e92650c6cb02ea4cfa2b3cb8f253a2f12244c64b194214842b380850d8e1b2424493229943192c88147a7834631b2386c7a70e192a9e55b8aa30f7e2a9a64fc1db044d326e0a188fc99174dac74c4c8980da2172404cc7518b250c4631472598e6388c62a4721917a10fc44c461f8b5a25aa1ded83520e90b3e3c7878d0fed0aae6248c2b28ae19c44238c3a8233186c30b89670c6220b2040c4e909ce0b3c27484e705561c84b72874d0e9e020406b88090b760e7c263870129f1020627382ab0e4202cc1de80810b7a053430f812c81030aac27484e7098e04640404721a62654fa155c4e905550b3e03e82ab88a200546bc82cf305d020603281eb0662) (ReplayFast.packedGroup 6 0x5a640a981250b4a0e946778097060223346b88a5f0752161c00a815d1c6e106c3e6931f1a7e262c41b83571c9603ec73e8a5513a2586a3e6c41b13160e94b4c8cef0b4a025c1808635119a392c429806d109a29543e68a631a7e17cc87247cdad32054c73e81251ab65a9c07d83a52d3223347258cef02a604943e687cb056e0af45be8be914722eda3e6c06d0ed2106cb4c83a5119a392c677887d145e1f344c585a5012e0c042c980fb14aa57bc36985f312da0c2c5a5441bad3233bc0a985a5012e0c0431a8853024a295c532931f2302322414a884d01f639f420d93ef2d4e0f241e98d5b0f221f2c5438b2494bf0ea4b4c88cd1c6e24e434a8d969273005434895a887530e945a28083010e0e94b4c8cef119a38dc6b883a90cde17347b085ce87535a640a9812507525af44268aea8753169404b83010c6a164c5318d3f1366322430a884d075203ea05fc1cf151a16945a88fa50e8a3fa42d98ce3234a1e4c3c886d9017d0e962d28c1f16361eec49c83010c6a164cb7583a52d3223347528c1f14be295c4ee897f221a073c5828b511a5644aca6d4b05951a1d142f98b051f4d297e18086351912297c29e493992725baa1d2d6eb186e3d0c1d28c39a00233fc5b443a592720c0460f85a52d320e9452b8c390b2616944b6965b06061eea1d2cc1f186e5a647a189390602164c0a98125263e460414a8c3d19de1eec2d28efb19be596c181896d12d6251c4148a651402284c4c7816d221a4ee496d8d03074a399a66fc5a5163530f6b4c85a5183e30e667792db0da62c6a61bd699186a214cb4c81530b4a4d5261ac8cd25a1307e60f87572dd5307eb4c8ced2dd52fe60e792e0962b0c0c20e953c951b00a401285b2805700ac903934494472d1cc208b6e92af0c2c4ac8957146a3254b3d49f9b15a1752381ca150e052506440884d263924e62d29414921b342c4d78885121a220249ac6751a1626bc44282c3253e18540b38af4921b0b0c309861502ce157457a48c3919e300a460c09d02660452449c1a31d16322208bc117125a23721d4ca631a7e218453283a3075253fc87c93ee8dfb155435a45c7909a01b22b5c84d1911121e5f2926d21d911861c690ea81cb445c2a1856a8027004c12a801916c22e7c6018d6f11860064601865b240a5722009c5c708b209544618019062e03945b08c030dfa46e432d84870e9a16dc0098fc70b72055495785e708c230a237ecd6f16c103962e386e501f60f0c1828153024a105c12a883f02a6006462981250346210463280e50daa1bf401d8c290fa7166433f92fa8dfb305c51185931a991b9642182548b8f09544218255003223042e386af0dca00ec58d46e5918620dc1cb835701f644e48958e972372054c42080e5107e00643a686e52f222eec0d18153024a109c37e84d318ca31745c08e5918051bf60a981250b9a174433780d91ca6222a372c65b2fa11abe12a80192b95171e89c86e702a62104072883f024a03ec00c84fd007644ac74b8c030032068c61485990cfe171c36a82fe8b8f52ac97d44fd8032305c00c8b6100325ba212ec5090a0209745954487918646e432d88770dfa16da22dd5d1058623721eac6af03350956b6a845b09fa31bc2e38c0711265f4438c84870eba171c603889304aa116c63784fd2fa21c641ea8659089e134cb7e8c6118ae1cdc5df86d316ca31dc5c2836704021b941858bd9109a4cc4aa48a17162a263c3378e2f06811c6617e8c788dcb116c5df84fd18c208045b28367180e224cbe885c718ae1b4c12a8c7717e20f548a18659131a113c50984d32661116e5b28c0708b6179c616445b98de37b462588cd1d4a2e142e38c5709fa376c603912b17e2387cac48ba304aa31dc6308b652f8e12bcc649021224a280450585cd1a16257c68e866f256228ec5ec884d18d2552477f845b111515562aa89348d5f21a44a046798da624347334671909a2f62308d22f1a79171e6378757200513eeb318389277e386c26293a488870784b9d829f037d086e41988390d721a4434a97d1002a5bd410d982f041a0e621d3c2cd2ee909560a99500809739cc27d804b10f250547b7404b8132233c27d82550cf2012c337812520f6211c22188490dca307c07d86db0b8e4aac54683a71d2e548a2e3c4fb024a211c04c866f0096095433c88cf1e862fe42218c1f0dca3e2c644873914ae249c0878b45074d13ee12a86790132012c33785c7072639cc4678e4b30ee4aac5fc93b9183e0ad410084fb024a211c4248f8b01f60c2c4f48989141e52e43de889908223ad47388b5489f7012ca2584fb1d45171e2e38e730ce23e2c1d380990cde3dbc45c884901f60c1412a8853056a110c7a18337183e33fc7c245c7874e012c04c866f0ce23dbc45c884901f63bd45078989060a095433c8e7717f239cc2218a8d183e184467f86db040232a420888990f7a171c6bb87188ce302643388f431ce519c642389f931210956422812510f2212c7b741f192c6237204cc0991ede0c0435788b5127230a205fc0bf018e2caa04cc6af0fa6012c429884711b6049442780fb0132184461a875d0ce208bc1d38ef51312298c94b81f103ee1ef4016941304aa19e2338c8470132184442780fb024a1f4c0258c37074e3bd44c489a910ea19c469d4c37986a026442780fb0fa6011c811884b108e)) (q (ReplayFast.packedGroup 6 0x1a744c383988d3b24a44eb83292fa24764384869d2f151c264948bab16964ce4b49432990725f1c2dd83290e11275e5dd89d70b62274400c8751177e08bc55f49d7930e35d45dd49d193a22ecc8e18bba93a356345a54987919e2eea2d8cba90b62004c0a988a1178124a65d680bf0b5d10a67438d8907b2364c85e8323104e0c1c30a86131d2204cc2ae84288c4b189460c491790be21948f688472fdd2426a44978290eb33cc4b342f18b0e162446985192736348c0bb81a11af20bc242bc37b0e7a08044178c9724991ace53588f50d65005e00b801283df62e40f7457d8606336a29ecd1d19d114a61c285890b0e61d4c3744f3947e32546858a41257207e427c41c782c2049405b885324da220418b80cd000a03ec9b98301109a095c09292c114ba23d452d89fb14ae249c44087bd110a108416183d9017e57fc553853d112e25bc064805300aa04bc0ca92810d6a11a42be855509e60b6c0e3875727b9071eb4d806d28c6073c37c40c988b6245c49692c114b627ec52889af14ae25fc442842105860f642148007060e045418e831b0c2e03240e385288a7b4a7c3e28c5a88534b0452889af110a108416183d908b622dc49689670c2a230486d83090229033609280b710a649b40b083d9062e02fc23d92a706ae10a429e866f009617342e797c72fa2129c06c85490c522cc42658d310eb603348da453d817e02dc0b083d9024a214c9368429062e14f45328a6312fe262c69f92c10c525f442dc8875016a2cf45d585df175d14f605b8161024a214c9368db92d2d10a604b8b53175a6014950416b8bbe2f820b0cbdd016e2f94083c5f9169d0336092884f048102de00b8bed019a054c092801717d22a1c59188cd1d4a2f9c7d38b6f17ba4ee40e78043020e02dc5f5859d0f7e28046858a0d1116459c721866f1c8a2f8205bc8cd106e0d5c0e786d302a60494425884d060203ec05b8305149a2564507897b04726164900899312d607ec47594c2820f233441b83571d4a2dbc5918be7039e054c092831702c2041c43d87bf21962fac4268c9082c323347528bdd16de3e9c021883706ae2c8c5f381cf0da6054c092806d0f26213407d80b7085210ac4ac8a0f047a616454c4107919a3a945ee8b6f1f4e010c41b835716462f9c0e786d3066e054c0928a871b7628045048a0b141a330c494895f1a3a459cc2c90b70e2e480411e8a4d235e2f8426984d515ea03eca29816b02c22134180810717d602e4664868d11be140414187f6819b054c092801717d2165c5d480cd16de0d6c29e8b2317ce4ee42af83df1602215c4c3887b0cf114f600b8bec819b005c8e18bec802f033400b8153024a24244e888cd106e0d5c42589d70a7a0c044508417016e0c1453190ed234206dc5ba8a93039e2b924ebc9d1119a165c0a98125019a005c45083172f8e6324892884d0b9a03ec33780b72c6527460668153024a242445090c90a7924262cb91c3002e117e601803b2b91033600b8153024a22842cb806d197e294468580cd238604865978153024a57fc01d845e819b03340a98125002e01b465f8a511a16295c72d892711424ee40908dbb16fe4dfca47412198a24dfca4840cd82a6049400b806d197e295c62780cd16fa4ee487b40cd862e31744668ea51869005e2cb801702421d6c06681b48243054c00b92cb16460f6409288a116c22eec4eb8cd729d1005e2cb890902a6049459188a1219203ec18b884f109a005c09083d916c22aac5c08c6526e60b7c4ec8a2f1cb62742517c18b084226b24ecc3d91142295c53292c110be1ecc31d82ce93a325fc36d8b81155616e405a8c0329160c74721985909aa2b5a00bc153024a2c8c00b88a1219203ec427812107b218a49608e9114ae294433f8e5b1a1630a4632948b26fd24265918c5c8f9b25143c045978972165a3ddc41d15d112e605f84b88b2f02fc60b91c3017e054c6088097181a165c31c863b024a304c5ef83d911422a3c18b8b732cda376c1b68a1127762fd441d87f712361ecc532897f12124aca3d9d5d11bc2225a2cbc153024a02fc6098097181a2f7c1ec88a1151e0c5c9608a5714a2249c72d8d0b2ba237843dd8c17119a2fd439b85971d4a2dccb36836d1b26469456b459782a604949608a5d11ea295c4c588a1017e2a3c5d685971662329420e83590f663fb23ddc0bf182212e65918c16874b10745d640bf8f9a169405f80971c7a5baa05fd69922721eec18086350b265a6425c8c1f00da0e9444d85a513a23524b7587511fea28bc66f965b060625ac50089d912f644345fc80be945f307c25c85a516361b545af85f3180127464e88f432dd52746a3183010b4a4b6c4e883032256596a4e8c5930b4a25ac5008b1b1b76443225ccc1f2d3212e489c87cdad320e940a981251142536a25cc7bb0f9a5bac4e885a525b62c6c2d280970602164c36984b916a22dc41b981cf145e353473444b98da6169404b83010b2612e42f98b47039e4084500896b145f0c1429e49d193a2625cb4c49d1ad32054c09283a519de51723e6d69902a604941d288a10f9a0e5ca6d47cd874a226c41b409b81360cf21d4d6e52dea0efa1d2d6eb2d322c8c1d28b450751106e031908487530ea41d29699119a392c67793b902a604946b88a5f0b0e00540ae841b124e1f344e8884d28c65b6464e96d693a3) (ReplayFast.packedGroup 6 0x360c9b7884d1e962b5c21981a50446021c04182b51c065f1a15ad1bf264a0efcb1b83e912f9069616683bb04f2088c02f966102ea06920e3c0ed02160cdc0e3884d0569071e06e8301024a51848028c470c5e0494426889281db03b442980dd024a556c0648301021621340e392a7068a19d4180812510a6556c03693b114c62204b4d845b16be17e419a445b860218bc42981252ab62c3c5288d0b1dfe110e5ae85f917fd0d16a31806d188231146218b7905bf1ce467a41c780da214c092955b0602071c5328a631cb634fc78182571761071e04c8853024a556c4408257066a177c52240ed909a037406480ed10a60494aad8301188e19d4aff862f08de071a076c0dd01920c043ab80ed04ae311462186db024a2d645fd8be51536214caad8d9b254e4dcc5cb8b7907b20b7c6b08a2f13b225fc72d935f216e2ba2076c125060218bc3ab885301ba556c0648d9b01da071e5318d3f038e3a1c0b041c7969217e45c740ed8eae366c09283010cea18bc42980dd2ab603240e3894081930374429810b01921d34b858461088649941a296bf043a404c26280ed0f6a579c08f8d47221d0d16085874d109a38644e8970b068a32bc38691b101da08743d4939901de261a221c8532dcd032606e830101920e34c3b884d035b311ca308443024903264268301024a03742e381ad10a6556c4598a51135e342c52b897f124e042c27e970926e6169419b83a30a16026447b80c9172e2a6c6208b7917ca2d646108c4507b2073c558859923421f1436a87c708521be48d7845b12f218e424e89bc819326bc68593730c5e03245f08599121903267d1862f07b232942148d1916f6308c6288599019134660e789ed968e178c5ba48f790a656c2459cf0310be2e5c1ec8be48a171d441a2850b2fda1f6c8d8872711650d163a88839088e11141a28c1f0029142e3a895dd195e1cac10e80ef11ee132c031850a91ef042c2db8a9d1616142e7a2898689fb214c06e81252ab60c044268c47088718bc33a8892835b0374429838924ca2b5ca4d40dd860203740d68cef18a6042c895885319de3754b8481250e9a43ac6cd884d0346110cb5f821f043a0d1480984c509fa16e43148bed173e385c61444fda09613f4af384090e0d13f6794850b077d10265198409077d110e085874d1b362b8c11990b91f8a27b4713907527560d5422180d6835b44ac05b81ad16462e7c085838909fa4ce4c0881e3277a484227ec0631a9d06b689580b701ba2e6470f8c5281bb042c895885306021b9c426806d09fa02dca3180dd071e470c41c8dd5173e1ccc0d6812081bb1b9c426810b060213f4a31912b016e01b409288f71c3e2e345cd8b9d1bb62e3c5a488a101ba33d628287ea91ef042c895884d09fa02dc3738b9f0ec2366a27ec6e72256214c092970919de37546ee836d1852068c373806d0cfe476c4498a6514c618a44938d3f0b6e217c25783c111ee29821b6ccef007506b668581ac8217213442484fd04aa042c22c91cd19be070e05f88cd19de35c405b8b90821713f412a810b024a02fc60a884f17be44ac1c6936f300a07dc60b970530ee1ccca5a410b824a02fc4508ea122562f7a064d2c107b20db45288e911a1626bc3e280c90c2a184c214845b021614240e188e099e7004c00c905699c7095466fc0bf182d336e05f82550032004c8234cd7860a04444b69684994b00940138322993b03ec5eb4c75824a31d2496c5090a022caa1b8c371228d22be17982ac8d670d4493f921489f31ffc91840d584561cf406a409b813e026a22ec41712b6117449687ff05063eb2003cd5b061613e400388ec8d5b105c45786b30d5a43b264bc00d128530f618488e4987719f4b898880986f073c9274c35842e33d4c3a924498670e14694848d01e2452260fc4e91fcd2fe68a28a3095d32b7c38b47fd80da49022d4c7ef0b710c0618085a918751eae03e83a08d7b206435e881a8d9b355c417424b87b22ba4181824a8cc3018c03093be830b1fec3fe88d30f56359c68d86610342124c36682d7030a15e400a406985ee01a25e5cfcf22b2036c3f34b3d860645120b7c73d28521b6c44e8d9f1d46469c77f816f15e92cc60588354886b10d4bff444191a6161c2c480152736484c22082ef29a52cbe17b8391091d2c6e3c887fe95af2134c35446da8fa196429488d309061b1c56b846d25122c166a5828896030cac2dc4ad7a8fa0bdc24798752c12594a4bac6d31b3e2bc20b4d27b061a0cea08bc3c3060a26ac4d4897f132a0c741d893f5057a05a404e8133022d057e1e1830506e229945318a6b12fe357c4ca88f51c2a0c7441783b127ea11948bd8463046204e4158815f12e91b7e36f88e494bf30cc4238c58947302fc12a4987930e0efa4ebca5714a2262c68588852ddd27462b78522930f5bd413c49298876124a3a7c39126ad1c260ee874f25fd1a763e8881a8b630bdcbf9947c8b5f0bdc2478d23243205dcbf6416382c62f040a9969682c716bc4eb8bab169624a42d881630c525f445e545b193ae1a745dd8bab125260e40ffc7192fa1058eb4b89d7176e1a744298bbb119a2eac494883706ae07fc5da887913a22dac39c86d316962a0c5d485b1277621345d38e7d25d64d4c6cc895d245a1f2452b8a5d02c6249c47a8e3315a11a765a58bab17964ecc4e888331072))) (q (q (ReplayFast.packedGroup 6 0x21340d1825500da05ac09240d381da026408f814d109a010412a806d01923d0c92988491d8a3abc06980e281db047c0208255010205647a180ec82b3047c020825501320534426806d034642441808159072e2cd40d64159813221348488301023e010412a80c902c60c5c040814d00da1fcc0b083591092034a0a6d1c30075047e04081b51de2047c0e38012823f06d47788bdf109e0c046078c170132213406481630032212412a812500da496204cc099023e05347788da31471053604c884f010221340648159034a00644248255024a5a64750814c834b06940dac0bf0dc9069604c8c1682b302640ac411f8132047c0acc4b90025047e08f8099109e020442680c910920494b4c92c9029b601460a8c1316e62fd443f873f271505264218ce2823f026404080c91b463f9412a80bf172203b642480cc813302647e38629098a16ec54a884d019249bc42188490eee09544278125034603b48f2933f0cde3d34352801522724ce41358dd507de07ac1df95bf0f0a3a32076c099098a020454a85bb24de0ca442788431f8e007c426808308a203b42e78d3702fe047a076c083010a213c54a8777108616ec42680c91f2605d40c180ed023f19a458597f904f21c2c19583be81db4ce49a788312749026604080c901324a6c079808503061a82069c08101920494426816301a616540b040d3ad3e05345cb40998132020442680c901a60364b1b93130b7616e4076805f0cae19940ac865d04aa2124701808704f20efc20884552f4e58ac08f883308ea20e208fc0c9024a21340b18757034651844418a6513162e7c1818cff067903b606996372d9a019491b80d32c6e213c06c8081019203b408f87330eae210c42482552516052405b82ca8293234441b835701020324092884d02c62e7c62e8b8104024a54a4f411f907236b41cc8d3d251503b604080410eb658ac12a928b016e33b45cf40d381024a6a04cc081013202bc0588922813305244279869308e05fc2e7408181920b3404c808101a61e1407681a50e9a270438384c7098a28cc0da8209077e047cb9d87ed302e16e208fc0ed013202040698785034a0b343a68707146603244e084c5036a08241df88431066213c08f81dc8413607c22896e483bb61a405785cf310a4a2a0dacebf2d7e36c411041a581a621340d240ed81a6213407681a580da1b92076c0d30f0a0204166874d13821c1c2638aef054e0fd41f980ed0b71034e42680d3109e0c040d281a31086212412a81ad824a51840b541a5813206940648ca2834b069471e80c9010206943a88099157d06960718849109a034c42181ad04a903de424884329dd034e06480810132034c3d6839921d5034e4278301109a0b346778081013203240b1836d01a61ccc6148b8118ca2e7cb408c5281a703240408099107234f41cc4081859a2134421825501a603dc04080e281ef1e14036874d28a90206426884301a644e46778dd502a6049407b860104aa068c7468629034a10e404041a59086034c89c8cef1baa054c09280c92a16298c69f81a5059a034c89c8cef02a603244268fc70e9a0a24b7c821b2c4106960699139108633bc6ea82551de603240698153059a44e4677803b0412357442692df034a05fc8f285b8834b0b3404c80c9077e0e9c2db87312b3e552a07bc0d302a60494337867f0103034c6778c29059a034c67780c90b9e173401d96631f261d349df808128aa0fbc25140d390860954166884d01a65e9c4248393024a61dc0d19461109e0c0407b816b988e053633a93b11f9503de3c28d650e9a6032069c84304aa2124936822f188e034c071c84f0601034e421884904aa0324936822f024a213433a950b1a22298c03693b081334824a578843013221241668755109a032402380d319de00ec0fa8e39036a5fe415287b681a70b343aa88330192236c0698e191b9e213c8fd8a9d002a1314bb480e304220774a01941281c7579c6be40998eaa20cc42182cd01923b143aa884d02c6226c04c815319de04940d1884f01ee29944c580e3036a011ca9593bf054a07dc0d2830317262d246b4918481c7226c064809902a6049442682cd19de068c42780f714c634fc421825500da217c1e08c890c5229944ef898b06023b143aa81630b7216dc05a904b0216166433f80e3264605ac2538729029a15ca071c0850106547479384d303ee17240d280e32d2905ae3aa816b010e0ea20b5ccef02a61d5442680c91e4e1154108898700c6132a04cc84f113605ac4218255109a0c0403688b3071a07dc5288d0b01321d54415872b0f7a56c44248c74871b213412a830100da22cc04c884914ae262c0648ec502c604944eb81a50606553a0b5c301059a03240b18755109a0e3470c88b513a204941dd81f7199e3b1459b8fa3060635440b543bba6423f243fc8b2c871b210c42488da859b0b3405f8cf304a90cd61178cef2bed0b368e68cef182d0ad64b99112838f305c2cb88cd1c962e420dec4b311b906968a1833f2d9e2f820a6c5790ada1b22085cb1917c103264278849019103b60ac840e8193032437240dd988a310c61086db2c91032608580dd019203b41c6843326de360c56b81f7038e419c4268f4b291606940de82b501e25f1c26383f5077e611c0a4c149029a16e215ad461009651920d2c0ed071a042c0e380c901ba) (ReplayFast.packedGroup 6 0x95403680d30102305408f884f01323a0c0ac8125292636dc97b91c30c55056612a8099109e1644064816302a6585c31589a31721048600c80dc823f034c015845901022134064811f024a336c8be411f8132034c0a98f7e81a7034c04c8bf701a602645aa81211d51034e090884d0056047c06980c902c605640b5873709b24a14092841d2d5e35fc622416b824205aa0acc12102b205ae3cf8bfa82b3026408f801904aa0484426802b0dce01b406980811d0603240b1873709b2056442383010b3205ac0d28a0f0bbe52846c241a58e6e1b9c0368e83140634fc9d88a3515ee38cc6448b79061e12c431d891482d73114b1f93b1141d056606984d900561cdc090884d01023a0c3738459013203240b1812525d210746de96af14ca396cb1f4121823e006412a80d300561b9c22c809901022134064816302a6470c0928dd92dae107492e84d92d5e0bfa08fc0d300561b9c0408099109a068c08f80dd024230a43d18c02829307c4131411f909a068c069802b0192058c06e81532d5a049206ec099290d034e0408c5d01320204612802b0dce213406480d302a6470c0928cd92d91034e0408099184a4a44621402b905600ac63a815301323ee4069882b00564aa463a40d3813230a4415802b18ea054c59f402b81321abc0648163083a11640a48a6514c625fc69f80d301ba00ac08f83031d0e0d6467d86290f99047e426806d01322e7c5918fe0805711640648163083a052453280d3109a01b40408047204600ac0d1948b023d00ae064884d01a601b4040804720460264591815908b203240b1841d0292299472d808101a60374426806d16465b2c04c802b029b4a44612402b9cb6020459180c9109a5b2c43c8099029a177cb52802a82b32cdc5fd414d9cb61cfc4f696ca81bb213403680bf0132305c5918f8281a711640648163083a05245318d3f14ca396c05f808101322134069814d01ba213c6068a8f182a304c60594a710ba217c9118f012dc218ec1ed830f1259037642684590192058c20e814901a6299472d80990102524422c80c902c610740a48a631a7e32340a680d314ca03745918b9f023f396c4c580c902c6107404c8081109a52ec67c8b21291d037622c80c902c610740a48a63109a34fc646814d01a6299472d80810132047c0158c6501ba2cdc6148e7b18b9047e04c8fe0805702040648099109a047c015902313ee03742f1877916be39ec5ae414d90f20204426882b0f4e5a6c59182572762038a0a4c8790102032404c884d29d2220cb5e969b1646012a069ca631a7e02fc0648163083a21e40408099109a217442f814307b6034c4279493181a2a3c60a8c0b294e5b8431c85092446008441640d394c634fc42f83db10ba050c1e08629191a28745328e5b0192058c20e81490e6620cc0698838829321e40408099109a0e8cb4f8b9b173a2e4c53f86db0d1a5b845c7852d09b21fdca798d6281a702041ca80d31f8e522c1449243023f03443bb40d38132308c6298b5b119a30fa04cc081109a03240b1809901a6047c00c884904aa0494036814d029205645f3969b29da10743998dc319da213c5524159829205640a6884d0132047c00c825500da212409280d3010203240b181a517d205ac3998ced068a4964071416b81a6213408f8849024a02040b5960f0192058c0a481a517d20d8462d87c50f8e554c00c8099154e09540ac814d00da518c28289891352298c840936d05c25af4187866f0b9e173406c8341035a281c52c885d0c5219520d6c6f50de608b4233914d233e06f20d2c0d3109a047c4248125010205acb07814902b2053404c801904aa01b4064946302c61efc100873917d6571428283611312298c1a08f8d2c9d05ae0a48159029a213404c811f003209540368849024a034c040946302d606945f582df16dd06960b5811f003209540ac814d109a026403680810192212409280d328c6058c20e925b2d56370c44196e114f618a45328a630a5a16dc3e689271a7e2874257885f247e1df437c814303562b220b5c11f003209540a48159029a213404c806d0102032442481252aa660946e14149829205660a6884d0132047c00c825500da02fc04080c910920494069946302c6213ca498c0d151e30546098b7318225e7439c8e6722fa303c507913906322e420a6c11f0032095405f80d3013202040ac816b18262dcc6088739029905ae0ac811f0032095442481251142226c04c883302921ccc0a68be682b3047c00c8255017e21240928081109a072c0a49492829b047c00c82551092049445080bf01a6020442680c902c6053460a8c1316e62f7c7508ea32272283c1e28b90829b047c00c825510920494450889b109a026403680d30102518c0648163074620dc1ab814917d62fa45b796d71d4608045078a17169e280c50e895f00861bd4515877d0476071415882e51ff233520a4c11f0132020406481fe823f047c0a488431ba90526372809918a62134040809928c6052406992cf00da141450781a30192058c96794632e92317208fc84304aa02fc60b8099109a068c06980810192058c08f8d3d22722e7c3998c5d170219e4629411f909253bc04c884901da038a069c099109a047c020814d01a642441808159072e2cd4a7780ec82b3026408f8041029a034c4269091060209543f9884901db)) (q (ReplayFast.packedGroup 6 0x584456971b17f501e65c688ad172d005e01580fb02a6004c42980bf002e226c0698dd517be33bc59191c3016e2fa45f38b6f17ba20dc5c686d306ae0e240b18e7d061632a4b8c898d2fa2284c32c933109a6113a00bc079002e004c05f91c3182d005e00980bf00f22f7c0648b91182e33bc00b40c980f2004c05f8c1700f2004c05f8b7317be2d4c1bc802b01f60f240a98125082e2a3c19a8b230386025c6098c1102c60c04b08925b04024eec4c587c914a626ac53287912ba22b4203cc02b01f6004c0a9812500f233bc59188cd238620cc41b873306ae03dc70f81631cfa032408589891316280c69f89ab14ca39446ad866f001e0c040db98310cfe1a1488086d316ea2f845498bf716aa38cc1e48ad0821700ac07d81630616477c7e7905d2c7903de03c88cd106e0d5c0098cef016e470c0a98125005603ec5c6810b2ac24c7407b90aa8217004c03c8cef016e23345c78b23238620dc1ab806d01ee03e6aa08b9280f3047c21c8121002600ac07d8153024a042c9658e971cfa058c76280f9210201e45cf410b823e10e4090802b02a60564b84916b02c639f41ab803b01f3004c0158c9110a6054c09280fb17c22a4c5c98b55021601e455d80f919890486a5d803b1851047e21c845f023e0484180816518510486300845f02d60484614416b8c0200ac0a9801310a660fc61480f710a1059691788391dae131c3258fc7224600ac344884b09110486009885302a600acb3193bf00c63bb4090885082b3004c05b8b9e81ef03dc009885302a6049401580fb0076047cb3193bf00c63bb409098532e96058c3a6904d06165f441a388311fa10486b3193bf03d62b8c1c48d9b21d64d6cbec84fb09ba09c40df86c9043262aa08fc02b01f6054c846812481ef00ac07d801302a604946778ced164623348e180b70e6620dc0648163109662d46b88301319244945a48b9b2ce62e646488b6914fe2e3c5c685cd2776105c337888525d601dc535863911ea48d456840c999da1ccc8e18b2319de00ac07d801302a6049419b830b084e4204be88d3f0c52196422784d329fe00ac07d830b10a625749f790e516de1b4c1008d531d69026619b983f1a42049400c802b01f60c2c21390811a7e0cdcbe8862921ca4a6400c82550056257407d405b908a016c04c80c901ee2cd41cb8b8081ef032407b8041170103de0648153108e0c046ea8bed188e09543178255170203dc01580fb0826095419b94f51fca5f1c5cf8a75209903de01580fb10c6297447a92d516c1032601580fb108e0c040a98337003222d49548d3304aa20dc0ff875d06ae288c5bc409980b6054c4238301005603ec6108b75185200647a1961704aa2f845c9941b30822d5202dc153013219bc422811f11720324100802b01f60c2c2e785cd1066371c06c84d30e660cfc07b898d0346016a08fc845013219bc100822b02a60cdc01580fb0192173c2e680d909a603dc0d1948b0e3a285c4c7967c81ef0804115802b01f60c2c45a92a91b8e518c9dc84d68193012c8604099908a026441e82548133054c04c8c2101922d62076cb9700062622064c153005603ec19b97d10c52032475983c9188e26249548d3f06a503260a98bfb00860d9c6b08c45066e2f9407681a3255207fa04cc201005603ec5a180c906ce2a5c04c873f01ed032611583370192047c09081ff169d04863b0929317d9047e9548b60819300ac07d884706023acc456898927622d84954806c813308044238301005603ec1b38a97013203dc02180c917d63b645ce97c7000641344c497e281ef00ac07d830b17ba3b64be38b8f209a000c84e40c981920cdcbe882010456211c180802b01f603b40d187c12552225c45b871912de2a1c5f390ef12b2255c5018967038a1672076c15310a6211c19b97d116160804115802b01f60c2ca5c8a1712be263c11d833f19520b6c06c84110b9e4a6c82686a3003e5f1c112827d1db20b643f08bec819300ac07d830b055e1f0c21186a31c8a0a5a04cc30b031a037c2128111067e262c4884081808643ba015c09901ee2d0c0158b1d01ee020494880f701da047c12a802b0192058c1818081109a04845af8b510db61cfc4fe88471e2e0592090c5e301ef00ac07b80c902c603b41818099010221346108c43188a2de436d8bfb2e1e2d6208fc0f7024100ae015811f04aa00645f683971a29047e07b80ed00560264040884d02c20e5cb158f43166a20e46238c290e664cb207bc0ed0102004c05b88d12a2e213c040801301da02dc69e8733019202644268163060203dc6128b7d0b32047ca31806d2c4a313a08fc08101ee004c07680b71f2e34f207bc3010102004c07680b701ee34f43998153013221340648163023e16645ba96a50cf23f54611411f8102004c07680b71a7a1ccc0a981250192058c1818099109a047ca318947142658fc751948e823f020400980ed016e34f404c955081ef004c05f8099048503b6076809901ee44e485540f78056026488d40ed81da026407b8b45215503de0158be501325ca2076c02b17da210c42480f7109a2e7c77e811f03d203b48488300823f0e4c41c80c90102026412a804b109a21243998af281bb06ec14d402b80561164069809901ba0064238825481bb00ac06e80d382a6004c4508124805706d40698fd301a6305c426802b0dce) (q (ReplayFast.packedGroup 6 0x3ec202dd47700f1006600b80192a7601e401985f916c1006601580790d56016c0928163060219d400b80fb2f8e5f448268e130a920364af984cb2c56006412a90d3113e4c1a00cc02b01f6109c00b8019107e34540d183572b42222a02dc5c1002e44bcbe381632fa20bf402d945880f3336c00b882b00f2170405b8c0f188602fc63a805b225e058a05fc017017e54ec62340bf805603ec0b184271bd62e5c019801716b25f1cbe8835d209a16d406c88fb067a58ac4c4898d0006284c12a883f2d9502de66d80bf016e304a05fc01719b602dc60b8b231e864ee466d8b53005603ec0098b91000625641e7830502a6049400b88d1060200cc22c8c1716463d0c5998c1116e6166cb36804306e6157c4bd823913fe058c4b581fb216a21d415a40b78026054c092801711a200ac07d8837106644acbe883572f8e058c74b865905fa131482684272b82036419e898900062e7a03cc03300f2532400b407980f203e40a98125005603ec009800313120c1400b912b106e058c1ab8397084e477cbd1407993e600ce0198bf5017e2c9a019c033002e01e489788b902c6300c6ba805b17fd01e600b812500f22d146014079802e230c01580fb171e01e45fd8017106e0e5c593889f033101e600b802b01f6004c895913911a2058c74b8b8f106e2d442138003072e26245b88eb517fe33bc6014033802e00ac07d879f17f6054c009912b11a244e40928163106e2d4474b8b8f084e0d5c0019224802f00cc00b80f68067300c00bc0790ea234cc01580fb0066005c6908005024a006412a80bf005603ec01980ed016e2e445ef80031352437c5a940b780f25c2400b8d21024a00ac00c82550482041a03cc02b0032095401980ed002e02dc0928d2100f2034c0b18e971d8a041c07e80cd25ad041e01980ed002e00ac07d804b1f46048472840d3802e4a9a05bcd330eba01e603c80d2806703b43539253006502664238300806700cc076809900f205340768033013201e40838163016e0584085c79f00b5041e04c80b7116a35c205bc10704aa005c019809900f2012c05b802b024a3484085919102b229945318a6b1cb623d44fa8d9b0e661d5c4f49490823f006435340b7823e02da0b0c0171efd042e00b804b1a42042a08fc83f023d048e00c9476823f005c08f88451a41047e4228123023e00cc41b8d71072a01e44258164823f095401980171136211446d815902c2047c03c416191362114091c125005603ec076884b06020584091972882c3095407683010c5e00ac07d8a631a7e25744d090e4821704940158e7d307e042a0acc125005600cc00b8357072a0e2403c8e7d0096042e980810a823304643168616806700cc083c019013103de5b085f901d900ce08380ed00662f8407b8c2880670584019838902b24e9c41b85cd111e53420acc159002e11bc019c1610e9a05646ea802b04aa005c0b58125034a00cc4088629035a212cafa41ad8e9a16dc4259726806700ac07d8a511a1600cc76f41a5824a00ac07683010c5e19d4310416b908e05843aa815902c905866cd8d1302b205844238165b07e005c015963882c3005cb73415984aa005c7538d21045d041e07685e3169e2d8407bc01902c222b412a40ed802e311c07680d300f200ac07d801717ca03b400c825501a6056409284171a42041c07b8b7906f21d440b08deb172e0e640018a6302ca22243378def0b9a62242e741658ea2006412a802b01f60f243de95dd02ca25fc51d831d19d2310405a81c126425df4668821d077905963a8802b01f6105c00c8255017e303c1e4899714ae0ec465f92c104b61dbc3c28629188a112c2db4161803208bc12a41599d4e01e2083c0f7002e041cb338c20820f005c076810700f2311a083d10f020d047e00b804108f503b608f801701da395c12a40ed802e0e3c076802b017e303c083875d1a660494690824081db03b408f41218006298a076c1070032095400b8c21005603ec1c7839501da45fa08fce85020f005c62340f7802e2d62069c0170193333c3cf8b428133005c6844079816e01e43ab802b01f64aa4419889b1072005c0028389013102de00b91cc80f3006412a80bf002e01e460796b717e901e600b97790032005c05b8079277200ac07d8255019220dc45a812501a603dc4d48a630fd627d44258301023e37840838a9b16f22f945ac848727760f2420b95d10cde2b442e68527224a2a72083c125005603ec091810717b903de09293b9005603ec12a8017140634fc07b95eb082e12043698d0317ca38cc2c7867b00ed03de69f8125002e4ee401580fb04aa03dc3b4884b19e20c04078811f024218bc4ae90fd21c9048601580fb0da614143c881251a7e44045018d030602265400b8b7917ca565c50883c9009218a431d89690b6e1fdc2578e030dee154467e889702220ed208fcbe718822dec5ad9803299503de01580fb002e0d1403694630a0a2f9c5bd8b5b2a1a3142069c0c9106e22d400b80998132058a064c0b70b82005c1c4816300b6026205bc0172f9601e400b802b01f602dcc4c8836816f0e6401580fb003209540b080792772005cc5a84af016e2ab42218337003209540158c91002e03ec930863311e221149c240b798862de43198c4080f3006412a85c1002e00ac44d8d212e2e20dc02d816307122114036946300f2) (ReplayFast.packedGroup 6 0x18d407b466b95fe2e022b8c5710a3d03e619d8203051603e2334c6db0566509a332c6db0f82341213fc75905e65cec40c827f03ce22ba13fc2d104fd195e21f92130e4200543de80f123625e5c2ea465587160bdc59496b30929194e5c78e010311194635180f12ac9193e18b8377089e000c5b2464d8b2644d48c0464b860a33aa316c21d258d18ae3a98217183d0d6e1ad98b680030c1c00045918ea616420c5c44310e503860c580e08c03180435446278c0219a2312c60110a11886300866a8c3f1804c23401d8c020072292c6010a49148e30085228a3f180428f412d8c0204b2180d02b0601146e28d83008c23194c180411d823a0c02093c1270601145628a83008bc71a7c18045df8d1e0c022ebc68b0601172634483008b8f194418045af8c9a0c022d6c64b0601167634d83008a231444180459b90820c022cbc84b060100060008ae08673283419c4595848637221afc35f167916461c885ae81cb4764072458f803e3afa2c6d1eb15f915e6783858e8ae718bca6a436386c66102236c39108d9038634080e08acb01842eb455f9dda1632296cabd0349142e4528a428a0b5cd40d244fd8486204227dca890f75137635193ce89af4ed40d144b9881e2b62259c7592ed1128e4538e0889132294c2e4487804e2b2223dd8ab2acd07be45d81ee88eb22fcc194471870a5252237c3872f61033e39980ce88c31f64990445f96ee068a22dcd6719b90d66422835888ab5d5c0ac4451a79a058a227d57f1939112eb468c9c8887596463a4439a72606fa211d2030349103e7ab8c74878b2ae40ac43bd9ebe077214cca91038505de0bb829887773cec0ee40d58c4e0c02062c0c5171a0df45a44005800a03521dac005122d0ea600290ae874300143d5439f800a18921cec0052fcd0e6e0028808855700141554399800a1c921cbc0050c3d0e5600285ac87270014588438f800a15921c6c0051d810e2600290e086db00143d04361800a49a21acc00519590d4e002976c812700140494347800a1bfa1a2c0052f310cd6002976a86530014b9742ff800a538a17ec0052c0d0b86002893a85bf001432742cd800a5062165c0051b490ae6002956a856b001445142b1800a3212152c00529b90a6e00294a2852f0014a2f427d800a3fc2138c0052c39095e002915684ab00149b84243800a4d02120c0052b6d08be002947a844b0014a1f421b800a4af2104c00523dd07fe002907e8013001400441fb800a0e7a0f8c005074107760028b828397001462441c7800a2aba0e1c00517dd06fe0028c66837b00141cd41bb800a0e720dbc005177906d600288d4835b001446c41a5800a31ca0d1c005180906660028c2a832f001460c4189800a2e820b5c00516c50596002876482c7001462f4161800a1d7a0acc00518a9054e002876682a300143b1414d940616dc2579364824b011c129412380fa0a24a4285ba8243080c7808ec30ac21f3a08fc5a10b260c0c76681c912ce25cc9408195032e2b02085d36b2999041e0028c7317b2315cbad8b8481fb35ac22c80fd17b2315c5c28a3b174503f669f8847060232445398bcd02a22e5a04ac095105d03ee0028c4918e62f5c9c48b6281f3271c8178ca90b42237c8a040f791563f6a07ac005272a2ef4bc78bee81db00143f840d3800a537a066c005158d02fe03688b2816f00146398c6718aa369493040a7800a31cc6338cbb18a9025e55c80958e6a00ba03cc0052c8d016e0028c6c808312bc939403b86fa2d9a019d7e50a721f8400a402b8d260e2c17b843f1c1a484c29c96b280331f648dd4017814e142428087028027001446b80e4801f428c3c14005800a003c5b04005802e00140079139190200ca007c017168a0016002800f0032337c0094019801e415c002c0190009003e00280171c7a003cae48032803338f400b400f802e006412a948302c6001441e8125005603ec213800f1a2a0d5c74b8e3d0082378c41f81a310820c0401d8b81188e3f0c33a888b18a6298c36a9039173d00660078017000a38f401580fb003221148fa8b351bc60d5c5c08c5300972e7c55a8c648033003c4298017000a38f401d802b024a5184a8180171c7a1d548da400f800a005c015874d0f5a003c44d88cf1172049402d8005002e1eb4007889b118a095445c81250032058c467802b031100660258033005603ec56e8a6300062e4c2ef8b96801f3f5c002c033002e00ac07d8019108e21040928255001e3d0c03c80951646001204ac00f002e233c419801700322104423800f00f2025c7a18255024a00cc01580fb012a192c002c005113e27ca04ac019012e21042dc85b7012a4774425913324dd01e604b8017119e31e4419953b18f60bf4be8400f8032212c00c8847024a025c00780b7017e01e205bc097002e18449818d3c80f30064423800f10820954092802b01f62e5ca30804b0572298caff400f8032210412a8847024a00ac07d889f001e57fc5cf82b914c5003e00c8847024a210412a889f0d56025c015866f0096003c02dd3ed1c39006603c80192d7200ca00cc01900f2053400c80790d5620ac05b8c7500b603340858162819b005cbf58d6d01e902de00c8079060200cc01580fb016e058c066825521a6177c5c940cd8032048c03c40b780f2047c00b801910f201e4355802b01f6095444f805b119e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b40cf80af076e065c00d858702363f1c350456d8036033446986ca890716bc2e3806487db3bdc00a43818b4a024a1a4c3970331056e2c7954b054e31fc0f6401b819a032c3c2801b01da234cc55843b05de0d2475588770b1209bc0ad834c86931aec43884928037033446980cb03460d24041843b02d6006c0198750803703341a480ed0b92024c1c0801b0c490e062e482e70c490d2606698ab01d9006e00d80e280d3234c034401b8f0a032c066801b07ea1624469811b044609bcc5586c684df0bbc16a881c84470fd49b7815b88fe120a08dc2e102d502be3a591a280370334065878507da0ca421988d302d6006c24981a1033e02bc30f83bf04de09cc2ed40af8866234c2478493033e0684057811b29c21624032826b05b20d2435f81a30bce173c0cc411b810e4b141688355077e02c600e80b0815f234c37880150ada0e0200dc0cd01961e141f68329015e10cc17b82f505de15d400d81ed04f21c1c82883bf102a088c9c88355315646fa00dc57503420bbc057843302d6177400a811b077e056c06e801b0d121c1a2eec587272262ac170c2e1033115d605782f705de0bd421988d300ca16242ba85db077e187c0bf984c8bb703747a980928aeb07b413c90510e160efc11184c3166102be21988d3070a0f9c6a28da90922123c19781eb03c6067c1778279077e038c00e80ae8477010c1b3823a895710b444b43f1832e0ede0d185f302d50e5e2ee816a84bf12ac87941d5932e29941d983b1022204343b7825f0fee222c3418896835317242e740cb812603343c2857500b606a4065874b20a21abca7581e300fa4eaa065c1a900b6032c2ba80cd0f0a07541ca839703d6078c99c8fc705110e5e6d7825507de0fc47a941d5837e06a43c280cd036e15d4065805b06ba06940e181a303aa32741e48daf036e104c0b181dd15860bf439f8201131232cc4ca938283ab058c0e181a3036e36bc0ee8ac30e7e08044248163036e06fc63a82cd075232ca0d4c1bf0f0a03340db85750196016c1ae81a50f1a1e3c0e186e7038e06241658ec5060606a463a80991176212464e84070826000c4c48397256a0704828816305fa3ac40ee82030eb209fc0ea855300ca25340978834872f32740e3897b13260ecc1d8810d0ee609845628967072d06a60db83030f1e1b9c0e38785083a1eec450878115ca0a3c0e081a9131641440b189ad195204e40ea894b15890d760e1883d0cb638944218c750b6e4454263840502aa44c425990e319a206240ee81630e664bc2065c05b0aea033433087850aea032c06681b702d6397c0b181bf05c206642dd8a95016a330458f81891a4e0c0c1ae8c750e161c1425981c10e66077418f8ce51d450b862f381a2819715d426380cd11a61e141db80cb18ea0bac9db847505c2005438087e110310bae46982f505de4ce40328df503421b2a170c8d3276e11d417080150bb6124c44c86bf2ba9032e26382eb02c6234c0d181b7037e21e41d480cb098a077439f82011d46285c509898f14ce1c1c34486e300ca0ab437085b529f2062461c8303195210440dd848e8dc3234c370819f02d60d9c95c8c9d04d61bc400a88010e3b594c36346e383421974370c4930d961044708468991a60bd440a93392dba3d4a262c8d30eb20bdc206804731420b5412940cb90f2131c469870101960bdc20684b331420b5c78640cb8e02070443c8163098e131446981b7037e077439f82011d46285c4af80cb1032628416b8493091e0684c0681ba81970b6c17a823500ca0d5c0658c3885d7131c26288d30e9641448d1819f05d6197499c84b3301a0bd40dd849685d7468c0cf808311a61b2c36882eb311a201c17b93af2faa1cb21dbc1bf019a15d4263808f034a1e343c781b7038e1e141e083f5273632741ca81890006298c38e868910461b6c37086e30ed61dcc3b88163142a1d341db8c751332323c4d888550c311c76263808f034a4e6c0c483f5193a000c53181bf013216b463a85b915de41440b189a50cde12142c3904b1bce0352344c4c707ea0e5446981a3036e1e143448c750e9a058c38e86931bea06643f097c90e491c763a681a302d61c742e687518bce06623a6c74b13991c766d087df13cd1a26263808f034a4e6c0c483f5193a000c5318989072a0f040db81c70d1219bc33f81991c5e1c72392c40d03b91c760c481b71f9e1c661ae816a8d13109c3c6878f0d1e2b7442a86888aeb06dc066878506520e2402d883d0cb638944218c750b3632741ca84270e063aac1fd816b0b1206241ae848b03323cdc2db84850aea62ac6d087dd26511c0e2cd883d18ea389432d85b71086196c46385b9016a1c0c386c56522611c0e64e83c1036e06247628ec70d16192c265897b0b32129c64a8cb50331049617b81248dff1d6475646e586ce05aa0a4c2bb02911abe26287048d530c14353c84919390ac61c28f65277a34020c7c1c30312071c4418d5b0d4e1ef43e3818f0fee0ac44f046a789461a964f7888287db23241f6469f8daa09840e4820312651a6e1b9816a8d131f143b786891af60edc1d8810d11fd1a3e44592fb14c6167c4ca83b3139e0ec2345c189036e3b1459c418f832a063c59242b183120ac40ff91bb03b91a263e287c70eda185c088810d16491a064d986810a12184a340c9b3138e363c1888a148cf3) (ReplayFast.packedGroup 6 0x6943c780ed002e0fc40bdc5b915c63f1c2e6932326ea13b200bc11d034a058c0e18337037e071c33786933156172463a820907523bfc5328a631cb634fc4d9815b032e0e7c2c9863520ee0d846c78613088a005ca2881b1058a0b44a5c87330d79056e2e4869131561a5434985b90b6e3f1c6d096190432189426681e31c4d05161b7816a823b06fc41e88c710ee31d41d4811d028a065c1a488c7037e21dc41e8c75075204740a5cae327aa1b2a0a2c8c701da034c7e392e4823b20f463a81c31086327420b81630cde222c531811d01da03be34880ee823b231c2cd8843193a21dc1cf8305031244c4201858902f104263c280cd0196006c05680390652042408e81890b0e20f463a83a9118e21dc1e081bf02b21e2c3c481630db6070c0e388430b36327420b8305094a1a3a08ec8c710ee20f44219131303a04740a8841a823b161c1c3834d0e3a161c123844c82131e140568329019a231c43b80cb107a00e400d8109002a1fd408e91310802162440e881705f209341238d1703020d3208ec1590072058c3c280cd00360ca4056883d03461cdc63a83a9037e1b6c0c4811d108603bc64e859b2352066208ec0cd065220f463a8785015a231c0df81590f161e2443b801b038604744218ec6823b0f041f98144821300e406580cd06521e1405688c710ee056400d81bf02120cd408e814b0426231c89883870b122c0c1a6414b8f0a231c41e8c7510ee0f043c587890386210c0a2c16b031232741828417032e071c16e897f03aa166a08ec8c702b2058c0e181dd02a2106c1f99131193a18cc0c44109819a0ca401c80ad00361e1408d80ef918e21dc2db8da101a744540aa88c70ba21c3458f403d8332476c72e87748073006c0ad8329064a1d2c3c280cd01960e0401c80851cbe129c57184ea8073056c1948325007207840f3874b29d6017c3c280cd0196006c1c08083010a02b4bbe87d91cbe379c01e80ef3156034a077c785019a032c00d80ad02b60ca43a58325070200e402f94eb03ce0784bbe87d9038606940a5808301ba021472f8de7007a31d40ee818903fe07040bd8c9d0c4a105c67480d512f604244c993f4807b0214357803d023a03bc05980d50742189417f834e81df0c040778624823b177c0bf81450812189201cc3250f0a0334065801b02b60ca43a58381010603740a580ad09861f6472f811d1c3201940be819d1c8e00e208ec785019a032c00d815b06521d2c1928381010a052c04180dd09861f6472f8de7015a05f4723817b0c4a177c06a811d26560c020bdc197088e0efc1cb817f02f617540cc417d810a379c393817d088e0ba41df417d8c4a177c06a811d25b205f41aa40398d5e00e2261c74b07020214571856c87035fb48dd92fd002a161c8d5881a864b056cb7f832885d305ec1aa414b82b60ca43c2905102b60ca406580ad003603343c2814b05ab2b8c2c7414b9cbe0a9c3a582d5010a379c17484c3094e15b40328c7f0e5e1f640a590f5241e18942ef80d485d30a9c72f82d505461d2c04297c3099200f4a8d8f4505fe0c941a742d58e965fb48dd977d25fa552c27293ac8547386482882a715de4eaa0adc0ad003603343c288c710ee0e040cb870d02b50a8600a97ed2129056e06687850702065c2cd80cb003602b44638877010e210c10681990b3220f463a81c3193a105c1e082a10e96438c0ad8e5e8543062418281bf038e05641c487890f1625b40ea420d95c60054bf6858f043e4fcc2ec4087810e161c3ed881d102e0a8c3a982f8815b0334056865b012502b606680ad0b0e006c065878506520a84106869101d90a8604387db0e965dc440d8d3905f10836106801b041206941948c75015a021c04281c3019603340df81c70f0a058c15080930b5a4ce407685cd08f6134cb9d87330c4a5abc721866d083e396c4ec818885430214a73420d819a02b42c380870036032c3c28099117620f46fa87df065261b440e88170e961d6432380630bba0a848cd93c709de14942bd40ad8c52006c06580cd0f0a16bc35c86b7015a16b432d865926720ca429181a3041a0ba416a861d1be90b560cc866f0c02082416a42e98e9650ec82842d598ea06fc0b183a930763bfc40b8a650e665932106c1a50cde070c0df869331561a5463a820905d2163c40e882102c60ea416882d50e661b6c77f8a6514c6396c69f87172582134c0c48fbd0ba260bc06b40ad819a16bc35b86b90cde18a400d81c3019606fc0e38785032e034c2e4869331561a542c98c7516061984764865f05020ba440e88210f7a5fb416882d502c61b6c1a680ad02b21e2431040ad8eb208340f880ad0b8d19863c28b0318ea006c06581bf06520694104858f02c60ea477f836114c65144168941c8c43210c64e84170d024be22f5cf3115411776031805f0c41176e0718c9c8b5f16bc04945c7a26217aa106d82f041a07c22d7c0cb019a1e1432d865d26720ca407685cd15c615dc2c7c74b195d15de2768da1278e16ec0f5926e8aeb112434b456d9cbe552cbbe43b79176226200dc0cb019a1e1400d83b7032e15b432d83290aea03b4057c65d0cb234042e785cd15c62c7c05790fa8aeb03341db81970ada4ce400d88d30f0a161c53885770b9a03b22b6c0cd0ada068446983b7032e006c2ba83fd100515d6066801b11a61b1c3c280cd0652)) (q (ReplayFast.packedGroup 6 0x5200fc6ab14f1005e41f883d002e0e3415a845f0cb6007c3d28e2500fe06fc1ae81b70546047203fc29900fe005c15a838d10861e947128ec70782196c4528ba5088603ac04385e5185e445405a8155063a12cc4bd8c952af603bc0bd4087802e0ad41c688430f4a389487184052229007e00b82b5071a210c32d845f113601fc043946301a6070c0c48159015a31d464e81630e6e26fc1d4830503ba007c71287030b3642640a58198803f196c03f81891086327418281590e6e005c44d8d670b3642640cc91150b6e053c8ee86d10d9605e4023801f1016203cc5596d10165052e077814a81a7034c00b976708bd034e00b845f010e5d7403f82b5071a210c32d88a5174a110c6358bdb01d60f0c1068e251d8e179461785b70996129c069420d98b2196c3c29115016a16dc18e84af2ce22602043c07f002e0ad41c688430cb6117c44d827b038606240ac80ad18ea32741c489bf060a105c0ee841b1c4a1c0c043859b041a46ec0cc87bd0fa5106e3a984039ace196c88a85b7029e477436884a70ff61ca213dc299002e0ad41c6827b11363894043865b08be22942f28c2f041a05e213dc299002e0e343c2807f056a210c22f88a5174a31646358bdb0daa26fc5c3827b02f2100a1f8c305079a04e418e43af860e30f21b8c1112ae90dbe26d8503126d0d364df81a285db0bb46f84335860a259c50a89651ea220b210dc1c912ce239c4b9891b250206548bb421385662f8a0abc9790f8a1dea085c0751f1d005e00b80cc807f031401f810b1d2e39f45758a6514c629ac4bf898b1abe265447a95cf0bf620bc4a885f70dda2e3c5fe8bab04560dc41e193f51d3a0c747cf8f09123a0b8a01fc0c50cea2a6c6f58be518822f345cb803f01ca0f0c4178a41147e292c4ca8d0b11ea0ecc74e84650226183c4ad89051f0d042e5f28bcd0d9a0396620874117f500fe1f88be4802f20f40ab865b007e231c076911515c6005c99187a50b1e03bc36540178cb603b42db815715c6445401f8843118e20fc03f85d92646011c072801f094e49bc36886cb0386068c63a80170312056464e81bf0712034c02f866f137e38940f981dd0436202c407825281cb01fc32d80ed0b6e12bc01f815715c6445442188c7107e17649918047003e129c93786d10d9611ec069805f0b0e19bc71281f305421e14405880f01661bb40858a41147e280c6858a6123223162059c21304a500fe1b79115016a196c2db815715c601fc99183af1f8e102407286c9107e19bcc558691108600fc276961910ce016c0628335069a2e940598bf2869b03142e143358e663ab4335403f843e00fc0f88351069a172c19a43af82ae0dbc88a8ae32646210c32d85b708121b24337805b06a601fc63880c5075d0dbe03f9115108653f464e81c318ea06240cc83050786105c0c480b502d60dbc18e897b1a1646842cd40b381d602ca0abc83d02ae03b40bcc8c70cb601fc88a856508361e9443b815515de05e43f790e3089b161cbee441b8cb616dc46385d9094e3cda0abc05b107e196c20d80ed0b6e01fc88a80b5008e06f40be88431d2e39f414c840930264c8c99e86c90ba219bcc5586912fba1134a788a3f1a16055c0598ca6889b1ccc33590592e5502ce0598bda82af53a4a8582330cde055a20dc353222a02d403f8b9f02fa210c5ea82991d2e02ce1e18cb680ff20f403f80b30719100e452950687e3313420b8bcc85932fb4b2b8c7080ff033403f9131059201fc8988663222a16dc43580e4849336ac37d412d904e186203fc3f1107a03340768843049204b403f8e89222a100c0688ae30b6e011420486c90cde31c41d7cbd51d020eba204c5430abd100e39983531a0e19aa124c0ed053204b406691151d1216dc124835310863cdc25384cb0a86604c99f866f1776582c43642498b6e44540688e891f8e4efc3d8980d098e07ac12a832d0abe0924c09803911210fc632d80cc825b016c059c0cd118e1c34744407f80fe0332030c0611bf616f426080d7150202ccaaf812c80ff0fc403f840306fa2fb2201c3f116c11006b9f8bec87e3196c1ab88c7059244c4197887701a2359a164c8c70ac901fe41e83f1033203d40e1816b008e0de40ee96751d96210c0e180f500fe05ac1bc81dd01a20d5c164832d2cd2076c1f9cb0500c9086e0fb821b0e6e4e2a164c1c301ea01fc0b5837903ba0d5c89884050b6e13045828a81041e0d4412781810592114a03fc35706620cbc153807e87e3170407643ed8752459c0b143ad9c42323463b421d843a188a1d0d52501590e7e33b88dc872f02147354381838e22dc1c987e9137642dc38f873f09c10d2641383ad0c2909763b480ad038e1dec12e877c866b5b8cadc43258e1647641994301907627c217cc3e7077e187c07142e9834211dc71f42dda70e01f2168c995206218e42d0860b105a239413083b8858b18d4bcf426989820bdc3a985451035093642681be848f168408994f6843310b43e582051e1507fe7838c871c65075680697f31f761a720d8c003261d067637986fb0db20a44243417f909a32720bec17d26361c640c440bd838e225c1c980bd0fed05f698d81b682130fa41f593be819721245ec40ad802e016a01fd7712dc600fa01cc07d2cc660bc13493be803754dc1f64017819603340df8785003602b401c8109023a) (ReplayFast.packedGroup 6 0x24c04f81150dda002a09fc28103a205c499c90b3074104c64b789e30fee4a0431d8191026217fc2cc867f0c2904b6ae8888d13de107c665400b8e1e16944178e99148218bc501800323d60c640058b6d109a2dfa04ec8d324c662aa005ce990c7620bc5208a0323d618e469f8faf105a26dc41a897712aa1fdc3ff8c8d147e32546858a4711e626cc6b581cf1972002c9278823140a61946ce88dd013a1a0c8b18e4c822b004404f87e508462e14ac48505105e0924412974f0daa1b6436b8a4106ea434409f811517e2213408341158022108c4178a3f1a1629044ca8b8508b204b408a413f802212dc603412d80220f2c3384115802204fc55988350fee25a44cf88df07ca0274ad183b911060af4132409f8fca024c2d28185013e1bb43c887930e1e20bc5208a3f1496357c5018d3f1ad626cc0018d0b11ea3c7401288350ffe1fdc4bb893f125604b41ec828f1d0e57445848411083e18bc46e85510d0639342ae820b16d64a040cd8ab103e2045400d861b0b322dd2105c1cf1caa0c6c46088270c3504b63c98791105e290469f8f1d105a26dc41a897712aa28fc64a8d0b148e23cc6b58a0316de002c1af8234813f00440c287e5012616945598423170a56245f8882f020e290451f8a490746280c6b589b31a1627ecae8820b025a0a5404f8195028219d42a2420b80aa14d429b852f0dee487c41186d90dae457430c892f013a2392096c0110f16413a04fc011105e28fc68595d1149623d452089b31ad6280c559820b052a0f5c8f38e5506361bdc04f81330272209c183812d08ca185424e841f0d062cea14ac0112ba22acc3cb87f713de616c446420b80222acc0a08300830b1f9438780930b4a1164376882f041629045238a3f140635ac4798d0b192a009414a806d000606142be82358f2620bc5208d3f1e3a1e4441a897705ca20b44db89550ffe1e1c51f8c951a16291c4798d6b1406073c00582351d9a61940fc885b11ba259c34189d4852b00444178a41140635ac012958900222efc4178a411ad63674766813f052a28fc6858c9530ca0d7c5c28a4711e6116438784c30f1231a4518884d2bf1082e19b84590fca1c3c04985a5105e29045238a3f140634fc6b588f31a1600942b68f1d00da1e4c3c88003106a20b44aa8977136e15f4005c1cf249e0b9411a820b0016000436c8f5b097a1bda2bec84d16d915b60088abc8863004421844c3802235ac50185a50f2e20d441686d512ee444c60391a500860ebc4ce84c312d505060a0814306450c0618086488acb161c01ac1a10069157e2cb806c8ab3109c0b68bf88a8b0b0c2fb86fc8a6321345ce45259e06038a291c1430dea457c14888fc8a430bbc00a450387121aa44b544ef80062f52275c01118dd136e0ee82a98fb222f415443b58022069437c8c870769133618e8d8910c912ee64e847f909a02b222fc6430975031e1f08645018e436a1ffc3df03a2432a15fc7cb057d0ff64268bce87f700440db8c75034a071c1668aed03850c9647c897b149906161af8c3716d505de5f08b09175d023e00888e2806b0fac22f401780222f9c62b806d191900462298017006a0fec06680110f4a4d8476481eb064900d600b80cd0022024c01a808f08a500d606680110126196c01a87ae8023061402d80cd02ee00420c2c0cd002244640bbc18501250046049883f02ee06240ac8389019a196c4218c9d060a00d40ee81cf107e02b40b583730b72073405a80108743279437c4177aaaa00d404980cd22320d9432d88430fca03b42dc8177016a16dc74b84af07422d1c2fe8b70874320fc3a181cf063e26045038fe90dee1b541d04177802e196c46581771ace21bc0d08ccd0da262ac407892882ef196c00b85b70b720ff446588771d560ffc04588030fde11fc0bb869127963682264c2850925130e0e786d5140635ac01386f716260c7c25b83cd1a6a416a253cfff1721129606d893088871f142838d7328d61dea206c1c5046907363a281a28233167c2d088e111d624b40e6811886f720d40218977222500d601a80ec830b14c400b4035802e114c17b883d06f61e943ac91f3006a005c46487a51e7a404201ac01711921d6441f87a5081a00d40c244038e6a29045018e611496110c34f878916550dee0668403002e114c46480930cb644541fe85b7094a0dec6668802894b57a479b4477aa8e2e720c2c01705ee23240c298a123e60b5c2c48d1b15aa3aaa233c19f087a1252201c0cd08a61d4c00b88c90126196c20193a10b123aaa22fc4350925114e88c805a88871b4c1818a41148e292c5018d6b132a26cc50e89c72062284c34f936702561684a5688e111d628940e6811907660f34496441ba03a386a202d87500350e7e45b8967121d0e365e78bc71c1e2f121bdc017165262aa1b2ce4107750d765dd8c6518ba491c5c042b58cfe2fda151c4b303b90a36470891f11ba03a42be427ba05e1b7c4e341cd8ce60e7a048ce7f0de900a66498090804f1b543c581cd0de900960148025004e487c53f420d859a220a026c37b009905e64528d0b192a05e4b538d5b2ba21224b32833b116e080c38a87130e2221d419c4179914a342c64a95d117f1005e00b8092829714241c9411d8a420352077c145038503ae34185590c25034e2e485cc8167119c1468464810f0d94758407f8bbe))) (q (q (ReplayFast.packedGroup 6 0x47e2b6811d913a0172005c00b2aa9041e1828d1e804b0044098400b819a041c0058093004a0d4c049800b020e00943a0811d0ca602643ec8845109222ec03680191d2e159c52b8bc512fe1ccc9528ce9016a1bac2dc85bb12da4ce42cc82f310324774aee8bf6804b1aac0128652823b1bb408e8107001620bc5208d3f013221140368f03109258ba08ec6ed0d56041c0058653012600962d2882f1482280c6b58003004a0c64422884917a5041e008800b0ca631bc422974f020e5dec3a9811d030a047a098ca3f11f2032a08fc011023e2114634882f148228fc5258a031ad623d437986f51cc207240658011045631bc559809911f2259c4b982a9180e2fc425b83c3105a0fc4940411f8022312c0c28011023e032a000c9670bf6000208fc011105e292c47a8a411ad628fc6378785024e2fc44228c690f165dec1158ab301320c1447c83c32062166408f8c2d177e085c44a41278fb222f4863411d80222114ba7809910922f6408e859911f228fc105411d80221f6461697e50466349caa296e4820f004400588452e9e194c0499589020e141207ec84900222acc4228c692e9e14143c4878b105a26dc41d891b106a25dc21186532b122e1427f8a4114061bdc52388f3147e026404985a501fa2f64889830511f20dd4818940d20b5041e0088b8509fe291c4798a3f14822114634878b0f12108c559884917b2041c4c283cd0985045ec5585cc80a707dc052927c801700440298c5918ee002c3f28c090e8201564178a410006038c5ed4053aaaa01540058053022e033202bc753042e015cbf6862b05da005208bc0e30d561f94648859700da217c52b8a5114ba357c68588f5105e1d045e28bdd0902300495294071cf24fdc6ad87c702022b3205fc5ad0d92051c06a85970ade5cda02bc12701e2178c223982b030d014e3f2800b00aa02fc11580e300222fc45598bd92bc60c141e1815f1cf243b46ad81171d3a134423282b715f225bc171805300ae45ec81e845c817f004402a800b0fca02fc62b8b7b17ce04746468a5714ba25fc6af88f5105e038c0984149883a092a098cbe7179e57ac74e82311c290476008855f18ad02fe02a809300161f9408e80bf001601540b8811d8d561f9404985a5023a157c376882f1d3229045018d3f23d632fc7d7885f16de458464d411d80222fc43f280e3020d0456008852c80ab002c02a811518a62ae49f88753012616b4469811d2931045602a800b0fca033408a813106a620bc520800301c62f52098c0930b5a1d4c9f888d301da04762e48233052a42e40d486c71f26162408e41158022024c2d68c6f0ea64fc45df8115007e172414a90b90b9e44cc8ee813080ab002c3f2805500222dec62b86ed0526038c5e7405580aa024c00587e502e202fe2af80bf0e863d7a05fc5a5105e3a645208a031a7e47ac7d7885f017e0f841de88fd105a073c2fb89b71dcd02fe783916116f10156049800b0fca16b405f88d300aa04fe2e485cd0b9e1b1c36584e70b1206842658131963e16fa05fc00b01c6535a02ac0930d561694376882f1482280c69f8d6b004a00fc7d7855f10ba217c64d9161217d00fe00885e080175554005902900221f941ac8c6b156e31dc04985a50d5630243a0882f06322902005c0cd007e20bc1a986ab017e00fc41787410ada002c11587e501261694076829517ba01b460083d9191a015452b892712fe04fa02acc8d14a2342cae883d914ae25fc6528a5d11ea26bc52c8a210daa04b449e896f02624a0402a8501033633243bf81010f8e1f1495291c705c605248b740bf807e15b400587e5019a20bc3a0873306a6004417b88d3046a03b41198295017e294442f8567078210d4249819f2fda468c00a8f0f229609ac3dc40bf852a300436a93f117560c0c54582351a16330c64a896b06be619405f8a571a7e25fc8408411084e2f145a88f1501ca182433383df03a2364a072c6d511a60bdc664877f0f7a096c787914b07ea06e205fcc951a163ebc124403f8ada002c3f280930b4a29046af8d3f000603941578177017e5fc4426803e855f2f545f683d9109a54e20bbc6ab1a7e024c2d28177052a01b465f8a8717ba2fac3a08318852b1d4c85c87d1201a47e474d93d7315638b20bbc0111a7e05dc3a08a8b17ba08541ec97f109ad05de3558d6b1a7e280c04985a5004a0c640bb97f117d601b465f4177842a17940bb421597ba2c245d540e58ada1f940058215273a08545208d3f0ea60bdc14a80e503aa3c0a14ac2f70ea608545208d3f1ad6280c04985a5004a0754781962f063241f20eac78503aa01b210aca411a7e3ebc51f8c951a160854399874106a6092678e93f105ee234c11a885d10be18e41e08a8b0ace2eac3ff87f706be619446e85510d0610d444084930f7a27bc0d093191e56300210ac6ab148234fc7d78f1d147e000c6b58a03012616940128319042a555c5ea42159a160bdc469823510ba217c31c83c10ffe03b411982150cde1a0c34285cf11ba375c1578014842b0bdc3a98e4d110a1ef420893191d3606e4b688215024908d63a9878500da1f4498c420b905e06163a08c0682e30044a80411580220bdc3a988d32632208460387bd2fda1d04c59882f19ee2f62005d5550fca002c207801118ee2e1c27f8a411406043c6358293013f21345ed400b8fca) (ReplayFast.packedGroup 6 0x18bc4249572804b004401595010022009401580010ca6212422588450e6a024c454806d188a37ac1e7804b095e2b9c5058a071a3a2964443831c809716dc2dd8629016a1332012c0110002211436987350ca60264015800b012616944178a41148e292c5018d6b142623d46d9804b189631a40128e61104e027c5f880cb07ae0654334831b08d2073c0e4811f05c5032e00880990e6a20bc3698845004a29045018c691cc2292c47a8a47142628744d98d6b01961cd41e18e150cd2072408c896702561e24416409f8022024c2d2802b000202643298735108a20bc520800b140636cc0258c4b1ad6357c4248bd9013e04bc31883cd07e2043448580b50b7616e42a48626813f004404985a50056000404c86530e6a21144178a410016280c6d9804b0da600942cc8c2d10922f6445e859f0b42209c6348c4b148e284c07e8403177e10fcaef85390d46195a025cd3f00da3c0c18c8c44800300ac005802f00220004015829b00161cd44178a41140634fc6d9804b013e31da025c01105361cd44178a3f1a16291c5098a411a7e280c369804b17462e5c5c682910946372c4ba404b80220a6c0258478827b17ec04ac01116c9012e0258735105e29046b58d3f1e3e0f845f28d430166073c0a0404b8e6a20bc5208d3f0da6280c1488a3f1a16291c5098d5f12ea012c5f2842113a5012e39a882f148234fc3698a03052228fc6858a47142625d4001867d09463bfc1058bea80030044015829b0096000404a813d205105c678d8205073505363c8863f1d3104f639a882f1482000c3698a031a7e0a440058db3147e342c5238a13136635ac01580930b4a456c6cf9275029a3c7c4ba882d106a016441d87f70cfa3c6448c8953137625a44e288851dfe099c0b38c830b8205c409e82b90b46081c76184a10bee138215cc59f0c5e143430b413d904e0dd409e905a82e3024c0158735105e002c5208a031b661b4c69f8291000628fc6858a471426053478f89751e3211640b880e3297d05c63178934829b1cd44178a410006169418c907d179904f60e7891320425ebc24f88de8053190433a859f0c2e1ad428685f700510256008802b172e000439a800b053620bc5208a031b6634fc0258095221219042b58b8a812b00445cb8ba50e6a1b4c14d882f1482280c69f8291147e342c5238a1312ea19f48a78e4d17162134b4f40018022012c015829b0016318c04a80930b4a002c0158b9b1a7e3ebc5518c431e0e3c7c09e8d6b105a000400180e317a104f6049800b00562e6c6418c43027a02565208094827b04f49b58aa31a7e35ac0018f071e3e3ebc5e8882d029a271c37486eb10ba4fec18f413d9546339c5208a3f1a7e000c7838f1f1f5e2f443ff8a29027a038a0a6caa306060ebc5db8499071610cc540413d9a1619d4481862f18762752025c17100570044005814d0ca63e2439a802b00960ae44178a41027a2124277404b8056002c0a686531f121cd445f813d00960bac3498d270b9a212406c84d309de26245078d851b0e07dc3de927711322eec208941685d700aca7e404b827a0534015800b1f121cd4422884917aa012c5c0413d89d600ae005814d0ca63e2439a8845005615b40368849192204f452082e5905e0abe4558298830f11242c3919a827b34fc001885f11562f0a015c011029a22ec42280930016194c7c48735013221e42b6806d027a0bdc0768693109200ac2e68ddf09a6061c5078d851b0e07dc3de83b713ce4d2c89985410b0e116cacc9400830f1b4c39a8a031a7e35ac0018e75205e271c6d9936526ce2f140e485a1095e38cc46f85b70fee18a41f08864827b211403688bb1f121cd409e8a0f030e1a4c2e684d31b0e1ef41db89e726965fe42c382eb02a2207a0c3c845055e21240c342af909217a45a68305079e27fc5a3413d9406000c6dd884916d9027e5d28bf30006027c1d640b38e6a20bc51f8d0b148e284c15f8a4122b61b4c5018d3f0522292c47a813d233e108474a854b016504f639a86d31b3e0afc4ba807507ba25dc09e8d42829b053402e42498b3e0cd20a6c2490e6a05342b6800b19ce29045018db3055e165a15ec38b30ea405c24742af85262134154cdff17890a463c9885f05221bd2149c73519ce28fc6858a471426290444e824b07a642ea125cd3f113a440439a86d31b3e456c57888ff236509260058f88813b3cac32e81a107d6027440642418b92034c22686c6829b15b408e814c822f2ca408b414d8ada01b404982410e6a3a644178629029a2902120c00b18b62e6c55180930ada16941208a412ebe20ba120c6ab2ebe0c6211ac2f7071608c4a00925503820224ba28ce084631734c5586c12845085e0a88184841721345e1418591a61f5c40b88190b0e14820bbcce7147e342c44e87b30fee04c61ee90ba823f259c4b9400baaaa04c40058845023d04c6008800b026205dc1128241055200440058177026221242258653041622a4622818516f1082e008817708f106e60088fee82ef04c4005889b0ada22ac0bb91190532066e3a987d90d320bdc40f91fb011905de005856d115604c432981771702378c02595cc82ef21240bb8beb178606145b741779092026434c81770642061e5ba8bc9184e06165268d0f1ed505de2cc85e516e230045e286d50649057e0fb9178828f07dc09241318016)) (q (ReplayFast.packedGroup 6 0x5ac674800b01cf07440e481190f86097202bc927108a02b437984af034a06243548025909232741e7804a801b000402d800d00020694165829b0312063c049800102b231d414d800d004a051c0d282cb0386072c0c481c70b4a128c02b82ab033236e487682c3110206dc64e87bd08fe323452b8a5914ba249c4bf89df144223d442681bf07121f144f788dd116e26d44b18921036207740e787450df20c6c8588827060e0c241d7877f19aa126c51b80e683631ccc6c04057838631d40e584a3035a0694165829b031217040d88c9d08fe323452b8a5d12fe262c47a81d50cea19ec0d1874503ba015c0db82cd0d160834181809b1e8e23b20eac1d502b5051e0d282cb0386072c0c481c70b4a058c39c824d14ca298c535897f1a7e23d47d78f071e3e217c0a3883b0dde25c448d831b06464a041848b16849b070c0e584a302c64a7c39b86d3034a0b2c0c485a5036209346468a57124e09c40df83a9197a469c6638cbb083e334c46e86f912c607440e4826284e306240e581c3036205fa126c1b10975009601280c8831f063c5314025801a00040d282cb053606241268a63004909360d2818f9a7e000c1cc824d1939009600081cb053600340d68025038631d40c48159034a06c464e884d015a06fc1c4928d191a55e40ee8a5d11ea075433a81a300ae07fc166818e83ab36e444081b70f7a46ea0d8c1a50006105c4d490dd02d5009600081a50596070c63a818902b2024c2d28163004a0e8c42680ad037e0ea405b8c8d219655e46638cbb14ae29440e48e5b1a160afc0c6c9c31dfd051e7d78f071e3e1ffa006c00d0191032e9f881b6804b06240d28c9d004a1e1c3df80ca801b000402d800102b200340a3815b839a07720a3c00102b2003405c8163039631d414d873302b6051c64e884d071206fc0c481a527e206dc18181a301c618bc781979d25ba4ec452b87c70f8a16842cf898914c6249c0b68393039213d437c4147800206240ac81a50006262494e8a5712fe33a452681c103ba4fc40db81472571056e0ac81a5039a056c0ee40b98e6e068a050c003131206c438892b880e76084594944880a701cc0c684f90d6900362e0829b000231d40e58159012602e40b181d5015a06fc1c4800d000206240ac81a5038e024c0508a5714a2249c4c58d0b021e48cc57381dd038207249f881b7060605b44b5849f00a619d4bce85a105861f141c940538ea617042d28c9700a60492050c0010a4a0692006c29b000231d40e5818902b206940e380930b4a32741a28305079e4a748658a570392249c4b6827115ce028424f93f1001a250c86981b683ab21340ea43df924e38cc37a86f3105a07242588967075e25b20eac0010126056405c816318ea06240d28c9d00062624138875327e200b40db81f72571056e17b875303a90046008815a87bb004431243d78022193a07dc01101f502de00880b6814f004405340138022004a1ccc01107310db6008836c879b0044b7e436180220d821e5c0112111062e008818a878700446cc43bd80225d8a1dcc01108a10ede0089730875b0044b9e432980220ca216fc01105bd0e86008940a87370044aa442a580220a9214dc011053509f6008827c84e300441384375802257e21afc0112bc508be008822e844b00441124209802208221acc01115650cde0088c68836b00440da41ad802206b219ac011177d069600881a4864300445f8430180222e8a176c01118350bae0088c60857300446254267802231da120c011180d082e0088c2c840f004420341958022102a0a0c01118ad04ce0088b84820300445ec40b980220a6c63a81cb0312069438780b9015a06fc1d4979d0196176a07eceff2716298c888950481971b4c1828003079e06c44ff8a0f14c6432c6cf8e35057e453c0e48ed28173004463a829b039616943b4884d004b00443698189034a071c64e830500060f3c5078a631b3e0afc8a788b700ea237448c8969004a02e442f83452196295c5288cfd12da264ca98813320b502e61e783050f26005c78f864114a2436c6c98993026623ba012c011034a062464e83cf038e002c00b885f068a432c52b80b903a2249c2c640178f262c6a005c3cf060a190406090da800300046298011001600046278b9918ae005c422806d004a2f9c4558c8d14ae357cb9c882e804b00040128e6c813f004462b8c4108aa3c0a012c0110016005c0008b9918ae024c4248bcf0006262455c86931a4e173406c80250fbe5f72012c3b70e421044a0b8bb4802f000473680110002315c04f951117ce00943558c59113a002c6278b99153e1704065969b28c63144036801714b2294452e8a211a1623d43bd84891dfe13442ad88b7121e142430683af12d5032e00880930b82000462b809f17ce00943558c59113a002c6278b990b4a032c4d48a4114c6339c244975d0b2e1ecc4f185ff109a00445f38c57153e2f3caf5830515a604049fb40cb8022000462b80cb1731027e008809f0002315c62c800b189e03f4b4d946318a201b4b9c811e825f0efc7c985ce823f22746738e4d1d322904302944681fb002c0008c4f2e7200440008c5718b22e646738a410197000c1fe409f804a00040058093293200ae2d688d3048100961e28001801600ac0178011004a31bc008802b004a08940008c4701321cd44178a411a7e) (q (ReplayFast.packedGroup 6 0x24c0058009038e06940ac818918ea070c165820900ae327405380b703321aac2d297f1015a06fc1c48c8d21960c6452b8a5914a207244d48a6312fe28844d784d102d64d7c071867f0b3246848ed82c30f8a052c0ab40b784662b8c17f801b002a47ec0f840a7800205640048209031206940e181c718ea0b2c02b8c9d109a00040b181a50596070c00586ab031205640e380930b4a02b40df83a9016e0ffc8658319198e029c0e489a9141e298c334818c8123077423f928c811b023449c4057860a000c20b89a914c622148b7888315ca134457c82b7039e07448b64009800231d4004889b054a032c02b809101d9028e00081a50312000c4c48c7d02d502460058001031205640d282330146327421a80e903ba073c0d18111036e0c0c42680ad037e0e240878a0b1a3a0c6c1e0816b0376010c24782db0121044621a8ae32fda00541779095043e0b642738a4f04e6035a074c093046610d43a993f1217203a408b85cf0cb219742658b1f0b7503a63a982f7315605fc6f440a3801608cc2e08001031205640d281c7060a000c1e789591312040c0ee81cf149a068c4c0897b140e264c91991a5037e04940db84271f9e4ae477083b1014607e40fe811111c223a448f896901d20994021828304790496571987505420054273907505de0d5490580d6820700040d2818900062624005875327e206dc7e792b901b207dc2e78125315662346fc96d080af000463a8009054a032c22c800b031205640d281c70126058c3698057015a06fc1d4813f03ba073c0878a011416342c5068cc3135e347471a8e431d4650a485b812b0d1a1dec67481f709a606dc12d8509193a06140cc867f0b32222c83c8af5075e059c4b2816b0c2a335442c809102060c8a0c2c4330b9a62ac1738223028d04fe000811b000231d402b83a9037e02b40ac81630da6002415280cb1136002c0c481a5038e024c09f8c9d02d601cc0db8303030a18a499c82810346063c50f8a5702561a343bd88650a020f843fb8961222232cc21784aa831f25fc78a83de825f0a7c1f4978d0d7604ba0c2c00b1ba610d400580931ba601cc17b8117315605fc36881a12fba16a20bfc5892b0d045e6e986cb0d8e06840cf8589002a0fd4032826b025d01ce08b843300e6138c8e24147a1ae0efa09fc001034a06240018a0f1c86134c71a81f714c6262418285c102b21b4c00581c70346199426a80e5036e109c09f8f01134a091c342828c81cb0bdc1c580470b9a5004c5586910876418415e81f280af00040ac81630da631d400482a5019606940058189012603940ee805703321664192817e80af226c0a38c9d013a05440c2819f0d2a10dc02b86ca828f07740ac81630da6069418283cf06b627fc0db878515c6085a072c0ed109a000400482a50346058c63a80cb113606240ac81a5038e327407281b702d604fe0018989257208143698a0f30b20c148ac8bcb11ba167c258896b201e25ec78a801681cb00040d281890006283c00582f702b2058c369823107162b8c26987d70e3607dca008235038214f450540cb800206240ac81a50b2e06fc06580e703ba073c072810e81cf0004005804b033206249f881b70bb60c0c0d28003084e2624655816a81cb282c68e8ce90bb5032e2cb80010016012c2ed8001033206240ac81a50006283c065404b8126012c01540cb87da068a004c00901d903063e888d305ee1d4c863881f0aca3caa02bc8d326720bd41f484c88013000463a800900b6024c2d280010312071c00586ab02b206940df831912b202b41ff838908b20034025805703ba073c08781a32196281c1f08a59161e05ac31c837a80af024c00582330002015c64e8435009616940c481c70d5605640d2831914c626241ff93f102d6068c0db8303210205b421680cb07c203048b440cb8ea6199c1ef8a1f01c9015e000818902b206941e7929d219629440e797e101960772025c8d3012616b409f400d8b4a06240e386ab034a06fc18c8a63141e4dfc0b14009800231d402d8009001600040c4859702b205fc3b481a5038e0f3c00690cb02c6073c14a81dc801b1b4c1828003079e4a745078a632196295c5288d9f057e07440e4892712da264c02b915f049100260058001031205640d281c700b6165c006829503ba05fc0e78003217a00244ac8a630c7622144418d5b002e1a1483888dc801b00040d281590b2e1e443c987690312058c369800d109a06240d281c7193a095c18290bd14ae29440e4896d13260922006c15902c606943c88793038e18ec00b817f0da6000c5078a631b3e0afc47f91b311b9002e0008189012600340058225108a0e241ce81590096211435481bf015a072c0d280990c5e071c4248119193a058c1e7886514ae2964528897f12da28844d7816b19d216840958f1501cd012e42283890396069404c862f02b2211435480ad034a212464e83cf10ca295c49386f3095e012a012c1890de612bc01281a480170004005805a80af0c1496e896711d644f2005c0010396069400680990c5e06240ac81c70126169442280ad07121aa464492dd14ae29645288a5d0b42167c51089af11ea002c02b811903860b2c8b48d93039e074410d4119839a136a005c099039606943178845015a062435492dd12fe21140568099037e058c09585a1039606940e38849193a) (ReplayFast.packedGroup 6 0x42f40e0806e817b618c080889d033e234c0428001021e560c673869514821b2c69f86290cba4ce443087b505ea0f046eb85770ba5015601580cd0d56000402a81a5038e062463a8163193a0c1400183cf1352298c0608209040e070c05e841721da574473c819715a62b949fb846305160ea405a81c102720b6c57c87f70f324eac156863904b62b2a060c09301da03344698001005606240d181a50006298c50783cf060a058c63a85c1018218a408887330eb2077408181bf015a0ea436d94290cca390c50d886509aa222c52b842b12da16841c041038cba1ed499c88d30fae29c42c386b7002a09b408140c1834a0f3c18281630b7216dc7e38dd3016a131c276851f063a03044c0897b12fe06fc05683a91442295c36d915111f1015602a856c82234ce417a865d0f6a1abc4108f3d0d6e1a82081c6dd0b9901563f2805500b9031e32e873319a1015644e80c70c52033400080551922350c399810f217a0704081410f97a21cec5e24055913a18a40008055079e42f46a181c10e66040e037809280131cec004405591a6116444e862900022f445e298630e76196432e933919ce350c3da82f5078201543eb82850966538424b84930b0e61d40dd405584fe0152063c0c701d9039e2f790ed0e760ad2063c02b00021b9c063820901ce29fc5d2830117362e2c05ccb8f171a1cec20b8ce701ee290451f8a4b1d2a18e469f8d0b11ea02e492040e7818e08240738c6304ce03a65ed8c0900061cec7db40e7818e082401580e706b20bac190810106be0904182873b105e290451f89951a160eb41b88de1278243b4307811304f622da073c0c701263244104802b019a00042dc80b501963a5c73e831d21b625ec68e8d0b13262bac3038603298620a45e88a85178613ec5d340cb8b6e131c7e385b902f61a440088da10a3e0302063c02b019a000446980c7174a0c045cd8b8b171e227439d882f147e342c2f885b90b6e3f1c6e98da1098e147c06091d500221732063c05d0ada0334049889d11a616e42db8dd3016a368400a82ef05520c1400183cf254a298c65b87850e6620643de82d7110247443378b1f0ba503063cc87d70f0609d4b0c402b81da033401580010e96172416a8093217206a470c85ad1f2603542cb97b480170bb45b98c150e7a002c67340bd834a000c53189a9079e0c140e382090386031c55484171cf213442328d5b0f960f5205cd239234e2c32015c02b0125023e04782ec814f2f0c5e8804d16d901565208a47147e000c5098d0b17a22db40b78bd280570334015805518ea038c0d281c30312071c2d68c9d060a105c4a28ad280ab00ac10480a718c6099c5d28c090e760152053c0e3014d02de39e873b16e1029e076802b041203342d680010b72172405a817b1d2e39f405380b70dfe02e45cd8b6908d62e2205cc27d19223a5c18e897b1ad632545208a55006217f45a340b78f6a053c40640a78b5a3f1c2e485b92c6e173a015c0cd005603b2051c2cf0fee18e442e40a1895228cc5a0409b879a0b7a048c16f168d009647f91a68033165c5e9400b948e28fc5098d0b02dd00260508baa800300040ac8189034a00244228389065200940e1800b10923274001898900320d340ee4019909232740e18019036e057c758400b800205640b180b9000200243538001034a009416581c300122114194838903121aa404c81590016024c0018989012206dc71480d91a4e06642cc8503201e192c52884af016a16fc3148864812300040d281890006283c0ac8009001621141c4832902c6009416581c3037e1aa404c80930346199403381990b321364281900f0c9620a483c868714a214cc258899b03a207241b880bc80cf22ec349919b0b9a15a4bee40258002002442281bf001622ec0ac8189034a00940b18849033632740ee815b1569009622c8001001221141948389037e0624354800b013221e40ac81c7034a1aac03381dd00ae00940d181b711621cdc5368a6f0d4e0f3c0018989141e1994a568897084a335c19d820312cd019e35481a513fe0f3c353402580020024422832902b206240d281a30e6e009452b929d0d4d00960008009108a05640c4832907121aa404989270049015e45d843f0caa1f7c03340098012000463a800b031205640d280910e1e015c44d820902b608ac9f8809b036e327418180c101d206fc1c480e7033205ac2cc848b128e21ec217842d1442179c66487490a0e225c50c405781220024399800118ea002c0c48159034a071c04980a303860b2c02b8c9d019602dc053819903ba073c071867f109a02b41c48c8d14ae2944493897f1a1626bc37c8e5516ae10a2065c1c7034a31d40e181b7059a0c0c065828f015a0e244b68c8d1d3e5b6c69f85c5162a0662053c001038e06940ac81890146070c1658057193a002cbf880b701c602b40cc8c8d0cfe294468588810f7a06c2051c00b00020564469815b0136327407480ec813700049f881b70146040c0cc4091801200040ac80b902c50026000805b0012082400081a50596070c63a800b0d5606240ac81c701261694053870f012206dc16683fb06061eec3c0828f03ba2b94493898b0ea6072404d80cb015a06fc1c486f3063227244d4849f0425032e0e381a508321eea048c001038e06940ac818918ea00240e182cb0412015c64e80910002))))) (q (q (q (ReplayFast.packedGroup 6 0x16a01ac8bf0d2608cc2e6944d002a1604b14400d885646ca001d1190003000400180c5038605140c44003800205f400193f10776003434d8188801b0004001817d27e20d92001c0010ca6003406680030ca600040be80570776439c34d400d818a03ba001c0ed00020334034818918ea03bc0c4800102fa0d5c469816b06e6077417b8467006a0624000817d02d60dcc0ee88d302c606940ac8073089e068c0018737141e00340df8e431c6a134c0fb80e4801b0034000817d06ae06240b5837303ba068c0b181590e6e1b4c0d28073089e000c5079859079e0c1402588d305ee119c0e387d70462134c3438d871b0a21ec0fb82351402264c4b582971f6a06bc475400d82c60564000818902d60dcc0ee809303461cdc0d2800d00020d5c0be8073089e000c507804700cd01a63f2800106ae033406288d302fa0d9417b846700d200d601a87590a9a11ea034c001019a03140be807106ee025444e8b5d06ca2d6c0398735089e0f5c1e78a0f16a201a423b957d24c101a6000835702fa0314023836500e60f5c507844f06ee2d745ad8735012a019e46982f708ce1f5c11884d324aa36140fb8235049e281c0448a590f061e1494e4035841e29f2004cd3f2212453c4ba40058bce0252000c0ed000a033400080090fb21d2c2308dcf2fca36d46bc4009800a033445d88490d26002401a95fd0126001434998ba806b024c0338004801303b404980cd0002001445e869300121734bee87df1ba619743da89e68057320c45e843f0a8e0332002c0ed0002001401580cd006a024c3a58e19217201a4041869515c6173c02381bd030205d49898709014201bc06e81e126724eac03283dd02aa051a037c74b20a201bc40640698e9642e46e797ed002a5b94b8091fb01420f7403487b50f5204a2034c74b2dea5bdc8fd872b2a52414440d81ed054e1b0c0a340358002001406680930013234c3a58dcf1c320024bf680150b1e5b9439582ef23f654a40dd83bc8013234c3a5819f0d2a1b2c2e7933900de0604b4840058056002400281a5031231d401a820903860b2c4268163038e06940df80ad07521b6c6468a5914a22884685868d02561decae88eff234e0aec2848605116e0ebc50d40559b82220201ac0ed01260004066802b0012234c002816318ea06240e381a5021221340df80ad07521b6c01a86290cba4ce408887b500d20bd439980bd0d7601545078e6e80ab0a0436d8d3f1ad62874432868d0ef60f8412d85010a120ab441683af03821c046c8831e806b042405788d31ba616dc00a8435098e0bbc01a8813028d00c636d8a41147e34fc50e8d0b10ba1dec3028efe800b03b402a82090056033400080050d2a02d46318267174a2fcc1ec8c090e7620bc6a18a410c5218d46b58c1d02f600c205ac093000a01541048009019a2b8c05a830117362e3caa7873b19ce28fc68591a70a6102d6066800515c6000402a80b915460bac5f49553176e0a3c18187811abe2b9405a8ce70382031c2dc40b9819a00145718055041203042b6409b81e2111c1a7400580aa082401580cd000200146318267174a2fcc1ec8c090e7620bc6a18a410c5218d46b58c1d019600c62dc80b50315001602a8009000a2e6c5c7873b0602339c5238a1317360824426969f173a4da4726400580aa082401580cd000202e40028aa305d62fa45ff8b7d07b200c43a38d431abe18a431a828f1826032caa940058172015410480090056033400080b701ce5334099809b148e28fc5098d0b041221341cd83371106104400240e7812602dc6738a3f1a1629046b58d3f1abe213454883d91c161224652862913b20a3c06595c481733e2402a8209005603342b68093000202e4060ca91018217f45458bab083a0f6410a8d5f0f9a1eec67386290e2249aa060c3d916a229dc5a5873b317a1f3205cc0cb0cb21974259405580ba0154076406980d21ed403281e70989015600480cd00aa024c057c695033e234c04586cb31165fd202ac56d0012024c06688d30002042402a80b90cba4ce408887b505ea1ccc6738a3f1a1602f435d86c529c21ef46658411091e06ecc0580ae817b125c2498433037502e64698dd31f8e16e400a84ed05de00d43f7405591a61d6417b81111ba63f1c2dc803509da1fba004c02b019a015400481a5038e062463a8163193a0c1400183cf131226a453180b90412070c73c841715ca1f2c23191a105161ecc0cc896f05c62b8c17e40b9801232740c48055019a000407681a50006262418280930d2a067c469816318ea2b8c04586cb036e19747ec82a2801302f4104800918c6099c0748ba4801302f4104805502ba00ac060800906b20c04175832106be0c14120873b105e290451f8d6b132a40bc6858e15020e0edc9e08de10356044c59d4009818202f4104802b00021b9c0048a7f01722e6a004c0c1017a082402a802b019a000437380031482298c673800915c6039c67c4009800626a41048e7d00122a8c5f48bb7051e25fc0a44009800629040048ce6818302f402a80cd02022e2c5428bc3021e560c6738d5f15c639f414740bd80ba015406680bd1716129c1808b9b033e234c0008b8f0e7617946738b93147e1a545718c9501161b2c5c4865d06d212cc5b440bd80aa033400080bd012615b444e80031482339c39980ed033e234c34a86cb0c52) (ReplayFast.packedGroup 6 0x40c4470406f80d2116451f8d0b148e284c4798a4114064dac5e88b6d179e01bc5d392751bc208047fb815d169a2a6411d8bc480d328fc6858a4114064dac2d685b7095e015c5238a1326d6165c90b406180ba0064017802526d620bc5208a031b66292c47a8a3f1a1634fc030807100520f2403480f680e34dac5208a031b6628fc6858a4714262f445b68bcf1786456c93a8ff702ed01860008019005e2b8c012936b105e2904b31838500de01c46278c5d13d2018462d407180024dac4178a3f1a1600345208a031b66291c4798293278237845bd8c5316b6225c469852912de01c4208987519961a443de947f05d21b3a038c00108b253940fb90ef00862ff2037c00108b228fc6858a471426598c5ea8bd116da05bc5e980619e56085a017c5ad0b7200bc2db402580020064b318067004a0bac133806111360824152839105ee016c236806e80c30504369873502020d6435585c1105e29045238a3f1426342c64a93c11b3e018419a830b15ba4ae40b689c704060e7a030c00102821cd44178a4714261b4c51f8d0b1b3e04049e08a4b11ea598c033822b2ca20f04030832106be06542688463050202a2030c00108da13aa012c0010032598c0338061004a226c10482a507220bdc02d806f88ae50041698d79315608a464c4067800207940ed933907e5016e00082f7072214645978d550b121964bfc8b01033e374ca7092c528010096baf802480532a1c5f4829317cd009602580610032016c012882f148228fc5258a031a7e265464a88f51b66019c6318bc118b20c2c369902f052231c40148e7d1be62fcc07c8203079225749198002805300044178a411a7e0bdc0144067905e29045018db3147e325468580610032016c01285c100ce001e00682931bc22ed4914830b084e4ae4003902f1795019ebf08bb680c3006402d802500c20824baf804b045620bc5208a3f140634fc4ca8db300ce318c62c86d305222fcc1e4895d0c5218ec31c85b7095e1bdc24383111e7206ac492406180020e1c5718b2928fa62ac00a865900c217342c184e3090a0b72033ca4b11ea28fc6858a411a7e019c1e4895d00d3490420b846308ca18ec31c92390ffe256a033c00100ce0a4c5f3846d18a5019e0008be908da317202dc00104562f545e88a8517b62f3c44e80b30e6a2f0c41782f708da290469f8029805216dc31493391d3232241fb8785050a543a014c0010e6a20bc5208a0305ee0e4436984af26ca1bdc3c2806d0382500484f81f72ad2260ca184025845600642d685b90b6e00a401780252ebe016a012c5ad0b6e226c01282a480b716b42db84af105e290451f8a031a16016c2cb8afa80b716b42db84af00af165c03694632be21bcca3f8c8e805f172457180d3293a03542cb8de70a22097a014c0190b5a16dc5ea8bdb113a015c5e188d3004b374c6d080d28033012c2e0829b003200bc014975526d629045238a3f1492357c5018d3f1366284c68589fb1b66019c02d8bd1174e2f6c5b68bcd179e37848ad8ea31fee3c6453992570c5e19d4578813b026a0092033d36b05365d545208a031b6628fc64a8a47142634fcafd806718c62f046268a5f170e12e4369830b029a44247fb8e6719521ffc2b08a2480cf4dac14d97551482280c6d98a3f192a342c5238a1300ce313c5bd83691769019e69f829b2202019c6218bb70afe0534884914f0616451433d8b2480cf34fc880800916f20da45d9402f85360bac080826702820ae419a83750e6a20bc5208a3f1a163254441914f0bf6001a014c22b053600a402b802f15721cd463183c918862d743569192805f0f2400c84591cfa0a6c41780f7148228fc5258e95140634fc68588f51b6649042318465247214dc3ff895b206900a600c8029292e00bc04b805b853620bc51f8d0b00b631646208bb5084e34b202dc29b105e29045018db3147e32546858a47142634fc03383d107a6016c6318bc1189a1b4c185814d120605c44e3882d106a259c516812080b70a6c1498c430cea15fa017d75f00020e4414d882f1482291c51f8a130b2e280c6d99463078a342c037402980960a6c5e88a85174e2f6c5e68bcf0da61cd4417814d1482291c51f8a491abe280c69f89b31426342c4fd82911b3e3c6457886411a863224587813b026a165c33a8025805227aa00cc019027a0ae200cc06926d60064afd83c900ce0064034936b0536016cafd401980d24dac14d97551482280c6d98a3f1a16291c5099497003257ec1e29029052600ba00cc01900024dac5018db31a7e0a6c1c2859700da518c644806f10be313c62c8c4118a20f4c1e88d9f0c7e009200ccbd117b62db40b7801880d30a6c115975f105e290469f806900ae49041e4806d00ce165a034c0012ebe0a6c4178a41140636cc51f8d0b148e284c69f838700d2254403383c1065e525c16e807100da518c037809e80e30004a3e84c1172a61d46ac4069853601a4a4b8001140636cc69f8387053651f4293859700da518c037885f189e316462883d307a2367c012406f800234fc501829b13d2316c6358c4505220022034c001070e2f3c4f4801880cf0a6c4178d431482291c51f862f0c76284c6858c43153631341258c4080b720bc5208d3f0abe490202bcbd1150a2f6c0598bce80970c5c00040038c7218ec3fb8a1512c25912000c0010006)) (q (ReplayFast.packedGroup 6 0x6406140bd800a211405e80c10536030e00080c3018a19649cd40c1800a02f4060886107820334062c0010fa2234c061933905ea29c4a6386b7271e048a060c00501721bb442285970ed218a431780c3189a0a6c4178a3f1a16325406040c3800202e43e882330b7216dc84f8783074e1cc49f9912500fa150c8c68274818300143878bb3016a2f3205ec019019902e63a982f7052a373c34e97f30b1502de5dd80b586161562053c82f148234fc04bc2432cb9023e1d08c88811b043431b83c7018500160029118810f20bc6a0953880d35c9427e4005800a15b2014c30b1eda0cf406f87e6800b03b400080690052001406688bb0d26024c2e6806f2cc657f43da8577277d01be45d81870a8d01a607680cd005200fe01c809280535d7c0148005108a01b401f83b917a22fa49fc882e80a33a6492083ca807f00a41728005108a01b4a318029007e29045238d3f14260134ac185ef11564902027c001179e2f0c5e988ab13d1013645d86931a4e173472792e50302138caf98575011900fe0028099012e0e74036882f1d3229043178d3f17ca1ff45e640298126001401480cd01da00ce000966303de22f43498d2710060fdc17a8475088200cc99f80f32b3228f2014c005004700041c888bd019a598c076804700ce016c34982f12b6a0cb2004c04b179e0a441f14005800a15b2003c75900a100160028c71000a317405a800580ba3e24002804f1cfa01bc1048007004600fc04783c900520024673808714a2269c8c0924112ba2a3c5d68c152b4a48e431d830b14c60b447bd4029800200fc1e486e70ed2155c014804d16d62dcc185918102f2294201fc00117862ea45ef830b0b2611ac7bd8b6f0aae2faa011c001000a013c73e806f0412001c034808f004600246738733010e2944920895d0f0a18a435797810511008e00086e70aae0284673803f148e2a0c5458a7b11e6008a047c069009e2e9c047948d021e142a047c001009e2e9c5428069000a39f40378209000e155c0538b6d01422f1451f846b10ae2b3c6858825104e0c3418783390f96574456f4069800200140278e7d0412001c5e18ba9061611ac5b7855721aa29946af978719cd013e0378005000e013c5e880692b1e00045f48d0d16fa02848e080f7184a18a457180ca80a3341c000404f8002013c03780050412001c68680b900a2002405b8ce68013105c5208a3f1496002469f8d0b11ea49044ae8de1234e00349e092390a6e4f82028c06f000a0824542948d17a6029c5b68a4700621cf4509878f0f1a50a40bb4029882e0f245208a4b001234fc47a9181248225745478028809f0004003876900de001410486e7019e339c5208a3f1a7e342c6f080b92ba2122443e8a270552023c920804f00a21e5205cc005152102d60028209000e1b9c1648bd515562fb4768803e8167105491a40879a163254b5391a721aa1c44a468087177101be0498007019a01bc076408f882e00fa034cbd117d2592c62183c90d5a1ac4975400580d213ac034808f00d2001c05980390416001412040b3800201a4003807b026602cc133810105d60a6c15c8675016a0cd41b48e6315b902d603480b3000e01c40dc40b380d213ac0348101000e023c00082eb00f604cc1338061066a491c2cb833680d3017403480ec81530004c06870b03d20592052c00111a60e142948f650f6a340426386592b5a16f42a7807d0a1e1c2cc3a832b0922123c0cf852080c300041c2806080d301a4bac800100d2001c03d80a1816e2ffc3a38b7c80d301a40494089800201ec2e483850a521acc95692b71c3607ac24193911a024b64041c51501a901a600082a9000e0334b3193bf00c6340401c8001113a339c51f806902ca614c1ae40699a1601a4a3840398002598c9df80631a020fdc0f588d30f6a0bd49e382ad2ad253e401c8cc1315633442da8dd32d664dda038c00100f60e147b28d010f6a018c26395ad1c361abc1ee8517172a1c8cc3a94e480df172401785ad1f8e16e42e6839709d901a675c800080c33d9468086110561015e18988de807f339c07b8a41147e292c0048d3f1a1623d492091a7005348e400fc5371619002620b8e94800f0024003803e8013002444e80072a1100260039499000e33e4003950900521cd44178a41140636cc149915b147e342c3698d3f0522291c5098009003d00a60039582804b109c1858d0b192a2b748a28d5b0049001e0038092804b05b4487401f8abe1cd44178a4114061b4c69f8291147e3a6442f936507a6326c25a87f70b5617aa003c0070ad900664698018800f047400340198002598c571801930ea10ec3488dd32ace200c32c81df296500660008529070a598ca72986f00c65fe4401826f3155001e012936b105e29045238a3f140623cc5098c951b6601840038c632af62f045ed8c59170e12e422c830b0da608047fb8ca902e20cfc73389c7084a158425080a5153222dc20688e4800f0184012936b105e29045018db3147e32546858a471426265469f80190b8201a473e8aeb003e01c40038029176e53fc1e486071dc1007e9b585c10b5a16dc257805717a22db45e78bc3174e2d3493a885701be007a034c061004a4dac4178a41140636cc51f8c951a1600642e0806900de00340038b7d176e15fc279830b191e4ae47e78683228a042c0fc80db11ba) (ReplayFast.packedGroup 6 0xfbc00040e987ce0002073c1eb0001037e0ef800081af078c00040d583d20002067c391000102f61c3800081470e945ef408b825a028a017c5890d9100ae0718004804728fc6858a47142600141d18c0916e22ffc0b78c00800b001401184010126001401180f512120d5c06780cc804700040178023000a3d8c01581ef294900ae0028023005e3d8c01594a48047024c045800506d6008c017408b81da0004017800506ae10fc94495df0ca2362a017c005011600bc200408b805e001404594a481532dcc1bf8b52811702f400080a927d2022c11980ec815302a405ec02f06d60012054c0a9017a01e2054c001017a02a40f4808b000a0d5c594923b01a902f600080a91c624e6c1fc802f012902a60178b6122160004017947d011619640b0804708de2c1204ac4c72ff202a2045d39d005f025404580d68013000400480bd024601b406f87bd2f3a00bc072d47d0001037e00097fb04d251f206ec7db0b0a206a060c0010422094204ac00501820d5c04a8ee31211030604a800506ae033402b80ec810b3cac0604057800200649f88405010a1f6c27486910b1e392402b4095800a022c04a80f481af03d400240958116001404a890881ab62ac2e74095812a024a069cb5b06fa2f9a04ac08b012a00141ab80cf80d603b201dc03b17e5031e5ae837d17d101ae0008ae32cc6019c196819505e65004107806a812b022c04a8909000902560458005018e0c841be8094818f031c0458005292e0df45b38b4d0ae62d62063c00101163434002859700da525c21c837d16ba2d9c5a687bf2ac101fe2eb807e817300049cd85192a1e115c16b96b281173cbc002808b01723d8a062cb8706fe2d9a045c0cd000a0d5c05c805b1e0a3d0202dc00105ee234cb31806700b6500422b8d79033e022ca3e40bf91a616b40698dd31b4216da05cc037019902d68419400814f1674775409796f20dfc5ac408f80025124238406986fe17ec5bc405d80020e44c0340378032024a002c0050482001421840358fee23fc352402f8c222c12004c0010e961d3a002c005001200361a3800080130034036803500120d4c12180a6801300d400486ed006e00bc4559444806f00d400482af006d01463ec834a806f1bb401a800d00da20bc74c8a410c52280c69f885f1d760144920803717cd0146006803500da1bb44178a411a7e217c75d8a031d3218a401b8bce80130024049402f806a0034417802f14810026000800500125dec3a987d9024657740764035806a024a027c0010d3207bc3ec86932fca484c26e801501e613a4a088730806b03b4027835300120264006806d000a00d411297251d31013e07680050012006c01980cc804b1bb42db84af15ce555200dc0012ff6049a004c00d00da006c1a982a5105e290469f8097001a01b400d82a506a63a64027981900360a94006804f06a620bc5208d3f147e023c501845900123bbc00086ab054a31c468580050b8217240128bbb070a01440a9862d00af3794000838506a234a42ea843d20e9014600093d90822272c034404f80ba006c006806d054a0d4c74c85a5105e29045019801010e319402b8c528037006c049402f80da280c69f885f1d7600bc1e48bdd17ce2f7c36a8e0e805f2f3c36a838c803700341ee80ed0b4a006c104800d0b8202d4376882f1482033401781fb00a2013a05ac01b000a1d4c06690b90b5a17242db80bf0b12132a028c01b04120034036882f148234fc42f8e99248201445f94069a7ca27e200dc0930036017600683dc803703b400d889b05360064016c5c90b5a16e465081a8803700040168a571abe20bc39986ed05ee011c00d80cd04b216b42dc402d8b82169422c800d00da322442f83c100361bb44178a4114060024016805d00a30f44006806d105e29045019801147e32546858143000a1c3c0288057176a48a40128f190f8a1f1c31f93d080af20bc5208a030daa148c35580cc80a302d45dc402d80021bb4a5881c12a4a48ccaaa400980da6004644885f02862f4c5e786d522be002200dc001000a5fec2c888d301990036422801b001a165c1b68353105e290469f806909fa18a431a8c17002716e400985b6800718ec31c87f700ae000a006c0ed003621142cb802d01721bb4c31800d17e619e460e400d8b2e006c422820901721bb44178a411a7e00b4c318051149623d451f8d0b0ed20014387800d12ba5112006c00d0c6a0f2c42d9473082e43b42318563056e042a05cc02d000a0a542f6402d800a006c42282090b2e1da438780b91cfa00b4376882f148228fc5258d3f132a342c64a88f50532031455b8bdb18b22e1c5e0924107921e4c024830b1eda25a41d882b303f20992062d6a715d6356cae8866f0216173c16082b701b20d041e18462805b000442287d10ea60a546e7802d1d3657740d68df100fa091411f83308173001406680b780021f44119966315c63cac15084e7024609d436e800e803703b44228005017203140a980b700020e14316952f1a52006c06b87e32bb9031600280b9186a211405bc35306da20bc51f8c951a161da4002870f18e202dc5ea40b9817203b2060c001070a3d943e888d30a520874b068a712ada09dc032807d0a2e1e0a05ec0010ea616c205cc093000202e4795879d01a24eac06640b9800a211405c86ed017a295c6af882f0536))) (q (q (ReplayFast.packedGroup 6 0x40a011c0230191009e002811518ea06fc1d492f6804703943cd8063019e0bdc594808f0faa144c3c191d3016900760df83a90dca32ca009c093019a02fc076400b82d6001408a800702b21ce410c8201084e0d9c75a8e651312262c3e48a031a7e29947fb8f072212453c5924007838e0016002800d00161bb4003400b800a00340058353000d002e005800d0009002e0498069000b024c00397590016001c002803b0141002ebaf8007800a21242b6811d0026008c1ab800b000e059c7b180271211001e00580230026007420080131212001c07a401d86ae049c00280e9022203c47b18125203a58dc0bc400b80460d5c0098005009600ac00581671ec624240c2801c8017012c011835700260014005890901ea03540a4812101a20252005c02300961694009800502223d8c219800a8097008c009800500763d8c48480a50199008e009800d0045009e00280e9021604940ae81270a76360a00ec05d01d2042c219812502ba055c0328d832a6e035c17d963704f212341df81730039008e011802729f900c60ae81270835009e0118c71105e008c0c28a3f1a163174aff866f030a20bc5238a130b9a134c7218c6480170614002845901d20444085812502de0424005806502be4efc9d180d702ea06d48e74023804e169401181852bc20014071882f148234fc4ed86350b262a34a2192510bea2d745af87bf0061009e0768185004620bc51f8d0b00260014013804b007607ec03280cd00db053c9df406580c6039c090404b983a028cad2403b81aa1d640bf85530f6a034409c4027830a008c4178005004e304c60e8a8f17be524c60a80e3026200c2013c023004e004a018ca3f1a16291c5098489160e00c2013c00501c60334571814f01961ed49df865901ce04e48ec817c8047004c4178005022211640c280270bfa008a013ca3f1a16291c509800507462d9c5ae809116bd00960e2896712d5004e2b68005109204740498027009600ac0c2806d004a00ec00283a3002611640458f631d32021c314863b0c5e18e455581470502311c11985b7029e10d40a9840900ca604c0ba80152dea0002009c04b00560614036802512123a64314862f0026311a045c0e9024a042c0ab84331b06026c69283bf000202c2025c02529fa08ac015818500da009401d80050116025c07a94f11d32021c52086290c7618e4501804b18a5025e07480cf02c20394078807d0982139c256853f02e9022e01d802b030a01b40128005017a04ac09492cd0136104400a84e9046662b463887bd2f3a332c6208c45028a298a013d4fd004b024c0768027030a01b4012809712123a640158639105e290469f885f02860f045019801147e342c314803b0b6e12bc57d808b026a0a640e083db0df61fdc0968c508117053c119800515c60a846578015008a139c83a9377088a048ca608eda804f06140368025012e242474c802b0c5e20bc5208d3f10be050c5019801147e342c04f8b79188a2f9462680270115025e01d8069819a011c79780418ea642e40a7812300ce084474d8df903b2094cc559339100a201c36340258126061406680ed0076010403680191ec620bc74c8a410c52280c012952480830014074875302c203940a582f7029a03740b8843511a6043c4c3403b81a600ec00283a3030a01b4a318041054a314ca52808719165d540a18a41148e28fc5018d3f143a284c6858db305221bcc8af81470fee133c63895c72bfe01a42958cc918c90106020809280d3056c0968c5a808300ac0c2946300da00ec0348909041201040634069823a03b40c2946300da00ec0348c59018a0102034c02b030a518c036803b00d200647b1804118a251fc08f4069830a518c036803b030e0d5c7b1809700d23c0c5ae80ab16bd002e00283a3015230740058c12830f0a6c02083c482db005c46e415baba225d204ec09d015e085a01dc09301da00ec069c849000900ee002803b04120a6c039c0cf02b6044c033403b830e034c0c2946300e610044178a3f1a16314c01d8bbb0b2a31c2039c0d3030e00140b080e500e60dac0b6407382b610cc039823f02dd034e0c38189030a518c01580c7007603d4020403b817a00ea063d46318b23144a3f80d3023d00ee020803b0872031c0a28e8e80833a644178629148201042db404ba0ca012a0c4c187000a0bdc0b080e502b607040c2946300e605b42d386f5140e05d452c918e82db3a64314817480e703a4219807302d9043e77c810e830f01b40c2c84d0009012e025819c80030be4000417f9b5e00020beccc10001048e091800082f31acc00041778aae00020bacb05000105c62c8800082df5394000416d986600020b3d80700010596294800082c3327c000415f9a0200020aed21d000101ee03d800082b7089c0004157a96200020aad86f000101f603e8000829f598c000414daff600020a5d59d00010526b3b8000828f012c1f1414593d200020a0d54d000104fe23e8000827b55b4000413ba9f2000209cc94f000104d612a8000826752cc000412b9ba20002094d3d90001049e95b8000824b35140004121a422000208bc04b0629044e7b2800082233adc000410f9b4e0002086cd290001042e1c2800081a303440004109865a0002083c3270001040e02583828203012c0eb40f98096074a07bc333000103c6197800081df) (ReplayFast.packedGroup 6 0x640df83a90db6068c01e8115000a000c63a800b003202b41d4979d03960074009803b00da018c07787a901ce04e409a817d23b200440bd401d822a0014001800b18ea006405683a92f3a072c01c80ec80332134009c093000a32740018c7502c6008c00981c30412105c73c8a6514c6262c72d8d3f132a006400e8199000a070c005800318ea05dc0ee82fd003e009457187d6804703b40028c750752004c0e1800302ee07743cc87bd193a002c00f806d00c6039c9e38025026a0a743c1935900450096001879900da039c9e3905500c6002c57180cb0b6a03dc14e86dd0f06008e2b885cc803f045400281cb0cea532c0b54013800a046c0028c9d0016000c0388039036e0e540e5829b002605aa00ec005022a001c1e486e70ed205dc0ee81a30eea20944ae924120660ecc09b801e8017001408d80e3000a008c071800502c6000c03d81dd18ea009411781a30e7e002c64e8089036e0e5410084270b2e0072012c0e3000a002c001807b03ba31d40b18c9d0b2e06fc05683a9004a072c04481a3036e1cfc7914025800a001c08a86db032e18f49a38dc314b229445108d0b0efa4a7c13083ab1202241c96e400b800a02fc0e5829b001605aa009c005000601ec0ee836702c6080422c8c75084e3db4732898d13161f243e588f314ca453c03a81a312ee1cfc040400b800601840718115000a000c03d81dd036e0d9c0b1820108b231d464e8395084e3db47328989131a262c3e487cb1a7e26544798a652066453c54c81a30e7e08ea001c115000a002c0018159041200940cc8c75002619fc0cb86350051000e0028115000e00940cc8c75002619fc2cc80030746002c10481c302c6056436985a5109a06fc05683a9004e3bfc7e6863b0c72299453189271cb634fc50e83ed247e01243be877b00b225344b481b30a1226e407e84bd0e7203e437c402b878203da012c115000a056463a800b038608240b1802503ba28449dd87390026000c0028115000e0e8c0b181590da631d442681bf015a0ea4017863b0c7200ac3fb868512c203f2017c005022a06fc0ac8c7502c632240138a570cde396c9d4402b822a001c31d86390ffe1fdc46e89610d0603f2012c005022a001c00980250006002c10481c302c605643698c75012600ac0db82cd109a06fc05683a9234e370cb708a6514c618ec304896d1a7e5eec187923f125900ae0a78067017a2b8c0a092cd0242011499c98ab005d00a6013884d0005009608a80050006002c104815918ea072c009862f0cea2134013401381c6000e0028115000e002c10481c302c605643698c75193a105c00981dd0e724eec508816b00060664012867f23424bb49758a6514d61e4431d8e5b01c21ffc26f88dc8007001408a800702d6056463a81630016070c00981dd27761ce464e8019082e0f2410486d30006065c22f80250c6a46041b092eb14ba1f2434288f515a1005e08a94412481000e0028115000e070c0b5837902b231d41048a110e721da464e841707921b4c2cb800306c24bac4ae922d0f9219bc3428a5714ba06442e688dd124e396c47a801709a6118c37a822d0e35000e003811506f228449dd841707921b4c314863b0c7216dc3fb882d095e1ecc5328a6314d229ac493899511ea408405981c515a2259c1b78002802700140b18159001608ac009816b004604540038005032e31d40e18c9d082e0f2410486d30c9a18d42c9918106260c441b092eb14ae29743e487cb0d0a277447a808d116e23741c9894b002e12d41da85b301f20414145401381da00140038115004a002c0e18c9d002605ac63a8417079208240b181590da600ac0db839501ea068c39b8219005230c4342868311ba005c31d8191245900a6002800702c6056439b81b718ea070c64e841704121b4c575838f00ee29942d0859f131600a2015c0bd00d50096002800b0047070c64e85970031004e002800b038632740098019800a045463a80ad07525582009c005022a32740e18c75039615cc2cb400b812600140058013004631d40768005022a058c0ac81dd0e7203a446986d3013a00640df80ad075206dc7518a0f14062874a898af70efa0704257825b021216dc99c8d95025e10d423985871da9008e03980928027024c0768005001605ac64e88d302c605643698c75003206dc1ca814f084e004c0ee873904023ad44c688f314263a8c73381bf0f7a3cac0d1815104760b6c40c40138032033c02d400b822a0014009815918ea072c14d862f0cea009c42691cd000a327463a801303960a6c0b1802303ba00940db83950015009600281dd18ea072c14d816302d6001408a800702b21ce464e86750c5e1b4c012979d11023a443c9879114ca298c1e083d3124e396c4d98157105a480485b87170382259c075902109e200aa012c005022a327433a862f0f921f2c01285f9005500960028115000e1f2c3e481590e7219d431786d31e064ec452b8a5114c6249c4d7914f110a33841a48025116d00ae0028115000e05643c987910056298c5348d3f13f64424029816c8057045400387910f26453c44285550af223fc52d81931c09008e08a8007000a32740ac829b0026072c3178c750cea009c22c81630456008c0db8395071e109c56e85a10b3e2994531898b1a7e4ec478391092202005c3fb899111be080c7b6834301fe)) (q (ReplayFast.packedGroup 5 0x57cc2e84007800a04540038c7502d605642d28c9d00121aac00581dd0026070c10483c9082e0de400b81b7072a003c0cc8e2b1312262c69f899514ca490491f895d1dc246843c8813711f9003e0028115036e070c20b83c90006420469f899524821ff44ae83b10f0a1f44314825b001d005e076800502b2002c0ee80030012004c0d187450412070c64e80b7015a0e2400b84af0b6e0f742d6401381da004c00488d3005a0f740a780031e56030a009c00b0012000c08580570226087409e807d002602141ee401382ca000c2d68013087661d403f87db09ca146c2bd40138006042c02b810d02aa46fc99281830105002e00281150012327463a816b0016070c1048013082e06dc00881991c5626244c58d3f14ca1ff48d085968023000c02380408017000c3a982f727e2053446993191042162405c4009800a045464e8c7502d6072c00481dd0016070c20b8379269a03ec2af400b800a00240ee829b0396327463a816b02b2002c0db839506ce00640088dcd0331006608a800706ce109c33a8add14ca298c4c58d3f067638ec7839101221207e406d87f7105a259c5028f7c8023001408a80070b8205ac0ee81b706ce3274213839502b216940088597037e0e240d1874503fe006452b8927131625b45738e3b02d2127c06d8c96803304541b384272202442400c8a65124e262c4b6923315ce38ec24f84a48033001c2138d5b1e3200d2005c0090192000c0858113080a1f6c2748e49027a01f405383dd1e562e5428e84c10f0634940994009822a00140e58c9d18ea05ac00481c3002606dc07a836300164d32009c003017a3b8a004c005022a000c0e58c75019e03040044011800a002e2cb8328800700140b582e10126004400180cd11762124349800b00da01bc02f87a90b9a57f42bb4011800a05640498005000603344248c9d0016070c0b18845037e1b6c69380d9034601bc39b81b701ea013465892868017001408d80cd007e03b40498003117a0334019869301ca053c03188028007001408a801d0412070c0058011032e18d42c980130746000c3738c7502c600640df80ad07521b6c02a931f1b860b14342868314ae296420e841f13ba288445b88690efa1dec0b589b7036614042848117017616cc2f984be803b00740088078803b0014003811518ea002c00c80ad0752058c0df86db000601ec0ee8011032e18d42c9801307461b9c0d1873f003a06dc1008d2f1d460c341878a0f142e276c69f8a1d12be21943be877b050e14042848adb0042237c2d98965129213dc66a8101046d0076074810b024a00c2008c0050026002c0018c7502c600ec0ee801d0412) (q (ReplayFast.packedGroup 4 0xc0b5800101321f644228389000e06dc004977b03ba0d9c00581c3001e212464e83950826122c0cc8d272fca0604079400f822a00140e1800f0131002e001800100125dec00580cc8013001400381b7000221141c480030fb202640b58009038603d40088849193a0e54209848b0332349cbf296890245004608a8005000e00240e181b7000202640b5800f83960d8c35340098002000c00d80090017013c0764009800a04540b58007036e000c000801b03ba0d9c45e8845015a1f6404c8159039618bc06481190346010c09193f303ee504411082c727b6002c0048a0b140e257c52c823910ca0704015400b81a23d5424a8107092500260028001108a0e240018159023222f405681bf0fb21bd457381c1095e04ec09f8e930b79001e076800100060144066400181da0454002800f034e000400582cd01ea06dc0048209038603340038c7502b2004442681a303ba07ec0df80ad07121d14221814514c642041068db92ba2209c18787c70cde0e4c2e685090962134c57389371411003e076800b019a000c0fa8122801703b4002800300020334003823315c60bfc0a797ed002a011410f909525fa4fcc1aa85cb02464ddcacd80df267100260718006800303b40668003000e00dc11980af086a00540a78009024609cc000400989ce) (ReplayFast.packedGroup 0 0x8a6024c001800d000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  intro h44 h56 h58 h59 h76 h100 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2891,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3775,Z907,Z907⟩,⟨Z1525,(R Z4108 u100 100),Z1525,Z1525⟩,Z2276⟩,⟨⟨(R u71 Z310 71),(R (R Z3232 u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,Z1626,Z2395⟩,⟨⟨(R u44 Z540 44),Z3378,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1215,(R Z3979 u76 76),Z1215,Z1215⟩,Z1860,Z2583⟩,⟨⟨(R u71 Z729 71),Z3568,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1400,(R Z4044 u56 56),Z1400,Z1400⟩,(R Z2034 u56 56),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3806,Z945,Z945⟩,⟨Z1544,Z4124,Z1544,Z1544⟩,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z377 1),Z3268,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3926,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨(R Z1294 u58 58),Z3995,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),Z2626⟩,⟨⟨Z781,Z3606,Z781,Z781⟩,⟨(R Z1427 u76 76),Z4060,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3859,Z979,Z979⟩,⟨Z1569,Z4140,Z1569,Z1569⟩,Z2345⟩,⟨⟨Z433,Z3301,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z3943 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,Z2471⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1347 u59 59),Z4012,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),Z2661⟩,⟨⟨Z845,Z3663,Z845,Z845⟩,⟨Z1481,Z4076,Z1481,Z1481⟩,Z2170,Z2818⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3181 u58 58) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3881,Z1022,Z1022⟩,⟨Z1607,Z4156,Z1607,Z1607⟩,Z2371⟩,⟨⟨Z481,Z3319,Z481,Z481⟩,⟨Z1174,Z3963,Z1174,Z1174⟩,Z1768,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,(R (R Z4028 u56 56) u76 76),Z1380,Z1380⟩,(R u7 Z1977 7),(R Z2696 u100 100)⟩,⟨⟨Z878,Z3722,Z878,Z878⟩,⟨Z1500,Z4092,Z1500,Z1500⟩,(R u44 Z2229 44),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2896,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z3782,Z921,Z921⟩,⟨Z1530,(R Z4112 u100 100),Z1530,Z1530⟩,Z2281⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3236 u59 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3914,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1632,Z2409⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨(R u57 Z1226 57),Z3983,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z739,Z3574,Z739,Z739⟩,⟨Z1405,Z4048,Z1405,Z1405⟩,Z2051,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3820,Z950,Z950⟩,⟨Z1549,(R Z4128 u56 56),Z1549,Z1549⟩,Z2329⟩,⟨⟨(R u1 Z386 1),Z3276,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3930,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2434⟩,⟨⟨(R Z627 u69 69),Z3437,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4000,Z1309,Z1309⟩,(R u6 Z1909 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3615,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1434,Z4064,Z1434,Z1434⟩,(R u44 Z2121 44),Z2792⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3144 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z3863,Z986,Z986⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2355⟩,⟨⟨Z443,Z3305,Z443,Z443⟩,⟨(R u71 Z1144 71),Z3947,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u100 100),(R Z2483 u108 108)⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,(R Z4016 u76 76),Z1356,Z1356⟩,(R u70 Z1949 70),(R Z2672 u56 56)⟩,⟨⟨Z854,Z3680,Z854,Z854⟩,⟨Z1485,Z4080,Z1485,Z1485⟩,(R Z2196 u59 59),Z2823⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3187 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1031,Z3885,Z1031,Z1031⟩,⟨Z1613,Z4160,Z1613,Z1613⟩,Z2379⟩,⟨⟨Z496,Z3325,Z496,Z496⟩,⟨Z1193,Z3967,Z1193,Z1193⟩,Z1789,Z2542⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,Z4032,Z1384,Z1384⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z886,Z3735,Z886,Z886⟩,⟨Z1509,Z4096,Z1509,Z1509⟩,(R u44 Z2233 44),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z3787,Z928,Z928⟩,⟨Z1534,Z4116,Z1534,Z1534⟩,Z2294⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3245,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z3918,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,Z2413⟩,⟨⟨Z596,Z3408,Z596,Z596⟩,⟨(R u57 Z1234 57),Z3987,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2601⟩,⟨⟨Z751,Z3582,Z751,Z751⟩,⟨Z1412,Z4052,Z1412,Z1412⟩,(R u57 Z2067 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3096,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z964,Z3830,Z964,Z964⟩,⟨Z1555,Z4132,Z1555,Z1555⟩,Z2333⟩,⟨⟨(R u65 Z405 65),(R Z3289 u56 56),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z3934,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,(R u44 Z2442 44)⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4004,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3625,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1450 u61 61),Z4068,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2130 44),Z2797⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3155 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z999,Z3873,Z999,Z999⟩,⟨Z1583,Z4148,Z1583,Z1583⟩,Z2359⟩,⟨⟨Z466,Z3309,Z466,Z466⟩,⟨(R u71 Z1152 71),Z3953,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u100 100),(R Z2487 u108 108)⟩,⟨⟨(R u70 Z673 70),Z3500,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z4020 u76 76) u100 100),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,Z2678⟩,⟨⟨Z863,Z3697,Z863,Z863⟩,⟨Z1490,Z4084,Z1490,Z1490⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2833⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3194 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z3897,Z1037,Z1037⟩,⟨Z1618,(R Z4164 u56 56),Z1618,Z1618⟩,Z2383⟩,⟨⟨Z519,Z3333,Z519,Z519⟩,⟨Z1200,(R Z3971 u56 56),Z1200,Z1200⟩,(R u44 Z1801 44),Z2557⟩,⟨⟨Z709,Z3546,Z709,Z709⟩,⟨Z1388,(R Z4036 u100 100),Z1388,Z1388⟩,(R u71 Z1999 71),Z2706⟩,⟨⟨Z895,Z3746,Z895,Z895⟩,⟨Z1513,Z4100,Z1513,Z1513⟩,(R u44 Z2237 44),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3793,Z935,Z935⟩,⟨Z1539,Z4120,Z1539,Z1539⟩,(R Z2301 u61 61)⟩,⟨⟨Z368,(R Z3262 u123 123),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3922,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2418⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨Z1274,(R Z3991 u100 100),Z1274,Z1274⟩,Z1886,(R Z2616 u59 59)⟩,⟨⟨Z760,Z3595,Z760,Z760⟩,⟨(R Z1422 u76 76),Z4056,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u57 Z2076 57),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3839,Z975,Z975⟩,⟨Z1564,(R Z4136 u56 56),Z1564,Z1564⟩,Z2337⟩,⟨⟨Z424,Z3297,Z424,Z424⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,Z2464⟩,⟨⟨(R u6 Z644 6),Z3463,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1336,(R Z4008 u56 56),Z1336,Z1336⟩,Z1926,Z2651⟩,⟨⟨(R u65 Z821 65),Z3641,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1454 u61 61),Z4072,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3174,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3877,Z1003,Z1003⟩,⟨Z1587,Z4152,Z1587,Z1587⟩,Z2366⟩,⟨⟨Z474,Z3313,Z474,Z474⟩,⟨Z1158,Z3958,Z1158,Z1158⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3509,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,(R Z4024 u76 76),Z1376,Z1376⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨Z872,Z3707,Z872,Z872⟩,⟨Z1494,Z4088,Z1494,Z1494⟩,(R u44 Z2225 44),Z2837⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3211,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),(R Z3904 u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1622,Z2388⟩,⟨⟨Z528,Z3372,Z528,Z528⟩,⟨Z1210,Z3975,Z1210,Z1210⟩,Z1822,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3559,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1392,Z4040,Z1392,Z1392⟩,(R u71 Z2004 71),Z2719⟩,⟨⟨Z900,Z3757,Z900,Z900⟩,⟨Z1519,(R Z4104 u100 100),Z1519,Z1519⟩,(R u44 Z2241 44),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2892,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z3776,Z913,Z913⟩,⟨Z1526,(R (R Z4109 u56 56) u100 100),Z1526,Z1526⟩,Z2277⟩,⟨⟨(R u71 Z311 71),(R (R Z3233 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3909,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2396⟩,⟨⟨(R u44 Z542 44),Z3380,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1220 57),(R Z3980 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1863,Z2586⟩,⟨⟨(R u71 Z730 71),Z3569,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1401,Z4045,Z1401,Z1401⟩,Z2039,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3810,Z947,Z947⟩,⟨Z1545,Z4125,Z1545,Z1545⟩,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z379 1),Z3270,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z3927,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),Z2427⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R Z1295 u58 58),Z3996,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1902 u69 69),Z2627⟩,⟨⟨(R Z786 u76 76),Z3610,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1428,Z4061,Z1428,Z1428⟩,Z2086,Z2786⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3138 121) 125),Z161,Z161⟩,⟨Z981,Z3860,Z981,Z981⟩,⟨Z1570,Z4141,Z1570,Z1570⟩,Z2346⟩,⟨⟨Z434,Z3302,Z434,Z434⟩,⟨(R u7 Z1130 7),(R Z3944 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,Z2475⟩,⟨⟨(R u6 Z653 6),Z3477,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1348 u59 59),Z4013,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1944 70),Z2662⟩,⟨⟨Z847,Z3668,Z847,Z847⟩,⟨Z1482,Z4077,Z1482,Z1482⟩,(R u44 Z2179 44),Z2819⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3182 u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3882,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1609,Z4157,Z1609,Z1609⟩,Z2372⟩,⟨⟨Z484,Z3320,Z484,Z484⟩,⟨(R Z1186 u56 56),Z3964,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,(R Z4029 u76 76),Z1381,Z1381⟩,(R u7 Z1978 7),(R Z2697 u100 100)⟩,⟨⟨Z880,Z3725,Z880,Z880⟩,⟨Z1502,Z4093,Z1502,Z1502⟩,(R u44 Z2230 44),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2897,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z3783,Z924,Z924⟩,⟨Z1531,Z4113,Z1531,Z1531⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),(R Z3915 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1633,Z2410⟩,⟨⟨Z587,Z3386,Z587,Z587⟩,⟨(R u57 Z1229 57),Z3984,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z745,Z3575,Z745,Z745⟩,⟨Z1406,Z4049,Z1406,Z1406⟩,(R Z2059 u100 100),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3823,Z951,Z951⟩,⟨Z1550,Z4129,Z1550,Z1550⟩,Z2330⟩,⟨⟨Z391,Z3277,Z391,Z391⟩,⟨(R u70 Z1103 70),(R Z3931 u56 56),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4001,Z1312,Z1312⟩,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3616,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1439,(R Z4065 u100 100),Z1439,Z1439⟩,Z2122,Z2793⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z3864,Z992,Z992⟩,⟨Z1579,Z4145,Z1579,Z1579⟩,Z2356⟩,⟨⟨Z453,Z3306,Z453,Z453⟩,⟨(R u71 Z1146 71),Z3948,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u100 100),(R Z2484 u108 108)⟩,⟨⟨(R u70 Z667 70),Z3491,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,(R Z4017 u76 76),Z1365,Z1365⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨Z856,Z3682,Z856,Z856⟩,⟨Z1486,Z4081,Z1486,Z1486⟩,Z2214,Z2824⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 Z3188 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3886,Z1032,Z1032⟩,⟨Z1614,Z4161,Z1614,Z1614⟩,Z2380⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨Z1194,Z3968,Z1194,Z1194⟩,(R Z1794 u100 100),Z2545⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4033,Z1385,Z1385⟩,(R u71 Z1993 71),Z2701⟩,⟨⟨Z889,Z3737,Z889,Z889⟩,⟨Z1510,Z4097,Z1510,Z1510⟩,(R u44 Z2234 44),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3789,Z929,Z929⟩,⟨Z1535,Z4117,Z1535,Z1535⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3251 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3919,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,Z2414⟩,⟨⟨Z599,Z3410,Z599,Z599⟩,⟨(R u57 Z1235 57),Z3988,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,Z2607⟩,⟨⟨Z752,Z3589,Z752,Z752⟩,⟨Z1414,Z4053,Z1414,Z1414⟩,(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3833,Z972,Z972⟩,⟨Z1561,Z4133,Z1561,Z1561⟩,Z2334⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3291,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,(R u44 Z2448 44)⟩,⟨⟨(R u6 Z638 6),Z3454,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4005,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R u1 Z809 1),Z3629,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1451 u61 61),Z4069,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2142 u58 58),Z2800⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,⟨Z1584,(R Z4149 u56 56),Z1584,Z1584⟩,Z2360⟩,⟨⟨(R Z468 u76 76),Z3310,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1153 71),(R Z3955 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3501,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),(R Z4021 u76 76),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2680⟩,⟨⟨Z866,Z3701,Z866,Z866⟩,⟨Z1491,Z4085,Z1491,Z1491⟩,(R (R Z2221 u108 108) u123 123),Z2834⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3198,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z3899,Z1041,Z1041⟩,⟨Z1619,Z4165,Z1619,Z1619⟩,Z2384⟩,⟨⟨(R Z521 u76 76),Z3335,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1202,(R Z3972 u56 56),Z1202,Z1202⟩,(R u44 Z1810 44),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3547,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4037,Z1389,Z1389⟩,(R u71 Z2000 71),Z2707⟩,⟨⟨Z896,Z3749,Z896,Z896⟩,⟨Z1516,Z4101,Z1516,Z1516⟩,(R u44 Z2238 44),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3801,Z937,Z937⟩,⟨Z1540,Z4121,Z1540,Z1540⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3264,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3923,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨(R Z1291 u58 58),(R Z3992 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2618 u59 59)⟩,⟨⟨Z761,Z3596,Z761,Z761⟩,⟨(R Z1424 u76 76),Z4057,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3841,Z976,Z976⟩,⟨Z1565,Z4137,Z1565,Z1565⟩,Z2339⟩,⟨⟨Z425,Z3298,Z425,Z425⟩,⟨(R u7 Z1124 7),Z3939,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,Z2465⟩,⟨⟨(R u6 Z647 6),Z3467,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1344 u59 59),Z4009,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),Z2655⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u125 Z1463 125),(R Z4073 u56 56),(R u125 Z1463 125),(R u125 Z1463 125)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2805⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3178,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,⟨Z1596,Z4153,Z1596,Z1596⟩,Z2367⟩,⟨⟨Z477,Z3314,Z477,Z477⟩,⟨Z1163,Z3959,Z1163,Z1163⟩,Z1758,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3510,Z682,Z682⟩,⟨Z1377,(R Z4025 u76 76),Z1377,Z1377⟩,(R u7 Z1973 7),Z2688⟩,⟨⟨Z873,Z3708,Z873,Z873⟩,⟨Z1496,Z4089,Z1496,Z1496⟩,(R u44 Z2226 44),Z2838⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3220,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3905,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1623,Z2390⟩,⟨⟨Z529,Z3373,Z529,Z529⟩,⟨Z1212,Z3976,Z1212,Z1212⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3563,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1393,Z4041,Z1393,Z1393⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨Z902,Z3762,Z902,Z902⟩,⟨Z1520,(R Z4105 u100 100),Z1520,Z1520⟩,(R u44 Z2242 44),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2894,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z3778,Z916,Z916⟩,⟨Z1528,(R Z4110 u100 100),Z1528,Z1528⟩,Z2278⟩,⟨⟨(R u71 Z312 71),(R (R Z3234 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3911,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2398⟩,⟨⟨(R u44 Z543 44),Z3382,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1223 57),Z3981,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1864,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3570,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4046,Z1402,Z1402⟩,Z2040,Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3816,Z948,Z948⟩,⟨Z1546,Z4126,Z1546,Z1546⟩,(R u125 Z2322 125)⟩,⟨⟨(R u1 Z383 1),Z3271,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z3928,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1661,Z2432⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨Z1306,Z3997,Z1306,Z1306⟩,(R Z1903 u69 69),Z2630⟩,⟨⟨(R Z787 u76 76),Z3613,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1430,Z4062,Z1430,Z1430⟩,Z2117,Z2790⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u125 (R u121 Z3142 121) 125),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z982,Z3861,Z982,Z982⟩,⟨Z1571,Z4142,Z1571,Z1571⟩,Z2348⟩,⟨⟨Z437,Z3303,Z437,Z437⟩,⟨(R u71 Z1139 71),Z3945,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2476⟩,⟨⟨Z656,Z3483,Z656,Z656⟩,⟨Z1353,Z4014,Z1353,Z1353⟩,(R u70 Z1946 70),Z2663⟩,⟨⟨Z849,Z3670,Z849,Z849⟩,⟨Z1483,(R Z4078 u100 100),Z1483,Z1483⟩,Z2183,Z2820⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3883,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1610,(R Z4158 u56 56),Z1610,Z1610⟩,Z2374⟩,⟨⟨Z493,Z3321,Z493,Z493⟩,⟨(R Z1187 u56 56),Z3965,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1784,Z2511⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1382,(R Z4030 u76 76),Z1382,Z1382⟩,Z1979,(R Z2698 u100 100)⟩,⟨⟨Z882,Z3732,Z882,Z882⟩,⟨Z1505,Z4094,Z1505,Z1505⟩,(R u44 Z2231 44),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3784,Z925,Z925⟩,⟨Z1532,Z4114,Z1532,Z1532⟩,Z2287⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),(R Z3916 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,Z2411⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨(R u57 Z1231 57),Z3985,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨Z746,Z3577,Z746,Z746⟩,⟨Z1408,Z4050,Z1408,Z1408⟩,(R Z2060 u100 100),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3070,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z3824,Z952,Z952⟩,⟨Z1552,Z4130,Z1552,Z1552⟩,Z2331⟩,⟨⟨(R u65 Z396 65),Z3280,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,(R Z3932 u56 56),Z1105,Z1105⟩,(R (R Z1687 u105 105) u113 113),(R u44 Z2436 44)⟩,⟨⟨(R Z630 u69 69),Z3443,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4002,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1914 6),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z802 1),Z3619,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1440,Z4066,Z1440,Z1440⟩,Z2124,Z2794⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z995,Z3866,Z995,Z995⟩,⟨Z1581,Z4146,Z1581,Z1581⟩,Z2357⟩,⟨⟨Z454,Z3307,Z454,Z454⟩,⟨(R u71 Z1148 71),Z3949,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u100 100),Z2485⟩,⟨⟨(R u70 Z668 70),Z3495,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4018 u76 76),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨Z858,Z3689,Z858,Z858⟩,⟨Z1487,Z4082,Z1487,Z1487⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u125 Z3192 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1034,Z3887,Z1034,Z1034⟩,⟨Z1616,(R Z4162 u56 56),Z1616,Z1616⟩,Z2381⟩,⟨⟨Z513,Z3328,Z513,Z513⟩,⟨Z1196,Z3969,Z1196,Z1196⟩,(R Z1795 u100 100),Z2548⟩,⟨⟨(R u7 Z704 7),Z3534,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4034,Z1386,Z1386⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨Z892,Z3739,Z892,Z892⟩,⟨Z1511,(R Z4098 u56 56),Z1511,Z1511⟩,(R u44 Z2235 44),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3791,Z931,Z931⟩,⟨Z1537,Z4118,Z1537,Z1537⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3252 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3920,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,Z2415⟩,⟨⟨(R Z601 u5 5),Z3412,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1237,Z3989,Z1237,Z1237⟩,Z1883,Z2613⟩,⟨⟨Z755,Z3591,Z755,Z755⟩,⟨Z1416,Z4054,Z1416,Z1416⟩,(R u57 Z2072 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z3835,Z973,Z973⟩,⟨Z1562,Z4134,Z1562,Z1562⟩,Z2335⟩,⟨⟨Z421,Z3295,Z421,Z421⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,Z2459⟩,⟨⟨(R u6 Z641 6),Z3456,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4006,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R u1 Z811 1),Z3632,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1452 u61 61),Z4070,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2161,Z2801⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3172,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,⟨Z1585,Z4150,Z1585,Z1585⟩,Z2361⟩,⟨⟨(R Z469 u76 76),Z3311,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1155 71),(R Z3956 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z676 70),Z3505,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4022 u76 76),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨Z868,Z3703,Z868,Z868⟩,⟨Z1492,(R Z4086 u56 56),Z1492,Z1492⟩,(R (R Z2222 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3200,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3902,Z1043,Z1043⟩,⟨Z1620,Z4166,Z1620,Z1620⟩,Z2385⟩,⟨⟨(R Z522 u76 76),Z3339,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1204,Z3973,Z1204,Z1204⟩,(R u44 Z1813 44),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3548,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,Z4038,Z1390,Z1390⟩,(R u71 Z2002 71),Z2710⟩,⟨⟨Z897,Z3754,Z897,Z897⟩,⟨Z1517,(R Z4102 u100 100),Z1517,Z1517⟩,(R u44 Z2239 44),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3803,Z939,Z939⟩,⟨Z1541,Z4122,Z1541,Z1541⟩,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z373 1),Z3265,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3924,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2420⟩,⟨⟨Z610,Z3418,Z610,Z610⟩,⟨(R Z1292 u58 58),Z3993,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2619 u59 59)⟩,⟨⟨Z769,Z3602,Z769,Z769⟩,⟨(R Z1425 u76 76),Z4058,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3854,Z977,Z977⟩,⟨Z1566,Z4138,Z1566,Z1566⟩,Z2341⟩,⟨⟨Z427,Z3299,Z427,Z427⟩,⟨(R u7 Z1126 7),Z3940,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,Z2469⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1345 u59 59),Z4010,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨(R u65 Z830 65),Z3652,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u125 Z1470 125),Z4074,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3179 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3879,Z1013,Z1013⟩,⟨Z1601,(R Z4154 u56 56),Z1601,Z1601⟩,Z2368⟩,⟨⟨Z478,Z3317,Z478,Z478⟩,⟨Z1164,Z3960,Z1164,Z1164⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3512,Z686,Z686⟩,⟨Z1378,(R Z4026 u76 76),Z1378,Z1378⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨Z875,Z3710,Z875,Z875⟩,⟨Z1497,(R Z4090 u100 100),Z1497,Z1497⟩,(R u44 Z2227 44),Z2839⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3221,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3906,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1624,Z2392⟩,⟨⟨(R u44 Z531 44),Z3375,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1213,Z3977,Z1213,Z1213⟩,Z1854,Z2579⟩,⟨⟨(R u71 Z726 71),Z3564,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1394,Z4042,Z1394,Z1394⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨Z903,Z3763,Z903,Z903⟩,⟨Z1522,(R Z4106 u100 100),Z1522,Z1522⟩,(R u44 Z2243 44),Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z3780,Z919,Z919⟩,⟨Z1529,(R Z4111 u100 100),Z1529,Z1529⟩,Z2280⟩,⟨⟨(R u71 Z313 71),(R Z3235 u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3913,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1630,Z2404⟩,⟨⟨Z548,Z3384,Z548,Z548⟩,⟨(R u57 Z1225 57),Z3982,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z735,Z3572,Z735,Z735⟩,⟨Z1403,Z4047,Z1403,Z1403⟩,Z2045,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3817,Z949,Z949⟩,⟨Z1547,Z4127,Z1547,Z1547⟩,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z385 1),Z3274,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3929,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2433⟩,⟨⟨Z622,Z3434,Z622,Z622⟩,⟨Z1307,Z3999,Z1307,Z1307⟩,Z1905,Z2639⟩,⟨⟨Z792,Z3614,Z792,Z792⟩,⟨Z1431,Z4063,Z1431,Z1431⟩,(R u44 Z2118 44),Z2791⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R u125 (R u121 Z3143 121) 125),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z984,Z3862,Z984,Z984⟩,⟨Z1572,(R Z4143 u56 56),Z1572,Z1572⟩,Z2351⟩,⟨⟨Z440,Z3304,Z440,Z440⟩,⟨(R u71 Z1142 71),Z3946,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R Z2482 u108 108)⟩,⟨⟨(R u70 Z661 70),Z3486,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,(R Z4015 u76 76),Z1354,Z1354⟩,(R u70 Z1947 70),Z2667⟩,⟨⟨Z850,Z3677,Z850,Z850⟩,⟨Z1484,Z4079,Z1484,Z1484⟩,Z2188,Z2821⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 Z3186 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z3884,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1612,Z4159,Z1612,Z1612⟩,Z2377⟩,⟨⟨Z495,Z3323,Z495,Z495⟩,⟨Z1191,Z3966,Z1191,Z1191⟩,Z1786,Z2541⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,(R Z4031 u76 76),Z1383,Z1383⟩,(R u71 Z1988 71),(R Z2699 u100 100)⟩,⟨⟨Z884,Z3733,Z884,Z884⟩,⟨Z1508,Z4095,Z1508,Z1508⟩,(R u44 Z2232 44),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3786,Z926,Z926⟩,⟨Z1533,Z4115,Z1533,Z1533⟩,Z2289⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3241 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z3917,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,Z2412⟩,⟨⟨Z592,Z3390,Z592,Z592⟩,⟨(R u57 Z1232 57),Z3986,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1879,Z2594⟩,⟨⟨Z749,Z3579,Z749,Z749⟩,⟨Z1410,(R Z4051 u100 100),Z1410,Z1410⟩,(R Z2063 u100 100),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3074 u58 58) u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z955,Z3825,Z955,Z955⟩,⟨Z1553,Z4131,Z1553,Z1553⟩,Z2332⟩,⟨⟨(R u65 Z399 65),Z3283,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3933,Z1110,Z1110⟩,Z1693,(R u44 Z2441 44)⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨(R (R Z1318 u89 89) u122 122),Z4003,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3620,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1442,Z4067,Z1442,Z1442⟩,Z2126,Z2796⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z998,Z3868,Z998,Z998⟩,⟨Z1582,Z4147,Z1582,Z1582⟩,Z2358⟩,⟨⟨Z457,Z3308,Z457,Z457⟩,⟨(R u71 Z1150 71),Z3951,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3498,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4019 u76 76),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1952,Z2677⟩,⟨⟨Z860,Z3690,Z860,Z860⟩,⟨Z1488,Z4083,Z1488,Z1488⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u125 Z3193 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z3889,Z1035,Z1035⟩,⟨Z1617,(R Z4163 u56 56),Z1617,Z1617⟩,Z2382⟩,⟨⟨Z516,Z3331,Z516,Z516⟩,⟨Z1198,Z3970,Z1198,Z1198⟩,(R Z1796 u100 100),Z2554⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4035,Z1387,Z1387⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨Z894,Z3742,Z894,Z894⟩,⟨Z1512,Z4099,Z1512,Z1512⟩,(R u44 Z2236 44),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3792,Z933,Z933⟩,⟨Z1538,(R Z4119 u56 56),Z1538,Z1538⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3253 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,Z3921,Z1079,Z1079⟩,Z1639,Z2416⟩,⟨⟨(R Z602 u5 5),Z3413,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z3990,Z1269,Z1269⟩,Z1884,(R Z2615 u59 59)⟩,⟨⟨Z758,Z3593,Z758,Z758⟩,⟨Z1419,Z4055,Z1419,Z1419⟩,(R u57 Z2074 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z3837,Z974,Z974⟩,⟨Z1563,Z4135,Z1563,Z1563⟩,Z2336⟩,⟨⟨Z422,Z3296,Z422,Z422⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,Z2463⟩,⟨⟨(R u6 Z642 6),Z3458,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,(R Z4007 u56 56),Z1322,Z1322⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨Z814,Z3635,Z814,Z814⟩,⟨(R Z1453 u61 61),Z4071,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3173,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3876,Z1002,Z1002⟩,⟨Z1586,Z4151,Z1586,Z1586⟩,Z2362⟩,⟨⟨(R Z471 u76 76),Z3312,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u71 Z1156 71),Z3957,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3508,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,(R Z4023 u76 76),Z1375,Z1375⟩,(R u7 Z1968 7),Z2684⟩,⟨⟨Z870,Z3706,Z870,Z870⟩,⟨Z1493,Z4087,Z1493,Z1493⟩,(R u44 Z2224 44),Z2836⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3210 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),(R Z3903 u76 76),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1621,Z4167,Z1621,Z1621⟩,Z2386⟩,⟨⟨(R Z525 u76 76),Z3341,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1207,Z3974,Z1207,Z1207⟩,(R u44 Z1814 44),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,Z4039,Z1391,Z1391⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨Z898,Z3756,Z898,Z898⟩,⟨Z1518,(R Z4103 u100 100),Z1518,Z1518⟩,(R u44 Z2240 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3805,Z942,Z942⟩,⟨Z1543,Z4123,Z1543,Z1543⟩,(R u125 Z2312 125)⟩,⟨⟨(R u1 Z376 1),Z3267,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z3925,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R Z1293 u58 58),Z3994,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z775,Z3603,Z775,Z775⟩,⟨(R Z1426 u76 76),(R Z4059 u56 56),(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3858,Z978,Z978⟩,⟨Z1567,Z4139,Z1567,Z1567⟩,Z2343⟩,⟨⟨Z431,Z3300,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,Z2470⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1346 u59 59),Z4011,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1940 70),Z2657⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3661,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1475 u89 89),Z4075,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2169 u108 108) u122 122),Z2817⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3180 u58 58) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3880,Z1019,Z1019⟩,⟨Z1602,Z4155,Z1602,Z1602⟩,Z2369⟩,⟨⟨Z480,Z3318,Z480,Z480⟩,⟨Z1168,Z3961,Z1168,Z1168⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3515,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,(R Z4027 u76 76),Z1379,Z1379⟩,(R u7 Z1976 7),(R Z2694 u100 100)⟩,⟨⟨Z876,Z3719,Z876,Z876⟩,⟨Z1499,Z4091,Z1499,Z1499⟩,(R u44 Z2228 44),Z2840⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3231,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3907,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1625,Z2394⟩,⟨⟨(R u44 Z537 44),Z3376,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1214,Z3978,Z1214,Z1214⟩,Z1857,Z2580⟩,⟨⟨(R u71 Z727 71),Z3566,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4043,Z1395,Z1395⟩,Z2013,(R Z2725 u61 61)⟩,⟨⟨Z905,Z3771,Z905,Z905⟩,⟨Z1523,(R Z4107 u100 100),Z1523,Z1523⟩,(R u44 Z2245 44),Z2890⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
