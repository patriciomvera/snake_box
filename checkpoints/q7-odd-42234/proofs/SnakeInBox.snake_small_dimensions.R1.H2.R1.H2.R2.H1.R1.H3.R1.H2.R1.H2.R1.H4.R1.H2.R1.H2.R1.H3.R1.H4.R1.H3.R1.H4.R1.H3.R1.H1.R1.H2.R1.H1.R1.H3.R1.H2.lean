import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 68726792429613) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 3457381) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399648923) (lf 16643981414) (lf 103916399648923) (lf 103916399648923)) (lf 1531272257522401300)) (node (node (lf 1433735) (lf 843831) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 15301640197) (lf 128105521225897) (lf 128105521225897)) (lf 12819325103) (lf 1558296054712582170)) (node (node (lf 10671546515) (lf 3326221) (lf 10671546515) (lf 10671546515)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 14967070879)) (node (node (lf 12684861595) (lf 3408183) (lf 12684861595) (lf 12684861595)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 66527500754985))) (node (node (node (lf 73733) (lf 9298240007368016167084) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3342703) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 14967054535)) (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 10200743943) (lf 58827831861283) (lf 58827831861283)) (lf 12953575601) (lf 53332555816989)) (node (node (lf 101715094462613) (lf 3424537) (lf 101715094462613) (lf 101715094462613)) (node (lf 62126769446957) (lf 92369177608216) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614661) (lf 15101321433)) (node (node (lf 4228112407) (lf 3391811) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 138550948364346) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 136904835899561))) (node (node (node (lf 1122313) (lf 16175194319) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3219847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665325) (lf 48933972287513)) (node (node (lf 46730922074131) (lf 2040001) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 139103053766869)) (node (node (lf 50029859659795) (lf 3522851) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170915) (lf 100066832859176) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443753096) (lf 1603340847951945764)) (node (node (lf 53328528793625) (lf 3244363) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 1630362445917274154))) (node (node (node (lf 1286277) (lf 13577312604388730732592) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 12080021509) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244535) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 3326211) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 981871590655615122) (lf 3195179) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 109963242962996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 1062975421309026468)) (node (node (lf 2617548835) (lf 3391835) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609772716176) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873069) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3408231) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911211163) (lf 138554169589866) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829)) (node (node (lf 1695919) (lf 16712016089) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 15704342533) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 927851487757353094) (lf 53332690018385)) (node (node (lf 14832378013) (lf 3440955) (lf 14832378013) (lf 14832378013)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (lf 14832738507) (lf 62129454227497))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3457393) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860061) (lf 14161600663)) (node (node (lf 10403094675) (lf 139104060407996) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 101715094446217) (lf 3162395) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 15101272225)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 132506789159081))) (node (node (node (lf 79791760605864921497911300) (lf 1080995317913600174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3441021) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 66526963769369)) (node (node (lf 29139004497941) (lf 16980582625) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 123709890928845)) (node (node (lf 10404368998033204142098) (lf 3309861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388627) (lf 116559507521576) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 130307766132963)) (node (node (lf 53330676293657) (lf 3440973) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719529) (lf 119860995244116) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 16175194289) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 12482723845) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 1286173) (lf 3391789) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 7449927719)) (node (node (lf 11476967587) (lf 3318163) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405433594024) (lf 15033221216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14295916691) (lf 62129722712109)))) (node (node (node (node (lf 1204359) (lf 139104127639757) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3359083) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844155546) (lf 990910679573217476)) (node (node (lf 270353) (lf 136904768684216) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 16643981317) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35737953509409) (lf 999920078253867162)) (node (node (lf 84626873552489231146975240) (lf 3195157) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781505959783715651750) (lf 15704342545) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729796874309) (lf 53332555735073)) (node (node (lf 8117414157133615939732) (lf 3309887) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 828762948696850582) (lf 116560715481146) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 66528037642313))) (node (node (node (lf 73735) (lf 62129856897103) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 118761350283414)) (node (node (lf 12013723795) (lf 16040845503) (lf 12013723795) (lf 12013723795)) (node (lf 129205167038635) (lf 12482723847) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 7969822190145161576596) (lf 3440925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 123155503644696) (lf 106114751766697) (lf 106114751766697)) (lf 114912455598217) (lf 15369789603)) (node (node (lf 12819095707) (lf 3375433) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 1080992018976014504))) (node (node (node (lf 7379454313395251101828) (lf 62129856716849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800901554310) (lf 3383707) (lf 819750800901554310) (lf 819750800901554310)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 83417800140907063963435012) (lf 1135043461647171776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 11275124776) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 123705863954585) (lf 3342673) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297257) (lf 128657088397396) (lf 136901614297257) (lf 136901614297257)) (lf 101553310987325458780586000) (lf 131407411962027))) (node (node (node (lf 385041) (lf 16175145169) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 13422362629) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 9150593986187708924056)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 1843423)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571364) (lf 136351522422836) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448843) (lf 1908841)) (node (node (lf 12013854883) (lf 3440993) (lf 12013854883) (lf 12013854883)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 14698569923) (lf 68726792478797)))) (node (node (node (node (lf 1597587) (lf 132507057823917) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3506539) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026805) (lf 990909030104334484)) (node (node (lf 1319057) (lf 208915598770236) (lf 1319057) (lf 1319057)) (node (lf 32438613270563) (lf 139271) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 1810525)) (node (node (lf 84628054252200188107210760) (lf 3162391) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737416622121) (lf 16643981329) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 12986944728738600452128)) (node (node (lf 6375612447) (lf 3473729) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 12483084346) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 136905372803301))) (node (node (node (lf 1122439) (lf 13503516619794991923246) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 3473785) (lf 56628540153895) (lf 56628540153895)) (lf 95509714816837451367415836) (lf 53332287332425)) (node (node (lf 7748434236364146507923) (lf 2072801) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167022243) (lf 13422362631) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 123709890977997)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 131951596797976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 14966841503) (lf 3490121) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 119860189937736) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 61030211084363))) (node (node (node (lf 9887797121271134814212) (lf 13577312605488510992464) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 1089553) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401632412) (lf 15101272217)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 120407194820755) (lf 3457321) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387141674337476644) (lf 138549740404776) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 8265006124671624773776) (lf 3473749) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101716973658265) (lf 123159932829786) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 1071986469458690218))) (node (node (node (lf 1302673) (lf 1728691) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 14630469637) (lf 101716705222821) (lf 101716705222821)) (lf 12953575583) (lf 52232909840411)) (node (node (lf 100615985504407) (lf 3195149) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 14967070927)) (node (node (lf 6241624093) (lf 3424565) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 57731273498665)) (node (node (lf 8338730055520019054755) (lf 3539297) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1414164371881811994) (lf 136354743648356) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 48933972254741) (lf 62129722662957))))) (node (node (node (node (node (lf 548871) (lf 110016824868412175078228012) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 3506533) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399583387) (lf 16912449638) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545656852)) (node (node (lf 1695879) (lf 2039929) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 15301910628) (lf 128104984289417) (lf 128104984289417)) (lf 12819325087) (lf 122610379350219)) (node (node (lf 12282159251) (lf 3162383) (lf 12282159251) (lf 12282159251)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 13490512067) (lf 1827023)) (node (node (lf 14832345243) (lf 3424567) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091735) (lf 12214648886) (lf 105015777091735) (lf 105015777091735)) (lf 100344827939109294114947140) (lf 57731273269289))) (node (node (node (lf 172037) (lf 8855504637150434525356) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3375473) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 14967054487)) (node (node (lf 1812111379) (lf 16980484317) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 10201653272) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12953559225) (lf 51133398294605)) (node (node (lf 119307280507029) (lf 3473689) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446953) (lf 98966247473176) (lf 62126769446953) (lf 62126769446953)) (lf 119310502125765) (lf 15101321425)) (node (node (lf 6375596055) (lf 3457347) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 128108474212521))) (node (node (node (lf 40134926082057) (lf 16175194287) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 3375485) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 66526426865689)) (node (node (lf 29139004465171) (lf 1974497) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 50031738740763) (lf 3178789) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 102265856147496) (lf 12148170899) (lf 12148170899)) (lf 1663051) (lf 1603338648727093284)) (node (node (lf 53330676293663) (lf 3293515) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412365) (lf 1630363545428901930))) (node (node (node (lf 1417349) (lf 16175194349) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 12080685108) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244527) (lf 136904298930389)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 981886983952629915) (lf 3244331) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973740181) (lf 116560312827956) (lf 101716973740181) (lf 101716973740181)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 3440987) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 1745107) (lf 62129722712165)))) (node (node (node (node (lf 1204357) (lf 139104127639781) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3424615) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 16712016057) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 15704563818) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 122610245066955)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 53332690018337)) (node (node (lf 12684861589) (lf 3522875) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 66527500738633))) (node (node (node (lf 1220741) (lf 62129856929895) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221977645) (lf 14966907031)) (node (node (lf 12013707411) (lf 1958111) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 68725987057749)) (node (node (lf 119307280490633) (lf 3244315) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 109961363914776) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 12819112095) (lf 3342661) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136281) (lf 125357211287616) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 110512261243017) (lf 1974385) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 3473789) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138605) (lf 66526426767385)) (node (node (lf 46731190542357) (lf 16980582593) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 87421711769747) (lf 3326245) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 119858042454056) (lf 12550824099) (lf 12550824099)) (lf 50033081278531) (lf 128108474425541)) (node (node (lf 87045020344130017658339344) (lf 3178833) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719513) (lf 123159530176596) (lf 106115288719513) (lf 106115288719513)) (lf 62127843418185) (lf 130307900334283))) (node (node (node (lf 1679533) (lf 16175177961) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 12483338298) (lf 101716168335525) (lf 101716168335525)) (lf 11732412989545260630046) (lf 136903762026649)) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 15101321435)) (node (node (lf 2214830107) (lf 3440941) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 12080431156) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398221003) (lf 61029808136231)) (node (node (lf 12013838499) (lf 3342687) (lf 12013838499) (lf 12013838499)) (node (lf 9150449853405433495704) (lf 128657893703776) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1794259) (lf 68726792478821)))) (node (node (node (node (lf 1335431) (lf 139104127639725) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3391851) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 846779546229620890) (lf 8117540287063797563540)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 16644087928) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 999920078253801626)) (node (node (lf 84628054144109948558278664) (lf 3227925) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1450033) (lf 15704662122) (lf 1450033) (lf 1450033)) (lf 44535120437257) (lf 53332287299617)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 119859250413626) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 66528037642281))) (node (node (node (lf 188423) (lf 62129856897071) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 122060287819926)) (node (node (lf 14161207443) (lf 15973728446) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 12483354682) (lf 102816082649251) (lf 102816082649251)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 3490077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 125354526933016) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 15772442819)) (node (node (lf 14966579355) (lf 3408201) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 136352327729216) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 1117020815994978472))) (node (node (node (lf 237585) (lf 62129722695761) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 1105925) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 14564368537)) (node (node (lf 83418980732527781374738436) (lf 3162371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 15704580202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 120407060603027) (lf 3375401) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 128654135607336) (lf 33538930286629) (lf 33538930286629)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 106113677893785) (lf 3375445) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297241) (lf 131955623329876) (lf 136901614297241) (lf 136901614297241)) (lf 101553901283135817486237712) (lf 131407411765419))) (node (node (node (lf 647185) (lf 8892402629997261095088) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 13422862408) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 1794139)) (node (node (lf 10256632915856606773254) (lf 3211529) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3154468903) (lf 12483436602) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 15101321375)) (node (node (lf 6241394717) (lf 3309873) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571348) (lf 138550545711156) (lf 846777897163571348) (lf 846777897163571348)) (lf 5167996997) (lf 62129454243941)) (node (node (lf 15235080355) (lf 3473761) (lf 15235080355) (lf 15235080355)) (node (lf 34638576050203) (lf 15301656676) (lf 34638576050203) (lf 34638576050203)) (lf 14698569875) (lf 68726792478765)))) (node (node (node (node (lf 1597603) (lf 139104127590605) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3539307) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026797) (lf 990910679573102740)) (node (node (lf 1450129) (lf 208915598639164) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 1187847) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 53332555817045)) (node (node (lf 84628054252200188107194376) (lf 3227927) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446959) (lf 16644186232) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527523827993837576) (lf 12986944728738332016672)) (node (node (lf 2080595991) (lf 3506497) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 132506789388489))) (node (node (node (lf 1237127) (lf 16175194347) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187765) (lf 66526963769429)) (node (node (lf 1220629) (lf 2072769) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161633475) (lf 139103322218715)) (node (node (lf 32437673631771) (lf 3359011) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 136349643374616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 8191210140627843104918) (lf 3539273) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 123158724870216) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 59930564976683))) (node (node (node (lf 1286289) (lf 13577312605488510992432) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 1187973) (lf 57727649128485) (lf 57727649128485)) (lf 9298010295745849426076) (lf 16711885001)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 120409073901723) (lf 3506473) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387141674337476628) (lf 100067638165556) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206375243971) (lf 1062977070778040516)) (node (node (lf 8265006124671624741008) (lf 3490133) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614280873) (lf 125358956118106) (lf 136901614280873) (lf 136901614280873)) (lf 8265082710607389065360) (lf 1071986469458493610))) (node (node (node (lf 1433745) (lf 15168323762) (lf 1433745) (lf 1433745)) (node (lf 101716168319113) (lf 14630821978) (lf 101716168319113) (lf 101716168319113)) (lf 105015911309487) (lf 1558297154291458122)) (node (node (lf 10671562903) (lf 3244301) (lf 10671562903) (lf 10671562903)) (node (lf 91277957943850287122169894) (lf 13422960712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630151012419) (lf 1827035)) (node (node (lf 85837127663781805736280084) (lf 3473717) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 66528037642343)) (node (node (lf 1351717) (lf 3375461) (lf 1351717) (lf 1351717)) (node (lf 1414163272302936090) (lf 138553766936676) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 51132995510293) (lf 68727060930637))))) (node (node (node (node (node (lf 548883) (lf 132507057873125) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3539301) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276715) (lf 131957099724906) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429617172)) (node (node (lf 1433759) (lf 8121032761) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 835589) (lf 128105521160329) (lf 128105521160329)) (lf 12819292335) (lf 122610379350171)) (node (node (lf 12282224791) (lf 3211535) (lf 12282224791) (lf 12282224791)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 13893181639) (lf 1826975)) (node (node (lf 10805813397) (lf 3359035) (lf 10805813397) (lf 10805813397)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 66528037642341))) (node (node (node (lf 303109) (lf 9298240007368015970476) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3408241) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860085) (lf 14564253847)) (node (node (lf 1812127763) (lf 16980484285) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 11274616839) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 68725718605909)) (node (node (lf 119307280507017) (lf 3490073) (lf 119307280507017) (lf 119307280507017)) (node (lf 91880723694654925561987088) (lf 100065759117336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 15101305049)) (node (node (lf 6375858207) (lf 3490115) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 136905372803273))) (node (node (node (lf 79790579942186610048679940) (lf 16040943823) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3391869) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 66526963769417)) (node (node (lf 46731190509587) (lf 1974465) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 50031738707987) (lf 3195173) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550856883) (lf 105564391079976) (lf 12550856883) (lf 12550856883)) (lf 50033081294923) (lf 1603340847750348836)) (node (node (lf 35736342732825) (lf 3342667) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974297) (lf 136352864600136) (lf 101717107974297) (lf 101717107974297)) (lf 53331750412361) (lf 131407546245347))) (node (node (node (lf 1679493) (lf 16175194345) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 12214255621) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244511) (lf 123709622493337)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1576312102422429726)) (node (node (lf 981886983818403986) (lf 3260715) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996995733) (lf 119858847760436) (lf 103915996995733) (lf 103915996995733)) (lf 129207314768067) (lf 7449944167)) (node (node (lf 1306066984232058915) (lf 3490139) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 14698586323) (lf 68727060930667)))) (node (node (node (node (lf 1335429) (lf 130307900350669) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3457383) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221098) (lf 138554572243056) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307415701)) (node (node (lf 1187857) (lf 16711884985) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 16107044869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356228145) (lf 999920078253867210)) (node (node (lf 48930482233365) (lf 3326223) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452263) (lf 835601) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552530086) (lf 105565599039546) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 66527500738601))) (node (node (node (lf 1351813) (lf 62129856929871) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3506545) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738221977629) (lf 122060287918278)) (node (node (lf 14161191059) (lf 1958079) (lf 14161191059) (lf 14161191059)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 1450199766641705027) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 116558433779736) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013061) (lf 15772459235)) (node (node (lf 14966595743) (lf 3162439) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542185) (lf 12885737536) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 1117024664621449416))) (node (node (node (lf 6198790635083801870468) (lf 62129856946257) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 3506557) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557138589) (lf 15101272277)) (node (node (lf 46732801155093) (lf 16712081601) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 835591) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 123156577386536) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 87046200935750735069642768) (lf 3211601) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184567) (lf 125358553464916) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 130307900334251))) (node (node (node (lf 918828892453732484) (lf 16175177937) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 12885426181) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405495) (lf 136904298930329)) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3522863) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 128654940913716) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398212802) (lf 6912794663)) (node (node (lf 15235063971) (lf 3375457) (lf 15235063971) (lf 15235063971)) (node (lf 9150449853405299277976) (lf 131956428636256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1728707) (lf 59930565189709)))) (node (node (node (node (lf 1597575) (lf 139104396091621) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (lf 855786745484361882) (lf 990910679573217428)) (node (node (lf 663569) (lf 68726792364093) (lf 663569) (lf 663569)) (node (lf 32438747504683) (lf 16912449541) (lf 32438747504683) (lf 32438747504683)) (lf 11806208975238779568160) (lf 990912328639266970)) (node (node (lf 84628054252200188107210772) (lf 3277077) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416622125) (lf 16107044881) (lf 35737416622125) (lf 35737416622125)) (lf 57729259970569) (lf 12986944728738600517712)) (node (node (lf 2214846491) (lf 3408193) (lf 2214846491) (lf 2214846491)) (node (lf 855784546461073558) (lf 123157785346106) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 62129453998121))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 3424633) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 122059885166742)) (node (node (lf 12013756563) (lf 2072825) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715875) (lf 12885426183) (lf 129204361715875) (lf 129204361715875)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 3522845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 10201382936) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 15772442787)) (node (node (lf 12819095703) (lf 3424585) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 1117024664621220008))) (node (node (node (lf 368657) (lf 62129722499121) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 1106053) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697964) (lf 15101272265)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 120409073885339) (lf 3408169) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638464533) (lf 131952670539816) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 7084274890716363292816) (lf 3391829) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288703145) (lf 136353669906516) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573321) (lf 129207851638955))) (node (node (node (lf 647199) (lf 1859795) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 14227767301) (lf 128105521160359) (lf 128105521160359)) (lf 12953575607) (lf 52233044189259)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 12885426193) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 15101321423)) (node (node (lf 4093878293) (lf 3375413) (lf 4093878293) (lf 4093878293)) (node (lf 828761849185206420) (lf 102266795671606) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497035) (lf 66527500755045)) (node (node (lf 12013887651) (lf 3490145) (lf 12013887651) (lf 12013887651)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 68727060930661)))) (node (node (node (node (lf 873787397950718084) (lf 139104127590573) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3309933) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026781) (lf 14967054547)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 58827026554915) (lf 1105937) (lf 58827026554915) (lf 58827026554915)) (lf 12953575613) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 3326231) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 16912449553) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877768) (lf 12986944727638820388896)) (node (node (lf 4228112411) (lf 3522881) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 131953878499386) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 132506789388457))) (node (node (node (lf 1368199) (lf 132507192090831) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3539321) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187757) (lf 53332287332377)) (node (node (lf 15944596496403) (lf 2040049) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 123709890977949)) (node (node (lf 50029859676187) (lf 3391779) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282405043) (lf 138548666662936) (lf 12282405043) (lf 12282405043)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 1318945) (lf 3162443) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 125357748158536) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 1630363545496281162))) (node (node (node (lf 1417361) (lf 13577312605488510795824) (lf 1417361) (lf 1417361)) (node (lf 57727649128457) (lf 10201636888) (lf 57727649128457) (lf 57727649128457)) (lf 9298023808193998979228) (lf 14564270233)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 120409073868947) (lf 3522857) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387139475112755220) (lf 102266661453876) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129207314784459) (lf 1062977070778040484)) (node (node (lf 8265006124671490523280) (lf 3539285) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614280857) (lf 14630568026) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609906966672) (lf 1062978719843958954))) (node (node (node (lf 1695889) (lf 991335) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 15033171973) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 1558297154291458074)) (node (node (lf 12282175639) (lf 3260685) (lf 12282175639) (lf 12282175639)) (node (lf 11879702699) (lf 14227767313) (lf 11879702699) (lf 11879702699)) (lf 12027628456416746422278) (lf 14967070879)) (node (node (lf 10805813403) (lf 3506485) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 62129454243913)) (node (node (lf 29139809902627) (lf 3391845) (lf 29139809902627) (lf 29139809902627)) (node (lf 1414164371814563866) (lf 15704342630) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1531274456747122756) (lf 68727060930605))))) (node (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3359079) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 136355146301546) (lf 105015911276699) (lf 105015911276699)) (lf 121510330785941)) (node (node (lf 1695903) (lf 1693419987324829752) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 1089638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819292319) (lf 121510733439131)) (node (node (lf 6715326495144419672198) (lf 3244303) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 13893165251) (lf 1843297)) (node (node (lf 12684894365) (lf 3391803) (lf 12684894365) (lf 12684894365)) (node (lf 105015642841239) (lf 131953610063926) (lf 105015642841239) (lf 105015642841239)) (lf 13758980293) (lf 62129454227529))) (node (node (node (lf 565253) (lf 9298240007367613317292) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3441009) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860077) (lf 14967005335)) (node (node (lf 10134659219) (lf 16980353213) (lf 10134659219) (lf 10134659219)) (node (lf 96218878664867) (lf 11275395112) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 51133398294557)) (node (node (lf 119309428007063) (lf 3522841) (lf 119309428007063) (lf 119309428007063)) (node (lf 91882494582086001678942224) (lf 102264782405656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 15101304993)) (node (node (lf 10805829787) (lf 3178821) (lf 10805829787) (lf 10805829787)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 136905372803241))) (node (node (node (lf 79791760533807327459983364) (lf 16040943791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 3416479) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 53332287234073)) (node (node (lf 46732801122323) (lf 1843393) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 139103053766813)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388643) (lf 109962437656616) (lf 12282388643) (lf 12282388643)) (lf 50032947060803) (lf 13134568226422339960868)) (node (node (lf 53330676293661) (lf 3375437) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192783) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 16175194321) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 12214902838) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211759) (lf 136903762026697)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 15101321435)) (node (node (lf 981886983952621714) (lf 3309867) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (lf 981897982156300482) (lf 7449927751)) (node (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (node (lf 7084382990303170461848) (lf 125359358771296) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14295916739) (lf 62129722712141)))) (node (node (node (node (lf 1597573) (lf 130307900350637) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3539303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221082) (lf 138555109113976) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253)) (node (node (lf 139273) (lf 136904835801273) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 16107217008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738222010401) (lf 8191345281055680184474)) (node (node (lf 31338296188937) (lf 3178773) (lf 31338296188937) (lf 31338296188937)) (node (lf 16040583343) (lf 1187942) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 53332555800609)) (node (node (lf 14832607389) (lf 3277119) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552530070) (lf 109963645616186) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277) (lf 57731139051561))) (node (node (node (lf 1613957) (lf 62129856929839) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3539313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311925) (lf 122060287918230)) (node (node (lf 10403111059) (lf 1827007) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 7969714099905612644488) (lf 3391773) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 15369789635)) (node (node (lf 10671579287) (lf 3227975) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542169) (lf 128655746220096) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 1117024664621449384))) (node (node (node (lf 7379382255801213173892) (lf 62129856946225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 3539325) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100905971885) (lf 14564368585)) (node (node (lf 46732801187861) (lf 16711950529) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 1106022) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 125355600674856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 106113677910169) (lf 3244369) (lf 106113677910169) (lf 106113677910169)) (node (lf 101717107875993) (lf 14227914836) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 131407411962059))) (node (node (node (lf 253969) (lf 16175177905) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 12885991488) (lf 128104447402149) (lf 128104447402149)) (lf 12953575611) (lf 136903761928345)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 12215001142) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 15101321423)) (node (node (lf 4093878299) (lf 3178801) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 11476983971) (lf 3408225) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 1728659) (lf 59930565189677)))) (node (node (node (node (lf 1335443) (lf 132507057823949) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 972894631594852500)) (node (node (lf 1187977) (lf 208915598770268) (lf 1187977) (lf 1187977)) (node (lf 58827026571307) (lf 16912523388) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238779502624) (lf 999919527894007962)) (node (node (lf 84628054252196339615170568) (lf 3326229) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695688749) (lf 16107315312) (lf 62125695688749) (lf 62125695688749)) (lf 57729796874249) (lf 12986944728738600517664)) (node (node (lf 4228128799) (lf 3440961) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 66527500509225))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 1777753)) (node (node (lf 14161240211) (lf 2072817) (lf 14161240211) (lf 14161240211)) (node (lf 129205167055019) (lf 12886007872) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 3211553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7084346957107568115856) (lf 128653061865496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 1053967672365564066)) (node (node (lf 14966579351) (lf 3457353) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119897) (lf 116561655005256) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 1925227))) (node (node (node (lf 630801) (lf 62129454063665) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 1187845) (lf 22542605918217) (lf 22542605918217)) (lf 9298023808194401697948) (lf 16711950553)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 102815008776339) (lf 3424553) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 8264866511433774596240) (lf 3424597) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184565) (lf 138552693194836) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595529) (lf 1071986469458690250))) (node (node (node (lf 9961593105864873607174) (lf 1859763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 14228168788) (lf 128104447402121) (lf 128104447402121)) (lf 12953575599) (lf 52233044189211)) (node (node (lf 10268893331) (lf 3178765) (lf 10268893331) (lf 10268893331)) (node (lf 4228243495) (lf 12886089792) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 15101321375)) (node (node (lf 6241361941) (lf 3391797) (lf 6241361941) (lf 6241361941)) (node (lf 846776247694688404) (lf 105565330604086) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436448837) (lf 57731273498697)) (node (node (lf 15235113123) (lf 3514795) (lf 15235113123) (lf 15235113123)) (node (lf 1414164371881812010) (lf 131956697071716) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 51133264076821) (lf 62129722662989)))) (node (node (node (node (lf 1089541) (lf 9298240007368016167116) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3285391) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311931) (lf 14564352151)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 1187975) (lf 58827831894059) (lf 58827831894059)) (lf 12953575609) (lf 68725987057755)) (node (node (lf 84122774184073) (lf 3408153) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 16912621692) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485861384) (lf 15101321437)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (lf 6376005711) (lf 136904835899593))) (node (node (node (lf 1630343) (lf 132507192090799) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3187075) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187741) (lf 66526426865737)) (node (node (lf 29138736029715) (lf 2040033) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 14228185172) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 121510733455565)) (node (node (lf 50031738724379) (lf 3424547) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 98967321215016) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443769480) (lf 1603340847951945796)) (node (node (lf 35736342749209) (lf 3195211) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279021593) (lf 13422608456) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 1630363545496281130))) (node (node (node (lf 1679505) (lf 13577312605488242360368) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 11275378728) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 16711884953)) (node (node (lf 117110136283283) (lf 3293443) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 1826911)) (node (node (lf 837756402579759250) (lf 3162411) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387141674136010772) (lf 105565196386356) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 120410416439491) (lf 1044961022799544484)) (node (node (lf 1335331) (lf 3359067) (lf 1335331) (lf 1335331)) (node (lf 106115288604825) (lf 128657491050586) (lf 106115288604825) (lf 106115288604825)) (lf 8855446076609906933904) (lf 1071985919098699946))) (node (node (node (lf 1302663) (lf 991287) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 15033475168) (lf 128104447385737) (lf 128104447385737)) (lf 12819325111) (lf 12765570287955624935450)) (node (node (lf 100615985488019) (lf 3293453) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 14228267092) (lf 11879702695) (lf 11879702695)) (lf 12027736546106338197510) (lf 14967070927)) (node (node (lf 10537361557) (lf 3522869) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (lf 7315497029) (lf 62129454243881)) (node (node (lf 55528088969251) (lf 3424613) (lf 55528088969251) (lf 55528088969251)) (node (lf 105016045559987) (lf 16107044966) (lf 105016045559987) (lf 105016045559987)) (lf 1531274456747122708) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc6e3c87b1b8a00640ae8697082a1f4c2b44dc580fa01ec54f8a5b187e21226e1cdc315de21fc58d4dc380b6017c45386dd0db217946d588b310f634c403e807b153e296c45e8cb710921f4461f80af082937063e882bc9b7f026404b83dd0cd636d267cc1fb0e81291667c8a449b7b109444d4dbb8ef62c3a472c8e5148a225a6dcc89b0416293c4bf83589b6f0cfc2074db581ca04da6d9c717113636c665689ee9b5f026404b80fd1b5b0f4c09a4dab80be016c37886fb0db236a645a8d309b4f173c32287149b4302ec6d048eb91d627d26d2c0df06ed368e07e8ca89b43130430b4d9f9b0e21ea6cec20b0e81366e3e884149b331f8439f49af935e01da6cbc65b1121365631e81c90e2d364e066835c9b2318e42e78714930728dc4c14a0b946e282a6c7c20b06b2323463e4d8d81fa04d26c5c05b14b603f408180ea91d735bc4758a2c9b13017452d81eb0451361e00b80190e6d333e25c84b50a7528d66678a349b0b082c3a14d83864609926c0c07900b602dc0b04d7f8646216a6bec4d10bf935ee2f9815e9af30f441c84cef839233ba6bbc5690d2d267639b887a91db23b44ce4d759976227a611cc2313fd35ce1e3833d06e135c62e788589adf173c4304d6d91022c3a6b5c255092535a6267873e9acf1aac44b4d658d5a17fa6b1c7e10d3222a26b0c699098218626afc7eb1131357619e8d3c9ab70d041a1801c8fdb1fb4269873e9ab302ec1ba4d579536295c04680c1019630f26aac41706e1354e0e280c90229235e52088d69aa3072424d4905920a01da6a7c2cd0592126a6a6c65b15f613446a5c65115fd35260e184690931351e1ed82909a8b03241ad4d4390fa2c6a6a0c419092934fe1d8841906b123de47b80589a7b21fc5774d3b913634e652488e712f20d6a69bc0cd0bfd34d63c58d3389a21cfa46ac42f06b5234e46a88d29a632c6c697c87d161d34b6066835a9a571344694c73f140217f265ac5eb1969349e14d82a10cfa19ec09f81450a9e152461e49bd947e26f222bc4b10b0e13ca22ac45700ce1152692c5e50d21348e05881069a4316442c6875a9a3f17ac2f186da9a3b0f241c64d1b8b2613b268cc65b0cae2eea68bc59309e534466888d17168e1e245de4d178f2a1e1c5a74d159a2a2d545a3877d16a1345668a87950f062ffa68acbc30efe2efa688cd1117ed344e1d98043023534465e1878f16a9343e2f586970d1a18d405786c702bd31263638c489a1b21d430b4ca98ca632a2685c46109293426122828c9a0f091c1c84d0590f20e3a4dbca2b136d340e3778d018a0a18ca67fc7e10eb533f6118839099bb1dc43cf8cdc99f7197c4484cf9948e255267bc32304cd337666e8a8099eb1cb43ec4cf38e5a21ea658c22506e1243601380231961238e03b88e3121933c621283f899df173c38d4ced90ee1f62665c5eb19953346668860499d7275452389ee99d30f1c4484ce7895e1422672c15d0829338e40b806c99c328f4131895d91da25724abca3712ad337e66d889a99bb009c0128742994f11d46534cdb984625e265dcc2313ad11b62368cba99b30d1423f840e99af10946444cd592ee247a669c30b011533464eb871d199f239c4f84ccd932a25de523897699971b9c31749fd948e27f2664ca3b124b27dc4924cc791ce28d2494ca3f1251331651a8a37132d330e3d58c8e998317ac37d8690997f1fd43b98740997b11142074cbb868a0e3a65cc4eb00d932de19e83c7071d256620f889a91d323a44ac4cb58df2158c34b4cb3903a01b2658c6ab0c0932be5198cad948e2912655c651112132a62f18630994f0cf41e0838e994b178c32686f10c5d328e2f286b70d2125fe476897e9943291c4bb835c993f0cf41e18390993b23ac4ed4c9b8c0228065008a2b13b132661ae8c9793b632564fb897c992726cc648ca4713a9323e1ed8890991b313c4bd4c8b8df618d2644c69f113526161a4834700392546518895091df23bc4c24c8789d215024dcc8eb137126be4838a31135d32162f1864f0c61317e62f897699070cf41e3839092cb24b450f8964990310941ac4c7f92ea281e5288a0698fb13443a14c7b831e1b642c485970fb931e62f186510c5d31de17682a298eb26f451f89a698e71d7c3ae8595103201b2638c75f0eba16542764c6f85721f7a636c7e30f7d31ae3f587bc98d3290c508ca511421319e2c582db00d931965038a5112a5318e43c84010d213186398887a98bf291c5194c5d966203345b34a0d9456283262dc0bb0bfd31661ac8c5783f61d8262ac4830e0a22ca629c18f081d31460ae8690989f23a45004c4d8ec21d6c3d08228987700241068c3a989717cc2f8801c98931b140364c4786960d3400e4c458fb21f7c173858b00d9241648288f980b2236646c88f8988720ac5f448d391a60022620c7330aca1f7261fc7330e6a007261ec009187701644698a3f11ed30e64818a3f139530de409881100d930d62b18c338dfe1a32618c33f0876103a617c7f5185b10bc44c4c2b89a22eea280c5010abe12fa614c00900ee235c5208904984f241403b4c25827202ec05c4c2391ce2922610c4b509621f5a60fc0fd0c61307610b83749837039430b4c1987622dda60bc39f074a2d7a60acc1317f230043b98c0a9827304c5f9877b17ed304e3ba878517fd30460af800b00d9) (q (ReplayFast.packedGroup 6 0x2742f045db813a176a2eec09d0bb903a601580e881db00ac07640eb805603aa077c02b01dd0cde04d83368677026c19d41d5813207520edc09903b5013601c804c83bb02640ee404f8072013a63bc2c318ed075e04c81d6820f00ec083424f807a093a276c02f09d90ce604d833883b302640ec4251807a0942126c03d049913ce01784f289df00bc27744f5805e13d2117c02d045d08ae016822a845b00b41164229805a08a272bc0991cad39c60158e709bff161c6ff4457805e115a74fc7a111213a7610b822105793a6e0e483af09293a660c786dd1d2f01ac22e4e95809604d2749c5630d193a462b187dc942f28ac50b4e8f8caa18b2746c04b026d3a2e4408bce92f328dc4bc4a13948e284a744c80d0fae161c3ad4e87900e20240364e8585621032481c90300ed3a0e16d82bc9d031ac421b889a9cff032421b835a91ff01644f488fe9cfb1f9444c4e7b8d3e2f2273cc313052139de38d8a29945228ac4f94e4b9c96216246bc8d7001139d634c868c92e31a7c62348d9864a016446c897099db33b420649a9946226a2739c2b7081939c6054817f01dd39be025812c9cdb07c40f7840c9cd721dc3968731057a1032734c69f112d399e16b840c9ccb20a44594c398ba630e403b4e6385721032730c5030c61397e3f28bd09cbb140c3164e5b8df622ca72cc5eb10f5395626084f71ca9395e0d3817d03ad39562e085389c9f393c4608bd49ca7141c3164e518ac212fa727c87d179d393642d8e4b913239266568a249c8f139c3ad4ce3882a10340c08c4490432064671481f903e01ac4104d9f816e367a722c32500ee240c4b749ad947e26b2721c7891afd39060348067104538fe0da81b918f138f636886cf00d909ee13e827b0a8138ee251849d071938e6034806b08a538de1e980fd1c7204d42958e369c7306140ec81ad035634143174e378c6218cc43c88af071d38d62e7882b0efa1f9442c4e3386ea0dc40c580ea9c632e6c20f8bae98e331c4717c02f0ebd34a631c8d289c5b08643ae4e2b87b638a65b58e2791022d6a712ca871c4722045334e2191022d024eaca4713aa17f2669c03d19a538167028bce9c3f22045bc4e1d805600bc30b4e1b8c7235f270cc20b09a237e270bc88117e538565f98e1391022e02708cb4111022d42707c5e30ca21852706ca0512fe0d6a705c881164938261058e011b39381e0da86349c0b22045bd4ddb8032006c6ed4e038d221a4c25d8568920728fc4814e01991a0d626ffc4b10ad137f65f18667177137ee459846f11a137e62fe8a010e8537de23f839499271dcc2688519192617f26fac7eb112d37ce19188609be3230457b4def8ee61cfa4ffca37098227fc39f4d5b94b62a7c6ad4c878cce321a6f6c7f509a237ae44b8de9997617f24ebca3713ad374e1a2887a9b57308c3a04d85946e27fa61fc84911651a1e6978b1b116a1a1a490ca3712411a1e34388e6930b1f5434b46879a5e2c6c6e985eb1b561a6434386b70cae2bfc317862d1b5e233c0818d8b15c62bdc58f8a5b153e261457583c7067a0dd4448887b187e12e43a681ed0e6d261621780cd075e34e46e54687963e34bc58d8dd30bd636ac02d8a5b00be1a6436e865118f218b46d7810311822bdc34380e90c2e12bc4c284ef0a4a361444846879ba617ac6d5862d00f2016c52d8a9f00fa017c19e868710f6057c61f84b91aed379e3cc88909b0b2c3c02d8a5b153e01f41e383d115d603a45738dcb0c2e29242608ce7146e321c4ff8b0b0ef236124daca3713693796396875a930b296c54f801d130a31826f1c019015e35da6f0c0b502bd261652d8a9f1309377e19e887a9a671fd46994ddd87be12926edc34f10f537666e489989baf192c6574dd5998e221a657ccaf110d374e02d805f1b52373c36c4dd1893a0dc26e7c8bf1a6137363258886990f1e7c6434dcb885e226a643c09d012e321a6e4ca2b1451371e2e785189b8b0cfc43d4dc38bc618b264aca33110d276e2ff89db192a0d6a483c90700ed347e3cb8886946b072438b8a35110d27d64fb89f4988f1f9444b46878d0e11fc473cd6d15dd1b6e00c815d1aed1a1e6d5807d00f6017c02d86db0d0e22d445e88c1117e22cc57b86d90dba21242f28b1f1b561a6454f805f00ba296c6e1840d10ee0d14623833f15de347c57583990fc2209c21784e311422924473897906b60d6405d81fb0c2e22243af4dc3953e296c3e887c910f6347c62346878db636ac02f805b16361a1c45b88c30db21b742f28dc3107622ca6e1cdc3189610326e1c07b00ba0af40fb81f510f537063f187409b0331a43df46878db636ac03d807900ba016c4598dc3081a103c34381611b02005c6e0887a8d0f1a1c0ae8dc510f5370e6258b1a9a7b136c3d64d1f90f21594620840b0d2d312e1a28d3c8db736ac03e807b153e017c02e805b14b6229c36d8879188e0cfc20088b308ba231446386d90d2e159442446db914e36ac03e805f00ba016c36d845d118a231c36e86d90bca372236dc8a7082e370c39288bf118636ac03e805f00b622cc68f86db1b8e017c02d86db00fa01ec54f8a5b18961a1c20a82b91091347e58f869900be016c44d8a4911ce27fc68f807d00f621ec6e280df0c2e13044248b170e5a2c2c60a87f50e7d370e4538dab00fa017c02d86dd0db217946e188bd1b93) (ReplayFast.packedGroup 6 0x35f468987110a3d3d6e260875e9eb31cb43ae4f579206309c48388db11ee1aa47a74f5583de0aea7a1c4191e853d4e047809304cd3d4609c86909e9f131c2fe4f4d89821d827a5caef1b5e2b8a7a4c4d10e8d25960a4896505493d1e26886049e8b196c2a04f43819a3a6c7a0cccd06b53cfe39a82af0fb13cf620c81c309293cee2118f39819e0d6a79bc015002200f279ac72d101e1d82799c0430a3d3cc63fb85cd10b13cbe1058bf88d531ab435488f89e5b325c3024f2b819a32647924f298c722e8a793c5cf0c8e1c52792c63d1a6d3c8e5868acd12093c863c08bf29e3f178c3298f1d81fa18ba78dc6530c213c662e487149e2f096c2494f158ebe1d6c17282289e2734842ed4f118646124a787c0fd071d3c362108f0b840e0d62121c26704ca07841214f0986462952783cc050b9e2f02782c7991dfe173c5ff4f038d3617fa780c323075a124a77fc79f177d237643b838e81a7034c46e89149dfb051461e4efb8b9e1472581cb03002a004400989a29df325ac5088d270f7d3bde1a3824c9deb1aa4779c4d30bf93bc677883bb07622cfa778cb45076a2d7a777c41915553bb615587da9dd7185c25786309dd32fbc34f8be29dcf1c0c38280149dcb16bc2dc853e9dc73b2c25c86309dc3118420f84929dbf2d143c48bb099c70ae46714edd8b9a171c482452d8a5a14cc4394edb93d221fc5154ed98366058276bc3bf0086099a76ac4eb0ec13b4e184830d03f13b4604485b51d9f1f7c52c82ba9d9b1e3451a4ecb807e00ec3184ec996722cd471a8b2a9d8f072438c4ec5967237cc5904ec397d61a7c5ef4ec190561ef275fc1b302bd3af63f5873e9d4f3a9c60287eb17ed38be0168e2e9d771cd475cc34110f53ade2f38eb58e6621ea759ceb31d6a19143258b309d6b2eec3248b2a9d672fbc59d864717893ac627285389d5f136c29c4c4398862faa756c7890f262fe2755c34110f607b41b84051812e0142754cea916820e8c5904ea987720e845924ea78fca1fd45fa4ea5803607d42b387de9c131ccc39a801c9a172b7c36c861095bf185c0c6861095b70d0c2f4887a95af040c1c74ad38962137c5614acf9b7a225c3fa8b68956f10943fa8ab719b62262565c34f007600f41c94ac780d2057a561c7d714b2209a55fcb8913d207bc1c64a5383d2294a55dc39707ba0f1c59c8b870392342a55bc20b19012ace3b98b50955f0dd41b982e304552aae1d68aa784160d62551c4610742124a54fc72d0bca138c54ec565097d2a5e3338a7b8f3e224252cc7d705b61f7a52ac1c90772126a529c2d704512946610872d09d6159c3eb4a4784121d02520c7191452218251fc7791c110076547801c946f29dc51f4a3194de28da515ca671461287e54b8a2a93ef29fc50f49e9952627da4f2ca8b13d1278653989e493bf298c4f049c994ba277a4e3ca871391270e54189c6937f297c4e149a594d626fa4d1ca7b1349022e52d808a9343296c4d1499394b2268201cc0290071007e00f899280a300a4028404d80520132027c029009d011e0478046808b023c0224049811e0122023c031008d01160188044809300c4024408b94aa022a00ac0150115004e009808a80230044045401d95ae007251fcabf003928de55b801c94632abc00e4a2b95be007250fcac7003927de56d801c93d32b4c00e49e5957600724f0caab0039277e551801c93932b3c00e49c7959600724e1caa7003926fe559801c934b2b0c00e49a3953e00724d0ca9d00390206040801c80ff01fc00e403f807e007201ec03d003900e601c801c9327294c00e40838106007201dc03b003901664c980588013264c004494b9326252a48ec9931239245e4c9891680ef27a403b48df93d2237a4cfc9e9138523f650f88fc91c3287c47048dd943e237246dca3111b5251e5188946923728c448d49139462244a47aca3111e9262e52089be92c329044b0494594822512488ca411221257e51f895e929b28fc4a64919947e2462499ca37126524f6523893c85a7291c16941e5948e07920bdca4702f5261e52389e092db291c4c3492f94a224ba4b5ca5113bd0bee4cf82fa9263267c498490b933e242a4b4c99f1315249e4cf8926927727dc49d490993ee24224a0c9f713c912b651584ac8b07271c2c1493f9392160a256c9a3095924f64d084ac9277269425642fb92da0bea169c96905a524d64b582d283cb24f40f24933927e0792498c94103c924be49d81e482f724bc0bd490b926a05ea484c93302f52406498817a80ef242c03b48fd921201da02cc90100b123ee47d805891c323f402c400991c2002246fc8df0011237646e800891b7236c0044c6f8e6a31ba6c7c78f1b1d34ae3bb8d2a9b3f02d46cf4de38be6378a699c77d1a651b6e2f986da9d131cb47444d53875e354a65ec33f19793a8e3bc8d9c864f024c19341cb8122072a0e6c0910399034e01180d2864b024c1924213804a084a107c025041d0846012821081e700cc0794241806a090211fc035047d090e01a824289fb00dc27e44ff806e13fa26bc02709ad135601384d48ba302542e840478042011a022c0210089174e04a85d28093008402440d180460342750c79f1b2d36be32f8dae99cf00fc6734d1b805e346a68bc02f1a2d348e01d8d228bbf02742ef4509807e1422278c02f09e1014601c80508bc3))) (q (ReplayFast.packedGroup 6 0xa3414882ff067106a6007800d00160cd453381a913c21e7c3d587a5150626fc4e3801d0fea28fc2178a7283531c8c533833520b229dc030802b0052003c006800b1ee22a0c44588bf14fe1aac31c8aa7019a297409b8133037a06a40ec88cd003a1fd42e78fe1112d3dc67b89061917e29fa7b8c00f001a002c82c8f7120c629ca7b8c00f20b229dc3558877005a01947e587e111cb23945124aa7801e003400584d10c0a27644ee8c4f12fe0d741058a5f0f4e007469989c694cf1c8c1cb800f001a002c5538a5d1c5e299c1cc8a729c5f00ac0148f70954f003c006800b075e29ce4608a308e47222419ad05914ee0d4443b800f001a002c7178a83066a0e5c44886370cb6197c32b8a73139229fc268839d075e03343558a2b146218141a288cd13ae29ac00e8a49159d0cd643b8e2f1506416453b802f0052003c006800b066a196c2a08891138e1c8c0668a5d07a6388a391d05914ee21e4007800d00162a9c4df820b06ba22044bc8a2b14920d141c08a6b0c5e36f43919076954f416453b8879001e003400583e507c20f44537842f06b625e452490610d321a9435589a314fe1b9c348902b19950cd643b8e2f1506416453b8a7309a20cd44bd897d189e3274553907314be41d444886370cae181483bc6ab14fd41d682c8a7710f2003c006800b07ca0f444e486410c0a1a6435286ab134629fc37386910cae40ac317507390ee38bc541905914ee29cc268820b1efe2a1a553ca7310ee38bc541905914ee003c006800b019a297432f889107c60f9453789bf085e363a19ac8771c5e2a0c82c8a77001e00340058335019a297432f889107c60f9453789bf085e2a9a19ac8771c5e2a0c82c8a7709a200a4007800d001600b41ad835d085e082c5188a5f119e0f841488a7f06260cd43558639003a18143fa878713b237246b74aa386462a8a838c137026606a40ec506f8a7a3eec2a04d37839234dc6758716a0db22044e3506b885e1c746d888a0a0d31eac448506390ee00bc016875f20c61e645475067944a32b4450506589a6132c61e506390ee00bc007800d00ca002c0168fcb0ebe1e7c3f087710f4229cc6b78323137d4186007800d001625644d2833f1b96277a82fc7e10fea1d84541505d8b6a1a5282dc1b10911416643c86511c39415e7ed8494a0ab142431a5053835a0762828c64d1ffd413e1068740a09b203c406806ca0970f74824c0e506e5411e227845100d9411634d8f24a087103c16c8414a08308943ae503f86461e4c42f503d8416400a81dce43207327f451250378866071424d503588fe1032819c57309a940c65838013002227da61dc2051875200621a8801113140be1e3838c8b4f00dc47c85a6a05b109435289daa05706bc08345a78b4e06960d28c26a05302fc1ad5027885e0ebc4bc83589973185430b818f19714096025853c9d9f21dc76750238026005401d50218c62407e2dc8ce6991b32347bf501d812a023c28f8af8a037029c074501998be0d6a80bc1e3058a0a9280ac785169d404e3fa8858a023290c4b5867aa01f25a4527500d8636124a696c3af1a59402e6668fc6a013149425784eea00f179435b86149b831e241058dc0a00b0254049885e9967206c65950039b0a1d02800c6cb1fff178c30a4ffd91e2011a7fdc7e30e7d3fe635185fc9fef0ed41d68bb29feb10647884ff186261292358c6610d6e17947b746af9fe21ac447b86af0ff6225a358c6b10852226a7d0c3471f413fce18f88609fe3109c7f7c7fd11313fb66d888969fd713a43ad4fe98772072424c4fe78cba3c727f2c4b11fc7161c2774fe19b621c727efcf791b793436333879f09d234343af4fdd91ea23ea7edc8ed13f13f6623189049faf1c540cc871c9e9b07ec7a64fd58bc6193c3084fd38ca618527e8c5e50d8218527e7c66f14f53f363fd88589f971d743b0879f09d93f2666d8dbc9f8f0ecc6964fc5970e2ce47b38be09f370eb41cd8f9a9f8713a430b4fc1863e1ff442d4edd812a3b72791ca851e453d0e1d78f429b5b03f432f8dac9f7f228c3464fbd92d627b2780c4191e013eee2d685dc9d7f3afc34a4fb98cce3dba7dbce0f1f3e349249cc9390d193ed67b28f5e9f6717cc1a4887a9f4f1a847d34fb188323a6a7d7c5cb0fce21627d6c3471f571cd443d4fa981d2185a7d3c13f0cf924e60d986948397072c47e89388af31c6c2bc87169f4b13047994fa39e3a2cd27d0c24b07193e7e0bf80a901d13e764b689949df700dc0188efb15713e6e5bb8f1f1651341607e8d051e393e6640588a89f2f12dc2d985089a8b202c3b04423884635127cac0450a393e4e31b863b16763e462f58f1c9f1f109c44c82c707ed3e362c285da9f17130c2fe4f89883e072424a4f8795d6004400a801313bd39ee3558e7a9f0b13a42f186169f07062409b4f8187963c3a54cc553138a016454c8008834306840cb81189eff1de43a14f7d802626fa7bdc01313d13de652689f50e2d3c663578f189eef194c07e838f19520e4c1a383490c2212bc01e4f758176383a7b9c4e90ec53dc607e81329edf13a43084f6d86b23c347b5c1fd18793da627186109ecf17ac32f8f1c9ecb031c2ff4f5f92063d7c6134f6383922c8a7b0c4f70a313d7e47b8f4f11ad1aa63548f24814b02940794f5d92fa249464e897b136e033431e804309a2) (q (ReplayFast.packedGroup 6 0x41423a3c027004a1d1a7e4c0df01ce05827bbc5e520ba349279bcceb0bfd27265718013002a00444e44ee3838e1ab438b4ecb815a03b2743c18b01d138f64158b6c9c6714cc68d4e2590f638761ba80ad186d363e19089048017002c8234ce38016408a659c00b196532e6005904c9943002c65c4c9b80163dda639c00b1e6d319e0058ce28103002c040407f801601fa01dc00b00752b2e0058aca8107002c041403d801600f2626c00b1d9500fe005803e9893002c7714c45801638f2410c00b104130ee0058e86986f002c7194c1180163122553c00b18cd2a4e0058c72951f002c626406d801601b2543c00b18891aa60058c36805b03340e4802d02361aa447980489507063c0c1841094ff16542774a778cd203a2537c4c10e7d29ae334812e94bb002c43c8a5c94c7161c2b34a5f85be0ce252ec6511d95296e0c0815e93bf1fd43a049bf85ae0aea0d2c59f0349268e7b8800b007a00ec64188c9a0da28aa391c37306ee0f6c115466d885e22822d0c4d3099630ea1b0c741148e07fc61e408b88ea00be1e4839280530cd41c7400f819a00ba006c105071d002e543800f001a002c84b808b00524184712863d14ba0f4c336408b801600340078029011628da0d4cfc91901022e31b8e1c805300a454340658646390c6f98a550b421742031c789207901863c28886805f134464d9084805b10ac10683608053003c006800b1c4a297c01483d1212d00ae1058ca0805300b40158e25005e2a0c007800d001626fc3bc90c514de00a40d4806308fe1bec86188b310522a9c860801d072a03f44e4806514fe1c8c0308417206a0c2404590b905791c8e014802f1506003c006800b132e26646638dc9110e390c54987f50e450196007800d001622fc84b402b805a3894007800d001626fc52f802b21790186007800d001626fc0e48a55092a0c8c22f8a8f21862a9c459402ba18a29bc535802b0bd638940178a830ef2297c0148a5b00c60184007800d00ca002c777897d12ee3274519888715260f4c84389c914ee03346c789e10cb617fc34c86fb0d2218bc0d78c10805b003c006800b14be00a44d188c9005900ae20c802b14c500b65358e25001e0034005887d15260f1c1e9908713be272453b90770e4500ae0d4802b005a105c1bb50c7883228fa464ce2508fe232285ed0c714c52326005806121860584007800d134600bc54189bf0ef2297c0148e252192277c85e897d12ee3274519888715260f4c84389c914ee033485285ff143e1a6c4648a7ea193002c007800d14be3894863c3c7212d42f6007800d001626fc52f8029005e2a0c71281a9041642f41e99087139229dc0668361082e103a862ca5f1c4a003c006800b079a425a861ce25035200340428105216142f6007800d0016425a849c1050729388e126830d2125297e7118a931182297a67ec0f119f93d760e4811494bf003c006800b1ee2418452f866d14b9297e006800b001e42f44ef8a5f14ee29bc014908d0e4538be078845f071d297e843800f001600347ae466d9c4a197c7174029801a002c00783971c462a4c85e89df218629bc1d683af14be29748628e2500c200ac0148487218e0e2c096866d0265431e0318029005a0a1c14687a72165431671281a91e1d430e71188c11525430600690c08cdb19b40ec50bd835200ac0168374a1771a342de87d6a173211437f88b2a1670c0419c4fe190ca22ca545c3cb01fa11b2539c0fd0cb2332a19ac30b049900be0178e23116a2a4a017ce23152600bc45e8a8e805f00bc22f90b8805f003c005800d1c462a4c42590bb138e1dc419a89bf143e3f8485e89df005e00b485987610e5a2a2c41590bf14e54306186824ca17f0c8c2178e4ca17b38940d4802b005a0f1c1ba50b3a1760cd471281a900c601943a4882510f642cc445838ca167003c0068065049a02241868305116642cc3ef50bb80c600bc032802d0ec61d7c3968824866b38941e887a111820cd285cc00b001a003c50f8fe11096388c5498e250352018c030802b005a11d423f8a6f08b229ac1bb89df185a293c4768f0114be0f443d08334a16f124c44c90b5995a2652859c68b0acd42c61268394a15f20ac42d4d458e5a3512856c71d0b3e174a855c7f51a693f86007800d00163f82854c44506ed3f863f287f51fc227943968a82a14f1a9444d50a58d4a17fa851c3232143173c42f4f0b88563c2a84fc4810819427621583590592124a84dc83b11a1426615b8414a12f21f44f44d6b9fba01124c1c3991492293c4bc898311da0d646b5837ca12b26546568dcaa1270c143ec5091856e1f7a847c2b7090210527b5c2071ed53ce62168f389a830e642308d40a11b10bc845c0cd0d5618f44ed508986121052843c6511c393d1e3208f4686bb03341ae508584161e3c63e50839a722262840c0a3028d10d621a8feea0ff179430c507d8e3a046c2e78048931b23844c64e1d8bc6387283dc6b3112d41e62558550a0ef033481650758ca6041a839c45f0dbe22ca79ec4651e79416643c9058a0c71974317505f849211c41c950598cb218ba7f0c02f005a417a7b8c9e910fa271a0d4c00d0016003c0d48f5d93d2388e43e8a86954f210c420808a83532a1c0d48a63067a388a533c0fb03b106a6005800d001e06a4391c8b5143d0d761058f5d06b90cd60318029005a) (ReplayFast.packedGroup 6 0x1aac51f88e51a62230457b88bd162e0c8c45a8b1f2242277c57183dd11221dc404c8097026a28fc1178dcf160e019404e8d6f15f61cfc26085390c5221ea89dcd31116a2c7c6e78b0715fe1aac45e8b172242230457b8a3f13be2b8c03d807900fa3e1c88c866d07ca2924031c06315cd448669889df15c6373c58386370cd619bc57f8afb0d5637b251fcd31116a44ea117cd310d0e08bc51f836522421f84454913b963e1fd48785121a27608bc1a08a3f06ce4484573833f15e62bbc69888b5117a230458f8b1715ee107c88290b5154528fe4ef8ae31a6208bc1ee8099012e197c09b422f9a6222d46988b1f117a230458b8af70fea01f403d80791f0e44ec577873900ba0e64217914315e60d2c117912115ce28fc58751219a62277c571809b012e01ec1f29120a28710bc89d8aef073234c44ef8ae30136025c03d9105149225e4777835915ce07ec1f2828703e2094289dcd3113be2b8c39c809b012e01ec03c805d00fa23041e9833d068e0d2457b8f87045e450c1c4828715ce44ec4bc8a491a62451645a88bd163e30bc58b51439a62277c5718099012e016c09a812d0cd603ba895cf550fb143760f4822a931b11144544439931a10e281ec6690c29389615c87d8991717ac6454d5b885e40f452488989a9b091c1c649df961e277c45a8d4293bf277c6278a4b161e01ec03c807d163e21f458d88bd11822c5c57b87f51a9a30bc7c34d4d91822bdc032832710f6225c6e78b0700f601e403e86ab0d3e44ac57f43279b9e2c1c0e4833f067a2bcc577841f07461184467889885df125424d82ef064d277e4ef90dd162d277e6e78b0f0ee636a458f87f513be1cfc425914111a21a1c26081fb161e04246e78b0700ca027404b8d4d20c22bfc8718afb0a721504281888b0f562b9c1058aeb1ab638928a0cb0f1182350a89fc33d0c3e21ea89ec5ef0bda2682510c4d10d56273a41cca21107144ee03d807900fa0cf41a28f871dde2bca89cc4751a3901863248060a26f0064074513587663d2a6b3cd6715fd44ce446838e85970b2c168849aa26316042bd871ca25f23e44798046a25b0ebc846512b8bca2c0a817c33d205d44a62f58dd2a24f079c11551258ff223da891c5ef10f544861288286a23f01f402f85e50bd2179c2b38c6f13412b4e2718ad2a23b10cc35a889aa2371acc26685fca233026404b805b026e04d405380eea22f0f4c4484d8f8636363a88ac7fd0642216a77bc38f1dee0e4a889c7e10fad44462f8887a98a317cc628510f843e0dda886c79519ef010c1dc8cf6a21713043ad4cff898233fa884cdcb220f32ec8525105883e2262881c8790bde03ac1bb51018862124a87fc5650d1943f6191849aa1f703f409650f986ea029c61b50f589721422879c39504ea0e3a877c15d082543b63f58740a1cf21dc1e4838e9bd727342e949cf8fea438439f40659a62273c57d865b00c9352e3f28dea939f017c03e89cf16161cb4397856916262c3c343887500f601e445e8b1721da2c1c6a586df116a1a3458f8b031c6a1a7c8734d4b917a2c5c8768b07139e2c2c587872d1626019487585cf0c6e38d451689f50e2a1aac6a550ed8cae01924e7c9cf21e13836446828e939f2c3c032865b15f6194457f90f3139d019643a868700ca2bfc30884b521da2c2c45e8b170c2a02ec260807b00f201f4587877321de1cd44d080d901be2b8c7c388c1116a2bdc58f83af0fea10bc706873ea1df43b458588bd162e2c3c3b9805f10ea1a1c0328aff0c2212d427784c116261f8c41588c1116a2bdc58f8ebd189e27f45258a25185e390c5758cc315cd43b643a868700ca2bfc30884b50c2a01f43988fb90a1226840538630919f42d424a4065a1e2233c58590f500ca2bec4e78b0e9aab1aac62349cfa1de438c8754065a1ea017c2fa88cf21ee2c2c43b809d012e017428585410a721dc444587ab09722b9c58788c1116a22fc57b8b1f160e1aac87c8995144a43b46f9882b0b9a2c4c39a89a1045601946278a4b114219b46aa4065813e2b9c58588771536023452b87410e7e3a8c0ff84cb15d6236c1b08aaf139e10cc06b806515c543e643b89fd195a1d0475188a103f6355287bc4b509e543d64678b0b21e71fd487548cf919e43c645e8b16919f233c877c8bf160d233e3968b13116a2c7c3f288cf11222c3c4158731013a026c04b807b0d5643a46238afb149615046e4875121da2b9c1e88251051543b63bf885b064637c2467c8cf21d722d458f48cf8f422b9c3cf8afb0e9a222c3b88b0f0e5a2c4c41588770fca43a458388cf15ee0c8c85f8e4d1aab355457550e99c6a1aac873ca25195a311a872c5cf09a2216481c873ea1c71aac31c8d2aa1c3313c5258896a1bf12d427750dd9a5e22f458d50db896a29fa86cc42f2105435e0728614a1ab107c5ba50d3888a0cfc20650d18fc61ef27f1cc211fc500a60148390a19f0ae43ee50c586ea0dc40c590c4a19b0cfc1b890cb8882110c03650c986821cc41ba83710eba1d7c0c58595218b0b9c0364a2191c62882515c34b069a28aa861c4812183211c45950bd87b60f74026509790ee103420a81811db141862f19060a10f1cc43b050858be61bf40ac8690a0c31944308505d8b2e063c0364d69853e1f0a3ffc7ff1ad1413657780130022005451550478e5e1cc451550238d6e)))) (q (q (ReplayFast.packedGroup 6 0x41845878aff013a265c513822f1ada2b9c03e807b00f23e1c04c8dcf160e18e42e78f4b0136010c49188e9136e14746f8832310be1dac132422f8d0e41845878ae700c62c2c03d888115de08bc19e83c71b5e02b410f824d00520e346c5845f06e6105c4608f1115ed02766978b1b00c62c2c58787a1013a2204117cae71e960ee46f8409d8ee234bc58d806316161e843439061013a26d44ab89211b9e2c1c57f8639161e2b9c2e78d6d15de3d2c19e83c71b5e010c79984cd098602b40fd821f04ce098c014831f046603c46ab8116815b0cf461b90f9002e00a204ec92115fe2c3c440809b95ce01f403d80791f0e373c58386391e96033468981c91be102661cd9134812f016c58f408d8cba150202dc22f15fe373c58380631616023458d809d00b60f5c7508afb0c72026c355806507c229244eb80ad10f5023602d809d013608bc57f8dcf160e1aac31d83e11492275c663808d18b60e5c0318b0b0132025c1ba822515ce0efc1d48ae321f62bba056c063161644f42ff821f1ab102366e78b070c76221c6dd88c5162d016e6988063161602741178dcf160e2bfc355809b073e0f8452489d7149a27d452788ed00b6087c032913d10f5016e51f8ae715ee2bfc6e78b0700ca2a6c0468a5708b6105c43d805b06ea0f74571863d039229542ff85fd0e3a1c5c24a8319063a032c2bb88f90349016e57f80631616373c583805b01760dac05685ff01d618e47e78afa88b72bfc6e78b0706e20ddc1ee80bb15c618f42ff43e19b9e2c1c1178d66873f02746988af7147e2b9c1dc83a11e95027603e807b00f23e1c1178aff1b9e2c1c3558d2f163602747928ae30cbe44641e988e6813b01f403d80791f0e08bc57f8dcf160e1aac4eb8a490cda37c204dc09d16360f8403e807b00f2027458d8d5d1f0e223c571822f15fe373c583863b0d56224c0318b0b00ca017402d83ef084a277c22d8a4913ae25e4663809b06b2221c0fd87711eb617f204dc07d00f601e47c3809b0132025c02d8397073e0ec45778af70692129407783870259223e4478d5d15d5223e1178aff076e033419383e198962bca193c425210502761178aff1b9e2c1c355807b00f201f404e8017003202ac1a680b106860d245798f8715de109444f8a4912f20c9c57180cd073a0d6a193c0631616019404c809700ba04b409783e5111e19bc1148c70813b08bc57f8dcf160e1aac0318b0b07c22b9c04e833f067a2bcc5778897149e23b4193879911990c9e6e78b07045e2bfc355809d067e2bcc44b8a4f11da0cf457783e115ce0c9c466cb171be2170e20f8aa2864f233457b832715c615f61ee8cfa813b0f845738dcf160e08bc57f86ab00c62c2c032807b00f201f47c38d89013a2b8c31e80cd0b8615f43af84c11e5a0f84573809d15c608bc57f807d00f601e47c38fc7084a2bcc1a288e68afb018c58587710f321e7c58b857d15f5170e6e78b070d56275c792409d80fa01ec03c8f87045e2bfc6e78b070d56170c57b866d149225e404e45c387c6321a04ec22f00b603bc1f0807d00f601e47c38ae715fe373c58386ab00be224c36e8099012e36bc577839b190e0f8c57b842f0cda3c2c79c835906b607f4063809d0cbe04ba04eca4d13ea2bbc0318b0b1b9e2c1c54d809d012e023452b80f1024e260c233846908c22bcc1a589a1094e235c4698c2711ee170c7d287150c722bec26e85030a713e9643c8dcf160e01ec03c807d0dbe1b843168b03096e1a321f0c22f15fe373c58386ab00b6018c585809b012e01ec03c807d0f4228fc7c380ef211a2bdc1f0829103f6225c524897921c23e9457150e1819a364c1af839d084a2bbc1a28af2a11b01f403d8079147e3e1c0318b0b0f4208bc57f8dcf160e10bc6168a4912f243841cb83e5211a2b8a870c09b0132025c148828f03f60d7c1ac80cd07322b8c577838902593e9651f83e5190f197c88c422f9a5e2c6c3438e0f1a5e2c6c1178fa5147e1a1c032805b01d217a46434fa580c62c2c6f3c7a111c928fe0318b0b0f42026c04b8a3e9b7f03946a3c3d906e9321e70780ab10f528fe1128d4693bf109444c48e58cd61e061f28890845f2b9c1178b0f00c62c2c3c087831636321c57d422f845e34c2166c34519e508be328806316162b9c166822f1bce2c5a117cdcf160e018c5858c8715f608bc57186470d0e173c472857d9b9e2c1c2e78a271be637c2166c3971b9e2c1c0318b0b190e2bec573822f15c6191c021808d14ae22f458b85cf11822bdc0e483231be6289c5168a2f12ae26d44fa88ed04ca099c799851d0e3a1c6c24d8499206e0bdc166857d0b4d23964da8fa520c108be878807d00f601e46df8f8700c62c2c6438afb1b9e2c1c2e78df11be628946568c2c80c701ec03c807d13be2b8c6988a3f117a2c5c1178dbf1f0e2394524806311ca292c6e48a491b0a34c411788b5163e22f458b91210e72017402f8827147e1a1c4ef8ae31b9e2c1c032809b012e01ec1f288910ee21eac57d8b0f0b9e1d0439f8e3510b207ec2608b1310520a1c308911f2255239603e807b00f2277c5718d31045e36fc7c388c1228a2bda117cd31116a2c7c45e8b17224228fc4ef8ae31b9e2c1c57f913b07ba22441178ae70f562bec8718b0e845f34c445a8b1f1b9e2c1c57f86ab147e4384698913b116a2c7c6e78b0715fe) (q (ReplayFast.packedGroup 6 0x10fe43c8377087e181c65988a8887f21e40738376887b10fc21e806ca31722a48c4c449088e01b28c3c54912093b5643a806d19663b528c2c58b104d460e6af87eb1b0146060b0806d0362111c82ec2ad0819371e2688dc69e43036481e47758eea3c845a747758eea1e345a8405b80b6417285ec05b2179431602d90c4a19b016c86650c980b64322005c05b0015338e02d8ce29967016c6594cb980b632e2650c05b1941319e02d8c668027016c009401180b6004200ac05b00293b9e02d8ee69c6f016c71b4c4580b63112410c05b104130ee02d8c3a9823016c6084aa780b62a9a549c05b1525013602d804c809f016c027406d80b601b2543c05b150d1aa602d86a89b1b0f3c6c6517f80b61b0c35f806ca2fb178c3298616a2f721e42f385e906ea085c01d517981ca061c0c4904910f218528bbc8fb0276241a8bac5e3068a3294378864d02060414459862d0b763c2c89d8309082a45ce0c08160a2e30f3c787516f875e40a28b6c72f0e6227a28b5c2e506ed3dee02d80151ef5459e02d91670e0a1c0c00851698fd634aa8b3c05b0e0a1c0c0098ee713d1459602d822520821d7c2ca90c4a2c70c8c1328957132e170a8b0c5ef020d432e02d90caa2bf0b8c8aec18f08b1456e17382e506f1456685a9104a2af1aac6fa515588be22ca8a9c05b0d521f628a8c62d0c6a19740834f7d80b600547be514f8c6e195432c8bbf166a1e441de8886a29b089461b514b8fca311c8a4ce4910b1451e2db91458bd61a5c645868d2287060c7ae5141a27a18bc2f185ef01d544f60538106a27712042068309116513e627c85c50a3944d602d86c90d9a01b2895c6bf0d2944863ee87d706120aea88fc7d70fb61cd418382baa233016c2748f6f0eb61d7c56f859705ca01b2881c5b3096e159a87dc01b0ac20af2878c05b0aba01b435e814f0d2143ae08183949ebb06bc7ae50e5830a07524a6c5050c59250e4a68942a1031a0433d819f210143865b8887d16d5436e080807ea19f06d405c50c78982273a4c5cdc910b524263c389ce8aa3196c7cb44298d5637d45258a1718da31ac521896b1b9229246c28a4d0fd6273c3f6874110b2216c26581e3058a171c1768edd184e25844c588d718ee15440a280c51f4e10a43868908a11b0b8c206505f8b1215a281acb99206722045ba502b87320eb45a05001836a12227fac6970d1a060c0af4fa580ce1b727cdcb9d0fea2e5a7c9c0cd064d3d76057815e9eb72d7c5ad8b2316ba3d561d184611f113d2e3c384d10c72371a796c7770ee62f0a788cb6f16c62dac6998b609e17016c0088ce29dd72f3c669cb6b19a62fa271ecb6f1c7a2daa76bc7790ee62d52768ce7b17961a945ec4ecd9d4a1a5c34681830b1e1b72752c5ab0b0a17726f8c4570d2e1a340c185930db934de31e8d369b9f09241c64dbb819a0ebc7ae4daf83b2076c0c2804b026536a60c5845c9b170f4420a81ef049936267778ccd1fe935b61878848943f016c00980150022287a6b3c53d0a7e16342794d5da1d22fd26acc04b0521355e18680629a8704143174d3196ee44b4592406380b6018a697c05b0e0a3b9c0098011209a00f401d839499fb39ec44b4cd3966a44b45d6435d87660d72625c3bb1895326e2f19102946b192451a47ef8fde413a56bc34915ad1b5e02d817f00d91b4e36980690dad321e3c390e498e71fd47264a218f0e28821aec78f06b9168601285a098b718f47c94c4b8c923b320e5c09103952b4e25a8ad2989321dc7524b1f8bce3baa51ac3bd14692c6e1d690c6962f0eb47854b138bc6326a587c3b31f35291e3bc8a46961716f47684b078f2e3b5a57fc8751891069604a81a495f71cd48674af78792417a579c64d20012bbe255903283370d1481a40a583360292575c3051ea91d3e3a790da937f07a44df4ae3815e40aa518c53d0b5a15024c1c05b0026004400a89c691cf37b45bc407d80b6004c0088015146101e602d8cd280c7004c639405d84521d8202dc0631616017457d805b0f3e34c202dcd2f1636016c8754065924e277202dc8e700b61f840328aff00f22b8c6d78d3080f70f4c7e7407995d601f403d807913063e1c6e7912d160d2bae6978df11635019602e8afb00c62c2c0328fea95cf13a430c4a9b878211d41c64a57820600a251fc41701760dca4c1c98311cd268619e8373071a105c22f8492930734c40318b0b00ba2bec466c3c71d41223e00b821f186d20564908957023233f41314687885e12ee1cc835880bb34bc58d88bd00b9026625985e309d9025e3ce904080bf0d2c43d405d812e373c583914115ee0264260850b00ca01ec03c805d00fa017c25d8b131a5e2c6c34388b5163e205457f84ed0c721aac00d84b3096221ec3ee82bb08160cfc34a8f87160610bc6f490a6902b178c0318b0b0132138c6978b1b09762c4c03e850b19ce019443d868700fa017c3288e0f1b8602ac37d89a111563a9225dcb17097636a458f4097812e34c225dc7e500b5026e2f1887a81332c3c6a1806500c62c2c04c875b0136025e02e805f012e22d4412445b80860ee413343e18976159a04bc06316161f84405809687530d1423f838c8133026458b806316161e64698439f867a03f41e28390845f03f41e58ef6813b005c074409b80c62c2c3f08815012d0266343877100c62c2c6978b1b0f42) (ReplayFast.packedGroup 6 0x40c8dd824719c600ec381824317fa39f45248cc7110e1dc4609872f22c9018643e8b9919c20eec59a81e117d219245668a85020603c4441848b0392332423284631ef22ffc4a28bdd1cb620a44688e5300c2265c4f88a270936105c20d841d1dba1c746b1885c928b21f40f08be907762cd432481c9020633845cc8cc908ca118c7bc8bff159a2a140788e53132e27c4030849b0836107476e871b0e3a1b8434e8f2280c321f407883bb166a07845f486490392394c50a8bff19c22c345668103067a0d44441832306422d441e191bb071a338c123859b0e06090c01d8c2711662ff42f68945105221ec3978bf3182a01843f18c6d14660a844fe820f0e81394e5ff833d198e394c44383c30f262d427bcc1c910fa19242fd8e5b17ba3d465cc88b30dbe22dc601841f1a6b322434f8f78999321f45cc8ce103c22fa41dd8b350206332478591bb16a233145ff85fb1cb62f7458388b718053326670887d03c22fa41dd8b35020603c419e87031a6a2ffc6628b5107863322662c6490f2633148c94cc997fe07243248e53132e12548c9841716a20dcc1b8822501762fcc08a8cc900c1394e5ff8921198e045444380bb18261e4c1ba822516a134d62fd88b299c321f40f08be907762cd408180f1067a117c23f848508ea0e0c1c58b9919c62eb438183bd19c222dc601841f1f122c1c4ca8bdd195a25b42f5895907f21a647a84ce197d22eb40e483bd0c922ffc670837306e202ec08a8921124a265c51d9193110e2d441128c1299c32ffc5d683bd082e297c24a89971242331c08c888700821dc43c9828f16a12c1e20f8f89232a26520f0c8c303c117ee421884119c507861dd887d166a040c078833d11062ffc0f086370caa19345df8bcf0f2217ec45c8c03160e2d443da83bf236a373405d8a3313fa32b467081fb1a6a42ac5f94d3586ee105c73e889917fa1f847ac4ce18f220efc6e68a3911d2010c19e8ce104ce08c4191838d07822eb2583c87d17fe0eec08181e10c6e195432685fb1172300c5e78bbf0c3e1bc419e83c323760e346718247007630dc1128bf31bda1a643528bdd0abe1a322fdc04f177e2ffc59a80f1067a220c22f848508ea0e0c1c58bad0bf62d444a7914d0f5917ee3c883bd1b9a28f44768a3911d2010c19191b504ce124c05d81fb082e0de20f0c87d17fe1bc41dd8b3502060cf444181e10bf614142ea862d1b8617b40418b07070630dc44782170f5e013429f4b0790fa1bc42828dc3179e190c31685eb17ba175445c8243118e300c5fe8bad0d4a0ef46238d4b1492130466385370ee2221a2fdc87d17fe1bc419e8f0b090a22e48dd8c0316a21e4c4638bad064622cc414884717fa1f942fd8e4910b5268678584851aae22ca2fdc899220a105c89d8b9883c321f45ff83bb166a03c44418bbf009e192c3c881e117e61eb42fd8f0b090a22e48dd8c0316a21fd41df91b51b9a02ec51989fd195a34d444b8bcf0d323ffa2fdc87d17fe1bc4081833d134217ec5a883c3071a091c01d85ed1ca52686044887d17fe11d41c1838b129e17ec5a8494f851e0a3416e833883c30eec027887d177e2ffc3788103067a078404485fb16a20f0c112837121f2370c2838083048e0e34143847514bd17ee3c883bb10fa2cd432580f1077e17ec23a838307162eb419191b51b9a02ec51e88ed134117ee02183bf0f22192c378887d1172300c8da8dcd017628cc51c8a3b195a26dc4928119037a090c5fe8c470d3241443958bcf0b8217ec7994243908a22ca0f0c73910fa2ffc5df879107762cd432580f1067a0d4443f8f0b05d6121445c8c0323762d441df8043236a373405d8a33147232b447488c7175a0c8c5838265048607ec0f0894f06ee251420b8fef042546ee19e83c31b9d46e6768889aa36f32b473451b5877e010c4438cc9022d33861df804319c2221a8d9c665226a185268fc21f06e91ca677385ed0c690eee39483c5067a21f4787839f01fa117c2428475090e260c3818f1f179e46cc2f6803d048e079c5a8837506e202ec0708417077601440958d00877721f45d683bb0bd62f743818d1f0cb218cc09a8505037a2efc31f8797092a331666288869a3f21f45d683bb17d2076431d869b026a17fc32e8c91177e28cc68f51b390fa0f1419e8f0f090e12144c187031e3e2f3c23a8bad01fa0e7c39491b31e3a18d431b865d0cb2141c7cb8bbf17d200f412381e716a201441dd8797110e28cc64891b5017603842ff815f0d321a6c3478bdca36b0de4096818703b11ca61e2833d002e03d406b8ca707220e3c24380290bde02e4394826d06e91ca6099812d02fa1ca40ec51b3878a0cf4878c47f1e1d1bb623f88b285e71bb4878424183c20bcc1628240a36307c40f5828aa35f0f2c23651ad81c20dca8d5c6a50d01112e226844b00d946a6707906103161654036494392861a428d3c5e51a4a250e34681550aba01b2120c241128608428d2c8750fbe296457551a38c76178c5e751a187a60f44026519f8ca2370a742c4471d0946763d5866723370f4444843ab90fa21fc5c143a587562ca41d28b2487570ef41d58b76a333105c20c8cd9173107460e8848701f206ea8cbc2190ebd46566568c88a3270c8c7f45191842e0dc28c7c21f0ec1463615a80129dab21e410d844f06ed114612387b4887f10fc22784511da9))) (q (ReplayFast.packedGroup 6 0x2ffc4238e5317f93e3e43e85f511062fa47c789c70bda3ef4242824915ee0e4c5d683cf166a19c431786df0df634dc34d8bdc9f7b005428387289f1f0d1c123808b072a0e445d6845f08fe0f3c5cc8f4316693c0e43e8e751f1e271c1a38247011633841ca8391175a11fc24283cf1732004c59a84190e06141432180cd06b618cc645897d0caa2f7464e8f0317d13e3e43e85ef1d3a3e3c382862f0caa2fa4243887d03260d2404f825310fe45c456b8b350792190c5d681c9225a300c45b8bff1f7a1a6434d908517b93ef60668f2513ba324449389ef022a41f4079891911e13e3e00885051ac53a761a48485049243aa73ac87d0bda140c31886350e52322c32e86550dbe2bdc5ee8b3517d22eb434d8d369ca71f9486c40ff890e03fc1ca4e45819a420a6eac0cd171a40b45da4d6384261c0c0084ce38c8618fc5954ce1890e424a657c42f092930961ad8c2507f1262e0828473072911c63fa8896877727d438d425d8b7a06e418780128427040c2f7863483c311cc03c833d078211c4785839080c321f40308105194e2eb419e8061090e04141c783c3072e0e541188ca70e0a02141dd835110fa220c12e81e1180622cc4688829194a2cd45428b0d16a209345ff8bcf0f260c8c0ef8643110e28cc51c8cad1b9223a488e8fc110b6097c3fd87f50426251c47d41e1867a121c082838f07860e5c1ca870511722cd40f08be884bb0184243833d020a0e3c1e1887d16a20184082870510fa230c12e86370c5e468c5f4425d90fa262c12e8be8931701842438705116e0cf4082838f07860e5c1ca808510fa1bb44318865049a300c0f98e6d03ce07bc20b875d082a026c3ba815b195e46e212ec3bb10fa2cd443e8061010a121c19e8105072a0e3c1e1898b04ba2f724c5c5eb049a07cc6ef425d80c2121c45b833d020a0e3c1cb887d180621f443f825c928b07241df87930646331451a888708c62512226c56522410b0e20f8a33147a32b44b688ed12b244147c783f7092612540b9858105da06fc482406193161134242847f00c2329c1dd82c29993107c3f283bd86463932161cca50de2117c43e8b35150a2b345868bad1732260c5e783bd0c8630c46458633110a2f7432a81df177e0b0c660c8b9180532c60c381d48587190c1de841f0d4a429c5248a43149e275c47788ed223642942fe83f70926032c06084c3058630f2618c87d194a2f3c22f85050b662efc45c8c03083e30c42f58bdd1186429c5ff8a490f223752618c87d0de222e46018ca5179e18bc378887d186228cc8a788c317fd30c620f8cad12da256485383f90d322f7409c868e93171134242847f08be018465383bb10fa2cd45d68be91732260c1de87031316300c7c48b07132a2f7465685eb191625642d98e7493171c0c6538bad17d22cd41de81c90c920cf444188b717fe33145a883c3193e091c44285050a0e2efc4e387910bde221c3178a3d0ce223b406f8495082e0dca442c7290c6a17bc4e3444d867a01841c783c3072e0e5465383bb089a21f459a8bad16a21bc465288b9179e300c32188c311662ffc4148d570f260c8c121888717fa28e43f2898a889b0cf4030838f07860e5c1ca8231194e0eec43e844d0dbe2cd45d68b5117d21c0c37d806317ba0bac18281c90c9221f443f8c3118060974442840c986307243248acd150a22dc8698bff173233143c9832308ca221c51a8945947228ec51e86a111d227d4476825f0e36353c76e444d867a01841c783c3072e0e5465383bb10fa220c59a8bad17d20784226425d8d3e19240e48b0d159a2e6420f8b07191211942318a49149a293c4908cc713ea23b4443871709361b8412e89070232046c48d86af814203ca226c8b311a221046ab41e18c9207245a88acd150a22dc4598bff10520c3466287930646093444381ef147228f48698dc911da2e6442d903f0936119423182cb02eb107476e406187760d4443e888301e2040c59a8a85161a07845f4864919c201841f7844d175a0ef40e486af07862d444a286ed105217ec5ff88d10f260c8c44988871ca628ec4cb89f1144e249424d885b022a05d489882cb0871251636f86230c4e1bec5ee88851b6e04e40b0817f0306251434d8615179d251638b8fbd0cf9221620b84451a6a300a357c103067a0e3435787030df63c2c182841522e6066a357c33d071a1bb42fd8d57061a234412190d3088a0dc40f48e9d04991136081833d078230c421d838d1cae103473684a5060a0b5401d8ce3057a3b9c121406190fa2e6467081e117d22c345668a8507762cd4081833d00c20e5c44283bd077e0e345d68b51117646ec1238c0319c600ec2cd87030486141c5fe88c517fe1f9445988290b6e25148a28a4b14862f746e48a170d3e216c3df8ef905da0a6c3718e4480c321f40308bad118a21f41dd81e119c201845d683c11176300c19e838d166a2fa43248bff089a1abc4438c130f2632c45a846af97322c345428103146628ec656898713ea1abc4de89450dbe1c0c37d8f0b17ba092c34f8e690cf600ec62387150ff616742538552928b22cc6ab85bb0b6e090c8a28bfd12e22f72226c87d17fe0eec0f08061175a0f0445d8c03166a2fa43248103082e11340af894516a21e4c4438a33195a226c644869919822f724a2c87d17fe0cf4670838d07762cd40f08be90c92) (q (ReplayFast.packedGroup 6 0xedc0e48fb1132e26544cd892112f2331c656896d13ea354c1ac888707ee15e616285788d9b193c4a6457990fa2c3454287910f162ffc10888b71292300c47f913118590dfe43e808b179e01845b5837f0af2117c23f848508ea2e647738729175a106478f8dc307060e2c1d88b350c6e19343278be9009e3ec44cb8979198e0d6444381fb0ee20a322bcc87d0af22eb436688bb18051b3643e8579175a231c5f483c900c22dac0458bcf0e422cd41db80190bc61b3437d8ee717ba092457b832d0d3e0ea43118b9910d206a426d81fb009e0a1a366c87d00c22dac0458bcf0af22eb436688c717d21c8459a83b706fe00642f186351166370c08285fb0c9e2ffc5df87911b9a28cc656889b113239f434f87f517fa2f7454f8bf28d9b231c1e487210036105c45d8c03084a2e641a283a9033611b42078249020a395c7738015094a22cc4228331057915e6030887d16d6022c5e78721166a0edc1bf85e3161a2a1436688b917d219240e485790c6a22cc6e188b701e220a43278bff177e1e442e78dcd146628e451d89771b9224944fa885f10b2354c38e83210fc244c434c88f71152105c62f457990fa022c5e7837f0032178c0308b6b0e0a1bec77382490af246647cf816702c2374c36884b50c3115e643e8b35039219241db857913e227e44908979198e23b41ac8887093607ec3b8831305160104027811901e232122bcc87d0df62f7436f81c90c920edc2f182530af21c5c38d86990d42215c69a897706b60d6405d820d184a186269ac99509360c8464ac8b717fd215e1db887d161a2a1447b88ff12e6317c4bb899509360bbc42b8c9498bf0edc25385e310fa2b34542835b20520d6405d88d30c320814612c4e317e5304e0e48649076e29245268a4f12f2331c4fa88ed06b60d6444385790e36353c24d80c911fe215c4b982ee8d9b122c43e808b179e1c8459a837f0032178c0308b6b1106300c21786210dbe1bc437d8be917ba19240e48d348c4318d44598dc3020a19342fd88d0871309241ca437f90fa022c5e78507071212e42f1837f10f50e26242848700290dfe43e83451732140c5df84af0a0e00640458bcf0bc601845b58721166a0edc43486250c4222cc1bf861901763e7c07481850376260c57b8843175a2ffc20c879106b6317c6e6437f803212bc39088690c4222cc5b58b35076e140c027834517322efc34c837f0d9a2fa41c48c1317fd21a630b8adf01d11b3632686cd1f510e264328869116e3094145437f8e422cd41db834517320e24124837f194a3b9c5f488b318262ffc4328869116e0a44612cc0303f606a2609c64b076e1e442e78dcd146628ec65689f51b7a1c74601873b839222ec5d6472181fa3c7c1e785159dce09b61248392822f1c8438f86108117018443e8b6b01160edc1d883970bea018443e8bad166a11d407e91af15ae45c41c98af721ce0d1c56588c71cea3ef439484af1dce2fa45df81cf117606ec4628c031ce22ffc510812d17e609b413b875e811721f404580f101fa041459a8643182609d4601811717d244b45d68475079223146128bfe822f21f404580fd166a190c0788105182609d460180cd0206231c5d6842f06b6420c4be89770fc232744928a330bfe18048528117110e1a64260873b17ba1dc428a8bf30bd61a345df87630caa086431684b700753096066864310fa1aac2ff8f2b13ba32444eb81fb124e28cc5248117110e311c020877117fa22cc14682431aad304e06686f10e061bec5f4898317ba092434d85ff1e5627740fd89271b76045c5d68041079218fe196828684eb21f407e8b35019a190c07888bb175a09d45cc841906b625f44928dbb11722fa213ac87d11762eb40668643068a22e445b8be91b76247c4928c9112ee28ec792860106b6364c44386990d36130420b81fb0ee2304c5ee913b03361d8c7cc8e5903ee3a0a045c87d1e062efc31f808b00320d242f78e9d1b8e142413a87030b76300c37688bb116e2e644598bad17fe117c20c8791110e28cc4bb896d1849371e10987051ac509d643e8f03177e18fc045827517d21aac2f78349003217d444185090b361c0c2dd862f0dda19c45cc9171084a36f422f84751492290c5278bad13ae25e447788ed22363cec84e83f71e7a124c1768f2284eb17bc00c86f1042618bc2848f970cb216ec59a88b90dda300c5cc907717ba1c94346408b90fa3c0c5df863f0bea220c0458085090e1c1461889c7110a17b427b84b91f2e12bc3178f8f1b8e0e3c8b8826b079209d459a8671175a033445c8c03085e420c1ad87e112ee1d8c5198bf30f16221a6e3c87d0e0a121c31f834511662e644148e5317d23fbc60188b711762ffc5d687910b9e10644438a33147225dc6e489b706b221646e381fb0fc21d845f94fef8c7e21f435581a91b7a07ec52489d7198e17f444384d10ee21d7c5f94e53917219643928c031ca62cd27c7c7050c5e021461888851f2e121c2fa8ce107260d141e78b99166a19c445c87251806394e49c907717b930c61a3824719c1022e43e8f03177e18fc7c786f11ca6271c1a3824701160e541c88bad08be11fc24283cf1732004c59a8419186203341ad863512ea25f443a88ef193a0fdc300829309a207e47e0c21917e5394e43e86f10bda3ef4317848515ee196445c8bad166a300c06688c31166) (ReplayFast.packedGroup 6 0x1e4c4438a3d11da0bdc45986ed08be3c045cc42f7876a21f45ff8793110e28cc4bb8b17147a23b451c88e91b9232441918b0d159a2a14414903f10b6173438685cf093612645df842d1dba23fc17b8a1d04be082c1ab88030bfe1edc5e788490797178c366437f90fa05ac210806116d6022c5a883b507962cd42bc88870f262ffc45b8c0306fe27bc38b81c9118a2eb2310c64f223115e65198a3b06fe27d4601873b0e2d0f2e1e5887d02d610840308b6b01162d441da8b0d159a2a1478f8bcf0a8e221c5198a3b192225dc4c3837f13ea17fc7b285fd0cfa19ec60187170e2a05b42bb8139032a12ac45d8bad23322c5c7b688f71252051a2a3c0fd16a21dc43c987970eea2ffc5df865d0c663c74281850510ea21e42f789c71306338424381e71166218c3ae44218c6e19248d18fa2879705ac030887d16d6022c5a883b5090a0f2c4f18987198e27bc2bc8b351e3e2f3c31d88870f262ffc42188b2879712141758b0d159a2a1433e867b02720f2c5cc8fa7028622cc423884317fa2ffc2a68d270a923c8c21082071e1a0c7c3f4854592f224d21e5c485068a4224376416b80c221f45b5808b16a20ed436f86f10e0a1c0c37d8be913062f74175848502d6300c34f837f132a27bc5198579166a03f41e58bad085e372c5248a4312f225ac58b835b06b219f433d80a302da07f409c854517320d1442b84148a8b2c345668a851e7a151c2a585451ed9151e5868acd150a241c791854711b50f2e07e869f05d62c345668a8516d646bc1e58b991e1e2b5c7d084251b7a06a45658a49148607f4253897912d60d6c33e867b1f4e028c0a18f6d11b6151448345798c921c5c44381c90f262eb41dbc8c517fd0dfe6568987113636f433e8417173204e466c416b917605aa161c0fd07960e4a0b5c08b10fa2d4438187051306121445b8bff0f261bec5ee86f117d201845b583b5175a0b0c59a80fd110a05ac34c869b179e178c3298ca9076e184428484c109d218845f9897b0416313c3a1416b90fa01845b587030e0a260c2428bad05862cd407e888501162d4445b8bff06461bc45f4879305d61bec5ee86df076a2c345668a8506fe15e45e78ca90a1205ac3228995144a124c24d8621032e1c4c4ba903f1be625ac33d87b90b4a20e2442c41708322e641a2840d10af0c141ca46458df62f7436f8977130e19f409c91990c430d6c55580bb17e613a48be416b8f260ed44438a33147625dc4c389f5162e19f438b871502d6065476e4579876a21f431d8579110d0dfe43e86f117d22eb4381870513060bac37d8bdd0dbe01845b5808b16a20ed400d83b7179e18ec2bc88870ee21e5c3ba8bbf09ba0dfa2bcca33147632444bb898713ea17f458b8f390cfa19ec38b87150ae606542ce8f22876f006443e82c3166a03f43788be9175a1bec0308b6b01162d441da865319522c7c28180bb01c62efc76c86450f2e466480c8886858721f43788be9175a1c0c3828983090a1b7c0458b5100c22dac441810907da2b5c7d089c70586312c69b8a3517e62f3c3b884e306ff1cbc78a42c390fa1c0c3828983090a2b5c7d089c70de22fa40e486490df62f7436f806116d6022c5a883b5159a2a1434c869b179e178c161834517320dfc1c98231061a3d445ff8cc508ca25121bfcb5101e2188c308861509c6136c05d8775236a2efa161c38f10f6188c25a86108117018443e808b16d62f3c2f1837f05861b7c37887050e061bec5f48983090a092474e89c7068e45c489c838d072a2cd45d6839701e2188c32481c910f631840fb9097173210641db86990c2a02ec1ad8cd502290ede4418a351ef23052161c37f10fa022c5e785e300c23c7c16183b7177e193c366862d0c5e041408189831342271c1a3887b116621a40f683030a4e149414543b786fe21f428583b7010e02140828c310a1222121dbc87d01162f3c78f850b009e0b0c1bf85e311060edc2848983042609244e38347227215e445b887b18c222cc0f687ad06060a2a2bcc87d01162f3c2f182130586220c31043b78586018443e8b6b01162f3c78f8b35076e0dfc2f1824317fa15e4652864d1172040c3168c03138e16ec1a382471cb61bb489c816711862eb48cc8bff1cfa1e446eb457990fa2fa4161824317fa02240308b6b01162f3c78f8b35076e0dfc2f1857917320d1437688290b7621046b18bff138e1e442e78dcd1472372463088590fc62fca2bcc87d0586090c5fe806116d6022c5e78f1f166a0edc129857917fe1e446e68a33195a215c5d688bb180625262128e7c90af0edc3c88dcd146625dc2118a3d11da28e46e4887d04862ff42cd81c91a7e3ec479e8d4f08c622cc79188291f5d15e62cd864b076e21f45868a85108222dc72d8c0317ba2314212869f19122eb40d48a49149a293c60981c9160e25e44fa88ed0dc6118c211871d1a9e172479142c380c221f45b5808b179e3c7c59a83b70bc6094c22f847f090a11d42438b9913062eb420c86cd177e192c161864d17d207247d88997132a266c4bc8cc7195a25b44fa83590846221c1fb81e30af10b0e43e808b179e3c7c59a85e3090e12144c186cd177e192c027859b08ea2eb423f8b9908be01845b583b706fe2c345668a8504a618bc078810307060e2c4e381df10ae2fa445c8c030586221c3b8878b1f820a3242bc64b0832))))) (q (q (q (ReplayFast.packedGroup 6 0x375e24384850025304e10d806c8d1f05fc0af45558d1e17946098087002e1bfc3468f770aaa16cc0af817f1bae394e29986149baf179400d84ef0e621854645809b0ca60d1c691468f80361a3c2aa85b30b6a13b42998cf49b4f2d445cc8bad1e022daa6b5cc0116ae2ecc6038c0f064620ac3f28e4c9ac704cc09a818501dd34fe5f48b99175a2dac7d88b349a6b2e745d88b6f17da3d0c59c4cff88ea234267ac5eb0c591a3e60986f9010e006c00b85eb0d1e057c03484ed198f14cc292862c963f2c7c5e64c258dfe1a4a609c34b182617946308c24998b1d0c75e8b6d04162d4a612c6f918261794346855500361b342774c138df230946094cc187b6464264ac3db06e1317e6018c4b91022e2a619cec9166d30c612781f8984b1d5c398834b0112006c2f58dd30d1a1a442aa840909da07e43d1824e9827115c2f58c32963f1aac5f34af391da281254fcb79170e2e145c18e3516fd28f60308c0e947711240364a358b2e1f5a519c1b5035e10524e3cc030d4a2f724c8c1371d3e01424c4c5f121fd253611283d506f1251643a86310c5e16e487a41c183821c5c0d18118926b0cfc85448958bca3ddc6ff8694910f02140438848910b21ec1a08343007d215e2e7914a8fa721dc1ba47b9843231c23cbcdc9136e216467f85188f27194c86b47758ca617dc07286150b263114005873b84420de2388c1c7039235aa322c99108d517de072917c8af304fc77e43ab8302058a030c06107550dfe22b853a84eb1c1413a42f781ee02e213ac70300c505ce24386f7116505ae3f290be811737043f1903a80c321f40b98bff05ee300c13a816b01160184441837f118622cc5f48843108223143558983179e041478f83ed1ded0dfe0b582750d3221f417b8c0302e62ffc2fb8bdd0bd61a4409c806116d60dfc5fe8579112a1a340458b51076a117c23f848508ea121c5cc8bad13060fe42d9898912da18b44bc8cc7132a18dc1ac8f17110d17de34f88c317d115e62f5868d0d22150c09c8579116620a446287bd175a285c5258c2c8af3117c23f8b990a8f10944ef8421a01e0fe21bfc699107622cc24284871186260c5f4869f17ba17ac61a417390fa0bdc60182750d3205ac0308b6b01162d441da879306fe05cc5d688c717d2108434f888717ba28cc2f5868d1cb632b450985431052151c20b8425112a2e643de819b0fa62ff22a3c5b70bd639f45fe87cf0aca211c4c1908510f60ede1a3807e82e721f40308b6b01162d441da82f718060dfc425827502d62c345428883091610bc19183b7132e2924249849b1cfa30b421a819702e62ff42c0824311f222cc49b884711a2260c3838105039a3bdc08483ec876f018443e8b6b05ee300c217808b16a21e4c13a869902d60ed44bc8cc706b6221c05d85f708422f3c8288be886ff117c23f848508ea121c5cc8bad130610947808ab7132a2fcc656896d1cfa30b41fb8bfd0fc20a4c4228cf485ef09d40b5806110fa2dac0458b51076a22ec5d688b717fe1e4c17b845f08fe2e6420c8f01132e25e4663835b110e02ec2fb8421179e2bcc5f442f790fa05ac45d8bad01162d4445b8bff06461e4c13a869900c22dac1da88b911662fa44148421110e28e451e8dc911da40fc42d87110fc2126c20b88a884eb21f42a38c03192a09d443e816b0a8e300c45d8bad076e2fa4210837f17ba17ac0308b6b01162d441da87930646221c51d8a3d13ea23b452a849309362cd40cb8f1d05ee19746d38bbe84eb21f40b58547180622ec5d6837f17ba17ac0308b6b01162d441da8417233210645cc83450dda44ec0ad89830b7616dc31a868d04ea1b045e7454790fa05ac1db8be908420dfc5ee806116d6022c5a883b50a8e2eb423a88c517fe1e4c4438a33195a36f444d8c471732105c5fe8345081e44ec121815b1305151e43e816b076e2fa4210837f17ba17ac0308b6b01162d441da842f1b9629245278979198e23b41ac88870f2e096c5df8a551fce2cd21dbc87d06fe2f740308b6b01162d441da8a73118e2cd45d688b9180610bc6e58a4912f20d6c7e380bb20462f3a1bfc87d06fe2fa4660887d06fe2fa40308b6b076e28cc6568dcb118e2eb21dbc87d06fe2fa40b5806116d6022c5a883b511862ffc3c988870c6e0edc59a80fd20b2231c5d6842f1b960c8c5248a4f12ae25e4476835b0926126c05d845f037a0e540978231008209921dbcb6b16a20ed44438637110604243218dcd179e2efc6528dc30a0614140828103138e260c4d08347090a0e3446383ec86ff05ac030887d16d6022c5a883b508420dfc37186e105ee151c5d685791466221c3c983b68af321f40b5837f0dc61b8417b8547175a11d4045806116d62d442108579045e2cd46488cad208a36f47348bcf1732178c1a288c517fe311c3fa8bfd19e62fca2bcc3b510fa0bac4628bff0f26221c5198cad1d0239a421a87fb1e45151e43e816b084201845b5808b16a20ed45868acd150a10bc6e58a49149e275c4bc8cc711da2c5c1ac888703fa096c24d8a55038e2cd478f8547179e0bac7da42f790fa05ac210806116d6022c5a883b5159a2a1460188bb175a0bdc1758485116e22cc5ff88290f260c8c4438a33147228f44bb8dc911da2c5c81f8edd0e1a10b424d42f790fa05ac60188bb175a10840308b6b01162d441da88b717fe) (q (ReplayFast.packedGroup 6 0x1aee7f284ef0b263ea2341cfe3113637d471845559eb62d9a1ffc68307fe472c2f88c19096a12c48df43ff87fe1a0c2aa85930a5e47943a587570f423f2c2f2917f090211bc19d8e908bc329245258d85142e1cfc5fa8bf71d822fca297c7990f4a13ba1ffc6830aaa164c8ca85f1096212bc8e58c190a5e1d5c26e83ff18221aec22391ed002a1ba42f091e89d233a4443d51e9a3d622b42df46e9916e0ffe8ca852f09c61d5c34185f12396306425a84b10aaa164c8f486bd00da21ec20383ff0d2e47b43748014a3db0c1c18082e8a37f17c48f591bea3d317c436e815523d61a5a69ec69703061b72297d1950a5e34f48f451cb896a12c42f887dd1e06308420486970372472a8f4c5550b2613d429991e9232947ae24086ff002914be8ca852f0aaa18248f4c4af23c546fe8df8696a3cf0ac43ee452f8d06465425884af0a5e120424180150dfe21042df4c19837230628cac555232a1b0435b868308de47948f3879d11a1479e341847f0aaa2b1c8ca848323ca1d2c27480510d6e11bc36181d90c1e164c3ab8e7507d204dc2f286fb0136348c31751e58aaa2b1c2c99009a012478e37d8cf49ceb0cfc73a51e1836a3c2a8efcb850fca2e1a8cace330aa9403e3f28fa3905642fa748c40507fe0ba2719c6fb23292b1e3048e328d073e8c563874b0aaa1a0c74848b1a0fa403a341c68311621f5a8eecb9f1b7a2dc268bc5f11a2d476e43d8ebb068601fa748cfa3158e1d2c78185550bd621ec68b91950c1245fc31781b501623a4401d4d178032159468b51d98d7a01b287fd1d921fe225a7d1c6fb1f4547461a0834318993e8e2aa91d1003217c47d151d99b7a475e5b78c4716d947560c6818f06ed474e1e19088a3a315548e886090d862b1c27485e50e9630648e98cf4929b112c4a651d38bca3e5c04d8de10d2d47462aa91959a3638cc8ca51cf883e2eca8e6c3c52111472e2de80149d230abc00987351d214726212900f9b7a403c1fb51c39d7601fa83ec425083e2d7a778cef11d522eca7f1cb9712b22eaa7b6cf5d0d2d2b1e37d8ac70bca15547b680191f4712c468b4f6d958e15543048593232a13ba729c3470692020a68bc68b0d2d306604381b11bfe1a5a585cbf9181e273c6054ac78aaa345c22b80190d1617c437d86968d17060c0d8815e8aab30643a58ac71eda15544588b0b0fb21a2c2028cf28aab2b1c7b68555131231447294e75a1960dda60cc6fb183217945638f6d0aaa2624628868d007600fc7f285330c652c2e3eb87db10ea102434a4ac796163e8c7b68ac70e96155427186fb1e063a4c729c03b23892c2e7b68ac70e963c0c2aa8e7503722c2c00a8e530f3e06e47ff4f778bd641f273acf6d158e1d2c78185551312394c3cf8e751ee23a4e2f98e93002139d60d8807f0be61a42729d191238613b2563ce750aaa3db45638fa30bca43dc8e4801900223ddc2de868f1ca63f8a8e4ce750aaa3db45638fa30bca4724299907ca3933f9434a815f00d2019c8e3d0df2241471601f8c8a9fc73f8c8e284eea1ef179434686911fca1a3c7294e758aaa3db456385e5061e47046108fe3010214cc2928615014e3212563c4571cea47045638fe70d1a2c2c2de90f7238b01ac88f4ac788ae2b1c00a869509e621d48e1c06b224147061878eed223d46fe203887aa37b41348dcc881130546d662890930d1925265cf8c07181e302c4a48b709b4b0d0c6d251af91361aac5e88e7d17a5468e5c3888117fd466631a862d0cbe2b8a8a6cbd5180e453460751958a4a33d28c8c587096213b281fc62f207e33d284bcb9f180e302c5b887e50a8d3db67b685550e9617ac37d9096a29f0fe45cf514d978a2fbc60090e91815452e19e90f9072143fe5cd87e51739439e20c83f8a1b304bc1c18136a1572dbc5b58b6116ce2db48748b62a1530224244509790f61a4434680b521253db660c8f6d0aaa22540ae9093080e3e8c2f284811fde00544ce50939bfe12c40415089867a0dd2842c64d20b141f637c80150022313282cc62f1b863c2c81fc1032033141c01f4f6d8df63db27e3c3d906e53db660c889503621a3c2f2868d0b0e12c47b6422d845a0ba260ccfc70aaa30627ffc0111ff701847bd4c1988ae39d472b8fef1e16322a60bcc1717120e645d94c17982e30627f7c6ff0d1a3f9e2f885f301052b1e00a8011158e13ca7e3c4570aaa3f1c7d4468f81521a3a7e3c5f10be602027e0cbfb18123fec6064f799d4e2262297c52f0b1a13d275fc06900d6116272bc525095e13c22aacf790aaa395c7d18ebe9f6b2eac2178b689d57222c7554f798aaa395c7d18013060e0c3c2f28f790e621f646ff8fa98df61a327d1c1b9036234927c7c32317553a067538e8117f53de67bc87351e053de60428e570bca006c00b889502be1a3c0348f6d9ca613ba72bc5551dfa395a7a8c34b06163c5e15981f89dfb120424180129d7f12040094e8198121f8c6064e578036005c72b88750e9613cc22b80691d7e1a3272bc5551d0214942998efd0eae395c6ff8f03002606e47818013036a18ca781c30f060e1f6272bce570df61a4c0a7801300f20c1c0fc88790d193bf600d84f308ae39d4034801702be17ac34a4ed991da464a740c01b09e213b4398875700d2161c72bce571ceb06e40d886929caf005c009807902be0c1c34a887903f1) (ReplayFast.packedGroup 6 0x103c34b917f23b2063c2c486dc8a0314040414f7b80223dea515c3451455476635c91d8a4eb18d407d8670a11b423411452739f2e18d282ac0151e16415241ec563107a1f5a938c6b70c2149be19f85e5002e057462880df0d2a1afc1138e74a4db084c9334dcd877e3732119c1fd046624ba935c55f010549a62af80149f4b01ac7d2526789e618d234ac6970b12432c27acdb708260c1c15e44f38e5e1cc401d44578be200540ad869687ff1bec1ff84570b261a5427a84f30be2331a932d2531a7b2ecc2178b708d2b34f434a84af0962498e37d91449a7b1d5c3a583ff0df6115c2c992630f3e3f2c45f91910be222d469e52638e9644a4930c061244549665e585cf176d495639291e2a47b0d141a6906d145540264bc8686927339d419f82d712710ffe22b86090b26402422b860907fe13a42719244a46700fc01d8632a3e70b643ee4fa996aa30345fb8b9d16de2ce410583b30351115e22b85f109623ea21aec35d16e546d633590d6a18746bc5f5923f1cfa38ca1aecbc717ae2d645fd8bf106ba2cf285dcb7f0d562dea82ed25917d53a1e52d91f298632db45e88baf17d636ec59b4939a19610322f0c249062114ce2f889392176484c00a452f96fe13c64408be888af430c2f5869509e20ffc260877124aa417420b86fb18a21a3434891b52466318c2a185871bfe100c22382e30a5e022493091e508ae3a0429987ab0c2a30c474381f3247a317c2f08f78a4c31d2c3d08c319ba630c282ed2550bd61a541ff86fb236a48cc1a5905ca4ab17ac34a83ff24c21bec3468c6324aa22ca930c5eb0d2a0ffc73186fb18a2497e01d803f0c69102e20587dc9cc70d2c73150c38df6430a901c4030fb918361a5860ca187480c2f586950d1a1a442b18c5102b6430c7fd525d848a0c42929cc07181e495c5fc52338d1a1a442c3815500d9472e4408b84a2571f946c08e7c9da73b4c4244e67a3962d62719ce3317a5395e2178e7c8d7730145d790fd16a5183615c841489e31a541ff833f09e218342c9860f22fe432c7338e748c1b13c4306865109e2179430a80df21ae1a543068e57067e0ffc35d8fe509de479489586f90a1248cc57186308d77039c72b833f09ca432c036840d10f60ab415887368c1b1a5427885e524a614cc30686bb0eae496e2758e74a4a713c42f2861501be3dc434a84f10bca0ffc86b861501ce037c929925d0b0e1a34272804f0f6624e492f86f924b5497619f925ca4bf179419f8e570f5a139492ecf7121964174036525b867e085c00982b3048a0cbc206836b050d494e2f28e57867e1ba2278c695067e395c299925309e149663558bd0a4af3af46118d5e9caf495c72b91e2a4af1a5419f92538e963962919ccb7078e48cc8f74f179e2e004a926d219005147ae5c38b411e022dda44ac5e523d622546ff80870d1d25365c2888117f91ba63a5887a8d2b253434a924d0dd2494a92ac7cf10f5494e2f28fe509de164c8f588890c2949465f98b51175a3bbc5b54c8d84163234777524f867a0f1c844887b03da2aba926c94d0d2a0ffc3cf86512489492e5d6846117051a5634a84f11cae14cc8f1524996922e945b187f516351a564a6879f0e96346c8c887571f9601a434a8e58a42b2b1c5e74e9191022dfa719cc0d0d562fb2563d21518051a5643c8695127237824a6c94d158e3a441ff8e3309d24912923c89b20fa2d746e58b8ca48b478c72d85bb0a11490e83e922b16b949061a0834313d148fe44d88971c621f945ce895917611b9e2f586e70d1948f61c681210729199633290d6a47718bc91cc5b90a1135ae6b58c0aa39f02bc01d4d6b9ad62e7c8e78c0ea46f2e845ca86ab172148ce0db9232a46b26dc7995233835e1a4a910c0e30c2942ee2b190ba805f00ec01e802ea0470cf41e18370929b3a443a583ff129a22a445b85eb2466408c91a8181244148d634886950dfe37fa919c6fb0bd630d44a688a90d2206047ae8cc7244d489643c839500c6489401e43f587ea23bc4d85231969a2fb487e8ba8a45f2cb45a48f09174925362f5894ca43f2eb487e8b50854b0fec1fc82f5054925364a687010d223a440d78087243e13a4913c5091915408e3808085010e30fa4a6d227129a1bac692868f204548b60088153241201b2915c42f171948a67bd887f2099253691492270bca480c74884e909d61d2c1ff887b11a21bec2f28c351a4a22cc34780b51aae211c3da80131e162534017834ea453480c41d83ff1cb5480e91385e507fe1bec90152278bd6487a912c87904960e52911cc0111022e22910cde110f5487e37d868d198e464290ecbb108c22e1a90bd21716f53e3e7c78b4ea4371cd490cc0a70075485e2308ba4a42b1aac5f452138fae0c243ee5211908e3bb2907d1fb01014836535813307be0762905cb9d1b7a2dba904c84705561f62903c15900fd0ede1a483b6a40b308c4ef5203916647fc34652018dce370a8ffc5b71bfd47f616c8376a3f71cd48c687d8a3f31cd415787dca3eb053c0ac91f500d947de318887b02061cd401d51eb8d1a47ac34a51f59e7e01fa8f9c68f06ed47c61fd83fd20fa2ed42308b8aa3df0e3c1c6803b04963c2a8f5c1b30d1d47a65f78b3b0c7a2f528f2cfe509de164c3464e918bd63a428e5c20b16e54656008815e9eb7021c6ff4e918d761ba6299852523c5))) (q (ReplayFast.packedGroup 6 0x21948bf928720fe1a342ae86d690cb088c79a44a18bca20ac94583610ee2396c46884a1093a48dc43284770d8645fc11187a90fc21d2442c809b144a3784509869725ff150c76052fd8a0a478a97dcc4717f94be643b874d06e148b68fd922d01010aee39680890ac64bdc3ef82bb03ea3962372ce5b0dca48dc23b852920a94bde2b18a58a5eb32e43414cff99fe22ca3d4cf350ec21ea41745281950e0b6422c50f79fc6427644b889b1f361fd420f8bb09d1f17ac34881af0a5135de5ff8bf3242a11c251ac55d1469349635f86c30bca193c4f5c52923c63d742818d76923b43dc41f46e588ee48dc78546bd8bd61414747459b80d2165c6bd4361a5021bec45b806124c21b94030836110d620f4603859b01121af44628bb3181e2e7c5ea88c317de1e6c5e286390f3a2d5c58c8ad915223f8422f891d1a4a2dc248ec6ab12b2293c4768a4311de29244bc89d7077e3d941d68f391e7a427414f82a11ebd1af645b80610d7a4984372c6e51fc2121c7bd46e5890a3f8235ec8410b3602240438061181e0d84945879b0f3a2d5c46188c517662fbc5cf8bc50ce6396c22f886509121a641bd86bd1e3e2cec0e483b91f12010c4cb899b124227d408d81190e2e070405086e501e624744f552f1890601fc959c5f3256520f6396883c958f2f3c5639276a593069c0be9194a51b060422c52898b121a5a8bbc83b100a1a0a692c5eb246e122482a8ddf251a1cc41e28671207d2196692907f03621a3a41fd2f51a491ea639882be8d071cb478187d9137e1d821b0c6fb06c24bc493045338ac64b221b0c8b7118a230c0308b9f181e2ecc20f8bf918022c6456c8a910ee22fbc93086fb1fc221ac432845f090e12147bd853317aa20fc3558c5b180e1a0c92987eb22d2292452184cb09a62f146c289d711de1ea42ff83f916ae028c0b683608a67018493086fb1fc2121c2428f7b0b36117c2f58bef173e303c5d9841f17f22c6456c8a910ee21b3478f87b3178a2cec1298533180e494c6af84cf1492290c5278d8511de23b487683f907ee3ec4162829f054245dc10745338df63c7c59d8487090a3dec43583ff08be21944388bef17662e7c29992890ac632d48bf89950fb61a3c16b8fb123a62dc241fc83f0ac63f9c88f8fa50d1945de4a39176a55312147bd45338a664aa469291f525eb1a3c83f528990762e7c6078bb3083e32b44b689590d321bec72d8d2508be4a22979c013002a270a978c47f1fc14bbe41486ec8d2b3e9434a505da0ba3022976d195002a35da975d2690ad148de37d81b503624ba434b46838d0648dc58f905d0fd644145d2915717514ba62949272a5cf12046338080a5cb41f444c45338e66159429952e3990215524c2c87502ba2614877527d80ce49f21b1c3631d6d2a762f88a9ca5c303dc01d52df975225645ca52dd81c640f27ebc833109a3f5c613499f818e16824b9d079133e25ca96dd16f0d5a168296ccc911e494b5e3a085a10e7d19267cf86148c8719243218bcaa5ab17ac3488529015e296a969c15d01054b463348610a07b179481e52cf85c60b7c14352cd975a0ec45b552cb8bba14e2964ca59234d0bde2f2815d069a0bda8add15b22fd18fe122863ea58f0ae40fc52c5830a061c1b94e5d9cba4742961c66921ad4b061a58412a57f0c1c2074d7b8d1a35ec34952bd8552103294cca11253140c600a9030a5771794308402f8792353456b802ea5730254048871c9a9b0d1c6a648018d6e179432686108fdf1fbc611880085ef036417b52b78882088419f8370907f1cd441e883f0025113600d8733089920fe41f91faa56b1ccc2b28a58a4ef2e644ac8baca19f2e3c4ac8ba2939b0d3493b90cf0021174e4e685d298cf1cd41a58c66a5670d3493b45d3984e174c0e18718a34f45fc8d3527b8e66159493d52af900e15742ec84e50d7e16627bec0111ef928ee9578e8514754ac600588a8a55f103c2068155255947be078811483c30f0419e85050a06078456b91ee953b1ccc54e52ad856201b2955cc1112854aa62ae8598a2030c7488052718bca19849384d998ee213046cc83fea1bb0b5c86e52a7838e1c72952c1a702fa0752951d07f0cd23e7a93cc20b21d937d65098cad1bea49e463552a18206338e281803e8c97338c596864b176d4a7e0f0838ea53b037c83f529ba536089c6088f98a5370b8c405872d043e002c2ae91209e0f30145f58f0710b14a662a187bca52f1a5c0c18cb8877b107c1de52958cd2306a949c0f50075493619e876106ea1cbc398924c9f2b1d5440690c49f2303841bc4c1b8bca306a294c6350a5218ba62bc977195a277c64087e118ad33d647a8f948d7b18dc2f58cf51f2218bc7cb8eb30d1a1a5c35e8f5ca52317ac6ef527d8bca039c93e528f8bd61cb43b0887b14a607ac1a48c4113d106660d18198877f10941fb43b5876a0efc591419983320462332c5e50d6e1992946c33d0bd6377c39787310e9a49343e9528b8ea60ffa63fcc7f06b54a2609c914ea50f45fc6925285a50a2f1a7fdc483090200447fd5281a5021bec7f05285976e1aac5dd52839bbe49827fdc48109063fea935d26b1fdd4a0623f9260a4ff11f423d8012a1df0d34877527da2fe186234ac33f02ba1a54628527b8a0612fa2acc5f10d221a340aa855900d949e634c85430d1949de0ae8c512086) (q (ReplayFast.packedGroup 6 0x1cb491b88d123b2203c97b92091ef503d60308b9f18020d843b886730f5e094c09d848b01ea1a2c60781a70bca2f542bb86ab118e2fba2bbcc0f180e302c6238e490aed1a2e45d813a81eb17ac030836101ea21144238f7b0f5a14a4246c10524c104ee2f5806106c21a2c339877118162e7c3d78253176604ec45c8bef17f2301c3f180f5110e20a460087ad15b22a4447186910d1a247409c868f0a8616dc5ea8ec11092285450d8a1305d636144bc8969144a1d0442d885903f60b242468b7123a64c92246d0e708ca123479d8edc91c70d8434586730ee201846058b9f0f5e094c5d9813b1822238c339877100c20d846058b9f0f5e094c5d9868b02761b1c36288b901ea221c3d68b71265219cc3b8836118161ebc129813b0d822f5434c8bef0f5a316c29480f101fa2cec96c891f1b751a2e2f5868b00c203d442388451ef60d843d689731d76267c60888a3260e0ffc93d499f9312481c348497380c22ecc07a8847108a3dec3458b7106c21eb40308b9f1d1e14a407d88b90d82041459d8bef17aa2e242308f428d17018407a8bb317f20d843d687af173e302c60787f5220a292493088d10bd6211c4228f7b090e2fe46c28d9905e6019c7b6887b24f60eda07ac06106c21ebc3b880f50d1622ec60085eb034f303c2458bf91816301c3f1882b173e094c3398df5144a216c18985770d321a44346854318d6285450b8d85149632fc4a48e7d03f60f5420b83790d1e11e40d384a48aef302c603882b17f21f8c42d8859181e2c2c62385771492292c6c28a17197e3b0463682c912e51a2e2f5868a92c717fc4a5c0cf133d1a2e1b08061173e19cc3b88c0b0f5e094c07a8bb302761eb434590a891c7113c110902324c11a2e03086730ee20d846058b9f0f5e094c07a8bb302761eb436286c70d16258c91b89ea8d170184339877106c2302c5cf87af04a603d45d9813b0d8e2fe460387e318021eb498f868b1cb614a46f183871cb11a2e608882b1b0e1cdc459868b03ee07b445188a70d2e0ba42a183131d821af642d820f9422288a09dcbf9180e1f8c600882b16322b645488c0f220a107c6398a491496494c895932d064236146e48a17054232fc42c8ec10aee167483c89c512960164471820f08ca04ec2a340f58d7a22ec2f5806101ea30d451a4c9fa3ea48b47bd4a35a4c2258e990896281eb1af4608881300c203d497b92091ef64c8493040f58d7a30444098f3f0d8e01849878bd506c21eb43d78733116627a422f9261176622e45f78b9f193e4c849918b711ef607647a1856316761a5c1e780f50d1e39ba35ec5eb00c20d8435e8c3512ca4982210c41f220a1184210496599fe05cc4b1d2a911651af60308bf906c2302c60787f5173e1ebc60087710d32225c5858a491b0a32fc0fd89630d7a0f544b28a351586112c2b2924106e1259643b8dd111651af694184c10f5e1eb439a873311a227a435e89651d3a49824b1cc0f17f230041b08c0b0fea1a6444b8a491b0a32fc52188ef09821eb45b88205262e49c45ea84cb0d7a48dc7bd82eb12c6396c294887b070e4982996c31b106631ca98bc36119fe49824b1c7b715b22a4439a8733116627a422f809f077e236c4b19016a5d3207410e8760a5ab304445182270ec11ea6346869125aa4c9419e87a8a3db2e745a18d7f1719049e5a48b4d167e2d146dd8b20824b1e8c3468f970d224ba48f18f5d0ce2049c0928181050e1d5445451458b6e15a23d4c8a919661d540bf83768c4b2fac0e48b36850308948e942739176396c91b82730d221a3434792e905023d740578de315c601a40c084f3264a15a4454887b1f2e006c3aa91e3069e049c1bc4273a46e396c45d86c50d8e09cc3da85291eba1a5c1408de313d50a0672d932302060e1c9348c61007509ce45388a30d8a304472d88bb25161e8c1118761262e47b443b8731228a49b43d4903f050209cc3128390a6571b0441f49738b3a0a7c4b98324a653451c4f5532797da2f4c5d88b6f1b762ce2992c5291eba02bc03491510a0615a298bcc111cb648dc4519316a1531a4429492371eba4b5472088a89bc7021c85449eb8a5227ac32e8de3020d4c8e24288b2a46f48dc72d5321890e22ca98fc0870032157c0af8696a63b3e64348931b85c64aee0c0806ca5474a8c95d5307a3b61f3c98349658a524c6c176c1011e150656249849505da06544b2531ba4f600ec2944a9d89ee2a727b6c8770f9e3db4879531996fe2dec5ad8f251649327e98a88b3186a121424380791e16327a98bd1ed09114c5660888a7262708848115311976210645b7530f8bca1b04348891d13121a340a7855d0d5247d2986cebf0ad14c2e2dd85b7097e020a984c87d17314c1e34b91f9240d4c163928cca85e74764179868ca1ff284c656905d21fd451e2dd9146a0bb1a64719921520ba1a343f292fea0eb02bc6f186970b121a420ebd28b107e1afc8bf86c30bca1e8c46881d7228a21ec6f086971f2e15a497491e3003241d28a2c72f21ea15a48a241d79e3e0f2402781d7259e1292981c989252f3e9494b51d18e5a17ac93d852910f63c2c0d7810100761a5c0f587c70ec103a62f2927b0c9e14a404d861715be474478580fb016203a293ad27520aa3e943468691035e4ba293ac5eb20aa48dc94b850924ea491294bc56513124a5c22653018bca) (ReplayFast.packedGroup 6 0x1b9459e83d318bd1b9620c839703923d0c066846106b62e2c4bb83d1132a43f45ac45f3917a03d45da80e9112218dc5eb8bfb0cbe2cf42f98bf10392300c60687731b2e34945e386991f4a173c268915d0e3a33444f880bb1b0a0de40fd8c7c8be72e845b9841917f6300c606877317e22f5c0748f43019a07241d7845f08c20d6c4598b8b12f625f44bb8829141a24944ca8dbb0236126c078804106260c8c1c7839316b221dc43c91b1069208c41248df126162b2c3b78a9d109103d645e80f50be60f1c1ee8a350dca384a51acb9917d22eb46bb8b35170627ae52788ed1ea91b9607a85f3078e3a4445e80f50be60f1c70290bd01d217ac6f88ecd1e8a1b945c78f9b21c51b9635583dd078e427452788ed0dca28845958b791eaa2e8a372cbb1083e2aea2f9c8bd01d222442f9865f163e3f8c52689f517ce2eac5fb88910c6e2ccc0e4871d0b9e365c5de45f381d2224445e85f317962e545f48bed17521fd48828a491b0a34cc68c45f381d2224432f80e9112218dc45e85f30d561b945ff8bad1aee2cd40e48a4d13ea1c742e78d97177d1b962f986ab01ea03a44488637117a220484e8a4913ae35f42ff80bb1b2e34945bc8fa5067a45741b945f381ea22f45c88bcf174a2f4c596841f0fea22645248a4f1b0a23b465f922f03f6181419e902323a630dc75f80db0be61b746634605974a485c4f58b7a81eb22f43028a3501ea37443728b3317562f9c8968b688dcb374445e8605146a03d41cb86e5172a39145f646e5917a181451a80f50d56491c52489d7110203a4372931907a246847d48773139e13042f5865b1cbd39165b38b310fea3e4a6e8c8bd0c0a28d47b383e51cb135ee5c6912d164d28d61cb8b9917fe2fcc5b58eeb156e0f945a840f597222f345e58ba516c62f4c6e88c2f07a20f94527921701ea2cb2302c8bd01d219cc6cb81a70cbe3bac44086051af61b945f38b95146a2ea26bdc04f179a2f2c5d28b631ba22edc3fa8773185e292452590031b9207ec73c8d6e946b2d9c598907d0fea0ebc72246e58dca2eac5b4912d16651b963558a351492482c37290ce946b1aac6c289d71af628d48968b391a662caa755c5eb0cb641540d881b524e61a5a747ca21177d397e76685409b3f1ddc92b4d3581d60dcc1ba8ebf2635349607488910cbe196c2f58d99198f0cf4348887b01d61f4c1b9924f04424a32075c0a902fe03aa587c77921d928d65d18b29019a3d1a4f5c3a31f1103d64768fb081d303a445a80f4824b367c092497396d22cfc7218b5e923b34d45e94125803217cc8a2869681d303d44f580f501d2300c0928bff17322fcc3fa891d16d6277c524897912e6230492840e981ea27ac07448019cbe2002074ca3501ea3aac2f2865118f2467c74789690f56331c36685031182184430b8d25243238a48bf80bb0e6a317c074903524121f841938b0f20562d12755ca35024a03d474789690f5622fc4608c5f1cb3384c71490351cb21fd49728a491b0a3a8c71049c38022270a747c0f50bd625a4294865b0206041431685050a063c2c919888b1cdf12147d04e59973a2d547198b6f1762082c1d681a89ba32f4c9248b908c0b2f4c5fb8bc31c662fb47e28b6f2416134431c80cd1492275c3024d998bd61a443468f97233135ee7888b689adb165c4134d6b91022e1a64fc7311d712c2e03f808301024bb23a6c03f01064b2a3a4c74d0e92493251ac0f5123a27ae3cf896992d203d2447c341111d247607a891d12e71eac4b4c889034d24762f580f5024a1ec432d85290c5a397415d85050a0621ec460888b123a1cd49868eaa923b486455746b985ba0b7c1bb42f380d201ac2ae86b905e635ea471d149112d20065a483bd17491ea600892f28dcb1fd4871468b83f602ec844457783ce00f20d3c5eb034e18ba250c3c71d760cf4927887b00521ccc90c444d8392046a09dc5e518f204ec8cf41d78032041a0d3c62d02773e5c15d4125917a03d61b0806101ea04ec6058c012516301c09281a70f462f14226880117de173c2508887228e21246b68d570606075a226cc0b180e303c3f28c01105645342f58b9f118e2ecc8828a4b142e1ef42a182e98dce0aec98241a786c20184605813b180e049460787e501ea30043da81a7228e17ac294907522da0aec2a18ec1142e292c4a4929124c10aee34691430d2d09ce20f90671afd069e0308361027604943b88d6b1cb611d49304125827603d49458361117209cc0d38887265617ac8a388491aae0c2418181251822229c451822305d109ce03080f511762ecc1b0813b11722fbc9458c01173e302c3da8b570bd6069c443932b17aa451c294907522da09cc5b892d50f5109ce191841911022e2407e8b3b201629520d3c5eb06c203d4139813b81ea4a2c0308c010e5a04ec40587612536069c440928f1711069e396880b0ec2219410c8c11089a27a489085f30aba4c7209dc5eb01ea0d840d3813b0f6a211c422928b23a104ee09d81a7108a211c07a928b26021e8c4639274834f03d409d82bb0dc904ee07a928b00c204ec42288471ef6069c4c486910d1a05640a7855d13d201b410e8f34834f018409d8845108e3dec030836111a21c946658105244504ee0308bb3181e03d43968b9f06c204ec4c48c350d221a344b281390aba2e2421087e1193d04ee07a806106c2)))) (q (q (ReplayFast.packedGroup 6 0xf4c78786f924fe00a2888c34522520f44888873525962b5c0ae810308fa32d496ac07907214b2e01d803d07214aa632f85eb1ece03f489486f921ea18c2344c68923cd32561128c94a54f42d452a46bb975e189435d52a397e62eac5a78bfb17ea4a863bf83231056393294dc47f1a9935765fb8bf317ce2fec6ae8bbca5233924721528d86de104a4c2c15d10ea26149468696a51f47c40098efd24114a362ae90caa0db1c0497850478e621cbc8369046a19b1cb419f821f258d3916722825ea09b0f7482650a18f420f6c8b2504d867e432c8668373044e038403646898d1210426fbc77d214128ae03180151e1641345158df69fb73f6c38e527b88563b7293ad043057949b69268edca4cf10bc784524d88ce0c6c24c52498b9e363c42f5241968e01ec5a0523790b6376424d5227a54e23e26bcc3451af140ee81d8ea29b0f361c7d952179be621644158b52a42b0c6c42d520d890648228f8d1f1069a0574847520982b6183490349c389023bf424180151385481e042870108ae4bc2900c66f0f031eac3c044578aca115a8f8c847056e402c39991eb8aca1f7a204c6ff2172158c4228c6f1fce3fbc34b8fa51ada10243ed4d8b868a0e3c6c58394a2231ccc88851d18cde1e9444849cd810a056c34886970b123a647d286dd082606344e691d10ad2006c15e51d18aca0ae403f50418f4241028dfc2251cbe46c6148828d05fe09428d4c88116ed4666126822521f109b61e7826ca303054c0c840f5905603d28bac011002a004c4f05163875e2c92069c39909760d6c10280d2a29320ac5e851439eca4b5a4a3c01900360d3a2c8c5910bb916a62d4859f10b9084647b88fb11a6251c063835b06be0eb410850ff88ca439a6b2c0cf1ac943f606785fea09f1fe482750fb981e2c7c5fc50cf8096433a4d0c105134122c61a888b0a167005c8594a57802e295a3a4c74b0e913dde37e8f768e230244388477587b21dd207fc34901fd3d1e02d8f46a1d70d24875402d875e00b24e6c15d1399433e334920c9c6f19bc71b474d80721d32864c89323e1430e24191bea16746040b250a98742458a52bc34914ad427636092a2a10b1dcc99644f5867e13d281fcfe7207d41662f19058a0f3178c842471180421c424c8cfcf132134be3818d2e8a033f9c280493980d624e244ac60f11293c5e1a58f16801f190400747758bc61dd26ddc63d1b75419e23f91749cbb21e472e505d8d864b72805c84725cd3f8e2f8927a9f8b21d49364f9390ea499a7b6c64d2401345e68b898899830d0466041d18dee07427a3c2e723513c862f48f209cb3122c72c4f3b8e624ba260bc351182d347e1a08d1e9e23022487d4eb98ae641e2531c4b114c5016e173805a9ab30f7c6ac4eab8122024c24d4da790163d626bbcd4d048e12144a74cc783861c5a63ec831184d20f6402883c963f1cb4405875b1aee1d72565cbf3179e2fa45ff8bfd01ea2efa2a8c62f0aa218d255bc65b0c5e4a84316488597522ebc5d180f58fc6321a05ac8b5117e230405a85eb01ea03a444283c7217a2234317862d117a2c7c0d382bb1e8a39742828cf31bfd221605a8885111a069a442c0b50bd603d4074865b0c5e18b42828503117a0aec442872d10f60e04058923303d607c43af875d0a4e1f8440787c71166117c859828b18be38a4506921517fe49dc85a8da6941b40cc9728a4f11da22048f54885a0ea37fc2b484f31d711b9637287830efa2d52372cbc30efe2d1a302ce5f044a0a44146832d04a102d605a80f501d2224432f85eb118222f455b872d198e2834981887b1a46221464540b59182181407a80e91122197c750804f0c6e17ac45e80b51742300c5f88bb516e6303459e8bc708323d0c06681c90b9e1df4696845f08c225ec4be88b3171637244928829228e2b2c42f8d13153a0c4c5ac8d57051d02d607a80e9117a1814448865f1d4217ac77580b5159643fc51286e5172a2e745cd90e9171d1b968558eeb20fa430c52486e512f231f2565c0f501d222442f5872d26063ecc43d83471596394c0408eaa8dcb42ac3728c33225a35ee5d190e9175d1b965d8912d167102d607a80e9117a1814448865f1d42366434c80b50dca42ac6bd8b948dcb41f49238a491496293c4bc8dc911da15543728c7d975234b459840b58bd603a4396930310f631c40f5834f016a02c465a92268dcb2a7c372835b019a30ca302cbd7172203d407488910cbe2cb45e58bcf0c6e3a842f588bd18fa36643028699132a32b49234eb98b161d6a73cc2252045397e10f90c89cb31b941d18b229c8b25745174dd1843e31c26bec75b1aef4644692d213137e1f7268cc3dd1f9d331e3968dde98fb31f4396930310f60d1c1a48a3698fb2d8c5d283af1796072420f8bd3157a29d45e890ff21861f94415912b053e0a6c4ca89ef14960c9c79e8a170192417476e871c963f3b3443a8d210bba16c455dcde311652ade64f80e9153a2aec69a88770686378403480670306209455b868c95771a4434b8fa50b121b748ae8825031a0dcc43b8343156f424c3ad4a9d810e221c45981b118321a4434b8fa50b1220942b4872f0eb528d61f28fce941b1cb498191da81eb22fc07a46e587320e7459445f3979a2d8c5e98ab7169103d646088bd01ea300c5eb85f30dca2dcc1e38c4a8dcb30345da8bf11742) (q (ReplayFast.packedGroup 6 0x1794339865118f204ec57182bb25e21a44943869905822b3c0ca8c5e959f1cb488c41959d4a19444488397032a2eb45d88bab0fea1dcc4e784c10c2e150405d90bd2521065629787b70ca222441cb92e525462b3c5248a43149e4a248368d8511de23b405d8617098206545cc8b9d1f3637bc5cb41958aaa482c0ca92a908c21fd45c04195885e32bc1df8cf1038e078c0518194a4172ce47aa8b86959f482c93a8acf1f354b96752804d1e8a13048d18e139c262d445f992c58f12273a709ce130ee6273a954c46125522e0a092c64900d6179444381251fea47fc43446498bca4a1c8bf8648a56f006400d834f1d6d456e06c8616983719ac2f290d701ca0f748ad866b07ba306c1ff8890a55344145248a4f2512361447680bb0c2e13046f78b331eaa2e02951c667198541b65248a4f12f223b48368554a5234a445c6832716bd4a4693a92899492293c4bc88ed11aa1552928cfe524a21f6a93ad2e50cda2d72928cfe50e9e1f7a904c3db256d481e9288b98a0db10bc1ac4c6398e23c54114806b09d905ae5c68b9d16862e6c5d0816b16b91c0634b868d03064c7a2f8c15b09061c04042808720da3b7c2f8833f0d22318c7d2932ca4074b140ec51e3979648bc5e94f49810a01fc1a68edfa4ea1052045c08b17f5003e5fb8b3916aa003c5e14e9997563b7c39f4e97856220243ec46c5a1da1b12701c5210e551b6e0ae86db18a1318e74c8e03147701a474b4811855a104a36dd2890db51b1e00a801324bd1b167a48bc08d131b148c48c110d8e1aa415886888d27318c43c8a3b1022157445492030d25318e43d92ab18c6204c45451b9890612048dc8a2a9b573a044508dab080d458e72c9162816b22fc05a51d98b6e493c34b815d1c1a4c2a888c3d11b9d43be2d98536a1771dfc6bf50478efe42fa81fc97316dd3eae6018bfb181a2ed45b9903b16b13b365008dee9d1f1cbc39880809c1b1cbc398808299cb0d346724df194be0a426ccc293062135768d48bac990f07cc1264acb98a20acc154855901012a7639682b119721f724fbc9cd0eb6162c0364943a3b2250a4e6c75f05ca1d6a442c3991a75115e181815b2566183403f4303810a021c22b40f587ca3a7a05ac5eb0df602d446080f50cb6478c31785050a0622d445e8ecd0d2a3c2c24091f11cb64acc4148d5724be0d2c927913b1be23a0420b8303020e48042038551175a2ffc5a88c0317fa390c6fa8a248aa32204204cb8b16ee2e1c5a090bb25222282203ce8125462fda181c65b251a4cbc1d4804d11163d1207ac8c1117a0c0c37d80b5116a221420484070aa203d44408bcf17d22ffc7478c02910b1bec05a88b50d2a154418185eb20aa12048f88e5b01ea20a44408aca8d2b021c62a84832412221a2a8c6fb016a22d418185eb068a1bb46e992a9105215447d5835d0d2a273420485b71d02101c855868d110a3a6498d842f03360a4c8c149cd8df61bb46ab90f5075222348f14695810e27322a8c6fb016a4aa402786ed105222d423f92b306060f442a891111a9a373c0828f0b1d022b2c935903f0d323e944448339052207ec2038f2d0e82313c525889717ae321c5f844079aba2f32181c6fb016a17ac45a924f267e36647d28303153a1a54203920720a91a5637d80b5116a36647d28a9d13ca0af44fb90470d2a3a6487744078bd633cc85c840719692a7645a86fb090247c495989e5208e27da181c6fb016a4cfc2f5924f116a1e8499a92e9009e2a74181808904a222344a743038df617ac82a84811cb6355c1818e0c953b493c043920715394cfe2f5924f116a1bec23f8dd325663f14397803ea64b1cbc6ef52d780d2019c4134ad195122b445888904a5ab2a045648b09120927de2f5924f10f60cfc114875d25162a3a4f2c5971049278600e89f713c243a44f24c8797f630346438bc6a57f196c834528d81fa0f4c96a8f0e958f2b1c60149858f4e4cd237ec5eb067e21ec6bc803f02ba261437e862b002202e41b59156a49f1cc402f5157a57e104a7c9c62f0c5a03dc28184f300be313234ac7310e5e1a5401f8f92a033455c6118ebc9f5717ac19f887b25ae0f1c52b80ad03da4b2c397924f21ba03ac9464f77820a3c2a730cc4d020e39826bcc34b1f5515467bb83d1068a17ac6bc86350aa20e3c123869708fa01e40ae90189eef0f446e78f7707a2373c9925329819a046a978c5eb0c5a18bc978850526514cf699e8bb70c7a2caa99ec6390c8e2cb2974c5eb0c5a18bc7cb92e8a67720843ad53398a7e14f42c685dca66f2e545e58ba916622d9c20c8d2ca66b0f9467d5333974a2cb41d18b7aa37f1e841ed91bea663320c03c8cb6a65f0f4483446958bd61a546cc532d857a1042994cae320bf1a5c82f8690811730245b98bb5181a022c5ac4885974a22145d840f581ea2dea992c6f90dfa188c0318d78a6432eb49878bfc805b18f4016531b97fa2db4602903b16a54c5e0f983949eef1be437e80131eed373e1a2847b1b9d4c3e5ff8b51261b1f8c721530787320e8459f530596b62e145bb8b8701162d0207ac0f517094c0e4548599231103d65c08b8316fe2e1c07a8b78a6032ec44428baaa5e71b1c6088d1b1966088c3b14cd599aa36ea978c5eb0c5a18bc25b92e995c61a5a973c5eb0c5a3e5c34652dd85ce1172683c0fd1a0d4b5e1a28f6701fa) (ReplayFast.packedGroup 6 0xbce05086fb05be3cd207fc6fb01fe02842f286b7186a3db407f80a10df6179416f82f30d6e30d409280611172303c651813913122e7c7bd884712ca2e2424e872d245a1f8423c449d824a01842f280a101fe1adc61a86fb117225945c48c0f194604e460582df173e2fe43fa84798842231c5d940ff824a018416f8b9f0df603a405085e5093a021423c872d0a8e1a64361917f0d8232e410e89cd181e1d7427181fb044e088c4f48b7116ae093407f81a907362e222a3c9890d1a1a442ae814f02b201b465c821d13d111e624e812500c22f146058bef0b9e30043be8bf90a8e1a643608c0f0fea238c41484788a8f127404386fb014217947b6449d8142179424e872d14b630d442292f722fd1276030812518160b7c5cf86fb014217945fc8a5b011230d442285630d821a5c24e8e5b181e04e45b8845f0fea151a52dc12500c2296c7bd42df80c21bec0508125234e47c42998aa7241a3dea16ec5e5010e3fec361917f0d7e30ec79f85db10e60b5416f82dd1882369403f47019e7e179404485630e02020c3ed8ecf01be26fc8fe4ffb93121a34348855d029e30ec8fa4f358bca26248f2883e903314cc7fd88b2893f089c79a44799cb611e4468449d81421bec07485e51d7620640d3812520aa30d465a90b911a21b0c3058de1093a127c1b948198bca1b044cf88189fb3056434b4533908a158c63785329edb26243488509035e322a76bc5e50d223e7c83f4aa78d82204c22388a894b71bec05091f101d2211c04281251cb611dc46888198bca1b04995898923ca13ac98e8da68bf71f6c16a887283330f141c740a18df6179405086b70d1a3e5c7b640af910e06c445940a18df604942f28061178a301c5f78c01154e303c05088c51816173c415877d0fca38d45128a131d82150c346869911c502860928061154e303c5f78bc50df62ecc76b81a701d22e7c46886370ca6107c59d80af0d3245fc304860b058217ec93080a1044e20643b140a1867a07246038c0f18022c6456c8a9117f2226c3bb8a49149a293c9298d85124227d447684c521da1c7438b81fb0b8a144c1ba91d3072e2d5c24d81990232046c18c81ff014230a22fdc1c9173e107c58c8ad915222dc48ee83af149a293c69d89f511da032438e8fb11e7a17142e48fd8815f04940d386531676179434686911f2e04e431a8ae3035e02bc34785fb14b6396c22f8383070e0dcc74dcb71229e3e7474d4ed7824a2a9c37d93211dae45fc98292609daf1794346869118a24b9c7cb815b0ca618d457185fb0dd92a9e37d85e50d821a443468f9725ce18d43298ae3035e02bc553932b1fca0bdc8494aa78bca1b04346869102aa2a9c376847f21a647fc7cf8ed6a60b11fc982532d90c6396a990c12511a14c6e199822105214c2e6d28b0aa60b0dec1a286ed2086210c420815b14550876398821d0eb93b6e0098edaa5d332cc03688a905c61d72553c403154e22a271dc3451c76066a972c843090222ca7b3c32b1ecd4b8e1a5801305663bf420652a9890a09b2944c15920bd4a1e5d9842117111e463c88bbca48b1e1c5fc413b802e115409d50c388ee23427dbcc0d181243445fd4fa197462de45518b469f272d9c5b78d6f16c137760e78ddc9ecf176c43947eb980e2fe43f58c0e9daf179436086189d3301845d94e2780c2302a6d0c06117dd3626527897920da23b49718b8c998b0aec2b4905f00d23d720cac19516cd0afe0e38494845b0cfc73a844105ae104a0cac42f250d04ee15f822c824b23042f288bf116a22f40ca86fb1ece194463c8103020a04ec3668ab7233a375c4d08f0b05ee3eb472d902f1f420c247408829024a3edc434839703363eac34c84c1082e49d44508a491496293c6c28dc911da3a6466286bb1dae4c3a09dc6fb233e19440ca85e5027611fc6e984b92489215e5da8b5917f62e846c48b728d2b0eb459042f7868e31820cac8b518be065445e88b51182179437d865118f2467c34a92a910ae4bc43668f930a06306c3c082f71e163a04919927509020acc1a58e5b081a20a420b8a3b260a15a434686991142292c6e488812641215e0ca86fb18f222d445e86952552467c32888bf1182179497492e71f2e306c17b86991b42493c07a84f3189a345427190c322fa396c05d81211052389c5d88ba91746215c5d74e27a522389c5fe8b8316d61f949444e279c4e10bc8158d3aa5232e1c4428b6e9b43467c63c86510bca4a448be80bb024236843b88cfaa55317948f88d790a663c2a6d0ce811b422eb45d88ba917462ebc2e7882b11c536862f28da125522e0c5b58885885e2212954d2a925ca34e6217866d073234e2972cb6716d238f45b08b6d1bea289471a52a996fe2de45ad8b850b9e10bc5065291895e47926d0cda116dd4a2e5ff8d151be62d42944c399085e1794448928b0c22185c34c80bb250f34e433645338bca14ca93acfb5080d482e2188edc8dff361465f45338dfe21142b185330d2e1ccc9694e138022005401c418583b206140c486149b4310bc5ff8b8717ee30141cc8f2d24ae36848414a0d9056392a0cac8bd116a23042f286fb01d206543358c1b11220f947148c5f18f2467c09d80fb01ee048415d84b70d9a3c2c01d903d22fa161c2b4884723f61a6426084e911661f8422f8a0d1c262ffa0cac6fb01d222f445a88bf1182))) (q (q (ReplayFast.packedGroup 6 0x20439a81d48203017c05085e5023e13a4272833b0df614cc1a180df07fe127432483890cca056408080b88ccb004474988450e0245fa1c4c0a1023e139419d853300be1bec1ff83888c93192441343ff802e1794360899f07fd14ce050811f0676136c02f85e52386047c19d86fb0cca028402f84db0a661d3678580132389199602f80a109b61394332853309d2179404291f1108e02048fd8341104e0b9c1728e8706ee183c3484665814204942f286c111764ac400592c30d52268c07383411f5a0ddc1b9821707d5192617382e51b490ffe06f80a10d8222ec958800b1e42076c8c086a886771bec1ff805f014204942f286490d9a193c31781010676004224ed1f10939192637d83ff0142179436086910152193c7e846138f1a2d522b2c7f516dd15765fb8be716662d3c7c78a551755151e5ca8b271aa22e321ffc05f0df60ffc299c5e50a6611321ffc1250142047c26d805f0bca151c1ff42df98162fe460787f505bd0ffe37d80a1023e136c02f85e507fe193c919862f1f5a041a1ffc3ff0df6028408f84db00be049433492330676004a1ffc1250142047c26d805f0bca0ffc2a3c07f1f5a49821ffc5e50df61b04348811f0142139402f83ff00ce4174327864887ff01b4553815e85bf302c5b88b9f17f2303c60092051bdd047e05085e5023e0b7c06f8a0c85db016c8b542df823e1bec02f80a10bca193c7f18ebb2465047e37d82df07fe02842f2811f0d9a193c176862e893b14cc906801085bb19a48ad411f8bca047c434864f0141047e37d82df07fe017c36086bf0142179433482dd089a177408f444d810e158c7fa42dd80be0284299928f241a0b721ffc05f0d820e26092833b908e430c459411f81d202842f286690c2e150408f862e85bf1bec02f85e5186a262434882df24fa4a74199833b238620fa19dc12502b620f47bd4333810a47c40af42df8142179437d869105be3e7c327861285bf02842f28691213a1a3402f855d131230d433482df0c261d34071928f1eba18ba0eac06900ce2b0c4138565241d05f63d19196827712141c4405f814204942f2805f0d6e1bac3308ca30d6222e4346881f0666130427291ff1bfe0ffc04380890baa16cc395853f118e05f40ea806d0cca012c19d844d0276057a226cc150dda317c030926486670284938805f814204942f286fb00be0ccc0308c071816127426084e909ca2fe460a844d18021f8c607882b139e3af434c89fb25321a3224ec12500be01846038bef18160ccc37d80a10a1617d43398c0110562b2c2a38bf9182a1a6436087e3181e12742e388e298eb0494930444d912a179436086910d1a3d6c2264acb81d249f42f28c9f0a8e45fc35f8227139a1d8c397805b2615151e2f28691015e20fa199c05f014204942a384c109d201846038c0b17f21f8c5658949149236141994acb824a017c0308b9f16e22fbc2a388950df602842f286c10d2222ec346903d02722ecc8ff8b3b0832455474d454780be1bec05081250bca151c0aa86c322fe1afc36080e9139a1cc43978b0b00c230046038c0b181e252441587e51496285c3de85430d2e02a4506c64f0c2d151e02f80a10a1604942fa86730a8e1a643608e8100c2301c6058bf916e2303c5cf8949084a292c50b8c15180220ac7608a0d0b3a12722acc5b3096e417a2a3c05f0df6028409285e50d1a1a442a18139213a3a040308c0716e2303c5cf9097084a117c73288b08a030f7c74a41558bca4b4476b405f8df605542a3926f0a020284274833f22fe1afc113844112ca31a402f8e7525c60054305874c8a031bec2a38155014213a493e8acb0a0249bc19f85e50d1a1a4483f815b0ab201ac2208c6900be4baa2acc6d70b161564464c21f210d15662ac88c895971b04659898c8a8f1bec092806118162fe463a84c11bea303c56586990a8d37d605085e50d8229da63ac12500c2301c5fc8c0b0fc62fbc2f286fb0142142c2fa867318ea303c60a8c01105637d451288590b8e127434c8fd498eb02843608fd49597028427284db024a1794565868c98d3120495e4acba28a37ea537cacb213d055637d80a1024a05542748c750d824984280c0a109d204942f28cff068a11fc43d91d910924acc74742dd802a1d3202fc0a109d21794706805f0a01055637d80a10a1604942f285f50ce601846038c0b17de2fe43f18c69181e3054600882b1bea289442c85c7093a1a64346869118a2150c0aa8c6b142a361453782dc893b311c4e78a4b142e12746354c758bca1a44628815505b931a605085e50d821a4484e8a778d1a296e3668dfe92cb120c0ad904291631ef46348f7890ff1f945258a171d8120f643f8a2a889b4ac472088231bc211322a3cc15139d12765778c751d711136958800b22d50cce60a873e85e71ebc026853a85bf0364334861285bb17943088a7720fd03fe5bf8b25089a2dda050c0a1118603fa050c0a101fe20ec37d82df01d20b743968805107a3c4c3ec875d10e60bf44df42dd824a018405086fb01fe22dc607883b05be2e7c07485e517f20bcc0438ffb05ba1a64361917f0d7e2dc48ee8c3b0bb629244398979118a0ccc5d984799dde2d5a179c12500c2028437d80ff116e303c41d82df173e03a417986990d8645fc35f8c3b08f2158c38087db16e20a4c46290b908be22c223ccf671ef5) (ReplayFast.packedGroup 6 0x1a4a2f2c56318de3f9c7f792ab11460ac43ed45d781ae0a022acc3c3262a49ac10b82472046297c144453b8dda14c645b884885af0b5c15e44bd86421fa442d4199867a066224ecef514021fb223bc1fb04bd066607c819887ff2e6c2308b8487d31c4428f43898712302c3098bf687133ab480a8b56865f0cbc6058bf70f162f0a197c32f248a2f121bfcbc509a22fe21b0cbcb18562f9a0afc05f016a021404486fb00be01845f78bd50bd6057c607836108ee23144598c0b1802211c6ab8309180e35543f28a4b142e3b042a192611c7643ac7fa436182be1bec1b0848524c10d86459884311a1057e45d806102be2e7c37d88b70bd6017c5ea8bef010a02245d99261264612144238d5701d243ac7fa83611d4a37fc25b8c8b0c5a03c407e8b3b0ce214ec02691bb16e2106466a8d2c86570064195415f80c21bec45b8c0b0bd6017c5ea8bef16322b64042808923e2120436d815f1176301c4598b711766355c1849261068a066c1ca841701e203f48948b3b22da36ec5fc8c15123e1f8c4fe897725b21cfc96d874086c30224662824b01010cee3e58fbe86672e545bf846117510cbe3c287908657140c8a842dd9526088c036415f867e11140af422d9f5e49220eacea506fd057e5378c691821049620d88f8823f40e46b740a1a4b22f4a02fc05f1186017c462815f22fe017c08f883b0d8630ec79f92b50df6028495785e5024a0b7403f91f50686037c05c8155836a22ca092c15f22fe017c08f883b0d8630ec79f92b50d32055437d8125014222dc11682dd00fe0184459845f0356121c80085e10cd203640ea42dd823e0494050805f06c21bec0aa815f107645fc3618c3b05ba3cfc95a85e50022497a16ec5d70ac617ea116c05f1076049440c415f8bca047c61a81550df6017c41d8ffb1d2626243a64155823e1bec02f883b264631d208fc05f118a047c37d81250142017c1b085e502aa1b0c8bf86bf02be13a426d860f045a0b7419e8ddf05da1ae419591ff10821cdc15d8dd7262d0cae02f80a10bca4c8c45988731832175c97642dd8df6127437d811f02aa1b0c8bf86bf0142057c26d860f045a017c2f282dd23fe210c420869705764b24535852724c50b7637d811f02aa1b0c8bf86bf0142057c26d860f045a2aec37d811f02aa1b0c8bf86bf0142057c26d860f045a049402f83610bca0b7460c88b285bb179426d8cc520be183c35f917f0d8607646f092ed14d60bb4195853110e508b602f80a1024a0cfc86593051cea08b44b283730442086c0ae81d907d600e401d8a6a82bf05548bf86c3023e049402f836102be2084199415f85ba028408f81550d7e1b0c37d812500be0d842f2832f02be210c35b415f8d7e1b0c02f80a10bca4c8c459848725da361c36185e5263e175c94a86bf22fe3fd40af8b0b0ab20e2410d853b0c16474c026432f8142047c94a83e885bb028408f929502aa45fc37d805f260a12720aac5e501421bec3468a5b1faa028208fc05f118a02840aa84e509b613a437d805f116e04942f2832f112a047c8ff884310821a3434b82bb25921b0c8ca833b05ba306458583ff07d20edc123839487ff012c535411f865e049402f88b70df60ffc34c811f0cca22ca08fc15507fe1824361832f112a028426d84e90df6049402f88b70bca22cc60c81d9023e12f486c411f8bca378c662811e87ff055405086fb0bca29da197c0a102aa136c37d805f024a179419791ff1086210434686970db645fc0ad93051db50cbe37d86ed18e9055602f88c502a90b7694492ec82ab0b740aa86bf0d860ffc19786fb00be02842f283e90d6222cc35bc84125da193c6a146b187fe055434c82dd024a017c45b866588be01842f0464990fa4b322f0cbef16e22e7c6078bb31676477485a8fb087d31bec24e42dd82aa1afc8bf86c307fe1bec09280a100be0d842f283e9104208744e682dd0e5e2c2a1f4c6fb1e3e0fa225ec04b06750fa6050866907fe049402f8361116e0fa419d804b10ce15021f4c0a107fe0cbc37d812500be0d8445b85e5097a0cec1f48e5b036217662ac8696897b122445943ff80be1bec1ff917f260a12f424e4569857a066a1ffc0a100be04941b086fb065e193c1ff44bd8df60494050805f06c217943348569097a056c29986970ab2219c29b45698db605741c48696897b1bec02f80a1024a0d84197866907fe45fc98285e5097914ce24188b2897b1b3491443ff8bca1a343488c5102b649a41c480130ad200fc70985d91d610e262eb90ee865f049402f88b70df602841b085e50112021442188c502aa1a64361917f07124c8c1ff801920ea417c09c868f023e0cbc410876303f6088c7788a3d248e3624524449d8142193c978411f83b219a408f43ff8712055435f86c3010a022437d812500be0d842f28ff50ad212f44fb81250142017c1b0884302aa021437d85e507123fd4361815f0ab24c8c46288b706760fa40838c8a87d319a4812438980be1bec97241558df60554050433b80c21fac5b88b9f17f22ecc6008b1b16ad0cce1138762865f01845cf8c0f0fd64a1a125c48504960d1c1ca41d5826229ac02583e8823f433c1f4813082030cbc2f0405f82021bac0508ca30cc2017c054900680bf017c08086eb1946028435888b90bca1adc61a8989023e04947ff81af1949047e04288470666)) (q (ReplayFast.packedGroup 6 0x3da21dbc42f06464254249437f973e0c9c5b8437d915622b40dd403b8c5a18c43818705016200ec785884718910a264228508834f1cb465c8761044e087c890858900d903a61bf8bd480bf017c05a80e882bf057c5e940e9834e0a242b1837d01d10a260d3828924c10e1e1d18b3a85d3062c94040e981d21bac2f582e886fb158c42280e90dd631bc7f389430d2e4ad4969428981d21bac18185eb051204142f84303908e4c8a144c0e90dd6332c64586550e4a262428441a78512018460380e91186231c45c8c0b1766303c3f2926106062e7c8828c01034e292c3928a1725fe1b9a16fc5c11be50a2614480611ef603a437588c3015e0b7a0d3c0e90dd64bf40d3430381d21bac181433b8ff641ea181c6ed0b6e16ec92a86e68513021407486eb1186231c45c85eb00c2301c6078c0b17661f9416f813905122e7c882842114962e2450b848526460c3460090eb1d82150c7fa428981d222e40308c0f1186302c60387e5118e2ecc02f8bd50dd6120414492611cb630045248a4b14e60d1441489791b922cec89d90bb082e2d5c8dd8d2d16e10b7e2f580e90dd61a442ec87250c590a261448e7d067e34f215dd07d16b90a2607486eb188e39f434c841714dd03a602f80b501d109e62f98b9084d3402452441d597ae2e445bd8bd3169206d620f85c3216a22720a7c14f172d057e4008bd682b711841cc837c82b32f5c5e98bcd01422edc3c388e282a737648c9414f9c862d0a074c6fb03aa03a40af806102b6054c7bd814f091a322a0a9c5eb00be021c85c88450ac632d461a844d02a63e9436e859b223d053e074806117de017c5ea81d5181e1aac0ad8b9f02be1bec7bd9261020a121c2fd8ca716e210940a7864316761a3c06685031a760edc1cb838e829f01845f7805f17aa075460786ab02b649840af8f7b020a1bec07484870bf6329c8ee8a4913ae36145b88e5b1076302c62d8c0116322b645fc82df12c632fa074c06117de017c5ea81d5181e1aac0ad8b9f02be1bec603814f228e396c22f81591916498c2a1855f180203a40da8c0b118a2ecc35b8959083e371c07e83830716293c4f48b3b0bc223b40e48f89092e0ee41898b57042e0a220dac87f1aa9056637d815b029e451c72d8061180e2fbc02f8bd503aa303c35585eb02be14142d9914d034e2f1434b8c01118a18dc8b4905b04d22fe20a7c061180e056c02f8bd517de17ac0af86fb1ef606d472d882904f22e2462d8105191618bc60080e91092212c462932d1766053c5fc86090a06148c82f83b70ec605642bb8ce0829f017c0ea806117de2f5460786ab02b62e7c4ac8a4d13ea292c50b841f03262c6456c85eb0df645a48c18c6b178a0a7c2a186650d1a1a5c59d8fa5029e0724036871d0ade167461c42798df6057c0308f7b036a396c5f7805f17aa075460786ab02b62e7c13c8c8b01f62cec42488c5176627ac4ac427980c2056c5cf86fb02be3dec0da8e5b17de017c5ea81d5181e1aac2f58849118a2ecc4ac841f08c2290c47783f9027217620eac06102b62e7c02f8bd517de17ac0af86fb1126075445b8c0b04f242e44228563196a30d419d845f1176498c09c88a316e22ecc27b85050fb610644b490fb178a0a4c1fa8f4a84f307540ad80610bd6057c37d805f1ef649840828487191618bc0748e5b0c1609e43968b1f0a461d6a13cc4871cb620a40828c8b09ee300445d8bb3116e2e7c02f8bd50bd62fe460a82790cca140c59d83b70d1233841c78b7104620e5c20c80cd18fe1dba13cc5eb020a322c27b8c0117de017c5ea8c5b116e302c5e28f6d0b9e1a6464941d580c2056c5cf805f17aa2fbc2f5815f0df609e404388b7228e396c22f88bb17661adc07482bb1916343c6e3838701fa157c4f48b3b0d1e31847a181d516e2156402642bb916e302c60391471176300441580e90d6e2ecc72d845f010e2e7c2f5805f0a0a16cc2838bc50d1a1a5c349877d1822228c68d92f302721d8c5ab822721462dc4512896d21cd09e6030815f0df63dec0da853082b7017c0308bd517de057c37d92610dda20a415d8c0f08ae1aac603815b108216ec60588d1191635543f280fd1492292c59d89d7142e1efc149819b08763c945b8415b8df6057c930806117de0aec22b815b118a09e215dc47f0dda017c5ea85eb060622ec5d9853b0b6e16ec346869719161a6460880f101fa2cec075893916e236ec96c891e84f31bec6fd815f1091056e03085eb02be1bec02f815b1ef509a637d91471cb611d42f580e9010e057c02f85050b66141c2d68ff50d1a1a5c15d8e531f4a346c0a9882110e61d8c19b827904d20e4235bd1471bc6396a358cbad177e428c5a846939b0e3fd2321d20d0bd6017c07d866519163db494b85088c77190c596863b16611a3e02f8671034d1a262f591db1d761f3c7ec925e8ccb03ec8314613a49634fa305c7c71f7d182687a8ce70eb506d62f581b50362176464545f180221b1a0adc15b0be2006c82f45318a62396a2fdd09b11650cee42288bb0ac622cc6f18d171ca6021c2fd8875067630d434b87db114e1a3c4df83768bf7158c422808725ee1f7c7d98c11137e3a1c61245e597962e945b18fb1165914ce11c8264860717947bd8303090617ec299445786f611fc85c84571455179642285e48bf7056c30685fb00fe1f4467245fb8d12) (ReplayFast.packedGroup 6 0x27dc4f889ef13ae32b42fe8cfd23ae13043f08de494b736445b092011b2a2c8a51cd2bf009d0b465ff8bbf05a22fca51bcbc31c362fda515c9fd1922450a50fc84710fd28364f08b2493ef2dbc5918b6716be27245b049e991022daa4f0c881166927262e7806281bb037403f49bb9ce21812091c3c71cbe089419e8029227e33a2053ce5f067a42240148123014e486487c84f309c61d7a22dc50b04a601443ca895711822ea419184f116fe1b9c19e83c70e922cc422d81fb013602b24dbc24f258d269615c92c093471a7c8088e68933f17a42f3807f10ea05f6274817c9327136c29b463b8c7647a2172c2e50455262643c8e1c8c97192c59d8bd50c822f12413c2e5104d260e3a38a8092d342943528d748107028438a40818372381a03fc07f0106020400949658bc618624b1cbd50d4a2f8a4a1cdcb216a499a49cd11f116524161e28f0e919725ac521489580963c7407e8d8d035a36ba43fc7050e06004a434c4171282293485348438f463faa41fc5cf0d3e238a41ecb8717021dcc5c1483596a60f445c24819909e126a408c881175920064408bbe8fdb121c00947d1a2922f4a303cc450c0e3b523e7c16703b606422cac5950c211ea6317865b21e91e462688b2a8daf0f1c1b94657966a2ffc5f48cef177d0e4e30886150b2a1b5a168c2d11b210bbe772933885a333ac70d41c58eaa3e4209ac7f51cd101f622d8f4d1e65018e0e486470e3900fe2be865f0dce0e7c07e8277065a18ca01cc82b2175007e0e282ee803b1aa445440158d363caa009cfff002346f4785806319063e1c01c86572062197c4e48013002a00443e78a37003a4b2c1c9834508be26947a1847500f9007601c865f1392004c00a80110f9e28dc785806319063e1c0668657206222f400e865b22ea173c3c88993003e0f341e8807d1efa072419180430f2a344c49189211b9226dc4cb89f11ade428c28e8a5523261c6c89882d105f210b42d340398f52004c00a8011007e3c2c31986f12062230403e8c4d0bd62c0c3e78a370d361b7c43c8791007222d450f87d10e2e06f40e4813513911f4634d879113e227bc4eb8cad214a429c6e580bb082e0dcc7c347a980260054008803f1e1618cc3789031117a007462685eb16061f3c51b869b0dbe2bfc3c88039116a222c4558a1f267245d44c18d911bda27844f787a91d1232b42b391131cd11f3e32887ce8f231e4431b8015002600443e7c5e318991e460098015002228dc00a86370022004c7ff8c4d10f21e44818863d13924a348de4791802a18dc00880130de248ca3c6cd49249a49ec24d478b8c2e164c7074785867a45923a6c6890bf91c965d18b610bea1c1c595805f116a2ee45e39285208a32ec6e547018fd23fca37dc0cb0bfd1bae32883dd091a039434b8133026e232c53346e787ba0cf46d68f0f0356480a36ed1591dc11b6e1128759009a150236ac59306ee475430786d48d9b3a8485e8f448d8f0f4474f46c38a9a20d43de405b80b6063c3998593096247cc03646bf8bce138c30c805b0ec11ae602f8b008b47001405191ab0cfa168c2a943f58bc6383c30b84eb0db1069e2f18adb193e21ec6e28c4d09c6069c1fa416f838e05bc24d41a1916a2e2a07fcb790efa2c945bf86470b9e2d0475480ff0d6e3ccc34c869b098241845bd40ff964a2de4021825316fe191c5c1877d0b9e2bb45328aad137626dc4da892712ba23b44f98a39144e37345c488c116ee0c8c75481c91b063fa485188610d6e03fc1658237034220c4898817712091ade191877d0b9e010c0e4871d13e227cc4ab89b51b92360c28e876b1bed1a5e2f1866b091a306c2fb90d70d27164c36c469180ce1b62092c41d024918963128bae8d171a2c08d468f97960d8422585fc8d1b2ddc86a8b8a8c0342943008689978e13445fd4643883e2272032c065023518fe3d38c8e8c17092489c4609864e48ac8414605a08636a420745fb8b3644f22f9cf61233d17c634c90608bc30d2c40845d98ca2178c8108c788b37021c0db8ce7233d15be2f1861710d2029c00c8c79247218c22b1c7f72249157e07e8d628ab3082c3c487f5200514562c788751f7113665e68bdb0d362f9a25fc8790bda15dc1b844a59da22f945f8869b17ad112e99e8bbb0c822cc2198c8af0a290cb62958050851f412c07288a70016139430d425180da32cc723411d90ee21e425f40d781ae268a01ec65d023a0f7c02581330a02035c0e7803d04a20a3c31985032465094601e811d1a0100f608e804b007a3b943d58ca724c100f608e8501039e012c1ef813301ae0a3c671804b07be047428081cf051e094401e428f842e18fc009403d80960f7c08e813301ae039401e839f051e1eac7b8428f8c0a359a128c5ed0c61074e381862c823b04743d580fd24c1047607d865d023a074c12885051e15094632e81d3065a356410b80f70a0618a4315925e823b19741ef804b01ca038408e828f24320944281853c851f006c10b8e5f1a12004c2828d6684a3486426c844b00da0cc42ac828f094a0e2c128455981120214196828f00f212920e9c3df00963a3429f853d03a61634225873b00d914ee10b824705190c6618c84631fd114c66f38051091b039c1ee866b22f204da22bc9d9192226dc4f7851f0e221c72226c349206910ee4408b9888434c245cf43f590f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24844eb820b040a08345a58b4516a62d445528ae50d86485c2178ec110561734726912b210a153c4af84d5005a10a44a58b210dc6349c69c816b16820d14878495f934e26ac4af890300b231dc3718fa68c7f039483844538ca218fa1b7c3db18390b8e0c582e306de114a08fc79506461f8c08f8dc08827104c8ab82bc9b8f2f046128b529b5f0c2c127455f824e29cc43c83d30abe341c0284da9824e36346d480510abe36926d4ca7310f20f946838da5917e2dfa6c6c881117e2fa22afc65f0bc617bc1e9855e9b1330bc2ac8a488f731e843dc4d879da244226b3c8cb0cf9356699e8f250bfa106c5994d5797c22f0c59c8b6f173a190483b4c97882a45cc2064695992e2ca434a8b22992f325c1d983af1689325e5af83b9167d24765d28b29174619046ab45e5a08a325c69641599aba39648b18b5a824f29cc2f685ef0bd6178c76588c102b2049a0b3c9f11492491c6ba4159916a22f445f88ad115e12940ac89f1149235d492386ed1b0d056645f88bd1a1e22d436984a5115a117c4eb8159123a11fc243845502ce076c0c882bb0d1e491c52788ed1ab217945c84d59889617fc2fe80cd0982106c97a8b32857712945b28b6313ee2dcc15d8ce59b62429a48ec9d7094a3392347cb3d17e23c945eb415993ae22fc45e8d0f116a12946ac8ce5117e22d425289d70dca22f422f847f123a1a3c0ac46e5974a2ea47928b288d1f1dc43be86e51e5a1ee45de415993ae22fc66888bd123a20ac4bc88b5094a013c6b383d11aee22243d08159267a1a3a6acd0ab16e505664eb8cd1123a20ac4bc84a51ace1b1c740868f1ab205647a18cd49acf05ac20c815f1a5a4cdc5958c311679049e46085e30bd6049c45a88bd117e12946c389d71ace4c626c3c4a513e229244fb8d751b9635726bacc0d176a2cf45f889c9178d359e4408d0e99a333445f54d59965a2ccc6958b2a9aaf2e945948b5f1baa2e9a6a8cb6f167e2c8c5b386b716c1346e5e98ba516922cb45db93330d6d345e3f2883e98632ce48748b36870b29cc8c68a76824f17bc2f681270e0a1c0c3139224824f23042f185eb10f221d445988b5117a22fc41484a5070a0e541c68ce101e20e5c44583d11a2a0d74093850f908a211c009435d981a2ed459e8b7317e22f5c1ae8bc70c7a03342874385917a178c46085eb117e343c45a84a5116629cc43c82471a2e21142dd8385071e03c40938c0d176a2cf45b98bf117ae2d645e3863d075e1ada093cd151a1e42ac6188ba517964cf40934c318896049c5d88d7b1751049e6e58a49124230c4993900f024d0e1644683850c65345e2f688790a12355c08291330c653396440931899a333945e847978bda006c00c92bf0cb6140c1e8862d0c6206dc730450f8392173c4e48cd113e227cc49087970a1e046a687cbad166a2f745ff8bcf17d22efc671869b19dd34263d091bf07b61e123dcc7310f71340605d828099df33ac4e44a398f424cd48df83db1471339659b8bdf208a2db2671cb3517ba2fa48228b6a99ab2e4c5c88b27208a2d72665c54d230d11ce5938647172903e600980f908e63bda628cc5116f902e605c807e998b2e645c78d2b172132d61ed837299470c8c4258b610f2a3e4a3c8c3050499106e3c88b2c82eb118c232841b02e923ae47589c8963f07241d18b1e9927250450c4c8b90522a1a0e2c1c5197131fe0708f8298eb0bbc99c862d0c66021c8b040ff97062df407f8b7698c3006c3988dd098b71e845f48b99166a3c145d68bdd16a2492c0e491930d363f6a628c88117b931363a48dde98731cc41144c35866e21ca615c341068601fa37bc0e1078a0dca36ac6d51151036e06d807e8deb1bd437b4c258f2a428a33ac9c9039219d438d4c1994e63712608c3dd23592c7e82b89c896171eac1e390891c6e02b237bc6f700252c0e85a849a95ff1d4430c4ae38cce2b3a565c72d0eb61d746928a5314c616dc3ec4abb85721cb43ad82e514c62bea553ce63030218321a6c72d1af233cc78a834d09c601fa015c3ad00552a4e80888968dfb196c539862e8993235c26488f88df30cfc20942e590ea08ae3ec85b70fb906e60dc833f01120adc8ab840d08f60c3c57186f906ee0dcc53b8d7910f61bf411582e50e6619440358eed016a159a53bc8750bda17ac3d4c7d90fbe162c2b346fd81120cfc6bc887b0c6208ac17287330dfa01ac2b38eec8df30cfc8ab80a901d6178c3288eb71af231320dcc33f03720dc41b990dd081a104c0d886f9002506e619f83c714ee437415c837714e621ec399807f243202a42078a93002606e43d4808095271c0c446862e94ef103420981b115c6004c3818845111a18bc31988750b661f7a37cc0a902fe03ac0b085e30ca21be4250914094e717bc2f6807e88db0f242364a6f90ea432c1b586150b26185a535c47b2131296e071818f0c2928fe191878904bd01f619187951be61f8403e408381062f2a300c9f113de275c6568601147e429a220c441016a2aa45308ae916ca2dbc5b488b516e604d45248a4d149e275c4fa88ed1c362d84900865b257e2c8c460932f072e18f45af8b5b0bfe3bd452d81c901961b84371871d249a363c76e84310935110645a844107a238aa533c34d224511063d09335016a4afc02788c114ce0cfc64a8225088230dc14891bf1d3a0ce2533d33d16e6) (q (ReplayFast.packedGroup 6 0x292452589791b92251c34381d4928f2d045bc85cf1be5228663184b31e2910ee091810d01fe297439688790696373478a84af09ba251c1aecee70c5903fe086880b00be22fc52e84a5024620143f0872d0c6e196c68a865f024e21ec46083d71112251c07f8dcd06ba348c7de40ff8d2a346c48e843b01fd0d76396812710f6230434a88051016017c2528cb90fc20d2c62a8483029a3c5441487c909820d7420884171bd222824a3c05f101a1cb404488471892318c78a894709624242086c10d0cb60434405805f117e2974369812319721cb432f855f118222346e98a5708aa381a1c0ce491add04364608a5d117e048c02f8cb9101a202c40283810abe29cc03d879f021a11fc553410d8bde03b40268879094a1b4c3f084550f9e021c670859107c246942a088290982382470692430686292452789d711da3bac8f185fd0c0604345918b391642411c5944e0d97e22ed40e48b3c9c131a542528e09181a2dcc6018b59176a2e84191877f083248da704c69524860d0c5248a4b149e275c6e488ed1dd6478c91885fd0c7a2ce459090bb16510e06460880b00be22fc52e86d3024632e43968dd310f63eb422a834900fe0e0478a879f1116358c703c0ed0f9e021424381051ded0e063a984af11220e043184df99492255c6c14df5829a1832651cd711afe2e8a62dcbed16ce2b8e5a690bf1751297652e879f0bc62b8a52ec05f19722034396809b0bc6194456f85d909c602c452e803b03ea440c14487de8687490c44e41d599462cfa0c3c0e30cd604ba091c8bf02460cf451c812306820d0c03f88791972061c07384e30ca2185a0c3cc5b1a3201440c341c583aa2e920c3c3dd1972038432f8cfb026e061c0e24c5b9016017c0918341068601fc19f833d101a20143f0804d118237e41d38d1b18b637d407f843b102137d626e8f4488770e9c6fa8c5f06461b7421d4df59bea2d0a6fdc461160d316e1d38d1b094a1e7c07f881118b607526facb59169a2d2c2308b071641316e1d38d1b0f3e112c4408c5a874f3aa45948b45074e2dda68dcc0d17da2e7459c8bb1243a2c1c5f043d7979e346c5e54123901a1cb4850887b02460f5c8658df514e61cb410f90cd18ce3d441274df5908e21143e48011090610321ebc3d711163e521ebc72d10f60f5c36d85e318c12b1e7d08b8e8db729cc43d43d7917e37ec1eb83970e5a42846fa812300be203440588051bf2381c22f865b009a1f8436d8541013613042528ac71c12180c2fe80bb06ee105c62f8899149e23b4297863d164e2c945948b390b862c82704cbd717922e445968ba5160e2f2a563c4a513ae292456388971895381e402880d024637ec1eb8df90e5a42846fa804d10f6381c4468ee511561c141c24e078e5a42846fa812310f622cc44688470f921b6c1278dff83f229ca6fdc72d10f6397c5394df98bba16bc6f1824295b72b6c75b807e9beb0f747ca8cfa82471cb440683c71f2a048c8624de58efe37ca4e3c9c7179d37863558f2488e711cc5c74dd595ae353403f4dd199e637361a5923c9a0719546814dc190ee0e440f9802899bf197c45a8bff19be220488b8b8699bf2ffc66f8d6a9b6b398c5394cdf917e23045d8877119be02d45f08bd3181a1a940b58bc317da18e46b186c717ee28dc26889d71bf229240fd90a71b96105c6b98b6e9ac703f41e9805114ae1b9c6b14cdf99be468a375c0510bc61baa66fcdb507a619ac0b585e301fa3c7460f8cdf15be16e428488c10662414c0288dac9b7303948e64db582d634a607e85d899bf178c08b8f1c99b73f945698a7f0fad30f602f88bf17c21a7c5f6472787421c9a60ec67d0cf605b42558c3c8e4f10bc6dc46eb87ba197c86b86eb0e4e36d24b9ccdf06b1135634c8f7482d701846058bff11022e1c32d932f12e605ac26a87e116de230467483c70f3e22d445f8a571d02382425085ed161643742bb87d9115a40ba4b9c061181622fc4b94aab8d3e2aaa4b9cbed17fe178c0308c0b11022e1c32d932f16aa017c5f088b5118230345d8869f12e61dc4445879f14ae2fdc5558b6f183a29246c284a1180a2c3c75e81fb098235cc8308adf0bee1b64026858f1d623afc28183a91ba607cc03f4c1d9cd212847404aab885e372c66d8aaa92e72fb402f8be100c2302c45a8c0d0d3e23045d88bff0bc622045c3865b265e2d54674889116de0e5c1e9842f1b9634ec5248a4f017625e44768617155613a42ae44d580c2302c5e988b5118222fc6068e3317622fb42178dcb225a292459c897900c2302c5ff888124022e1c5aa807b15562fda0b5c06118162f4c45a88c1117e30746068bb117da29244bc816b16aa1354896842f16722aac5fb807b234513560308c0b16de25cc02f8be100c2302c75084d482d7142c0308c0b02d62dbc63bc3db257d30760308c0b116a22fc6068e33112d25ce1e391a289ab13545aa8bf716de2f4c45f8bed0d3625cc5e1865b118222443b888b517fe30344408897170e292452b833d1b0a1d040fd83751c6e30da4b9c69b09a21e3c69444d597ee2dbc5e983db257e22fc5e18bed0d3618e46958bfe82d7017c5f08bc31cd229244eb816b0f5622441e891a282d719bc3338b39208a2f4a016ce81112e292c6e4802d1c7a25ca016ce81112e29246c292750e7e1d044c18a4312d6292c50b8dc912f2) (ReplayFast.packedGroup 6 0x40e081807e81ab035403f40d981b201fa0aec15d00fd02ae055807e816f02dc03f40b1816201fa134c5e900fd02a6054807e82cb0d2403f40b3816601fa04fc09f00fd006600c816482c300640b04017802e059210cc01702c1041e00b810683572d4459a8bbf17fe33dc5d6419598622cc20afcbcf17221f440af4079867a03bc0ca87050e0601e410c4195867a03bc0ca81ab04330e3c56b84f31bbd084e1dc881483ab0ee435b41ab890e01e20cac0ff111e0cf404481950a0a084c0d58c36832b022407f888f067a46640ca41ab844a09320d1cb4b0d4a2d220cac0ff009e0224447833d01de329c3178029044a0dc40ca88bd111237c20cac33d044a0dc420b8281017618dc02f8671117201845f18bd5181e441c85340ff867a03bc48280fd073e121c2428fbd193e09342eb807e81df21d443c85e30bde29cc2f680ff07220e3c12582470aee11d423f8dd704ea03bc4c484bf1cbe04bc0288195117e1b9a0cac1d508a222dc75f412f8a0a197431940ef94e621e407f8391071e375c0ca84870bde11fc23a82470bc604bc07781a303b206ac09681310cba01420d1c5ef0bda15dc53985e310ea230c68181a28357017c0308be317aa2dc45d98b9f17de2cec20c85e4832b21e407f838f0bde11fc1c88a73049609d46eb847508be17b42bb85e310ea01a40d58371025e07540308bd516e206545cf41d598e213b4228886b0ec106ae43c80ff072229cc1258275071e375c23f847508be17bc2f685770bc621d40c5837508aa22dc030812f17aa2dc45cf81950347114463841959766340c2828bef0c663d0c32e8b3a825f3a842af40ff80c2187c53985e301fa223c09786290c4e04142f685ef10f221d459d8bd516e2068c0668b9f032a192c31d88c717660ebc20c835b12ea25e44778a4901fe117c1c58dd707ee175414981f90432013429f87570a7103fe46188b3117203fc4a44195819a017c5f18195176622ec23a8c0f1a9a40b41d98b568347017c1bd847f157e325a0cac3af019a017c5f1841920ee0d6c607897d193a411445c8bee825f29ec2af410d8c6618c43828703070903fe42388451ffd03de10f8a7281db1a6c663409994ba00043d0812300be32e40b4880f101620143f0872d266a22fc07b80990d8e196c46084a502d24cd407b855f1ba6225c5248979009e0f443698d0f08aa0aec921887b06924cdc07687cf01fe02142438705067222cc148882903f625cc1d7800316562cbc3be883e81ef129454a8c0d15ba2c745b98be517ae2fc459e863d208a2774648892711da27bc4608bb51c1a35d41d78dbb1a6e1c7432d932f03461b842e68b8b1b1e1e3204cc80b00be297445f84a500021e8499a8123100a1f8446081590132065407b8b65088239a485a855481ef05640ca80ff01ee334a07fc43b174d03de8968e0a81332974702400399be2ce2000c12300be203440588050fc21cb445f8a5d094a043407f81d504d222441cb88c11c520f9c62f8cdf24860d0c4b98a4f03f623b4225800300021dfc71040038ebe31c404c8dda800304340ea80ff04d22304402812311220f9c66f88bf101638a462f92430fc2017c52e84a506860e5c0e2852f0e5a25cc0fd875f149a27d4521896b11de292c6e48609018e02ec22a86d31972203426e81ab011202144238567070a1f7c43d82b5060e00ec1a788b30a4e03dc36f812f037a1c5c001800088972e0c5a88bad15462e62001c82924861f8402f8343149e23b431c8ac709ba29344fa8a4311de182405d8023197205a4406872d011202141758567070a1f7c43d8293056a0c1c01d834f1166149c07b844d0dbe04bc1df90c9037a067438c885109362ad45a282071db90006921897303f61f8430480bb0046337c0b487b71c9647b4802885b0b9a171c38482c911f2238447f892d12ce06ac1759017077e43240ce8149184e19ec0008003153106ae127887f089622cc244905b03560642225c8450f92004433288791bfd09a60ea810d1016017c45f8a5d024632e40b488050fc223043cf8771094a071462f92430686293c476852f04d2337c3728639158d0756086880b00be22fc52e8123197205a440287e10e5a07543aa88c10d0e3734253879f0ee212941348cdf18be1b944a388a108963ca45d24947958a2d9c53e8b0517d22dfc5a68ba91796316c1cd842f1a720edc418883312e6031c23481fd18511b9666f87710dca2b145b38a7d160a2fa45bf8b4d17522f2c62d8897073610bc69c83b7106220cc5248973018e11a44eb81fd040e3d7a372ccdf0f3e1dc437288a08d0f21ec2f6868691431e7c5b58bad1e0a19b4724928a8dcb46a4225c8a114963724440894684d3129434a8d0f07ae09a46068b5917e22f1c5da86b716790f5e99e844b179509a66878695094a0f5c0ca82691ad506565b38b31175203340ca42698d2a1c942e78269174e2d7c21dce6919761b92134cd510cda44b45258dc91d89075607f810d117e048c396843b03aa09a43af84dd0d0d22863368e6916c91a1e43d8a6714e6402c4db4269901e32e44028759045209a4422850518de3a9429b4269802e006c80580111dfa37d20eac72d087621ec4028123021a03fc44888c107ce337c405805f117e297425287e11a2a228400d8c711b5207ec0ea8b6517ca2df45d382690cd907566ae8c5f1cd2))) (q (ReplayFast.packedGroup 6 0x21f41bc48d990b2218416482f111b11646274879f0cce150429e85ad0b211b5e19e86d6931b3a645d6887d06ea0f1c8d446bf8e5e1afa43ec8770d7e30aa36acc45089e1b52174c73105d11b563688c451966089c36a837710ee30ac40dc4e30ec11b5662282270da232cc307881a88ab0cfc22a8c450d82228c11386d506ee206e3b08f3b05d1115619f843f131a32cc40d80e71cea2bfc43d440996822de46128b7680bb01ac40d805c83472f84001904516dd00b6217848b06a2224c4258c390fca113473e882b15ca2a945a48b4b0346292460e8d8513ae115443e8773197e34cc39f8b57129622fc69c90a5169a102431e802d07a62c8261cc84b17a22d4c217848b17be429c0308c071492275c1a88d8908aa22fc6188cd0986f2d4c3bf83231782371c6b7883110661fec3fe8ad0986322045c2807b11293076524887d149637244eb844d16ae22fc5a68de11c6a2c844409240973b2f4c2268bd097371cbc08141d7a27a075c2778616972f09248dd8301050e088410b806d09be040a5c9ca731d6a035a5c8c6a5139d2e3e85a85c2971b05fc4c44b7583161042226c7e508992d764198c7c968702dc4ce4b398fea4412593c88116f92b5e3f28038958f1a944ac4abf91262ff44e38c46956f2dac5ee8bcf20ee2cd2558cb3f16962d2483b8b20954f2ee45b08bb720ee2caa2f8c9fd195a1cfc44b84c10be12a8e44980610fd622f47534a9990fe0f2c332801294d70f6431f49938a06264a377c6ef07951bce3798d4294d3164c86f4a67878a4122467c8cf1135295e4969080936f0cf494f4989931206bc10c4989a39e06bc0b0498584360dda4a3c831109a489c7eb4421829e1082482c659183d22c621790a6901f03346c347cf817625cc3c6c1fb1a191b3675d807e8d6f1e546f9447383ce08a20a7c473172202d45c9878d0d6e196c23988b1117e2e5405a86cd13e2275c66a8b99029e1adc3cf8ce920651b3623980b51726203c3e788bf172a2e444588b270c7a2e340e4814f0d6e1e7c5348ab10cb61c5c38e88910dc60e5c45a8ba10d9a27744eb88ed1492491c88e90a719d210c49368b748d9b11cc05a88bf172a1f3c5c688b1164e07245c8863d0e3a17040a786b70f3e33542fe84c10d991f3e5cc87cf029e3a8435b48b18d6e053c03d9034901f22f45ce46b788e602d45c98b910d6e1e36352878c8d6f22f45ce903511822e345c78473016a053c5cc88bf172a203c35b88958cbe358a407cb910c722c9c4e481d513e22d0c4eb8cd51a0217fa3e7c3cd206511ce46084728a8f1e7c7f54473917e2e3481a814f0a8e11cc3cc865119d111ce02f8b9d172a203c45a8ba10f9e01445c78b4317322e4c34f8697164e11cc0ea45478f9e2e344078051206a2d0c5ae83ad117a2e74191805f17261e345c68b952486322452788ed0a8e126c435c1bd1b59205608185d8901f40d43e7814f00f6199c274879f009a33a42a0853d0b5a22f42c8c4e90b2217747f5876300d630e228ac5410a7a16b42c885dd0a2a3faa3e7cb992066053c32886c68dcb1e141408e5f05d31cbc03f414f972e0ba402f8b93029e40d48ce88bf171e2e5445e8b9d118222d45c686e517422c9c34f87b9826a1d566d889c8829f22f40a746878bb2185a0a7c8c1171a2e645a1814f2065192e260856e85d3230405a8b93172222d45d086a50d0e2e645cb8b8d0c9622f45ce8f9b21ee1dcc5258dc90cb6330c5a191ed05d240ca325cb8d016a2d7445e864a8d0f02d45c98b91117a1a1c3aa878d916a2e823aacb91172e3e6c3528cc48d0f2e3c31c86868def19ac44846e5930a1ade45a88bf172a017c5c98ba10d3e1b9452486b68dcb017c5c988bf172a2e8434f8b9d171a2e646c289d70dca2e5c7cd864b16ba48046f78b8f0982386c2fb8b908dcb1e8499a46b7a48e225c91f90f7044a1f8439687a10eb9192e5cc8b9d174230bc6c48a491686275c32588bf172a48041a88cd5233a40ca325cb990e722e847cd8b9d185e29246c28def098229344fa8a4b1b921dcc5c78d331722192c343c8bf1729192e5d08b930e0e35c471a869f10522e6c4e48b270ca2178c830917d15be1b6405d806b0b2e162444287d712722dd443b87030e0a4a32314c6f10c59184e31c878709a21fe419089d5144a35ba2d1cc2b06ed053e5cb8b9d0ee6094c19185a30c522d743098ba11f36053c7268a27082e361465f806103f635cc5cf4629973a2e5c81d8f9b1742184e45a84208b472e7421082e990562e6c414825300be2e4c2458b97117e22d45ca8ba1026a29246c48d8516ba32fc25083c703f621d46b982e9211101d633e867b0b46051c03a8552887f10fc10f81648bdf0f3c32e889489931d0439f8205099117a632c8f1c8bcb2fcc5df8c03179e28845f445d782ca21ea032c0650bfd17565f885cf181915de7828be88aab008c60e4527912636aa279c7b7116113b60ac906c8077017c01d44bf8c262e620d5cd1503551156449927488a3037c8fb43b7875a0eda057c1b3015d11363bf8fa286bb17b41ae444b80361ee2195c5ed065511061a38d068877055c7a4436f8ee6413a1a7c34106dd0d2619e86f6868729cc55b433980be419a15ac34514d509d619e890484d3179c7b441658bce09a206fc34702c901fe06f807e82a3054403f414b829601fa0abc15700fd) (q (ReplayFast.packedGroup 6 0x20a462a87d110562cd41dc832310ea1f9445f8c4300be05c444683c717062284459862d0c5e117c25c810723261cdc4ca8a37195a33f2450c7d1042622fc62181c910562b34542882f00be301436f88a1149a293c4fa88ed1d8e126c6a490372415228610987e5105622fc02f8c05157e228444e47cf82e22db432d8891072e1c0c43b821300be22fc41488b518b6301462188c10fa231545fe8b9d0f9e013459b82ef073a18ac99891ca8f9f2d4c5fe821302e215f49468e3d170a10bc0168727110a1f3c254478d81761e325cec8c1266a0f6c1ce8b3696db1c0c41488af0dbe21dc43a821300be22fc45a8c5b180a310c46087d118aa05c427f8b6d21ea173c65586510c622e745378e3d17ea292c5268dc913ea27246188bfd186e4cd461c4c3190561f947649335251530166218ec30d3e20ac5ee4bf59b96395c7614b9d90ee21d402f840f25c626248e784b515bd2286381887f105222bc43b887511821f4445a8c5b18aa017c20b842f081e31a49718e3d1f9222843914b6d89fe084c45f8c430fa2017c73d863f1b2228844f784a9195a2afc6e5889b186238f420b8c948e8b38f4109869f073a20ac6238a4d149e27d44768bad04b70ebc12d439d96da2ebc6e583af149a293c4fa88ed04b720a421781c9195e126c22f885111661b7c38c421382e220a4001805f117e2f845f688b5181a1a7c1098b6f073a23045d881c91b9629245268d8513ea44b45e98cab0ca2096c1e891a10dda1b7c38b8ec70c8e17045e185410b221304740874517ed0e766028213105222d46068b6f00be2f8445f8bed0d3e000c58a8a8d15aa2e1c1ce88c117624a4421781c91b9603244b988cf1486293c22f846708d225ac47688b31a9e144636f8ccb0cf5084e0b891a319d218dc19e83c7000622fc5f688c11762072441488b5181a017c5f0869f1956196c5e98bc3173a48fc5248a4d13ae27d42fe85ff0bca1c7428885130176422414081fb04262d525cec6ed08fe188c65b4a37867e32ac32885e3013629bc45049af91fa332c49681470d01228632882e90c2e1d441bb41bf819a0ebc696832712ee265442787fb0ffa206481b81bf15a10c7e3ca831f0ffa35ba3e8cbb1175e20ac5d6463f8fa22f3a2f2c69b146d13fe6268bc282e322d40b844a997e62fd44158bf6891b010c2e7869f188e292452689b513ea14747998efb1e4e4ae4254848d09fd14c65d3869f17690e061c08c46891b1b8c4d7420987ba19ac246863e82e308243b88c5b173a31342f287a100a2017c45f88c11886173c6188bfd16a22f745d687e5105a20bc34f832311d622840b88531166930c6028882b16a62ebc7618701166e30dc5b68531186130de5a983231b9610bc1d68a4b149e3724476849b038e070c61b45318cd60f74298863e8e03191c0ea417197ba1a7c3f28bcf19fa18e45248a4b149a352c4eb8dc913ea133485287011b221c7437181711e4517961048b9d0ee21ec402f88c11d02313462d87b90bca20ac5fa8baf166e22fc1f28c431d8628844e787d1098245f42fb80bb1c7a22146318b848bcb316c6268e810f722fcc5ee8bad166a22fc1f28c430bca39a434f8a4b139e3724260917d0bee02ec71e8885153e318e22080fd1e3e0cc406c47b98f722f745d688bf188639a434f87548f7320ac45f87b9188531365df882b17811ee65fa8ec317be1ee45d74b9d98b608243b8882919be000c6028bc317fe017c45f8be117da1a7c32391a318c6053c5ce8bf711822ec487b9169083e29245e992571b0a13048768651183b178c2b7906115be07ec6b98ebf0db12e7646082091052316c8d18c6300be2e7412dc25b078e2dba5cec7a116aa03bc17b8c4d00be000c5ff8bb10772337c71e8d57183a2e72631c003178622fc5f6864700be2f8434f847f0dda0d1446086df1762222c0e4838f0e2e189c4f7887b10fe32b48888dcb0f621d245b7474b85d21d2c30b420982d61e7c7408c5b0f561dc41048bf517fa2d4c02f88bf17be310c09a8a49149e361447687411d4607ec5b6894d11820f1c8448d73082e1eac5a98baf0646295471b8b3684131e7c7408c5b0f561dc4415882f17e62d4402f88bf17ba310c09a8a491496293c6c28dc911da49e48768e3d03f608246318b8311822d445668a85175a0e841918df31a923b740e38433243d318e02f8bdd0f3e2fcc09a8a4f11da22fc3d58b51067a0f1c6b98375082e23045d6832314aa38dc59a4c5b980630344158c0884bb0d1407e8f0f0052370415c927f025e09742da87de989304e434047458e8a1cfc105877123362d522d3cf9f0c09146e02f825b8006053c5d888bf17da44b45e981c9085e0d444498b15151a337c1cb8be11a36322434f8b0707a229245268a4f035234ec2318b551f52178c32889b513ea23b40fd82070176032452a8d0d0c2e096412d8bc30982191c031851b1fbe17242d34c1d8ca2178c4498c49183a09a490c86149893312427485d89893178c328862f0c222b7c62488910e3e1b6403585970b1e2a3c3b1894504f608a2624c6510f3e15ba60ec5e3183a185c56f91372431307634c84e30206357471484e91b96292c6e491a3117e2a7c4408c1c98732cdc5f58bc116da27246d88dca983b2fa459a8b6b17fa2efc32385cf03921f948354aff90fa089c650861706e6138c615487d86ea) (ReplayFast.packedGroup 6 0x10d422f83be886b32b421281491136017c61443bf829230c45d981d108c22e2465684251136017c4b18699072e0ebc5898b3a83a332b45f18893029230c402f89df18161fd45fc835107de25243968bb30fc210d44b683bf19e20a4c09c87d90fba21144238a630026315c1d78c1703a22cea618c8c7086930a64b18699086a25dc1ad80bb20a1301656c8a9118512f8e4618434973b1cb441d87d88b0301845f1443580be05246568425113601847744149829232b44ef805f117e22f42c087f517ce335c5ed414980be052445f8893086a32b46de44358ca212920a4ccad00be22fc21a8799029216065f68cd717c105260a48cad084a226c34c88bf1126017c252826901be39f4761851b8e5a026a21ac8c1117e017c4bb8cad084a0fbc44888bd072e146c4ef889b190239f43f081fb1eb23b0a0a4c977195a1094449814911220e5c4ef889b19020d6c3f0869903f602ec3ae88750c2a02d40bbc8bf094905264608b9d12da25dc656842511261e643d0805f13be226c45f87e10b0230f473e843502920d6c81585311751052644d8ec30e5a224c252869904d20fbc01180bb02ee186c30a88ff11c213ac0b28967125a16dc0ef82a50526028c1fb8333033a32240a44b9d995a018458c86b9117e335c5824b99917e2c125b6c06111822c62586c06116312b6e150823291e723c4479892911f215d42bf90810c052b4619d912f1b050cd619e839f066a3c3a55fc4db226e185a544ceb700fd29be2e386e10e2929a643c910f14e514e60b2864f0bee3f5430b8adf009a01fc03685030a7126be25584d681db1b8c076405b8c2a185c02d84ee928721dc62c42a391fe23ec4b388db095643443e0882f0545249647088fb125a236c25590809143036430b484d80361cd42db402d974e00b45ee4835813220b6396875d0eb6294c27384dd0b6d1bfe37f81348fa3373443d45398b1e14e237fc6ff14911f3e0728afe8f73109469d478d83920ee408c41d78bc619448cf8631036e075a3aac0d90c291d262718dd08e8b0b643ed46dd8362086231fc33f0e6a29bc03f83768c4b0cfc56d82b9150e26922dbc7d90fba16dc2b3447d881a11f423d80128a23170c0a744ff8cb633a2254c3db1d3d123619e874901350ffe0268590873b1e7c2748cab025245f21c0c7e50701084e1dc80430f2a072432385cf124a26e44fa811b1e66272405d8d60837f0f4c37b41719922275c4f78a49112e35d2083c5e30ca2383c534861680eb01d445a8c5a80eb01d4460810680eb2304109882b02e222fc6218075037e0e7431f848d24020ffc27f448d80ea084c41587d102e206fc1ce805f005a14421cec6f707a6253203ac213105622fc621805f180a05c446087d100ea38f41ce842f1b962cdc5248979091a1bdc1f283d316a630dc5c28d89110a12ec3c684a8891b084c46087d1117e310c02f8c0500ea38f4415839d166e00b424692011781123610988c10fa2017c03a8e3d005a18fc41588bf188630141ce8b3707ff288432f80f5095101d6109882b02e201d42be8b3680eb0cfc414821311821f4402f882b117e310c6028171021201d44e48bc107fe199c9518ce91122013462a809b18ea1f3c53785052276004a1ffc1c900be20a431f863d0e3a1c5c428884d0dbe33f437688b3149e2e1422f88ed074612620dfc21310562cdc02f88bf180a01d462188c10fa227245e0862502e2053c71881bf1c7a0ffc31f91af0c7a293c38e88ed10a23d5452a8835257e2d4a1ffc66719d225320dfc21310562cdc4608e31029e017c45f8c0500ea310c3e889c917822f7c4198831075e250c0df8b0716a618fc8ce83fe80eb230410988bf1886017c4158bdf13de32b409a84a913f223b459b8c0502e21f443128bf51c7a225c4278075029e38c47aa91af103229545c283970dca2d4a03ac21302e222fc621805f180a20ac4198b3713e227bc6568bdf026a12a43e88bf51c7a225c3fe87fb130e275c5888a8910620fbc51b863f0c7a447485285fd15a223dc3718929137a19ec2558074820f2ff408386dd091a0f940b88cfa8dbb05c4288c57d1c7912365a8821317fa20bc3e888bf1886017c6028829085e372c1db83ad1492290c527845f12f225ac476921f038e070c5a88acd161a2a1402f8bdd162e14444594107820e1f44109805f10561f9445f8c43180a2cd436e8b51009a250c71e848d078e1d1455f86430bc637145cc47459706084c45f8c4300be301459a89431c7a0ee419181c902e220a45268a4f13ea23b44e485c3093612646268b99082e117c32d8c7518aa0cfc6db85030a0a21ec97180b68dbb084c4158b35020e1f9436e821300be0f6c95f84ff009e34243dc41078fa2084c3f2882b00be22fc6028c4302e2041c99a8b350dba0f6c65592bf19fa1d5427f46dd82e24cd459a821300be2f7445f87451885041e43a87d1042620ac5668b0d150a017c5ee87e5105a20bc45f8c43180a05c45a88323020e15f467d83d31c7a0e5c5c1842f1b9636241db86dd1486293c254846912e62e644b588ed249e1cbc103849b013e071c4d74107842620ac5a887d1117e310c02f8c05166a123408389431c79041e3e882130fca20ac45f805f180a0f1c0838b83036a053a246c21310562d4402f8bdd105a20bc45f8c4302e2224431b865b09fe345424641078426)))) (q (q (ReplayFast.packedGroup 6 0x69601881a4839700c40e54a41806200fc7af49df80623b7246fc03111bd0026018800891af00c446b48db8062236a469c03111a5271e018803f184d241e018803f120d240e01f8031120523f6018803f11f901de018803f00ed238601f88e091ff00fc47f4059807e016247dc03f11f523e601f88f891ef00fc47b495b806200fc69348e79e0e2ff43be8bc0905b44d4828476b8fbe16d43d446b9931218c2098c0d725c204c211ed2e10c5d08d611a823d16a1046661588790cd20462220cc2b10f2046607289de806300c456640378426256a01ac3cf088100c6018806115b100c60188ac9006a00dc02f88b5117e22f44608ac115ba2b1456a8ab50d3e1dcc09a86ff149229340fd89b5141627d43b78881105201d45568119155235cc1e3833d2112062c35c84a110ea29cc36dca8705724a0235ccac5006e4afc55c8efb1e96272431b8abd1542096e2f18692823322f401a803115922b543b98037117e2b1445a8add00be2b0409a8a4914161dbc4408aad149e23b452689f51b0a1fd434f88c1156a0d44751825b154a2a841e8865f240203f42af86310c5e00ce2dc83310a1100c601a803100662a9408c8aa900be22d445f88bd11822b0456e8ac515aa2ad434f877f075a37e46e54119823222d456e41198232017c45f8ac10d3e2b1208cc033154a220455688bf117a230408c83c7158a2b5455a8aa11d421c0455c41198066230445f8d1900a21b9c4408aac80671e8499a8aa1116a2b74018803300be22fc45e88c115822b1456a8ab50d3e07243598aa91b960ebc5248a4d13ae24844fa9045022204644e48abd017618dc7c28ab88d671e8499a8a3907b6089421a869780f2452a325cf73044631120a6c761012721d4398872f114101ce60189c724ed01c6241840f1cc6055c39986da80df0ae41588157029a156c0364057a2062b0a02acb8b11ce2e02029c7f517cd01263598ef2804300fc0108fdd009100fe037807100aa01cc02980571e46018458c803f15ca024c1e88be28127018458c803f15ca024c039807100de015c02980550c962c1434b8cab116a4afc3b887a10f4e2c7457c92d5162a1fd435c8d6f1c9239a234bc64b160a2db457a8061163200fc5728afd016a2c0434d869715f218e495c89f113de22d44eb8cad163a42944ac90a71b9602ec578841715d20cfc65a469780c22c6401f92bf15c9192e03088bf1631168e32784e9133e2b7a299c87514e6079c3ae43cd8daa186427584e30016168a1cdc2e90ebd09860a8806c83b32b7c55f41ada1f218b410b8a7281f30f0c3d186e4812b03e404a41858f461e1207ccdbf042e059204ac0e51b7e08848d94091867a2a6a01fc03f1619023e2f1866b1e3e36b40d68184807f00fc45a8b1c807f22fc58280f915d222f458a806f00e20154039805300ae3c8c3bf889304a6024c04a86b90d3e00fc1cd92b913e6372442f809103b100fe58286b90d3e00fc4ab808f117a2c54037807100aa01cc02980571e461dfc04a8ea111824b5457a87f50122238a047c0f915d201bc038805500e6014c02b8f23117a2c543bf8093011e0e5c1e3826504722bb2048c6b9160a00fc4da895701f22ba445e8b1500de01c402a807300a6015c791877f1126094c049808f012a20a403a809113de27cc6568dc9026a218458487e10e5a0f3457c839b203a1474260876b04c21d821e6c03f12ae22f458a806f00e20154039805300ae3c8c3bf8ea10f3e0e5c60b81fb1ea5024658286b90d3e017c44980930122025438e87190dbe22cc22f839b079a21845128a2f195a23b409a8cfd09322c241cb8a96879b1f843fa8b090e5a34642a38ae10c7a2bf21cdcaf900a21a5a01fc0f915d222f458a806f00e20154039805300ae3c8c3bf8093012202544cb89f1144e217c41486b9117e23045828af50d3e1c6436f88b308be464c24c8ae1074200fc57640f981f2292435c88bf160a1a7c6e581d991822bd207cc253079a22f458a806f00e20154039805300ae3c8c3bf895707362bb432580f9117e230444a40f980de01c402a807300a6015c79188bd162a1dfc4ab839b15da192c1e983cd0a66094c0288af906a2024c04880950abe368c6948f1d117e36b407e8f970c222b7c36f85b9160a06b46e0869903b2290407c83810fc2484c588464b80de01c402a807300a6015c79188bd162a1dfc1e68533136a248457c835101222b844168afd0c96191c5cc464b8c964072416c0cd0c82344a299c921011e024431b865f0ca22b8457e83b326510f3632d88bd162a14cc584879f00de01c402a807300a6015c791877f105a07ec60b8a27145e255c476839b15da29ec1cb83cd15ea10bc7554c17962a024c04a886110be1f847ac8074905b22f458a853316121e7c1a8806f00e20154039805300ae3c8c3bf82530126025460b8957144e218442f87e100ea017c4164c179ea60e5c448453380de01c402a807300a6015c791877f0126025410587f5197e40e4430439b80de01c402a807300a6015c7918093011e0e6c2994be391022bb2130c1fb04c1029e1e380a719d12c4e26d86108d2f2c1431c864715fa1a5c57049df89b6185a4b1d0ad0e2d236643c8616864b0b2446c832512de26f44818553027a1b8c33f469387ca039482490d71836185c52d8692886b1e8437243bfa39e18d20e8c06103a2) (q (ReplayFast.packedGroup 6 0x467459344bb97c200045ed88bf17b21dcc3fa88931c6a35c44e48bdf10522cbc32885e320c211a43488d6d0b121f5c39a8733114111c64418bb91bfa41a2234c5e30ca2418456f86d8869b00dc5e4800117b60f6c9518bb9116a114c2f188bf19562f945f08bd911822e9c1a689c9165e08242fb80e5236a09fc2c986d9031e0de21a6c7f51fd900de21a88b517ca22fc5ec8037165e00045ed87f517ba438c9008bb8806f061c01b8b65069a31dc5dc434d869a10d645e8be0869b00045ed803716ca0d343fa8d2b17b90d3631b864119862ee201bc0370c7a084e45f8bd8806f00dc0c3c8b517c900de06685ff13ae292445e800117b611c45f04001800223045d3400180022d9401b83c718a1029e4e6875b0a82029c6908824814f1d6c2a0853d101a3eea01bc0371d422ee201bc00116ca142c0c387cf009e00dc1ed8435237d00de45e8be117ba22fc5ec800116ca061c3e78b2f1696029c4458037091a2df201bc3b900860c8c3be823904ca178c01b40a780022d940c387cf165e2d2c02188bd17c22f743be88bf17b222d45f280a716fa08e48548a37029d029e1e380a71cbe07ec0b280372219061e285800116ca22f45f088bf17b222d42458bc9094a18e40958b4b030e2cbc0ea8bdc830f122c5ee8b27117e305a095c7a108960f6c11284a9051a013c0958d470fa60de461590410ebe0b9c2708123104900b61a6816514ba2aea000c8b517ca10bc1a888bd17c222fc1098b7d073212ec597865f01ea2d2c191800112fa2924527897911da23542e1849b0176053c0de81868003000445e8be109762cbc32f80f516960c8c1098b7d073222d45f2842f117e2f6453c8bc9094a372c4b98885076e29245258a4d149e07ec0fe82070176033c063846708d2275c6e489f511da29044ef849b0e2a06f42d489910fc21f94445875d0e5a2f7a000c8bd17c212ec597865f01ea2d2c191821316fa0e6445a8be5085e0d4445f8bd9091613546e58973110a0edc52781fb01761184476814f093606f44c8888b030e00043af872d0059000645f8bd9116a22f41a884bb165e084c5be8be517c20e6432f80f516960c8c26a888501760edc230814f085e372c52788ed093606f40c38bc90c722ee44b981fb09161374273870f10ea00047e5470f917e2f6445a88bd06a212ec597821316fa2f945f083990cbe03d45a5832309aa221405d83b708c2053c2178dcb149e23b424d81bd030e122c6e8802c830f197c07a85e3073a45f41fa924f00a2138c970818689ab10bc45f84a50e1e2c0c4be4001800200b225dc8bf17b222d45f2821316fa44b45e48399085e22f45f085e30ca213544fa897d149225e446a84bb017607ec30a8d0d0d3227245dc497d8ca2178c21788bf11362fd461686990e5a1f843088e0f04d2026c27585b703ea02aa26ac399085e29344be889b09aa2352109c8bf17b222d45f2848b182e2cbc109912d1791084e24588bf182e2cbc1a888bd17c22f6445a8be50bc619443638b4b009a499c2c8899b04262ee260bc07b0cbe1b1c028808f11292c263988b0894bf23e40d24a5394a64232146c2250f420f6c146829105fe297c6b991b092a307246d943ff80f60ffa08ec11d1b991abe4178aac847f241c4a8823e823707241dc878d0d5e046a602c29f05362ab24d0c9a1205d17ee70785fb0bb12f8e02c89aa9733037c08180288b37166c2ec4a8f9c1e418405d91ef0bb128763f688ad115e16fa47fc7cf01b21cbc54747cf8cd60f743e747458e8a447a401c8ff143a200a514ca291ae1288e53d8a22851f199c08c828e96db10245c34b5d838e070c5564b1d838e070c1164b1981be0e522d1c7a30b45192e3d18aed0b47168c659864a850b193c25c8993050a3aba58ac0e5188a229c39d46758b9e19d2303c60702c90f2e38183ca9623178c7e94b0d8bc6377a584c72f25263702582c089108230d2348c06b0d212c0610b91d294cf0cf4533473b87b21cea57fc07f0c291f3e07287cf1a3e0592559c1e706e9205e45192210d510e761ce85908f1303941ec866900964b0c8bd81328ba7174c3c48ab28ba72d543bc8bfe8b1f13ac40b457183923b1c38b85710b3a191c47c85d284f713a42cb858f04f63dca57ec5e301ca0f143298afe8dcb1e741e186e48fdb12143f64af990ea463c0b24af5844a1e8c7b94af18e5a34943b04aed89d23f52574c2e30ec12b9e3cd8f7295cb06dc6914ae183862a1a56ec4e51fa92b6639a87dc95ab377c46e839507860932568c72f0e62035a566c7a30c96267c5734817902e1d8a564caa3112d2b166078d5f17f110ee9278dd108752b0e07e92a922cd2b064199214857f10b415f432591a623da01fc90311ed00c6018803f06492af601f8c0491e700fc4794ab9807e2b42151c03f00620a8a492c031007e24924a3c03f0062251a55ac031007e2d724afc031007e257a556c03f0062332a264c03f006213222aac031007e1552092c03f024905d601881748ac700fc2b14a2b806200fc5154aa9807e00c47b54839807e00c441c4aa5806200fc8324aa1806200fc7ab422d806200fc1164211806200fc1084a9b806200fc92440d38062034a543c031007e363a4a5c03f0062252a2e9c031007e174a2bcc031007e15e2214c03f006210a221cc03f087129ee018803f1df11686018803f0b41) (ReplayFast.packedGroup 6 0x224404583d11895022e0fc88c1117a01d4601808b19d2312a0fccc030436312a098c05f18aa0cfc901813100361cd415c8c6718de1ea43ec8daf0aae4b5c60981f8826329cc09887331b89086e460821a8b17017c19e84a10b1635cc1ba825d031611fc1d48cb7049a2624306458b894221d486e83e1205e22b43ef87d90b16209a1f0c1e70499097643a833d00be35cc1ba818b1d7e4a0422c90c5108a0b641f087dc8437086c44582c50f4a2ed4601879f17f630343d58b590ee222fc5f88c091d02166c01c833d144e28bc6c288ed0e8207ec6b98375082e3c2471b8b3c8437222c16287ab0f3e09742508a730bc6086c42388ab115a21144d08ef684371eac3cf84a110ea1e9445f8b0b21ba086c3ef91850fb11b7623f8c6684bb222c16287a5181a300c3d5879f0ee2142c45f8bf104ba20a441888330baa2e8423f834518ce29cc75a8b988bab2ed45ac8b73075a2fec733832307de1064777885712f625dc23288e9132a240c1338f091ff909765da82c50f562d645b983ad0f3e2fec733888b11121e94606832318061dc445f8bf1152a3eac3fc825d029e215c20c8eef08ca118c4bd89771b92265442f849b038e277a12ec32304ba0ea40268231147e25544a9895713fa281c51387430ede395442f459b80ea022a25dc0430f190b1645e88c100be22fc16286dd0e9a38345da8c0d178e2fec3c38bf1167a191c2ea80010bc61a2422b8859144a28b450989f513921c6c33a86990dbe3edc21a9061233e3eb4257881488af178c32888bf00be1f847408457108a211c009887f0b36467c830856f1f2e43d43488ebb1b8a448222bce810fc222fc02f84bb08ae178c328870e8e9b2fc45e38b3d0c8e12945eb8d7519d61d32344c8bf00ea20a402f86510bc612ec3488d6d0d121c3e2c985890ade185c3eb8ebb0e6601fa344c8bf00ea20a402f845788d2437c66d42c5858a23045da42c5981a2f1c45f8bf100be2a5460182c5094a2f5c31c84570e1e2fec3a68d2b0c2632443fb89ef128d115e6018bc7117e2fc4606805f058a2f5c25285d5101a2f1c31c877d17f61d343448d2b0c2627643fb8dc9184a115a406c48b117e2092162cc03101a2f1c606877d091622fc2ea82c5104b305c62542c5981201d445f8bf1181a017c0008a9517f63a0442c8a27144a28b46c28a1313ea3edc6368fc10e82130416290610d32209436f887f0e320bac5ae48258bc619ac78e8c4a901b1c3c3e9c7d3020e1ccc39a80d88fa71f4c66d859b0a1d1f4e45f805f08d2418403585891ada1f5c909884510fe004c07d8c788e1f122c45f8c1718bd1b7636e8b59117e2cf44608bb51c1a0ee445f8bf1178e191c60687950baa017c60181d50d32129454790611246130491a46dd8f424cd459e86dd17ae22fc02f84a511822fc400086b316e6411464889ef117a35d236ec7a119560f4462f46db8db62cfc1de8b5e8db7074451285c315c51b066078c0718163004415912a8bdb1cbc2f68dc48cdb1cbc258875a8c830d04887463f8a6a186a312c181131117ee39680990eb917ce20b841f0dae053c23f8cd9171a32da2f0c45f07ed13d619f84f506e610340bf80a9090605820c3c0430632061c08d45c3994635c45a345a9a20614242dd87d68b03141c72845118d9e3114360918921661782238c6cf188a1b04157884c87b321d430a41ed80960f6463f8a6a830f246c483417790563b043df8f3110b6257c57740378b0200060c388c1117a2f8401b8b4b174e0c8c0008bdb0fea22fc449817717b229e40f68bc9094a33f45258a4d149e37244fa88ed1afe37cc2e684dd08e22cba26ec3b91b2a137481b8fe9086223e417c81a488e322fc5ec88bd17c200045ed87f503da33f452788ed1492361401b8b4b174e36245b283dd17ba32fc0fd84711ae60dc45be833f0a2111c601b8b4b00022f6c5d388bd17c236245b28bdd08e20cf45934471917e2f6445e8be100022f6c3fa81ed19fa29246c2803716962e9c6c48b6507ba224c5ee8cbf03f605dc5258dc91afe20a4238837501c22e4c270c7350db507b601b8b4b00022f6c5d388bd17c236245b28471112622fc270820901ca0f7433580510dee110429a904b06ea2abc30d90dd03da31ea270c037169600045ed88bd17c236245b2832308e21fd445f8bd9165e137420b841f0372053a26ed2a71131135619f8eb7082e1d040fd837106ee18fc073807f0c4a1b747314471917a2f840008bdb0fea22fc0bb8bd9006e2d2c03a88c1174e35fc5128cad0be233f215ac18105690d363fa8323216d084e20b8443191639320bbc037169600045ed877917b900de45a821302ee00da109c213069a2cbc47287a717c200045ed877107ca11c401b8699116a2f943fa84d51ae2289c4ff906089ab0d3459788e50f4e000445a803724021a6441480750977418470785d919b62b4c90d434d8976084c1a68b6507b611c432381092546013c0008bdb07b611c45ee8777254600dc34c88b508a6418470785d917ca2f8426080e70b9e1fd46f78b97140621fc4dc85f289770d345b292a3021200dc34c84358bf641821a6c0370d3222d48308be509822f7421a800117b61fd46f78c4f1182292c6178ba6806f22f40c38bdd17c200045ed87f5069a2d9401b8bc911822e9c3368a49149629346c28dc913ea37bc26084bb1772))) (q (q (ReplayFast.packedGroup 6 0x33a400741678266049c02f812b0d5617d4449865b117a2304446816702e2344400780ad03f604f42f985270942162c30e8302827b2ec45d58a211745003e02f80010bea003c2e58b5e801f04ac35585f51ab204f400789dd0fea23b47da855c82cf17d419e83450576059c4eb8d5882e3223445e88c10266196c02788891aee29cc31b812702561aac2fa889302e211fc242848721ee253c5248a4d0716275c4fa8fbd1ab217fc4fb80bb1a6a02e20b8c88d118222f432d86370266049c02f800102561aac2fa8893071e0e3408286230492004c1218aa3159201d409e81711492292c5269301215617946c28dc913ea17cc87c88e703f613cc7648675177a2efc79686c4827b017c09586ab0bea35644eb8a4919f904ce32f88c101fa0f4c2fa8133112a00d45398033983e00cc78e4133917a337c1e98cfb0cbe230407e8127240204f471b8133065a050608688ab0c6504f645e877100be000409586ab00ea2b245518a491496290c4718d851416372450b896b0b82173466e885b1f1e1d044e782c9032a35fc5a987bf0852078c371867d12b6050409e82a2832b22f403a8bad168a2ebc751825518d62d7c3b78543196e13dc50e4127824e230460b4127917a017c000812b032a049c75088c1078e0f445d88b2916be110c8228baf13ae29246aa4127832a17d4449834309fe0d146798127078e03ba27fc4ff0e5a230402f84e1111603bc6ef869512391386396809909c113fe39680990f42112c270cd7d0bf50d0e0ca88bd025623045d681fd9af62ec20cac5f503fa0e5c07781950d66223c1a14195825617d40fe83971d424cf424588bd00be000435588930d2a343c27087a10576059c392880f13ae06542fe80990e5a442a0fec8bd025617d427f81fd0c6e18f41eb86c71646000c59a8b210886113459b44ff8bea1acc1e3888f01de0d0e9928b9883fb04ac24588bd0d5617d444981fd068a11fc4dd844b009a13843cf865b08860d0c43a80a7098217f44eb8a491b96475a1a1c47f068a017c000812b0d56493c6e983430e5e1b7c43f810301720e5409c83050cfa21a40cd44e1868a122c45e805f000217d4687855f19e642ac40781951655112e23f834507a24afc22580ef071e2e6c6e941fd8256122c45e837b00be1aac2fa814f248e2adc5248a4b149a275c6e489f5034607f41e887a1257e1c944fb8e35035233440fd85fa83fb122c09586ab00be491c52788ed1492275c2fa814f156e490c0008ab103fa3c242218b23089a33420fec5f515622a9c449891d24861aac9238a49149a293c4eb892113ea23b40fe890d0bfa446c07686e10986061c59181a91eca359455441fd8d5607f47b18db283fb1aac2fa88b1085e34dc6c38a49148625cc5908b2b018e275c4b5820703fa446c2aa85fc86c329245218a4d13ae25ac4fa85ff0cfa365477180a301a1051e051816d028d084e5ad8dcb16ed04ae1b08b67042604ac2fa805f00023b4427088c1146a2ea45988c5d101e221431b932f16fd13861b08b670256084c45e8bed169a2fa42218beb089a1d0a221c05f0f3e20d21b0c52f02562334109c8bd17da04ac2fa889317ce1fd427f87710f562d3405a8be91da20d842788b7f078e23045d485f30646225c6398a491052310c6c284a1197e21d40fd8d7304ba110c10984e10f220ea21b0cbe717d20d8474844ff97ce2fa4748812b09fe0d8645e8bed0fea04ac5b38361149230bc3a143618cb62d9c6c28ea3265e2d32095c8c102560d84387412b8bea02d4000812b0e1f22f45f6436197522d9c3878be7185e29246c283608e1f1c3c60b852e86c32eec5f38d3317d104ae3528bbb0bea04ac5f38361121104ae387884b11261a945dd85f502562d341ee857d08b6292444d92df082e0cfc97c8371043e3062387c5f516620f5c3a68b4d0e1e2fa23a6c05f17b217d47688bbb1bda2f9c449884b00c22fbc4608ba90256203c5b3470f9b42017c2fa83d71da22eec6f68be70e9a1c3c748474d9662017c5ec85f516ce203c3a1c8c117511c3e1298b3100be3b441e38079015a02441d481fb17524b7c522910c8d1f11841d18b070bab22d403d45d181761a6c4ac90a7029e105c19f8cb506ee07ec44081aa8b972d9c5b78b2316c22d8c5b485838d3633bc70d43478d4613342e585490b050bbe2a7854905360c92015cf7f0bf200aa162c4d31ff1086e2e8805913a107e6333906880f7300c03d8c4a81170cfc398821f1dfa17ec76988b280f7022c0fc82c5117e2fc402f800100f6230459e8bb51c1a22f46068d97072e0f448d083c716b22dcc2c884a517ae18f469b9045019a1b7c4ee8343124e23b41a3811523263c24078845f082e10641ca8e6d174100a61408028811722f40458bfb180607e4162850b117e2fc402f8c0d0ee6086c41488311066317c1bd88c11b2e196c1e891a1078e17545d0847f068a1b743768d2f1dca0bbc15b908f0a06066c0a88a3b25ba159c3ed459b917e017c3cb85e3079631546e68d790026120415b908f081a02a40a88a3b0db2383a10dcc5f03f223045da8bfb180630343b9808b058a22fc02f8d97072e0f4c1e883c7167a2d645b98e670646086c2528bd70d1e033464c421b9b2e46841cb865b117e178c1e58fad0fda4ce41a184f70a0618ac06f83950462097c632876e81170b1432d8c0303f2) (ReplayFast.packedGroup 6 0x22f409586ab1126001c02c85ff0bfa02ec260837706e60f7485e8b330f3e190411380a714621bf48f08e6a80b3001c21884330346196c4608cc30a1604ac02f800100121b8c370800f13b227744eb88e911da292419d88f7120601642478e151a322c9459a8b21046a1dfc55c405980e60f7402c4073964a0e9c9264007883e053c2188433082e068c32d88c100121b7c72e8cc30256017c00086e3117a003c355810903920e9c00389dd1922275c47689ef14921c7444b89df10aa493424c8b8123be117c6da8cf2800f196c0d18cc31182003c08483a7009a04ac0e484310866107c285805f0002002437186e10d5617fc2fe80c10982001c4f3898711da27bc38e85c113be3d14926879f1701001e35580071496293450b89f50e3a1734470829714ad001e355833b1aaa238447b8925125a26f4003855321010026095805f00021aac068863d0012142c0398d95039227c44f78db313ae32b44c38433086224342fe813502e1002606881090346002419f88c1025622f402f80010bea05bc5d68ba3027a07f40938cf3082e29cc53480eb134905be09580d10c7a04240d18009067e230445e800f00be00043558d95039227c44f78db313ae255c65684170bfe02ec2e88cb517062d043808b7881a303440078a0c81a3068c004833f025622f4007805f0002224c32f83dd00e603440da816f026a1fd45258dc903961e040988e431c2104c61ee865f118220a4098807483971aac70f82d0836b1aac449850b0c7218046c8416f81a201cc0d1857d0ee20f7432f8009067e230445e800f00be00040958bbd0f0205bc20b8c1106e2437420686f9115e270c4c4812e82df2e045f98b4f04720e847c78a8107de1aac449889b080e29245258a43149e04c44eb89571b9225ac476882904ca19f442d9115008e05bc47940d1834615f41ee865f00120cfc460812b001e017c0008a391a3241342f6805100d241c406b821f06e2105c0938e1f1dfd01ce460800f1ab9002609588bd03460d44007805f00021aac0a780090c7218f446080730fea1ff43fd8a0d0afa034456390f71a322e8a068ca49148636144eb896b054619ec33e8fa7028a238447d8915135203444d7860280e7068c0048637118204ac31e814f001e1aac2fa8073267a2c945948cc3036a2c82039c05f0002053c09586ab0bea33f4521896b0cfa050c0a28fa7149a27d45258dc91492275c6c289a3001218f431c81a306a215f43b882a305760b2412a807320261c644308a8705e2072a164c6ab057615cc2e6860311c6218406882f11226241a15dc59d0b4a238a151ccdd14e109560d1857d0ee20f7402f812b0bea33f45258a171492275c1a8800f0d560a5c30180d1121e2454488890311c20c5c2138e4d00b22ad45df4073801204ac02f8001134616742e6814f0d5617d467e8a4312d619f40a181451f4e29246c2863d0e8e01cc47b89df137a273c2558553105e29ea039c05f025617d467e8a491b0a1d1c4eb88bd03460d44355842700e6243c068860309561d0416482031c9a236c03a89c10f6e154a039c747139e1d04255820311a501667e78e14801323040a7812b117a068c1a8805f00021aac12a8d910e2a29bc2e680731492292c52189d7142e25ac48685fd0cf619f47d384ab028a050c14b87f5054601d43db8553138a002402c42a38d56290c4b5867b1492275c2fe84ab1f4e243415188f7137a29ec2a942a38d56290c4b5867d028a19ec52489d70bfa12ac4868427001227142a9895b2305002639c86ab148625ac33d8a4913ae17f4255890d122e00241b0820303290a5e25584d7134e26ac4de890300b2154c41782970ffa1efa039c14f001e017c00085f511262b1c8d4807284ab27c44f789d7195a261c2fe8897247e43dc33d84c10fc2150c57841e3964237ec5a241a3801e38a40d1800f00be000409586ab03c62e0c54288c1175a372c2178399110a44b45258a4d149e25cc0678b351b9227d4476865f117a03d466f8b51243e0edc19182070386119c4ef825508862ff403a87e510b909565d68b5106461aac5df8d150d6218e41c08a6f1071078e44088c1001e29940d1812b0d5634c41098b770cbe29245258a4d085e22f407a89d712f237244fa8b8720562d041ac877f089a0c8c1038b8508862de420486392236251c6b741a3801e04ac0d188bd118238540f18881170e34c45bb8a210cbe36245bc87811681078e0958bff175a28846c4912d177e2d449008b348347003c7144171867619ec2558be309ad059e5958a21166504ce2e187f5177a30945a741278d5633946c840ad882e017c00085f31ae607ec0ca400f917a059c4608133024e017c000812b0d5617d4449800f265e05c41e38ce9015a1dc40fd81950be6149c250858b1cde29ca0cacbb117561bfc5d6417180be0004095817117622eac5d68b5f168a082c37f417180be000409586ab02e229245258a4d149e275c6e489f511da068c6718195085e44b42ae8559164106563558b23167e29845b4863d03921dfc19187f500921c7426e885a82e339a444d8dcb0aca3ed2007c167118204cc093805f000204ac35585f5267a04f400781710b96356465d88b082e30f44448805f000204ac35585f3214e29244eb85ff0176474c580826f190640bc08187ed090a141c1ae400f82ce230409981270f62)) (q (ReplayFast.packedGroup 6 0x3c5bc813d0e0e22d4460800f1716010451c8453170205bc5c3400f8082178c3288b8b005a07e43d5805f001e3dbc274827b08d104f65bb88b5171600b45928213149a22f44fa89c9170d00b60168b5b027a05de4608b76805b00b444580410cd6039460d87cf16fa2e040bb86eb17061e94220828f170e0dd45c581fb117e1bfc5bf417780821f3c5c080e5005a1dc433587a7069e2e1c0b290d70c2e1a6458a84c1139e2e2a09ec48b005a222c020813d0f421e9c0fc8b81170e22fc5bf816f034104f6016888b008205dc54b8799170622fc45a8b8716f22dfc2e7902b1682122c5328b8b085e017c5be869f1b96292c5278dc911da2db418f8de5103204f43fd81c711f105de5a08b81116a2e2c6c48129917a2e1a016c0410cd600b4448404196f6001c0d0402d80be22fc1f28b4107ba2d6c1f18b77116a2e2c45e8b871b122e041918b7d085e0e5c5bf869f1136292452589571b9200b42c88041025234340fd8b830efe099a016cb7716822e1c1918b7908121e546b780750fc200b456540e384d2185430880d901c613ac39892e8814719f433d80a30a9e152455441718f4e23920b7c73916f22ddc0038b7b1126212c3fa878700be2df434f8135107e293403a89f513921f4c592400f80be2df445f8b7f1702001c5bd88bd170e04d4521896b1496285c6e48a49141636143fa86670a162ddc5928a65170620f456086ff1bde13040b38b4125461eac5ad842f041a08140ac8b85001e20a442388451c96004c2e085c7032614dc11f84f70edd05663618176801f001c5bd92a302b22d6c33388930bc6166c007861682cf017c5be88bf16fe001c5bd88bd170e04d452788ed149637245248d850fea199c5bb88931b12390c7848b5b105201d426a868c827b213c55a81318926065c24d412b84ea2d8a03ec07d024f2f3c00388b5180501f65d68127166a22d445f8be900be2f74601869f00f9049e5d68bff117e2fa402f8bdd0f9e379c5b58b51064622d4601812702561a7c6e583b7177e34545258a4d0702173c6e489f50e2a309453786e305f220e2095cbad0f9e2dac6f38b51075a19ac5ff88bf17d2017c5ee8c030d3e372c2178a491496293c4bc8dc911da487c3898127177e4a2c61287e100ea1cb402a89430135049e45f87cf1bce0e7203ec8bf17d2017c6018007179e01f431b8647177e3bfc2f188911f7213a45678fc322322b7c34886d90e620ba44f2827b01ef08a47b9407d917e2fa40e48bff000e2f3c03e87170e3a272436f85c10aee2efc32885e318f2264c7e191190e62486203ecbff000e2f3c4f889ef13e6255c4da8cad1b92372c5b592fb117e2fa439680990a8e41045df8b510b9e01f2068c5490d4619ea053c5ef011700d453940598b4e185402c861680e7088c7b940598b261b640c18c52806322f4000cbad14da22fc5d488931762017c000853100e601645d58195026a1fd43b989cf0416292c5218b451b9225ac0458ba30b9e20fc6b784cf098a38d441988310061022e99791a880b322fc0398007174a0d446ae86c707fe22fc5d480731aba001c5d2835100b2305c2b74073800e19445d2405980be00045d88bad000e2e942748ba30efa01545d780751a2d015627584e309d2178c02f8a5d0e5a21ec2d4803a803f0ae47318a3b1099003e05d8608801310bc524897922de0ebc6c28ea3149e23b43bb873f204e1ffc262820d040a234c4b7801f11ed001e45f800f117a468c0d1800f02561aac449800700121acc02c86391442385c02a4059977a2de4510880080130164460800700121b7c09588bd0346003c02f80010d5617d44498073027a1ec42be83a707ae059c02a81c91bf6053c0dc84171136022c52788ed0ab901ce46080990e5a01cc27080a714e621ec61580d1111218b2068cf97095e2bc2053c72d0036087c1a08ebb1f9601a475f8c9b07ba0dc2039c72d18320ae486687d9061a093a02cc00f129a22f403a80070256068c007805f00021f946aa8a4b1b922a7c4408bbf144220fc5f98a391a29001e00788c11aba068c32d88c100121b7c72e8cc3025622f400786ab000e226c5258a4f1b9223b402c8d190f3e0e9c03986bb014e2cd40e4921e814f1f9401c8e2080e71cb42fd80f710f5016609586ab000e226c52489d7149e23b44ab81a30cb6230400486df1cba330c45e800f00e617fc05d80590aba2fcc5c08f8f169e0f743bf83a1047211dc1ba40598d56226c5248a4b1b9236143fa85d300b21c34045839719f20dd2045c6ab1136292c6e480590fea293c47685f51126126c90f88510aa101ce355889b149e23b45258dc90e161c2402c8b811f1e2d3c1d0849a80b31fd42e98df31c21001e0d180090dbe196c72e8cc30256017c00086e30dc222f40078893082e107c2198431029e44ec02c8007026a1fd42e98a491496293c6c289d71b9223b44c180730c7a1c2480981311d8901ce3fa86ab0bfe012405d88f7150e0dcc481886110b60e5c38682f90931001e00781a3117a002436f841f029e196c72e841722760164661812b11262e045a783a100e62a0400340738dbe196c72e913b00b22e045f98cc3169e08e43bf88c11f1e18f43848b3302620f741b8885f03f6391202cc65b198634642f6879f009a31d428280130116436c37e40078346002436f865b1cba105c20f814f2276) (ReplayFast.packedGroup 6 0x22d408b805f1ede1a4436c827b086603da208c6510bc6104405491cf06561a1a208c5e3249d102e5d58ba317522ec43c3883e83af19442f1812b0c2e13bc25781d680af015c200c8b500f6001c00f8e8b001d055e5d2869b17510546440800e820f185430b84df0db102c62de85b10e55015e02b81070bc635e405881570802054420844018bc6194456f8733096212bc909835c82af02c42f18d7900ae041c0ab806d0256100420584119b9a366c3e8440b8bc602c40ab806d0256015c75b873309be156c19f8581242644dc00980fb143e31e2200c0a91d6e1ccc2ad840a82af02c42f18d790ca2041c15881570c22383c21e88771b9a12c48f34157820e178c32880b10726111c158806b02ae410c43b8dcd23ce310425b86d90e3e18b20abc1070bc6194405883931af2015c2008eb702ae143a1c9c2b1081a104443b8dcd23ce310425b86b88163178c6bc865100ae041c3e284330f921f1c7a385d71b8a1f4420880b100da1aa461d8cb90726110408e86170a061f4c7cf44418ca2178c25788bf0c5a1a1434843938ca2178c30884af143e18b2058c06715060e4a02bc10718ce059402b82b1056e02c443b8dcd0ca21024219806d15be12bc1ae44338b2e1652204c7d71842156c56f806c82bb184468585970b121f5a058c10718ce015c158801f1d6e05742048651016210d20aec10702ba103c633816500ae0ac40c7806d0256015c0838c67056231140ae81651d6e1b34460860482bb015c0838c6702ca3adc1588151015204ac0364057820e319c02b815d10ee47ac6e6415d9d6e057420a4057820e319c2198057087b3adc054841480af015c219810718ce059443b833f1b9a1f7c25886110cd644dc7cf8b7480af10cc0838a83089601b421e82e70d5230ec65c840d082221dc19f89891f3e015c654443d98ce33b43ec90cb231210f443b873301521812219c4410866112e2cb85890fb510ce0838441150610ca220c10718ce059430a86190cce1d249284433820e319c0b2806d08661f448a98e9715a6186430b86630db110ce083806d18ce059443b872d1d0a10cc45f86d888670f6430c866724a110162b38a630b121862083c1070bc635e2083c1071d6e1ccc2028e3f0a1e1f7c2b0801189061204008410782ca1f446e884830902004c4578107243231e2083c3cb020d10c64428030825719443c5401f80be0d1423f801f07a2444494d838f02563b7c4c4842780ce06042b4412b88fe0d1400f83d1071e0ffc095401f916a109c00f847f118222fc1a286910862063c219902f196e26243c88414886311fc1a2819b19b2060c4c487910729109e00f88bd08fe230445f812b068a08d43488427086210cc66c80af03060862219c18f08b910c623f8345205e106c65b44279cc61cd415c8c7a803f11fc4608345116a10c421386dd1cc6183415c850f030228cc65b92dd003d109e095834508623adc45a847f118205942048cf30942109a218c12b068a10cc2eb8431020612d4830443182560d1445a847f118232dc218838e886722f423f834508660e541258e6d1b1606040578218886722d423f88c102560d1420d83a9205e10c61e984278b4e383a0dbc887036e1bb220dc1ef03da39b2204c1650cd61d52203c5891a150ffe2f183451d6e35e408143e38c8e12ea1e6ce6911322d9c2178ba887432d9c5f38b4d1ab62ea2095c8b500f6001c05a83a1117e230423f84a5174a22f45e983cd149e23b41f18b63025617cc8f143e3800e2e945e58b491b1210bc5e68c17245d0f360038dcb113617cc5b141d5974a2d245e98bcb176e075459643bf8e662e621d0c8b5117a22fc03d800708962f345e987f5016a129444b8a49149a36144fa807b000e2f2c05a84a508962f343fa8e4f174a0f441a2847f179e37bc95f9171176e272420d439b829e2e7a1c6c4611a823e74873438b85d20d82192c54f0a920c921c0cc4501610db658e871c86c318641e684eb0eb24ac21a9c8f91bd50d0e402809686831cd4712433b885a354c8b780f2865b0ba43a8925a8657193c7e1431fa5c232a2014c73115a24a4c1e28028862f09d43f680fd0e0604ba17cc5ed239d0bc619f83c508fe0d2466c8989071d0b462828012859303947e342bb8e5e206a151c32b25c10a5e33480b084cb17347e642618e6a1ccc3ea85b50b660efc37c425594e60ae4172424f83361bb415b887e846b1b44288422983020862045c08b0bd1089e08286348163059458980b080e71e8c039407782ca2c4c03b4213878a32f4075893483fb0d1423e81ed8c4a10520e5d2ad0b6d06e68e7839480df0adc158806f0026155c7888260836b00f433481ed0f11068e3a083531131068637a88d0832f1894206419590be216c167857b11f105f602f803682ef017c5ee416f800e01ea0b3c73102f904a669e86c081630594308861509ca0374036407782ca2bfa020c0770c8900b604d88b30fb210142f187d90fae1a0c0fa8f9709c602c431a400f918222fc5bf88b5171601045c1800f16822e043bc802d164a059c0b78128827b32ac2f186510ade185c1b6839a80830104016800f009a22fc09e8b790f3e199c27488bd0a2904f645a88bd001e2d045c18b8b117e2dfc02f8b7d0d3e00b45928b870e0205da007cda5118204f434c8707008200b445a800f086904f638388b51182))))) (q (q (q (ReplayFast.packedGroup 6 0xde40b2805b9d7e016a08cc0e50cd60f7437b88bf0412004408c853520920dd48af861a827b017c01b83dd00a622fc008813d23a23f3c9008cdf116a049c03d84a5000e2f343fa86ff038a07ec12e84a0827b1edc45a8011029e017c01b8053117e01ec2528007179e2e9453a8bb7083e25645248a4b148629346c28dc911de27d42be865f027a1dc43d384a919be02845e68cbf210a404c3fa87ff105220c46b781710e321b7c37188b3138e2a1c22f8961027e405c1fe4171838e2b820adc0e5069e2c540b291b482931efc60287bc821701ec029869f074e003c45f8011029e346c0f18b8f12b1014e45f8ba902e22d9c0858b4d117a2fb45f4877f02b6014c08483e70772015445a807b1b1205242218be682e3056c1e38d8d001d056e02988bf1752042c5a683b90022053c0b88cab0bc61dc445e88b517da01ec20f815b17ce36241a6814916ce1284199415b82e222d403d88bf117a2fb42f18cab02162d34029810917523a845f4813711022eec007845b02b6289c56b8bea82e322fc0b78bca82b732ac24684a082932fb4008814f17d601d4664410b916a017c0a488bf02162f9c0298109175200440a7807b000e107c5e58651195607e43b887a717d2115c5f688811132003c5248d850e7e32fc2608c1c829322fc1e884f1001d042e1298053021222fc5d48011029e1ce445a87a100f6001c20f8bcb0ca232ac3638c8f072e003c1998b6703a226044ca8d4100be22f45f6897d1492290c276897911de0d6c1fb810b02b622041204053916a014c45f8b3100f6001c5e5866b175200440a78de702e22f9c0018be916721fd45248d851bde13040a480e511b2096a0a4c8bf000e2f2c9008bbb1bce2f9c3fa8be90022053c5d48b39149236146f784c5098223943b887ff197e290c477805f006e0f943358a7d16ce0dbc102857921ce117c1998d4d14e6228478f80fd0661014e45f8b3100f6001c5e5852f07a606fc0a4805300a2023a029c771117e2cc43d28fcf0006014c1d04149837e19ac45f8011041203946dc80510dae457c31f41378d2a19442b785d901e200c40bb8881001e22f445f80550022053c5f68b5500062f0c5b783e30356247a099c8bd117e0e5c34a8c17112a1ec437b405580be00dc0bb8051117e04cc04788b500f6015459f8b6716c22c8c34f87008267017c45e88bf112a075202ac011029e01ec20f86510ade130445e8d15117e05244ca8a25031e01543448133026d063e008814f117e01d436d87e50d7500c65af80310ba9063602888bf0dce0f1c45e805f116a063c2f1865119561ec43a58dde82f30c8c008814f14aa107c2ea4177917a014445f8011029e2eb45f48b5117fe2efc2e78323031a07040eb8b6b0dce069c59a89f1144e0ee48c981c90c8e018c52a83190d6e119416591310cae05e40bb86e11e45075e45f8b5117d22eb4008814f08320eb4784921f10d62cd20e0c011029e265c4ca81a716d606ae0e885d4834f255c490818d177e2d4445f8be9175a22f402886e7078e2cd40d583b90392191c021868a831b22fc45e8bff16a22fa45d68011029e492c03e87b117e606344ca8cad167217520c6c3230022053c7808fe916d615f459a413d800e22fc008814f174a2f2c5a480b5176e39ec3c18959149229345278921136a27d44768881001e225459683d70772010c27c81c1030d04de5f48b4d191a2f9a02bc8bf00be004446085e30ca222f402b88b501ee10d4348813703ae35b40c6860f0db215bc2c48ebb0d9a1ccc89041378ca21e8402a813c81ef22d46f387d2813301d445f805f006e2ebc5d88031168a1f945af86b30815015e00885e30ca2015c396809900aa026c56f86170ec207ac0d392b70155015e2f188bd0f6222d465587d303ae0f9c1b186cc803f07a416b4011917a175445f80f7003e003c02b80111c2d015e00f852e8023015c07b8401026e174c55185f1144a017c01b8893117e19442f188c100ea007c007869f1cd229246c2873f0982418430b8691017610c413483cb002240fc02f833f013614e40fb827684d3174c551840b1e0e22049874137918222fc00f800f09e203dc20088b5117e22f402b805f006e01ec03a8137154619442f18269266a1e0466f8771107e2d8419f869284d322d403d80f700ae017c01b81371546007c0078e6913d2293c4768a4b142e372407b8401116a22fc45e805700be00dc03d80751546194400f800f067e330c9048c8f0816075c3b88f070f7e3b2414983a3039209a420b849508be09de20a80af1f9109a61ed8057198213d209bc8bd118203dc02b805f006e01d420088b500f6007c0078351117e2a8c32885e300620f341cc842f1496420c6e48a17017604ac30b86150db2062413481d709de4cd41f28cdf095e04dc4738dc306ba09dc14187bf115622bc6cc4269880222fc45a86510bc60f2c90084db0022373402c416f916a05ba0eac8b5031f0f5c03d84a5000e07545e740f781ee100208bc811001d03de2f1865101ee006c271826915be045c45f827b116a063a13dc61700d610cc47f418f80be1b6208bc65101ee178c271861715be17b489b40f78bc6493c2088dcd0ca2178c02b80f72432185408b8067031e104a08bc0f72432017c32888b5117e0fd207bc4111b9a19442f18c790c6202e42dc807f01ba142454b84e90f3e) (q (ReplayFast.packedGroup 6 0x27943b0407d99b203ac320407b8526016c46188c7001e000403ac0610251016e02f800f10fe1bb44148105002621040308001180e3ba46058c470fca360202ac40d04521052029c26f04fa0ea2028c7d900de1f5a019c0d5017100c600081a11165004615b847b0201003e0008a3c801317dc2c982c91b7e1dd4865915e800f108401b8061000700045f78bb316762dc460783af160d00064608001001e220409380310002003c4408001001e00440a784610ca2000c003817701ea0022003c05116d6014c000800f073200440a7841908c2178c32885f5000622d403d81d1132a3e2415f805f006e1a7c64488851492290c01180bb12f223bc095861719e213bc0a284a701a62fca001c05100060004007800700624c1c008814f08c2178c02f80370cb622f402988bf116a01ec0858e2924861a7c69d8cdf073a0edc05d8b4f0c2e174c86340318002045a003c001001e2044001805f006e1754000800f0022053c23088bd00a2014c003869f17a62d8c1db8b488007000400788b500f6001c7458053002222d4028807b2486017c01b8c89149e23b43d58001001e22fc4728881097d00060b78001179e000c00088bd00a2014c008814f16d62eb403e841900622cd40e483af00660f448ce8cab177e1dc402d4033a43e333490340318bc622f40df808300661ec2004c05116d622fc008814f1a7e06ac4ca4003827a000645e805100a600440a780010a16157c018805f006e00cc02a8bb100062dbc9888a8d17a6194445a86c700f6115c5fb800919110156018800100a21df402d8b6300aa2e9202dc50b00a2157c019805f006e22f40298651116a1b1c03d84570d1220fa02ac0530002173c28580510abe00c4019805f117e00440a78b2d116a01ec25281d113de018a019c3d101fa197c01940318002142c0288133117a00c402a8cdf026e2f4a000c8bd011e01d40b5805100b6020c34a809916be00042ea405b917a023c03a805b02d5026632d805f006e22f402888bf0bc6020c02685910baa22f40288053117e00440a792430d3e322452788ed0aba1dcc3fa89cf0982185c05d8327167e3c245914075917a014403a8ba2811f017c01b88bd00a2014c008814f07a24afc5b08bb717462f0c53884190ca222d465586c700f61dc45de869f03a230bc84286ff0fea273c5128a4b1486081410684c1142e25ac0ac856f01ee2f02041c8bf037e023c2958da280eb2f0c099805480b72d243bf88b500a22d8c5d28b49075a22f4008807b02be110c13c405784621dba028c8bd00b6014402b828f0231015e0b7805b07ba014433788910ee2480402b8011116a057a028c05b0afa014402b80110ee201d445a807b000e057a03ac7710f42014c02b805b19be014405a8037116a01d403d8e81000e20fc5db405180b60f7445f82090dee19ac0728c1b00a209fc1a7815b04b60de40b28c2b14b6041a02dc05700a622fc008814f00b602b412983db117a01d4091805f006e020c2fa88b5195601ec22b877101321a7c20f86431492292c5218a4d149e36145058dc9142e25ac4fa88ed130630cc78387bd0f7e3d542a6829b05420a7c0508bbf17862ef40ac8dee8143072434f883f00c6191c5ff8bf70e2e367c371850d047e1dba041c057117a048c02f803700ea016c02988bf0022053c99e815101061b8437180a10d3613643508bcf176e2f4453a8bd30eee1f8c116820f0291028645f805700b622f4091805f00a64cf40a8807502de2f3c5db80a117a22cb45e68bd300c61ddc3f18a2882a300dc5d68ba3174a055c5d78bab17621f8c695408380b622f4091805700be014c99e88b5006e014c45f807b1d02129400391b713de020a091c0ad07b6016c02787a11cbe0a32056c05b02ee016c0c6815080b702b409183c7152e02d402d412382a202b445e807c815b015c0298011029e02b45d68bf3166a048c9258c7716a222f45fe807517fe054c9864123815a2cd41e392bf02462fca09ec8bd17fd048e5a8805717fa2eb402988bd00ea2ffc09e930e815b017c01b816f00ae014c45f80110ce6054409181790cce33a43b887a5116a01ec740869f015a22745248a4f1b0a23b42ae87410e7e07ec2608d731d7e11a20bcc05700a62f445d28b2d179a2d2445e807517a61f8c721813d9bb205e2091c151078e4afa02bc123001e204409e8057016a00dc091800f13c2003c008814f0d1e014a091c8bd0246004402b80b5027a014c45f81c1038a22d403d800721ee2e945968bd3176e496452689f500c5071645a84a48383048c19e8057016a04f445f872d21420752091c13d00ae02d41e3805b916a22fc008814f00f612940038ba5083e256452788ed257e365c3d291e280af015c2f1812300b6015c09192a30941048e333879f159d016e09e80570cce016c6158e5d0a062b94642405b80ae199c2f18ebb00ee22fc75b86cd116a016c02f869080b700448ae872280af22d402d83c700ad016e45e88bf00b61944008889102461ec4110821702ca063c30b86151fca164c6b691c6831f0d9c544412380be0044091872d043e1d5c6928165080e184202dc6510022016c0c78d7300ad069e1be850e831f039c02f80111d7e0d9422c8eb7218a0b64426807e80b721f41ba837910f2016a09ec8bf00220f7409e82090dee19ac07287cf116a0464028827f069e) (ReplayFast.packedGroup 6 0x2642458c3b014221d443b87350e66034c3e5886d016e1c0c45985bf1bc61414081874f0c5e18dc06a80b903061864338806100b1035600080dd01aa19c2069c05f21b61c140a588b30172117c06a80db000d02de00088b7147a0004009886f0f9a1ccc39a887710ea202461d87e1013200b441d80b5090a040c0808311224e01845fc8c0116ae1de46ad8b7101b60ddc0c080b8816b000493040b1a20a39a45ca40a1800230ec41d80a124c102b643f88af1ce50286376824f056a21fa04cc00100c223145d9408380020e945c48387176500b6461802c80eb06440e5402d80c20004396883b100a1f5c02f8bef01062cec4628bb3116e07246078ee9013201d4439879b0f3a3acc5ab83b901422dc401687050e060e14941402d800220ec5f788c51766020c59d81c9100a1cb445b8c0f00be3ba43eb809900ea21cc3cd8f97116600b48c8867122ee18b424182550709028621788cf20e636ca03ac00110761cb445b8c0f118a2ecc03a82fd05aa21fc19b88b30686117c5b88d3d075e233a04cc05f0b0a16ac43880a081071cb441d88050fae01d4041879b00be231404c85850b56028633685668133197443982fd05aa0cdc025853f0a821414531408380022fbc396883b100a1f5c02f8bc5116e020c31b863917aa178c0ae8a510b66074a041c05900f700049114075900a2e7202cc001118a2ecc41d805f178a2fbc45b8c0f1dd2016445986ed1e3e2e7c5ea841f113629244eb85fd098245dc0744059800222dc607837b118a2ecc54886df10fe22bc56182eb04ea2d5c5b88d3d113636cc1d680591492071c0e1899513de25e478c87150b8a240c47e88f7131e3c34235910080b7000441d88c51766230c5f7863700b62f1407e8639021a2f5478f887f0e0622bc5618c0121ea3e5c13a8b5724262dc43f0880516362fe202dc0010c6e230c41d88c500be03f405388b7021a2d5c60785050a063ba43f680df116609d41ca8f0f10fe2dc418283970ed606a43968f2e80ab00045b888b7107623146078d3d00be230c774889b148625ac524897900b227bc4ca8bb317de2a4442580371676015400183af0392108c36f846312e6353c2b8867a80b3000402f8cad11863ba444d40558002231402f803711661bb422f8b9f1186000a018c03108fe0d1402f8055010a01641ca824b060a103420a8b430302058202cc061000200c402a805f011211fc0fe82b3060a0d145398dd3020612d418486ed0de2188c07e86df07520aa41498037181e301c3f58c0116762fbc7748e69236e292c4f78a170f7e20ac60588c5176607246ca8ec70e2e2f542e08eb300b20a1429c4055868a11fc03a840f082e015402f805b00f60a4c0188061013220a40504075868a017c23f805500b6106c03d81f710f6020c14981e9035e262478b806902fe39d403a80a190fe1bb203ac0010062017c01b88410712389c0308c0f00ea231c094408380be028466c80831311028623f86270dda20a41a2805f00f60a4c018841700c202660008c0f180e460c5fc4083800211fc6a683cf0c4e1bb41a2805f0836347403d81f703d206bc95281831e2e187c42080b111a1016e76f8083032d0156018847f068a017c1ca8055048e3b7c02d80af1686109c0b0405b90fe000423688c3068a11fc1c783cf07860e5c01883ef06f61bb441488410026064c00780611a7a000402f8037181e301c5fc87eb18022ecc5f78ee9167622648c181c91496233c50b82f50d86010202ac34508fe0e54018805f00b6207c04c81ef00aa10540d988630dd902661a2847f2161016e1a2847f072a016c643887a80eb00046078c0717f22d5c5f78b7112e2308c93c405b80020d1423f83950062017c126801b03de39b402a8415082e021c05781b30ada230c376886700c2303c6038bf918022d5c56287791492495c6c284c124f22dc42f190cb0da61662018c47f068a016c1ca80311cda066c182824d0002016c1a2847f072a00c4736819b060a3a0c15e806b00ce0b5404c8293071e003c1e1807481330d1423f8395049a43cc16e88750e5e10ec00988410dda16bc439407588da01d2018c34508fe016c1ca803103de0c142018ede806302641a2847f082a060402d839500be028409d846d048e02bc0188161002616f42dd80b70c6902860008099068a11fc20b805b071e003c2518061180e302c5ab8bb318021f949504099868a11fc20a818100b60e5402f882101320284126887f0036079c02a8fe10ec6021c29986350c5e148c28440a180022314007805b0132060441088c30272105c1a2847f071e0e5402f8089010a092c18682ff02c229cc37680a90ada1b7c05680a10f3621c437485090c6218dc05a83c5219619c42cc8699131a01845f78951167502d6000805f006e0fb46d18ed11ace226a050c8730ec6163405085db0a4218c2056c36914a502862c6852d0bb502660c08821068a11fc1c78395027643cc123826b0ec621fc539862f0dda18d4291884119cd016e23f834500be016c0f6840c80b7016c23f834500be020c18486ed0206189c3978dd2811f1cbc259876081073b7c15e80671311016e23f834500be01ec159805a80f728cc02a405b8526016c46181b7068a017c23f841b075201ec1e28c9f0526016c37a88c70dda230c0f482ad0e62004c19c861f00fa32c486580b10b26))) (q (ReplayFast.packedGroup 6 0x96e08387e501e908fe34e823e84a705f41e581970c9e1fb41c088b3102621fc90882ab04061ccc3ec424f88ca050c1fc42418e3a44c411fc6a1150d08d60308098845b21fc08281030c5a141c009422990b615ec42f41ad8caa1bd40098505035908861cf830b04e90656399819480a30d0402841e9887e07a2014c72f005108660338a9c842f19cc36c40198ce6006200bc673002d083e3398218841319cc2b542038ce6159a0b1c67302c500de2f5803683fb1df44158d1702f9008e01189248147008c05141958bce1022012c025032907e6323867483ef1e3c70c41f58e8e132201dc879007507b62f38abe83d7018402a403394e600ca0f4c6d506c1017e02f82f083c71f9c1a341db82ca22820ebc3c506690756222845483a700945544027804e2a920e5c6f520f100a66158028838b1ccc2c04185878606120e0c5e30c4106fe2f18a98836f0f044db41b3878614ea0d7c3c30f0906ae34d8e1a8343178c195406f857201ba0cbc6cf15b9064e1a5823483230184086418fa59a016a0c6c061023105fe07e803514e617a448286f5049209b40bf8307061e21dc06f84b70fbd06065b980dd07622ed20bfc0fd079e0e420bcc0f5022e016c6fb80b682ef1cbc398810282df03f41364033a5c200ca000c001071105ae00086c082c30004561415f80022af20aec001065d056e000863a82af00041bf40e9800203a20a9c00105e5054600087ea829f000487d414b800233fa0a2c0011a7904f6000914c826f00044a4413380024772095c0011fed04a60008eb2824f00041f5412380020fb208cc00116ad045e0008bee821b0004548410b80022eca083c001180d03de0008b8881eb000460540dd8002303a06ac00111a102de0008bc48153000433840a180022f5204cc00116e102060008b3a80eb00043da405b8002300202cc0010f5901560008bf8805b00043d7401180023052003c0610002001c45b88c3013200b402f80371096303c5fc8ee900ea02d40088b9f01420154040805b00b10046003883b0dda004443f40a1800201d40038b9f016a01545618f1e80eb000402f88c3116e303c774802d17f22fbc0038099107600dc4258075173e256420f8a491486293c4eb88ef11da02845e28e1b17aa02a45c484611eaa0fdc59d829324a217da054c5e31d76017c1e1833d1d6e040c36680b9071e0dcc0d883aa814300046078ee917de2e7c4ac8a4f11da122c04085e3036a193c75d8b3b00ee3d54348915d17120f0c19e9023031e0dca040c0010a162fbc5cf8959149a27d452489d714863004548848b17aa4984053863b167603b402485fd214a07246ca84cb019603044b1871d0dc2272c1a9890311a60a54101823b125d01d6000883b00ea1b7c0404075800220ec050833f00be230c45b8c0f1dd2020402f803710fe02b415b908f082e1f6c09c889b0a86232c33f40078002028445b88c31076017c01b8075011202141c291fb000e22cc36f80b7056e33b43ec87db082e21dc3998543211e04e40548405094a19fc4a08a4d00c2226c60740b78002230c6d08001000e017c41d802d118622dc04c807511661b7c05a80b701aa09d404480a1010a47ec1c28061181e2e7c5ab8b3b12b2107c0e48a4d149e36cc4fa88ed0c6e18ec75980dd1d8e295403b87330b820c4c228869110e6149429c40d580024384000848b001e491c524897900c22fe423c8b9e816f000402f8037118622dc07b869f1479001e00080750112028441d808523f60e1404c848b116e230c016805f08be120478184850602470443b87330ace3afc2c28873115e1ecc29492e124320fac1b9800680eb20ec43f88b300ea02dc3f680b4816f00040508099091600b441d85050b6616b43d987db10e60b545824075800220ec43f807501031bb4930407580ea20ec43f88b30142026424588b7118600b406a84892002378c040872914ee21d453990dd055e1f5c19b80b71f1a21ca06ac83b116622dc461809900be00dc3f680f501aa18d207ac0a10132122c41d887514e60b943eb82af0b562c1206ac45f01e901d6000883b10fe22cc22f80a1116e230c04c848b005a017c01b88710f6601d400d873506821f643eb89bf03ea07bc05b80d501eb03f403080e180022d5c59d83b901a5035602f88b30fda117c01b812f07220e5c06a40b790fe22cc22f805f091240046f18081021a159c32e80691d7e326c003407580021ecc43f88b308be122c02f8a730a5218b4040865d0c9e076c00984a50da616fc2b08103239e4864244806100023aa42b0855717de303c5fc8b5716762e240e48727119e2dc420b826100e9028600080b701ea01846009261000202845cf802d17f220244038c3b0fc2026424588c31076038402d8b7100b22c6c0538b568203141428187ed1631038607e805f04ea0f14070839f067a22bc57587df220618d45598a7281eb000445b8a3d0002017c01b802d118602643f080a101ee03d405a80b7187605a442580b10d3e29245268a4f13ae27d4476806115222fe45cf8c011676015420f81c9067a125c04d863b17aa1c5c38e90e301da0124370896306a6272c18a890281ef00046d040f58142108441d845f11661c143818385016a02dc03080dd9bbe015206dc6150c32193c53f40d580c2034e0008bef181e2e7c5838b3a816f000441d88c3116e) (q (ReplayFast.packedGroup 6 0x1c7436f81c7163a00fc0b888f7144e28bc49489b51416051c34087bb01e614743b782370e2103ce27b876d1f8a18d417d875b10f2117c87980748147173c4f78a2514de0db2020c0f51176020408b85cf02fa028434d805b0216018c38089f10232275c822827901690016060817d020e016c01480f50fd21f9c08b80a10d3620ac12d80dd021a142c05a88810082027c040815b1176042c05181c90dc61b8407981150bfe274c4ec89dd1922281c474892712fe23b44f780050e3904560be86e10dc60204050869b021a032c0c388f711f6265449489031352284c0a384d70a9e1a02079c17d01421a6c4f189e713ae23b40c385fe8147045c050869b021a042c07981eb13de261c054409f822e05f434d810700b603d4415865d01fa05b436f887f02c20884125848502320264539877f0c6213dc2818101013e037c1188f8103ba1dbc0858a09141e0c8c4bb898712ba3ce433d825f0a9e074a020c0b502fa041c02d802901ea045c050869b04b60374020811502da03f432e817d105621fc0b082210496121408c809914e61dfc31884f70a06040406f82311f0207743b7810b1412283c1918c9112ee261c4ae86031e72028c12f4115822e05f4050869b0102056c2fe8c9113de22ec079c1171b2a042a020c05b110202d428580c102fa041c01480f50fd21f9c08b80a10d36096c06e810d0dbe1b8c37088bb021605b4040815b039217f44e989d913ba3244474892712fe23b44f7871d030e281c002c85510a600141368041085a34b2020c0810392016c44080b500aa026413c833d02320ee47849193022a105c20e845f008203c41cd839505d601f4126400582b6020408580dd020e20ac02a81171232240c002833b013209e419e811906320ee48c982370736097c22f80eb03f6084a002c903135a24640c38081039205f4050869b030636ec1d78d9301e60194002802104ae13f43b741838102043413c81830231061e04080a1021a0334065827911ee04644818183863210e4784416d8cba03f4137812f049621243f688b2828f19e46b48146815319ec33e854f09ae05b45f14029918a030401488b701ba041c3f887f30fc202a2019c5f709c630ac2f186530bee435c2c9821723aa060c10f8032815302d42f1817d022e015445b80dd0d3e042c0868031073625645248a4d12f227d4054879d0dca09f413f809901be040c09d887f1e3e18bc04080030c6e07241d78e7f08c63f7c52f871c8153045c06e869f02160e6c4ac8a491242107c02d811901520264095897303f62b9c15d80b701be03840408003024638bc1f140e19b4648e478f40a98232045c06e869f0736256452788ed149226d4490837b15fa01ac04080e1025202dc02184650f0613e40c34029805222dc06e40298fc2030408387f30fe2084404c884b00aa0a3c04c81070fe21fcc449811702fa028434d810b0182015408687e1016a00c41cd8959149229344eb89f500520a340d7808102b607246ca85ff0e3a1b8405441af878a397c0eb4029813201540d7802904f10a3e08b810b0f3a1e6c05b80b5051b028431c8119112605f434d837b00620e6c4ac8a49149a293c4eb892113ea23b42fe80ed098223240eb8081030e018c2cf8d948423224c08b817d01421a6c085810700aa04341a88dcb148625ac05a803107360a3c108879d0f36046414680b6851f05f434d86df10fe19f433d8fa705d6050c5564211822e0284085912d010203f4217835100aa084408c812b051a25cc05b81fb0cba1d7443a862e8423045c050810b225a020407e8dcb149225e44eb842f00aa043413f83cf014e29cc05b82690bfa359426084c304221d6c15088dd08be4722146c1170c72042c0a2812b1b96276c4b98a49019e031c4eb8f8b03a50a160e48fb1163e0e344cd867707750a0e20b84191cf2026213fc7311c5909f639784e30eb509ee2f18f1a8327064c0b286531ba603f44a2426b910203da041c1090216020c1dc86e50231025e1128097065a1d8a075c1d5088a0dcc1b880eb04d509e602a8099044a0f0c34b42778bc600c46e986ed0c963f142dd90f480d7178c32784e91faa232456f86d50a7201ac10b426f94e63c743178665054509b63f487e711ed09ae37c9157003d09a631b8f1c84c311148698cbd01d60dcc1bb83c321b90976150815e83d71a6c79b8d9483bb0e5c1d98f0f010106661d9808082a31ab437d403f838e070c01f40d7827e00fa060c73902a222dc12e408984c208d404481988123030401340898fc2024406b8085890a46ec0428089067a05f442391fb070a21ec399810317320e5418290d30fb6080c034858902c622a41b580b8812312148dd808501121f847408847060647ec37880d501220f041df8e228333098411a8199001e07ac3fa81b180c203d20ccc7e1002e035e030825c8153032c1a9401790fe0cf40be80170bc63adc7d686cd020602e456a863503621fb423f88ad0b66058c0338938802f22e445d833d02fa02a4422850f115a33840cc8105071e0f0c1f0824d0426006c39a81ef0fba080c03481dd002e069a054c8b910fe0cf445986ed0fda02a443a82e514e61f5c4df82af0aae01b48ea92b0815322cc3f686ed067a3eb443d8733020618d431785050b6602a43a2893903ae035c39d4261800e22dc030815084bb041c07a87e300a9) (ReplayFast.packedGroup 6 0x37c271827d021201d204ec72d101605f462286cf05620864432822b09c6080a005c8b7016a018400082350216002c1d68087875e0464020808080cf0434002810710560522005c06101ea02d400082350216021c1cd84191172045c0be80670bc602744ca89ef1e7a02ac00586531e3e368c0708817143e12e47cb8a59032902ae2f18fad0c9e094c50f8d430a1d002e08b80810392043405b8129001607244e4823f0935027605a8067117200040be823500c2042c02a80870736004407a85e31f5a016c20c811713fa25dc4b68eef06b60d6408c80bb008202040e49029084602ac4cc899b1b92048404e82eb10660c6c43f81790c9e08b43174121828643fa04ec055040a03d4086809d0e7a158c48188d309f6152c49d40ab92ee020421184192052045c0e4805506b208141ad80bb01ea27f40868f3d023e126c04e87f70e7a158c54388d309f6152c49e409d81ea01541b785e3022e1cfc0fa84c1156a271c30b86e10c9e0552033c06101ea004405a805500b6000411a810b010e0e6c20c817d1172045c0868005020e2c6c41581190bc6010404080f30392065c327923701560c8403381ed01be026c39b81df013a185c260873f13f62814508897f1d82108c8148324823f118c806411d83ea271a07dc2930bc1021e2f18087032e193c1e5811d231246e46bc838100ce204c1c94087823e35e40438653102e048407d8ce7095e1c0c11e40fb8ca60c7c3168a1f184100fe01f871d0e361a8407d41218ca6205c6bc827b03b62b7c62288a7038a46e41c94087823e000404380b4823f018405b88b702ba03d445c811700aa042c000823502fa041c08f811901e6010405a40fb91f203ea08ec19723120f2c32788b702fa02ac10481631b9a136c281811c810f11fc6e983451af20ffc75b88dd072a048c124808710fe0a2437640e38e2e1c5453785cd007d036e2a7854d02bd021628b85130e7d01de701862c8097161c8c4401d8c22038c27587532315002e2e286e10e35000603080b50002002c4528016801702d400081210016228c00bc085002d002e19e8eb71152007407380da800302d419e810b000a002c34c86cb188a1b3c30386d5022e113c9898a670232020445b80f500020c8c47580b710f6299c989804d067a193c1e585dd005a41bc667860f130a1cda005c8b90276051c02581970015012e0a388b7016a0484454833d032e0f2c04d864f10461fb41ec807705b60b8402581f311560c4443f4147916e05f4090814681b7178c06d4163879631a48dc887f187d055608b80f5016e057409485cf1cee35c20a3c15d01e504ee2f1879282431b5421f88b903d20e2c0ea80e719664ac445484eb15d104560278059052103ee37189c681e7045c08580f5020e001402d8081016e20ac6b88a25145a284c4fa81f91d8102ae411806c8097019c0cb88b9079622dc2ee864f0bc618bc3168503243202ac0258215036a002c8119141110e0552055c64f0bc618bc3168503243222dc00888bb1172065c1e58061022e042c02a80f5020e001402d8119105635fc81d832311022894517809901ee284c47680e500160414636808125c6464c52a83f10735012e03385e301e602ac317901b2432012c0df8121042a0914194828681e7140c0f6804b1d5d02ae43f85e3065203cc15380aa81e7178c43f88af11564974055c0ab133901b60368c450c2a062c45440c38f6e001408687bd05de1efa04bc1cf012d0306086890302be030c47b40b993fa32b40d1409781f61974280408d839e377407d82e7257606ea03dc04b0f460232039c77f0ef6046202bc99f0c9e059c0d087a303821cbc90c862f10ee21fc09d80b4800b015c002825b1172037202bc8c3000900a63ce8096800b1f8406080550052096c06e800500ae02dc03d84e9117601ac3d18af500e6059c2d18acd108609f43b188a9052e3e7c43b921905c604ec23f801f082901ae45d84e902fa178c327806b05ee2b7c05c812303da2e6205cc64f1b46140c0ed40578052096c06e80c100aa001445d810b020e016c07a882b02fa1f842858057144a28b45178a1313ea23b405a80b901c2010403a827c8173045c2e7850b0fce1fa408687e1010204a40e4806303f21c6c34c86a10f861b8c37088a911ee090420b890305ea125a02bc8bb0216045c083805b01ea20ac6128119016a178c17b805709ee021c39784e30211021e06f8103027621fc31a40578a1622ec0858117020e016c07a882b184a046405a8041009e04a42f181790626173c3be80f3010e1304271851901be26c443d86e9140e1d4402b828a810f02d402080810bc60bdc45d810b02fa045c08488770e5e05dc7e2827721ea0e6c04385bb050622cc22f811512ca02e43688162822b02ec1748099075e3d047d841098bc61d846e98223188a22a4171861881e722ec0858041010207242f186df10fe1c6c24289f1237625e44da80990a320ebc26080f310f605dc09d40f3868a250c20c839a8083058478f4005820e016c01480f510561f9c3f480c104b603740be8055022e0434050869b000a02dc3be85cf0c72010408488bb021602d407e80a3192217f42ff84c1017603cc4f889f3136a3724612811902c200d41408a73013218d46b284f719ea23ea079c82b0d361df431c80a31426261c2e787e70fd21f8453780ed1b22)))) (q (q (ReplayFast.packedGroup 6 0x7e00e880b0e5a008c23f83451d0a007c00b817d00a601d4015847319c1008e1a28cd900e2143c028402182fa000403080a1016a22e408b869b01ea042c0868017046a0014083802107361064023802306420a6c02e899513de2894025849b14de276c08f84930392271c063845f010200e446b8065840215141ac4039894e037c01c405d85360c8420c8c9112da284c1698f6507ee080423180db0f81011e076812111de27b2011c017046a0184085802107361064083800502fa000405080b51172045c34d80f5021a011c4ca89ef14de01b402589db023e008c06689df01c60a84040803f0dbe0174508816d03c602da025c17d022e1a6c085810d046a04ac1d7818d0102016c41580a7016e1df405140238d3629bc20c810d13b6047c0638aad13be2a840af8023007d011e0be81170d3604346488a1300763d940238463155a01aa010c061000202d445c811701ea042c00e8017046a0084512804b08fe0d140858235075e0192025c00102fa005c11a80610216028407a80b51172045c00e8021144a1a6c025847f068a276c0668065810200e6083800500b600e4032406d82fa041c00281170d36071c01d80cf1dc6274c4ee8a11121619e4035cec100b5008e263802280431ce4050817d19224114040802112ee11fc1a28b1700cb45c408c402182fa1a6c64885ff0bfa00ec5098987009611fc1a283ef020e0014086802103be019437181c301da034433e89f313f202a409c819d1b9223b42e786b71dbe125408c83971b9d01960be805d05260a7420a8aad1891012e0be8107000a1a6c0868417085a10ac66c819b02720a4c02589ef01da017450a8a191436275c4a08f650bfe1a040328357155a24c411d805a80cb0c943408c930f8101763df86af0f81012e0be8987142619f436f92ef0f7d011e20c869b192225b44c3812107ee0a6c150829f12b61b84550402393ae24fa010cc910bfe17f47b2898700423d3c01140219922261c7b285ff11b60c944959080803f00746d38d450e5a202c1a2847f10f6023c00f8e6300962bea00fc0b3072a43cc711401d802e000445c8061003e22dc08b80a10c7202dc0ad863700aa042c11a80f500b6004400e8955144a02d405380fd023204ac105832304be019c11881010281007602d8117014218e405b815b021608d44fe80b5014e007408c401f916e018402a805b02fa22e408b800101421a6c0858017046a03d400880b500d6008409583af031a020402389b313de029c05b85cf003e1c72023c061002e08d40858021075e0204095818d000205f402a88b9022e02d40508c91004f06ac05380b6804300040be8017046a018408580551172045c00880b501421a6c0138955132a27bc512805d022e03d40be869b14de042c076805b00d604345438065004223ec47c808111ea2ad454d8179008e029c08c820b04cd01ae3fb84d31d9a0b12032c36f041a10ac70040218d36072406680150b0601946a7820b0041019e00290af020d009e000817d002e08d4030810b00aa22e408b80f5002202d402d80a10d3627f4648897706de00ec7b285fd1456168401387e1000a0d640ef841708320e6c1a2847f19b2066c038806f0526143c3eb81e50e6608c40dc405d819e10b44ed401f89a207dc2e7861307d1005e00b800100c2028405a88b902b6045c07e8275044218e43f6887f025e02da00bc05d016a007c4058016803f0184000805d016a017c08c805b116e03d40be80a11172045c34d810b021a0014083801f105600e41cd8a27144a01e44eb8a130dc21b8c2ff87bf0f7a019c150829f0a9e03140af405d82fa000403080a1021604341a880551172045c34d80b5116e022403580f50022016c1cd807d002e1aa44528169069201b40408119013a27c44f78d8513ae275452387410bfe07fc02e409d87720c8c0e4869b01da1c7404e8d7f246e28bc0ba8ed8813b17344198ab513be04945238af31e1101f60be81170d36016c69580b701ea042c08681071056127403e81c7083a0274040822110fe05b203ec69b00fa27bc4f68a1314f61b8c0a4407d8d3603b4537807c813b1a6c09f8151019602464eb890080fb052454386bc80db0f0c19e837300da408a03cc82b144600e2036c0bb03f617fc500874080bf0f0c1128079073e452a00fc33d11720004222847f00be066c66c807d01d6084c00f830505f20e52035c33d0002111423f805f04c101760a8809080771a9c87e402b8e5a462422484e700ba083c306401d841600aa005c2290436217a000c0611172002c000805b00ae220407b806b103a31145764001801622dc00e880b0e5a026c055800b003a1cb404d85e3000222e4030810b116e03d404e817d0736202c04c80f7256e0384329806d0d9e11c401d92e1247501b645c80610216000404c817d001622dc07a801d013a0e6c07b80e10ca64adc396809b0bc6202c7cc8b111c720364036803b1f2e47e204ec72d1016178c3e884e304fa071403a85df013a4c0c7cc855b2311007603080b7117222dc07a817d022e000404c810b000a041c00e839b0832016c3be882b1ae228944b68a1302421b0c76087bf00ce153c2a4829f05360a840e386a1027e03040bd40e188c2106408b80b70b9e02040948284803b05f403080b71172002c45b80f500b61df407985e30ca600740c980b48157) (q (ReplayFast.packedGroup 6 0x178c017826a80771cb423a80df09c60aec35f86190ebe1f8465c80751ade06241e48ff0806739a444b86a5179500be166803080330f246e7803108ea00cc43f8242802b11d40be83df0006005407e8a8b058605bc0178fbd10fe1c8439484af039e06ec05780231f2e39c400c8af1025a01a4138808c806b0ed40cc80988007230c00180b5000e00c411a817d072e00d4462864900ba063c095810b028a043408b8107000a0e6c08c83af19121a7c0408a491496290c4eb8a1711de1b0c09080a7016e058402080ef04d202847b28969007617f41aa814909861da441b815f054224ca01ac235000602d401188c50c9204ac043810a8007230c0308053046a00d4040803f000e02d4018839b03a227bc4ca8425000a04340be81170d3e227c52489d712f23c941ac835b1cfe028405d81a1016e04a4462810b0006072403184631b66353c03740359186018405a88c5021600fc0038031073607444ca842500b60014083810d02fa045c05890830d3e3cf45248a4b148602ec4b989d712f2285c361806b01423ce406381490ece20dc4e38071023200d4053816114e602dc13485fd2236130c47c820102bd01c648380c715b62c5c46d8a41155a17e4256406ba2fa3c7c035901f1b4501be2e48a5e80d71e6c274806a80db00fc1cd8099010241dc050406b8bc6194c0498adf2675014e461802780c2045c01f817d0d3e026402a8023004e014c5648a491496290c4bc8a1711de01ac0858145155625cc08c8205020e00140be803f00b602d43618765006201043df8c6b0736020414f854f024245bc0af406b918a0042029c0070021009e030803f01320154011802702160514035803f022e05f434f8973041a041c002803f022e05f434f8dcb1496285c52489791b0a2aac08c805b016a1b0c02080310102014c1cd916f1cfe118c232811c80d7001c01c402780c2045c01f817d0d3e01540118027159229245258a431b0a372450b896b0132009c0028741040a1cfc01f81070fde17d446280f5020e00140be803f021a016c05a81fd105600c40ac87bf053e0e6a013c03f02fa1a7c04c800701ea1fd409a89cf1492292c5218d8512f2009c6e488ef12d636743a08119040a178c260800701ea1edc01f817d0d3e0264086805b016a010423a802f0102129c0e28e7f00660e6c0ab8425017e234c46b88df11ee259c1328573054a2ad40cf867a80670d14236860b1eed0006000803280cb000410b405d80020602029c00101a500c60008030800700040014051800205aa025c0010295011e000813c808b000409b400f8002003a01fc00101b900e600080d48057000422c40238046018402a809901ea004401580b500020e5c06e80a102fa1a9402a805b0fea273c44b80e9149236144eb8cbf1d460d5408c90a50072042c1d7808102c2022c05340398c6e11d400a8d4d1baa056c53985030c5100ae07a800101ba02840be86a500b61fd404c89cf112e29246c289d7197e3a8c4a5811902ae02d40158145210500ae000846f01ba05f405090a50c6e0f246e788c702b621fc6824027841a400a011c0011186018406e80550132028408b86ab004602d4462810b02560ebc6e5811902fa020452489d7004d008e000806101ba028446181170d56026402a810d118a042c0a280071b96041c5258a1702fa008469d8973018e252c102820d20320c94635876500b5008621b86b5019e34ea00fc95704c5000645d8000803b08841f0839e802b03f400a809715ee0b4200ac0350cba29cc60f4001916e005431b801d02fa000405a8061014222e408b815b0c7203f405b80a70042202c396801e8043018408580f5002a000445c815b016a028408b8639016e029c08c832300b601cc0be810702da019c36f809f144a261c068401f8282140c08085051c4607bc0f38ad91a8a005e2c38202802b22dc00080610142042c00e8739002e08d444980f5016a22e4010880b0e5a007c0118955132a26cc4f78a2500560b0401f82cf058e012c08583210582045c0be869b14de0e6c023841900b6276c08f8493002a0d64063845f010225d401c823302320f3c022403f80c2042c07a88930002005c00e8739016a22e4010880b0e5a045c00f8023132a26cc4f78a2500560b040be80a112aa08d41cd805b007e012e1cb812b075e063404080458e5a03f40778035014e05849399120807f0c8434d8a6f008e10644ed811f09260334063845f010200e414c806480730c840af84a701be03f48b88395023201cc118820704bd00ae0be82350216028408b839b007210643db869b01ea043401588030b9a15fc2ba91310e2a17f40de81c90dbe274c04080fd11de25ac3408139034e1f6407d88b28057042c0508117073600e4023805b0d3603d4086803f02560ebc0c680810056277c38e8491014e21843b8814e807f045c34d8a6f0216011c20c810d13b6047c06689df1206020401f8de511e204640538045016e13343be851e8073106434d81c70076033c09f80908057016c07a810b063620cc05381788047005c11a8061021602d445c81170042007c1cd841902fa0074405800101421a6c6488977130e17f482284c101022bc46a285431d4a07ec33d83590dbe0e5c095818d01fa01ec0779272803f0074396880b00020d1423f8cf31d0a008c224801f0eb609448c88afb14e5) (ReplayFast.packedGroup 6 0x4030800f02fa231c08b869f08ea01b402a8011026a29344e789f509820024016800f000a01840be869f01fa0414040804d0a1e22cc36f862b0c463c9c29e80b680130014007800100c2004402a817d118e045c34f89cf098201b423a806b00ca182c6a68103007629cc0e24007997244d4034861a800b06c4000c8c3016a01840078007000a05f402d8107000223140198a4b142e1b0c52788ed149a27d4521896b11de028400481170d3e042c018802500460e6c08c8081008a107c1dc831914aa07240768015119d0006030800f001205f408b869f118a042c003800500b6178c0008081010600ac07b803f0736014c00d80890232049c045823900ae01740d081fb082e02dc44e87830086007c524403f801e27ac321402b80c2003c462810b022e0724004808302fa1a7c02d8007020e0014018809507360464321841f1496290c5278a1711de25ac47686c31f120c6452a824f002b0c740c88061002a153c556813f12160fec05e825c802b1a041f987c0801302d4030800f000e001402d8055022e002405090e3016e00c41cd802700c2003c0c88007000a016c02a8117118a002405090e302fa041c34f88971496285c3618a4d13ea29244eb810b1096020402281c902a2012407689630292272c41b8902801302d4030800f118a042c00380310736107c1bd85f5000a05f402d8107022e1a7c44b8a4b142e1b0c52788ed148625ac4778a491242361402a85e30012046400a8779161e020475e83b903920c6452a84c1049e241c12c891b1352046c31b86470c2e2bbc05d8681014a0442004c061001e178c462810b000e00c41cd841f00ca00140be81170d3e225c52689f5149224846c28055020e016c00480470102072401480b7009e04a43bb80631b6643b404286df03f601dc02b818b017600ac089807b259e03c412390f30c6a01fc28387ec8053011c32780408013002404d4015802a02d2010c03f0025006e028879d0052163c410806900e1005e39680211ba629cc12a801b013e005c57d400380be000a041c0830005027e4648002805300a4001409d95f2000a04dc13b000500060008002813306b400140098012000a04bc49f00050256372800281272c340014091830a000a047c0f90005023604a800281170ba400140899b8a000a043c1b3000501fe03f800280fb3184001403d807a000a03dd31b000501e60f0800280ef408c00140719cea000a037d1bb000501b6653800280d70f04001406981ce000a032c33d000501761b9800280af0dd40014053867e000a028c2250005012e1ea8002808f0f0c00140459186056a020c0030bc60cf41e587ed1a9a46ec116838e807f000c0d68d028077000c7bb81b6806f000c32c86f101ca32942fb813b1b8620b425786c918564b84277809505da01d410e40358cc21bc465285e3020a3f5482890e500ed009e18b8002804b000c372805e8047000c1e280fe804300dc396801d9bbe000a00ac003003a36e2001c0b500c2016c00180f5007e00540a2810b046a05f401a8023014222c45248979004e1bc40128021072e0ebc07785e9010100963788073011634b4040402180060054030803f046a042c0be8035014222c45258a171b92016c07a8145021a009412d8107006201440ab882b1d8212f4010839b0542031c1924025804e1bc43838003002a018401f8235021605f401a80a11162293c4768a4b1b9229244bc86a501ea05140108d2d12e602040bf811906460edc24d813108be073445989371052009201ac01500c2042c11a80350256021a01ac06100b6000c07a803f002a051411a817d004e0ce4378839b1e3e020401a825b020e0144022815710560a8452580bf0192285c06140358de2329408285e306063eb40e54027800600e400ac8c700290066378864d0de6416200ac03b004e02d423a839700c2000c07780410142006400a8b0900960174023401980c2045c01f817d0d3e009c05a8099010200d4822811913ae0064524813280973c3c32e8c1f0a06037a020c027016a00ec1cb80ef00c2045c01f817d0d3e016c00180f5013200bc1cd81d1136627bc02080b70b9e1df40fe81070e5a33cc17b80df09c6014c00a808102523c9c38e86df021e012c28e850f09ee089a029c00300ea3c52020c061007e045c0be869f004e02d401d839701de00bc0998a4912f202641cd8425034213a4327805701763f5456f811906be019401a81fb0b2e053201dc061022e00fc0be869f0006009c07a809900aa00443fa89cf0172130451280610132015400180f502fa00fc02d86ff041604640fd87f50022008c01380b5072e005401d80b700a6045201dc027016a11d41cb8dd51a9a059432781d8804f231c05a806100b605f400180f50132043401f81170d3e009c12d8107006239a40ab882b0736292c5218425142e29ec0288ec10d861b8c14f829b054215242a780c0804f009c0308117016a11d40be8099007e1cb402e8081007602840ad908b00da105c00c83451cc602b489d8243049a262c009403b82fa018401f81170d3e009c00180b5013201041cd81d103521ee451281fb017600ea02ec17d00c200fc08b869f08ea00541618f81045e0c140f88303108e388c36f805d0fbd00ee396805b01ea178c04d81a1016e1df401d405d8a861f845494053862635ba020c06100b6))) (q (q (ReplayFast.packedGroup 4 0x19c5128cad006244141cd400799e6025c003809c8033000401c401380c2000400787e104b6027467940118002003c00280610012004402a817d0026006c00c8119002a1fd408586f1067200dc1cd8081083e0ef41dc834d1052455200dc061001e001402a80a101d22e4200cc00100360054009805900ca02342f1804f010e0062009c00100c2003c002801d02320054016817d00aa1fd400880090216009c32a804d002602843528897139e292c2608dc905be1502009c001001e0014030801d023200543788655004e01543fa80110012042c02d83390bc61bbc01a839b0de61fb434c8273002620ac8608106803b0054006c01b008e019401380290042121c006401b890a01ba00ac0010072002605a800900d601b40bb80148013003c002800100c2004402d8009020e20ac12d817d003a02d400d806d004e041403c88c700c2001400780010232004402a805b0012041c415825b02fa045c34f88e3258a170426081528037003c00280610002004402d8009020e20ac12d817d0036007605b883f118e045a00dc00500020184008805500b60024083882b016a0184000800f000a064401e804b020e096c0be8065006201b430580290736041405080990d4a045c019842914861b8c53d4009816a01ac004872d002b03bc00e4009800a) (ReplayFast.packedGroup 3 0x4e007800500c20054004810b02fa001c05086a50016225c5258dc90022016c3968091023242ec414817300ca33cc37880ef070a22cc1c18d0280170004007806100221f8412d800b002e0e6a005c001001e001403080150e0e0024085801104b61cb404881190646016c039806519e61fec3fe87e102fa001c05086a5158e292c5218a4f1b9225ac476801300c2003c0c8800510be042c20f817d0a1603bc0138397010240dc08f849311f2002c0d2859d0cf5004e002800f03221a94414883110661f5c2a191ab0cf6067c06b4007800a003c030801100ca0024085805b011e13a408c80730646004c00c8661000e)) (q (ReplayFast.packedGroup 2 0xe6c00580a1158e292c6e48007020e2b5c0018118800f002c008806519e6000600080070022000c539807500f9002e007800500c2001c05b805b0016041c0fe8117002232940bb809280170044032851a800f0014030800f02fa001c05086a50012002c44b8a4b1b92042c02d80150026041c56b800d0231) (ReplayFast.packedGroup 0 0x5a8011000600bc00580008007003c002806102fa0044004810b00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h59 h107 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2771,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z850,Z3780,Z850,Z850⟩,⟨Z1460,(R Z4155 u115 115),Z1460,Z1460⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u71 Z309 71),(R u59 (R u57 Z3014 57) 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3925,Z995,Z995⟩,(R u127 Z1575 127),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u107 Z513 107),Z3380,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,(R u127 Z2424 127)⟩,⟨⟨(R u70 Z667 70),Z3574,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1351,Z4070,Z1351,Z1351⟩,(R u6 Z1925 6),Z2656⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3825,Z882,Z882⟩,Z1486,(R u107 Z2201 107)⟩,⟨⟨(R u1 Z370 1),(R (R Z3184 u58 58) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z3943,Z1022,Z1022⟩,(R u128 Z1622 128),Z2333⟩,⟨⟨Z556,Z3434,Z556,Z556⟩,⟨Z1178,Z4015,Z1178,Z1178⟩,Z1826,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z703 7),Z3623,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4088,Z1380,Z1380⟩,(R u7 Z1968 7),Z2688⟩⟩,⟨⟨⟨Z141,(R u127 Z2840 127),Z141,Z141⟩,⟨Z921,Z3868,Z921,Z921⟩,Z1512,Z2238⟩,⟨⟨Z425,(R u128 (R u127 Z3297 127) 128),Z425,Z425⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1693,Z2361⟩,⟨⟨Z593,Z3486,Z593,Z593⟩,⟨(R u121 Z1251 121),Z4033,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1851,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z746,Z3665,Z746,Z746⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,Z2011,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2885 u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3907,Z974,Z974⟩,Z1535,Z2260⟩,⟨⟨Z459,Z3327,Z459,Z459⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2384⟩,⟨⟨(R Z628 u69 69),Z3519,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4051,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3735,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1419,Z4136,Z1419,Z1419⟩,Z2063,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3786,Z858,Z858⟩,⟨Z1468,Z4160,Z1468,Z1468⟩,Z2154⟩,⟨⟨(R u71 Z313 71),(R u128 Z3095 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3929,Z999,Z999⟩,Z1581,Z2311⟩,⟨⟨Z527,Z3386,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u115 115),Z2440⟩,⟨⟨(R u70 Z674 70),Z3593,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1362,Z4074,Z1362,Z1362⟩,(R u70 Z1940 70),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3829,Z892,Z892⟩,Z1491,(R u107 Z2211 107)⟩,⟨⟨(R u65 Z399 65),(R (R Z3209 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨Z567,Z3441,Z567,Z567⟩,⟨Z1190,Z4019,Z1190,Z1190⟩,Z1833,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,(R u7 Z1978 7),Z2692⟩⟩,⟨⟨⟨Z164,(R Z2855 u115 115),Z164,Z164⟩,⟨Z929,Z3876,Z929,Z929⟩,Z1517,Z2242⟩,⟨⟨Z433,(R u128 Z3302 128),Z433,Z433⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,Z2366⟩,⟨⟨(R Z602 u5 5),Z3495,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1258 121),Z4037,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,Z2568⟩,⟨⟨Z758,Z3674,Z758,Z758⟩,⟨Z1406,Z4114,Z1406,Z1406⟩,Z2022,Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z2894 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3911,Z978,Z978⟩,Z1540,Z2264⟩,⟨⟨Z468,Z3335,Z468,Z468⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1733,Z2410⟩,⟨⟨Z633,Z3528,Z633,Z633⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,(R Z1901 u69 69),(R u59 Z2612 59)⟩,⟨⟨(R u65 Z824 65),Z3756,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1423,(R Z4141 u115 115),Z1423,Z1423⟩,(R u121 Z2100 121),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3801,Z868,Z868⟩,(R Z1478 u125 125),(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3933,Z1003,Z1003⟩,Z1604,(R Z2325 u125 125)⟩,⟨⟨Z548,Z3413,Z548,Z548⟩,⟨Z1158,Z4005,Z1158,Z1158⟩,Z1811,Z2450⟩,⟨⟨Z682,Z3611,Z682,Z682⟩,⟨(R Z1372 u123 123),Z4079,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),Z2664⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2812,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3854,Z898,Z898⟩,Z1496,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u65 Z408 65),(R u127 Z3257 127),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1039,Z3951,Z1039,Z1039⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z576,Z3454,Z576,Z576⟩,⟨Z1200,Z4024,Z1200,Z1200⟩,Z1838,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z726 71),Z3652,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,(R u71 Z1994 71),(R Z2696 u115 115)⟩⟩,⟨⟨⟨Z190,Z2869,Z190,Z190⟩,⟨(R Z950 u115 115),Z3881,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1526,(R u107 Z2252 107)⟩,⟨⟨Z442,(R u128 Z3316 128),Z442,Z442⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2374⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,⟨Z1269,(R Z4042 u115 115),Z1269,Z1269⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z772,Z3696,Z772,Z772⟩,⟨Z1410,Z4118,Z1410,Z1410⟩,Z2033,Z2739⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z2902 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3915,Z983,Z983⟩,Z1565,Z2275⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R u127 (R u107 Z2414 107) 127)⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1317 u122 122),Z4060,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1909 6),Z2647⟩,⟨⟨(R u65 Z832 65),Z3760,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,(R u121 Z2107 121),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3808,Z875,Z875⟩,Z1482,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1009,Z3939,Z1009,Z1009⟩,(R Z1612 u64 64),Z2329⟩,⟨⟨Z552,Z3422,Z552,Z552⟩,⟨Z1168,Z4009,Z1168,Z1168⟩,Z1820,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3617,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,(R Z4084 u115 115),Z1376,Z1376⟩,Z1952,Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2832 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3862,Z907,Z907⟩,Z1506,Z2234⟩,⟨⟨Z417,(R u128 (R u127 Z3293 127) 128),Z417,Z417⟩,⟨Z1048,Z3955,Z1048,Z1048⟩,(R u65 Z1682 65),Z2357⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,⟨Z1213,Z4028,Z1213,Z1213⟩,Z1847,Z2541⟩,⟨⟨(R u71 Z732 71),Z3658,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,Z4104,Z1392,Z1392⟩,(R u71 Z2002 71),Z2703⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2880 u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z3901,Z963,Z963⟩,Z1531,(R u107 Z2256 107)⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2379⟩,⟨⟨Z619,Z3512,Z619,Z619⟩,⟨(R (R Z1291 u25 25) u58 58),Z4046,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1883,Z2586⟩,⟨⟨Z789,Z3712,Z789,Z789⟩,⟨Z1415,Z4132,Z1415,Z1415⟩,Z2049,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2944 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3921,Z988,Z988⟩,(R u127 Z1570 127),Z2291⟩,⟨⟨Z506,Z3373,Z506,Z506⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R u107 Z2419 107)⟩,⟨⟨(R u6 Z653 6),Z3566,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4065,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1920 6),Z2651⟩,⟨⟨Z840,Z3764,Z840,Z840⟩,⟨(R (R Z1451 u25 25) u61 61),Z4150,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2132,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2778,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z852,Z3782,Z852,Z852⟩,⟨Z1462,(R Z4156 u115 115),Z1462,Z1462⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3052,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z3926,Z996,Z996⟩,(R u127 Z1576 127),Z2304⟩,⟨⟨(R u107 Z516 107),Z3382,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1774 107),(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨(R u70 Z668 70),Z3575,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1354,(R Z4071 u115 115),Z1354,Z1354⟩,Z1926,Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2802,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3826,Z884,Z884⟩,Z1487,(R u107 Z2203 107)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3198 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z3944,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 Z1626 128),Z2334⟩,⟨⟨Z557,Z3436,Z557,Z557⟩,⟨Z1181,Z4016,Z1181,Z1181⟩,Z1827,(R u128 Z2469 128)⟩,⟨⟨(R u7 Z704 7),Z3627,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,(R u7 Z1973 7),Z2689⟩⟩,⟨⟨⟨Z161,(R u127 Z2841 127),Z161,Z161⟩,⟨Z924,Z3873,Z924,Z924⟩,Z1513,Z2239⟩,⟨⟨Z427,(R u128 (R u127 Z3298 127) 128),Z427,Z427⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,Z2362⟩,⟨⟨Z596,Z3488,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4034,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1852,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z749,Z3668,Z749,Z749⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,Z2013,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z2887 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3908,Z975,Z975⟩,Z1536,Z2261⟩,⟨⟨Z460,Z3328,Z460,Z460⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,Z2386⟩,⟨⟨(R Z630 u69 69),Z3521,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1298,Z4052,Z1298,Z1298⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3737,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,(R u121 (R u107 Z2093 107) 121),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3787,Z860,Z860⟩,⟨Z1471,Z4162,Z1471,Z1471⟩,Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3096 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3930,Z1000,Z1000⟩,Z1587,Z2313⟩,⟨⟨Z528,Z3388,Z528,Z528⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2442⟩,⟨⟨(R u70 Z676 70),Z3596,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4075,Z1365,Z1365⟩,(R u70 Z1941 70),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2807,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3830,Z894,Z894⟩,Z1492,(R u107 Z2214 107)⟩,⟨⟨(R u65 Z402 65),(R u128 (R u127 Z3245 127) 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,(R u1 Z1647 1),Z2341⟩,⟨⟨Z568,Z3445,Z568,Z568⟩,⟨Z1193,Z4020,Z1193,Z1193⟩,Z1835,Z2483⟩,⟨⟨(R u71 Z720 71),Z3641,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1385,Z4095,Z1385,Z1385⟩,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨Z187,Z2859,Z187,Z187⟩,⟨Z935,Z3877,Z935,Z935⟩,Z1518,Z2243⟩,⟨⟨Z434,(R u128 Z3303 128),Z434,Z434⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1701,Z2367⟩,⟨⟨Z607,Z3496,Z607,Z607⟩,⟨(R u121 Z1260 121),Z4039,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1863,Z2570⟩,⟨⟨Z760,Z3689,Z760,Z760⟩,⟨Z1407,Z4115,Z1407,Z1407⟩,Z2023,Z2732⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z2896 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3912,Z979,Z979⟩,(R Z1560 u63 63),Z2265⟩,⟨⟨Z469,Z3337,Z469,Z469⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1736,(R u127 Z2411 127)⟩,⟨⟨(R u6 Z635 6),Z3530,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,(R Z4057 u115 115),Z1307,Z1307⟩,(R Z1902 u69 69),Z2613⟩,⟨⟨(R u65 Z826 65),Z3757,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1426,Z4142,Z1426,Z1426⟩,(R u121 (R u107 Z2102 107) 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2788,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3803,Z870,Z870⟩,(R Z1479 u125 125),Z2165⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3934,Z1004,Z1004⟩,(R Z1609 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z549,Z3415,Z549,Z549⟩,⟨Z1163,Z4006,Z1163,Z1163⟩,Z1812,Z2453⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨(R Z1373 u123 123),Z4081,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2813,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3859,Z902,Z902⟩,Z1497,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u65 Z409 65),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1041,Z3952,Z1041,Z1041⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨Z577,Z3456,Z577,Z577⟩,⟨Z1202,Z4025,Z1202,Z1202⟩,Z1839,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3653,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,Z4099,Z1389,Z1389⟩,(R u71 Z1997 71),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2871,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3896,Z951,Z951⟩,Z1528,(R u107 Z2253 107)⟩,⟨⟨Z443,Z3317,Z443,Z443⟩,⟨Z1079,Z3970,Z1079,Z1079⟩,Z1710,Z2376⟩,⟨⟨Z613,Z3508,Z613,Z613⟩,⟨Z1280,Z4043,Z1280,Z1280⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z777,Z3707,Z777,Z777⟩,⟨Z1411,Z4119,Z1411,Z1411⟩,Z2034,Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2908,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3916,Z984,Z984⟩,Z1566,Z2276⟩,⟨⟨(R Z500 u43 43),Z3352,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1122 7),Z3988,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R u107 Z2415 107)⟩,⟨⟨(R u6 Z648 6),Z3550,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1318 u122 122),Z4061,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1912 6),Z2648⟩,⟨⟨(R u65 Z834 65),Z3761,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1442,(R Z4147 u115 115),Z1442,Z1442⟩,(R u121 Z2109 121),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3809,Z876,Z876⟩,Z1483,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3940,Z1013,Z1013⟩,(R Z1613 u64 64),Z2330⟩,⟨⟨Z553,Z3425,Z553,Z553⟩,⟨Z1172,Z4010,Z1172,Z1172⟩,Z1823,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3618,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,Z1958,Z2685⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 Z2834 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3863,Z911,Z911⟩,Z1508,Z2235⟩,⟨⟨Z421,(R u128 (R u127 Z3294 127) 128),Z421,Z421⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1684 65),Z2358⟩,⟨⟨Z583,Z3477,Z583,Z583⟩,⟨Z1214,Z4029,Z1214,Z1214⟩,Z1848,Z2553⟩,⟨⟨Z735,Z3660,Z735,Z735⟩,⟨Z1393,Z4105,Z1393,Z1393⟩,(R u71 Z2003 71),Z2710⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2881 u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z3902,Z964,Z964⟩,Z1532,(R u107 Z2257 107)⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2380⟩,⟨⟨Z622,Z3514,Z622,Z622⟩,⟨(R (R Z1292 u25 25) u58 58),Z4048,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1884,(R Z2588 u122 122)⟩,⟨⟨Z790,Z3713,Z790,Z790⟩,⟨Z1416,Z4133,Z1416,Z1416⟩,Z2059,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z991,Z3922,Z991,Z991⟩,Z1571,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u107 Z507 107),Z3375,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1132,Z3992,Z1132,Z1132⟩,Z1758,(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨Z656,Z3568,Z656,Z656⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,(R u6 Z1921 6),Z2652⟩,⟨⟨Z845,Z3775,Z845,Z845⟩,⟨(R (R Z1453 u25 25) u61 61),Z4151,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2135,Z2767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3783,Z854,Z854⟩,⟨Z1465,Z4158,Z1465,Z1465⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z311 71),(R u59 Z3061 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,(R Z3927 u115 115),Z997,Z997⟩,(R u127 Z1578 127),Z2306⟩,⟨⟨(R u107 Z519 107),Z3384,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1777 107),(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨(R u70 Z670 70),Z3589,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,(R u70 Z1935 70),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2803,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3827,Z886,Z886⟩,Z1488,(R u107 Z2205 107)⟩,⟨⟨(R u1 Z379 1),(R u128 Z3199 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3945,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2335⟩,⟨⟨Z562,Z3437,Z562,Z562⟩,⟨Z1184,Z4017,Z1184,Z1184⟩,Z1828,(R u128 Z2473 128)⟩,⟨⟨(R u7 Z706 7),Z3629,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,(R u7 Z1974 7),Z2690⟩⟩,⟨⟨⟨Z162,(R u127 Z2846 127),Z162,Z162⟩,⟨Z925,Z3874,Z925,Z925⟩,Z1514,Z2240⟩,⟨⟨Z428,(R u128 (R u127 Z3299 127) 128),Z428,Z428⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2363⟩,⟨⟨Z599,Z3489,Z599,Z599⟩,⟨(R u121 Z1255 121),Z4035,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1854,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z751,Z3670,Z751,Z751⟩,⟨Z1404,Z4110,Z1404,Z1404⟩,Z2016,Z2727⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 Z2890 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3909,Z976,Z976⟩,Z1537,Z2262⟩,⟨⟨Z463,Z3331,Z463,Z463⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R (R Z2408 u43 43) u63 63)⟩,⟨⟨(R Z631 u69 69),Z3522,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1301,Z4054,Z1301,Z1301⟩,Z1895,(R u59 Z2599 59)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3739,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,(R u121 Z2096 121),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2785,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3789,Z863,Z863⟩,⟨(R Z1476 u125 125),Z4163,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2158⟩,⟨⟨Z315,(R u128 Z3097 128),Z315,Z315⟩,⟨Z1001,Z3931,Z1001,Z1001⟩,Z1592,(R Z2323 u125 125)⟩,⟨⟨Z540,Z3390,Z540,Z540⟩,⟨(R u71 Z1155 71),(R Z4003 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2444⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1370 u123 123),Z4077,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2809,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3831,Z895,Z895⟩,Z1493,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u65 Z403 65),(R u128 (R u127 Z3246 127) 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,(R (R Z1661 u41 41) u49 49),Z2342⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨Z1194,Z4021,Z1194,Z1194⟩,Z1836,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z721 71),Z3642,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1386,(R Z4096 u115 115),Z1386,Z1386⟩,(R u71 Z1991 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨Z188,Z2862,Z188,Z188⟩,⟨(R Z947 u115 115),Z3878,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1519,(R u107 Z2250 107)⟩,⟨⟨Z437,(R u128 Z3308 128),Z437,Z437⟩,⟨(R u6 Z1074 6),(R Z3967 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2368⟩,⟨⟨Z609,Z3498,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4040,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2571⟩,⟨⟨Z761,Z3690,Z761,Z761⟩,⟨Z1408,Z4116,Z1408,Z1408⟩,Z2025,Z2733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z2899 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z3913,Z980,Z980⟩,Z1561,Z2268⟩,⟨⟨Z471,Z3339,Z471,Z471⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,Z2412⟩,⟨⟨(R u6 Z638 6),Z3543,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1309,Z4058,Z1309,Z1309⟩,(R Z1904 u69 69),(R u59 Z2614 59)⟩,⟨⟨(R u65 Z828 65),Z3758,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1427,Z4143,Z1427,Z1427⟩,(R u121 (R u107 Z2104 107) 121),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2790,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3805,Z872,Z872⟩,(R Z1480 u125 125),(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3178,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1006,Z3935,Z1006,Z1006⟩,(R Z1610 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z550,Z3417,Z550,Z550⟩,⟨Z1165,Z4007,Z1165,Z1165⟩,Z1815,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3615,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1374 u123 123),Z4082,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3860,Z903,Z903⟩,Z1499,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u65 Z411 65),(R u128 (R u127 Z3291 127) 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1043,Z3953,Z1043,Z1043⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨Z578,Z3458,Z578,Z578⟩,⟨Z1207,(R Z4026 u115 115),Z1207,Z1207⟩,Z1841,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3654,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,Z4100,Z1390,Z1390⟩,(R u71 Z1999 71),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2875,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3898,Z952,Z952⟩,Z1529,(R u107 Z2254 107)⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2377⟩,⟨⟨Z616,Z3509,Z616,Z616⟩,⟨Z1283,Z4044,Z1283,Z1283⟩,Z1880,Z2580⟩,⟨⟨Z786,Z3708,Z786,Z786⟩,⟨Z1412,Z4120,Z1412,Z1412⟩,Z2042,Z2745⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2942 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3917,Z986,Z986⟩,(R u127 Z1567 127),Z2278⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,⟨(R u7 Z1124 7),Z3989,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,(R u127 Z2416 127)⟩,⟨⟨(R u6 Z650 6),Z3563,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1319 u122 122),Z4063,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1915 6),Z2649⟩,⟨⟨(R u65 Z835 65),Z3762,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1449 u25 25),Z4148,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2117,Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2797,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3816,Z878,Z878⟩,Z1484,(R u107 Z2197 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1017,Z3941,Z1017,Z1017⟩,(R u128 Z1617 128),Z2331⟩,⟨⟨Z554,Z3430,Z554,Z554⟩,⟨Z1174,Z4011,Z1174,Z1174⟩,Z1824,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3619,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,Z4086,Z1378,Z1378⟩,(R u7 Z1962 7),Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3864,Z916,Z916⟩,Z1509,Z2236⟩,⟨⟨Z422,(R u128 (R u127 Z3295 127) 128),Z422,Z422⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),Z2359⟩,⟨⟨Z584,Z3479,Z584,Z584⟩,⟨(R u121 Z1246 121),Z4030,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1849,Z2560⟩,⟨⟨Z739,Z3661,Z739,Z739⟩,⟨Z1394,Z4106,Z1394,Z1394⟩,(R u71 Z2004 71),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2883 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z970,Z3904,Z970,Z970⟩,Z1533,(R u107 Z2258 107)⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2381⟩,⟨⟨Z625,Z3515,Z625,Z625⟩,⟨(R (R Z1293 u25 25) u58 58),Z4049,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1886,(R Z2589 u122 122)⟩,⟨⟨Z791,Z3715,Z791,Z791⟩,⟨Z1417,(R Z4134 u115 115),Z1417,Z1417⟩,Z2061,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u59 (R u57 Z3001 57) 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3923,Z992,Z992⟩,Z1572,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u107 Z510 107),Z3376,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1139 71),Z3993,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u43 43),(R u107 Z2421 107)⟩,⟨⟨(R u70 Z661 70),Z3569,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1343 u25 25),Z4068,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1923 6),Z2653⟩,⟨⟨Z847,Z3776,Z847,Z847⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4153 u115 115),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2138 u41 41) u58 58),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3784,Z856,Z856⟩,⟨Z1466,Z4159,Z1466,Z1466⟩,Z2150⟩,⟨⟨(R u71 Z312 71),(R (R Z3078 u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,(R Z3928 u115 115),Z998,Z998⟩,(R u127 Z1579 127),Z2309⟩,⟨⟨Z521,Z3385,Z521,Z521⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1783 107),Z2435⟩,⟨⟨(R u70 Z673 70),Z3591,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1360,Z4073,Z1360,Z1360⟩,(R u70 Z1938 70),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2805,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3828,Z889,Z889⟩,Z1490,(R u107 Z2209 107)⟩,⟨⟨(R u65 Z396 65),(R u128 Z3200 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1031,Z3946,Z1031,Z1031⟩,Z1640,Z2336⟩,⟨⟨Z563,Z3439,Z563,Z563⟩,⟨Z1186,Z4018,Z1186,Z1186⟩,Z1829,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z714 71),Z3632,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,(R u7 Z1976 7),Z2691⟩⟩,⟨⟨⟨Z163,(R u127 Z2847 127),Z163,Z163⟩,⟨Z926,Z3875,Z926,Z926⟩,Z1516,Z2241⟩,⟨⟨Z431,(R u128 (R u127 Z3300 127) 128),Z431,Z431⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2365⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1257 121),Z4036,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1857,(R Z2567 u58 58)⟩,⟨⟨Z755,Z3671,Z755,Z755⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,Z2019,Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z2893 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3910,Z977,Z977⟩,Z1539,Z2263⟩,⟨⟨Z466,Z3333,Z466,Z466⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R u107 Z2409 107)⟩,⟨⟨(R Z632 u69 69),Z3524,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1303,Z4055,Z1303,Z1303⟩,(R Z1900 u69 69),(R u59 Z2611 59)⟩,⟨⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1422,Z4140,Z1422,Z1422⟩,(R u121 Z2098 121),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3792,Z866,Z866⟩,⟨(R Z1477 u125 125),Z4165,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3098,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z3932,Z1002,Z1002⟩,Z1599,Z2324⟩,⟨⟨Z544,Z3412,Z544,Z544⟩,⟨(R u71 Z1156 71),(R Z4004 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,Z2448⟩,⟨⟨(R u70 Z679 70),Z3610,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1371 u123 123),Z4078,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1946 70),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2810,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3832,Z896,Z896⟩,Z1494,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u65 Z405 65),(R u128 (R u127 Z3247 127) 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨Z575,Z3452,Z575,Z575⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1837,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z723 71),Z3645,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1387,Z4097,Z1387,Z1387⟩,(R u71 Z1993 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨Z189,Z2863,Z189,Z189⟩,⟨(R Z949 u115 115),Z3879,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1525,(R u107 Z2251 107)⟩,⟨⟨Z440,(R u128 Z3309 128),Z440,Z440⟩,⟨(R u6 Z1076 6),(R Z3968 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2372⟩,⟨⟨Z610,Z3500,Z610,Z610⟩,⟨Z1263,Z4041,Z1263,Z1263⟩,Z1869,Z2573⟩,⟨⟨Z771,Z3691,Z771,Z771⟩,⟨Z1409,(R Z4117 u115 115),Z1409,Z1409⟩,Z2028,Z2738⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z2900 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3914,Z981,Z981⟩,(R u127 Z1564 127),Z2269⟩,⟨⟨Z472,Z3341,Z472,Z472⟩,⟨(R u7 Z1118 7),Z3986,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R u107 Z2413 107)⟩,⟨⟨(R u6 Z641 6),Z3545,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z4059,Z1312,Z1312⟩,Z1905,(R Z2617 u49 49)⟩,⟨⟨(R u65 Z830 65),Z3759,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,(R u121 (R u107 Z2106 107) 121),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3806,Z873,Z873⟩,Z1481,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1008,Z3936,Z1008,Z1008⟩,(R Z1611 u64 64),(R Z2328 u125 125)⟩,⟨⟨Z551,Z3420,Z551,Z551⟩,⟨Z1167,Z4008,Z1167,Z1167⟩,Z1818,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3616,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,(R u70 Z1951 70),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3861,Z905,Z905⟩,Z1500,Z2223⟩,⟨⟨(R u65 Z412 65),(R u128 (R u127 Z3292 127) 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1045,Z3954,Z1045,Z1045⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z579,Z3470,Z579,Z579⟩,⟨Z1210,Z4027,Z1210,Z1210⟩,Z1846,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3656,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1391,Z4102,Z1391,Z1391⟩,(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2878,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3900,Z954,Z954⟩,Z1530,(R u107 Z2255 107)⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,Z2378⟩,⟨⟨Z618,Z3510,Z618,Z618⟩,⟨Z1286,Z4045,Z1286,Z1286⟩,Z1881,Z2583⟩,⟨⟨Z787,Z3710,Z787,Z787⟩,⟨Z1414,Z4121,Z1414,Z1414⟩,Z2043,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2943 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z3918,Z987,Z987⟩,(R u127 Z1569 127),Z2280⟩,⟨⟨(R u107 Z504 107),Z3372,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1127 7),Z3990,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u127 Z2418 127)⟩,⟨⟨(R u6 Z651 6),Z3564,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1320 u122 122),Z4064,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1918 6),Z2650⟩,⟨⟨(R u65 Z837 65),Z3763,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4149,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2130,Z2765⟩⟩⟩,⟨⟨⟨⟨Z35,Z2800,Z35,Z35⟩,⟨Z880,Z3823,Z880,Z880⟩,Z1485,(R u107 Z2200 107)⟩,⟨⟨Z368,(R (R Z3183 u58 58) u61 61),Z368,Z368⟩,⟨Z1019,Z3942,Z1019,Z1019⟩,(R u128 Z1620 128),Z2332⟩,⟨⟨Z555,Z3433,Z555,Z555⟩,⟨Z1176,Z4012,Z1176,Z1176⟩,Z1825,(R u128 Z2464 128)⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,Z4087,Z1379,Z1379⟩,(R u7 Z1967 7),Z2687⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3866,Z919,Z919⟩,Z1510,Z2237⟩,⟨⟨Z424,(R u128 (R u127 Z3296 127) 128),Z424,Z424⟩,⟨(R Z1056 u69 69),Z3958,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,Z2360⟩,⟨⟨Z590,Z3481,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4032,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1850,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z745,Z3663,Z745,Z745⟩,⟨Z1395,(R Z4107 u115 115),Z1395,Z1395⟩,Z2005,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2884 u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3906,Z973,Z973⟩,Z1534,(R u107 Z2259 107)⟩,⟨⟨Z457,Z3325,Z457,Z457⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2382⟩,⟨⟨(R Z627 u69 69),Z3517,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4050,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1889,(R Z2591 u122 122)⟩,⟨⟨Z792,Z3733,Z792,Z792⟩,⟨Z1418,Z4135,Z1418,Z1418⟩,Z2062,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u59 (R u57 Z3003 57) 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3924,Z993,Z993⟩,(R u127 Z1573 127),(R Z2300 u61 61)⟩,⟨⟨Z512,Z3378,Z512,Z512⟩,⟨(R u71 Z1142 71),Z3994,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1772 u43 43),(R u127 Z2422 127)⟩,⟨⟨(R u70 Z664 70),Z3570,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1350,Z4069,Z1350,Z1350⟩,(R u6 Z1924 6),Z2654⟩,⟨⟨Z849,Z3778,Z849,Z849⟩,⟨Z1455,(R Z4154 u115 115),Z1455,Z1455⟩,(R (R Z2140 u41 41) u58 58),Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
