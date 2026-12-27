import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2477936 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 8560262138234951729288) (lf 62129856929839)) (node (node (lf 139273) (lf 14362312790) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 121510330671253) (lf 545000433077911608)) (node (lf 84122774184073) (lf 1548349) (lf 6241820749) (lf 1187973)) (node (lf 99517145063587) (lf 55531042021443) (lf 66528037642343) (lf 11274616849))) (node (node (node (lf 1122437) (lf 12214681654) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 14832738507) (lf 508967238280806448)) (node (node (lf 46732801155093) (lf 16107044970) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 119311441649815) (lf 68726725247036)) (node (lf 50031738740763) (lf 35738356244535) (lf 14967038111) (lf 1089626)) (node (lf 56628540153895) (lf 8412634141899923931268) (lf 132506789404901) (lf 737297))) (node (node (node (lf 7379382255801213173892) (lf 116561118134336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446953) (lf 14966972615) (lf 958563)) (node (lf 7822230220957885309060) (lf 66524279119897) (lf 48934106505241) (lf 141303889133760)) (node (lf 12819112095) (lf 2398355985748246003744) (lf 59930162274341) (lf 11274616839)) (node (lf 1384489) (lf 127007083520195) (lf 136905372803273) (lf 100065759117336))) (node (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (lf 3557187619) (lf 5839167571) (lf 8389566517)) (node (lf 100615985488019) (lf 106115288703129) (lf 119311441666201) (lf 3277089)) (node (lf 106113677910169) (lf 141300197695665) (lf 4353927054535982596134) (lf 737287)) (node (lf 92919941079177) (lf 3837319124235667931144) (lf 68727060930661) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 12080463924) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 58829979623499) (lf 16175194343)) (node (node (lf 1187977) (lf 16107044954) (lf 1187977) (lf 1187977)) (lf 4353710855362368126998) (lf 120960574849172) (lf 141303956054201)) (node (lf 101715094462601) (lf 68723570860085) (lf 8389369885) (lf 12080021509)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 66527500754985) (lf 12214255633))) (node (node (node (lf 73735) (lf 12885426234) (lf 73735) (lf 73735)) (lf 12819226795) (lf 15906513101) (lf 132507192107217)) (node (node (lf 99516071190675) (lf 16107143280) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136309) (lf 118761685827734) (lf 2105567)) (node (lf 14832345243) (lf 35738356211743) (lf 51683221241888) (lf 15436128358)) (node (lf 100616656707747) (lf 1630279) (lf 136905372803303) (lf 15435874321))) (node (node (node (lf 630801) (lf 126456722931776) (lf 630801) (lf 630801)) (lf 106114751783081) (lf 1712209) (lf 974931)) (node (lf 30238650343447) (lf 66524279021593) (lf 5973385241) (lf 3219847)) (node (lf 14966579351) (lf 292766964886405152) (lf 4280131069392286416932) (lf 12214255623)) (node (lf 57727112241189) (lf 118211393151171) (lf 8855486620552901755048) (lf 116558433779736))) (node (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 5839151123) (lf 8121147495)) (node (lf 6715326495144419672198) (lf 136901614280857) (lf 136903762026649) (lf 3178821)) (node (lf 864779649745617040) (lf 9445602264933595545760) (lf 128108608413863) (lf 15435874311)) (node (lf 128105521160359) (lf 119310502125765) (lf 68726792429645) (lf 11275026472)))) (node (node (node (node (lf 1597587) (lf 12214288438) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 113263389532354) (lf 16175194287)) (node (node (lf 1543675923) (lf 15301689444) (lf 1543675923) (lf 1543675923)) (lf 105015777091735) (lf 4353854988144777773126) (lf 140754200232120)) (node (lf 119309428007061) (lf 68723839311925) (lf 14832730268) (lf 1089594)) (node (lf 6641602578041397330052) (lf 117111747289283) (lf 62129454227497) (lf 12885426193))) (node (node (node (lf 1122439) (lf 737338) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 5436465223) (lf 132507057660081)) (node (lf 117110136283283) (lf 31339772715033) (lf 5973401685) (lf 1958111)) (node (lf 12684861589) (lf 106115691372703) (lf 6913040483) (lf 16643981317)) (node (lf 127005875314855) (lf 56630151028807) (lf 136904835915945) (lf 16107044881))) (node (node (node (lf 1679505) (lf 12885917760) (lf 1679505) (lf 1679505)) (lf 132503030833321) (lf 7583965261) (lf 679987)) (node (lf 47832447049751) (lf 136901614297269) (lf 8120901705) (lf 3244301)) (node (lf 4362346527) (lf 106115691389105) (lf 129757943210180) (lf 12885426183)) (node (lf 31338833158153) (lf 7896134315035445444742) (lf 495455339820105802) (lf 126454038577176))) (node (node (node (lf 1302663) (lf 136353669906516) (lf 1302663) (lf 1302663)) (lf 4279914871868140961812) (lf 4280059004650550607940) (lf 7986798647)) (node (lf 1253401) (lf 136901614182553) (lf 1117012018962530456) (lf 3318163)) (node (lf 1351717) (lf 4765294659) (lf 127558852591782) (lf 16107044871)) (node (lf 128104447385737) (lf 128107668906183) (lf 131957302001868) (lf 131952670539816)))) (node (node (node (node (lf 73733) (lf 117659958689846) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 7315497029) (lf 1974385)) (node (node (lf 46730922074131) (lf 15435907174) (lf 46730922074131) (lf 46730922074131)) (lf 104465954168982) (lf 4353854988144777674774) (lf 68727329366077)) (node (lf 7969822186296669536392) (lf 106115557138589) (lf 6376087583) (lf 13422862408)) (node (lf 30239321546787) (lf 125907840344261) (lf 66528037642313) (lf 14227767313))) (node (node (node (lf 1122313) (lf 16107044922) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 16040730831) (lf 9445818464107209818288)) (node (lf 117110136348821) (lf 35737953542169) (lf 5973401673) (lf 17249018097)) (node (lf 2214846487) (lf 12819292335) (lf 7181459523) (lf 1187847)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 132506789388457) (lf 1015825))) (node (node (node (lf 1417373) (lf 125357748158536) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 132505178595529) (lf 8121131093)) (node (lf 118207768879251) (lf 101717107875993) (lf 119311441764553) (lf 3244303)) (node (lf 4362346521) (lf 141300197728441) (lf 1062977070777794724) (lf 14227767303)) (node (lf 3837174995301750325256) (lf 1646665) (lf 62129722712141) (lf 10201563160))) (node (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 4280059004650550493204) (lf 545000433883349080)) (node (lf 3246879172297385738248) (lf 9150449853405433495704) (lf 6241869909) (lf 3219847)) (node (lf 55528357437477) (lf 111063963566275) (lf 62129454243941) (lf 1015815)) (node (lf 8560118005452542083208) (lf 119310502109321) (lf 1080994217999302828) (lf 12080070708))))) (node (node (node (node (node (lf 1204357) (lf 12080332852) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 8560262142083443769480) (lf 62129856897103)) (node (node (lf 270353) (lf 15301640282) (lf 270353) (lf 270353)) (lf 1499191) (lf 120960776315076) (lf 544999333566283832)) (node (lf 101715094462613) (lf 35738222026805) (lf 8389369941) (lf 10201636888)) (node (lf 125905424130211) (lf 46734412161093) (lf 62129454243913) (lf 11275477032))) (node (node (node (lf 1220741) (lf 131953610063926) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 15906480331) (lf 508967238012370992)) (node (node (lf 46732801187861) (lf 16643981418) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 122609976533143) (lf 563013732344234044)) (node (lf 87421711769747) (lf 35738356244527) (lf 122609909481630) (lf 15301640197)) (node (lf 56628540137507) (lf 8412670170696942895236) (lf 136904835916005) (lf 1187930))) (node (node (node (lf 7379454313395251101828) (lf 117660629778496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91880723694654925561987088) (lf 16040714439) (lf 958547)) (node (lf 1237015) (lf 35737953443865) (lf 66526426882073) (lf 3162371)) (node (lf 14966595743) (lf 292768064666533936) (lf 4280131071041755430980) (lf 11275395112)) (node (lf 26940786663461) (lf 118211393167559) (lf 136905372803241) (lf 10201022488))) (node (node (node (lf 385041) (lf 13422788680) (lf 385041) (lf 385041)) (lf 3557187603) (lf 6107603027) (lf 7852564565)) (node (lf 118208171532435) (lf 136902151184565) (lf 136903762043033) (lf 3178801)) (node (lf 106113677893785) (lf 141300197630113) (lf 4353900032388126785574) (lf 1106010)) (node (lf 128104447402149) (lf 3837319128084159971336) (lf 62129722662957) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 58829979639883) (lf 132507192058063)) (node (node (lf 1319057) (lf 16643981402) (lf 1319057) (lf 1319057)) (lf 4353683833214512447510) (lf 990910679573102740) (lf 136904835801273)) (node (lf 119307817394325) (lf 68723570860077) (lf 68725718556749) (lf 12080685108)) (node (lf 125905692598437) (lf 112713432342723) (lf 57731273269289) (lf 12215001142))) (node (node (node (lf 188423) (lf 13422362682) (lf 188423) (lf 188423)) (lf 16040452267) (lf 14832738501) (lf 132507192107185)) (node (node (lf 117108257235091) (lf 16644014200) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 999917878962077846) (lf 2105535)) (node (lf 10805813397) (lf 34638576148527) (lf 51683221176352) (lf 868357)) (node (lf 127004935774371) (lf 47833655337027) (lf 132506789404873) (lf 15436226662))) (node (node (node (lf 9887797121271134814212) (lf 12885770304) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 5436465225) (lf 974899)) (node (lf 47830836387863) (lf 106115288719541) (lf 66526426865737) (lf 3227907)) (node (lf 14966841503) (lf 106115691421873) (lf 130307766132901) (lf 12214919222)) (node (lf 57727649128487) (lf 127007486173379) (lf 9150634525732254580904) (lf 117657945423896))) (node (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 6107586627) (lf 8121147479)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 136903761928345) (lf 3162439)) (node (lf 1335331) (lf 9445602264933595480224) (lf 131407143297191) (lf 15436144742)) (node (lf 128104447402121) (lf 128106595147973) (lf 68726792429613) (lf 125355600674856)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 13826097355) (lf 16040911055)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 3468384250458863616022) (lf 136904768684216)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 1826911) (lf 12885426181)) (node (lf 8412490009117514285188) (lf 125907840311491) (lf 66527500738633) (lf 12886089792))) (node (node (node (lf 1237127) (lf 15301640250) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 14027448523) (lf 9445818464107210014928)) (node (lf 99516339658901) (lf 66524279136297) (lf 48934106603593) (lf 1958079)) (node (lf 14832345237) (lf 12953575607) (lf 7181475939) (lf 16644087928)) (node (lf 100617059360931) (lf 56630687899719) (lf 128108608430249) (lf 16107315312))) (node (node (node (lf 1286277) (lf 116561655005256) (lf 1286277) (lf 1286277)) (lf 132504104607917) (lf 7583965257) (lf 531488534281470002)) (node (lf 84023517546408279781031942) (lf 106115288719529) (lf 5973286937) (lf 3260685)) (node (lf 35736342732825) (lf 106115691323553) (lf 129757943210148) (lf 12886007872)) (node (lf 3837174995301750325284) (lf 8486430125394151096454) (lf 1941613) (lf 10201415704))) (node (node (node (lf 1433735) (lf 14228095060) (lf 1433735) (lf 1433735)) (lf 4279896855820162596884) (lf 3394597273064513765396) (lf 7986667575)) (node (lf 48930482233367) (lf 7084382990303170461848) (lf 1117012018962432152) (lf 3285391)) (node (lf 29139809902627) (lf 6644359235) (lf 1071984270166769830) (lf 16107233392)) (node (lf 6789194545579406164104) (lf 128106595147913) (lf 131957302001836) (lf 136350717116456)))) (node (node (node (node (lf 172037) (lf 12214550582) (lf 172037) (lf 172037)) (lf 1433647) (lf 7315628109) (lf 508967238281003088)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 101167352037526) (lf 4353854987594686316566) (lf 68727262249052)) (node (lf 7969822190145161576584) (lf 105565801250972) (lf 6376054863) (lf 14228168788)) (node (lf 56627600613411) (lf 125908377215173) (lf 66528037642281) (lf 14228267092))) (node (node (node (lf 40134926082057) (lf 16643981370) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 13893198023) (lf 9445818464106941382832)) (node (lf 6641530511650192507012) (lf 66524816023605) (lf 8120901719) (lf 17249018049)) (node (lf 4228112407) (lf 12819292319) (lf 7181459491) (lf 1187975)) (node (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 136904835899593) (lf 1187964))) (node (node (node (lf 1679517) (lf 126457259802696) (lf 1679517) (lf 1679517)) (lf 8855301943827497320592) (lf 132505178579145) (lf 8121131061)) (node (lf 100615985504407) (lf 136901614297257) (lf 136903762043093) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 106115557105825) (lf 1892455) (lf 14228185172)) (node (lf 3837174995301750308872) (lf 57729796874311) (lf 68726792478821) (lf 98967321215016))) (node (node (node (lf 1695919) (lf 14362165334) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 121510599237829) (lf 545000433883349048)) (node (lf 3246879176145877778440) (lf 9150449853405299277976) (lf 8389369947) (lf 1089543)) (node (lf 55528894308389) (lf 1613893) (lf 66527500755045) (lf 1106044)) (node (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 1957999) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 11678351531) (lf 8560262142083443753096) (lf 61030076833871)) (node (node (lf 401425) (lf 15435874394) (lf 401425) (lf 401425)) (lf 2287648496959042666518) (lf 120960776315028) (lf 141303956185305)) (node (lf 119307280507029) (lf 68723839311931) (lf 6241820701) (lf 11274616837)) (node (lf 99517413499043) (lf 55531042054213) (lf 62129454243881) (lf 12080021521))) (node (node (node (lf 1351813) (lf 136351656640566) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 14027432133) (lf 508966138500743216)) (node (node (lf 83418980840616371454885892) (lf 1015914) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339772813353) (lf 122060287959238) (lf 563013732344234044)) (node (lf 10604478619) (lf 35738356244511) (lf 51683221241936) (lf 15301910628)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 128108608659657) (lf 15301640209))) (node (node (node (lf 237585) (lf 12885639232) (lf 237585) (lf 237585)) (lf 91882494649641645491191824) (lf 16040845519) (lf 958515)) (node (lf 30238247673875) (lf 66524816023593) (lf 5973385289) (lf 3187075)) (node (lf 14966579355) (lf 292768064666533920) (lf 4280131071041755430948) (lf 12080021511)) (node (lf 31338833174565) (lf 127007486189767) (lf 132506789159081) (lf 105563317338136))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 3959873587) (lf 6107619411) (lf 7852564533)) (node (lf 118209782145171) (lf 101716973658265) (lf 136903762026697) (lf 3211569)) (node (lf 725166411895472272) (lf 7121298999747529801888) (lf 4353927054535982366758) (lf 15301640199)) (node (lf 101716705222823) (lf 3837319128084159954952) (lf 68727060930637) (lf 116559507521576)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 58829979607107) (lf 132507192058031)) (node (node (lf 1450129) (lf 1015898) (lf 1450129) (lf 1450129)) (lf 4353710854812276670486) (lf 1761367) (lf 140754200363224)) (node (lf 101715094446217) (lf 68723570860061) (lf 14832795852) (lf 12214902838)) (node (lf 125906229469349) (lf 117111478853827) (lf 66528037642341) (lf 475153))) (node (node (node (lf 319495) (lf 14227767354) (lf 319495) (lf 319495)) (lf 12819226791) (lf 15906480325) (lf 132507192074417)) (node (lf 99516339626131) (lf 35737953558553) (lf 122060220711062) (lf 17248936159)) (node (lf 12684894365) (lf 34638576148511) (lf 51682952740896) (lf 1089642)) (node (lf 100617059377319) (lf 56629748359235) (lf 132506789404841) (lf 868369))) (node (node (node (lf 1286289) (lf 131954281152576) (lf 1286289) (lf 1286289)) (lf 132504104607919) (lf 7583965263) (lf 811091)) (node (lf 47832447000599) (lf 101717107974313) (lf 48933972287513) (lf 3178765)) (node (lf 1318945) (lf 106115691421857) (lf 128108474179749) (lf 475143)) (node (lf 57728185999399) (lf 127008023044291) (lf 9150666052579047833768) (lf 10201284632))) (node (node (node (lf 1433745) (lf 14227947604) (lf 1433745) (lf 1433745)) (lf 2213861519564692815892) (lf 6107586579) (lf 8121147447)) (node (lf 7896026205551489900678) (lf 136902151184553) (lf 1117012018962530504) (lf 3211591)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 130857454854342) (lf 868359)) (node (lf 101716168319113) (lf 119311039013063) (lf 132507057823949) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 13691871426) (lf 16040911023)) (node (node (lf 84672462880915) (lf 136354743648356) (lf 84672462880915) (lf 84672462880915)) (lf 105015642742935) (lf 4353854988144777773078) (lf 1153058409375531192)) (node (lf 7969714099905612644488) (lf 68723570810925) (lf 6376087639) (lf 12885991488)) (node (lf 8412526040113556504708) (lf 125908377182403) (lf 66527500738601) (lf 13422362641))) (node (node (node (lf 1368199) (lf 15435874362) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 14027448519) (lf 9445818464107210014896)) (node (lf 117108525703317) (lf 66524279136281) (lf 66526426882133) (lf 1827007)) (node (lf 14832607389) (lf 12953575599) (lf 7181492323) (lf 1015813)) (node (lf 127005338427555) (lf 56630687948871) (lf 136905372803301) (lf 16643981329))) (node (node (node (lf 1417349) (lf 117661166649416) (lf 1417349) (lf 1417349)) (lf 132504104607913) (lf 114912858317001) (lf 8389599349)) (node (lf 87421443301523) (lf 106115288719513) (lf 8120901657) (lf 3162383)) (node (lf 2214830105) (lf 141300197744817) (lf 127558718357668) (lf 13422362631)) (node (lf 3837138962656239321096) (lf 8486466157489772093574) (lf 62129722712165) (lf 131951596797976))) (node (node (node (lf 1695879) (lf 14362034262) (lf 1695879) (lf 1695879)) (lf 4279914871868140847124) (lf 4280059004650550607892) (lf 2039929)) (node (lf 3246771085906328846344) (lf 9150449853405433594024) (lf 1117012018828214424) (lf 3252619)) (node (lf 55528088969251) (lf 13356277955) (lf 130857387475110) (lf 16643981319)) (node (lf 8560118009301034123428) (lf 119311039013061) (lf 131957301805228) (lf 11275305000)))) (node (node (node (node (lf 303109) (lf 125356540198966) (lf 303109) (lf 303109)) (lf 7449485359) (lf 14027432139) (lf 508967238281003056)) (node (node (lf 29139004497941) (lf 136354877866086) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552431766) (lf 122610110881991) (lf 68727262249020)) (node (lf 7969822190145161560200) (lf 103915929829532) (lf 6376054815) (lf 14362386518)) (node (lf 30239724216359) (lf 125908377247941) (lf 62129453998121) (lf 14362001425))) (node (node (node (lf 110512261243017) (lf 1015866) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672361) (lf 14966972619) (lf 9445818463007429755056)) (node (lf 7822122132367603810436) (lf 31339638497305) (lf 5973401625) (lf 17248952513)) (node (lf 6375596055) (lf 864796144030826654) (lf 1876069) (lf 10200743943)) (node (lf 8486285992611741450374) (lf 113812943986883) (lf 136904835899561) (lf 92369177608216))) (node (node (node (lf 1679533) (lf 13422641224) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 941365585509941392) (lf 8389566565)) (node (lf 118208171548823) (lf 136901614297241) (lf 119311441764505) (lf 3227925)) (node (lf 88521357631641) (lf 141300197728433) (lf 61029808365639) (lf 14362001415)) (node (lf 97318121824421) (lf 3837319128084159971396) (lf 68726792478797) (lf 100066832859176))) (node (node (node (lf 927837191354318982) (lf 131955757547606) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167217803412) (lf 121510599237781) (lf 545000433883217976)) (node (lf 3246879176145877762056) (lf 279256166205636650) (lf 6241869853) (lf 1187845)) (node (lf 55528894341157) (lf 46734143692867) (lf 57731273498697) (lf 10200743953)) (node (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 62129856929895) (lf 109963242962996))))) (node (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 1663051) (lf 61030076833839)) (node (node (lf 663569) (lf 868442) (lf 663569) (lf 663569)) (lf 4353710855362368127014) (lf 118761551593620) (lf 141303956185273)) (node (lf 119307817394327) (lf 33539064504365) (lf 8389369933) (lf 11275378728)) (node (lf 125906229436579) (lf 55531042086981) (lf 66527500755017) (lf 12080783412))) (node (node (node (lf 1613957) (lf 12214829110) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 14832771277) (lf 141303419363565)) (node (node (lf 86321931657363) (lf 136355548954736) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813337) (lf 122060287959190) (lf 2105583)) (node (lf 10805813403) (lf 35738356211759) (lf 423388948413939744) (lf 15435874309)) (node (lf 96218610196643) (lf 8412670172896167501956) (lf 128108608659625) (lf 15302008932))) (node (node (node (lf 368657) (lf 125357211287616) (lf 368657) (lf 368657)) (lf 106114751783085) (lf 8781650092566125297862) (lf 974947)) (node (lf 47830433718291) (lf 66524816023577) (lf 8120901717) (lf 3195139)) (node (lf 12819095703) (lf 292768064398032928) (lf 4280113054993776934948) (lf 12080701492)) (node (lf 22542605918217) (lf 127008023060679) (lf 136904835670185) (lf 109961363914776))) (node (node (node (lf 385055) (lf 14227816532) (lf 385055) (lf 385055)) (lf 3691405347) (lf 5839151171) (lf 7852433461)) (node (lf 118209782210711) (lf 136901614280873) (lf 119311307448473) (lf 3309873)) (node (lf 864779649745649808) (lf 9445602264933595545776) (lf 4353927053985891008550) (lf 15301927012)) (node (lf 128104984289447) (lf 114912455614661) (lf 68727060930605) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 12080611380) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 113813212455107) (lf 16175194319)) (node (node (lf 1712273) (lf 126459138850916) (lf 1712273) (lf 1712273)) (lf 105015777091751) (lf 52232641372183) (lf 140754200363192)) (node (lf 119307280490633) (lf 35738221977645) (lf 14832795804) (lf 475141)) (node (lf 125906229502117) (lf 125907571876035) (lf 62129454227529) (lf 1187898))) (node (node (node (lf 581639) (lf 14362001466) (lf 581639) (lf 581639)) (lf 16040452263) (lf 15906611405) (lf 141303419347153)) (node (lf 117108525670547) (lf 66524816023607) (lf 1777753) (lf 17248805055)) (node (lf 14832378013) (lf 106115691372719) (lf 50583441113120) (lf 16107217008)) (node (lf 127005338443943) (lf 47834058006599) (lf 136904835915977) (lf 1187946))) (node (node (node (lf 1417361) (lf 136352327729216) (lf 1417361) (lf 1417361)) (lf 106114751766697) (lf 62127843418185) (lf 811059)) (node (lf 47832446984211) (lf 101717107974297) (lf 66526426865689) (lf 3195149)) (node (lf 2214846489) (lf 141300197744829) (lf 130307497435301) (lf 1105978)) (node (lf 26940786647049) (lf 127008023109831) (lf 9150666052578913616040) (lf 125354526933016))) (node (node (node (lf 1695889) (lf 131955623329876) (lf 1695889) (lf 1695889)) (lf 4279914871868140961828) (lf 1744981) (lf 7986798679)) (node (lf 7896026205551422750854) (lf 136902151184537) (lf 977398781112287384) (lf 3227975)) (node (lf 93469629776035) (lf 9445602263833815416992) (lf 130857454854310) (lf 1106026)) (node (lf 128105521160357) (lf 114912455614601) (lf 132507057823917) (lf 11275157544)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 6241755205) (lf 1080995317645164718)) (node (node (lf 1220629) (lf 15301836900) (lf 1220629) (lf 1220629)) (lf 104465954168998) (lf 4353827965996922093590) (lf 1153058409375531192)) (node (lf 7969822190145161576596) (lf 106115557138605) (lf 6376087631) (lf 13422362629)) (node (lf 1368103) (lf 117111747322053) (lf 57731139051561) (lf 13422960712))) (node (node (node (lf 1630343) (lf 868410) (lf 1630343) (lf 1630343)) (lf 62125695688745) (lf 14966989007) (lf 8892402629997261095088)) (node (lf 117110136316053) (lf 35737953542185) (lf 48934106603545) (lf 140753462083774)) (node (lf 8117414157133615939732) (lf 12953575583) (lf 6913024035) (lf 1089660)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 132506789388489) (lf 16644186232))) (node (node (node (lf 1679493) (lf 13422510152) (lf 1679493) (lf 1679493)) (lf 7084346957107568115856) (lf 132505178595533) (lf 8121131109)) (node (lf 100615582834835) (lf 136902151184567) (lf 66526426767385) (lf 3211535)) (node (lf 4362346525) (lf 141300197744801) (lf 129757741613220) (lf 13422878792)) (node (lf 3837174991453258285064) (lf 8486466157489704943750) (lf 68727060930667) (lf 136349643374616))) (node (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 4280040988602572242964) (lf 66528306077753)) (node (lf 3246879176145877778452) (lf 9150449853405433594008) (lf 1810525) (lf 3187075)) (node (lf 29140078370853) (lf 13624713411) (lf 1908841) (lf 16644104312)) (node (lf 8560081976655523119240) (lf 128107132035269) (lf 130307430383788) (lf 100067638165556)))) (node (node (node (node (lf 565253) (lf 126456051843126) (lf 565253) (lf 565253)) (lf 7449468967) (lf 13758980293) (lf 4169459615997977296944)) (node (node (lf 46731190542357) (lf 15436054630) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 122610110881943) (lf 68727262117948)) (node (lf 50031738724379) (lf 1564735) (lf 14967038159) (lf 737285)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 66527500509225) (lf 14362484822))) (node (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446957) (lf 16040714443) (lf 974965)) (node (lf 7822230220957683957892) (lf 66524279119913) (lf 66526426882121) (lf 141303956250817)) (node (lf 10805829783) (lf 1581121) (lf 64328745918501) (lf 10201653272)) (node (lf 8486322024707295297670) (lf 118210990497987) (lf 128108474212521) (lf 98966247473176))) (node (node (node (lf 918828892453732484) (lf 131954818023496) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959857203) (lf 1080978823360118928) (lf 8389566549)) (node (lf 118209782161559) (lf 106115288703145) (lf 136903762043081) (lf 3227927)) (node (lf 106113677910173) (lf 141300197728417) (lf 4353927054535982596166) (lf 14362402902)) (node (lf 101716168335525) (lf 3246987285079943315464) (lf 68726792478765) (lf 11274764328))) (node (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 119311307415701) (lf 4464643554372395663416)) (node (lf 88520954929301) (lf 279256166205636634) (lf 68725718605909) (lf 1089553)) (node (lf 95119098552483) (lf 55530236715075) (lf 57731273498665) (lf 10201735192)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 62129856929871) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2477936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c0bd803b05861e1c52580fc94b328943db853d14861e7c271877f02b2137c3cb8171095e29643c58a5f0f0605ec01d82c30f0e03f41688a4a94bf023404482db03f929663388a58948b28943db81710a7a15dc52287b314861e7c26f87970afa296651f87aa948b15dc04680890b22163c3c1879703fa137c16d8a450f3d295e32b8a478cd22962512c4af144a1e4c32b8171148e295c3d58a598af619e252bc65714ae19fc15082af058a29643c54a578cae023404485770b2a295c3c14a478a7a19a43d58a5d0d0215dc2c68a4694bb19b43c586690f560a841628a598f06023404481b103e5294e165836e944b05c4512879f14b21e0c0bd859514a61e1c336878b1306037c3bf8a5b85921a0252cc08d01122964334866d0f561e2c0d882d303e5296632b808d011219e42bb8a5783fa2956150867c944b195c04680890cd6294c3c186790aee28940fe4a538cae165433c437f86fe0eac1f04a5188ce1b0a527c0b704f929360d085629497025c13e4a17811e02342e985d5142d29263d58a47947e1eca522c6730f15290e33787ab0b5228fa37cc4df09b61e5c1c2879a82a7054c04e80f68d8f1be436346cf8d9e01a2520c3a9092d28fe047808d00a2013c30485f70c6d28f6066828a9477114c30d4a3984ba0a2251bc15106520d1a51ac2e703f92856046808b05760aa450a879294670c0c1a24a318cd219fa517c1970ac128b62318a2b89f211c2366c6cd009528a6299808f011a174c2ea87b30c7a18242bb855f0f55289e180869e944b0a844a74a2383f606c43c54a2188c2287e0508474943b16cc16487829437164c50646c5858e19f2361c6c50d8528661d98490942b28543c54a178c7a1eca50ac33306d9284e188869e942302841384a0f8bae1a6a506c3850a851b5e06f86d69417176c2a14a0982da0a4c13e4a0785a628160d881fa940710a42128550940318340da856e93ff0b4c14b49c5879e27124fec013079a15b42b8860d037527b64f689fd0fc6164442c49fd8b3a163c3f549fb8c1a18ea4fcc6090f5527de0278051011e17dc31e49ed93da224a4fac577004a009c38c859713e7155439249f1857a27be01d80fc93db217c2cb87f093d727ac42d85970fd927ae2be857f0fc527a625383ed0959279e19a86110d6d279630784590c75278e1e2856c93c318242b649df8b3e2776162868093b7137425449d98b5615ba4c2c4bf1309275e25f894e93ab0c841a249d38cb60aec4a749d1834e07e24e7c1a90535273633489cb8b0e19e24e4c5770cf1271e1e184aa938b182c2b649c38ba615424e0c65b0cf526fe2578680937b19b433d49bb8a2a14a24dcc3a90ae926de2cf8680936b065c14349b38e56176c39149b18b2a19ea4d7c59b0cf526b6174868e9357065c14d49a989c61a4a4d3c2e90d2526961748690934706342dc855293430b044ab499f85be25424cec5810d01266e16f825506c926662cc8680932f0ad4336867c932b0ad423c499388a614b2485c661121526461508690931f0dd41e9498d85a21a4a4c5c5ed00bd26262c4867a930f0e6c2a849858cd619e24c1c3331275260628a896c92ff14c42af497d876625ee298856292f306c42b749778482076a4bac4430c7525ce1e3856c92e306c4499496f845a01f24b6c4fb0a5125ae2d4868c92d30ea42af496785a21a424b2c2e30d21258e171894092c31954469495f86020d124aec5c10d19256e132828692b3171c49744798cda254a239c4730c8611e24abc65b0cf92556207837892a7195433e495184aa0db24a7c66b0cf925361ce805e92970b4414c4949860a1a7a4a3c391090525162d882ed0d1d250e26d86929283136c348491183620a6a00fc01f0036244249fc2e30d1d24f626f868c92770b2c14c49398d7a0db249bc2ed126b09540fd4933859a0a6a498c45307c9007600e801b04e524be1738692925b0ea41f0492b831a09e2494c4fb0d3d249e16b868e84eb199c139426d84da191413a49258c1215ca491c2d70d2124861e3890e923f0e6c202491d8b461a3248dc4e50d1924661d48490922f0b8c35f868e922b0f1c2b846ef8dea1bba489c6590cfd24462318476921f1364254490d85a20a6a485c25f061209ba484c663070a151a483c5310a8924161ce847f04fe0c64481c31700bd2406231865291ff136c25348fd8aaa154c21685ef00bd23ee2aa8553085a0e7a118c443046123e630a844300f923de32c867891eb06ac2d88570846308c403e48e18cc22382479c1a3034a236e46d800091e3033414448ef83420a1a476c0cd09291b5e27084a88d9f1b5c02586c98d921b3a475c5fd0ac11b0e361800091d3000402586c30dee1b32473c4af0cf123962c0867891c71784470c3110d39237e1e384a491bb19bc2af48db80d21b1c37c86d691b30abc33d48d784ca194a341c2d902351a06341863f0d01235606f84a891a71604334867a91a306c42b848cf8cae163433d48cd8162121a465c18104f9232605b8486918f0e6c462c18d0aa9230e40385811015230615d8812917f204c16287dc917b21ac2c0886e917712ec2688854917322dc40982bb0fed22de15482af0ff522d64598895113a15e445348b39166223c2c08892916715ec2c6889a916312ec43b48af915e131c25d8864915f21c4258887e915b19e432b865910d1) (ReplayFast.packedGroup 6 0x2cf635f8964967716d43494b3989b2237a59bc08f011a174c31e85a10f5e176c3d34b35895e11e2568cad108f12cce2bd85870f4e1e5c26c8b0e96631dfc597c0df0f152cb60c681f2965717f42af4aa98cd22aa254dc25f06062a6a594c5e114192c9e2fd861a964b0bac1b24b2389a21a02590c57b0cae19ea58fca3b0f2d2c761208348954312e45504b1b95d61e1a58cc5db0f5d2c3e2bb8587161d2c5e1a78278962b168c2b74b1389ae1a02588c5bb123d2c3e48f8796961b119428a84bb0921247e0478089123d2c2e25c83b308a60f72584c599099623da583c5b50c792c160c68b038b4e1552580c66314e91b6636c806895ff0ecc24b4afd8b42154257dc3330d6d2be6232849495ef195c2a24a238592288c3c14af588ca145424a4af380d61cec05b80b101d12bc61fe879695df0c4433086a495db131c33e4aeb8116022417484e9159d2ba6061849895cf11944764ae58d760234045833315c70b5c1b64ae18f06281c3d54adf855e11e256ec3090d452b6e32a8ad98986253a56bc17b03ad2b562f0869a820701ac39d8103012603a2569c08f011215dc2ca840507361e9a568c08b01120a8415482b50f0e1dfc26e8acf816e0472566c3111597198434f4ac985ba046a563c051009a1442562c5b10f052b0e2fe85350abd2b0622984d10a492afe12e826e957b134c2974abb8116022415082af058e1e2c3bf80df09ba046a55cc0df13b51b1626a86c4956f19940bd8906956b138c4d24ab3898e23da558c5a90c752abe0478089155b0f1c2d784df08052aae26f86929553196426388e4954f13245424aa5814209ca551c4c51543114c2924a9f899a0e142394a9d84ba194a54dc663153305ec1374a9784820d0a54ac5310ca52a4e04580891523037c16a811a951f1964267867e951b037c08d4a8b8cb2133c3624a198cde2862544c46114e92a1e1bd8470950b05642944a838cde118450c4a818116022415082c714ff046c3bf4a7d82f609ca476c67311d929ee12081d8944312dc3338a2094f3090430e4a75870a11c2537c5db0a89292623084709487023404482db1409073e25781cf09ca1e6c5388a298a061eea0e7c1cf0f2d07462998a28839f1ebc0e18533039e07443d98a298baa151250bc0cd0f1507460e8853d1486070c3d7808f011a1ae434785a90f560ecc48385d30c7217ec51441d183861ebc29986890d16285c2a241cf8a7a15dc2c7857d14910306257809701821dfc537879b0cc6074427184eb039e1e7a0e8c7b70f5e070c060877f14de1e6c29981d10f3e13843cb8593121107463db80c10efe29bc24684ed01821dfc537879b08c2198c04b81110a7a12bc047808d01121cec027870114ea15dc2ca857b03a21e0c3d581fb02da0654054801507820ffc1bd847694eb19ac29e88ac94df12bc27484dd09ce1edc3cf87970cae19ac2c9867894d7140c34d40c1838614f4047808d00a2013c026870101e20d043dd85f714d61edc537857714ea18f43d9858f0b221e5c3c184e5018229de173868e94eb29cc281879b09ca1e5c2c786b90f6529ce32e869a94e3118423a4a6f8f5e14cc0e187bb0cba1512535c7bb0cba29aa511c08d01120a8415a8a2294d71ebc299853d0a8a29662bb858d0af62922522c58d0d0128962308652943706dc2b8499382b2264a37cc4f908e90d063d785db0f75074604680890aee16540fe87828393195c50d41c78aee15120e1c7af144a1edc52281c3038e07220e7c3410f2d0726299817114b21e0c0bd87870f2612bc0e4809703a21e7c0e7877f09d213ac3cd87970cc60d06230838508ed073e3c987830392025c0e8879f02e212bc1618a6b0186033413c878b06020a6418f8159058603f40e7834083a312bc26f84e30f2e1dfc0ac803b058603f20e4c17104f9071e0e18793148a28943db84af05421a2c0e8878705ce0b4417487830f161dfc3c7832104ca0a2414380cd032e07240e381a10f3e1eac26f86f90f2e0f84536c3a90ae129ae2578a6982b203da0e8c68b054205c4046808902f61e0c16d81f70f16065c12e828706421e3a0e1ca250f6e070c17682e30f0605ec3c341c3948a28943db81710f5e14cc52c8783038615dc2c881d10d1d070e51287b70386297e35d868e83a31afc3d941c38f5e05c42998a250f6e291452c87830f1e14f4046808b00a2013c342836d063e1eec2fb85db14be16a42d787b30f2e0ccc3c5826503a20a1c0e18a6083a312bc0e882b10efe13a43cd838512612996132828894bf28943db86850f0629143d78533011e02343d58a5f0f6618e42fd8561066606843c54a5f8f56176c3c185330bfa15840e1861c94b3023404481f303fa065c2bb85c30b621ecc47587aa948b28943db81710f5e02340458089148a29643c98a5f0f0e05ec3c182ed03fa1a142d8836d0f5619c4199878a94bf18fc29982e314be1e7c37c8a0b0f75297e046808b0ce61e2c19986bb06d929665228a250f6e05c43d7853314b21ecc2ea8a6514be1e0c0bd824114c61e1c3cb84df09d61e7c3bf81590ce60b0c1a4878b0602299e168827894bf18fc52f878b0ce61e7c37c854294cb1754532879714c61e0c2d887ab0bfa28ea532c4df0b5e1e7c33787aa94c70904530c4530c49296651287b702e214f42578a430f3e137c27187970efe056452c85c30d16)) (q (ReplayFast.packedGroup 6 0x1e9a505cb7d141531462998542987330e445085db1125313e2698c4d88a6312e01d83e298930094011827c988f05240754c45988a134426a87c6988b1f5c269886098870e5c1fe4c41871a0ff2612cc2d184930fe2c8859b1129010e0448042987b09940cc828a987730ec3ee82ad0f7930ee16182ab0f8130e62eb85e1112130de26a87ce985f309c61785e109f6220a61ac7cd019a206a619c4870266120a618c0e5053130be613869d061213ec4014c2d897613543e54c2b89761d2a614c4fb0db52e960078ba4984f2d0434d85e11009309643f84bd0fad308e40084bb1019308601b80350ae9275615082e905a21f54411815913a9307e3df82dd0fed30760bd890a974f15e43f64ba5816223be13e827b0426064a3bdc4e50eef16bc349477384be0adc54c476f86420aac1a1476b89ca1d9e2dd86928ec719c43ad475f82b20b0c1a4475b84ca0c8415588ee8eaf12f447647538cc62e923a7c4b31505005639780148e971c743af47478e361d6a3a1c7150ea51cfe386874a8e6f1cdc3ab473b8e661d3a396c72d0e8d1c8638c87428e031c2c39f46f58e061cea379c7290de91bc639286f28dbf1c1c37846dd8e221b7a36dc7210db9088638086da80630084018407d84422e9a021c021008500fe010803e80830084020400d801a01f2005c00b00f90026004807c802b1dcc00a475f8ebe00523adc75b00291d4e3a980148e971d2c00a47578ef600523a7c77700291d1e3b780148e871d5c00a473f8e8e005239dc73f00291bd63b580148de71d9c00a46f18e86005236fc74f00291b763b180148db71cec00a407380e60052038c071002900de01b8014806b00d400a40318062005203ac075002900ce019801480d31bc403446cb8de61b2a000c6f500011b4e37a86de8da31bd436e40698db601a2025c6d100951b2e369804a80031b2c0004c1b8b0215dc2c487f1031a161c42f8c1987361552482c0271209262e337898a977317845394ba58afa2e924fec00d13f923ce01688f283df00dc0f74a8f85822a3a471c65d11c52ebe3398bb882a70ae40a949f7811a27da34ac2f10d292ade16a8bae942b15fc55b49e78d7a279a4e9c2a1142923e625d89d2848b00dc47c415b810a0912052c08302b5006e00d80a481a700ac06943b7805e0eda1ddc02f07750ee601783b8982b16ec5554ba7811a3052521c08f174d263e01b898e88bf16c452143d7806e0f5a1e8c03707a10f5601b83d487a700dc1e943a3804e0e8a021c03100851176047845c883f023c22f40bb804602ea05ec023017902fe01180be84b3023412c4257811a095a0b4c08b02d100fe018803e808300c4020416581160592118c037046103a601980e881d700cc07540ed806603b20ddc035037503be01980ee873f009c1cf425b811a096a0b3c08b02cd06fe01a81be837b00d40de43a5804e0e921d0c02707410e9e01383a6832b00940ca4193804a064a0c8c0250321104620f8410982f130c4764c158412096a609c15905720d12608c03d0235303e469886a981b163433c4c0b879e15d25e8c2ed17a130260b1836e980f111421b863a980b18d421c863c9807196c4694c0191da1f225ffc1e107fd2ff601e811c94db065c5364bfb832e2f7a5fcc2ed179d2fde26a89a097eb198434e4bf38732156236ac6d500d12fc60a6852e87130f8c1f2837107112fbe232849097db175c34e4beb89f6219a5f4c635085218ea5efc25d0ce603345ef4be78b7a1a4a372c53110d11b1e36380008d9313ec50742438486012c36486e497cb175443646958b8e13ac34a4be3807a044a5f0c3a90ad92f7e153828a97bb13ec34d4bdb82e209ba29bc3010d39068e33881a30a6e15825ecc5c709be1a525ebc5c70d252f561bd854697a70efc252498b9316157a5e8c5c30d1d2f3e2de868e979b171c5554bcb8b8e1a525e4c46510cd262e32684968def0e642a8448f891e0a2a2f9c5ef131517c62f8805d0be51bae37b86ea978f06c414b4bc58b2229e25e1c8110ce620ba5e0c66b0cda20625dfc1b7053d2ef6321863f17712eee0a3814b11fd2ee606684c1092d07be1e88435088618da0f6c1ef03da10125dbc359069e0a5a5dac4530bfa160c5d9c5d70c352c863348b20976309f413c813101792ebe19880db05312eb63388bab8a6a194a5d4c837060a212a47dc8fb004e15525d3c42908b92e962988a0c974714d42b04ba184ca2e7e1908286973b170c53b4b9b82e2075a5ccc66308e12e5e1328b958ce223ba4b7c03512dd2e4e33886529723092c308863a971f008c0138486971b13142318a749717137c4ae4b89814203f25c3c25f04ba20425c2c6670cca21a25c1c53512012e0626d848496ff11943294b7d8a6214cc44c4b7b8ce6235a5bcc17b0a891b5637b86d496ef097c329441186ee10425bac88b09ca215a5b9c3b316e314545b14b6f8046009c2444b6d8c121eca5b5c4b511ed2da632b867896cf097c1374b658186125a5b1c66f09212d860d08564968f15e45a34b5f8d721a325aec2410c492bc6047808907520ecc5784b5b8af2150a5acc55108c212c45434b1189ca2c425abc65f15a92d563318a0c96a712f45424b51860a1a825a7c65f0d352d362ce8a6296972a1c2a84b4982b20d125a3c38507b92d1635d86909687176c34d4b4186122b2a59fc6bf12d5) (q (ReplayFast.packedGroup 6 0x34862d8869280030e040004a1186221984508451b8a3634826fbc0a104e937d62818b569be71afc2e086969be3170c6eb4def804e00942bb85549bdb12bc4a94deb89b62e3a670c66719c137861548d129bbb1c3400380050006377439d8003000a001c39b8c5d1bc21c6a6eec7110006001c0028ddd0e021cdc6148b4093e715dc01380250b1a27ca6f4c2a91bcf19b433f4d8d8b2236326f2c0a11b09377601180251bb937863368de11a25378e33882b3135d378615082a91bbf31243854ddd85c609f2678c32519e1376e27084a69bb314545504b6f835a0cbc14e4115800e001400184f70a062dbc3a340f3829a030c0118021095e03cc08a87029baf00840128dd09bab196c4d84dd3898e1cea6e8c25503f9373e27b869e9b9b15b46e5c5710c1a06ea6e4c0151b8f09046ac4dc580aa00840128dc383f207f4111825a84eb05ec13a4dc1834219c42b04dbf85e21a426dec07907a5347601180211a392a661888a989b7709043b74db9896e23b26dbc11d023204fc0b34db588ca28626d9c1590a5d36c62be853111bb0ecc46e4daf876631326d6c5e1002936ae32f850312911a9618886a49b53140c34f4da78962369623088ec9b470ab4478c67311e1368632a82c9129d367e1748d9d816e09ea6cdc05b00b217da6ccc66f092d36563378d949b2f0ecc5d74d958766364e2c585629b230dd41eb4499897a146c24c4d8f831a154a6c5c65d06220adc0bd8d8a9b1b19946b34d8b8a8a193c1374d8985a20b3c6124d8785a20a5a6c2c667061209c2233c6bb19050eae23383ab092d360e0d882db03f1348e35f8d22929b121424381351299240e63689029b0300f420048eb8a6a23aa6bfc00b001a00ca673c2bf19cd35f62548441131d35ee26689f09af3030c6794afd873a2bf26bbc08701020f943ca4d7586f635426b9c093017535c62c687ea9adf0b043de4d6d814203e26b5c20f04b135a61f583750741359e0bd81d09acb175430d4ad7805200b456b87649ac7021c04286229ac3076c0bd87a48bcf0afc15b884e8777134c1dd45e58bce357c36685070bca1a6a6afc509061a1a7a2f3c30b0bce1a726aec1d903ae081c0ad4d5b8b46154a6acc2c302b20d1a6abcc7d0cf51dde2d2898686af1ddc1ab86ea9aab118c2384d538736353a6a8c0970911353e26c84829a9b13742424d4b89d61d9a6a4c2bd1421351e1cd848698df021c6374d4589b6350e2d18692994b32742ce8d389593046408d812b02cd237e2d78972876f1bb41db477781be138c08d46cb89d61dda1dcc0df09c62b221b9c3730771176626f88de88a30c0c652413988a633aa052c5290a4a04e405284510d95113e22785d90c3526e60cb89b89a8306e42ba4d3f83660a5a1ddc03b07c60eec1f24d3d805e00a464687549a7716944b94d3987520f8a69bc087010614ba1d7c44b075e0f8a69ac305169134ce3c38009001a002c3804beb8a062faa698c12f023934be68a88671a5b13ec5a04d2b80161b7a694c00b0e75349e06180fa9a4b17844834d238b6a249a690c44b0a59347e26d84e90f9515661cd85589a3b037c08c4d1b8976253a5b3c39b09050c1e5b3830702e623a268cc3950905345e21a8632847b179c11e861c9a2b140c5a04d13898e254a688c1590f7d343e1c283e09a1b16ac4b94d0b993a0f3447d4d0989922682683c39f0aad304e1818c129a0b13ac6534d0389c6324a680c4e1078e12a267fc1b7079e33ba0edc081010a076a67ec87b19061f4a67dc4df19110c1e183817716cd33e62758c8899ef137c2024cf58c3a186c11b8c6e99e7118424a4cf1860605441a24cef801a002401a4ced80760762675c03b07c933a62d0855299cf05ec5b34ce5878e1b5a671c0c301ed338627c846319b9320e2718c8299bf114c269852499bb132450f43bb86e20eea66dc0df1241336663d867a99af136c3464cd58f521da43674cd38b3e2162668c03b199f056407d4ccd857e19ea665c4dd1993037c2534cc78aaa154410a8190998b280c22e4cc385aa1bae06f82988dd31bac3744cc184821d7a65fc83f05ae205265ec5a30b6a328c229889a997718cc65cc4490a4932de5518854996b0dec0b88554996706ec658c01302da23ea657c461092132b625884b910a532ae27c8aa2995314d45bd4ca78b761a32652c241056e0d0a651c5a30b76216a650c2ef0d2d327e22183d09233246464ec5a30ad9326e1ca8378993310d422e4c978b521a3a64ac4e919270b743484c9181860a62647c4e91905323622983e299171394644c5af0d19321e04380830a59321643b851511051e8e3d1800d0012002c36d4c8385de1a42370c2d705311b2e36586e08a0314041c384709903200c28a880098ff219c28a886498fb31f416282bb0fb531f63f082bf0ff531ee63d82b3057e1fda63dc7db05521f7263cc2bf0cf91dce181877298ef13ec4454c758a3e14840064c73886e11042014c7186420c141a14c6f88a211343674c6d81720c6413d4499819a1262635cc6b0fba0b243e04c6b856a0acc3de4c699042176c40e4c6789a21f8a632c5f300be0e742ab422b845608bc0b74c63836a15d2630c5ab0ad9317e5e08678887b110421e837898bb015c029851116dd316e01b8033095131663ea87d1176a1f1a076c14901d9315e26088ec98ab13ec4434c538182) (ReplayFast.packedGroup 6 0x1fe238cc879172e20ba11fc23f0d9d000e00189028e23000c6bf470b80062532383c00319fd1c0e0018cee8dff000c6324073800601ca038c00300e100ce001803280eb000c03a4035800600d2327c00318b500de00180368be7000c6104505800617ca23bc00317610e1e00188fc80bf000c02f430f88ca2dca13ac20f04b509b62cd858d0dbe0634378426182560daa079c2a91379009e16f8b2c804b0b4c14e4023819a03da010c6110379005e21b845c800f028413a40058b861a5a001c017000e001400180211ba6008400b80f3000e001400184c909621c0c3a582dd0045008600b8007000a000c3a384af171d005e013872501e6001c00280030042009400b870305ba0b64130401781e6009401080270e4a001c0028003002e1c2c16882cd04c1005e0018007000a005c3a3830f0e6e09b43948387004e1c943328021000e001400184770e761a044a785930c9e1d2a23bc0270e4a001c00280031bbe1b7c6c589f509ca2e3a1c3c0270e4a001c00280030bb61cb21c0c5ad12f10c3e0018007000a009c39280f3004a00841874017804e1c94012802101e6001c0028003002e0c3e3a182d705a6098639d86df03a7165434040178142009c392802103a60084050830f04c2009c3928665002e11da13ac59704e90986013872502f619943288272802f008405080270e4a0c3c0bd8665070e0e0413980270e4a199437f80170ca2098423a85050d990c3e01387250cca1c1c0038005000603cc01282db0e7609b439481b10042009c392868113e615dc2c685930e961cbc39083c7124909b601280270e4a03cc003800500061c4416d871883a70c3c0be826c82f308ec0bc81d28e2b19943b94711800e001400186df0e221c7438a8733004e1c9433288e88e671ccc38548e9804e1dcc39247338006001c0028025004e1c9407982d10e311c760138725004a03cc003800500060b5c38cca570e751bee073829e8c9f1c8426c8b8e84eb05ec13a864f12111b76326847084c704fc1b642618df6005c13182610d85045606189aa80a715dc3404025800e000c0028c490e021cdc0038005000604545a086dc8043001c0028003054200843a380250e763124380805305761c52029c007000a000c0108747004a1cec013872500a6295c37940538542001c002800300421d1c012873b18921c0415f87071bae03ca012c2a1000e00140018c490e02009437a82bd05721c1c3a18df1002a37ac38e80050006001c5c784e50e32014c39b405588ca2dc2029c1151bde2a82012c4e9171d008e07984e31a3900860028003000e0a846ee873318921c046178715056e0ae438387031bbe1bcc01088e91c1a171c390402181e6014c01180210676009414a81670225009602a8021004a07cc0fc85c31691383607982990186037c38e84611c0b0ecc6cc4c2f854237743998c4901e6009c3928663000e001400183330532030c70280df0e3a37bc679866f0e52297c2d48711002a30bc39b4e0581e60a84199829705321aec0028003000e312438080530dea0af438388e903ce0db46ffc13f02c923a6150868f0d7223a26f7c007000a000c28a86da9bbf03cc01080251b0716c46c14ddd8542009c39280f300aa00840128a570e52377c6f78707036207cc0fc82250aee16b412d8ddd11ed37be6ef80f3000e001400182c506661d0a6efc0f3004e1c9452b87290542001c0028003178e0a6436f8595059223dc381866b01be1d2a6eec0f30cd21ca46ebc333178d371623084969693089412d4b0386121a724f9c4b5129d1c3611681bc80af13346b640278e1a1ccc013802500ae1cbc2da855480af186401380250aae015402b85f491d31aec6e2470d93e61ca401280270aaa169438c8007000a000c38686df1bde23a459149f3800e0014001870d0dbe23a46f78669004e008c003800500061a0433d84af0cb2121c3a348e985420afc6ef470d800e0014001870d0de623a433487010cb62c0c3a18b491bae00544f986789baf03cc16985b91bad2d2607982d3000e001400184af1bba34745a44ddd800e00140018c2a96931bd42678e049607009c0128b030b721552581c0050006001c47487010cb61c3437982bb11a60052474c0f30046009438dc2cd04f91c360138025160503ce0038003000a1c34392871b0e7603cc2578e0d1bde1a02386c007000a000c38d873b0cae1c3433680f3095e383433e437d86fa23a238dcddd0e2a1c340038005000637fc0038003000a1c6c3858023004a09f417486f504fe0c047068ddd16921c52079c70d01e619b433887330e52383c3978e118d7225aa707c0f30e1a19b43998003000e001438d870b0046009413e82e70dbe0ba437a827f06023774660871481e7000c00280070e1a03cc13286dc81e7377438a870d000e00140018dff01e6383638d870b054231226fdc65f09fe1a7a079c71b0e16377438a8023000e0014001802501e61ccc13e827f05d20c045a486f481e71c3414482870e361c2c6ee87150046009413f8301068a0d0c0798dfb0d01382e23184ff08e926d612e82a3136938261208e0788a6188a702cb8f0e8d380e26e848698bb16b42b7471b9bba1c5400380050006317439b871b1c03140c5664dff86421b726fec4ff159937ee1198197004200942bb81cb03ee1c1a519c2a3064228ca6fcc13f01dd)))) (q (q (ReplayFast.packedGroup 6 0x359459385af0ade14f40db82d1018223ba6b2c1250f36040c3cb8aaf0f3e1184264845f164f1e2c72e80cd1cc528fe06687388a8b023c04480510ada25cc1e084f1074a10120e4c1250f36028408187970a7a1ebc0e787b7058207243c185b3147e39620e7c79b0cc614f4047808900a22abc2d7879f039e392c20241c9824a1e6c33181030f2e16542a2412582061e5c563806d00d601bc0e487b70cae1ebc5938a1d036e06c43c18595024a34cc2a2c17b0a66023c0468d670a8a1ecc2e986090b5618da092c53d00d601345b68221174a02c4149812501292db61c68c52964f07243db878b1cb6040c3cb8e5d09aa388a562c94f0f3d1ce612e828a8393040c3cb85af09ca1eec32e808f011210141bd85490f661ebc29981c90f06164470741c982061e5c2d784e50d1a1aec3c987bb0ef615243d9806d00d601bc17388e31a65040e062853d158e0f6439c81c90f66114c56287b716da1e4c6b287830b62117c6f387bb0f5e14cc594879b0206397c593856c9cbf01bc1e8837518a7120c6298488965319745944de78baa1eba6b2c2c3007629ea5b6c341158a1edc47e878315ca1e2c72d86bb011a022c3c787bb0cba397c3c382e30a6f14dc1b74ac58e722b1429e867507b207245b685cf1aca1e2c6ebc3331c5535963dd84d31cb611e25b6c73914462c4a0e4c7390a921edc0e486bd158b1e4c558c2c71625191e189869c839315243db860909a6023c046863b0b5a1e0c164808d011e182431c85d30a921edc32b87390c8e15142a181c906f62ac43cd46478a921edc32b86470cfd2ac656381c309051ce62c9858f0f6e1bf63d985498d722ac2062c1970a921e5c06285770b1e2db42b740c59bae1e2c72d85490f2e134c0cb8d650ade2b142d487b70cae379a03fc73900fe1bf406480c511b52b163d985490f2e114c0cb8d650aea0ea42b78dd70f16396c26983e31cae00ec56287b69acb15243cb85fb0c121ecc3d784531ac9375e2a487971bae1edc572845f0f261e0c2cb8e650bf6182470487b29ccb15243cb8dd70f6e117c3c1803b0b2e134c0cb85750ade0ea42d48e4e9cbf30743dd4e55866627fa6ebcdd70a921e5c2c98b129baf0a8416482c70f06375c3c94549832e15243c58a1d9caa1edc50e89d90f66397c72ac9d90f662b9422f85af0f261e0c2b782410b2217ec3d785d50c3915262a48e5b032e27643d980cd1caa1e7c3cd8aaf099229143db45499cb61522731c3a9078e125c3cf4a41955e16bc3cf8571097a290272dc2ad05620ad43c9878311fa1eda2a4ce5d032e15243cd84c91cc2396c3db4e618f362abc2d7879f0ae211845204e5d8ce619b43cf8aaf0f6d15264ec87b30a9205c472e8e5f9cae1eda72ec9d90f66023c046808909ca16bc20281f706f61e0c3dd87af0b2219742f08c508a9327643d9808f0112396c3db84e50b5e10141bd87bb0f5e19742f085489cb7276472cc7b31caf135452241d18b1a195c0e849d98c12276272ac0c3019a24843cf4e5385c23672728c37b19d5393e64687b29c9b004405d4e4b88060dd41d24e498b5215b26bac0fd1aea0f8266dc4c709aa13443cd877f19b61e5a723c09701f9391629885609c871edc32b8a818cf619e425784bb1501390627d8b429c7f05b40c94e3d858a26c258dc6630cca2c6c3cd49b18cae26c2579c1fd03f605b40ca4a2f945e05ba081cac7011a0224036804f00a22dc426d8b810742004c1ba84a902062bcc34981950b6206fc0f94a1d943a288a71dc09704e202dc3c34e398caa19e271ac6611c6938de2eb8a789c6b0c4412e827093170ecc4c5450b811a0224036806b00de19e44a985770b0e164c2cf82a10f561e9c3c18a0703fa1e2c0c682a91a650e0e32f850b070611c2719c08b0112013408e811b012602fa11fc239047d38c632f8a489c5f0c043514ab1811e02343048ab09c5b168c3474e2b85a62f1a570c08d011215dc2c0859b15c138a60c3827e9c4f16744bbc03b058625da4e1c37b13853896182869c9663169c46845498a661522540c2af15020b1c598879e9c47195c33e4e2184fa024c23b4e1f94ae1eda70ec0a9022507a614f81e90531386e6a783d69c33023c044839b07fd2cae1d48b2a9397272c3cb4e17961e19e270ac3850f2d009e046808b011201b4150811301ae1e2c0df82b3055e0aa43c18793004e1e1a473c8e70905384e6d0877e981b19546064b4f8bae2d3a535c65f14d5383e2f08542941719745054a0d8cc6163c5064e0d8b0628ea6f8c503141d37be046808903620b640fd4deb81160224036806b00de046c17288e11a65247e2d2891e94ff022c0448a7e9bbf047408d809301dd377647b879a94ff0a841648a7e9ba702dc2424d91835607da6bfc4031b22101268ec2cb04f533fe12a863499df170c632c2db0d1d316e2ea85d098930a6c3868298985f004405e4bb184fa09e40988bb0984309f413c85530aaa04c42168bb1842e017a5cfc5b1125d2e3e17382e9007d2dce2608a18941b17545064b7189b6120a596c42f026a017a4fac5ad035e15ba4a6c6bf129a0da40af805e929b1afc492c25306cd240e1e0857091fb1aec4a248e98f16002c004800d0e7d1dce12a863c8e67214441e8b9f104d1cbe3bf800b001a002437a472984ba19cc3328a948e4b17f4404471d8fb6201c3fb87fb0ec6) (q (ReplayFast.packedGroup 6 0x1edc47e836e944701fc511822101821e9c2d38ac706e228d43db41738c1205cc2cc87b286e30dc43548cd6946b01fc0818a3503621e2c3cb84d115a128d651182210f2e03043d385a7011a022403781fb0ade15c4150860907a21ecc5638a350f6e29062688998946b0dc43568cd6944703043d385a7011a02240c18d90943b063451a491f8cc22c0a37ec18d05be09e22a4c0c10f4e01bc563854909120e5411083d111e9152606087a7009a1524274847f160a02ea2a4c0c10f4e169c0268d43125e0bc405d43719702024c47f423789d2071e17886928387195434d410380fe03043d385a700da01ac0378b11123e0e6c70c83c70f6e139c582879f0efe34cc3358bf680ff03043d3878300fe15dc08187ab03861edc2cf879715a638641e384af09ce384c3cf41c38f0601fc08187ab01821e9c58887970b3a1bf2081c0c10f4e16242c587b716221e5a03fc07f0f6e1954081417381821e9c02780510bf618242fa87b30eee2c7a03fc78301821e9c036804f00a201fc0b987ab0b46070c1d48571038e06ec0b685530a9217d20e3c0c10f4e2c443cb854915ca1ecc531879283871e0c03f81730f561bf43c180c10f4e2c443cb81c3189e1dfa0b9c4db0f3e03043d38b110f2e070c3bf84d300760ecc72780c10f4e2c443cb84db0f3e0ecc337808f011a16d40b987930d7e348c31d878b0bf62d820b9c0c10f4e2c443cb81c30efe2b1c16181590766134c01d8d7480ff03043d3878300fe350c3d5817316761eca0b9c0c10f4e2c443cb81c30efe134c01d8ac708a633ac1f1837b15e22dc43cf407f8f06070c3bf80c10f4e2c443cb806d00d601bc15081c70b6a168c3d987ab14c61e4c17182d71a661e2c33881a104ba114c269803b03b2075c1458ceb07c608dc0b98371076201fa0e3c0c10f4e2c443cb878316be1ecc22981c70d4b1aec34641c381821e9c036806b00de2bac2748d3303861ecc2da834106df23843c943418d7e32820e1c0c10f4e2c443cb845316ba1e4c092c6bb191d0306037806d00d603043bf812503862bac6998a1d0d761e4c3dd834111c1070e09287bb06de0d04060877f0f36070c17486930d4a1e0c2e385b10f2e1d4c3d546a58386049450e86bb0f261ae43d982410f760dbc060877f05d21a4c2bb834114c22f143cb85af0f5617f43d741c3824a28743dd879b0a061aec3c98341038601b4035806f0d4a34ca50ec06f00da01ac50e8d330f76049456381c301821dfc1b78a23192a323c348878b090a1e4c150825d062238ea511c7bb024a0dbc037806d00d628746998341038603043bf879b1c66140c17786a50f250dbe09281c301821dfc25784e909c613ac1b7879a943b1eec09281c301821dfc57589a50f3612bc27184eb06df140c3cf8a890f2d072625d8af4824b01bc036806b024a34cc1b787bb0bc2070c581878e824b04941b786190d8207243db81c301821dfc4de867901821dfc336866b0f161e7c29bc0df13050dbe3d981250d7a1e4c0e187b703922a041b781250d7a1e4c0e487b70cda19a4335878b0f561e7c66d85ad14390dbe09286bd0f2607243db80c10efe0dbc33686690cd61e2c3d5879f1bde336c50e436f824a1af43c98e4303931edc29e8a58824b1edc0e485770b1a04920e4c7b7038603043bf808d01161eec58c836f03920b8429b41c981821dfc4de8793039228764ee8782937b12bc2638ac71ba61e6a0e4c0c10efe0b940e489bd055e1e2c0e180c10efe19e452b866b0f561e7c4e9c1b101be0a6a4dec0c10efe1a040e4c4d103921e5a1b7c7bb163201b4035806f1a66274c1b787930386362c3c180c10efe1a0454088f9095e19b43cf8b2f1bd50dbe037806d00d634cc4e981c301821dfc1b782d513790dbe046808b009e013418e836e942f06a414b49bd937a1e2a4fbc00f017d117e1908a64839f0b9427380b717f90726172808b095e131c5fe80b70f35071e5ae8792838703043bf865716361eda092c1cf0f65030606087ab0a6204943d987bb0cba070c50b87bb0cba2c640e381ce8387070c56387bb0f5e176c32e81c9024a1ecc06087ab0a6214f4047808900de27dc3cb8b6d143a073c2bb845f0a8528763dd865d024a1ecc06087ab142f1ae43db84d5148d27de3dd87af0bb614f432e81c901821eac298857d0a860dec62945458a2a2dca22fc37b1c360ff20e4c79b0cc604943d980c10f5614c43dd81c90d722c640e785770b8238542a141cf8a7a27da0e4c79b0992030470f87aa824b1eec2f0865d020701b4035806f17ba1e8a062c00f02490306081879701821edc06285b30b561e0c3d982c91cad04960b68476818b03043db812502061e5c078853d144615143048e58818303046b280c508be396c3c540c182061e5c09280c1039e025c3cd8aaf0f3e11840e487870a7a192c6f38d670ad6287450b8a409acf16bc047808900da01442b883ff074a004c6b381ba9bcf03040e4878702061e5c2d782e70d4e1a3a062c1030f2e2abc3cf80c51aca117c3c58e5d147935960818797024a073c04b81c90f0e14f46b28a1d036e359e16888ee9acb03040818797155e1e7c2d781250f36132429e808f011201b4028878b1cba0334730856b03760ffc593c01307490306092879b02061e5c557879f08c216bc0e48787099214f4047808900a215b41e083a5080a) (ReplayFast.packedGroup 6 0x1bc036806b00a634cc1b8879701821e9c01385bb0b7e16dc2d287b718fa1ecc60187aa804f1eec01385d304421e6c281806f00da01ac0298d33159a013a028c2dd1a95013e3dd804f0f6e01fc06087a706e21e5c150805080ff01bc036806b00a634cc06087a706e21e5c02787b716221e6c33385bb0f2601fc16b82ef0f161dfc12e87bb004e174c2a98171154901fe027807f0f6d014660a879f0b7626f2027c3710f2e03043d3804f0f0616fc028879b0f1e0882028c04f0f061e4c3dd80270ba6131c06087a706e21e5c2df806f00da01ac0298d33011e0234044805105420aa40fd878b03621eac55487b30d7a18f2028c95308f219a43c580510f55013e08187bb004e174c110879b098e014c0e080c10f4e013c2a9819102da01bc036806b00a634cc15f865b18f2253c334879f13f21eaa110c3710f2e03044c387a6820701bc036806b00a634cc15f865b06e21e5c06087a70b6e16943d987ab0cd226ba045c39b0911014e02981030f6e28a43c1808b058a1e4a045c1030f6e014c514878305921dfc150878701821e9c511879f0cd629640458187149e2a043cd8d7914fd022e04581030f6e014c514878305661e2c15083710f2e03043d3806d04420e3c52e85a5146929fe1b887970aee040c3db805314521e0c511879f0cd60b243bf878714fe139c6ee408b82061edc0298a290f060b243bf82b30f160a84045808901ae3872540c0c10f4e1e3c2a94a2980a60a841b8879701821e9c0468089031a16fc0fe4a2382061edc02983710f2e0acc164878b0efe1384549410380a60a8403fc0c10f4e0dc43cb85bb0205014e06087a706e21e5c03f879300a616ec17181038f7630544de879e80a71e1c3db8053020505ce1658a2282071edc06087a706e21e5c3c7855102e6040a4fcc371122a1e5a0b9c07f0f2605cc3dd407f80fe1eea3b3c19712b501fe3b3878b00fe1edc336878712a526f601385d306e21e5c06087a70aa227e4081c39b0f3501fe06087a706e21e5c58885bb0f3601fc3cf89f90f7501fe3b3878b02061e0c03f87ba8f0f0dc43cb80c10f4e26f43db8b110f3612c4264879f0efe0ba460a476786e21e5c06087a70f0e12bc4de87b705a21d9a4dec4d5137a1dfa3c3c0c10f4e0dc43cb87870f6e28a41cd87bb004e174c029855094531eec01385d30f361e1c3db80c10f4e0dc43cb8a2900a6363c3c18d130d0219a42cd87ab0f66182469d4a298f361e1c3db865915891e1e06087a706e21e5c58882d10f3630546a5879f0efe05643c349f981821e9c013865f0a06174c5ac47af801e061c23b478794b228a4294411581f604540eb450b8cc20c441518abe86e30dc43db87870f1e1ae43d7437193f22a043cf850b0f2613441b84a818cd61eec32a850b0f262a044fcc7870f1e023c04685770b0e27e431b47af81821e9c047808d160d142e06087a70a16023c04686bb0f761ebc01385d30bae2c1c3d94a65834214d46ca450b8f76009c2858a650f65142e3dd80270f6e195426886bd166e1eac334850a951313ec2924a658bae1eba52ec0c10f4e1e3c2a84a5980da01ac03785150f451e1e3d987af0f0e175c3dd4a558cb631e2523c4b90d0128d60de8a2386660a5a50ec0df059e0a6a4e5c00f017527263338aa4927311dc710800f18911e3e2e98787804e1eea1b8c68101821e9c55d82bb058a1e6c3c3878311ee063452e436f8b6a245a0b9c4c7011a022c34084790f160b2c570833312721eca03fc0c10f4e1e3c190804d1a6a1ecc3bf85b509c62d7a028c0c10f4e023404485a7140d009e0138a6b0f3501361828dba804f009c3db8ac7009a01fc5c0879f00a21eac037806d00d6040c69986610cde01b4035806f0f461e3c1b787ae809b03043d380270f6e01fc0b9806f00da01ac0818d330cc216f456380510f56013405d83710f3e1e8c3c787af0cde0dbe232825f175505ce06087a7022316f411b410381821e9c2de808d01122872013c0510f5601b4035806f0cd20dbc699802717ee1dfa013c17300a201fc06087a70222060c11080ab004e040c06087a702e601fc08881830442014405580270f5619a404580891bda0472088c06f00da01ac1b78d3302e601443d5807f01821e9c0468089139202ac110811103fa07cc2df81a90f2e1e2c26882a908f10446334865501821e9c1508111161e19ea4e4c07f13920a84081c2d90f16040c59a8484939301443d586690caa01fc046808b011204740fe84af13910dbe03f80c10f4e06341b788e7816e1526172827c86df03043d380510f5619a432a877f09aa385c3bf84d501821e9c03f818d00a21eac334865506de11fc52a827c86df1dfc26a80c10f4e01fc0c680510f5619a432a89c90aa905ce02887ab0cd2195406087a7072a05cc5998ac711cd05ce06087a7072a19d403f8103090612240b9818d016e15542df84f282e703043d3839502061224241879f0976004402887ab0cd2195402680bb09ce272a081c4f70385014603f80c10f4e01b4035806f020601440088395160a34cc330817306de2b1c3db806f00da01ac06087a7160a34cc2d3855502e2120c24484f3012e37bc3c5825d055209ca1b7c04d158e120c24484dd017505ce5638b710a910146081879700fe03043d385a700da01ac027806f00a2288c1e8856d0c1217d46c78d3302e6))) (q (ReplayFast.packedGroup 6 0x396442a8aeb1b360f1453f4e598aee164c2cf88770fce395e1668c5a9bd716cc2b94d9b9c9e35042ba8d91052606c44774a458cd600e43e582c70cea173e612868083c310d41e8412784ae07ba01cc66b0cea0b3c09381e10072036c06f8e4f1bce1c445228075036e15bc14b85750aee0ccc1e2843510aa37ac72c8e5b1cae21946ce827d0426060435582570636173c6cd86389cb7061c13e4e598cd602dc4328e5789961a02522c03901b6049c16781e11bce1c4406f83cb148a025c05b866b10ca19d4324863f11022fac4578474948b078401c80db1c9e15d40d88a449c9f184c30a8a7e948b0784009803901be036c09382cf0ada15d40dc8711148a09f413d88ef1c6615344aa4a458aee19ac3f380131086395c1628a448073078409382cf13060a6c14c8911037206dc19d803500a60f2c309856d1c9600e47278e579b3a09f447782130a9a0c6c09a84889c9f19d47274a458cea22bc34040398cd602dc0f082cf053606e409381b7006a0a6419d80530796392c4c1884312221f9c1628613007212bc72b8c611b2221f452288769caf19d4276403983c20b3c488829b032e06e414c833b024e06dc01a80530796392c3358983108600e4059816702352ec60c78bb10aad00e633587e7058a184c1e5856d0aee00e40218c6114f621f2725cc7509590786334866b10f20b3c375833b067201fc28f83331092037c50e8127199212b425784e10792216c01a81a913be1fb2093c2cf001e035c054898305360a6419d8e4b1892025409381e104f9393e4778d91008613b408c4e4b859e035c14d82990676014c0d88983015202540938e4b078a010a725c0a901ae02544c182cf05360a6419d80530c2606c40078127008615b42d288ee824f044c09381669c87088c12c49138b3e244a71dc0b304f538ce18c831700bd388e4d689a509d6172270fc6bf1715387623287569c370b7416d803e9c33136c2524e178b8e139416d86929c2b19a4336881e9c270b345d84e0f9c1e1f1415787c09c1f0b1c15a88129c171f4c163884a9bef14543ab4def89ca37b62e08b5e957f13e455f4deb8ade0a846f3829705361aac19980eb110221ec4218deb10fe32542d4886517d62d3c43e4deb85420aec16288010fce06040b78279041608126f3c3391bcb06e414b4de1830615526eec18104f1327e2b78c9f0ae137562e98a3a9b430b2c6364d93836e06a42e64d918b4a01b26c2c4090d9d35e63f382c5108535d632e86611009359e150827d18f535966b287eb0b12223a6b2c57b0b2a1fb24a6c8970b2a1fd2013c02712992cb60138b2c971f009c5c74bb1804e2ec2610c02718411c4601387108e17009c3854707804e1c1a37fc0270dfd002e013800a8013009c004400d804e003263ac02718e914160138504920b009c4824245804e09121c3c027070d00fe013803e8083009c0204231804e08c202fc02700bd262633489889a9316ac3058d2b878a15ca694c027009e0024006800b006e15ca692c60913b215b41e28052951b0b645464d0b84fa06040194ce7825a367266ec65b0576234a001c0b7000529be2998a6e99b7084c0ca4cd585b21baa650c21504fd321e013800d1a5131e60138c790a42147c0044c79804e148428f800b18ea1cea62dc027031a363c2aa842d1761000e0138d9d04fa000c629c213189f04d418d4c03824602525d5c4a5095a13840744b6f804e00346954a0d804e0a6c2b88a0d0add2db6163868091cb19a44724b61894e2d6e04980e888970ec422583e296b315dc2cf859b0b12218c454889f0c1225ca5a1c22f03752cee25c8a18966f009c1cd8b670aa21554619842f042a017a59ac1a11b25001617686bf000924562d989149667039414f422b830608aa597c07700f60f44594c01101d52c7e2eb8808963716842b74b198b4a15ba588c3c3094927ce2e289f2961f0ad43fb48d98cda2362583c337066a34ca57ec0e300e127fe0d689fe95e306ac0fc4aeb837215ba572c44100a52b86281837095a71d3c3fe4ad1941e2022563c7f904ca1fda562cbdd10052afe25885150a492aee419817b0fbd2abe41c85e110652a963fd87f70f7e1fe4549c2ad15030c8469a4a7f804e00243884a698a622d6a392c80b0e4a201a52ec433083a107a52cc1ad052d293e05082b914d105a60b38169025600f408c4a3591da1f62514c02700160034004873694470f5c508c401080610941d24a0d828e08c24fcc4f90be527d601e81fc93e700f40fd49e3845e013a4dec8130efe1f02027c027009d25be013852118ea002c00488e9006a00cc14f494f97d61a6a3ddc5e114291e2e15e8df68e87168c3c5450f8af21d0a286c50d00b6143a052cc8701491ede2c78a3a8f67197470747ab8b1e2ca23d3c66b12a51e7e12f8d848f371354542479784be37923c9c65719cd1e3e15f8dd48f1734ec68547278e4e33523c3c53318b51e0e3368de08eff0ae4508451b8972146a079c65b01e51d0e32e8d248e0717b457e44998ce61262379c4c31b4117ce3338cdc875f12e41d744798cce35221b8c65d168508862998a0c820718344fa40c18cbe382a047c65913e502361698b6e8113100421a840480ff009c0058009001a1bca037c02700160024006874280db278c035c0270012003400585f280a7009c4b7404f80161c0a013c04f067e) (q (ReplayFast.packedGroup 6 0x26fe28f804e84df19b401c8e150b4209bc15082bb058a1fdc62d87dc84df09bc01c8e15178219b43048d3b16462052137c0391782385433686090b4215b41e689c50ade34ec40a859f0fba040c0d588e90e7e148407184a7137e09bc3fb49bf8b422c140c688fb070e11fc601426f8cda00e470a8609178216844e2810311d2204441383050ada0f342b781ab0e7e038c325863f04de09c40b8809718060e1a335c4fb159919a62d28b36807319ac01c8669100220bc44083091d4221d2334c669137e01ac52d8c4d86720cec35988b30e220a5474e4a5b8d6e3a2c14f8e6d148901ae290851f0d6a1ac4631806a937f19a433a86ab0d4e296c4df81b91a82379c575829f078e0a842bb80df1cb92d663ec8c4d1151296e72a86a90d56039c2538299095e0a8452d8b590fe9296e31f80391caa19a435586a901ce129c2578299054212b41e38a5b1ade20c441b84fb159a283c4148e63107135be31f80391caa19a435586a901ce129c2578299054212b41e38a5b1d0e15a433a864b06122d0448f85d31ade30e45ed85529adf398c17d8ccb17d5296e3ed89b70ff926fe01c8e550cd21a9c35487110f3612b4252856d01be12bc2bb89bf0fb6296c3df49bf9caa26fc15f8d6e937f15dc4df4c6383720a7c74084a318c53aa626c8b369d4f2b344244ea58c7e3a8e1888928962313645884e559caa19a6334889f0072201c41a8309110a3a8631f89289d3f0ce419d800c8177121c61980ba98eb31d40d6829c9d2b0b6474a4e558cd63a840d88e5510863a7c750866b110206c462e887d0c7e0c445f6887a9d4306c433a8e871d421c4462e83390c2a2efc7158575094639ba750c1b11d393a7e01c866b100224543fe81b11d0e317440585991d3a1c4419c8de719aa0a8458987be9d3b3a1c74083390d661e6c2ba4e9b8666335274cc24903e5392e00683c91c953a5e2eb88e09a57184c69549158362245274ac33b1d27036c14e4c5d8c123172748c5d7123d3a3e05088290f3e2142746c3cd006d3a2e0738e4e9d033a1c14f8b331c9e3a040194e89899e132c3e34e8786761bea742c59f16453a0e2d385709b370f3c198832f1b353a061e685749cff06c416985ad1cfb28347154e7b830623ea73ccc9b0a9a388273ac59f1ce939de2ea8bc49ceb135c52d4e7381ca12b2738c33100a60b2c1978a7f0535366e005879a8b9f182c3068a7e81ef18ec319821104ad00e601c866901ee0cec2e780e70a42260c14c82cd1b361f1442487e1094e12b425783c7107e167c52d4d9b81ee0cec2e780e7053e260c6cd833b0a4201dc03c86751ce2185c7374e718a420cec33a8e6d1cdf1b0435b4e6d8a42039c2b584ac9b3703dc19d85cf01ce0a64166863f1b361fd43ef895f0fd1399628286369b3703dc2e780e70a42366c25784a69b3703dc19d85cf01ce0a6415080390cd2366c41a87c30c123434732882a9ccf0c044944d9b807218fc6cd87d912be1f326cdc66901ee173c6cd833b01ce0a6415088850c12343442b8e658b3e2c4a6cdc5cf01ee18fc4af833b01ce0a641508b5996b21a022e7c66b110203dc19d866b0cd221e460580391b36210c49d81490b9e398e30486bd0d6d173e33587cb0fce0b2433a887d0b36173a6e4c15912d9366e335863f105e257c43a4c0b859a2f1a3cdc3cd079e002401b4711836e002c3098c0a81ef1c4418f80f7130600e4334879b0fa2212441a82c71cc91e6e388831f01ee260c01c866b0f361f2c42182c71b351d2e006800900161d2a6cdc82f1a6a22023cdc0f713061c4419c831f00721e6c4998d9b116608c430986091c9600240378b6f001637243974d9b8d6a1c42459c4ad079e01aa3cdc0530a3e2912388c0f7053e260c01c86690cd618fc38880d30a2606e4027851f0f96210c43a888109f61e6a388c0f705320b34150829f130600e433586750e2206e402786130d6e1b0452287e71166173a522c1b90e0e12b2459c5770b3e271403688548e2319a431f80d39092227c442895f1069024604880d281ef19a46cd80f700721f4452280e511660b1c16488490fda296444f87110a3e398c44d863f1cd9111e2078447084a0de2731c6bd1cc61ada459c0f71b36291407280390cd2399c42482cb052e22cc35e8e630d6e147c53f822306ce0db472fc31902c922ce6cd86690072399c42482cb0fa2135444d8e5f0d0222cc2cd892b0fd939b644c86c91109397e3348d9b113e0c043348d9b113618fc72f4e6b88fe09f2733cd9b1ccd39a62cd87ec9ccf19a441a863f110a227c4afc305125103de3348d9b00721f44061831f06660a444248159058e13544af827b012e03da4afc849058e257a732cd35113d398e308860f0e21398627f8a0e9cbf2fb444c4bd394fe03940d98bd30065096e0fd81f9041a096a52cc2cd14b1366e52280391c9e366c2b78575079e0f1c53f8de7054215dc33a8e5d988a1a02720cbeb0d3d366e7278a4501ca00e431f8293052a06e40d881b70e221c1c019851f0ada1adc25284af1b36390272cc477017a01640c94e418aee396452d87cf0fb21f3472087d29cb31fac3f787f51c821fa26cdc51f094a15b433a8d3b0b421b0427a8c6d19360e542078bb100bd09661068258948b00e40758093001e19ac33488790f9619d46cd8a4510860ccc71587e70592173a6cdce4f0aee) (ReplayFast.packedGroup 6 0x3f5601b803309553f4e454865d11253f464288fd10fb12e165c287ff0cc620127e8c4b913253e0e1b5868706c93c367868f8310e13c1e78388969f9f176c50a4fcd8566205a7e5c4d110a528f640b8a3d0f913dae7b5883294df05ec53748bf917e0abc15987e09f9310dc22286389edb184435e8f6c999b00e46664fc7836a002a7b7cf6f0fe93e9e7d3886e963b22844258b1d0fdd3f1642385db10953f0e22985fd17653f06281886c9f7f00e42638c0c956700e45594fbd902e197c4134fbb9f0a31227dcc4d319d53ede71982789f6b212c41088990ec61fba23cc30908f13ece4198abb106a143c41c475b8fe221343ad88229f631fac423876310393ebe5a088069f5b2124190881e9f5711842588b989f531c544074cad995a215426288649f4f140c4544f4d8d3e3d343fc8acd10513e3e7a68f8f0ff13e964a4884e9f47036c53f4fa18d3e1a6c5d485d7107225244264f9f809e29fc14e4f9d88820f4a58fcb1f10153e6e41e850310590096019803500493e6616682789f2f21e447687d09f2b21ec47687d29f271f243f28cc110813e464248b1d0fd93e3e188882892af00e44ab42f585ea044a38cc82f1032210c19087189f1b205450c881e9f1721ac4328b3b10a5098609882609df33be479688aa9f13213419088229f033e0440b4efd9dfa1faa7c3c26510493e1604980329f07195c4344f81864221027bfc2a905821f027bec17f03e53dee0bf816e9ef320e45a0880a9eef18540d785749eeb062413c4f738952024c3274f719102227c50c8862958f2e1c56341b385320a5c01981b314fd37e63eb84c910e12e9608e8ba51bf204627b7c17b101d3db612686389e9322ac3fa882705663d227b5c321108d3da67a3869f06e22ea27b3c2e304f508a6114822504313d9640e82a910093d8e41085d710453d862fe8a789ebf1aec4b24f5d90762d044064f5b85662622793cf5b1e4e1a6a7adcb4115a32b4440540bd84fe09e416780bc9eb304cc09a827e9eaf20bc06687c29eab38cc75e4f5384ca2eb27a8c2cf04f93d3e557869a9e9b0c2418287fa9e9714c43d94f49913e22ac4c487f49e8f20cc4a488469e8b38cc13d4f43907a3d064138851113e1d8c3fa4f3f8976220279ecedf112a19744554a0b912a228c50588aa9e773bec34d4f39903a0ad43e748c18ce22302799c83b11463ccc4554f378d3e140c4368bed10dd199e79b88730cce203a79bc6610cbe1ffa797c8a31e5e22aa79ac4bf096a214a799c8a71d22203238cc8190e321f9a798ce3304fd38c625885031c61304e4078c130fb13cbe430889d176a229a33dc0390cf53cb632c865510e53cae05680949e53388414d4f27906e175c41c4f259016201c3fe8bb510113c8e03d833c9b2b06846ca4f1f9aea3c7a55dcabb0ff13c8616588ee9e3f225c332880e92a700e44a94f1d8d7e248a78dc00d0012193a78cc4a514fe03941e480369e2f0dd41e84f159076247c4064f1385ca09ea788c009002923060d088ea916f22dc41282a3109d22de45b88c09e1f210415788169e1b198c32c88949e17225c4528f0991521fd4783cd8d101d3b5676a88aa9e0b00e4559887296d721cc5b588809aaf00e46ab43f787ee10941d343eb80b6017418d43a387d60dd41d14eff9dfe3c0e32a866110193c0624e83d09dff22ac32d880e9dfb090442345478cca151a77dcc39112e22942ea88a89c7b1f9c71e88429df3195432f88709da33b4444b866310e53bde19d833900153bd645d8861097221fa779c0390cf13bc6436886f10d61f944398841048217f4777c5d70c393bb608c811b025602fa772c0391dca21fa62fc65518bd3bae7198ee9859609e2773c82f08c220b2772c0390cde2272771c50310d13b8633c8edf8caa195c44b4a6f8cba29ba76ec0391c713b6e63e86809db3227447b886a96d300e45b44ddd85ce377276bc2e704f1316662c87d296fb2df44488535111d3b5645388a31d9a21c2769c897101e1fd43c7c0390f1d22c6458889483a322a445588a503a2225a768c65d0cbe21a2767cecf096212f43e44ecf90ca13243e54ecd8a062d3a765cecb0ce619c443c4ecb903219bc40f4ec980722094339887e9d8f10941cf4ec58b522782761c05b00ba0c72760c11d17ce010a75fc5b7130d2bb601c8aec9d7b063416f8280827b053c294813d01f53aee0cf86070ac1344e01c8d129d730cbc1b64eb784aa16b40fd4eb586ce0dac16a81649d67198c2a14a318cae28c2524ca4908e2118c43a4eb187160ffc757c41d06f13ab602f8e331c752bc60c08af09d5710ac7194ea18b72316a74ec56d0aea169c0dd49c381c612b21eec61b13860f72740c4dd1ba519b60c4828084df129425383cf01ba29fa01cc66d007209bc41188271d02175c4104e81807219b440d88270c7e2f7272eca0f104138562f08bdc9bd7169c2b74d6f858a2a5a6b3c0b71c052f061e38dea84df19b401c8bc11c2a09bc40986091cba398c4f3833711d222cc1e789c50aea12942bb85ad0376003c0b680e9020a359c6b74e5d8cda00e45e08e150c12343413788130d7a148428f88e91036093472e85a1198a27ea72ec0390cda208441384fb06e2207272ac22d037535be01c8bc10d0212bc252426f807219b4413826f0c7e20446348e24937f14844df4c0396722484290851f14fd))))) (q (q (q (ReplayFast.packedGroup 6 0xba44d4510d85e226a2885c8410f920ab440b51098b7a0b9c8675107921a014c4a5510585b62f5a850d0a111361fb42ce885aa20720fc5da884aa2030b6c5e750ff85b62f6287ec8a110ba42e43e950fb85460aac3ed4a39854628e287cc4df218d273e06f89ce874f10b41d350f780a60a6a87ac033006a0a6a879c36d06ce04b40b250f1896229c25e8c6bf17a143be17784eea1db0bbc6a58aa310b543ae2e98a6a9daf0bbc6a54269831a3b5a000c65308e209a41338000a1d31ae45ce503f90a222943fa85fd17892c76425903f16393d862c28f60a1cf116c31e46f78bda1bda872c05b00b217d2871c059031e0e1a870c5bd2125381e2c18e06868f0c446604239864e08e41a350df8aa20dec718462388a608fc31150dd8a12141c11f50db82aa14a286cc4eb038f171c0e350d785ba435627585c10d25434e56688429feb06847fa50d18b7e316a867c18d213643360fe81f9044606fa839c65f20e5413e428904f0fe9432e0c68e2097970bb45e550c98b864242863c5c70d1943162c188dca18718ec521ca430c69430617784eb1be542fe004800d00161c8285ec2f1179d42ee2fe886c98cb171c6324e798b8213ac5af44298852107a483c24f031627d22f1c39900bd05f62f1817d120d2f4e0738bd286ef0ddc73c50b989a6264a830c00f20c1318e19c8c62a16f161446049138072244a85ac61515d5029625880a499eb358c67a4e7986ea39e2851c2cb214542ce1558a7a83670b2c0d9415b810a056a33cc0390cf1336601c8cd89c7b00e471e49c180722702631c61518c53b066a58ec092df147c4b74c279aea309a584c039161136b60068dac8a8719742a145018cc61402770c0391dc13aee29a8eba966b19c459a4a4f8992293a692c5ab1a49303601c8c0c935f00e44d74a8f80722a3a362c0390d8940461279010961b00e458650b18cb22bb2684c0391a1128c62bd8a30a15f10bc2fa50ad89720c3a4d8c03913612fde01c8bf68e0f06e43834a5580722952545c0391515268601c89a08cff00e433f467d807219f247bc03911ed233e01c88cea11f0cfc84749ff865e27fa45bc26b116d3c062208f00965b085c59649f585d627d21a4c083010a0d220a8c1510a5142ae472884c834b181c0d28ba29fb71f247ed8db29f2f3e5c40f50a9820a31223dbc5d50f6d429e275868ca14b18f4602845ca14706347cc835d03f94286850858b0b061fc2850c85f0b0a1f8a84fd09b031a07f40fc8249037d42760c68f9894a311a4528509b830e308284cc1a10e713e6e7cd8ee7212f17cc3fc509585de1a3a849c18d05ce3082848c2f10d2d423e83b82ad0f7d4236054827aa11706342a45089830e23ea843c2e91a9542160d081d8a1071f1419087c0a1030bc46a5507f9f02205c42087c9055a41f64208d350f9141ee168868ea0f3201c3e8885b0fda001e15e80069b470c846d1507785460a9c3e24da384ca368a83ac8690ffe30743f2506d90823e048368816a0e7140c7a650718426017a837cf4d107941b61568d34a0d72524420506985de13bc34650678b161faa832c75b1071418e40285d5101141860728c48a0bf13ac649505d854a0af43e0505b9c6e21ea82cca790ff5415e224861aa0ab1c54426505380ee0cc4828c1bd1b0d413e3b188269e23002c788504d94f220fa7dacfb5106d2d965b28c48a0973e1447750238012408a525c17114952e9605b82e909d22e9223cc25f08f141260b68034836739c40d95047802203a2822c4b510dd410e01c8652a0830a944064ff5819a3fd2512cee5144a21fa3adc75b113540fe0ac87d2a07b063438d503b90f217f443e5039811e210a791c0791e4540de2bb867a915b00e4456441b882e106a81ac84d0606202a819c443087e0de403a461780f201dc30b50318aee3bca817c141028e046a7a3cf47205b1a6c34f8aaf0bc20c144264dad8012002c6d686f09e8b0b7c7a2502b866a0cdc5145029849e0d925b5c03916d5409e4168fd912b6205a71cc0390aee38e2570cae1114540963d4900f0f29408e005800d0de12a0e42c888f10d22a0c43b433d80f201ec307833d0d6d3f067b48f9b1dc63f042ed8e2515c22102810c2eb06d9407e06c8032814b0294679501d89aa1efa80dc7f905821f0a80cc4d50fb13aae6b390131d56394a74cc1a71d31405e095812d04f540563e187c512921f62809c4e71ba5404616f818903e500961698a1718620092807c08701021e741d983e2a01b20fc2658840a01702a42a4500989aa1df25b7c083010a0d1a323c00916dd10c6218855e8a8717ac323441b8836150a803c02f005a158a802c3bf006d3a2674487c909ae214a801ce7105312ec602e8bb09c27384c1f58f98a0030b1416387bc9fff02c42444ffd81ae00ca7fdc0b305013d6e3f88f5b11353fe63fe82a910293fde3ff82a9102d3fd6158828a9fe70afc16487be9fe31f7c15988109fdf218c1d988808c73183c35b445788ae18e27f6c2e11d59321e0048c869227132c4894feb80160034004874b097e1c8233cc6790d0219547f4c7f505921f627f3c483091202dc279415b8daa1b8c0ad4fcb898e3f2a7f2c2c513113f8e17188ee9fc3213c188880c85eb010c17a4fdf956e3e7a7d2cfa510753f7601c889d0ce220927edc45310a53f663f281a1102d3f5e4048acd1095) (q (ReplayFast.packedGroup 6 0x1714925cee1114e21c44558df51129492608282eb04f9491e81e85bf213d49165f584f91119490e92081fb06ca0a540df524180f601dc12481fb00a60d9291fc2eb007a2ff4201840102c61094336ce330cda017a1ebc1bf00f601dc1eb523d806603bc91dc181035207e21ebc3d7002203ba570cae1235248e65f58f3a95c32b844384eb187823ac291bcbc70362283211ac2350646356291ac5a50aa148ce1cd8c32a463451c31b522f85c631b2916c1110086339e05c82e909d2339c08e43f5a456154403d822707ea18ca915c551180a18f41fac3f5198948a62e98a608757160c1d5522786222a5a912c66104d63d32911c831123e200a910c811123e1fda90fc2df18b54876268885ea437169c47a5219908612d44205217855a1f5a788c00d1e2124ce53f804f126548562d38d8ea42717742ef804a8e5b0034004800b0e5948463f082c90f89483e43684b510f548361508952a3ff47fc437520b90de213454587d4a413162433f502182c240828e8d1d110f941d683a882ca40f21cc416881710de01343f252058b6229da570cae11129480e2f78636a40321cc4378c0d10d147fe3ea8d09101547f62d0856ca3f7212442d8e090fd93ebe7d7889ea3f3135426387c8a3ef06ac62e4ddb81ba376a8facfcb1de547ce41c8833181a20f28f8c9f523df05b40df51ed90320aa440051eb90460aa440551e9815240f274fc33b1d3e3a5600490f4848b2cc40d88deb1d2a09126f5c1b11bd5262e06d898a9b8b00bc0158dc50eb9479e41b832110413dae7b5881ca3cb16642cd87e2a37b05643e34d71987e229c8de8892987f30fc6b887f2a3c7465445391979126164c42f5195a32e46544304bab80222eaa8f0c4c71059465e2c6919697570efc5d54df19136227c6f888988c470e1c0c5805e889f113c31151df8b4623d2499cd331266191a8eecb57108d476e41c8aa910694766712882c863b0d9c1b68e33042e04b418e51d7915a47568d0885b23a7164c4474ae195c222aa8e8c673104532be2998b7a937319cc14389b9195d473e1688de6a30b16cc8c2446988d2216c2cc889aa39b083431b51cb88b218da8e4c1b11a5536062738d80a38f359433d51c5837227628e1c5051d7d470616c803d049546fe01e8d7ea37b16543f84efd91261f3c3f58efd0ebe211a8b3d167109132865968ca0917322dc45c880c9bc316fc6f04b0f9efe2c3c3df51bb901a20ec48f88aaa37316948954c1185d630428dbc1870aad46d66068014a3670c0435051b18aee19e260bc6430caa22043ec8c17104d2946454880b061220e22f2ca510bc931be0a78c6ea35f22942998896a35b0f041bc51ab901616344024ddf8b1a3bca1acc35906be377a24cc863110225f444b43b5876a12628d4c89f234f239445451a58c8628628d1c65511c9262e167829891e70a8433f44698b02161c42f43ab876603345d783ab1316193432884690c06158c478832911e50946128818903f946862bd858710b1467e2c38edca33b15ec15d89c0a3370934861443b85ca316a208c43b08221544872912ea333383c33e51978b3221628cac58f1129464e454858d112d464641f88151b761f8a8c7c8a91582218a8c6c80b14c21ff2592c1611649462e45188950bb622aa8c4c5930b2a1f8a8c3c1af1bd546160d78572a3071ae464b516b915245ac4265181a2f221328bfc1b104b545f615b87bca2f72ed43f751799426202a8bbc535166904ae0b3812b22eb04bc24250dd88a6146c296852f14c2147486e51739136208c3389064a2e302ac243516f8cba21da8b6c4e512b145ae3ea8823152620e281fcefb207e227a609c83d182621428b4c4e91b7d40fe454903f112d459e3e88879106a368c40f51659092210c41f87e11b2a204a863c4e5218d246e2dd891aa2c7175c51d51619b2a0ecc3268bae9b5f12f42c28daea2bf22646c688068dc30ccc3704d298b5234a28aec3d111e90e7e47d8cc7032201741cf515b83620b6c5068bc6a2b320ac41c859d0fbd396672c88ee98a30e146285157a26221028aac5d30aa23bea694c6091a51454e17486caa2a3405c0b34b598fea2d64431514f8c260f2c2b6514d8d7e249a084c109007d43be877868ea29728040055149888211142b65147844e088c2b74a3d947a21928a2c873096222028a1c2ef0d95450647a8053046215ba89fc035006e15c2784cf09112d44f6402825d103944e616d8bc691eb15c44f1856c887f16c41e888f5227110ee21f843b0ad944ee2b784430ae144e61e880350ae144de2598b98a26b15e47a55131908644c4409506784ea07f24f5c9eb10b2419c44751338026331a898cda70f8941e683c888ea25f44ac2a8842300bd44b62eb85d0a257155410a8550a1e7063c13f4f7985e22f9a613cc271ef11eb6126832f21e51cae395876d0f5a1b3a894c7230eca1e943674701806e00cc25646f58e8e1b7c378873f0dea1e2c3804721802a1c845da872ca24f0a9c4e45125837e07ea87bc0df05ba43dc375424b8496448e0d681faa09f413c41e5119913e225c2989118a243170c886511f8c7a18cc11382568f1709743c5400790e61f6440788970fea001c431511d8bb6202288dc0e714fd44662be8908a22f445c42984c90f8d445e26284d30f9144562828550a2272b343fb511188061004212841ea21f) (ReplayFast.packedGroup 6 0x9ec1acc3011bf50d4e2d8915a869b3bec5ee4229a05e45420e8c4af09d613a442f886f070a198c27c8a488217052429140d7920e178a06ac1fb03f2093c0ca40bd92f22cc41988230806b0bac01e80d507ee02f42d9924915e20d3402f80d704aa3adc4fa810b009e058408980a9006a0f04824410b88b63d54305842d0c6d035e1a98301017a16cc11480a9021605c448180d709d6139c0e8435385d64234114c3f7069a017c05e82eb007a16cc57880d709d612bc1a98399071608a21a9c0bd05d600f42d98af101ae13ac2578b0504520fdc1a6805f007a02f42d98eb0869b02f42d98362837f255400640bd81ae13ac27384af05d600f405e8097248e49341a68255037e27ca1a6c03d05d602f404b924701ae13ac45a84af09ce492a128c8731102223427c89ba84531cdc39d91b50de106fe13d80bd012e042c0ee80d505d62f8c0b080d709c20d341af893b049201ec11785230d6d042e06a82eb17c60a041ad89f4817b035c27084e709d612bc06a82eb007a02f41f883ed0216491c114825513061af45c882488217035c05e83e907e2138427384eb095e0bac01e80a90216094446283a3030209dc01b83bd001a06fc1a981fa837f07741ac81be874713ac27084e7095e0d4c4fa40bd817a03fe2df843a817b035c1fb83a3017a01ec27084e709d612bc06a80ff06a6260c12443f781aa0bac059816317c50e8e17590d101aa00f41758161022601dc06b84e109ce13ac25780ff06a627d4124827706b30cc4592435384aa08a2124c2eb007a47c40fd40bd81ae138427384eb095e0bac01e80bd01520024923866d049203fc0fd89e30452116c31b842d07fd094606a803d05d6044c124924104ee27d205ec0d709c2139c27584af017a16fc07fc5c5045102f601e82eb01fe035c27084e709d612bc06a80350452063484f89f5011a02f41a58f9e806b0bac01e825100be0bac01e825508b627cc1ff838b0069035e06a82eb007a04642198c11012e02dc054816101ae0d6407f83f706a60e8c1a9835901aa30440b0803d05d6046405b85b3243649240068a1087470e8c6bf840122221094128805e874716fc2e285c707450d4e06a803d05d6046405480d7182205841ac80ff07ee02dc04b84430b8e0d4a221c0d5182200f41758119015210cc05b80d706b2058407f83f7006e0f04006808d012e35fc866909f0312017c22d8a5f07450fde25583bf1fa90d6606b80d5138e0d64219803d0b660f14201845500be0d8e0c4824f13e90d6603d80d518220584175803d07ee171c882869506b20d8c6ee912487ef035401e82eb023202a405b809706a60fdc21d83a287ef0bac01e825508b207ec4fa840302da0ef401a43a3915e08a645a822886a722bc2bb85bf04533b844578ef907ae21c206bc0d5007a0bac08c80b701ae31cc22084370aee16fc2e285b30b8e0ff4786837b1306147c7ee88af1de63b6445388ab1e96225206bc0d51822058401e82eb023202a429180ff200a0354608816101ad03fe0c08e990015035e254852281ab03fc28780d706a616fc75580dd01b21714175803d0be20354019846103020e8c74c8a7f0a3e129206ac50f08660d4c06f8eab01aa035c2df803d00260efc1fb83fd071638cc02f8189202208a40df443385d602cc20ec16317f90fde1fb8379083a10cc20940ff86a6037406c850f05d600f42218461077e0ff475780fe8e03229c44e88eb114503fe28782eb01fe2ff40b1866c81ff0bac05980ff2051118601981811d3229fc1e183fd08aa3eda221c35301ba037c06c80d505d600f422180ff02c6118453f866d071600cc0c08e9888c301ec6858013071606fc808805e88870d4c06b85bf06f6171c06a85770a1e0bac5fe80b320520e2c7c281811d563c3413c83011416390478243538a1e0d4c05b8487202610ac7a2435381aa035c2e38ee50aee030c457835310ca2bd44334353915e23dc1a943d7839e491423a435391162bd443f41cf88c6118443a40d781aa143c175803d01ae01e406e80db02c2427c0e783530026288a1a9c0d70a1e0bac0b08bfd007a035406e80db219a051c13b899b039e427c4ac8f0d115e2b8206bc0d50a1e0bac01e89d117fa48fc1eb8a7f078631cc1de8443247a003c06b81bf03f60d8c1a986b687af143c91f80d505d600f412489f503f606040d683d701b20efc251870093a3035428782eb007a02dc05480b301fe27447c2924308020ef41df8a7f01de092489149d18026060484d89d1001648f41e18a10a4873e141c58e3300be093c92140d58a1e0bac01e85b32492035453f83c5247e100c054843912f225cc07740d58b660bac01e8af10a1e03540a3816100e22ff41e080b30806100421290299c6640a402f5249835e09240fd4f55878a11541ff4903a49e3d52287c50f0b66139c08284eb095e0bac481828113ea0c0471982552492493e1cc8b04a493494c44b88a911561634770490389d6143c2d982eb007a2bc42738171031a4924180924f04920774481524f8b6607ec0d7924f066e052473181d183a2494e7868e40a4a3222457a887ca49f393c0365249820a0bac13d49039a5629fc06a890300e1143e01e82eb020a491c08384e109ce13ac257924902e2493428782550d7a27944f9899f066e014a287cee5116a3b8476c88a71156143c44a524d8aee))) (q (ReplayFast.packedGroup 6 0x1a54327874b07660a7459a88e88d2b003400580090db6003400580090d2a1bc43a38663070a09b45164695801600340048937053a23a401b86950b6a01fc4be8d3321261cb435c85350c8e162c1ec8a270bf637024bec00b001a00243d1874712fa13fc39b497d801600340048737126e2b3403749378016003400486bf0f4625f448b8d33126e1d2c66b87471452118c27f8c830be61cba49bc7a3053a23a4005800d001224dc85f8def21821d1c3978a2b8a2a369a49bc97d053a23a4694807f009e00340058009006224dc32386bf22c24254397497d809e00340058009006224dc323829d11d234a403f81a10ce215dc2e085b5217e1bc4515897d0e9528ae006800b001216d437885c1217e1e8c136864f14521d1c768846309fe29d249bc5c3126d24d61c28a2a8a8b13941de429d8a8a29fc02782d706660a722a2c009001600345e2864f0e9624d43978d291bde1e8c03f90bf08ca1512327c4db0c9d2f160378a7f009e2434699800d001600243a38e01145124d616e8c2a926714543a7426d801a002c004893319121cbc13682dd21e909b6644872f178a3c44004800b001a12bc49989350c9e1d2c13688e90ce634a46f786b916be36fc03f90bf0b6a191c0d083b312f61bc2644c00900160034257864f1d6d30ae006800b1d292f165e290bf095e003400580090c9e12e43a54bc58c3224cc257800b001a002401b803118562f143439110978b24cc49a84af001a002c004891b218e3224378864700fe28a45e28933095e3d7c8024bc59452186449a8933123600340058009095e32243788dad00fe431c323806f178a17f439650058f7634ca615c933095e30ac5a2806e9fd736343964c2b98561cbc49a800b001a002401b8a7f121e3ade25e874a98570cfc257800d001600240188a7f159124d6005800d00121d1c49a84b10e9524d600684af0012002c3274933990e002c0068009006e29fc49990bf1fd6132c26b874713b61cba499cc8700160034004803714fe30ac263890f0e8d09b6257800b001a002401b80310aee24cc03f8935190e15ec2c3826c926b24cc03f8577095e002c0068009006e00c475b80150b0624d275bc4af14ab15dc5af4935a22242fa499c009009e002c00680370aee15c2136d023217e10041cd84c70e8d06ce32a8953036624cc03741b39de615dc150800d00160024018804f036601fc47285891e2224d436f41b38aee0a84006800b001200c453f804f03661b7c75b81f9002a09b469982a912221cfa0d9c00d0016002452a82b31a6606cc39f4933801a002c004895315be0b1415d89330e7d3f562688ef29f6f0b7482f86af05313e7e17391829eeb121c7a5c42b170135568f781fc948727446aa888c8e671ccc41e8265104d289e8618a2701ed036606e80d9229600ca481c903228e18345214f2b8946052447a4f0da29223d40a484a89db30b8c6c3893b1d6706dc049414185d20ee4375814122a13abe433888d07162d5a5a1cc9d16672d0c2b845cf9a02343406e85ce84572cc41e681b10b4e44ec6f58b33227e2efc115911a99ef30545c78cf69d33134c6d94e6585b62f9a72cc40b0c0a1742718c515103536ce2298db29bbb11945b94dcd9ec61a6a6e5c4e919ce359c6e98cbb885614421f6cc9d079a34ec2d1874302da077c1cf437186e2144c8c182e705a216a448b86b916be182435b8ec51e46450403b80f707da430c513c45d00ba095a1b8ca2701c632ec4418371110d32ee2d48a2716be12bc30486b917ba174c65d4d7f80b214426beca0d052d342e3ec8a8510a1334632e8bdc9497292c07e4a27944e31d6168918298d3220427d8874812723bc0498e589793412c0088c46944f43a42d489170716460c35c8b5f05420ba466b8bb7095e19d427d8a26976f1f64413888d172311844404af18026327a570c01306ea3732513cb7510ea1f3442287e9186a3342511c3851c61266e1e881e100f6266a4aec30510e5073e4ae81cf10c9284663488269417220c44685db110d27ee61a887493a3218c1c28896938f21943e4895d11d9270e1c285971d65038e071860923f9038e35c85a901c6061c2aa90e11402004c48b868d07d223ec66b81e107a2266e30580f681c71ae4071495d839e2f22475c489165a09ea071c0e30b52245c83d8a7711d60f041e58cc51206182407b40e38b52438407186b920f61a34475899b09ca25724cdc1e107a2240c0dd913a92bb16a487086b920f623ac34689ad01c613bc1f6890303762762481d14713f523ae6e591fc8e7701ec12b4695a3fa182c8ef40e38b5244fc4e288eb01c623d400489e3078e451c35c90c281c716a44e290e121c6245c03b80e304ae1a5439d8d3b198a3992475c5a90c1215ba39dc1231e551a56071856b0376270c0a5894a82bb036c0ae80b3022519b62e1892e89fb13f45ad45e39eea017a287c4db1afa23fa27ec0790292263c70c40bb890e02ec049801111fe3e742544461819a19cc25e8af4888713a48b843ab8ce213041d544338cc21a6a1ffc18f00bd0fde0b68c9e87e3030c14543bd8d7e25721d1c4fd21b50e2e5f5888d09f221ca1b1c6af18e908a61f9804283e316c434741e385ba367c64a80b709d2239c34981e303e20a5c5db822902390d6e45484fb0a7a3f4c1ad8a271b3d0d6e45484fb1fa60b7443790f1012e) (q (ReplayFast.packedGroup 6 0x21ac4368bb510e54546438913f0fca45044378841048221ac2c286db22a221b2653c4df194d45467778872a2831ae48a0868d0b6a3b428a0d14b2282138c3e4866710e63b441b7906d10594506433886510d645048568852a297199c76885b520f5450689f886b09d6137c2e08a3d20f6199a51ec7c9147a1f9289fced1228221bc89f886d0cce21cc1c5818d0bae46cc7cc5141a27e1ae4880513f8cce16f417390cf227e0b9c2de90cf102e2f34432803d0f921184433513f8b7a0104887886510a6219c856886aa2670b9c5f351278b3a05c44bb4a3d9fb2205c15886450c7e28f2892d2071081448e2d8910ca20f190446e497587a207844ba50f5888205240054e9385b23a4a878c4e5166d43be0cb8738a1b744ec2b88c9f1e2e44ca301c5a321de2472218c5790c0610c430d50bf88ca118c4408cd710e542ee2bd867aa13f445c5c58ecea12b02d409a8484a12713a417480b7023142361e791491c31414e27482ef0d25414632684631112223442b87ab11054126104880ea053082442c5023979a0102808c5f30fa92e3642f8b8d11254016290800a9fff214c4338dd910c93fae40587bf0ff63a643fe40af815e01c27bdc25d224d378625f8ee0882b108c209841500f6004c0de86ab052d1a2e1688c4900ee051c828438389c61a2c26d87af0b461a1449c9053031e0df41998d871c860db21bed01702c9026632f8463099a03042388383013e02641be4181866e0cd4005417f87363782018c17f00623dea03ec18100ea05bc03e81f69f4b3e944554f778faa130c43e48cd874223340384f4589523cac2524f1b9bf212bc3348c449943121465090ae9e23154c2a8818f073a017a6fcd1f91bf13af62d28eb7a29223d274ac5a718b517c62f888829ba306ac0b745f980b6016418c80b31d7a17e2456c823056a1f522f8c58d1111178e75b88ac80e701d4216842f1ffe2c1416f8073035606042f885ad04aa07d2039c07300ea10b4582842305be01c48d68e95016e09dc02085f10b5a3742039c2df04f609e405881810bc601c603880728bc70b7c13c818104f602c46ce8075085a2c142178423235a0de42418e8d0bc617c275bd195232d178e16f918309e501d616f8c6d1c66178a039c07500e6002a74ac2df04f63d14596842d09113876265867e9aab170c2748cef008235540fd4e1590e213fc445460d8c1a182c0054ded878e3ddc6014dbf9df63c9c27d922298c30f146304dad906a212440f8da30fa134ce35d89269a5322046348c89959a2002643c8830b221fa2615c8970b221fd2614c889101619ac4544be58fea2f743f44bc58a3e14841e3918500152ebe434858d10dd2cc616786ea957b120c24283970172017a546c6550cf528ae2c9867a9453167c33d493789aa19f2474c6091a191e8e268867c8e9705b40dd47478b3e19fa39fc4c71081000e6e98d670856000a118c339067647240054169807a332406f8a8d028605a2115cdeb045606c45988231028e0a6a39bc0dd12411cbe2c98fd48e5b00ac01687390e911c8625d85288deb16f452f43e18b3a29ec53683e08de30cec00546df908a1fa438a88828db742ec4374695885a120a327c3850f8d191e168827a887f1f4c4438e1d10410a762298abe84db136c1e385af167208a663991108413197470a41eb82b22af20d9d10f09c6050450e80df03d608a4255407f90b2175442e406f97ca21a201bc59514dd002e0048c8704da002a018c20903ed005623185f2801b0024643826d0365002e0d98a288013005485f829d001600340048037006201fc88887a3001600340048015217e13943a384f909d61cbc323874b0a2a11941368a7f009e01ba03fc00d0016002400a90bf0b760a7439b800d001600243788c291b5a29ca037cda50be61cfc4868d32802b005403f86470e9642b43d140158016002400683d90c8e005421f86de802b002c004800d053a005401b91df0de2191c3a5864f0f461cb428a90b900de1e8c323874b00160024006829d002a29fc6c684611a66260c39f464f80160034004864f0e8e1cbc005800d001200dc8ef81c10d2a34cc006800b001200dc8ef86f1053a3fac00a46958c8e00340058009006229fc8838ba48c9f002c004800d053a005422986470e962afc36d464780160024006829d002a09b401b864f0e8e1a5426f84e3217e1cbc22986f50aee1c848ef85b10de2191c1c28cea8e43002c00680090e6e003434a800b00120a7403f84df0e411bd637a869509c61cbc26f90bf00160034004864f0e8e0a7400a826d0f4613e46d98a5f00dd1bd634a800b0012003414e801509be42fc22984e30e5e193c3a3826d0dea01bc0ac87a309f214ba37ac6950d1623a427184df0012002c006864f05da0b8c1cf86f491d3002c006800921ea1a54271872f00160034004864f0e8e29fc027890d1a66028426f90bf04da0b5c16d806f0c8e05644f8469580163c6a14eca2b0d2a42fc6f7829d11d21d2c005800d00121a5485f8747175e13ac49b872e975f1a546f690be94571a5485f85c109be2d7a49bca2b0f451a563d180090016003434a864f0e96119414e88e904da24dc81185b516be13a4397897d8a2a23b249bc7a31a5201fc004800b001a1a54327874b0766119414e86b911d214c449b86df22d22ebc39749379a5201fc004800b001a) (ReplayFast.packedGroup 6 0x15a46c34e8d9d1a128c5df41098212226c337887d0072229c338882309be22247d389671246202c4268ea511513e9e01c88a7111218fc35d88a91f4e16ec449902d89f640b27d3c8890072229c45484fb0d762134084889b0cde21f4338882309be2634566880a821300e4453810923a2137c5cf88a9101649f47d386691df547460848039114e23f442690d923a24a1470b9286821300e4453928109ca1dec942826d02122482940c039114e16bc94091d11a66213494284eb250f21f4444851510de13e43ea8159095e14a2942c039114e16bc8e88d33109a26346145281807249fc4534fa78072229c43792810d7622a47d39283959a2132940c8890072229c67d889b0ce2208c6818ce10fa949fe2d78444a4fb198493dcbdd111110ce2eb8432a4f302dc6db4d558b860bb400286bf04aa13946aa807b218545be8b78880a4ef136c3364af1940a0d5460540d595e203520cac5b105b60652847d08f0f821fdc15c8812a4eb28443fb927391c2204a718ce311031360e27482f11a4111162228972832b360c502820d032949c62b781e50c753e6e7cd87c2a4df0b6c69048cb85ce232a936c3cd0ad949ae17881f0a4d324cc43d5261a4c2215a933c0c30e7149962da8b5ea4c705c447d4e7b8b7a39ea930ce090fd1497e5f58acc8c9f445c03785f308e2193c3e7525d8faa202c3cb8838a2fb496c3e2917d0f7d496e92d82bd05721f8292dc7fb05861f6a54dca9b10d549661c58fea9d1f21043e28e8f0ff5495e2f98872a4ab1f545da87d2a4a722a442887d9249f3a64431524d80de3d32110c80b04422012847d08f20ee1fea811c5bd221a4424173902293f31f4444289f9100d47be8f78830a49733843fd4d8588163612923c4d30f854916856882e96ef19945bb4c4785320a5c9228c46845f03ac1179245801e06f274fcef71d3d2a6e403888f10921fb441a82b71535490e441846310d148fe3f484630fc948f642188190fce21e43b1882e92c721d44b188028c9b193423288570fd2206c6ca8884a4572064232881aa447118c90dc385098a2e623c5c78b1035481e40c88dd102946364178465231947e643b881d0f9e2b9c4414caf88ca32ba3c5c8830fd2200c3e6878b10cd47c640184630ffd47be3fc882d19c21f0a8e4c7df0b2e20aa04ac09500e146363fc882f10661ca441a40e191da1efa019c0e1006545060378652a27f45044325033845e088c31a43f5a4560fd42a9444589be16bc1e385d9088a3d12745c4df19f616bc1e386ad0d2612ac7458e4f01ba0bca721c2410c321ff42ce918c84431ff411087fe881f039c06f80e5052a06e40db8707001601c4727856d23fa0ddc5d883791c86103c719805f202e0d927fdc071001636441c790328f5b01dc3d646f78b6e1bda2fbc42f042a14142fb4fbd849a0cd41b64ef98c6e0d743194ed18fde176c3f54eb9854231ec63e87db05821ef419986eb0fd21f9c19984bb007232466488af498df093475c464f8c9e1f22599cb330ad92d961728ffa8ccf030c57a406f80de3be232cc52918de1492037ced10cce2d948438b650b7644fc26f8c1505a23ef4037865f239200fc3fa86590c32190431f8aad0452227c1d48585149944fe037865f0fb2220425b913f16ca16ec88851c996ca16ec1738be7182a297c037865f095e43648a8c7d9227f45444284b6580de197c4318b6511021964531888c9b870b9c0c6921503fa08446e14b6580de197c89f885110c62d9488787d90cb246f61c58e98a27f2d94888c2e314bd2d96037865f10c6196430c85a30b7a227c3fa911116ca44fc1718b4507063ef48dad0b7114944fe037865f0b7a1fd42d1889f0aee2144037865f0fb20b0c01d865912ee29ec0b88197034244fc7de4b6580de197c43191110fb213342de87f50b46227c32186410c7e22046ca83b31f7a0b443d78b64a22301bc32f85a3113e218c888888109660ecc037865f111a015444f51118b7a010c2d18ab505d244441ab8140a22301bc32f88a50fea227c32c90b71f7934c60598d309b8706346e1422984521292556c4df0b762ab41e38d3b08724442844c013211146ce27c8e98a32f20a43e18db3105546568de883ea2b715848fd465980de197c32c88a894ef16f453b46598cb23b42796c4610fb119668ad8fbd00de197c79686591156223435c8e79171645c65c887d8a2b701bc32f8f2d0cce196445585b51a4626340288851095e137c3ec915182b20942796c06f0cbe196445586b91e59452e16181149e5b01bc32f88630cce196445580e3113e16d4320914b1f7a26b43ec804122121fd401d858b1b2a0ac4440836f1d8f06840ec8dc1046617ec861851f06790fd61fa820d04ad2e1612b8636947b02cc167827a815b02b4038495d87ce3b1a037cf2d10e228f4037886f0cce038c768406f80de199a1cfccc70d1e0bcc67c8b43073e0f2c78b406f905a2e1451e887100de2572836c5d716a125763e4884120da0d4c4ae8f92a0db41b4439406f80de219c4388a3d221e454c432885314c70e2c6ec406f970a210451e88710aee16bc2d185b110a601bc53187e4a28323b440b513f85a23ca2704c59d1c112e164388a3d0d763b442d1893f0ccd28f6438886b227e45448a08b8509be13ac51e8d330b763b425c2c6bb1ebe1a342dd8b84a28321c48a0885310de)))) (q (q (ReplayFast.packedGroup 6 0x261c8958555235a42bc0c3807109113cde0398d8e9e5f3a7c45385770b06161443087f3073615540c68f329d3f21fc45388ab1146175c2bb8895116a30fc79e85331d3e209491b82cd23753a7e445846516f620ea70ace150d353a260c68b051b1e11fc1ce827f042e17d273dc0331ceb039404a4e7385a648da72cc88923220b9c34884af09b621f44658ae69c83114c4544c318cba2b725bcc4b921b90006331800095172ddc8cb44439d1a110a52ec66516f10f5e23783d6948b01bc72043ab855a0eaa209d0a108251256246849492ef12f429644318a6210c24a7d1e123e51cbe0378f368bc719d42f144f588de427a23bc2b7244d1056037894e834b004c73d417d8a6a3962091c57902f903a632b872e816319c40d24071816201c2072c12300e102fe0728070814f029c03840ab815601c2054c0a900e1004600880be801f003c07440eb801e03aa209c7ed0fa2216c44d89771091103e68387af081e148428f89bf06fa014c23b8de704460a64618803f093e128c03886a912ce0db4209838f08020ff41bc85b714b9104e1c5806f1489103e683806f081e11dc27a829901ce002c4f18de70d6e104c20a86bd0d720e2c522cfa5202a29143f68e7510b529160378a450fca2a2c3f04a458b120b2433d44159a0e445c20a8d07148a2fac0378f2f1c971aec7d04a4591561f6445488630d760e2c6d98850882b428474486788827103c27a829901ce278c35b8c310016379c68387af00e211dc60a83bf17a60e3c2578379082a104c2a886f70aee19e476a44f58676014a23bc18d035a388474f8298881f341c3d7807900f6103c1e18e731ff611dc0c681bc881f01ec03c8d070f5e13d40728e2100e206341e481bd094a393c8a784af193a15dc20786791489364e3ec8bcf8fea39d44314a45909e20ec45583051b2513d6683804100f601e43d78983094e2914624818d04f213d45e790e90d0a419a6c9c88b10e237ec4554d079662037c50e833306760ce47258053137e129c2558a4509c6341c0de91e900e1341e0c38e5b2136364c13c80b30a0a0fac68344ab87861384255528b80de19f20fad28b113507ce0c181f303ea16fc020528d91a64a2e33d85890fe1054627c815096db2db43ec4683807a1a0a944c88d0a2a2202940c8550cde216a93ec4650a2a1252923c51508a6376429684fb20f9474627d8dd892fb11944be519181821f528bcc5bb21e143de4038aef1091424e0378470a0fb21440ac87d892471aec491504d94764132614cc29109941c651d875519e9418642b87c71bee205282ac66117b93e366348b40892b3b2c7cb8f8d092a286406687c69b5b30ec38c8a191b5930ee61d87c50fc20ac44094f89915220e43ea884d1f1234d2816d1911055402e439907d105929261bd8a489ddb140c5514ba597ee1f425bbd24710552a6684d80ad04f529d61508ada942701bc81848cd898e11d2465c515111106265bb880a82130e441bc40c183a2226c084885f1112030425784e3119503060c481d11112042442f889b0182232e187887c8183030487b4189831221bc08484c510bd0306084885f018221f40e8902c81830624437810910be131444488a909fe118c03780c10b7a29d444940c19196208c23380c104ca20e2060c1d11136042442f818910de22244548823109a1fc46fe880b05d20aac0d08043098a03040e8889b0ce2025c1f8811891972a640e88189111221bc45484ff00de04242218e651719110e06f82dd008641840a08eec831322244658189101641544118125109a0a8c221810910be074444d90ad10fa44343f881a11199232e092884d0312202c46585bd1126199475188a89197049442684430312202c82a8823021207443f8889b03420a8c46548cd9136232e338885f0e7242b4061850f10f9110e274848309ee22a40c4880b0cc20494509884c831313a405b8487021241540778443016e0ba427488e71b3a232c0c480710722425402f444389d2003c00884432016374c0c6842b119903be05b82e90086339c0778dcb174a0e746ce907104f903be84982e909d22b3c09f84431ace03ba82ac4e920aa45e4464880aa2f30b742748b45073f22a41cf9282a0cb02dc7a85055821207447db887d10be40b644d90ad11113ede06f850e996313a43494b779a5a20e2084c10909d62a661778b4486b714c45bb4109a1b204220d9c2ab04ba2a62084c889021201444498cb110160d6c43e80df1f6e06ca658c7f11072042402890551125042608481d120c90e7e27d888883a322a4816839f109a49f41778e2d112622240e88690873f49f4816833f23a20e7c7e99178873f247485e85a31a0a13a44d6839f1962436a8bcc88909f64a041749178a50349f4942886f25024a1e27585af0d2d4a162748690a503222427d8b8ca3a3222427d927d05ba3254037886f23a213ac7168b8ca4fb222445484fb0d76213441c927d09d201bc4a4527d91521aec42691d190720c1444484fb159a22a427d880b05d2350c7e9869ea05b22248e885a3112622a47e9927d0d7640b293ec8a923a216c43f885a3112615dc27189a5101629bc45051d189c643de346910f101622a444486bb0cd621327d3c013079a2d0a745c5af1d1625ca746c2dd09c6332446a8fa718623a327d3c4e311aa0f3c664814b21ed333e1618cce9d4b) (q (ReplayFast.packedGroup 6 0x4e441680010b52245c3fc80a10c5e11cc54f837b1066348c2aa88c110212dde41e813900de18bc000833f11930dc47a64429905218bc56641399192000447e813900022e3c5bb803f178610062d184e50736100420283c508512f0e4158139107200045c785a30c5e1aec4188cd71bb220ba09cc001171e168c5bb81390ff21afc691854517a2325c66b88111786436c1508f5721dd2e3e09c87f9107a20cc5c788390a8a2f448e48fcf0fbd2e3e41981390ff220f42f086610c5e1a6a5bbc001027213a431788c9191e0bbc35f8d43107a3c7c7a748c9a31a04e60008139119229ce6c1915301dd232646482e310522e3c09c8811000229cc41c80e3107a20cc567c65d06e129ce3e1862f0002186472f882f04da419a464c7c3119204e4408869109b6397c41748c980021dec415918310721f0c31786bb06bf3a64414413980020b44464835f08fe1dec8c18b9f22b21f7c0b387c306f620ac41c8b7702710d7e00082d10ef6059c02087c31192460c13d827d04260d7c2578a730b6248146058a0515e22d22539c82b1072114c1bd87df22b233aa1afc2d104fa09ec109877b173e350c0c9801315163d2c1d0416785a21dec6c184e9192a02dc6cf80430232339c56780db06be059a464ca7309d22322539c00105a21dec4159183107218bc3e18a7309b620bc418851519bd2abe1688297121a051c5944a8b85a206dc5454a7380020b448c1862f1a8620cc41e8aaf14e532d61618a7a95170a5c486814701d518be41884fb10790f862ce8b5c877b05b40c8409f858600ec1f08cb51c4d000604f882d106213e404f8831151620a431787c302b220b426485290a2a20bc297844900020ef42dd846300de47bc238837b19ed2a2e317809f15160b8c8f74a8b80020ef42dd8a5e8c5f0ef4000862f210e1fe2317c3bd00020144408809f105a20c4231806f106a2e1c5d68836877b027c418882d09f22a2c41c862f077a20a4415809f106220b441a8933105e3b047d2844389c6110a760ce990f852fc651087f8951700042da862f1f36027c4168831107a13fc1de924c8c5f0ef404f882d106201bc27c906f1056027c41684c5106213e441a846300de0004317883908a62a2c499882f15ff138c23a809705d22fc47604a8b8c5e20e41de809f105a20c427c8a8a8c5f0ef44158835102200042da86b921d226b43ef8c3b0f8618bc2c5803b106e14d4763462f90221f0c415809f105a133441a86711062118c4178f5715fd0ef6000862f1072027c418882d107a13fc415846300de13147fd87c306de0ef2460c1711ef518be4158837106a2ed441e409f800220d404f87df118218bc16b8d230ed620e47fd87c3232e136c4915197a32e20aa317c829118200048c6862f23c316d47cdc6b920f518be41c862f107a027c021882b106a20c427d8f9b105e372c3e18b771b654636418883d231a1fe20a6c14d077118be460809f00020144272891b073616ec01f8405080210d4214862f130d46ee2028401086a10a62148986a32f36bc417518d8cc2427e7c789289183427c408809f106a1f7c41c8585118220da86ec0bb24ce143a84fc811013e1f7c00088350b6a1ae46f78b5f19ae20ac274882f22c21f0a1a0c4e90681027e04f82e70ff220f433082ed1f1e24a44184e5f88c220c204fc0010b7a250c41780010ed620ac04f848d097220c4088927c813f00047328e170222136c415882f0002399425782db0dea424c4189247107100064198831013e000472f90938d7233ba000c09f1062000440890930d7243a42e18cd72319424e41888331cbf397c41c50679d3220aa7e7ca6f106d027e418883d09f620cc32e809f1ed13ece07d80fd0186025c2878486813f00047d9882b09ca027c41e4fb3906a00047d98839024a1f0c35d87df07b236bc2e48cd7105d3ece35d88330fbe37bc41e882b1f3620bc26d8965106e3f3c3fc4f9ba15a20c250fc37b01751c3e28988fe877b287c3fc4001a0ce20c4419883d0002027c27584df107a20b410488390b82245c7cd409f8d7625945e583bd1f650006418882d107a13fc833806f0002027c35c8f468a0312bc27584df0f8620bc0bcc1591375027e347804b8b823d1a000c831105a01bc41a804b05ce00043ef404b907a20c441684ff24990006419857f105220f427f84630a621c3c3c6874d05d20b443e188110ce2068426482c30002140423a8179013e012a833c831105a20cc415909309f2419c4165093898a20aa833c38508c6424a7fdc835024a20b441884671dae20bc499882a9f4b20c441e84fb107220a441a8ffb10662abc7d287f921b21974534882b06f642b4911882f1ace20b27fdc5bd21024434922882a9f4b20e4471883c9e5f196c4d74ed58b3219ea74fc1b1053d3a2626f8959007e16bc1e382289cbf082441e4e158b2a3bca6e8c2550d7a0ccc4c18d8f133e04fc72f4d8f86660b4c1b34b65870e0c645b24ca18576233a61fc5a7017a38aa21dc2d909c205a2208c1831ba101f62bb8ed5082238544538c3f1d5221842ce87f31e663a2458283951b1e10ec5828ca100820e7403881ab00f930fe8f18ded187d38562bb88a7113a22d42c18ea910c1104645388ab1146175c208806f1c29104674f88a71156228c2eb857710763cbc44e84111e6631dc5a8884f1e6e1fcc2ce88610736) (ReplayFast.packedGroup 6 0x92c8c283ef0c6d2fc66f089530aee0a8491b8026927746848e9439189a23b82169c07513fe0b4c49d8a1701ce02fc00583c9072225525e1c333166237425c7c88f0bb622625bbc30914162d0e3308928962f009c54fcd651519294e8a68a2694471afc1778c9693a715dc83d47738aee1dcc6b242678ca6099c04c474798720dc436ec67523161d1c36e482d8d7243223a3c88f18720bbc17882dd1f6211ca36ed18b0dba490c4478c390d721a4425784e309d632144848a19105d1b7661c85eb8d724a122e5c0270e8e3b4222bc3371cc50d56306926d017d0d3e16c89d2869712a425280dd1d6d03661e683cf01b1071608288910bd61caa082c5df0bb644a2013cefb0542009c36e81c51da220b4082918b056628442e58ab70c1a0d2c598893b1bca0a5c484800b036e3ff41e5856d18c215dc6f0882e86973bec2e58027038a3b44082918b0566284436e882d156e183415085d31ce20d3c25b882f0b3e0d2c6ce883709963b821a5ce330696115a1a7c6dd038a3b44082918b0566284441685cb1ce23bec0138ab70c1a0a842e9834f06aa36745298a230b56472a511c837115e288c7684a53838a009c41682a11da204148c582b314221b741a78d9d106e172c06f8d9b095234042578a23905e167c47b45cb905a0714768810523160acc50886dd004e0a8477d85d314462cc450e870d02da2c5c50e8b310e1a05b440880df0b960d2c13c45cb980a3f2425585ca94470714082918b1aca242477081050976462a492c397090d242643d85db10ed041641686dd004e0a8477d90c10d7e460c6418b7d020a28440778ecb121209942394909839e4502082d1831e3a24244c1810514120ccc6c34909a1523f8a416c1c51da21b741508efb10520afc8c586bf192e071401386dd1df63b4441482bf23161afc1509285106e43044178c831aea282c0e784ff121221dc259882c9213176c1c2913710f520de43685db10d120be42e85db10b120b6238838510ee321450c888e89331afc64b41c58dba009c1508efb235e225c3fa81c5101e3dbc15f918b21821afc43192850b2e242443941c58fea1b7401382a11df6126450882b32316430407786bf230627ac4398ab51d960712197c32f0662002a408ce711661126677d82a1004e1b74408918b00720ccc4c18a0b1662030c4408f3f15e9071644f88630932071488c4811a1821afc8c18863192a204444f46dd804e0a8477d86dd0fea214416282b72316203c8c190d5113e010c43187c30d7220464398ab511024a243a746dd804e0a8477d8ed10dba211c16282b7231620a48c190d5111e010c42c87c3248620443488ab5095e21dc6428a1890231ae477d46dd9da2009c1508efb0bb6212c16282b7231620a48c190d50086217436e886d0f8702dc2748ce71b6d1b762ed88991df6282c35c85ef956a49a2013c7c31da214041618fc50bde28443e185011da20af441482c923160a8477d86bf124e3c7464b85c1095e0ccc6c3894b0186009c71f882d1272176c26d889910f61b7442e402780ba0c5c0138810905b1f0c76885010592462c77d82bd0bde284435f89270b8221641508c97111e20a4199894b0186361c78e84af1c7e24e426d86dd10ed20a688e88048f8717bc50887f50fb20b0c42883330f85204635f831704a60df452947c38fb21fd416188511df60b248c586bf057a203c15087c3062e24923e1c5ef14221fd43ec82c923160af4407894b0186361c77d82c310a21afc83d85c110c6259c25782a12306227c71f8e2109b6220436ec3b31b3218be2328a0a8bdf17bc3fa82b10fb117be76882b10a031f4c2ed87ce896f16ac22c8632885318242d08ce90d7a2c6c819874a86bf17bc75f41798cb63bca09cc2dd0d95000600081790b5e10a44088d33105220f409c835f131a497c3fc435f800205e42d78429102234cc41488310c5e140214ec2db045505e6418882b02f210a44088473107204e4416862f000220f465587ab0a2a20cc41785a31d1a34cc1af87c282f305e44198533106d05e621488110002168c699829d02f220bc26f8915131a3a2a0bcc42910220a7402887c30002168c6998829106204e4416862f096e05e214ec82b0dba0a7441746dd8852204400085a31a6620a423988390c5e3a347604429827220b4037862f000210a42d185af106620ac1c284c50dba000421485af105611cc41c85b10fbe168c4198139105a270c2ea88368853288c2148b43127d10a609c882d08521f0c54f882f0c5e2fc25a1c6bb14452aee26f83c7045200fc1768d20953f2a7c4198473107204e4416862f16ae20f254fca23153e2ab617686f4953f288c2398839000210a454f882b08a604e441687c309920a0c3ef8fa722b200ec55690891a722d0a556c13911f605c421487c3105a3dec3fc4a9f982a2ab4176803e944720f409c847300de18bc7d04429800210a43fc910f22a620bc415829d88e620e409c882d053a20c2214c83d08521a5e1778a5e88e72a7c23980010b5204e441689170d7e00143fc8697123a2aec17782d70f863dec4084473800216a409c882d0c5e11cc27584df0f863b9c5bb8829122e425a239c001027220ac23984e3105e288c4198a9f0d7e180a511c83d0272288c4164a9f907a04e4037862f11920002239c7c3105612bc23948c187da2c52239cb771052))) (q (ReplayFast.packedGroup 6 0x134423482d8b46182462e8c9d03be3c5c2aa482990ba1d1e2eb8f608e1f41743df82b10fed1b763ed87e50f2e1ef231ad0db0c6a01ec03b81b522ba477c1ba8cc68c6b32cc86d462d8ffa214c3cb87c688f321b43e9880908f21fba04cc4ff0131159e52886a2891f19bc0d0848f0acd17ae0d08ba08a0316c44bc4267800a06cc8a68f1d17a2136c131c5a90d7e0b5c3d683330dc20a5c62381bd0d6e03ac3168262800b003440e8821000a099a1f7c3a912fd001635f80050b522514645893f0fba20543fb859714dd001635f881f000a15f42bf88150fba13945e54005903e1afc29983ef0fba170c0028d5519ae13942fd920687df207c6f78815103642b440c819f142a1fda133c81d0cba06cc3e0881307de0a8413382f30fba05641b8881f0a0237bc40a45018076134c07d80c3103613ec85685290e1e2062133c26707df460c1f785011032151e26d86b90d21140640a881f215a206a1f7c5c109ca1a4a133c2e724e906ce00681b304ce430440990d501e20ba44708c1e84cf06cc40e80f1001a20542f582ef05e20ba440987dd183e165c6c541b38d723252006cc3904ce20bc2a3918b07de140400690d7142100362a3918b001a0fbc28086dd0cba099c417813d1f8a18d441481b321b23b4231ac54723160fbc2808267105e13ac61c85c1134d0fbe133882f1872151c8c583ef1bde20da1f7ca0b09fe04f47e28acd0a8e462c61c86b91416118c133882f0b8220a483d8b8b142224241f787568c5f294c5888ddb0015151e09e8a0b09f619547b4450b85ca49e227ac0a91ffa0462239c2d902d1099e1ec800d00aa462c49d8f3d1fa9087e2b1821f0abd05ee1678d9c80ab04f47e28a0b00aa35d4751882880ab0154484826709b605ea133cc390cda3b4427a8a11027a3f145148c390ec611ca0bdca0b106e13fc51484f5142219c44d9806f08c605ec2808a910f4a00345be87651122177c133417b80aa242461c84e302f620a435c89a482f7003436e84f5142204f47e2817b0a82142a0bdca29001a1b742be80551212138c5be8c390a8e05ec4168ed089eb18bc27a8829141604f43358fc48c5f0154484813d09b617be0378fc089eb30e435c89668983136c16e82d10175015651483b30972015450543ef8a2a282a09ec635231604f450d41c5819a426209ec13d0c6a462c61c82e3038a20bc2728df2838b30e431a918b027a067c48483d90682140426081c486831afc64a83410b8603ba0e2cc390c6a462c09e819f121217bc514862f1431067e26d8b3c827b17bc61c863523161afc514800d07de01bc41b8a0b09fe2c5c17184f5105e13145c788910e8e140448b8b9d0aee3b44013803b027a112c1d181c5033e02c40eb8a1102e224e227ac63523162c5c41b8a0b08c617bc61c86bf0b8243045c5907b0a0213d448488ed14212e3e41b8a0b16ef13fc9114b178c6a462c41488371a2a0002580cb3d017517be61c86352316282c23985ef0a2a2ddc484882915b7136c7af4a91899a2c022f7ca0b00de30e431a918b0d7e11cc2ed8501145200341f785170a3214545bb890910522e2c17190e9105e3b4401389eb007624a46af8301038a09e40cf8b9a8bb7282c31a918b18721afc514800d024a430436e8837105e176c2f78ada8c6b28a431a882f23420e424f4c0ab023126561df838d1b011dce270803d23822a440b08cc918e6002a31ac655001a30e42e986bd141613ec31a8909097614547798cb90ee518d661c863513ce1af432a800d0ba626543b98ef3156619ec26a8837004e140412a85c5199609224cacc390c6a279c22c800b1bb627a428080e709aa26545084635941613ec61c86bd001a174c5c7844917e22424529824d0c2218d42e28b1697e3144c25d8524971f30e435e800d0ba61dcc7b68a53121212ec7704a538a3e4012514c00d171d2786013867a92df12bc33f47378d320d122f4c4e912d5172e1798c96801b30e42e5918b0b521ae42398b771052460c4d68501054230e42e5918b0b5200345088b771052245c5408fc48b97172c7e2800d14222b7c61c84d50976131c26885e90a02242441b882f0e6e18322e5cc390c12172c61c85d30bd21af467f802712a517a661c84bb09a22424686882e8b9730e42d680270aee2a321f7c5e90bba22421aac4b917dd0036006890913c20d5461c85d30b960cec19c800b12de462c25f83ef12a525be2d486b91a2e3b122e5c9e106aa0f6461c85d312de172c2d486b91d8a18d422091470702294a2e5c355001a24248c584bf1e7a278461c83810b9525be006890913c20d541ec8c390d6e1ae477a8bf1231500364f08c39001a282c27d8a291e7a25bc7318f6892df0a0c631896e94531ae403586b6801b28a41e783390676003256dcb77105129d614a8574945330e44f08a291c92462a514cc3913c215cc0138ed106aa195451445738b5a06c42b949e18c1230e21f7cc390c160e040134355905e29d41aa890907de009c09c89e1231529d6417835512120fbc013850114ea2b6c8c54a75987231d450dc82916ee0002249c51508ca124a4f0c4bb12a524462d589e086ab30e42d583c714362444073835492230fbc1e38027124212a441b84df1a26462a1f7c3ef122a24221f7cc390ba6092c16d918b05b229d4280424b836235242d58bc71222051c005860d044a) (q (ReplayFast.packedGroup 6 0x226461888390bfa175c68b8b511069345e62a84fb0bfa2212680cacd1d2e315252ec66b14ba20e42fd87250f7e1fec58f912311be390c3ed4a5d89f606242fd80f114ba1c944b98fea94bb20e427d84331fad26ee5e28b389073062444488a909f620e440589bb1a664a0a4ddc189107226ec454880b0cc2222427d919110460a9c8c091910d76000466b879710dd26ee444919110fa30a46998a5c907322240c488a909f64644888884d02b220e44c684af1a0226ec43e4d01831220e416891111152222427d894319fb01bc7d048398312444445491911072208c549884c9897208c42682ad1f1117ae33885ea987b16746254be197c20f8a618c84d109617f442446db8db621aa5c6c4f9171907a60f4885e983f46445e4c88910fa2976230882280ff217c42e87e310b201fc3fe853314b92d5640187bf08c21fda5a6c5fd0db649a44434aa190be226c4448db510f9179644788910bfa224a0c4c1890b463bec2f288a51122197462a869a8bcb307c0c485a31df616c468085fb0bca223444b88a9235e1fd443189c310e604943ec87f5112e36344078f5f09b622045e48a6f88c2209a2f2c1890b4616c42f28b4d0fe117960c485a31df61794320853312c72f7444145e58312168c68085e516aa217a2f2cc1f0312168c77d85e523221eae3d582090f9e049420a47ab91061f343d5812510cd17962fd80010d76168c2d8857701e229bc55087a10e3e1d84441865d1b1a3abc4018963091a2f2440d89fb056219cc61e85e516f52f2617186bb17912a862d186c900de19746ba8f5f09f6136c43b8c85154129be2fd88931112270c269886f186229bc4054c3181e21aec7af82e309b621f428a846511da208c5e4c33313062a2c5e486b6983f06242d18c1f1142345c4524c1f8312168c77d85b11862307c5f2cf1f17ca311e6238f0709f6220c6c6880299ef211427d8850988f3c7c5078f06986322a47e9927a983f06242d18d010b622bfe57f87f5169b1fa410487ea95ff3bec2ae8863169a21422aec55d09f621145a688568abb157460f88468abb157457f8e9916ab40a442b4aff8f9e08243e6455d8086105424fc2e90f8506266808ce7031207a424f85bd0086157457f8899110a21242eb84fb1d3243dc5aa8c310fa12bfe22980430bfa221c4258c551d321f4c5668809186201bc4368463098a24cc57f887a986313a4174922d24f1157624f8d01031207a4673855d1132221400084fb16aa3ebc7af84db1bb240ea5aac5d7082915762de81e90aee17f43f788870d763154000845316aa01bc4368463098a24cc43d8cfd08ce00ec23c8f5f0706208433882650ca615741f14b55800217f43f781e9024a1f4c6d7887b09b63d7c2b3cb410e49127e0c48ce719ee17f468b41e990b617f442e418999ce34048c888a110be226c44484fb09a6159c0c485c91fa63d1c2fd892306661aec35b851303d2127c6da903a8313159c06085fb0b7a062449182d706661aec35b82990292127c291807b188d06268c88d0110be16f43f8803b19ce159c269884d02b20b0c1cf818911ae349c62448d79c8e396a0c4c18911110e7e1cf82d11015159e67388230ace235c0e0917291af222427d87f10b7a35522b3c89b1a02217c673888909f6228429a85770d7600042b387f10b7a3bec4498b5510de396461887248acf000419f889b0ce2228429a86050c0e217c8c8877119ce00ec0d082b11b2a21f446b85670bbe256c196815b03b1235e037866109b63d7c405456790be0004450889b0a6a365443e867119ce222427d88d708c621bc26d8f5f0acd340668085af19ce222427d85bb1aab3f4c79d4d3992460b5c19986bb09be1adc623829900f6042a680c5bb0b5e339c6808d17912208244434d018b7616bc67385fd19ef223c104888499cf227c45485fd114932e676f867a9967168c7d34cab8b66281264bc84b109a3a443fd4c7389b6168c2dd80ba8e1709f40c7870b04f5090e32a8850843b186c3128207043a090a631c515108931761cd85bb18af13948dd4c1f84122112496c4d301e224b433c884e925b168c60f80e3125a0dec61cccc70aaa15440b686271629307e3f0885107b221345f885fb1096175c8264bf1909a114c26987e1007634e464e492d89a61f8401d80e324b624b42d187e123fa15c431381971736154a5c7c3950aad2c5e3ee88151c12204a548cd0109c2037475e84a494a3240c5134a1589c6247435484a6942324d44068eff142124d617987f7126a1efc3fd8a150ffa460c4058803101e28a627d8e98942b16bc3bd86930ffe12bc26f88011902369249ac2f30f7e1fdc50a880323e224d451487fd182a37dc4004a298f7e1fec50a87ff099a24d440182f309f236cc4058a1b8b6a1ae43474935942a47c440187ff00de1efc4028a1b0ffa133449a4a1b85e6286c40084df1451286e50a91f110061fdc6fb87be942b1f6c3fb82f30ff643ec50a8a1b09ca28a640286930b82202c824880294371fdc3ed87fb21f60bcc50a88070f7e1ff48b0880109b61a4c34886b90b91285640381a10f7e1dac3fe858b0076458440089430b6a29ec4054a11a03a46624d9c31100de2fb4188886d1bf6221a018c1ab0061269e0c581f692f339344e58f7292772d6c82383a1090d24e63b180009213218c62b87d8906f003448f482f8fd6) (ReplayFast.packedGroup 6 0x41543ed428f851e179441c818906261cbc2e985d71df6437c436472f851e0c4c20a85e48627179441c807f03d21e2c8a98efb1aea0c4c4718ac4862735d44b1428f851e0cfc2f2807f03d220e461d872f0f163bec1898a350cba28de44187cf08c22072189cc5509f618042ff88830cba090427d85090a0e1e8438f876110361a7418986cd146e1b5251ac8390bca39744c98a0f0fa5264e2308919941e221a397c5e500de2fac397443f887e1d5c46fc5d717ba1f32397c33f1f410a3e2f2833f00fe07a40c485fb0e5e0ce419d800b1b2234ac147877b0bdd1cbe0f4807f0bf606242f2856d0ade2bac03683c1036e00cc4a588df0f161cba46fc5e500de2fac79345e580fe077c0f48839031217944528d33027241f4128877b1c2e0b4470d87f5101e31746c6889684a304e43ec84bd04a11eae1188c0a8bcb1794232888c8bcb17ec0f481df00fe209c94486730bca32741d4878b228a12423c5c4e50cd1179645281df251222340f4807f0bca1dec272878b097a1f640e382e91e111e2e413878b04d63c2486c8a348bcb223441388730bca1e2e40791531e591796413826b1b4e3c2486c87d887c322044328b5710ed01fe03f81891072077c1f0885518d2210c2f288010f163a643e545e59086340444043e191be17ec0c4883903d2077c2f287ab07c222944318827111a4a2472084b90ce61e2c48c8f09157e360c439478b85d232c43c543e18f5620e40f485e507c2217442b85d717ba01bc3308d8301de1ff21f0c83903d201fc0ef89930f5647441f0878a9327211441f8cf71bb11eae46f807f1072179483089930f5621124c9c83900fe077c4c98a5d90c64a247e849938bca264c4c0c9811035264e41c807f0bca237c3d5906091bf01fc41c81e903be179432181cf2456237c2328845111a0f844c0c7cd125b2a4c41843e1910e175c42b84531b060f843f448df90f622046348a0e906b21543e58993108517960ef85e510721e2e1c5878b106a221c6ec887a906b0e2c0378a0f11023764446478b90ba214c5a788628bcb01fc0ef818907da179441f87c710aa215c43184bd02b226022f2c07f0bf606240f483ed0a02077c41c878b0bca1f2c3e687ab8972491a3c5c07f0f8a20e403f87e10b3a212c0f485fb17e22bfc77d8be48bcb134c41c84530bf607a428081df02b217943f387e90e87145429645e59072134c22981e90bf600ec6528efb07c117662ce8be087db0b74658407f83be062403f82218d7641a452f407f83d223f40c481e920a6077c41c807f04420b5c2fd856f193a0b8c2998f1700f61d2c2a985d320a60fb43df87cd20aa1f62299c55502da331a1f6c2e305ae17ec2b78197067e0fb442a8cbf17be1ff21f6c6bb123a12bc2fd8c9d0752114c1f68c3d0fcd0fb62fd856f032e0fb43ee8bdf0fb50fb622983a9187908860c48a5e80ff01fc41c82210fa61f3c29985d50f561f62110c07f03be20e40c483ed0fde1fac2ea82210fd219945ee87f480ff27b40c4911100fd0fb64f681e9107206242fd803b08a6134c5f042218d764444699868d1002200c3fb8c81095e2b9a0efc18903be0fb40f481df0bb20bbc0c482d71576088417682e3107201bc3c5800700021b2423c45d98312297c0ef42218312077c11083ed8d76335a110c5fb031207a40ef856f14be0b8c1f641df83d2077c1108189135217ec69d89430716494c0c481df12860e2c67e42218312077c4a189a90d26137c77d8839095e0e2c03782210f92210474c885284431a6c52141df83be07a40c485fb0e8608842b3c3ed0add08863a181df071617942b381e90bf63bec41a85d90442237c828864e91bf21cc57788408bb32f142ec48358e863bec2b38be510711d0e0ef85e51072159c0f481890bf6237c17382d1071632743a1856f0e9608b441a86a9093a1a3241ac56f032e000469d82e705a20a8435b8689106a129c061892c91bf0b9c2f2883903d23a2457f472f9e3e36fa2aecc9710a1077e0c48cd703be1aa447f41df83d206242fd926d000215bc0cb88df19ae179441c85670542030c14981df1f0a06ac179892d136621443f0872f0bae15724d9c285104e206c5148814850b0c84142492d8f82420c142c2650509077e26d81e9031217ec936800111be15bc66b85e50ace20e45c0848709ee10ac28883a121ca154c0ef88350fb21f143e0804d0f7920d6397906d249d1cbe41f87e10b3a24b20dac1b5203d17962fd81e905e20ba42b3818924da20e42f287e10e5e311a2f2c5fb03d20bc41748567031249b441c85e5101e1fd46c688970e5f32742b783cf142a03747e3901e8db731c400045e58ace20e42eb82e905e207a474682a11f1e179454b8e970fb5179600083212441159e42588870ace0ba452e88a48acf159c4528c551fad159e3e9883910960b4417387ef0482479c6ac41e999ce20e40c48d1703d220d48888faf000107a641c8d17031217f42b38b4d00de07a48888f2683d320e42fe81890ace2d3436d8d170e5e43642f281e88e5f20e42fe8c310312159c5a68fb513661c94887872f13192d36658812505e20b747da45e5969a2d5c2718f790bc91cbe5a684eb10b9159e41c85fd0fa6345c2b38c311d3221740c48ba91a4e1c9439784e522da26347da4d279072159c68b8acd1861159e41c8d17031244442b38000906b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x387c8a6877d20ba1e7476581c50f1118863c2806100c6011c0328045009200dc39384af1e3a1e241528671034218848608e1f0efa28fc3ce462180c2018c0238065008a012401b8727095e3c743c481a10f0a0a9404280810f2a162c0ec461f86921e4430f84af1679187e1a487910c420dbc30f46218b82444230fc06100c6011c0328045009200dc39391290a6215fc1a487910f2a403c0cf8799001a270a1a4c1c1067e356c3c2834905420b0c3be90d500861f0c3cc87a10c3e37ea1a4c3490c3f0c143c644b38106021c25784e5071614ba1f2c2d118410f8e3ce84b3201d04162eb8620806f011c024806100c601940228105225200dc3da859519fa041401b87b5008e0124030806300ca011489485950cae19ec1628d2f0f210756695879c806f011c024806100c601940228105225200dc0b881d503b616442cb87b10f2a1ee41f18b8b19161e74695879887c71ee435f8d270f22356c3c241d5808e01940248063008a018439581052252021404381d50aee16a43d8807f0baa187a0eac2a1008e0124030806300ca0114082912903aa16448c187b083ab00dc0b88085010207540cb82a10d2612bc08281c10102021c2b8913b07520f8c3ca877b0d961df415e82b105861e143c48ae70f210416082879507ca1ed44ae87b100fe16746b1495d87ca25743da4d8b8f223586188834892bb1ee42d18083010e2d7c3d084af122313ec29743e5820a1e542cf83e51ac11e9e32a87b887cb04143ca803705420afc15982c505921e143c487910efa061c4c18de7156e037c7fe800b0f3a453c25f8e390f71041601b810512220f92293c60919390f962d28171010e0f943da878b0f3211143ce8abf0f410f963d885a50b3602140408571032e0752082c3c7020a1e643ce8083010e1e8427c85150962149a082c1050f62021404387770ba60f946cc87b487cb04143d883c5006e05c42cd80850102076c0ea82a105660b140cb87890f220cbc14b41058782169401b81c1020a1ed4071878b0c1215bc299816d0a9e25748e68190820b0f943bb85050f720e6c1e3879d0782169401b81c113b205b466380ad090e041425787a687cb1e643dc80370dee0f046d28785031e061c02f80ad1a26041615082c504f60c643c84037808e01940248063008a01843958d8b0f0a04143da87b9006e0f943d24da5857e344a1f2c1050f6a362c3c282bf0cb61ee44d787b10b4215541f2859f0f2a0e6c689879887cb0dec08287b51b161e1415f865b135e1ec4042808103b2065c1f289d90f290f96040808709a20f9268bc65b1a2d04163dc8d8b0f0a011c032804900c60114030872b020a19845ee87a09b3301fc3104d2b896234aa6adc311056e0d22082c06500c6018402480450ba6356c0824d8b9b161ed46cc87b11a4e1ee26ccc04700ca0124031804500c21cac30c807f010a021c3108d630ba617542bb85530f49362e023804900c2018c03280451b3244a43dc86551b1638526ccc7b91b1638e49068c209b17362c1628d94997f132c26b8cbe9b2b339c3c84d8b8cea02146b085770b2a1e9478d8c2105c20b3c3c887890f7231c43c64d61951a1ee26aac00d0d3534be7798ce7898e134426a84bb0f321e54673877c9a57140c69b4d2780ca018c0308049008a011c1b880e30cba44a268bc2bf135d33f63c282bf1ac1339e755879c999b131426984b90f321df46e5879c997f1e6405b877c997719546664ca585e202dc6ce8dd3090e425465d4a618bc2298264bc5bd18b5236e3ba873111b531562dc8cfe988f0b5419989e70d6e183c7ef4c3d873a42925f3c2ed17cd30c6135870f0fba0a9c3de4bf1908a348c40d44198b5a33fa20bc419082e1a8a5f2ca1d0e1a1baa5f0c4e517ad2d8e1c68e4d090d2d6e240847b0e15113622685170a490ff626c8d671a9e121c619803f00e2017c1df83fc969f16647ea41518a3205425a6c2bb0cf52c066f28fa305312bfe055848695cf0cbc76c4ac5873210124c9cbeb1291258e57e8e7487fb109c1fe40c5818a024a49dc5051e21237e05b870a9073252400046db812e191a2f2cd4301c62cfc179443f82922d6c7ba43f189b62cfc58042ab89b63864254814912750a3e1f8850e844f12e45b140cb8b760e6c4a1810d1c05031e06580c711b507a62808a05044e45fa0efc07b1e2d01fe0ef828f11020a3c0ef887b00fe07a441c81890bae10fc42182ab103234a4168877b082910fe35d91110002322c347880110ca450c15087970f950fa602680008557077c147884307d21f9c155883904821b6a1f4c1df051e20e403f884310f6175c1f4916d08290fa66808800851f0a3c2f2807f03d220e40c48abb087e0b9c4c983e9103613ec72e43e9831207a403f85e5051e10fc173899305e220e446f83e917ba258a4c9c06f0f163c7a46fc8df132613ec680880291bf237c3e9443f831207a403f828f157617940ef88390ef601bc0e78beb21b2397421f851513261f3255dc23122711cbe5f58a0e851f179403f828f0e5e0fa60f48839031217ec2e985d71df6212c64e92350d760fa43464a359a66212a397c5e5051e01fc0f481890e5e258e42286bb222200046458d2f10051cbe20a8c8b0f161aec189ccd1108d0a3e2f2807f03d220e414787ef0fd2145427d83130fba04e45a987bc8627175c23087bd22a6) (ReplayFast.packedGroup 6 0x126e1f187750ec21b2c2c087710d7a126a365c3e30eea196c3658b4d0ea11b2e35e877107c61dd432d83490eba19ec5548b4f17ee0aa415f87590eaa1cf43a4852b0e8118962df8b36899f12bc26885770eb212ce59b875487c70f8c3b286b90ec21de4104877086c711041b183d287c70f8c3a286bb0ec2126e3bc866b0ea10f8e1f18741005a00a435c86bb0ee21d442c2849b196a1cf224dc3e30e821ae43b8858506921d7484387550086372c3ac84c51a7911ce39e8b310e9110e6667875087c71de435d87610ea213ec8708acd0e8909be246826e86931d84232866f005600bc28a849a84df12d46e241db8af625ea0eac97b0ec9041615f81d6810f16941e3897307f610e47a240859152202c618925c81073cd442a84cb10c901962bb85511169018e2e28cfe80c3430c21a863a809315541ba88fa808f13ec5a9404594a609ba00cc037003200a4367403781061df4042879d00c2018c0238065008a0124082872703b61ed401b87810f4243648568794810702143ce8083010e0752042c7b9006e1e040ed87b5010a0b9c3c282a10692362a042c1db0f6a00dc3c0808500ca018c0308049008a011c1f18943179a15dc2de85c30f721e548948a610f610f8e3cc87a109f20f8c259879487c7076c3da8037179a1e021a4c06100c6011c03280450092041439381db0f6a00dc3c082ed0dea1aec8948bd90f2a15f44a08799070a13146bb4105820a1ee20eac3e312ed04161a4879103b61ed40ea9183020907560ed87b5006e1e0415082e71ac21e12082c7b103b61ed401b87810b6204142398799099e1e544b981d4899f1e8427d87b1020a11cc3cc84b38106021c262852e88e7076c3da87a1006e1e042d88d8312861df43ce84610a021e22082c08500ca018c0308049008a021c02385fb020a1caa1a4c1db0f6a00dc47e878083b7011c024806100c6019402283492252195c0ed847315da1e62239c047009201840318065008a0d2489484730b261e542bd87a90cae1d0c3ce83c70aee13641a59009096511ce023804900c2018c0328045069244a432b86248693076c1a487850cb619f43d287b10f1a16643ca84cf0f5212bc239877d0f4e1e7425a86ca8f4f0f1c548478d86921e1432d862583b619ea267c3490f0a196c3d286250f6111ce01b87810b7e12bc2678b370f310d263d287b10cea00dc3c0806500c601840248045008e0d243c882df0f4e12cc2398795006a3c6c312872688e700dc3c0818d197e09f21a4c3490f1211cc190878c8f4b00dc3c085b90f7219543dd87430f321e743d28ea90f291f0e26c92328f77076c68947a589a212ca3a1c4bb09651b2e33487988b1b09542c6462583b6234a310c5bf118d163617589f288e7076c5b743498b1a00dc3c08349095e135426884bb0efa1e54239879c86930d2431087848b1b0d243c2865b0b1a12ca310c65b0965187e1c68c3316c5163601b878109761344263879d0f2a1e64804852b81be33544878ccb08820cba259c1db0cf90d261a481db0d0215dc01b8781059a0d240ed867d0cae316c3d243e38a2a1e821dcc2cd21a10d26804834909761e721a4c4af006e1e041668ce709a20ee20edc0370f020a840ed8791058e0abc3be8789069212bc25d84d10f3a0ee60b487948693076c3c882af0f120aec3c282c70efa0d243ce8b31143a0ce44df8ccb071634da1a4c7a10106021c3a141db8f720d243d882a1006e1e041dc878505820aa43be878903b63b7425784bb09a2131c3ce87950f32037c4e788d5007a0efc4f443b9806e1e041a487b119ce30343d2818d05423b742bb8c2086931ee41a4878505521e2432d80370f02095435e8d8f1cce1e821a4c7a119ce1ee427d8d3683b700dc3c0858d0b021e9461f87a8838b093c7be408180de19ea01bc7b901021ed432a806100c6011c0328045009200dc39385890cf63bcc15f82c51b2a1e120a1c4e919960ee40a1812a81031ee4040879d0f42020c04384fb0a2a14aa040c1db0f0a07043d084fb01020d2469b40818f4213ec04081c50f620184031804700ca01140248c15177244a2040c1db0f0a0184031804700ca011402480370e4e07143d88585010a020415082d103b206843c443498f2a010c66641db8382076c3ca81c50f620184031804700ca011402480370e4e16143658789069212cc30f879907c6248c221461f838a1ec40308063008e01940228049006e1c9c2c281db0f2a187c3ce84b9201d187e0308063008e01940228049006e1c9c0e287b10b0a1b2c3c484b303b60d2404180871f6e3324241851309ee14aa259c06100c6011c0328045009200dc39381c50f6216140ed83490f2a09ac041877d09661e642698d77143e4092259c0a11af50d2601b8081010612bc81284e309b61df43cc82bd1711076e25981c50f620d243d285bb00c2018c0238065008a012401b87270b0a076c0b887b1010a021c31285d30aa5076e0e287b106921e942dd806100c6011c0328045009200dc393858503b60a84349434980c2018c0238065008a012401b87bb0e4d07161a487910d7e0184031804700ca011402480370e4e020c30f87850c4207143ca858b1aee40941bd8c8307e21df43cc80a113e11b2e0308063008e01940228049006e1c9c0428081054a42120e2c06100c6011c0328045009200dc39385c12182)) (q (ReplayFast.packedGroup 6 0x1d1409c874103aa1d743ac80570eea05a43b481db08721d54263849303a61d92249c3c71a76169430985711cda23d221cc1d50eba04e43a083e30e8a076c21c875883b7015c3ba81db058a0ccc3a8443980ae244c3ba43e382721d043ac80570eea0afc68987788547244c3aa413983aa1d743ac80570eea05a43b48029005604e43a284c705461d5448a826f0e7a3dfc6b642a3854604e43a281690ed21d6403780570eea0a143b886090b261d946f587490f061de2151c06f0eb2015c3ba84c702721d140ea875d02d21da4547873d069e37a43a4428580ae2d3c3ba413982d21da40ea875d027224543a480570eea09bc39e82b500de24da137c5b3078e13841a541398eb209bc3b0846300de015c3ba8755099604e4238426f89f21d820eac75900ae1dd401c826e827305a43b4837b070a2c143b2405780ae1d440b4876903aa1d542d791110d761d843a28c8b0eb2338439e82ef250d015e0ea875500ae1d740b48769005a00ac09c87490ce60a1439e91530e8a0974151828a853b00ac57a8760850b00a40158159055a12f407d4139850a1d640b4876903aa1d542d780570eba00a401584b102721d148a9873d199e2aec3a04139850a1d640ea875502d21da40158a4f02721cf2142c1690ed207543aa85af00ae1d74014802b1c2e0fb43a0873d097a333a0eac0570eba00ac01784b909261d8202bc1690ed200a401781d50eca0a7467d875507c61cf402b87410b2e10e41428758887310e43a883e30e7a015c3a082c302d21da414e8cfb0eaa07543b28597005a00a426d896b0965015e21c83e30e7a05a43b4829d19f61d54014802b240a16c41a9874519ae423c02b8758887305a43b4829d128a05a43b4829d19f61d540ea8765005200bc3a08597087212bc26d8d0f0eb110e60b48769053a33ec3aa81d50eca165c1f1873d12ca1d1415e8ad687c705a43b4829d19f61d540ea87651d1a138c55a87490e8a10e43a082a507c510e62d8909087c7165c56b429d83aa1d943bc865d02d21da414e87710d7e0dc43a887450cd61d8214ec1d50eca1de42f0865d17ba1d82142c4cd1a1d07560ea828505ae1d440b487691d1a1cf414e87410b4611143aa802900560d262698cce850b1de43a4828503aa05a43b485a306921ae43048cd70acd0d263a48761050a1d1433087710d921db2142c1d5054200b401582e30ea20a143a641d58ec205a43b48d430b4626a439e89430eb201bc2578c150eaa075427c846302d21da467084710e8a0dec0718b050ee216743a041d5982a05a43b48d43095e34f48c1877082d30d243ae81d502d20f8c33887491a061cf424d8ca722021d543a084d30b1610e434785b51a7a1dc221cc16903aa0d243ae849b194e1d541f186710e9244043a08d030e7a134c014802b05ae10e224dc16907c619c43a4876509361d042bf84cf05420b4456b8744899f05a43b083490eba07544a086910eb2137c27c92230ea9126e0b483e303aa0d243ae86710e92340c0178cef05b643fc3b88941222e1d542298b470eb10f8e0b481d506921d741f1849b0eca15f42bf875521f21d0224dc3490eba05a40ea83e30aee335c3ac80290056329c347868d0eaa0a8425784e30b161cf43a08a771ada1d121f1d0070a6a1db20b4c77502d219543bc41698eea00e41a4875d02d20f8c39e84cf093614dc3a4802d00560a2c132874c8a6f0b5419986ea89370d243ae849b0e820acc15f87490a6e1d1224dc3490eba07543b685350072126c3a482a90e8a00d437a91a1200d126e06f849b188d133e1f1873d0eea0d243ae8751099e0abc16287490e8210ec3aa87790c73161c2688edc899f1dd45908765216219f4267867a87c71dd40b483e3126d11ce28f863887c703c415a82c1058e0b243a487450ea237443a041698ee205a439e84d511c905a61a4875d02d21d0494682bf058a0acc3a287510a6e1d220b4c77107c61d542c083490eba138433d82a108e61d2406f84a702d2126e0468a5288e719ec46c82a90ea200d43a243e3969e1dc20edc2c9056611ca0eac6af03aa076c24d874507c61dd41a4875d15521d64755873d0ef213548d146af83aa1b3c1f187750eaa134469e41d58d9e0f8c3ba8039005a00bc0ea83e30eea076c3b887790caa1b3c24d87450e561c9c3aa86af031e1d0c365838f07320e6c02f8fed153237e447946cb89361d143578187031e1c9c3aa81db0dea1b3c1f1877506921b2c3ae474389361d143578187031e1c9c3aa81db0dea1b3c1f1877506921d7471983990d970ff455987588d5f1c9c3aa81db09361d1435786ca8e570f8c3ba87710ef2195436785b71faa1d52365c49b0e8a0f8c3ba87790caa1b3c13c82a10d951c9e1f187750ef219543678fd48deb0b7c49585b9031a0c641c346cf83b6126c3a283e30eea15dc2c085870b1215ec3b887550e821d940c682df12561abe71985ed17e5076e0ed8778896729ec3b841db87c61dd401c802d005e076c259875109361d141f1877506921d743b286af05420b1c157873d1a0e1d22357c4b30d5e1d62365c3e30cf61dd2357c3e321621dd2259c3e30eea195424d874506921d743578b2109661d9226bc029005606341dc903d11ce1d5404b873d09ae03e2357c7510eea0b1c157873d0e922cc43578cca89670f8c3ba867b0cfa15dc2c384af0965) (q (ReplayFast.packedGroup 6 0x56a04cc1a100760ac40eb81d90346081c04c40c78a622dea01bc03711b500a60148037018d087601b821c884700dc0148d84883f00a432c4099805200dc04c43ab806e0eaa1fdc03724250f7e0148037089d0f1601b802916f108fe0148037047d056e014815a860f00dc0148306874b00a467a436180521b1a14ec0290d850a0601480370db1091e01b80290da901a6014803700d1064e01b86cc826f318c4214117a312334c3f54101911a225c43187d910e6118c4e884cd173103ae4868d87067603aa043c81d0fba270c40a40819f0e20ea032cef7052d00be347869109be1722015c1371d5600ac04080651c6600d401581371d56040437b813709c200d40158eab00ca38cc0808399010e00bc2cd858911350406180806f020219ec03785f112522532080c5cf053902a635e8fbc80cb0b8413c80a900ba04dc755806f005600d417086750202064c3d38399050a0efc1bc86f708460192080c1371d5600ac01a818702da040414e83c70d6215d2080c187026e3aac03784e1005600d425283c7238d02a609b836105c2040452983350152058c02f82470d520d9a054ca53066a147c2708eab006a0b841b483650d7a091c20f805f0166045c14084a307f60e9484d838f01510e9659381928203138475582e1094a376c5d584a70786407c005909b13ce0e9420f8405020209ea1b0c577026e3aac037802b0cf50a8e71d805e853b01bc8e340a98152407c08b41dba03e129a032c0650cf504de01581db026d0a16054827a8457411443e41db816e139c7298169924a38ca09cc6750cfa26c445841378cea22bc945405780de015c082c7e7135e21f202bc06f011e19ec3f2859b10dd00ae0828e5300560acc40b84c700de015a082c02b05660c0441386551252206a02bcab31c2a15dc2cd881d03aa208a015c03500561f94263805705c209ec04b803500561f9403787e9247e1be202bc02b005f00d43fa83010fca01bc6d4402b806a139c05b8e53060238cc3fa83970caa373c245402980ae1dd41158751005204140ed802b0e920acc15a8741006a1cf2015c13903b604dc08282a10052015c3ba87790caa08ac3a881690ed200ac39e82c90e8201cc61f824b0eca377c3b8402b83b604e409b802900ae1dd41158751007200ac0178eab0eba1d84232849683b70414150802904561d4402b877502d21da43a282bf05521d043a485b3036239f209bc0570eea04dc25d875c826f04e4082802904561d4402b877502d21da426a873d1d560a746728c7a820b04143a080570eea1de432a867d09aa0a7439e4105826e00a402b87750ef219542ca87651a3610e2014c0570eea1de432a822b0ea204e40b487690eaa00a4142874500e61d042cf81db00ae1dd43aa81690ed200a4115875102720a143a280730e82167c08287710ef2195415082c905661cf43a4906518da17dc74083c4850b0a8c082877104561d44142874104aa05a43b485ad00ae1dd401c83610082281c3964361820a1dc40b4876900ae1dd43aa82a3026e164c3b2822b0ea20a143a08039017a1cb2151c1050ee208ac3a882850e8205a43b480570eea0aa473f8748850b1d5402b87750ef219542cf82bf03b7134433f413780ae1dd45468778820b015c22f87748053015c3ba87790caa1d541428028805b063c5ad855680531dc401487550eca015c074877480531d5402b877502d21da4014802f0b4233a42a8837b09a200b43068137020a11241ef4105827205a43b485a10aa20e54674870304561d4423d86330c6e0a8c12a836100be2a640c8402d8eaa076c09c81690ed216842a8839519d21c0c115875100f2331423d8137005a1d140828f10805b05c41158751027204dc01687410316017c082c15f020911ee0b487690b4208ac3a886091df104de0b88183030e1d040168744820b02bc0728136805b015c3ba802d0052167c08241db827205a43b485a10aa2120423d81db09361d520edc22b0ea204e402b877505421c2c3a282bf05821d040ed873c8937015c3ba84d112a61de2151c0570eea13440b487690b42438c0c587450e820afc151445f8eaa13442cc8d3c887304e43ae81690ed21694754429d80ae1dd40b4876909760a72115c0570eea00e41158749055e00ac22f874c87c70abc4d7429d8eba134413787548457015c3ba829d0eba05a43b4822b09a213543aa8ce50e7908ae1158741005200ac1f18ccf0e790f8e02b8775053a1d741158741058a05a43b48ce507c50a7602b8775007212ec14e43e3936e1d52151c057136e1dd2115c1690ed20a8c2d3822b0e7a0b641a78c5b0eba1d1402b88f90ee908ae15180570eea0b1c11584c30272015c3ba89a109ae1d12115c0570eea0b1c0b487690eba08ac16687450cb624da151c0570eea1d9415187550b26195c0b4876907c625c45a6874487c7015c3ba82a30eaa164c32b83e315621cf21f1c0570eea037c1e2c9850eb90a8e02b87750cae05a43b481b10b660a8c1f183c508721cf416c8a0d160110e63ae80570eea0b1c56c43e382d21da42d988d0854705a448a876883b705a43b485ad00ae1dd405e874905521d140c68b64817b16b40d88381017a3a4c30641d58dee438c7f641398eb2015c3ba81390e82076c3a482b3054607543ae81690ed21d6409c874100ae1dd426388e90ee2166c47b41db87c6) (ReplayFast.packedGroup 6 0x1e6c306824d0c6d0fa6037870321c6017c05c86e5091204a427989fd1666128404a4387868615dc03786430bbe1364257887f074a23b20fbc52703da3c0c2bb806f031a30640fb42339eb214420fbc52703da3c0c1a187d7104a15dc037804103ee3cdc427823310fe368c41d42339e0615dc03e806f160a0e540c683db0206438c1c389c5040a002c208896283ef07b4293857706863c0c86782df109e063441d882506420a8431f8c7104661d9c0fb43db80de02e41c341ed87d2438429383e90e4201bc08886610aee190c31f87fb0f7e07b40ac8b5f095e139426d87fd1002320429683db092107b61f485270e4201bc08886610f7e1fec40184fb03da200425e872a83db198403785771016044426d89430e7a1ff41cd8d4f0f8607b239ec661100613ec3df8e990ff51cae03781110f7e056464085288e4301bc08886610aee190c1768bd117ce1dac4a184af0bba1ff440587bf0b06201c39087f70e562002390c2ed246d177608882ed0ed601045fc84c3214644221f4c5270cc215dc03783e9095e139426d84e90e421cb488885dc8e5b190c48b914d10021efc3fb872b990223b2390c06f07d213a427285270cc20d0c39585dd0e5a1f8c39087f08e5b01bc27484db09ca12bc2bb86430c7e1cb483d86ab1296030c39e859d24a11cf6257806f0c7e2dd457a88548e5b1cb42ce906110a91cb65e487d48e5701bc26d84e50cc215dc35c872b0fb61ff42c5880721b6182429991fd072a266a395c4e909b613942bb80e320f61cac3de87e70fd211843ee472b8df21c9c2c587c716ea118440a47278fa22214230881e8df321542c588788ab320fc2ce884c83bf01bc2a88553072a061c64f8b3303be1d2a1f4c5770d26149c330855914aa17744c682e905c61be439087e3102a0fa441f47218b3a114c3f087bd0fd2056426989108df31f5442688230de32a4c00046e580de30cc49d45dd8fb61ff42ce880a8ab315dc2ef45278aee0d0c03788ab0a4e227c2ee86e50ab21fd42c58b3710c515662bb8693113e17740378b5f1152160c431839b090630cc0f6c511073610bc21381ed0ab11b961a188ab0a4e227c03784e509b613a443188811fde1f642c585830fea22a48498bbd104d17760378f1f112e15e42be857f1fa6218c3fa84e50cd9149e1a188ab00de149c78f88970bba139443185970b1e1fd47cf8fd28bbb3c7c2bb8b9f18562d7c7e94527868622ac2bb85dd0a4e1b5603783431156203c36a8be702221b92108c211134d1b964288343115649bc413907d146620f236cc48d14b91b56037811109ca136c4408677115223f452e4677a3061ae4304882d23fa10d493845278bba203c2bb806f0fea19dc27284db10c6436c2ce853311520e54293806f09ca13a43ec84db07a201ec36a81bb1a461ae44cd46d5832e22040db8bdf104d19de2bb8b5f0ced064602c9203041a0e1a00bcce923fa15bc0b681911f0a083490181ef002e129a366c91d00de141431380b5015e15bc0db85e48cef1fd403788a90b3a19a443145dd8aee01bc07188a909861fd42ce886309ca177a261c18d173e0b9c7358b04868701bc31f86750caa195c77f88970986218c2ee85770cee167c2cc85870fea22a444f818d0d5e33a4413850500e602e4428854904fe010441e830106420d0c11981f7032e1cca2eec6550bba1f6436688270986218c26882b50d01177632a86cd104e195c44b86751dfe01bc05b86d505420acc2ee827c8dab195426186cf9646218a366c6550986218c2688657112e19d477f806f05a6214436780b7207a1b32367c85109a22db2366c9dd0fe91b2e05b82cf09ba1c2a363c609075247f2357c5b91cad0b4e33a8eff0caa195c44b806f059631b41ff82d30d5e19d477f86550cae225c03782cb18da0ffc169839d091213dc81e8bcf0fb2359c944918e87ff0ffc77542d380de195432b88970cea3bfc05b839d0666364c0c68f990aae2cb41698fe68d5f01bc1658c6d0a0a05cc81e8d1d1cb61abc71984890e06109c7b681bc8d5f1abc03746c380b2016c03784871fda13ca357c39d1c6643cc02f465986721bc22b8cb2d0911152e05c8f308987130c32a8657112e01bc1cd86751dfe15c42ef85770a9616fc2fb80b704fe2cb424545f78fb2135433c45df966e01ba2b8c6550986195c44b806f073619d477f84af09b2139c9448571182e0ee43fa86790b3622a424480b90a0917760c687f48ae3195403784d92512220427384c309ee11f459685710caa41f439045718cea3bfc68e8c168acf1fd46e08826898719540378657112e1ddc44f86751dfe135c3fa8589073615c402e85dd030e0ff44408567016e1f6426186788acf195433a8eff00de195c44b84d707361ddc44f87f50b12159c24345dd8caa01bc32b88970736155a2b8c6550cae225c037839b0aae19540378657112e1ddc44f86751dfe135c3fa85890736063c02f8c330acf12bc273867889af06342df8558877f0efc64d44cf938a1834575800a899b16643fe44b38caa2232251c7d1098621e224dce0f12a5125e35e8afa89031a6c6af847b8bbe17740c943a590fe1454445423f98ee222c2eb861900fa1cc45d9845310c23bbc1d2823f0fe6213c5a0880d05be4344104889488bf31ec3f990411049076e26e81da889f2004232880288931b944354439840e)))) (q (q (ReplayFast.packedGroup 6 0x114c354807f1c320ea41ee435780de136c1ab8111194a3c7a1abc01700de03bc78f806f024a01bc00b80ef06ae3d0c330871c86af01bc26d8407033a06d648e86a7008a28540da8b14828b005c03784db028a448407792651e3d051603784db028a170c5af4145802e01bc26d814504ee0ea470882ab8eba1e0c01b86410c7e29343ac427780de136c25482ab087e12920a2c06f01eb136c932401780de136c2088e65008609dc07a8d230b6a26344a1835d0f1a1e4401d84d306ae005c28780c3199e1e7200bc06f0b6a250c1ab8395073a136c4c68e65099e27140738bbb0df63d142538bbf0ad6051404a86cd002d0d5e03785b519ae136c4c68e651872130213bc06f0286320c16e835681eb01bc26d84111cca00dc07a82d71a8a09dc1ae878d0f2202ec1bd8fb908a60a3213bc06f05ae250c26d84070f121c2c05c80e702ca0ffc1ce8483085e155c0c38277017e326c1e48e710016361c1118f8281eb10442ae84f70f3201bc26d8795051a4644426885f05a21e2438581590076134c061809701e91e562ae84f70f2a1e343c88e990f3b214433087fa8f2b01fc208855d09ee1e6403784db05a226344b38d450d5238641d487948f3301bc26d8e650f7a1f8c3f88e990fc1157603784db0822399401b863f0aba0b444b38d450d5238641d487990fe21fbc56187ec8f3301bc26d855d12ce1aa470c83a900fe0b44208898d1a8a2e0468c80710f2a4644426885f02b20b0c01d84d311ad1e563ca8863107e20a46514795806e190431f8e090abe21223c8c7d90cc21efa3c6c8630cc21ff22aec06f09b61044732828d06ba00dc03f80010e9a157470488628f0b05648a544118f0a10444318fd3006e3bec3c644119e3e01bc3c28fd309b61e2406f8967131a00dc3b68353124610423c6c07f14751db632e8f1f006e18fc3ac86ab1b0e065c3b6478580de136c78f8789018626342d4819f24ee1d7402181430f0a19743e78859108e0d2601d83488f13129c486894b0952052c572478580de136c3ec886310a241f401d84d305863eca3c1c81d0cba209a3c0d0ad10311df640d8daf09f6206474c84db1ebe204a3bcc6430fb2227c431888125122dca395c66109f61cac3fd47758c861dc644f886311024a2450c476f817e31223b6c8910ed306245d1476780e21a2c5944765885635a4155476197022dc404b8ce30a1d1d0e32186610f7e1d0c400475d8fea19743f547518c8200dc3a8475b8cba1f3a3acc88f0cba227a3aac8090e4a3bba3a8c07f1b811d363308b1f20b11d2627482e911bd1d1625e84948e8732043ab47418a2a215a39ec63f0eb51cee58b88228e43147c58846e5874a2862361cf590a2210bc2ab469980f6183c5c2463380ba35fa2efc03b03420ac401b81d68b232d4441d455980e21212208c65d10b2211c20887ea8a7f39045ae853f1c4d149e7e9865d0fd6211c0f08e8910b210462298b5d0d323bf20f0c65d103a07843e7440d911a1984401438780f601dc8ae435d8fea19843ed428d9152198440542898fd619943ed42579006199444142058f963a6442a41f7919621f20f7c277091107b626e804483d315643f040cb819631720edc4610fad072e05b8f1280fb01f42c88ba680fb1fc42bf889a806f15dc03785270cba00dc79e8f1f00fa20740b782e7128632c48b787cf0cba072a0b7c65d00fa207479e8f1f0fd605bc17487cf03b6224c4f68585111e3a240f0c1cb22dd076e78f8f3d02de01f42bb81cd8cba207432e806f05d21f3c0e588770d72335a0e5c461110505be2bb806f0d2613944f5918313d901f679e8f1f0aee01bc4c684e500fa27ac63a89ec80fb19740378577131a139442c83ed008241ec16890e91126160c4478af103d100de293857703da3c0c01b8e570a4e07b478180370aee0d0c20387f300fa21842ce858b114e2274037870321c6017c05c81cb072a05bc67481871cf6133c8ae860d00f647f40f081ef0c66095c1ae8d1c82df01bc1ca870321c6017c05c854f20ca3d6424284f3099e01dc73d8205036e05ba0e5c06f0e06438c02f80b90dca15542a88489030e2cb451e84f3099e39ec0cec3cd193501f61a181ed0a4e3c0c2bb806f033a02e44c3850500f906761a181ed00de149c2bb85df09ce1f5c26c83a5095e0e6c01b84890aa2066627b83431e062cb468e8a85109d00de29381ed1e0615dc03781f701a200dc089c4e70bbd034605b908a806f0d0c0f688610a4e3c0c03781f70aee1fcc2ce858b114e227438190e30396061c01b8551072a3fb406881df0d52076a068d11f214a1cec22e403780de07dc2bb834303da21843f9859d114e149c781858b113a438c0e5870300be010c2a788a311161034205883b00de3c0c6b3887f016e12240978825006e0c84361884e806f3c0c03780b70c8a18fc01b82a1039a044c061828c806f191431f8287051206640ce80cf01a200da0e5c7f300de3c0c05b88250c8a18fc13e883b05420b844278321060a0a1c0e5876e83ef0d0c0f688250a4e3c0c2bb806f0fae07dc3f9838710c216742c588a7113a1c0c871805f01720fa413e8f3105f10fa6781806f0e06438c02f80b9030e0fa41ca854f0822121427989c5166611744b1879b0c1a48c2208c06f030e0fa41ca854f0e06438c02f80b916b604a417c809503be271457e8b3308ba) (q (ReplayFast.packedGroup 6 0x368407b4199859631b41ff41218686005c430887f0c863bd4372411f802e3cf207ec0171e7a0d0c00b887f008e213c453806f0c8616dc1af86f71dfe2cdc7f684af0fae0e9408f88ed104903de1a18017104a1f5c79e8eff115601bc32188611b2e227438185a107d20f6c79840478686005c41d8343002e229c023832506420c8c1a180171116102c14086d31e7a3bfc41280fd023e03dc430411f8686005c44585151e7a3bfc455806f0b6e0e6c4c38b370a0a12bc27380b90fae066424440fd8686005c03788250d5e1fcc43f86cb01fa04262db8ea881fb005c1a187d710c2311401d809182b20b0c667809101f9011e1a18017111622ac182804681ef005c79e83431116190c31f8515167612e444e86c70921011e1a180170e62191417f82fd023e048410081ff0845005e037801722f2139478f8f5f002e011c2e085af00de45e478f916d0002042416880f70223404c6cf8633189d04260848fd281ef03dc00b80470b8216bc03791791e3e45b427286910d56044455e8c4f04f238fc6c381e1207d0446037801722f2011c2e0807f0b5e1d6478f84e5006e190431f8633090612141c68071030a09e41058a2e81ef005c02385c100de45e47e985af1e3e45b42728721000203dc084c783207e197441740f792ce1e2432c86a917a6361a023c01700de45e478f916d09ca1a344c6804724fe0aac1d486a90949011e037801722f23c7c272869305d226340f08bb6802f00dc0378017008e1e3478f80f7024a1e4426981090cc20444146807f163e28ea088c5b50e590426023806f01ee04943c8801711023c7c20687790b4634cc230827681ef011c084835d0f1a00dc07b828d00fe1d34704885081ef04240238f1f0f1a103400b806f24ca1ae42da84e90d1e0fd417985ed01ee04443308801215a201a088c109008e3c7c2da806f24ca13a435c868f05e60fd42f680f7002e1de207bc6090d723b145758c9901ed04260238f1f155a1e3403781110f22134c2de840d002e1cac78f86d50ef1011e01b804721c243a424a843e808f005c01b81df008e2154440916f10f6478403f916310f9011e0ef82d1008e12bc00b810923061ae483d85b5087e1d643ba823d8cba42b44414109802e00dc03f82592512042409b851503ee1fa471b88868213005c12c9289008e01bc274807f047a00dc084910706ad0a1e28a87cc84b3011c03784e900fe08f401b828704b21f643e9916323210a1e3fa87f122c61fba12cc07f008e01bc274823d095e4694143889f115222349238109802e01bc02384e903be2a2c16884072222260c0b982590b4615a4719810920950a1e01b807f008e01bc274823d095e46941ab865d0076077c1688047095e00dc14388930b4634cc1f2884d02e21e12143c07f006e28ec03f8efb0bae38242d18a34847b12bc01b834300de1c5c3e3874110c61f8c42e8b7510be13ec2eb8529074608f40a7907083bf01bc02384e9095e190c14381df102a1f1c3a088ec83bf0a1c0ef9111008e12bc00b83dd1c621e0c2d191a5103d0f7614381df05c601bc02384e9006e190c1ee84111b2e1d6424c849580fe3f4c77d8a3a87bb4444037804709d2005c01b864106de168c03f877911ba0d5e44d916311310a1e0ef9111002e20648b787e706de168c3a8887883bf01bc02384e90002005c5db81df050e1f2c5498818850f077c00b806f008e13a42578bb7050e206c7188dc90f81077e00b800100de011c2748bb703c60f7401b864122ca038c2d181df00fe37548b54287802e000403784e9176e078c1ee8001064201bc2748c3b095e1914321863f15261f3428a8dad050e12442d18a6c83c720543e38a93107d011e000801700de190c7af804706ae078c1ee926522d6130424a9060898320644218881009a1f9a24acf5f00de011c1ab801703c60f74932916b0db201fc24a84cf176a3ed224ac01700de011c1ab8f5f03c60f74932916b00fe00dc2d18dd503bd0f768b7843f09722edc32e8c8523f1078e03783570cda43845cf807f22d61d6421f8efb1c19011e00b806f05a226344b386b90d4e011c28081e3192e1db43bc404785a2259c355829901861ae403f898d1ebe005c0378043093e0f742d18779092a1f1c42a8741107e011c42b4495892a210c3f38e0910f9125632184b9092a3814267449591962a821eec0371fa61d7477d904c84b32a2c1a98c7505a2101c0378f671dd211fc0388379155e0f2c0dc90031ce2002c12c813f06c90d5e2748ca501dd05163a2849509721f1a00bc06f09b605141ab83dd002e1e443c684c101760dec1ae803b051a00dc269893089830d743c8803b1e3e0a3403784db006e168c8468f450752134c6464277904e19843fb401787ba051400b806f09b63d7c03f800104ee1cf426084cf0e7606843fa917b0fc5133e01b91fa898300dc320863f22b509de00b835707ba01bc26d8f5f187600040a282770c8a18fc48e86a70d522c5447f819701860a2c61d87c1104626cc40944a989fa143a253c6ef050110fe431865d10b110463ad87d884ef01bc13b814507ba0d5c00b84db006e3d7c3ae8fd30a4e218c44b87d90a7e214213bc01706ae09dc1d482ab07bb0d5c0a2801700de136c01b86410c7e0f748708b9f04ee1d641d4807f0abd0f760a2806f1e3e16f466b878d06ae1e44146803709a6) (ReplayFast.packedGroup 6 0xb9c1118121033221d41d9866f013a220c2be81ff0b8648ec03881e1155d07fe44280d510060b9c111819910ea02744418531111201fc8624199813a220c442809f09ee49dc5b8888d11120dec89a412181aa200c8b680f1013e13dc090819910ea07c65b884a91701066606a880305ce088c090888510361c7c35d90e9108a0eac444412181aa200c17382230b62250c43a888d013a220c7cf88890b1e1c7c2f086bb0466211206ac6b9013a03c413581f1110a0d4c40d85b1024221d44448199108a0bb43bd804117f603520f8c12110ea027c04e88830e3e1ae444485790d76223442285070a1217840ac81f105b60f1411141f18572056443a866f01e2206c4fd8a39064e0ca425e8665024603ec1da801883c3065c4bd4121813e13dc26d8b71170222341bd809702422214105809d110619942f08a68824349bc690881b05420bb471a8844813f07c42d8888503c2219c04f90c710ae048410c41f183c2219c04f90c710ae048444491690f9a1a3c17681fe82430784433809f22d21f345e88cef111a2114496881a813f07c4401809f0d7e0484446409f911a02740f88257013d088e33a885716ea2f5a0f8c1f10d72088c444423382b20f12111c09d1106223432e891883e30784433916d10ae0b9c0f88b9d110a0866446809d110622242f0807f1c19082e35c888883c3078444641ff9d3221120f0c09d1106198c6aa412195960c44422409f813a220c56a8888813b027404f86bb1089027e04e86750d720784401809f10ae16ec8438121007e07fc5ba839b2375080e8958551080a280c2fa412183c2200c04f8857210e16ec04e86b9067e2564173818d22da1ebc08f83f90aa9027e0f0880321c2027435c8889013e22140f0880303fe1d243e684d302b21fa401d82c31b6613dc10186850d0e3464105881b0242235c3b7420b858600ec12085832109080e0f0880303fe1d243e687e90076027435c8889013e22142c18201103606848594201a24e0f9204fc1e1100607fc3a487cd09a60f64020809d0d72222419f85a31b86027a0ffc09d0d722224446838b00de2462087c1a5031a44cc08f8041021e15220f0c09d0d7222240cccd011119064e02884e31cca010c0a18442823f06342de82e703f207f41118dc304ea299c866409f813e1fa204ec11f108a07842da888d10620c1404e819910e9027608f884503c22234418830503fe1f340ac85b50d1e0a845af84af110e19d438f8a93103644048f087e91006097c3bf886716ea27c43af8cf1046a146c04e823b048e064c23d850715dd07fe08f884503c222342da8b5f135a13a492f880283c307fc4468831023e21143e681e11526206a0f0c11f108a223444488870bae01fc88087e90482078430e89d3100507fe03f8889023e211485e8d0524c107861a3888c833b1d8c3f4419999ae291208fc11f110a066442b833f110e06745f88889176a22320cec8870332215c5fc87e9023e22142c5819d034219c4401911106de1da208fc199023d077e443888900fe16748b1419d8332215c5fc87e9110a162c33881a1054a221c29a883112b62e8c2b1831f0bf601fc1d986b70b6a21d4529851f2335066648d8d05194e16ec3e688752222200c433838b144104866d78874823f2fe42d1893f124e38b417787cd1036200c08f8cd710ea2fec86d411f97f2168c49f89271c5a0a841778803103609743e688670c0632cc47d8171139103de03d80770a4500de1fb8552802f0d0c00b80371145019e1588b94808f272c2444037806e011c00b834300de3cf403385fd113a03dc25786691de903de1a18017008e20ec4558c770bae3bfc03780f70fae2d44350884f0602394a07bc343002e011c033883b115631dc44586010bae00dc1d287310746107c18586a080cf011c1a180171156175c77f8037074a1cc4037888b18ee20ec205840916a21a844278301061a0c2c729823f0fae3094033841e806f0d0c00b8047023e048430c8037080e01bc320863f1dfe066442780f70aaa15448958187215e1224038819d19362cac44e4199808e0d0c00b88ab0bae31dc2c840f7823e01bc1ce837b008e0d0c00b8eff01ee218422980371c6601d472987f30fae31146754121802e3cf41a1801701ee011c090888b0816102400b8eff068622742d387f30a7a2184246806f03be06646b38dd3073a153411941998686005c43084530e6200dc037846f0fae31140cc41df88a612341a180170e6200dc037846f095e13743eb819980760eec374838882430d0c00b804701ee21845da88aa81ef005c203806f09b2047c1cd83bf16ce121c77f8071030e1b0a023c017068601bc45380f7008e042408f40fd9a1a2ce449085ab0c163caa023c343002e218407b8047109e229c203806f1dfe3cf407e889d0dea1fcc090805b00ba0e7437f8d6702e2061c3eb85df104a0b2c4c1876f01ce326c1e481650d7a31bc0054121802e3cf477f8343008e213c03781990686005c023884f1dfe01bc7198e530fae229c79e80fd0dea1fcc44e886101ee20942ef81711e6202e4282805f0aae094c4828395043201c41018c79094a36f45b040fd802e3cf477f8343115601bc38185a100ea38cc8718e5300be02e47988d1d07d103de1a18017008e213c453806f10fe03f408f8eff0242227438185a100ea38cc8718e5300be))) (q (ReplayFast.packedGroup 6 0x5540fb806700de1cbc0a9415582aa019c5f5800103c20dbc5a08c8083c3019c0bacbeb02df01bc6aa406782a6055428981e105c605bc35f8545173a12641b78c8f02ea27ac0c282670ce206840008265174617ec35b831f00ce0a1c3e5416f82a607dc2eb81e102aa444400c816f0b463344642416f8032054c0fb85d700fe061429a816f0d9107866408001106e32040aa85130d76000412f812502a62ab448d817503c204bc69181851d9638c4618853503422e5418f86b70bf6123c37c856083c3320400083090cc2054c5f681f682ab041435c815483bf0e6c62b41cd860a00020cec18d0b6224bc6e1855509860fe4087419996523e120c4c5a9033a460a082c155020a04dc289819902ea06247188001067a1a3c0e686b7127206140ce856f05e608b467c8a26839b38c409b81750c121d8c0c2419d81c607341b84189820a41ec0008019033a1a340cc8c9522fa0a0c0ba813709ca12bc09c85190a2e062468f8855064600ec048419d820a41ec0378beb1e990666000815519de38c4082813706421a3c15082f1031304e469a87ca830b04e443c417582721f9a0aac15300fe00040aa81371c4a19040b7c0170ba105a68b78bdc82ab07dc2eb815390f604e628a8018820b006428a84fb027216d48b78d54812304140484139826e000400c84fb0a2a07dc5a885e1190a16f42bb87e70312416a097c12f1cc504d682f82d71a66319413182970532185c117412f866a0cdc00585a91d8a349424c914f06a225d2030c2550b5a01842b64123866e408208dd04d14761f8a08cc84d055e208a07dc0ab203e0462018c0b505d61072014c4bb0cea309445788bb095e00a40188c231ba600ac05b8487073621dc71e80f3807a0b94698850a8063206415480fb00621f9c32d8138806300c40794115910221dc43e820910e9041636982808063206408a8879020a00f41c683970236017c0918485006202aa091c397023618cc02f411b816a121427b812f11022ff4565831105d6210a08ac2a901f621dc2bd89c0820b0aa432d85c50b6621f4469887881e7206412e82a901f621dc2438097022a00f42418c33020a3604202842700be03cc2bd8879078200c457f41158cb629f43f341058aee03cc40c40fb8cb62cdc2df85b7020900a633a88af184a22ec2578029022a308c07d811b0b6e2cda08dc7e70f1e21da07dc87d00521f9c07d8843058a19d445d88af184a04547978c22822b12bc6e98d8911be02dc6ce8f5111de121c09a8185072e017a07dc675115e309445d84af01f6308c72980b702d103ee07d887700521e3c3f340fb8cea309416a887d00521f9c45784af11be345c6114029917600a42df88770b8a21f443a8209110100a60148675115e309445d84af01f60272014c675184a22ec45784af016a45d4014409d807a0b6404e800b035a027c02f8397080a109c24140fb8cea309445d803d05b222bc257902f01b63a7c08d811910f22cdc0b080b710ee210c8ce8c2281ab036c341409d807a0b6404e805f01120e3404f81a91ffa27a204fc1f9041a07ea04ec39708aa1012014c2d917f9006644680291112027444185e101aa00643f4807f013e29e4422409f8052222404e88830bc2105404f88031ebe00a400c87e90cea077c5ba409f8052221c04f8888805300643f48029100603ec42282b70052200c4468019022a1fa207dc029100600643f480fb0f9a0af44468115813a220c60e883081f7119c04e88832182215c0928867070a0e2c7d588748053223404e888301f6221401491110b82215c08a87cd024a219c00085db0ea5045601491110b82215c07d8885003203c408a887504c619346cb881a822b00a488885c110ae0274441888d0cba03540cf8867110e282c628402981f6221404e8883111a197435c80d500321fa438f88450246170442b800102a6206c4b382d1095e05543e6802910ea136c4c940298cde0ecc01d8159058614c408a8ccf075e0dfc10f81750051055642280010032048c2e08043111a0274441865d093e264a0a9c00101f6221400c819c8247223435c89ad20f6260207dc09d11062b3c44640d580321fa404e8883190e15fc4448885111a05bc06a83711005035604e8019190e22243f488830b2e215c35c857f110a39e43e68def19f6073c1c585f310cd027e04e8883003236343f4402380fe39da00cc0190716027a00cc0190f9a08dc2e18889013a220c2bb82f1044622342f08a3b00321f3411b85c300fd006606a90c710ae06644428019173a086200cc09d1106066444280d5218e215c00c82db19de250443a807f1b61006604e82571006220c06a90c710ae0664442857d0a62134c078809f09ee070438f881b03c2222422981f110ea006420d8b0b06f63544153825d004609cc0aa8541043900660ac845310360a9c2be853109a603c461a81230836146c296823902a603ec28e801883c30664442881b0ce20a9c04e888301aa431c42b84d301e2027c2e18bd1111a335c42285070a1221d44fd815914720c9c19485430a36006407d419981aa25141a9884510361bc4446412180fe1eda06ac0f101aa200c173916d008204840cc8f9f0b62302c5788a05044a45fa0ccc12101aa200c1738223013e13dc04e8883110a14c42be888d0cba066438d817117aa12220ccc88501aa200c078916d0082) (q (ReplayFast.packedGroup 6 0x52e19082ad1a6a001a09ac88f0fda457c44d412189b61afc1f887650d190436557904a805f0bb42d88af103290056220829b0296014a003c019000e079400a8827005e4a244408465021a42043ab87d8821b043400a882702421aec7a1402f83ca00bc00384df166e079400384df002a043409a81c720461f640f0880e826b07940038ca70d761fd400a8827021a227c0d0802f15560a843388732802b07940178007003201443ec813503ee2aac70d82d1101e317400a41f7800e079401790f1000e079402887d9110212f401781f6826b00bc00381e500a21f6400c86b91bde478485f813483ef34cc8a841e5805e001c0f287d903ee137c272928911020e2c4398da7104e34cc553885083ef225c086889f005e001c1ec801916be1a4c03f81f705ce0b6c4078f1f104e09740fc846b08da07ec232888083f7225c4548efb0e6a12340d1c6710af225fc0d1843106c20eda0fcc671152907de086802f0d1a1aec5af903e83cb00bc00384eb1cf2436434982e91e15043600381f922a6079435c802f21b23c2c086806f03ed043600381f922a6079435c810d1e1507e60f286b9005e001c00c87d903f23a2444081fb09ca263453741fb800e079435c81f91d12220435d907d04a22eda0fcc1e50fb2001c40781f903c20f1c35c8e19180609b43569185007d07e60fc838b003222043ec8a6f000e1dec0f286b9005e2aec70d84011e1507e63ec8881097a4a240f286bb1a1507960178007191633ec1c58873251222040f287d91b4e209c83d8a21101d079667c8006826b203c1c592568243006401780070d1a137c2759170805f001c2d785c70b82227c3fa88a9005e46d441340938a623702017c0070b5e17042e385bb01261aec16b905f005e040669c83330d7604d2050c16d0379024e00385af113e21442e387f50b8222a42dd88a51df63d82003c01910c6048400392891102119425c80930142218c0038881097200642329289024204047b881839a661ae43048ec515d6289c0a8c3cb1335040609086b90d1e0a8434680a10fea00044528863000e220425c9289104e099408082ef09d22144439832114ca227c30489b88203001c5db40a18032001c44084652512048435c85c321261a3c41382f11211024e2d48f70800f0484049861114a6183c0058151036a1ae435980010142170c2da8f411a06039c47f894b000d0286000812102a206d444f88510d72028400c4093824205440da889f10a21ae400c80010126028666b90bf0d1a1a3c037838b10e612bc27187d901421fd40c189d108e1028615084750142203c16885eb104d024e09081510d7216d404986b503ca0cf468181f9071604020fcc941052223fa049c1210b8616d40a8800110a21ae435b8a5303f2225c3fa8fa91a060b444a589411a7e024a0fcc1210b8605440da8f4283cb04842e18151036a227c32c904e836b1ae42d48609230627142b7890321860794513418b8d7218244b586b7093a3b120a8c1210d72054444f85a912d6271476286092056127435b415182421ae4641855b02a2136c66b83f124ca248c3b281f082a3048435c8c830fb200641c5887308c605441b785f3101d05461c581210d72320c08041219152218c0a8818b0241055e6b5836882a3218c0a888510d760494177806f071621cc2628157113e38b4521415780320544428812510e6118c43184c50d76156c641877082a3218c0a8889f0032055c94488811fde1194113415782a2227c452853500fe218c4548583067e39040ab81830326159a0abc07f11523bec30d415191520cfc0a88d83036a1fd40218897093e203c6c688a482a322a443181510fea060c090c897024222920a8c8631c8222a41c58873098a14bc0ab801902a211342ce8735114a01fc1ef418b9152060c3fa88630fb2062c428907d03f206d48de41f98586218c26988a9113e36cc6d784f707161d84440418b8fb222a40c187f510c6006435d81f9101e44440c582e31ebe227c0008daf110225041c188a500de21cc41384631ea507e635d88630fb2134c0c187f511521674720826b03f2227c6d7888103c2335c7288c7283f3006400a81b583061fd443188a90b3a39040c585a3036a220486d84b90a660dec0fc8ceb0fb107e62d181b50306062c86d8533072a0e1c43187f51152167409283ed10a21d2c12092290aa506d62d1818309b642347a283a9079a06d43fa8863115216743ec84d316b1062e2d181830fea218c88880e310a222a4720818b0e921f6401d84d304022edc2ec86a719ad062e07188a90b464444428886300320e2c74c87d9221e376444041838b7a062c88687d9030621cc00c90e119c2203a0c5c019030621cc2318863098a4a247b888810032060c431838b0b7a19dc6ec88a8830700640c1888108ca4a2443185bd046e1f642698f71030616f411b81f88307218c2de82370fb2134c556907d1286335c26d82e70d72390429692530a2613dc47f8b71090a35cc87285bd046e0e741ca8aad0aa6060c0c5805f015e07ec66b8b810d7213dc92941fb90c61f642698019251222042328f7103f3220455685bd0cee297445441f790e60e2c76b8d051d16451452485330d4e2c62086c77707361dac62e84e5237200fc08690af0915078600c801587160054439415580260f2c74e415380be38cc099827a80cf) (ReplayFast.packedGroup 6 0x741b792650d7243a487583f481371d8c3e2401d810a012c00c84630a06197c0528175003a1fdc403809b0d7249942da8b8b0d1e12bc27187fd05421efc238837b154a2ab43ed81a10076162c5cd855481370074281865f15a100760ba9073155a012c052846718621aec653846f222e065400c84630a06197c5c3801d00020c243cb879f0dba18b423c87c10146026c8bb8471075a105c1834195810a140c75380a5010a0064231846713f105d60d28175032a012c00c84630cbe071c40e913d175a22420e3c01908c6140c10480c1202106960ca80850032223c104889a832b05d4052808500961ae45be8b87032a2e2c0d2846717a2003483c8671010d069605286b9010a05d4281801916fa012c5c381951716118c23781ff0c9e19c48908a9a832b0064231865f0ca505d6052801908c6140c402820910161ae45c5921b0ff90296042804b0032019c765817501e206540d28619022a07842818acd04121c8c05241a5832a05d400c8503018206940e38877108643049118854838f06940ba80c1032a012c04280670032071c10690ad0a06488c447420d841a216c8608848841b0064231820d2182211c3948812841b006423188590e5220520e3c8071cf22b4a0d2c1750182021400c8503191208b44038e79033b42b43fe419582ea140c0ca8801033a03042da869721a506760ca880102ea140c869819980ce140c76b8cb6832b05d404280670a0606540cc819d1c0243b4424419d810a11bc06085b50d2e497c4244199832a05d402580851d96019c00c90ad0a0606640608e790b6a1a5c566883e833303c400c8e01014a1c4c76b8716814b12c423185030cbe11d428180a3014a0c546fd419582ea02140338019100e06543fd90ad0ffa39e406090d9100e1f6c2c282410ea9065676b8ad282eb012c0338175032a05d4670801882eb02143e8804b1d96197c0ba85350fa505d600c84630f822a743df4085841a168c0cc80e302ea11bc0428ecf0032118c281865f150e140c32f91550d350666042819908de1aec3018175003211bc76784630a06197c238837b21d648d20ccc19902ea0214033804b0a06071c49a419982ea0214033804b0a060834556819922622b340d2419981c60672042c0850419052e67d84df078e12943568bc4810b02142d88445010a2ab42d88175008206d46e1804b211e006423780011d1e3e2492c8ac7029626f2042c20d0b4602120c5c3cf079a3c040c086b6801f18240c58337066a1ad4762879b001e22ca042c1990d76000423781750096444423c8e2d11821824766808484431b24425419982ea00fc11081b5033108862d78cfb09be0f1c35c822882eb05d48a1817522a641ca0bac17508de089c06086b90c1216a40c5926b04421adc8a480f7144d089e30c85030cbe089c34b8fa0844f140c32f822682eb1aac0ba422d862208b2113c5a31aa905d6281865f08de33e40ba84670c0635520bac04b19f249ac0ba81998a06197c7d041758c1216a45118f2314a1012e02586a9044d012e025819905ba11bc7168174844f012c0cc82dd044e184c32c8b00844f066416e804b0cbe00041138333045e38b48c1800d1c4a087a117c2270666140c32f86b91f41089e281865f0d6e1ae47254199809606640358225044e080435d86b6844f11bc0258199041641ca112c6130c2a002c7368e868417473c5298c4d05a20d4c4a58d87081e3aca100c659039b0f3c53a84ac8333012c281865f08de06644648fa083330b5c49184ef0b5e297a025c1990402012c35c820b039a11bc27781010a06197c7a341998402012c34481cd0416006423782250f5e37ec180827b04d231243458198844b080410581cd08de13bc08090728097012c16882010542082c0e6846f09de0404281865f00022524747404b84160734237820109de0404281865f0d1e16ec02541cd84020b742758225045a0c040e6883f06661aec1b481070dc1089610084eb095e082c033846f044e3bb41128a82845b37ec00c422796ee0062080c6bb18ca0402112c2dd14360302100c0191bf6082c4918201044a088e00c81cd04450896491830100ce006423185030cbe0894551822719c20c443e28051107d089e11384c9154e11d436d87fa844f089c2588a71012e191c3fe80510f7d089e3e5805110a908968c88aa71099080678e820b0d72259c033801908de424c649917d1d9e08047474223909a0824423421f8a064774426421d81ce06f4256801307a5082e105820d8a06197c6aa420b8416119c0c9420b8032026410585bb182a34cc168924b0f89082e04c820b041a2ab410c8848841b082c00c865f041a226c3648898841b11bc04c820b041a086469989230706000423c821d176a3c943f182bd0c590876405925d057a1fc210cd1031099026604c8018841b49543e3420ba3c2348c83942018a0637f4688852883ff2054911881c83f7197c5c641f78fee2b3440941e590462b5440e41e1841220120e3cacd226106963df81959002369c3fb4099839a37ea00fc46f17d61aec7af84ef19060b8c347861912ca0e0c716846f003201bc257801f0c3201fc00c85bb0aee11bc03786190d36283c6f88f630fa6217404c87ee829713e4190814b032a46cc6e387e2832b0cfc237806f2029052e19f861909f211bc020814b034a047c3df8b41000d))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc11891871b2206cc19b80ed1825022e2d2898701ca43942d28b3709ce0e6c0238b05130e46e407290af0116025c27284af1d5215540b885d31ae63bfc74f8ac7036603b4455880f161e09ca076c0ed161e21fc0ed888a81db19f478a40e58b4a261c0238505166e13941cd8b0502fe139c754810302be077c1e080af01ca39ec04a8ec9158e030c07681470c122c6c0d98e63032e22e414541df808e16941cd8555130e47f4741862917fd057e3068d90808f16941cd8555008e057c0b689d882bf057c02385a51d522cdc27284e70736331c4c3850501721224596827b03c20be20afc5a5130e011c282839b03be057c30491c5198e47f4630800b01720f0473d415f8b4a261c0238505166e139c272839b0aaa061c0db8a0105f62c6c6a4800b065e057c313862b04c215c41b54047808e16941cd8555030e46e44c390af21ca122489791ad00e1011e2d28b3709ce0e6c8dc8987198e42bc872804683cb00a433e41df8b4a35f41cd91b90b4a15544c381b1036e0ef459b84e7007e23ac05c80711d62017a0e8c295141906d679b80d11c1d06ce2578005104a206c0c584e709b21f0440c89a10fee209c32a84fb17ba1bcc6aa85d309ae1f720c5c8150316208c0028825036a2d3a0c5c005036613cc40a881b095e2094413865509f6074435e81df103e18240c591fd1aa9077e2578827000a467c41241d1800a126c41241b3895e13740d941b5800a209432a88268367206440a8005104a06cc3ee859f18be209a0d9c005104a2054074881d01a21fdc32d88f9169e261440988230b0e1af440f814b8c120182097c4fb15810016413812f1036207410f8209000a208a090c12103e104be10f812f22f22052097c81b043e04bc40f814b0b6a1ae466b87808297052c3ee812f103e209c40d84fb043e06cc3e088230efa09dc6e6412f825e18640da812f043e186435d807f02961f7464588150b3a209c7b18a3a825f208c413801d102e182409741b5904e052c0d98823007e1f743e0801d102e08642d181df102a00ec26984530bb217ec58b412f800a209c00e88170b52052c0d980e30bca1e2c3818c9d16363264299819115c20ef47808ce90ba6209c00e8817029606cc2f284db01c606d435f812e836b1fdc9398826829706cc3e0814b1c62206425e81b510462f44413881302b2079429441b5904e06d40ff881c836b007440b81d109861fdc30c81d111fa206c7b1881309f62bba0a5c1d1029623f440d81b51026208c413801d1ec613ec0ff881715de207426d91330fed07460e8882703cb13ec00c41d183a207dc0f28827043e408c93b8219903a07fc41141e583661f0411481d183ca087c0d982ed03a22f8471881451031079610f81b30f8207941768bd117c2208c40a81d11c62337a0e8c21f09b607420f2c827043e0864033864303ee408c93b81e483ef07dc41342199026209c10f81b30f820864269881522da444a10cc1b304321f02114c819097a38c410cca85102507461768b448367087c0d987f70432049440941b383a2087c3a4881b103a06cc07785c11046082441341b3843e1d2440e80b703660744343857709d2170c6908823103e14c4243837b0f66209a10cc8270cd6206a0e8c21f09d2086434941b3843e13a464789a50d1a204c3fb81b3102a17046828823103a238c41341b3904e087c27491690fba323c409868d03a2207c0d985b510461d1c41041b383a20f6410f84e90d1a45a40d985c8844f0ecc1aa41d1843e13a44d287f7191e204c34685a903a2168c471881c843f205c00e882684330ba43fb82ef1026209c40d831104ee24a2106c5c3046d07fe104881a83f722ac41389970fb107863048b1b1caa06ec07b8e62838f0a8462d81a5a00248420cccc07001506561648cec82eb05d4435801d113d05d642481950fa2221444f84fb02e9065642488850e92201c335889e82eb227c00e886b02ea12bc269885b19462cda0bac1591136007443585290a5e3a640338cbd10b6136c59b410f89aa254a052c2eb1811028e421883f215a212204cd0ad0031021e67b9224810b365c44740118022407a025c70f18621f6a00fc5a30c690076025801d010e028c00f80c10faa021426f8f5f18950216043804b003e208c042889b0ce2028c00e809920461fc485081a100fe2e8c4504099803e021c0fd8018803f02640518087003a0214025850300fe3b3442e889916ae224481187ef003e382410c401f810a028c00e804b20460264233801e8133028c043801d010a012c00c84df12b23d7c04c884910261f8410486710b0a068442390870b7600fc11483a900fe1592051c10f014a012c03380a2821f043c052865f003a021c28182e91a963d1a087c0a50096021400e808700ce05d4000846f032a043c91e81991dda216a0ccc74f1b5620fa0cacdab043d02960ca801d1ebe029427591110aee197c00c804b010a021c000846300fe066449983568333205442d8f5310b90656052804b010e019c0ba850308de06641f040a5803a3d7c88880190096021c033817508de13bc2dd80a51bea28da0bac01908c621f441180c11b721f52052c20910ed021e00e86b9010e2e2c03385c1222239e402580a3800211bc6d59156810f007400090e9010a012c00c84630cbe028c5be800d010e09945c9888f0fda270c42d40a38b6a) (q (ReplayFast.packedGroup 6 0x1f9c43d8019155a21dc2ea8169000d03be00381a10ce2000409d80ef01e20ac454982610b16099a077c4db03820a0c49c826904da1ae409080870f8a03bc3fd426d801a00642e486a5062509a649c9265232242dc62c81251095098626d81a10ce2000407882b115260324133803b04c2212c7af90dd1011099e26d800104ca20fc7af828f0175098613081a104ce17f430282470dc63572133c1a10ce22e8a130c00104ca0cac5ca413b803206840e080010ce20a0c43d88550df204ec40080ef0f960ac4549803b10863f0c43e836f001a05f40648ebb04c1032613280c90515098612386e30342357209dc53503420704338800104ca0a0c1528739172a2e8438c8b35016242dc09d81250762091c3e586e30076357212ec843026e21243e28ddd107d096600e800684a31c9c43c4121990604820fccbdd0031024e0498892834707e4235846d0345039688b8007071600740724037806e436c1c381ba847b17a42e541e983d220fc4259163109908e63de84610fcd02be057896283c314942948453232906be0068bdc833b01fc3e791910fa61edc3e3414789f22102081c42f0d2903ce0ce880081db45bc3ac823d087d03964208fdb10dd02f6000883a803303b440181031106223400c814701e5006641881e11036223405e8103110603b44018019111603944228a930f9a02dc0d7895283c3078444640f381e6221211ac4d91a8d08ce2738d46845b407c4ed41af8032222c25784d11a8e215a079c0bd0032222c07290b1045a08cc43384af09a21354128858910ae1f3407987e882ff2cc432c80df0a3e12aa081c019111606bc43384c701ca211408182af1036051c0bf4103835e0064081888a845f0f0c00541e18032222c43380bd1a2506be00c888b111a02f411c888d0032222c07680e9017a200c00c888b10ae035408787cc81db0394076884482bf196c3d140e58032222c1178885111a02f4072815f12a50396117888503c2006444680bd1116294c30a80e5230e34ec3f48e8510ad0396117888503c2294c30a8019111a0394401888b110620c4184879304661fa40d7823483c300640f0415f8032222c263815f10cd08be117888c84af196c5a742538cb6087a117c0e51006006444580bd10620c246898867045e13dc56542518032222c26880291aa6215a117c019111608b411984d1005215ec42b8d531105039600c888b111a02f411780e512a508be0a3822f1119092e0378ef281cb006444584d109aa0392117c233110a0064117888a847f1eb4529422f845e1604444422f8032222c442857b0b1208bc441423185960a5a114c039146215ec15089ab1745078644680bd03c1057e00c888b09a200a459c8856828f0064445814700d600a41144147847e051c0d887e90032222c44686550cf6344c1188866828f006444581471112182424b8b1b111a220c76f80bd0032222c4d8867d02be1fa20a3c147047f02f444641478032222c467823f2162051c441423f90ae00644458599096619ea11dc37b14d108e64d887e8846f02ac03882fa845308a444642358032222c2ca857b0b261fa44428bc110ad08ce00c888b0caa02f433d42318032222c2cf85890b2a215c442808b110508be37a87e8845b00644458229817a254a0ffc2cb065e0d941be813f200507464a3855882ff295c44240bd817a006444581d10fd20b2416282b3103605fc441859504521fa400c888b1106165442287cd0caa02dc8328f2102da28740fbc0291de505fe00c888b03a21fa416487cd017a0a8432a817f060207fc0fb886683ff19546d4417f817a006444581d10fd20acc40d82c5108a0b243e682a10caa05fc13d8279147a05ec04b818707fe219c142839307ae2f9406f88111662366c21e84ac83a3006405e888b0caa07fc43381d1110608b440d82af056a08bc42287cd10ae063400c888b098e23dc5a7857716ca2222116c0bd03a2220c0ff838b031a3e6418080191116195434f41d1817a0a8400c888b045a15dc2c9857b10ae2214117881b181607444b8422f8032222c15782b5108a00d43e6422d8032222c0ff82299566219a0ffc019017a222c0ff8857045a206c15a87cd01a208a2116c1ff10ae00644458655045a2d3c444422d817a006444581ff10ae1abc114c0e9110507fe05e80190542222c06a87cd09aa0b1c15a884510360ee444181ff111208b4442857b045108b6039824a8453006476e888a83ff006444580bd01aa1f3415a881b0772135430c85f11dc1035601a84e701e6404a05ec0191116200c15d82bf05520b043f487cd03fe006440d8845111602f404e85770b7e3b842958028813b139c018809d02c2035205ec01910362114445865510ae08a444280e9169e02f2114c019111618e442b421f89a2273205ec889017a220a10cc599130907fe4338d15106107de00c888b11be12bc2738ef30b3e215a0f0c88b03bf00a44a941db805219fa0bfc0191116131c26a88671ca61f320afc0191116134442b8019111600a426a843b0f99051e0458866820742c443340ed81da0064445883106060aec32d833f0cfa2fdc33d90b1095e13443e6886710ae097c00c888b0cb609c404b8d4711061b7c2bd826f110903b600c888b11f221d2072c85700561f32045c08b0b4a0c7c59b84e70736011c582898709ca12bc75485d31dfe) (ReplayFast.packedGroup 6 0x41627d8c2681d703b407587ca80ab008c00b83ed000e01fc02a81e91a5203b625c814081471c5444940558046006400b80071852019c27d81e08047013401186b90b5237bc66b80552126060a02ac007004616a435c8cd70bd237bc00c84fb002e3e3c0008005047a078c3a1867700aa1a8a04dc7150f9d008e0268007000237bc35c80a3095e136c274802319de001476581e3013603bc1d981048047005c0118227010e2842051c007003213ec00b8f8f24ca35d403ec00d0d45008e00b80a3192a089a00bc001002e0ba401190d5000e01f400e82608047005c076811104b2008c00b82e901da13ac349857721b23bc2076c07d071603b207accad039e219463f8a1881db01f400b80c101da443c12c8ffe81db01f4011857701da001c00e8ef081db16f403e801900de0d34003407d802e127c2748ca50085005e000807d038203b400b8019000e3bec10684fb16a103b6874807c802f01f41738017008216f484d811e81d7134c42a409b90922a4c3e8407d802e008c03e80f501d609440118017000e01f407a80eb000a006427d819d013603ba075c00700fa47840068023002e006427d80f501da0674168810d01d605b47178a6680fb005c011807d029a0614090407d800e0064011801d002e4284778807d0236217c856816910f9046e00384fb002e008c08d8169040a097208dc007002e123408d90ad028312f43e3407d800e00640a08000802f005c03e82d10ed6013203ec01722f2059a00bc0170046212400080070eb2003471240178032096400b804d09ca26342e080071df613ec11186a0802f005c173916d12b22f343e484af039e31fc89f40178002001413283d9187601f43f087050fca1fac3de87ef064237bc03f87f10baa005c47881a2802f01fc00b878680fb00140d086710002008c1058f6b1f0237bc03e807f1c89082e61d8001172e00120b3c00702ce0074885419d80de007483580008137001400091670472118404d4141800a078c85680ee8243212442d889b21721f4208dc4fb00ce42b40f0885e809b01bc08d80008047008c003801d0242013442a886500ce038c13a87cb10fa134c41a404d824201342d88043033a0b440a0820b00d6136c4a084a50d563a920cec121009a16c40218275000e00740ce849f2249067602685b10032168c2bb8275000e149c0c48220809b001c00e8001221e067402682e7128641fa0ced10f05a2250c105404da21e09d40038c3b0032059c4a1804d033a0886110884c833b09d442680070c82005c03f912d10950136003800500020c1454987bd009a27520c4c00709f620e20b3c007003a00047c0900a8243454c2d781211d1206245554121a2a6001c00e80230002219442187cb0ef60a841688a810009008e000802300de046e003838b003a41aa011c01901c6008c31f8673000a31d400384fb1f41038e0b38a728047038c25784bd09722e7c3e287d30f7a1f1c13a808b2322008c3e740e380321234071819d06a60b4463a8a8b0ef623bc03f809702361f148c882810f79046e03f811b108e1fac4498e0910b1046e4f6807f027209dc87e8159023604843f889ef10bd046e2ea811a84ef212c42685d50626001a0cec0e30032001413b8461033909de0718139091a47e413a80050032119409c848d11da3e5411c87c500464642071c01908ca04e424684c301c6011c03f8277000a23b411c87c523220a0670487c684ef168c83d86ab0cce252a13ac1892305008e30c8022833b3e7c8b6819c8313001c1688188830716a40c1410d91de1d9c62440eb921a03ac08641058032119435c8007020a1242113c0190002089c40382739a5a001a113c227100200047c68006844f006428a866f044e14543e384bd02b225b4003427186063302051c0a3003109b68be84db0176143c0618241091a0534077800501ea03943f891910692217a134c0f5054245f40c984430b9232c2072c26901ea110c07242698086050c00080f5214201fc00383050236175c58e42418ff6021c003416981ea0904426919102b2217c09087f102d20d1418f894b01860d22120c2d1008605040a680f52142090400c800701ca2504354807f1096088470c85350c7e25a2120c241008605043de87e3003228a40034241808605040a680f504ce1f1c03f82411c0d05a60b4800084cf0904000875f02d30c14003414d81ea010c44d8169029a099c403414d8fda21240008303056e33047c8814d0fa1099e0b4885b0fda212407a804302820b443e8841305860564269803b149505a607a889b0fda21240008fad02ea1724120800108a23564403910f0fa103d60b4800701ea0074130800082d3001c00e800102d209860378993108105a600380430002136c09d8dcb02d221243f687d105861ae45408967000905a62a3813b091a0b4407780048277001c7c78f1f12520062090d19105861fc2077c0ef0276048426d801902d23d7c5a282ed0fde1fc4003835d0d9105a60908019000e083400384fb02d1083600c884b109a021c3f085d70ff643841894169800e00040b48b51000e0a0c77d9023159a2c7a0b4c7ef20da1fc2090c4db0002006414186b924ca2d7c00381210b861f843ae895e827703bc00087e702762f44874820d000e210c400907715021f2a09dc87b000221f409d8843000e31a4836413b90fa))) (q (ReplayFast.packedGroup 6 0x3c171801f230600643e480230d7e2e743f2803b000e21ac48b857706de112430c833f000221b409e817d006e00147ec86710562370430381d703b2409c103832d02b500de004800f0d7e2e741b782e3130603140b9401f80de21bc00c804d10d9003e01b804b00460f64004800111fa003c0028007003a1ffc3f282a500ca242c2d1809b003d003e00486bb00960b5c7168007001e00dc0379238801f012c2d4803700460f640048499167e4534177800f09dd021e0ab836c80fb2d0402ac4fb003100de00380371aea06bc00c403780121aec01183d9009600242d1905319ae24742578927000a2fe486d8055003214cc1ca80370ba6415400340559002320422780e08097012c02a404d8d92001a025c2590096013401183d90012119c88b405584b2012c3ff806f00020154003838b061201f202ac2590096013443580070ffe008c004833f0002119c55684790f921f945da858b00760af4437844b1a4600147ec8671016203240ec81d702ee056a026c86b00460f6407a404b8032001c27d804b004600240928001010e024c02690ad00a9024e0048d332126098a043c04b00460f6400280170096006400380670012049401183d908ca051202acb411001013600c84fb004621e46ec889a8097136c246802307b2002435d81251246335c05d800503e21d9407784f724ca201c44c80070866226a011c02300960964429404b80121aec025800520be002416b8a5f124616bc26f81008097015400486bb004601342e385af0b82021c0258f5f1c46001c257801d00ce271a025c02300aa01342e380090d760194141804b09d62642043c00909be2d140118055009a002435d84df12ca171c150806580ca001a026c0090d76429c49e804c80cb007483a404d839e013202ac0090d76008c76b85bb194e00240e78d33000a01360038ecf003a019c026405180120b5c14c8dff15c5013660088648047008c02684e50012000435d8f5f168a2f2c48d82a100a220043f3808710ed014627280090d761a342bb8c8b12362f2c7af8923000a151403f813500a2024c3f8405189ca00242a28f5f0d762f2c48d8c8b026a014414487eb0fde175411d84e500121aec5e58f5f12361fac49180050a8a049464581350ce201fc34685771866121c1f7897880a313940048923000a15147af86bb1796246c645813516fa01fc34685771b810136011800910aa136c49186bb000a01344b580ef10b50136004802310aa136c42e8f5f0032217c003878d0d91008e0048023009a1394491404d8046001c026800905ae126442f80191a66168c814404d80120494076848d2502002401182d700320ccc648404784120062011c009024a008c27280090a8a0004003917900323d7c0824023800a19cc07687c7019a2bd400c401781de21e2004c051002e008c405804710020024026801916aa43643fe8453157e1ffc6c180a3100d013602680470012008c00b8019183e019402a808b000e3e3c27d902d1bb22004079884280ab000400b8009000a01543fd87e1108e0a94043cc1d000d01560118017008e002460f800521f6032c0118017008e00040048c1f000a00641818dbb05120152032c0650046005c02380010012307c40388491f5a11443f64065802e002400c855b000e1c743308189010d01360328006808f011c0264065803a0194420409b9966498a023c09b008e1234004800501ca156c07740e581ca006400380f380020c0c5a140e5802e201c00b80e5008e005c3fe80231016448c00387bf14520062072c0231016002400290fb01971f6c0038009000a000419080171f1e2a5a032c009000a00041908023002e007443787ff08ee1f92023c04701e5015684f8006808f005c03780470b8e3aa478f404780de00240118017008e250c17980cb1e3d011e00b85bb1e3d002612c8047002e000402a800900ca1ffc420886b06063a341a98f9280cb011c072806b044a386447f82010d6e0f3c1e680e7017e1c4438380650d0e42d2072c00900aa008c00b8001100e21240ba830301ca1f440ac82b902363e42072c04700460fb408681110b91002602a8023113621bc023802300d6386447f83cf01ce00241cf8de680ab008c00b80010032015481a8007051a24a202ac0e502360154420411b808e005c00c802309b639940038efb1e3e2f7202ac05508a6011c2ad83d901ca04443e4838b03d5044616d80df09c6235466483630d21039602a83d90ab6011c00b82690046090407280c104da21ba079c019000e005c84f405580aa005c2ad80f30275043602383ed02860fcc55c40f38046011c26d80171cca064c01f8c5d04d901562ad8047004621bc42984df220a1f942c280231de1011e0288017008e09643ff4047802e011c70b805500a21ff4051c017100232042278b3a80ab011c1a98017100e014600082730031011e01180170002011c02a809b0032001c02888070fda05d415b8c1d111d014600384fb0002252400380171e3e198402880f28137005c1204055802e090400b80550f7e008c40582670fb5015602a8017008e000400c8227013611948bc87ed0fd619bc1ad409b802e011c0118001044e45e404d80a304e2000202ac023002e000440087cb10861f9c138887c808f008c00b800100320154023810c80ab000400c8023002e01542d1810d800e) (q (ReplayFast.packedGroup 6 0x42c35b414b8d7a0a5c09e80c10ffa134410f867d100e052c0cf42978536202c09e80c1054a00a4779867d0aee042c150829b10160a5c35e8333018209644f38ff300160a643ed813f12a10a9614d880b052e1af4199813d018214dc105867d05420a643d6911a85370ccc30c813d01820a9c14d82271de60a9433d42a7818200a40608619027a3bcc0cc85770b36036c15092370fb50a6e14d87fd01820ccc30c813d0926201c06d8ef311a60a9610582a10dd50a6e060813d169d06660608953101d042e060800501ee0a8435e810b161e067c12a81230331042e199829702160a6214bc3330d7a0304307829508e610dc2208029027a3bcc33e85770c7609542b6809f0b12201a14ac60f092d0a4652980e71e3106d62d381b4851f16940ea41558c2605520aec2cf02b90a3600983cd1665021e04380e2851701ec48141b59cae06d2144c5f701c50a1e6c980e2800713740014285a4020312140c94f017909de76980e284eb01ac52d4095812a031a139c5b90c4506562cf819482ab01ec0aa42718b8a1dca136cba5014d035e2df80d684d3476c05e426796d6038a131cf0501c500c6273803084c316cc3d5425d8b6639ca12cc6bd188d094e30584b684a3182c63042438b7e241a120d01901c508f63048b1a82330464072423b8946029a11ccbaf018908de79f80e2844f46ac0604225a3da032a111d219020108868c980e2841b406c05e420ba03a0302103cff901c108167b280a284033fdc06241fb9fe202f20f8ce0b01e507ae4a680e283d330dc05141ad98ce043209bc8bd0189036e46180c0813f3ae4086404f8c1a0e02002cc7d03460a8404c82bb0582196c3e280051092013c4268067169e20fa033c03d0b66027a027c1a318fa026415d8005109200263048380800b026415d800504a620fa002c09905760b043e2865b18fa068c21d8029206231f40d1809905760b043e2843b0cb60a8409b81ad000a030c06d8a7f0052156c01c806721550016004809918fa068c15d82c10f8a0a8403c803d159210ec014865b14ae3bcc0028846801304dc63e81a3035a013c63e81a301320aec16080090f8904de04c82bb05821f1415081a318fa196c14d81e9238210ec014855b0072030c06d8a7f00cf116409b884319e6019c273884083d310ec01490aa80cf00f42e28067080601e41d48ae91591027e0d88cab013e2d245e3409983c2006404c81e7827a3d320f1cebf0736139c619850483c3203c07182bb10a1072e7e585e28047407c0114001800208da0e0c00103f5068e00088b8833f000422f419d800235c20c9c001074902060008080831300048f1418580023c6a0c1c0011bf105f6000870082ef00048c54175800228920b6c0011fb905a600082f482cf00047f0415b80023f9a0abc001116d05360008f3c828b0004799414380023d220a0c0011eb904f60008efe82770004772413980023bd209ac0011cdd049600085e682430004611411f8002311208dc0011849045600084ec8223000417c410d80021fca082c0010e610406000884e81eb000427840f38002228a077c00105ed03b6000882481cb000445340e3800222aa070c00110c1033600084f28197000443f40c7800222ba062c00110e10306000880c817700043eb40b180021732053c0011139028e00088948137000445a409989f6203a043cfef010d02560008df908763f2a049c001115620ec63b8948810f2c344404017802e3a02042c0291db901fe2bd8edc80cf17148df40658002383c4129217109d014603791f4809b000445580390032144c529802915f22202025c0011bf2254a01bc0010d8100be79f867c8047029c04a401f8c1215ca00ec6110015005e0e58c5311cd003e0008243109d0016000884f0b121f8400080ff0ff6139c420884f000a344c428400980f2196416c8298800f139c59b40058576214467b8f8f0cb61a7a000c02307b2003c00e800701c6010401b8009005e007c003800f00964814002802f006e008c1ec801700fe006400089ed1df628ec43e88a111263f4c657404b8d760022017c00f000e00242d19110803f2a2c00f802f1289007e007801d000e038c01b801700120b8c5458f2100e21aec4c18333239e2ca409f8086800f006400f803710f2008c00b889b23a2001a01bc009001e2b6c00e401f806e005c011801f000e162c004800f003a0b8c35d894110fa3f0c43d40378132008a00fc01f00460024007801d00323d7c8568d1e803f0074004800f05c6007c01b80190d7611944a087e6806f007c004800f003a00dc00b8009001e007417180190d7611944a08114803f03c42ad8009001e0074171802307b2007c35d911101de250400287e702e60ccc0f3922f00a100de2de85dc803f008c09c8b3a802f0064004800f05c6460c00e802307b20d0435f8b9d122e0dbc0cf8263000a005c232801f010a1f3a00bc009003a008c1ec800f0682067c48b86bf173a098c00282e32306005a00fc0070012007401183d9001e0d040cf89170d7e2e7413182e323062cf425780671f2e001c32e8009003a008c1ec800f0682067c48b86bf173a098c00282e32306000406380ee803b002400782e300460f6400f80370d7e460c0038ab5003a019c0e78f8a806f007c0608023000e007401b886514c6006201bc01f08ce002200fc2590012) (ReplayFast.packedGroup 6 0x3c600c809101c613ec079802d0322029c29a80f10ca605b434f814100662f0c165817306021844050827881e3029c29a81dc81230644053801902a2028c2e981eb0122032c85681c6812300640a880a303d6038c0df813d0046024405e40239ace0e540114091891a13ec08085d30176071409480f105061abc086805d01c22a1401d85190a2e0564191809082b3056439b4129820202ec54980ec804713746b38dd3085614447ac8129030e008a088c27b04fe063408841bf8032038c27d81be83df2ae47ce8cca83d707ac0714175818a01bc0ba41eb8032031427c806f037f06fc08041dd8276194a0c8c1510146174c0f780930b4233a411e86090aa247f40c8843503d506460c8863703ba0ef210cc37b145907be0a880a30ba609ac0078093036f48542d08ce9047a18242a881871caa06ec8fe81b7228e18dc0f5c3e71989074e3cb80ba839303140378900838f3afc07040f181e2040403282c30d5e04320e2c0f11d7e047a0dfc9490179024e0e280e280bb13641cd8d4f236e30cc1fe805d0a2100b601681010c8a024a016c64b02a2028c2e9802d037e02f4040825f0182038c0e289a30032071c29b80cb15ea030c4c141c785aa031426280c701c22cc450e85b7051e426c38641bf805a19440a880a30ba602f4040825f05aa030463688df0d9612bc27380e31e22032c0c980e1038a168450c80a683732e3c038402d805a02020abc45b158900b60168177018100b60ab80e3038a054405185d304d60b2c286802d18da06e20abc0e3038a19140a880a302ee03040ab8301062e38cc18c81bf1b5203120dfc39d03de1bfa0dcc5d313460b2c35e800f02e61eb40de80a10dfe1eba0bbc25f0179055e07181c502a2028c1658d1d04f2061c0ab87ad13063e140bb901706660da20bbc3ff0dee0e4c6178d1902b6039c25081be82af038c35e81c482a314f40bb4135895e33240634125865e3ad205fc0c102ae04941c0810c815b17cc05d4079801a225c00680790af6227a03cc65703ed00ce29b849705961af411f400f8332003c0e68c0b04ea1a9c0e481cd181601ac2e98d3b006608f42d081b71cc606e48718cc5170900ce69d81cd00d600cc03c8231026901e60e68b31030a302c03581b90016039c4c184ad0ad2071c0e2828680670734598806b00f201ec1e787110aea15b42568293017e103c1bb84471762017c6368134801f06640a88c0b03a600cc056807900f6184c6c880290ba606dc00786551816073e1098ef2801f302c44088a90fea218c25f89b704320b14169800e836f184c0e791fc806706640a881d3181600cc056c00d029a07ac01381da8067174c0cc81b70c2a002c01985a5246a0e3c1cc8553030e02b2019c19902a206dc30a800b131606142e98c0b0066074c1098678838f084c0e38680842747943f8859f10bd06de0cc81511816074c0db8d410ada002c2bb898b030a19e20dbc1b700162bac0dc8de50b4a0a7c1678b2e836f174c605803303a6262c0c281b71e2e46c48aa41b78b4a48d458c83c10732154c0db80ad831e02b2019c609047a47f42d08aeb036e1544871800b06ea3c5c01983e713062e120e9c5d301c605dc0e28609047a47f42d08aeb036e15448718375039e0f4400586f7015b017c0568e7a839f110421a8e63039d05462e981990666196419c86ab0d660cec0e980e302ee071490a8d9102a1074e32c833b0d661aac19c8333063e174c0cc81d3242a36440a88213044e21ec2eb8880844f089c2eb8ba9109635bc3f74227a3ca21443fa8863058a291a109c5d3242a00a4109884c82a347f42d0815083a7174c77d800d112e094c1c0888110c61fd401384bf03a5084e3f889df10bd073632c861300d60732105c19d0495080e08587ca839f48542d090e30d3107260bb800d029a07ac4f041c581e6175c0724199813200c4060800503321ff40e29037013206643fe81c50062030400281e5013206643fe81c50062030400283c7018219f4257834b04150716037808b1e3d066606084d100620014090c13d0cf9042e01c81c8813300c404c810b1e3e201406090bb100d042e403810b027a03040188005101e2a342c3867d21621ff410581e30ffd042e06d80c10062033e002813d0cf500c6060813d052e042c4058b4f0ffa033c257820b0242131c3ff819901b6336401e8031073616fc1014031818204f414b810b10162d3c3fe80cf0416048426387ff0332036c66c8031007a201c46982a10c5e12bc01c88090e4a418c56183a9039e3104621822d00be069c0e241cf8216030409e829710162d3c3fe80cf0416048426387ff0332036c82b419984de022c0ce8cd8819f0a5c08580c1027a202c5a787fd11ca201c779822703322c3c0cf826f0116073c3ff88010fee006440480cf0ff1052e7aa800a819f030401c814b0a7214ec10980cf15e9084e27c80c10e120d843768b0d089a0dca0a5c2652085042e09e80c10296042c40282130cfa19ec4d8820b024215ec3ed826f100d084e085814b0d7a0a5c06082a1161e067c12a803d0b8a27944fa8af3160e084c1b3410b829616dc14b813d0182042c14d867d161e067c12882550c22092214dc0c10242131c75487fe84a316dc35e82970542067c12a8c5513ca2fa4583831c8217052c2db86bd01821824474808b04a220043ff8b07011e)))) (q (q (ReplayFast.packedGroup 6 0x52e2dc8ea881f730cc88a40ad807a035c071403d829a00bc056888f007a234c449403d815a201444b800d007a2384423403d829a0794056802f111e013c0a68cb90aee35948d0803d03d219f201ec4d904aa00f4175858d013a265407d40ad805e053400c80ad035e227a07dc249034e03ea056c57b197100be00c802f015a225a017c8cf005e035e00c80ad829a06ba017c04f029a22a430482770cf6164c43189bb005d023630486bd0831013e06b804f02961ffc434887310de3284420878f015a1f9414288cf10a6060c063808d00a5052e027814b01362aca0a5c04f02961ffc11c819d00a607f4082834f018e3b820cec14b10d2013c467886e8297013c0a588971dc6309c140414b809e06740d580050296072a0d5cd13009e0884131419d901e3efc405414b80a609740824135833a19ea027c04f01af038c06285030182053406b40e980361a6a027c14b009e21a40748852809f052c0a681ab000a014c09a880510b20414027821f111d04d60d5800500a6052c1128105009e47547e588f6809f04d402081b1009e0cc4749422581d21ff2030c6090d7a01820d5c14b1f96086a0a5c1ab000a089440281050582171412a87cf02961af4091801c844b06ac00280530542066408282c10b8a095412e82250d7a0ccc6c78a1719b627d452b87d0844b060c13880c6835705341138869043608940d54227898e086a112c1830b9e031a0a5c25505d6052a10ec14d0cfd035e00d80d68437053433e413584aa16b45034015895e060c09a88d501be0b5400a8cc2823b475402840b385c2058c059811c842b11a477942118426092a106c06f04133f2c33e4207842619ea102c11f02e908060c1867c812f0cbc580408d81be1b5c04b808d045d07f63e482c10ffd07ae08f8ef283bb0e34726848883b321bc265885e813f3fcc04f4129814e14d409441d596f602f20e8c2cd031a103c50e8f28838f0b3474a41c58fca262443541bf8b121f920d9c18319ca3f2a0d5d0bb10d5068e4d787ec8337066c42688131092378c3f0419b8336234c40f83e30fd9066e7ad882280cf019c02b41919092234c4264001939639340004181823e19f2033c2d900cd05f61098edb1aae12fc32d87fc82f3026c33d417592ae1a04266880a82d715dc0c48e57042501c614c8a5901ce002c50b81d100e211fc250895482c304ec0be4159817248542d38b05073a0e5402f8071035608420a8cf0d0949053e09e80dd803602f458180e28023171412181e300be058c008409782c20372029c0530036025a03ec0e3018201f405e414b807a1714579821503f9051607180e101ca064c09c84531511014e02982a903310046270803d028a037408e800b002204c492040dd81ba05162708c10828318548c340d795ba02f204bc05303320aa4071813d03f1014e0d1819f01da1fdc587809700a6208c12a85b900321af4091801d0ba6209c076865b17b9007635e825519fe301400e40ad89a23032029c053040e03b412b87f6812f0814029820701d203b2008c9f70021014e0768b0f033e068c150809704aa17142c686bd024627944f18be900a60c7467f4097803203b40cf91eb104e025c26380ad102d025e0768b0f104e068c04b816302c247ac0cf803d0fee0a846068205048616fc06b805f02f2160440f92490295025e00c80ed028247ac0cf8827012e02b605682090409025e00c882709f6025c07687f70cb6080423188cc828303b40cf82a117fa2f8c27080c302160892093c5850b020432082c26b057e027a049c6210125036e77980db01e209b2049c08b000e04f40cc8093020a0514093808b0146001c11d8952824f051408280a3027a001c4698f770cf904160458199027a001c049814503320b043e987d50bae247c10640f1858223943ea40078b7e001a056c5bf03662cda049c0e30126227a051c5bf1d51024e3ec88a90582234a036c5a10c1a0e048fe8aeb00da3c5c1e58126812302842ab406994320382016c03b05620762000c0011f75006e04980190036031427c846301221af40798151005a064405185d300d216dc07882550dea33fc60280c10c2206040059021015903c605185b701c601bc05385350ba603c40828175018214dc05e819f0aa60c245ed41058ba6028c07885b703a903e637b90e31d5903c62db8019018a13e403781830032118c5a5406981e6006c062806f0122054401681910146174c07080e30d7a029c09280690b7209542a8863d084a4292034c0bd00321af40538b8302da0ccc66180f10176294c35887ad00660a843cb80c08037024407981510322029c00c80a3020a174c07184fb003618fc09e86f5021a3afc070858b024a008c05d811f0076112c75d8069074603e4294406981c2043401d80a70b160cfc30c80190a261464078806901da1b9c0d082b11ab9049600c90ad0195016e35e847301e2294c29086b11eda0934019845d00b63b0c092412996fe032a078c9e7052a002c10e8e8680370064048815101e60644078864908ca11ac236801b019503e623d814f048d008675f85b904aa30f42a8401b8ba6028c75f80e1017a006407184fb08de029c29a810502822d046af848100461bd41fd829d0176047c08686d102d600ec0cd801b004203b415880c901f2030c59a83a9076212b4123821b14a50086019802102e5) (q (ReplayFast.packedGroup 6 0xde0038005002204f490e867c804b009401b8007000a00040088121044e019c041402580a6001c002803d0002022c01b8011027a009433e817d048a03aa029c007000a00f4000808b006e004409e887d13ae217a01bc007000200440e6803704e900c6700886e802700440038005007a0004426802f0b3220fc04588412072001c002803d00020044426802f0b3220fc04588410b361f841378d090f89000604c814f013200440188013000200c404c8019045e004400c809919ba37f44374031800e0014008813d0321004e44f8cdd11510006000801300a500060088007000a000409e819a8027001c002803d0146001c0088005027a0052000c007000a04f40f28013000e001409e8201000e001401e8013002200c410280071aa608d409980008063004c0038005007a004405182048027001c002813d03ca00c4003800500260712017c007019d004e01e806319962ae422081ef131e004c0174063807a04f481b8ea8806300c4029c007000a07f2018c007000a004409e843b0029001e003807c805f00440588cc6804b3b5442a40078062014c09e81e5004a00c409e8007005d013e09e802f84820702003c011000e00c40298025115204f40178011115204f413789af0fe900c6012880f00c60672017cb4f10c500960088007004a00c4029820500a600bc09e808b04010116014804e80630ccc018800700d607f41998025006200440038e2b020a00bc2498204804b0044012806300a601140148174808b001c0318053005e0094018801102ea12bc0228141042632ec0d64063800e00c4199806300d738ac082404f802205d2012c007027a0094029802f0f4e0792012c0310022001c6eb8105005e022c6728056800f004409e8007004a227c12091a6804b009404e8007004a2c3c0354025800e00c4012826d009e027c0938a8c804b00c40038011027a01ac16087d1004a046c07840258666001c008813d004a036c25781830c3e047a035c031000e09b44b0803d002204f40354007800e01dc04e404f8022013a04ec19f027a02740d1819f002204f4946409d833e004409e81f480ef001c018810500c704f429b81e4809f226c3f885891975001e008813d00c6014c003804e80d719f401484c709a201aa003c0310032018c0038053027a19f401e8011027a12bc26384d100d601dc3128c0e80ef11a4546406b90be028c4374063803200c474d80078052004409e91a900520044035806309f60044003824b026e2d04134406b81363b82031c029002204f410a404f913e234c454401588d219ea008c04f002200540028609017d005609e8015009e00440298e7f020a0662027c01103320064027800503c2059c5a1404f809e00440cc8019027a018c08281d280c7004402982a10d7a0ccc12a8d8f06da3b0c0968272809f0064008813d009e06bc0f0404f8332006409e81d30022014c19986bd03320a84160810504aa363c761831d009e475402d87cf023e2da202dc2550d7a14dc12c81231f92148a027c01100a6066408286bd04aa363c76182a106660db40968511063a013c160805b03ba018c3e887d30f9e059401285fb185a04fc114405b8b8a027200ec1a903e50046008803900f9005606e819880230054071801102ce006c5fa8198802b04f40f28015027a23a40c08015002223a409e801d041202b430491fd0b42036493688e909ba011403b8141140204ac0558168803b04f40358ccb036619f200ac13d03ca005409e8201002a02b409e801d007e0604010c5b709b208d41cd8d530266101422d8510803b005409e8181029602b200ac011027a008400e80210022066400c801500b60c4405281ab10d502966fd80a4802b00840088199003202b400a822d015100562db801480430664056802103d2078c0af8862815319ac42440218022066400c80210cd6016e39f8120804302b42dc801101f60e7413980b51a9a13dc0f3401d90a2227c7f287f4802b0e6c07d4011833202b409e8011002a032c00c8193003a18248fe83a917de031c0458138803b006407981770251005609e81e50023066400c80210022038c00d80bd018a0c2427f805a8023008400a81990d7a0064056813d01520074439889f08c613e4263920908e217cc3fa837b04421f642dc825505d6154443189e50bda0042054c6bd0b4208f44748061051a0a2c3a588fa803b008409e820100420054056813d003a02a4689886a8153344c052c1bf1519007635e85b904aa0bac091801d0a0a058c0548249041100860cc80190042038c00d80bd09f60c2402dc13d0d46038a010c0ad02121af401085a1138a0a2c52984570015008605681090d7a04f40c0810909ba069c12a80210a0a425405240158332006409e805b002a038c00d80bd018a0c2427f86a2802b07f402d813d0a6e030400a867c80b7066400c813d00b6074e071801b0461016e09e80ad0332079400c805b0ba6074c0718231817a13ec56e41d38a6e04240c0405b82121af419982750042016a060c0c103a602f2117cdfd10d508b609e821f1aad074e06281d301c5089e7678120844b21cc047c08f110108862c38e1c843f16242c387e2836306c406241fd827a07920f4d0b110e5071609e8aed027a07120d8c01b14d506ae09e8aec834f19ec33e84d1035a162442d419d97ee1f6207dc4dd01f5) (ReplayFast.packedGroup 6 0x3b82005c00113fe2adc005803500c61bd402d8259074e10f204fc09f0495020e0418840819f213416287f081831f8c1598814817f3f343f240b590460acc3f8405980020ffc02c8fec8167014c73440b180523b82022c39d02060112057c7f50566209a056c827056a1f62055c851055e209a047c2a1011d027e6bc84b50446020e16287e480e7214416287f4802f005c00040678caa1a8a01cc7d1056a207a010c817056a1f22006c00109ba374c6b3842b00e9001e0068067110201cc43184bf000e26644544007801a019c0398007004200e411e819701061ccc04ec0010b42027c04684292112061c28285ed0a95020e000888110c612fc0e3809c80e700340338021000e022c1124067801a019c4318083148222a2020c001242a01cc0204083800e0034010806710c61344041809d936e1fd2041c0010c12168493691fd242a06348fb81410a0a0124057879a80cf001c01087a7011606149454021801a225c01088cf115100860068007112e05340108609112e05344d8867d0fea12bc11b83c7178a1292010ca2b10c5003600680210caa001c0338083013a019e003800d00ce029600280010ba6003c0db404b80961a6a020c001038e485458280d121ca10b4020805f02b2085c088409d801a008432a8007040e0004068809c8107000433d867d0aee084c257911701060d2c0c68048812f000424484850a9a2412046c09f0b421af411e803f011900de00082cb013e010c2d08037012e271408a409f8002168490f408d851606ea02bc00100e60232006c057001a008432a8a8d013e389441f8593108d015e02b8001001a195434e83011ca60084052409f9056164c4194057841a00860038021013e022c02b8007013e1e9c04e405780ae0004003809f01fe027204fc021013e02ac32a89530cf608ac11c88cf096a21da055c09f000e19541e389530cf612bc0c185770695027e0108655026a001c6f681de813b06144a9404b828e13fc8ec4021800e00840ef85cf009500fe00086090596260c24b8de7029243d475b4021800e03f40ef401580020b2c2078172800f001c0108015113e22a4120899c802b19540038015013a00860038021113e22a42c0803f0d9e02a4131403f800e0084454889f029a234a010c007007e008432a928d013d02a600080b7046500fe32a8007007e005203ec00105c202dc13e818f18da3fb4788839d11d500fe000803f005602240ef403f80422a7a011c1731306000405b8a091e41008632a8007002a000432a800701fe05e2003c023113e00fc3fa85890512008c01f87f5000e3a144314007800e00fc01185b70042050c089806e8043001c01f80230042022404c8224809b05fc000403f8046008444f803f0fb20904026807d10c6161c589407d8b721f64428801900ee209c03e8ea912fa220203ec06f0d890136011803f0482086a01fc0010046006400380ff031a16e4068855500de21cc7e58218800f008c003402180020cfc011889f114a20f430c80390042218c01f86f50fea01343ec807d104e0684064803b09a2161c01c81d7032a028e2258ebb087101f6268889f0b0e0064019807d110214548d2404d90c6134400c80a900220c3c440403f89a2161c10e40218002227c00c804d0fb2090405186f50fea00fc01e8827015200845c840a980de482201ec0010dea00cc012c03d0049028e44f804d048228c444b404d800200ac4c1853704b2030c07b804c8047008c05180a5823e254a051c023013b077c546857700d63aa402540779cae0002011ca8d00ee01ac0ef80010032008c044809f0b0e027407f8fcb107e2b7c40a409f8caa034a04ec5890fbe1f8418280a481330004167906502f602dc0c38c53189212241ca8ffc811f3a84000408980020b3c0118d0680ef000403586f500ee00bc044808f0b12043c3e8408f800201ac37a8077005e022408787bc81130004018802a80ef01dc32a808f0112076a047c65500ee047c33f4089800201ac37a803f0caa00840c1867e80fb00cc0ed407780020b84035865500ee00ac03e896f11bd01f632a8fcb0cfd01de32a853703b501ae0068067803213ec0e1403380021af41998173130600cc073847313c5000e00084af04aa0b7c35e8029000601d408f81030b8a439a031c00113060ccc35e8dd1133e016c03a81070205014e00085770b12160472b87f0809f0ee4000404580023c442ab818d016100f600082cb18da470a01bc0010596426c059850507fe15441c984f4804b16dc01880f5007e055c0008031007e16dc1658e3307fe2a641c78405011200942a8403180020b2c2db80f8805f087c42d859f0fd9009631881fe802700046a9842f00b9004600082e109ba237a003c14d113e42ec44b400584d6000603e8199000e0014009802510e6023c0188011002622a4000802f0b3616643fa886304de013a018c013002222a40038001000a04f433d859b0b321fd448a88628027001c0028011027a004c1888025006e00c433e8bed241d00de0128013006e00f401785991c02214a01ec001000e001401e813d0b4a0f1c33e84af02a100de0128007000a00f40008011027a47fc33e87a703b100960128007000a00f4000808b008900960008007000a00f40458025002600e40088037005e15dc10985990282205441581ed064203bc02089b504b5))) (q (ReplayFast.packedGroup 6 0xc006800b003218042ff8015004a01040868017091a038400880bb08a6337c1dd8519094d005e02a801e802b003c00f800d0006006400080250116004e0378e610189003e00180f28017156c000c0010012007c001801909f602f4001801f000f2d440804001803e003400180a701e60094000816d000e003400180ed01e617f429a801900160014001809301020722005c10d024e3702000c01f001a000c07980a70002001e5da80e0800300340018005014e009402781270026065c0b08007009e0054000839b09b22d9c081800b00390036002800301c90026001801a800b000c00f81b1003e000c0028101001a009400c80a509f6003a002c00d004a022c2d080050e06002400b808c801f02f45a8801e801b000c00f800d0202006427d801b16a202f2006c00301e60064013800d001e000c076806f01961194053853503a9003e0018027001a031c00c80cb08ca064c01280a7007a01a2006c003004e003409d8025001e0434053802101da020400180cb024a03840548ff5017500860038020804f000c00c80a701e614d4019808102da072400180a7004a003c086803301da06840b680bd067e03cc30c8011021202ec070811f0562032401d858b0562068401680a303ad00960a680238006007c00c84fb01d1007e00180e2801b03dc4f34005800a1414006400180ba000200ec1530001005e7148000802705cc000400f8dea0002006cf110001002e5d88000801338cc000400785960002002c0b90001000e00080070542000c00281a500ca00240058655031a40f484e8e1302620c0418d820f003a07c4006800f17da482a007c5b900ed00360dc80008017035c004c0050006001c42882c70fb1001600280030032001c004800b117e01cc32a800d002e033c009800f0165005e00280070006002c00688bf00e6195400c8017002600bc007c00f0095005e00080070006002c0068083001201cc00c82a10b6e1bdc87183590545004e00580070542002400188bf001a027c6838000801b00040038003001601cc45f80090542026405488df20ca05ec3658043095e063c629831b1dba056c0ae816b0a9e01b2005c0010012034407f800d001621cc4548b0910c5002e0008003001a002407f80d1000e004c08c800b0496166440a82af107d002e0058003000e132c80682af1029004e000800d001203fc06881c703a211a4042400d8012023c003400b80063c3c0034009800e0024013800300e605340fc4009800e000c00480d70155002600580090396002c00481890006053400b81f68013002c001800d012a00248eb400d8002002c001906502f6005c0b883eb18a600a40ad83a106ea007c8ea8b7d00f23b7457b88968017000406a8261009a002c44b889f0af6099a005c00101aa17bc001c00d0006001c0058c6b1fd219541508023004a004c08f81ce804b000400382a10006002c635800d02e6103c01240138002001c0058003054231ac0068c6d07fe004c012c001000e000c0058c6b1306030c00c810b04060b243f34023800205cc35e80330f5a009401087af011a06f2010c00102e631b41ff85050e060e74048400d800e000c005806b1fd1002e00080030032001c0058021015e260c04480c30019008600080070006008401180bf005603042658655001600c45a780b48063027401788f6804700840058003011200a401182110002002c55b8983000e0a840188de71c9e3642018c0230016000c01880530166226a018c00b011200a4010824a8047000c0058089005200840188037005e092a010c0010caa002c0018019000e0a8405b80a911be004472d802103f603040c582b30fce119428a812f0fe202743f78ca90fd900860008011015202dc4c1817300b201f47fe839d012e10841bc8569037a01ec1ea400b8002000c00c8007001602bc4c180c301be00360858880801700040058003000e003401580bf022e2aca006c0010016000c4c180df0052082c000898301be00a40058003000e096401380f7001a284c01f400d800200640b984fb0006001c15080a104f20c04033400b8002000c005802b022e001c1c880c08017008c0004003800e002c001800d015a008401a800100320d6437e4035800e00340058019015a000c01084ff02dd00360058003001a00e40228001031a00d42bb8469118a154c02488fb0bf210b40aa8e3300be23d41278337164901160008003006a014201cc001006a003400181ca801b000401a800300c21bd408e40038002002c0038003036a034437a80390126306c00380ad0caa07aa001c00b000e000c02b800d115a3ce402d80070016003479c800300ae22b40568ded023e3032006c0010006015c01a800d031202c2001c00b000e000c02288ad008e3ce202dc007015a00a46064047800e002c02380ac808b0004001800b003200d40068045010e227a022c0290136317a001c00b000e000c0228039015a01fc79c4045800200d48ea80031dc1002e00080070542260c00580452196016a022c0010016374400382a10666375c636807500b640f41dc804508fa01c4066405b80b6002c0008dd71ba2026c058405b8002375c0058dd10136001c1508333142e27fc4c18291095e3b82005c001000e0a841998a171306375c01a80df1ffa002c2348029049600044c180df0052375c01a846901a2) (q (ReplayFast.packedGroup 1 0x942ce810d0082004a003c019000a000c05e8015028a000c0068009002a0384011806f000e002c51d4007803e000c0048017000d002e0078001000a) (ReplayFast.packedGroup 0 0x7000a0064007800d003e0004001801501c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477936 : (runProg 6 (evenMask 217) (s2477936,get4 s2477936 0) p2477936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  intro h48 h64 h112 h122 h123 h125 h127 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2477936 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z1849,Z2810⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4130 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),Z2161,(R (R Z3077 u64 64) u188 188)⟩,⟨Z555,Z1481,(R u48 Z2340 48),Z3902⟩,⟨Z873,Z1701,Z2652,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4072 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z437,(R Z4158 u117 117),Z437,Z437⟩,Z1375,Z2205,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨Z596,Z1535,(R u127 Z2427 127),(R Z3922 u109 109)⟩,⟨Z907,Z1742,Z2674,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z189,Z4091,Z189,Z189⟩,Z1181,(R u71 Z2002 71),(R u57 Z2916 57)⟩,⟨Z473,Z1391,Z2232,(R (R Z3316 u112 112) u126 126)⟩,⟨(R u71 Z720 71),(R Z1608 u160 160),Z2560,Z3945⟩,⟨Z951,Z1775,Z2690,Z4017⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4110,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1225 57),(R u57 Z2067 57),(R u57 Z2953 57)⟩,⟨Z512,Z1413,Z2258,Z3472⟩,⟨Z771,Z1631,(R Z2616 u179 179),(R Z3961 u109 109)⟩,⟨Z980,(R Z1823 u164 164),Z2764,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4058 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1086 70),Z1860,(R u127 Z2837 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4136 u109 109),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1345 u155 155),(R (R Z2168 u105 105) u122 122),Z3097⟩,⟨Z561,Z1488,(R u48 Z2345 48),Z3907⟩,⟨Z882,Z1718,Z2656,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4077 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2888⟩,⟨⟨Z450,(R Z4163 u126 126),Z450,Z450⟩,Z1379,(R (R Z2220 u105 105) u123 123),(R u127 (R u125 Z3240 125) 127)⟩,⟨(R u70 Z668 70),Z1540,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3928⟩,⟨Z926,Z1746,Z2678,Z4003⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4096,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1194,Z2011,(R u57 Z2921 57)⟩,⟨Z480,Z1395,(R u48 Z2236 48),Z3320⟩,⟨(R u71 Z730 71),(R (R Z1613 u64 64) u160 160),(R Z2566 u178 178),Z3949⟩,⟨Z955,Z1783,Z2696,Z4021⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4116,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1232 57),(R u57 Z2080 57),(R u57 Z3001 57)⟩,⟨Z521,Z1417,Z2265,Z3632⟩,⟨(R Z790 u112 112),Z1636,Z2630,Z3967⟩,⟨Z986,Z1827,Z2770,(R Z4039 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R (R Z1901 u69 69) u117 117),(R u127 Z2841 127)⟩,⟨⟨(R u1 Z370 1),(R Z4148 u117 117),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1354,(R Z2191 u171 171),(R (R Z3101 u122 122) u123 123)⟩,⟨Z569,Z1494,(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z3912 u93 93)⟩,⟨Z892,Z1724,Z2660,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4081 u93 93) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2901⟩,⟨Z457,Z1383,(R u48 Z2224 48),(R u127 (R u125 Z3251 125) 127)⟩,⟨(R u70 Z676 70),Z1566,(R u57 Z2490 57),Z3933⟩,⟨Z933,Z1752,Z2682,Z4007⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4100 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1202,(R u48 Z2025 48),(R u57 Z2928 57)⟩,⟨Z493,Z1405,(R u48 Z2240 48),Z3375⟩,⟨(R u48 Z749 48),Z1618,(R (R Z2588 u113 113) u122 122),Z3953⟩,⟨Z965,Z1794,(R (R Z2721 u61 61) u181 181),Z4026⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4120,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1292 u154 154),(R Z2138 u170 170),(R u57 Z3014 57)⟩,⟨Z527,Z1421,(R Z2272 u112 112),Z3756⟩,⟨Z845,(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z3971⟩,⟨Z993,Z1833,(R (R Z2800 u117 117) u126 126),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4067,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R u6 Z1924 6),Z2859⟩,⟨⟨Z425,(R Z4153 u117 117),Z425,Z425⟩,(R (R Z1371 u89 89) u123 123),(R Z2195 u171 171),Z3176⟩,⟨Z577,Z1519,(R u48 Z2386 48),Z3916⟩,⟨Z900,Z1731,Z2664,Z3993⟩⟩,⟨⟨⟨Z141,(R Z4086 u93 93),Z141,Z141⟩,Z1172,(R u71 Z1994 71),Z2909⟩,⟨Z466,Z1387,(R u48 Z2228 48),(R u127 Z3295 127)⟩,⟨(R u7 Z691 7),(R u127 Z1578 127),(R u57 Z2505 57),Z3940⟩,⟨Z942,Z1769,Z2686,(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4106,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2043,(R u57 Z2949 57)⟩,⟨Z504,Z1409,Z2251,Z3385⟩,⟨(R u48 Z758 48),Z1626,(R Z2593 u122 122),Z3957⟩,⟨(R Z976 u148 148),Z1799,Z2756,(R Z4030 u126 126)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4126,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2143 u170 170),(R (R Z3073 u64 64) u188 188)⟩,⟨(R Z551 u140 140),Z1426,(R u48 Z2330 48),Z3868⟩,⟨Z858,(R (R Z1687 u105 105) u113 113),Z2648,(R Z3975 u126 126)⟩,⟨Z1001,Z1840,(R Z2805 u126 126),(R Z4049 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1031,Z1850,Z2812⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4133 u109 109),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,(R (R Z2164 u105 105) u122 122),(R (R Z3078 u64 64) u188 188)⟩,⟨Z556,Z1482,(R u48 Z2341 48),Z3904⟩,⟨Z875,Z1704,Z2653,Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4073,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z440,(R Z4159 u117 117),Z440,Z440⟩,Z1376,Z2214,(R (R Z3183 u61 61) u190 190)⟩,⟨Z607,Z1536,(R (R Z2430 u109 109) u112 112),Z3925⟩,⟨Z913,Z1743,Z2675,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z190,Z4092,Z190,Z190⟩,Z1184,(R u71 Z2003 71),(R u57 Z2917 57)⟩,⟨Z474,Z1392,Z2233,Z3317⟩,⟨(R u71 Z721 71),(R (R Z1609 u64 64) u160 160),(R Z2562 u178 178),Z3946⟩,⟨Z952,Z1777,Z2691,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4111 u126 126),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨Z513,Z1414,Z2259,Z3545⟩,⟨Z777,Z1633,(R Z2618 u179 179),(R Z3962 u109 109)⟩,⟨Z981,(R Z1824 u164 164),Z2766,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),Z1866,Z2838⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4137 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1346 u155 155),(R Z2169 u122 122),Z3098⟩,⟨Z566,Z1490,Z2346,Z3908⟩,⟨Z884,Z1720,Z2657,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4078 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2889⟩,⟨⟨Z451,(R Z4165 u126 126),Z451,Z451⟩,Z1380,(R Z2221 u123 123),(R u127 (R u125 Z3241 125) 127)⟩,⟨(R u70 Z670 70),Z1545,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3929 u117 117)⟩,⟨Z928,Z1748,Z2679,Z4004⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4097 u117 117),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,(R u48 Z2016 48),(R u57 Z2922 57)⟩,⟨Z481,Z1402,Z2237,Z3321⟩,⟨(R u71 Z732 71),Z1615,Z2580,Z3950⟩,⟨Z958,Z1784,Z2697,Z4022⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4117,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1269,(R u57 Z2081 57),(R u57 Z3002 57)⟩,⟨Z522,Z1418,Z2269,Z3642⟩,⟨Z792,Z1637,Z2639,Z3968⟩,⟨Z987,Z1828,Z2771,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4064,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R (R (R Z1902 u69 69) u109 109) u117 117),(R u127 Z2849 127)⟩,⟨⟨(R u65 Z396 65),Z4149,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1356,(R Z2192 u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨Z574,Z1496,Z2382,Z3913⟩,⟨Z894,Z1725,Z2661,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4083 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R u71 Z1988 71),Z2906⟩,⟨Z459,Z1384,Z2225,(R u127 (R u125 Z3252 125) 127)⟩,⟨(R u70 Z677 70),(R u127 Z1567 127),(R u57 Z2493 57),Z3934⟩,⟨Z935,Z1754,Z2683,Z4008⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4102,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1204,(R u48 Z2028 48),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨Z500,Z1406,(R u48 Z2241 48),Z3376⟩,⟨Z751,Z1621,(R (R Z2589 u113 113) u122 122),Z3954⟩,⟨(R Z973 u148 148),Z1795,Z2753,(R Z4027 u117 117)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4121 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1293 u154 154),(R Z2139 u170 170),(R u57 Z3015 57)⟩,⟨Z534,Z1422,(R Z2274 u112 112),Z3823⟩,⟨Z847,(R u1 Z1656 1),(R Z2645 u123 123),Z3972⟩,⟨Z998,Z1835,(R (R Z2801 u117 117) u126 126),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4068 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1110,(R u6 Z1925 6),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z431,Z4154,Z431,Z431⟩,(R (R Z1372 u89 89) u123 123),(R Z2196 u171 171),(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨Z578,(R (R Z1531 u93 93) u126 126),(R u48 Z2387 48),Z3918⟩,⟨Z902,Z1733,Z2665,Z3994⟩⟩,⟨⟨⟨Z161,(R Z4087 u93 93),Z161,Z161⟩,Z1174,(R u71 Z1997 71),Z2910⟩,⟨Z468,Z1388,(R u48 Z2229 48),(R u127 Z3297 127)⟩,⟨(R u7 Z703 7),(R u127 Z1579 127),(R u57 Z2506 57),Z3942⟩,⟨Z945,Z1772,Z2687,(R Z4012 u126 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4107,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1213,Z2049,(R u57 Z2950 57)⟩,⟨Z506,Z1410,Z2252,Z3388⟩,⟨Z760,Z1627,Z2594,Z3958⟩,⟨(R Z977 u148 148),Z1805,Z2758,Z4032⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4127 u117 117),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u89 89) u122 122),Z2154,(R (R Z3074 u64 64) u188 188)⟩,⟨(R Z552 u140 140),Z1427,(R u48 Z2332 48),Z3897⟩,⟨Z860,Z1693,Z2649,(R Z3976 u126 126)⟩,⟨Z1002,Z1846,Z2806,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1054 u69 69) u93 93) u117 117),Z1851,Z2818⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4134 u109 109),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1343 u155 155),(R (R Z2166 u105 105) u122 122),Z3095⟩,⟨Z557,Z1485,(R u48 Z2342 48),Z3905⟩,⟨Z876,Z1707,Z2654,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4074,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z446,(R (R Z4160 u117 117) u126 126),Z446,Z446⟩,Z1377,(R (R Z2217 u105 105) u123 123),(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z1537,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3926⟩,⟨Z916,Z1744,Z2676,Z4001⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4093 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1187,(R u71 Z2004 71),(R u57 Z2918 57)⟩,⟨Z477,Z1393,(R u48 Z2234 48),Z3318⟩,⟨(R u71 Z727 71),(R (R Z1610 u64 64) u160 160),(R Z2563 u178 178),Z3947⟩,⟨Z953,Z1778,Z2692,Z4019⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4113,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1229 57),(R u57 Z2076 57),(R u57 Z2955 57)⟩,⟨Z516,Z1415,Z2263,Z3546⟩,⟨(R Z787 u112 112),Z1634,(R Z2619 u179 179),Z3965⟩,⟨Z982,(R Z1825 u164 164),Z2767,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),Z1869,Z2839⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z4138 u109 109) u126 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1348 u155 155),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨Z567,Z1491,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3910⟩,⟨Z886,Z1721,Z2658,(R Z3987 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4079 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R u70 Z1950 70),Z2892⟩,⟨Z453,Z1381,(R (R Z2222 u105 105) u123 123),(R u127 Z3245 127)⟩,⟨(R u70 Z673 70),Z1546,(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3930 u117 117)⟩,⟨Z929,Z1749,Z2680,(R Z4005 u117 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4098,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1198,(R u48 Z2019 48),(R u57 Z2926 57)⟩,⟨Z484,Z1403,Z2238,Z3372⟩,⟨Z739,Z1616,Z2583,(R Z3951 u93 93)⟩,⟨Z960,Z1786,Z2698,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4118 u117 117),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1290 u154 154),(R u57 Z2083 57),(R u57 Z3003 57)⟩,⟨Z525,Z1419,(R Z2270 u112 112),Z3644⟩,⟨(R u65 Z821 65),Z1638,(R (R Z2641 u113 113) u123 123),(R Z3969 u117 117)⟩,⟨Z991,Z1830,Z2791,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1102 70),(R (R (R Z1903 u69 69) u109 109) u117 117),(R u127 Z2850 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4150,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1365,(R Z2193 u171 171),(R Z3103 u123 123)⟩,⟨Z575,Z1499,(R u48 Z2383 48),Z3914⟩,⟨Z896,Z1727,Z2662,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4084 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1168,(R u71 Z1991 71),Z2907⟩,⟨Z460,Z1385,Z2226,(R u127 (R u125 Z3253 125) 127)⟩,⟨(R u70 Z679 70),(R u127 Z1569 127),(R u57 Z2499 57),(R Z3935 u126 126)⟩,⟨Z937,Z1763,Z2684,Z4009⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4103,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1207,Z2038,(R u57 Z2947 57)⟩,⟨Z501,Z1407,(R u48 Z2242 48),Z3382⟩,⟨(R u48 Z752 48),Z1622,(R (R Z2591 u113 113) u122 122),Z3955⟩,⟨(R Z974 u148 148),Z1797,Z2754,Z4028⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4123 u109 109),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1295 u154 154),(R Z2140 u170 170),Z3052⟩,⟨(R Z549 u140 140),Z1423,(R Z2275 u112 112),Z3854⟩,⟨Z849,(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3973⟩,⟨Z999,Z1836,(R (R Z2803 u117 117) u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4070,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z433,Z4155,Z433,Z433⟩,(R Z1373 u123 123),Z2201,(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨Z579,(R (R Z1532 u93 93) u126 126),(R u48 Z2389 48),Z3920⟩,⟨Z903,Z1736,Z2666,Z3995⟩⟩,⟨⟨⟨Z187,(R (R Z4088 u93 93) u126 126),Z187,Z187⟩,Z1176,(R u71 Z1999 71),Z2911⟩,⟨Z469,Z1389,(R u48 Z2230 48),(R u127 Z3299 127)⟩,⟨(R u7 Z704 7),(R Z1581 u93 93),Z2541,Z3943⟩,⟨Z947,Z1773,Z2688,Z4015⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4108 u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),(R Z2059 u112 112),(R u57 Z2951 57)⟩,⟨Z507,Z1411,Z2253,Z3415⟩,⟨Z766,Z1628,Z2606,Z3959⟩,⟨Z978,(R Z1820 u164 164),Z2761,Z4033⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4128,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2156,(R (R Z3075 u64 64) u188 188)⟩,⟨(R Z553 u140 140),(R (R Z1450 u61 61) u157 157),(R u48 Z2333 48),Z3900⟩,⟨Z863,Z1695,Z2650,Z3979⟩,⟨Z1003,Z1847,Z2807,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),Z1852,Z2819⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z4135 u109 109) u117 117),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1344 u155 155),(R (R Z2167 u105 105) u122 122),Z3096⟩,⟨Z560,Z1486,(R u48 Z2343 48),Z3906⟩,⟨Z880,Z1710,Z2655,Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4075 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2887⟩,⟨⟨Z448,Z4162,Z448,Z448⟩,Z1378,(R (R Z2219 u105 105) u123 123),(R u127 (R u125 Z3239 125) 127)⟩,⟨(R u70 Z661 70),Z1539,(R (R u48 Z2457 48) u176 176),Z3927⟩,⟨Z925,Z1745,Z2677,Z4002⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4095,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1191,Z2005,(R u57 Z2920 57)⟩,⟨Z478,Z1394,(R u48 Z2235 48),Z3319⟩,⟨(R u71 Z729 71),(R (R Z1612 u64 64) u160 160),(R Z2565 u178 178),Z3948⟩,⟨Z954,Z1780,Z2693,Z4020⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4114 u109 109),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1231 57),(R u57 Z2078 57),(R u57 Z2956 57)⟩,⟨Z519,Z1416,Z2264,Z3550⟩,⟨(R Z789 u112 112),Z1635,(R Z2620 u179 179),Z3966⟩,⟨Z984,Z1826,Z2768,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4061 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1879,(R u127 Z2840 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4147,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1353,Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨Z568,Z1492,(R (R (R Z2378 u109 109) u112 112) u126 126),(R Z3911 u93 93)⟩,⟨Z889,Z1722,Z2659,(R Z3988 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4080 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),(R u70 Z1951 70),Z2899⟩,⟨Z454,Z1382,Z2223,(R u127 Z3247 127)⟩,⟨(R u70 Z674 70),Z1565,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3932⟩,⟨Z931,Z1751,Z2681,(R Z4006 u117 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4099,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1200,Z2023,(R u57 Z2927 57)⟩,⟨Z490,Z1404,Z2239,Z3373⟩,⟨(R u48 Z746 48),Z1617,Z2586,(R Z3952 u93 93)⟩,⟨Z963,Z1789,Z2699,Z4025⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4119,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1291 u154 154),Z2117,(R u57 Z3013 57)⟩,⟨Z526,Z1420,(R Z2271 u112 112),Z3645⟩,⟨(R (R Z840 u89 89) u113 113),Z1639,(R (R Z2642 u113 113) u123 123),(R Z3970 u117 117)⟩,⟨Z992,Z1832,Z2792,(R Z4043 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,(R u70 Z1103 70),(R u6 Z1923 6),(R Z2855 u117 117)⟩,⟨⟨Z421,(R Z4151 u126 126),Z421,Z421⟩,(R (R Z1370 u89 89) u123 123),(R Z2194 u171 171),(R Z3104 u122 122)⟩,⟨Z576,Z1518,(R u48 Z2384 48),Z3915⟩,⟨Z898,Z1730,Z2663,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4085 u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1170,(R u71 Z1993 71),Z2908⟩,⟨Z463,Z1386,Z2227,(R u127 (R Z3262 u123 123) 127)⟩,⟨Z682,(R u127 Z1570 127),(R u57 Z2503 57),(R Z3936 u126 126)⟩,⟨Z939,Z1768,Z2685,Z4010⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4104 u109 109),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1210,Z2040,(R u57 Z2948 57)⟩,⟨Z503,Z1408,Z2243,Z3384⟩,⟨(R u48 Z755 48),Z1623,(R (R Z2592 u113 113) u122 122),Z3956⟩,⟨(R Z975 u148 148),Z1798,Z2755,Z4029⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4125,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,(R Z2141 u170 170),Z3067⟩,⟨(R Z550 u140 140),Z1424,Z2329,Z3866⟩,⟨Z856,(R u65 Z1673 65),Z2647,Z3974⟩,⟨Z1000,Z1837,(R (R Z2804 u117 117) u126 126),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4071,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R Z2882 u184 184)⟩,⟨⟨Z434,(R Z4156 u126 126),Z434,Z434⟩,(R (R Z1374 u89 89) u123 123),Z2203,(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨Z590,Z1534,(R u127 Z2425 127),(R Z3921 u109 109)⟩,⟨Z905,Z1741,Z2667,Z3996⟩⟩,⟨⟨⟨Z188,Z4090,Z188,Z188⟩,Z1178,(R u71 Z2000 71),(R u57 Z2914 57)⟩,⟨Z472,Z1390,Z2231,Z3308⟩,⟨(R u71 Z717 71),Z1587,Z2559,Z3944⟩,⟨Z950,Z1774,Z2689,Z4016⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4109,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1223 57),(R Z2061 u112 112),(R u57 Z2952 57)⟩,⟨Z510,Z1412,Z2257,Z3425⟩,⟨Z768,Z1629,(R Z2615 u179 179),Z3960⟩,⟨Z979,(R Z1821 u164 164),Z2762,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z315,Z4129,Z315,Z315⟩,(R (R Z1320 u89 89) u122 122),Z2158,(R Z3076 u188 188)⟩,⟨Z554,(R (R Z1451 u61 61) u157 157),Z2335,Z3901⟩,⟨Z872,Z1696,Z2651,Z3980⟩,⟨Z1013,Z1848,Z2809,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477936 ok2477936)
