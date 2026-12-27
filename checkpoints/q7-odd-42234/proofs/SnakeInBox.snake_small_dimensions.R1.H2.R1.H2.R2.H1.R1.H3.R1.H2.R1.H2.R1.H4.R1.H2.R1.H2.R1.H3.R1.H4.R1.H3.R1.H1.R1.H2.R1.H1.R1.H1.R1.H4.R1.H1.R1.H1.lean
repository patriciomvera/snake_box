import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192090855) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (node (lf 11584825526706189451290) (lf 126458870415456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107586579)) (node (node (lf 1695879) (lf 210015311741022) (lf 1695879) (lf 1695879)) (node (lf 57727649128485) (lf 15301910628) (lf 57727649128485) (lf 57727649128485)) (lf 96716463925156082222497824) (lf 53332555767837)) (node (node (lf 87421443301523) (lf 3408153) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 15033573472) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 123709890896033)) (node (node (lf 6241361941) (lf 3375425) (lf 6241361941) (lf 6241361941)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 136905372803303))) (node (node (node (lf 1089541) (lf 141303419363505) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 3539315) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 16913350762) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172)) (node (node (lf 3422724115) (lf 141303956250817) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289445) (lf 11275395112) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 9298167940976811344028)) (node (node (lf 48929945346069) (lf 3457315) (lf 48929945346069) (lf 48929945346069)) (node (lf 26941189365801) (lf 105563317338136) (lf 26941189365801) (lf 26941189365801)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 4228128799) (lf 3424585) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 16644522042) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 8855486620552901755048))) (node (node (node (lf 1368199) (lf 958515) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 3211649) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244511) (lf 53332287348821)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994520702001000833058) (lf 15033491552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 6376054863)) (node (node (lf 101715094446217) (lf 3244331) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 109962437656616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 99135754527527676485877828) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 123158724870216) (lf 106115288719529) (lf 106115288719529)) (lf 16040730831) (lf 13355929156955920744490))) (node (node (node (lf 1679505) (lf 2072811) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 12214902838) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 12765570287955625001034)) (node (node (lf 6641530511650192507012) (lf 3260687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234469) (lf 11275477032) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 53332690051105)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 117659824472116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1044949476249731208) (lf 128108608413863)) (node (node (lf 123708011454623) (lf 3375457) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084382990303170461848) (lf 119861129461846) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353743) (lf 132507057823949)))) (node (node (node (node (lf 548883) (lf 1080995317913796814) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026805) (lf 16913268832) (lf 35738222026805) (lf 35738222026805)) (lf 46734814781461)) (node (node (lf 927837191354318982) (lf 1720445433782452286) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347826474012186542088) (lf 1966085) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268019740704) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 3522841) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702699) (lf 15436226662) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 1153045214564941984)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 16644489270) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 136904835915945))) (node (node (node (lf 565253) (lf 132507057660081) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 52232641470535)) (node (node (lf 5570224147) (lf 1157563658807279808) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 12214919222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 48932092846103) (lf 3162407) (lf 48932092846103) (lf 48932092846103)) (node (lf 11215908654132681342992) (lf 119856968712216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127008023060679) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 61030211084387))) (node (node (node (lf 110512261243017) (lf 1666395640378834994) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 1089543) (lf 56628003282983) (lf 56628003282983)) (lf 4362592303) (lf 53332287348761)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053944578930204834) (lf 15436144742) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 828750302635278484) (lf 3522861) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187603) (lf 123156577386536) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877768) (lf 127558718357668)) (node (node (lf 53330676293663) (lf 3473751) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297257) (lf 16107765832) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 59930565189709))) (node (node (node (lf 1417373) (lf 1925307) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 12885991488) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 12765570287405265141786)) (node (node (lf 1237015) (lf 3490067) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 12215001142) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 70925010313249)) (node (node (lf 102815008776339) (lf 3506487) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593222676) (lf 126455917625396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 58829979639883) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 3514795) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 128657222615126) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 139104127590605)))) (node (node (node (node (lf 1597573) (lf 132507192107241) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 16644866148) (lf 33539064504349) (lf 33539064504349)) (lf 102762974726248130400632852)) (node (node (lf 663569) (lf 211114890362944) (lf 663569) (lf 663569)) (node (lf 101716168335525) (lf 2064389) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744829) (lf 139103322218709)) (node (node (lf 118209782145171) (lf 3277083) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745452199) (lf 2031633) (lf 11745452199) (lf 11745452199)) (lf 47834057990211) (lf 6913040483)) (node (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 9445818464107210014928) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3359103) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 12617996333166656798742)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 12886007872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 6510338135)) (node (node (lf 84628054252196339615170568) (lf 3375401) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607919) (lf 128653061865496) (lf 132504104607919) (lf 132504104607919)) (lf 8486430125394151096454) (lf 64328208785445)) (node (node (lf 10805829783) (lf 3178833) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 126456722931776) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 59930565173291))) (node (node (node (lf 237573) (lf 1675403389523623988) (lf 237573) (lf 237573)) (node (lf 56628540137507) (lf 1187973) (lf 56628540137507) (lf 56628540137507)) (lf 4228341815) (lf 48933972287513)) (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 1966215) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 122610245099727)) (node (node (lf 1269787) (lf 3260721) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 16107503656) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 53330676293657) (lf 3391835) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184565) (lf 119860995244116) (lf 136902151184565) (lf 136902151184565)) (lf 1712209) (lf 132507057873125))) (node (node (node (lf 385055) (lf 17249050845) (lf 385055) (lf 385055)) (node (lf 8486322021408760414342) (lf 14228168788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 70922862583869) (lf 999920078253801626)) (node (node (lf 30238650343447) (lf 3277077) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 12886089792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 106390194929471083827036192)) (node (node (lf 981886983952629915) (lf 3391803) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 16912908340) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 8265006124671624741008) (lf 3391845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576115755) (lf 123159932829786) (lf 34638576115755) (lf 34638576115755)) (lf 5839167571) (lf 1957999)))) (node (node (node (node (lf 1335443) (lf 141303419363561) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3391859) (lf 55528894308389) (lf 55528894308389)) (node (lf 11658617006051033448476) (lf 16644882534) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510330671253)) (node (node (lf 1712273) (lf 141304224686305) (lf 1712273) (lf 1712273)) (node (lf 128104984289447) (lf 1187975) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 139103053717709)) (node (node (lf 7896026205551489900678) (lf 3211553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452263) (lf 92369177608216) (lf 16040452263) (lf 16040452263)) (lf 98530627489893313900199942) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465954168982) (lf 125356808634426) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 136905372803273))) (node (node (node (lf 319495) (lf 9445818464106941382832) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3473791) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401632412) (lf 14899929238)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 32438613270563) (lf 14362001415) (lf 32438613270563) (lf 32438613270563)) (lf 4765294659) (lf 6376087639)) (node (node (lf 101715094462613) (lf 3506473) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 98967321215016) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453701) (lf 107598678058756990325784612)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 16913006656) (lf 106115288719541) (lf 106115288719541)) (lf 7449862223) (lf 61030076604459))) (node (node (node (lf 630829) (lf 17181909176) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 11275378728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405495) (lf 51133398278171)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315267629) (lf 2064519) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 1004422578034032798)) (node (node (lf 50031738707987) (lf 3424565) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 102266661453876) (lf 31339638579221) (lf 31339638579221)) (lf 936859236700815496) (lf 13208364209916567142438)) (node (node (lf 106113677910173) (lf 3539291) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 12396644407632502292496) (lf 139104127639781))) (node (node (node (lf 1433745) (lf 16980353213) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 14630821978) (lf 22542605918217) (lf 22542605918217)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 47832447049751) (lf 3211543) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228259887) (lf 14362001425) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 123710025212065)) (node (node (lf 4093878299) (lf 3522875) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 116560447045686) (lf 103366241058964) (lf 103366241058964)) (lf 1053962173398212802) (lf 132506789404901)) (node (node (lf 3422855203) (lf 3539301) (lf 3422855203) (lf 3422855203)) (node (lf 94902964506261946789871642) (lf 16107913306) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6107619411) (lf 7449960527))))) (node (node (node (node (node (lf 286725) (lf 132507192090799) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834533905444192282) (lf 128657893703776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1744981)) (node (node (lf 1433759) (lf 210015311740990) (lf 1433759) (lf 1433759)) (node (lf 57727649128457) (lf 15435874309) (lf 57727649128457) (lf 57727649128457)) (lf 96718788228421268288241712) (lf 123709890978005)) (node (node (lf 100615582834835) (lf 3424537) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 15301640209) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 141302345474209)) (node (node (lf 6241624093) (lf 3408193) (lf 6241624093) (lf 6241624093)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 132506789404873))) (node (node (node (lf 73733) (lf 132507057856721) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3277173) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 2031856) (lf 139100906021045) (lf 139100906021045)) (lf 120960574849172)) (node (node (lf 5570207763) (lf 141303956119745) (lf 5570207763) (lf 5570207763)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 9298167940976811278492)) (node (node (lf 18143619768329) (lf 3522851) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416622121) (lf 109961363914776) (lf 35737416622121) (lf 35737416622121)) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 2080595991) (lf 3457353) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558581) (lf 16912957498) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 9150634525732254580904))) (node (node (node (lf 1630343) (lf 811091) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 3309953) (lf 30239321546787) (lf 30239321546787)) (lf 4362592315) (lf 48934106603593)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 10994736874783114616866) (lf 15301640199) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644392003) (lf 6376054815)) (node (node (lf 101715631349897) (lf 3260715) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 99135164195684672269221896) (lf 130307497435301)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (node (lf 106115288719513) (lf 125357748158536) (lf 106115288719513) (lf 106115288719513)) (lf 13893198023) (lf 13355938164155175485482))) (node (node (node (lf 1286277) (lf 2072795) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 12482723845) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299327662) (lf 12765570287955625000986)) (node (node (lf 7822122132367603810436) (lf 3293455) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992683) (lf 12080021521) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568025198314593337364) (lf 119858847760436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1663051) (lf 131407143297191)) (node (node (lf 106113677893785) (lf 3408225) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150418326558640242840) (lf 123159664394326) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085556937) (lf 132507057823917)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913796782) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3441003) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738222026797) (lf 126459138850916) (lf 35738222026797) (lf 35738222026797)) (lf 64327672045589)) (node (node (lf 1187857) (lf 210014103650366) (lf 1187857) (lf 1187857)) (node (lf 89464347826477860678582280) (lf 1966213) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228420168508112928) (lf 139103053766869)) (node (node (lf 118209782161559) (lf 3162395) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3424579) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 16912924726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 128108608430249))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3187075) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 12617996333166656897094)) (node (node (lf 3422773267) (lf 1157561459784024256) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123428) (lf 12482723847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 6510338139)) (node (node (lf 48930482233365) (lf 3211559) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 123155503644696) (lf 132503030849709) (lf 132503030849709)) (lf 127008023044291) (lf 64328745951333)) (node (node (lf 6375596055) (lf 3244363) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 61030211084363))) (node (node (node (lf 6198790635083801870468) (lf 7852564565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 139269) (lf 56628540153895) (lf 56628540153895)) (lf 4362592287) (lf 48934106505241)) (node (node (lf 83418980840616371454885892) (lf 3547567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1053944579064422562) (lf 15704342535) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 828746454143238280) (lf 3522863) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959873587) (lf 125355600674856) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485861384) (lf 129757741613220)) (node (node (lf 35736342732825) (lf 3490135) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297241) (lf 16644636744) (lf 136901614297241) (lf 136901614297241)) (lf 16040714439) (lf 59930565189677))) (node (node (node (lf 1679517) (lf 1794235) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 13422362629) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 14967087323)) (node (node (lf 17044108140563) (lf 3178773) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992677) (lf 12482723857) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 106390194929471084095537232)) (node (node (lf 120407194820755) (lf 3522871) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 7084274890716363292816) (lf 3539297) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399019) (lf 16107880534) (lf 34638710399019) (lf 34638710399019)) (lf 8265082710607389065360) (lf 139104127590573)))) (node (node (node (node (lf 1204359) (lf 141303419363565) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 16913301604) (lf 35738221977645) (lf 35738221977645)) (lf 102762974708232082422267924)) (node (node (lf 1187977) (lf 141304224751857) (lf 1187977) (lf 1187977)) (node (lf 128104447402149) (lf 2064517) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 123709890928797)) (node (node (lf 118209782210711) (lf 3522845) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226795) (lf 2031761) (lf 12819226795) (lf 12819226795)) (lf 56630151012419) (lf 7181475939)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (node (lf 101717107859607) (lf 117660227125306) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 136904835899593))) (node (node (node (lf 1105927) (lf 9445818464107210014896) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 3383707) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 12617996332616565440534)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 13422878792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 6510338127)) (node (node (lf 84628054252200188107210760) (lf 3408169) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751766697) (lf 16107372568) (lf 106114751766697) (lf 106114751766697)) (lf 8486466154191170060422) (lf 107598678076773038304280644)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 128655746220096) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 59930564976683))) (node (node (node (lf 368645) (lf 141303956185273) (lf 368645) (lf 368645)) (node (lf 56628540203047) (lf 10200743941) (lf 56628540203047) (lf 56628540203047)) (lf 4228341807) (lf 53332287234073)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 2031623) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 16644374568) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 13208364209916567371846)) (node (node (lf 87045020344130017658339344) (lf 3440987) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 53331750412361) (lf 139104396091627))) (node (node (node (lf 647215) (lf 17249050813) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 14362001413) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356162593) (lf 1810525)) (node (node (lf 47830836387863) (lf 3293461) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 13422960712) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 106390194929469984315408416)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 102266795671606) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (node (lf 34638576115739) (lf 125358956118106) (lf 34638576115739) (lf 34638576115739)) (lf 6107603027) (lf 7449960551)))) (node (node (node (node (lf 1597587) (lf 132507192074449) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3424627) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187765) (lf 16913317990) (lf 106115557187765) (lf 106115557187765)) (lf 14765695172)) (node (node (lf 1204243) (lf 141304224686273) (lf 1204243) (lf 1204243)) (node (lf 101716168335497) (lf 10200743943) (lf 101716168335497) (lf 101716168335497)) (lf 106115557171377) (lf 139103053717661)) (node (node (lf 7896026205551422750854) (lf 3277089) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 98966247473176) (lf 16040583343) (lf 16040583343)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 126456320278586) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 136905372803241))) (node (node (node (lf 581639) (lf 9445818463007429755056) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3506559) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 14430027926)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 52232909938719)) (node (node (lf 101715631349911) (lf 3522857) (lf 101715631349911) (lf 101715631349911)) (node (lf 7084346957107568115856) (lf 100066832859176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933166964805) (lf 107598678076771388835266596)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 116561655005256) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 58830516477995))) (node (node (node (lf 9887797121271134814212) (lf 16712007864) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 12080021509) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 51133398212635)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 10200743953) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 1843297)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 105565196386356) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 13208364209366475784230)) (node (node (lf 123705863954589) (lf 3277151) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184553) (lf 16107864148) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 139104127639757))) (node (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 15033171973) (lf 26940786663433) (lf 26940786663433)) (lf 70922862567473) (lf 51133398294605)) (node (node (lf 84022336846697872777953286) (lf 3227927) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 14362484822) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 141302345490641)) (node (node (lf 6241361947) (lf 3178813) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 117659958689846) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (node (lf 11584834534455804051498) (lf 16644784218) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839151171) (lf 7449960495))))) (node (node (node (node (node (lf 548869) (lf 132507192058063) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 16107962464) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995625029)) (node (node (lf 1695903) (lf 210015311609918) (lf 1695903) (lf 1695903)) (node (lf 89462576903014139050622984) (lf 15436128358) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228421268288241696) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 3473689) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449600047) (lf 15302008932) (lf 7449600047) (lf 7449600047)) (lf 43435608825923) (lf 1153045214564942032)) (node (node (lf 85837127663781805736280084) (lf 3440961) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 128655075131446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 132506789404841))) (node (node (node (lf 172037) (lf 132507057856689) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3342709) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021037) (lf 2064624) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 1812127763) (lf 141303419248833) (lf 1812127763) (lf 1812127763)) (node (lf 128104447385737) (lf 12080701492) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728417) (lf 1826911)) (node (node (lf 31338296188951) (lf 3178789) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416605737) (lf 116558433779736) (lf 35737416605737) (lf 35737416605737)) (lf 118211393167559) (lf 1876069)) (node (node (lf 4228112411) (lf 3490121) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813353) (lf 109964048269376) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 9150666052579047833768))) (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 57349) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 48934106603545)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 105784551419033653416149022)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 99135754491495030974873608) (lf 129757943210180)) (node (node (lf 35736342749209) (lf 3408215) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 1071986469458493610))) (node (node (node (lf 1417349) (lf 2072763) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 12483338298) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327646) (lf 12765570287955624935450)) (node (node (lf 7822230220957683957892) (lf 3326223) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686309) (lf 12080783412) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 70925010313297)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568007182266614972436) (lf 123157382692916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 50033081294923) (lf 130857454854342)) (node (node (lf 123705863938201) (lf 3440993) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405433495704) (lf 125358687682646) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178579145) (lf 139104396091597)))) (node (node (node (node (lf 1204357) (lf 1080995317913600174) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 128658162139236) (lf 35738222026781) (lf 35738222026781)) (lf 102762974726248130400632900)) (node (node (lf 270353) (lf 2105473) (lf 270353) (lf 270353)) (node (lf 89464347826477860678565896) (lf 2031621) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421881) (lf 121510733455517)) (node (node (lf 100615985488019) (lf 3195163) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243183) (lf 1966097) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 1153045214564843680)) (node (node (lf 10805813397) (lf 3457347) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 105565599039546) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 141303419314353) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3219847) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 12617996333166656897046)) (node (node (lf 82814444134824463330082835) (lf 3162371) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560081976655523119240) (lf 12483354682) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 84626873552489231146975240) (lf 3227943) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 125354526933016) (lf 106114751783081) (lf 106114751783081)) (lf 127008023109831) (lf 59930430971941)) (node (node (lf 86441664369572614550798358) (lf 3260747) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 61030211084331))) (node (node (node (lf 7379382255801213173892) (lf 7852564533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199971) (lf 1187845) (lf 30239724199971) (lf 30239724199971)) (lf 34638576148527) (lf 53332287332425)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 15704580202) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 828750302635278472) (lf 3178801) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405347) (lf 126455112319016) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 53328528777241) (lf 3539287) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703145) (lf 16913072200) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 1639370194860736556))) (node (node (node (lf 1679533) (lf 138554170359994) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 13422862408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260913) (lf 14832853147)) (node (node (lf 30238247673875) (lf 3195157) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 12483436602) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 106390194929471084095537184)) (node (node (lf 837756402579759250) (lf 3178809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 16107601972) (lf 103916265447573) (lf 103916265447573)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 8264866511433774596240) (lf 3342691) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399003) (lf 16644751446) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335431) (lf 132507192107217) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3482023) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 128658296356966) (lf 35738221977629) (lf 35738221977629)) (lf 102762974726246480931749908)) (node (node (lf 1319057) (lf 141304224751841) (lf 1319057) (lf 1319057)) (node (lf 101716705222823) (lf 1187847) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 6715326495144419672198) (lf 3522847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452267) (lf 2064401) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 119859250413626) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 136904835899561))) (node (node (node (lf 73735) (lf 8892402629997261095088) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3408255) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 122609976533143)) (node (node (lf 84672462880915) (lf 3227907) (lf 84672462880915) (lf 84672462880915)) (node (lf 1400875) (lf 14227767303) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 6510338079)) (node (node (lf 84628054252200188107194376) (lf 3424553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 16644243480) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489704943750) (lf 107598678076773038304280612)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 35737953443865) (lf 16107700288) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 61030076801099))) (node (node (node (lf 630789) (lf 17181909224) (lf 630789) (lf 630789)) (node (lf 88858040197222780681601030) (lf 10201636888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341791) (lf 1794139)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703013) (lf 2031751) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 1008928926708908190)) (node (node (lf 50029859659795) (lf 3375413) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482805) (lf 16912810024) (lf 1482805) (lf 1482805)) (lf 128106595131529) (lf 13208364209916567371814)) (node (node (lf 87046200935750735069642768) (lf 3473755) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614280873) (lf 125358553464916) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 132507057873101))) (node (node (node (lf 9961593105864873607174) (lf 16980484317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 70922862583857) (lf 53332555817045)) (node (node (lf 47832447000599) (lf 3326229) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 14227767313) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 123710025212113)) (node (node (lf 2214830107) (lf 3473723) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 105565330604086) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3457381) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (lf 5704933443) (lf 61030076833871)))) (node (node (node (node (lf 1597603) (lf 132507192074417) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3473779) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472891) (lf 16108044394) (lf 139101174472891) (lf 139101174472891)) (lf 14765695124)) (node (node (lf 1543675923) (lf 141304224555201) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160359) (lf 10201653272) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 9298167940976811344076)) (node (node (lf 1253401) (lf 3391779) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 100065759117336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 2214846491) (lf 3375433) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 128655343566906) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 1122439) (lf 958563) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3539327) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244535) (lf 122060220711062)) (node (node (lf 46732801122323) (lf 3293443) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 6376087631)) (node (node (lf 88520954912905) (lf 3162411) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 102265856147496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 107598678076773038304034852)) (node (node (lf 12819095703) (lf 3473749) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 117661166649416) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 13355938164705535475786))) (node (node (node (lf 1286289) (lf 140754200363192) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 12080685108) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 52232909905947)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315365933) (lf 10201735192) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 53332690051161)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (lf 1044945627757707400) (lf 131407277777095)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 16644735060) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595533) (lf 139104127639725))) (node (node (node (lf 1302663) (lf 141304224522429) (lf 1302663) (lf 1302663)) (node (lf 57727649128487) (lf 15033475168) (lf 57727649128487) (lf 57727649128487)) (lf 70922862567457) (lf 51133398294557)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3154468903) (lf 14630469649) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 123710025113761)) (node (node (lf 2214830101) (lf 3277117) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (lf 5436448843) (lf 128108608659657)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (node (lf 11584834534455804051482) (lf 16913219674) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839151123) (lf 7449927759))))) (node (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3359083) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 16644833376) (lf 1548349) (lf 1548349)) (lf 51132995624981)) (node (node (lf 1695919) (lf 1720445433782452286) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678582308) (lf 15704563818) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288176160) (lf 139103322218715)) (node (node (lf 100615985504407) (lf 3490073) (lf 100615985504407) (lf 100615985504407)) (node (lf 91277957943850287122169894) (lf 15435874321) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 47833655337027) (lf 1013431976714698912)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 16107618358) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241787981) (lf 136904835915977))) (node (node (node (lf 303109) (lf 141303419347153) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3252619) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021021) (lf 2064632) (lf 139100906021021) (lf 139100906021021)) (lf 52232775720983)) (node (node (lf 3422740499) (lf 1157563659344150720) (lf 3422740499) (lf 3422740499)) (node (lf 128105521225897) (lf 12214255623) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 53332690034775)) (node (node (lf 48930482233367) (lf 3227941) (lf 48930482233367) (lf 48930482233367)) (node (lf 11215841098488869093392) (lf 117657945423896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007486189767) (lf 59930162520133)) (node (node (lf 6375596059) (lf 3162443) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 116561118134336) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 1925227))) (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 1105925) (lf 30239724216359) (lf 30239724216359)) (lf 4362592311) (lf 53332287348809)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064430763) (lf 15435874311) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 720660063086346376) (lf 3457325) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187619) (lf 119858042454056) (lf 3557187619) (lf 3557187619)) (lf 99135754527523827993837576) (lf 129757943210148)) (node (node (lf 53328528793625) (lf 3424599) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107875993) (lf 128656283091016) (lf 101717107875993) (lf 101717107875993)) (lf 16040714443) (lf 1941613))) (node (node (node (lf 1679493) (lf 1925339) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 12885426181) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 12765561280206010400794)) (node (node (lf 7822230220957885309060) (lf 3391763) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685025453) (lf 12214255633) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 53332555735073)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 93091568025196665124454420) (lf 125356405981236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 58829979623499) (lf 130857454854310)) (node (node (lf 123708011454621) (lf 3490145) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405299277976) (lf 126458199326806) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353741) (lf 139104396091565)))) (node (node (node (node (lf 1335429) (lf 1076488969238724782) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3506539) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 16107995236) (lf 33539064504365) (lf 33539064504365)) (lf 102762089264516544363790356)) (node (node (lf 401425) (lf 8657838145) (lf 401425) (lf 401425)) (node (lf 97318121824421) (lf 2031749) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 123709890928845)) (node (node (lf 118208171532435) (lf 3244315) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040468655) (lf 1966225) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 1153045214430625952)) (node (node (lf 12684894365) (lf 3490115) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091751) (lf 109963645616186) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 132506789388489))) (node (node (node (lf 1351813) (lf 132506789224625) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3416479) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 12617969311018801217558)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 12885426183) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 84628054252200188107210772) (lf 3260711) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 126454038577176) (lf 132503030849705) (lf 132503030849705)) (lf 7896134315035445444742) (lf 64328745918501)) (node (node (lf 10805829787) (lf 3342667) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 125357211287616) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 59930565173323))) (node (node (node (lf 7379454313395251101828) (lf 7852433461) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003266595) (lf 1089553) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148511) (lf 53332287332377)) (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 1966087) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 123710025162911)) (node (node (lf 828750302635262088) (lf 3211569) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3691405331) (lf 128654135607336) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 1892455)) (node (node (lf 53330676293661) (lf 3359067) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862) (lf 1639370194458083372))) (node (node (node (lf 918828892453732484) (lf 17249050861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 14227767301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260897) (lf 14967070875)) (node (node (lf 47830433718291) (lf 3227925) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 12885426193) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 106390194929471084095471648)) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 16644472884) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 3375461) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064422427) (lf 16913186902) (lf 33539064422427) (lf 33539064422427)) (lf 8855446076609906966672) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597575) (lf 132507192107185) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3359091) (lf 55528357437477) (lf 55528357437477)) (node (lf 11658630518499585654812) (lf 16108011622) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 102762974726248130400518164)) (node (node (lf 1450129) (lf 141304224751809) (lf 1450129) (lf 1450129)) (node (lf 97318121824393) (lf 1105937) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744825) (lf 139103322218653)) (node (node (lf 7895918115861830975622) (lf 3178785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226791) (lf 2064529) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 14832607389) (lf 3162439) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168998) (lf 123157785346106) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 128108474212521))) (node (node (node (lf 188423) (lf 9445818464107209818288) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3441023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 14899929286)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 58827026571307) (lf 14228185172) (lf 58827026571307) (lf 58827026571307)) (lf 1597507) (lf 52232909938767)) (node (node (lf 88520954929301) (lf 3457321) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 16912678936) (lf 132504104607917) (lf 132504104607917)) (lf 1646665) (lf 107598382910851810972958756)) (node (node (lf 10671579287) (lf 3375445) (lf 10671579287) (lf 10671579287)) (node (lf 11511025036863824265240) (lf 16644571200) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449731143) (lf 61030076801067))) (node (node (node (lf 630813) (lf 140754200363192) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309023) (lf 52233044189211)) (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094042157) (lf 2064391) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 1008928926440472734)) (node (node (lf 50031738740763) (lf 3391797) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 100067638165556) (lf 31339638579237) (lf 31339638579237)) (lf 1044949476249747652) (lf 13208337187768711561254)) (node (node (lf 87046201075363972919820304) (lf 3490139) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614280857) (lf 126458065109076) (lf 136901614280857) (lf 136901614280857)) (lf 12396576851988690042896) (lf 132507057873069))) (node (node (node (lf 1302673) (lf 16980484285) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 70922862583841) (lf 53332555817037)) (node (node (lf 47832446984211) (lf 3162391) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719399) (lf 14228267092) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 1946378261) (lf 3506491) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 109963377180726) (lf 101167217803412) (lf 101167217803412)) (lf 1053962173263995074) (lf 57731139051561)) (node (node (lf 2885984291) (lf 3506533) (lf 2885984291) (lf 2885984291)) (node (lf 32439015923739) (lf 128657491050586) (lf 32439015923739) (lf 32439015923739)) (lf 5704933395) (lf 61030076833839)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3506547) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665325) (lf 16644915306) (lf 103916399665325) (lf 103916399665325)) (lf 14295793812)) (node (node (lf 1812111379) (lf 141303956250849) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402121) (lf 11274616839) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728441) (lf 8265136760400524181660)) (node (node (lf 18143619768341) (lf 3424547) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 102264782405656) (lf 1450033) (lf 1450033)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 2214846487) (lf 3408201) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 16107651130) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 136904835670185))) (node (node (node (lf 1237127) (lf 958547) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3178881) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 122060220711062)) (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827831861283) (lf 14630838362) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 6376087583)) (node (node (lf 101715631349909) (lf 3195179) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 105564391079976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3490133) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 119860189937736) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 13355938164705535475754))) (node (node (node (lf 1417361) (lf 140754200363192) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 12214255621) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 50033349713947)) (node (node (lf 117110136348821) (lf 3244303) (lf 117110136348821) (lf 117110136348821)) (node (lf 90673421238059478307651620) (lf 11274616849) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1044949476249747592) (lf 131407277777063)) (node (node (lf 123705863954585) (lf 3342687) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614182553) (lf 16913170516) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595529) (lf 139104396091621))) (node (node (node (lf 1433735) (lf 1153060608667254972) (lf 1433735) (lf 1433735)) (node (lf 57728185999399) (lf 15301640197) (lf 57728185999399) (lf 57728185999399)) (lf 70922862469153) (lf 53332555767885)) (node (node (lf 84023517546408279781031942) (lf 3375385) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468971) (lf 14630920282) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 141302345490593)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930775) (lf 123157516910646) (lf 34638441930775) (lf 34638441930775)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 3422904355) (lf 3424615) (lf 3422904355) (lf 3422904355)) (node (lf 11584834534455803985946) (lf 125359358771296) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107586627) (lf 7449927727))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d452f8a8d191e296c64d828d126224cc46688c31462255c6538a6302b632dc486839b073e169c45983c508762374533807506060d7c23e888286bf0d7c4208368994f323c52d8027004a0d141af840914ce0f141cd4c9b847e297c65582f7191e296c0288a4b00022914654807511ba22cc486815b068a329c64d83fb197323344b74ca98b4e32dc6548a62996f32b41cf4ca98b4e32d4533847908e6323c52d8345193628cc6544cb5949a291c1e2839d08ba116c0444cad949a291c230845f0111001613e823f024a068c0748051004e008c0008a45000a297c07f88f9116624340ad8a8d191e296c6598957118624cc656828c99670d14013802506be10245488a671963225c657c3c510b132b611f8c8f14b60d146538c9b119a32a4655c43b08e60e741e28a66994f0c7c0e18ca699530c7c0e1896f07f6329e203847914ce0f1463c84b4993f29ac64cc5290c75266627a856092a3151c35b8938800b29cc13e823f024e04940d180e907020e0c1258247150625445468c7d14d60c7c5398a83038601445258029004e009401180050002291464f807511ba237c45988b7121a26640ad851d0a8e26744cf88cd118625bc518895707f6101c23c8a67190a329c52d83651522213444b8c98994f0f44442888d0969327e18f81c3004e009463f899d133e2334461896f12ae327c1fd835f14c6296c6458a6718f2106c1e884b4993f0c7c0e18027004a101c23c8a6718f212d41e88a5b06ca213464cca7f19231dec42a4c7991422a2245dc5470d6f23244d2427d847e0bf413e86b7049622ec3b78a89151a2a44497c89310a922ee52f81a318f20fbc1fb812501d2324235bc27d03460bf463c83ef07ee0fd411f8127024a03a40288a4b004e00940018001148a2a0c64f8a5f04b224ac496892f116622dc45d890d11be23f40ae807501fe1adc2fc8c910ede2a346478a5b06be255446689c31931329653381d114f5328e4e38a29146d3246013802500460a3449988c312ae324264fca83047e049c09281c3149a291c02a8a4b0052009c0128023148a03d453989510ede2a3463e8a6b15121d9c3b487f1100e140c6498805011228c44668955133a0d7c2a18a5b190201d446d88af136217640e88a67192b0f4445088569927220c4468854990317442e98a7b113e1b3c386495194e62a0c5258029004e008c0028a45051a24e446489a5190229ac63f854700ea147446f8943944e266213ec1a305fa31e41f783f7023a291c526802104ea012c11f8127024a03a40298051149600a401380250046000c0008a4504fa250c0ae895114be324c53985f9192a326c46689c3142e327403a88dd116624fc161871910922a346478a5b06be213c426895714de29fc54888c3133e327c650ca6b0a1e151a64fc5f909ea1e4c2ae88550a06225431586a714f532762fc86b70a2e18aa64dc027004a2554648c35f1922296a64ac5f914be0bf411f8a4b004e00940018a451506096449688b711be01d435b8a8d191e296c1af895512ae233446189c3133e32543c38c998c56140c3b44c97909a29fa649ca5f05fa08fc07480531496009c01280030002291431280ff11f223ec47e88b3116e22ec49f88df125e0b0c03a82590e321fd45468c8f14b60d7c4aa88cd13f6324a64acc7f14d5324e31d85030ea5254602881a300020bf463c83f707de250c0ae827d047e049c09280e901ea092c4a88a8c990717cc309495194e62a0c18f8c7907de0fdc1fa81c3149600a40138025004600145228c7d14d6254403a88df116e266428e8547133a267c46688c31462255c1af8a5b1916299c1e88c83190b1a9431c4951804e009463f899f1186255c1af895114b5320e641888498ff00a40118c7e92a3014452580290046322c53383d1190a254445d891b03ae174c354854b133a23345188c8d910a223442c4c7b885a12d24a1c27d05fa08fc07480531496000c522890b121a244445788b31176237447c892b128601d41618c7b14b6323452f8c91951a323e1df839a991b25341258a83151a3214645c1d114f62a24644c781190f227c42a4c8580a6292c1944c83911a12d42168a90990331f45464c7b847e049c0928029004e0094011835f12aa255c46688c313f6267c63d80f5049629cc5418a8d18fa29ac63fc5470b56152a63ec5290f0e1da263dc0030002291407f82590a2e1c643fa875298f3014c02880030002056c160891118ef284c4a14c7586860e9412583650eae2554639ca3313f531c642584dd0e7131be388873498db17cc4244c6b868628c451b88cd118a25544c0896506c6121408f838698d31d243a385a10fc601ba633c7490e8e168427c4c658b963192503ca33140d319618d808898c71c4c3e14c6193f6317e519893098bb03e407b8c5698b70e143aa8c5992ce280650a8a0098af09441298c37986e002a62ac0b70c21314e05b836498a3231c4fa4c4f81ea0e1a626c24b0709311e62389c2989718dc6144c49918626e43084c47919a26da622c76f10a9310e46e8c4180b6234645988d0915b22b40054c3f8016016c4568a2b119d1f7651989608fb71f743ed806e987b11444414c3b8a5218da61cc4dd178130de03a88b1145a237261ac8dd00e930ce085863a986309943b44c2f81ae187a616c22306ed30ae06e861e98532f745f68641180d) (q (ReplayFast.packedGroup 6 0x29fc42683649a4b092c5418cdf8f022a22093c88d09120bdc4468051149600045228885110616e403a88dd116624340ae86ab14f622545464005824e03d40028a6714be337c5464d23878a228c42c4d218c5616dc4404d15919a28c44424cf5885a0ee42574cad867212ca002c1d114f611ac09380f514be070c68a8005151a32dc5488a4d1a36296c426884f14fe29bc34888550e121c3c3c9878d0b7e17b4656806b00da1fa421b887e824b0dc43a5400583a229ec09380f514be00140928a8d19ea2a4268fc28914ad340601480251a0133d6013802519ea347452d8365068a343268ec8951a370efc42c4d1989ee186a68bc4f700dd34560938125000a03d452f81d114f62a3454880e919de296c013802519ea0d7c687c4091a1b21945314cf5912a33d452b8d0987922162680c5f10c2533d64ab88c31266225401380231a2933be1df839899d7231c49b4ca7909225545198a16824f049c5468c8b14ce329c531845114be337e1e28cde99c313ac30d4cdb8fd601ba669c3c50731331e3c48cb587b6215a652c2070589322e0d1805100022914221844702b603fc4868a2d11f1075e295863e824f29cc002812501d22a346698841024e2a0c0eb838514be322c53383c51a3a296c4268d0c99271dec3b241d783ae295c013802312c2259446688c5126228dc1428289063e322c3b78a67192634243f88a5b15122134450883314fe1f7c5484c97914621520ebc789198d049e6698841107a2a345398005024e04940d180e900a20004522874f08fa297c07f88f711f223ec45788b3116e245c48688df02b605740eb8a57192e29ec0e886ab14ce0f1468d8ca514b61ff4659888b195332ec4aa4c97804e008c6878a5b1a2e32ca0ebc3e914e620f45268a4700a2292c1e48c9714ce075c3558ca50b4e1ff465a888b04c228c404488cd08ba255467a8cb314b532965258a4500ea1ffc4458a37118a27fc3aa876f1951325e1e4846b03a229ec680885b14b61e5464b447d804e008c1c28961119a24c423e8a57194a0a2223ecce119d6074423e8a7b0f3e1e545358cdb14fd334e5398a8d000a049c09281a301d201440008a4519a6297c07f88f711f223ec45788b3116e245c4a6890d11be056c0ae805300a2292c0138025004633bc52b8d191506322c53381d70d56347452d834506ca25544ab88cd118628c4499888b050a0bec1944d1d949a291c6478cf504d61174044852d0c75346652b80531496009c01280230e9e346453d81d10d56299c68d8a5b068a0d944aa8957119a230c518893311160a143ff83289a370f145238c8f19ea0c5c137820506e6124442c4d19804e00940118d0f14b60d141b28d1792ae230c4998cb71a2b31141444d0f877e343a689c28918be28c2677c3c919de2a0c688c265073533be0288a4b004e00945228d1114ce075c3558d1314b60d141b28955119a28c444587fd19dd344e5268a47191e33d4130845d011218e42e4863a990700a40128c829a230f240e88a7b1a1f32dc42c4d018792323c1cc826108ce335e367863899a7340452d8cd714ae334c5418d09070a21146458a6707a2343c3b7885a9a1f00a40138023051224cc46189f10e72343653f8d0b8ef6216a684c0270046258446689310512322c3b78a6707a232a2683c3d110ad334e6698ca58ede2a2442a889f11423292669c02700460a2449888cd12c227ec1c2884519a61d5a66bcd0114b6335c5418d058f123302681cc7914cd3406013802506860d941c28cff8fba255267ec67514ee218c5484cd799ae0d0c52d8cc119f71e6c5444cf9918627f266bc027004a0e144b088cd12aa0d9452d8cc119d61e7c3ca8a6b14fe1c4466b4cf78d56221267ac3b9073133ce369863e99e30ce425a4ce38fe21d9a002c0e9000a338c07a8a5f14ae08fc54683c9073533be3ff807492bf232c4af4ce399c6001452b8ceb151933b61ed8339056133ae3b78cc699d310bc0374ce787760e6a671ca73000a295c09380e9151a331c3cf87950f1229ac53f8a830e22338c66d8a7a99cb23244df4ce383a2338653383db19bf2a4466ec89710b1336e66b884d14b62a441ea8cd9912a216266bc029004e008c39c89f119ab230c4cf854719a7140c31d4cd18c26333e4fa8a15137933361b28ccb937e33264f4895c998f11f453383db195133164cf8cc3945e26e2660c3d510b532fe1b28739197b31444ad4cbb946628c2496c23106e509f6286875280ab1c4439c4005824a03a413e80050ede015407a8a5f125a2a3265bc895152124b611f892d1957298c653c865152124b66478a5b194e0d144aa88cd12de32ac5338409125932ae1e28ca998f2215a496c3fb08760e7a2a1ca4b0006291403a825911be0c06513892c80ab00143b7827d047e04940d180e900a2292c0008a4514e62a3402a8a5f01fe323c47c88fb14b622cc45b890d11be056c1a28cb312aa23344b7854300ea0c041fd84091522299c64dc89719030f1442b454394be08fc546876f0b4e32d4533847d951207446438a7a80ab08fc546876f024e070c5268a4700aa292c0148023148a0e0c1258247150631f45358a890ed21d9c281852d0fe2201c0448c93146223344ce8543190201d446d88af136217640e88a6706d3228442a400584fa08fc09281a301d201445258027004a008c0008a45000a) (ReplayFast.packedGroup 6 0x33544dc4cdf8052009401181d1026a240446189b919fa0e02237c027004a008c31c863b0d4a21642e48d3d118e24144ad81351a1a11bc223835f19bd34f642a876f0c76140c01480231346151c6a24d0d8a0621545238d3d1a1934ee26385309a1b21543b78029004635046a34cdf99be297a655cd031a1a110c6554d338ffa2202686cd0314e60014074888d1a1a3542695c3bf10b53436012802303a2343266fc3bf14b500166a48005151931e63f0806e9277232c49d4005825200145338c791abe296c6578a5f0686337c1c18d611266230c4ab88551aba213453f878d1511337e0948c79196f34ac6a7400594e603a40028a5f1a6e32dc66f8854926b28a449a4d0f997627ba65bccb714f6346c08e8a4700423504535865114de18e431d86cd0a62006c263861f0c361a4c0704cb78ca63512142c027004a008c4988955050a11b41af4c9f83820c5c233400594e60014223812901d221545448d0f0f3234fc535865114dd00165398129000a03a4223888d193e296c1a18d51004e0094329864f14d629bc31c86a5110a28c451a88cd118625544e88365107e21345488a7f09ea186c339868b0cc629da64fccb71506327c6a84cb7823a291c52680211ae2012c52b888d08d6092c6998cb714f622a4329864f14d629bc3cc863910b61a944428d3b0ee629fc27a861f0ac20dbc413874c9ae3185c53586531aa332dc53d4cfb99a231c2002c00515190156014802700a9231627a87448e7b1f9441d40538fc220ea028c7e51aa1001600280531a9203d452f80e900a210ec6778a5b118a299c1e28d6d073a298c63c83ed10ae22cc1d9873d14ae23344fd8cfa918b0ec445983ed195522ee67d850f1176280a028c1a3000a014c07a8a5f1a9201441d08d371a36296c1d988c49ad31c443a94cfb8ede08fc132879f0f2a2a0c5358a7f0a1e328638887568e7b0e844ce8d1b14b60ecc52b8ca110ad1cde39b883d0e7932863b780290046331c3cf8ca11505231652b8cfb10ad01460118025026a23fc4668a31120623144c280511ad235be6578a669adb11641cc4d6b84ca1d9a6b4c023004a04d447f88cd1462240c462898500a22a444328a631a36296c20488b280a322340288a67114629ec6b3c6b111090146446848900a2292c0008a45110a220c36086b905f623726a4c6490c962a3453d8a6b196e3502659c9f11265322e294876492df1bb4486c881121732ec4f048b3804e0094011813506be049e6ad890080a7049c5468053116621641e2890a9167000402881a3148a049c1be80ff11f222cc486805301d22a340ae865514e625bc485cc8b14cd014e546805103460004522812706fa03fc47c88b3121a056c539800501d2014c48583a11966216268fc317011132ce4858c79111a299c1d883b514b6352452b490b804a008c09a89011186255c6598a5b191e33bc18b8d1b18f20fa44854053951a01440d18001148a049c1be80ff11f222cc486815d0caa056c47d88b711be24fc539800501d204a402983c510b225be1e288a30c7618e42e486d508ba0e62029ca8d14e6014c5258003148a299c68f8d1b14b632cc1a2840912aa255c46688c312de28c44c183fb09020bd403a8d2d058535963c688549aa71e0442a4d2d8d7a1fe44454d1f94ce0fa44468d1f14b632cc20489591a5a12126a5cd5b1305347e6478cef062e242e233837f838218e2093c0050346297c0938a671aa60dfc1c18d4b12162a322d7c5af1101242e5338027004a008c4858135120a231c49b8d1f10a9358e1ed88589217299c01380251abe296c6b089331186255c1af83ed00a60144000815b121622bc4bdc97b082d358601380231ac229ac3298a7b192e347e42c876f07b6347a6b0c855004e008c3b7879f1a3d357e1e888589abb009c012836510b20f4452d4c75804e009431d885510b2140c294876f0f3e1e4c1e88a8314ae29fc52d884d0e2231d26adca2f12ad354e6a58d2b1aa535666418a771aaf1b1c31c4d539a96354c1d08859151935564cf89f1945e27c26a9cd4f151935463f3806e9a9f009c011885910aa0f441ed876f14b6295c1a18289070a35363ee8930920f27a44834d4b98f22a326a4c029004618e4660863b0d4a1dbc3cf85031a8f221453588bb1475349e01280231a1b04d447f88cd1462349a093c0e9024e34346458a5f14e634e454683ab1a7e29bc3288d459a8229aa6a1c79910a9350642a8799151134fe523863910b22154352863b0ede172469d88851a7b223c5488a8914f61e643c086910a62131c30d4d3b804e008c5188a37119a2314498896505120e1452b834307aa296a64fc653193d34e65468d379a662a4269ac7f30eb534ce4498a889a6313c430d4d2f92c228cc4c04d0d94e6049c52f800501d20e0c6868d2a9a5b28a44c24d2b951a21546878a889a4f32144424d0f8f021e6c541824b14ad34365468a91111a08fc1d5889514f6194c5358c7d0c722a0c352824b110a295c518879f119a33044c08a5b1a1e121230bc79f1981049e52f83ab000a009401181270269183e44285b911050e06307883f0c2d049e47f88cd12c2049c5488447070a0d2c686412783460e041c18a91120623144c288ff119a28c40938d271519237603a815d11ba34a6516890c9a4f24044618957004e009442c88551a4a295c1ea879514b6))) (q (ReplayFast.packedGroup 6 0x37de1e284b29beb25444f04c5f90920a2462f8a168117022c58b4df381ba053a6f8c45915d937be04a80931bdb042c1e5814c8117022c03d80770d161a4436a4deb8e321d4a6f4c34306c1379e05b84cf0c3d29ee426821918dd258653d89608117018402e808b0cd61a7a6f2c2190e71378e04c809711261e0441c4ddd8c1a31cc4db4dcd8a521e1c2af49f58c9e23360e886ec918f030c1b248c384961d52045cdcd15ee1a9433986f70d8e2bfc2f98b1310b221546ee8b0901162b9446188c715c21e6c58748c796122c14388884f0ede0864587879915e6137463889ef13ea23344638a17137a212430a834301862ba41e58adc99f30d0c12588490eaa33e450c49fb870a26e651b896594522592045c3a11a3624e46af83d515d22b745788ae101162c14461c78d161d022e12584470ede17cc4258711161e1e6457984dd0ca2011c30689b7137228cc4618961139e27ec49986610eaa1d5c14485b30ffe14240454de1946e377e51489fe9bbb21543c08b0e9bb7212c10c8361197a31c26ecc10b078605326ebc0b70c293756085814c9ba7272c4f489689ba327145178a189b9f17c428784dd0c56311c3064dcd80f601dc33586d8934b26946dc4dcb81ea18b26e1cdc306c5372626e860c9b8f17c43064dc5812e024c1e48d749b8725444aa4c61911e31826e0c80f106d36fe1e28ae89b7b224c58b4dbb87aa215a6dcc5f10c2136de0e386f09b6b09a43b44db3912a2c4a67bc44319ed261e51e84851197232c4c34db18a1e36be3f987529b5b1ac44404dab83a2011c1da81349b53111c1c24da7877e0dca6d2c09701260f241594da388761144258841d15d936863f987549b3f0ee425a4d9d887a0e1a6cdc8630db1366626786209b2f1c4c3e484df0e6536563c0889310ad364e4b08a3311fd364605b83769b1f111c1c34d8d86962122458ca2d1161362e0e8848a9887310c03a4d89817604c254ac343070d293605f836283f31024242408b952a29340458385071607e41a780f1186d233e467805a9b0f17c46c2c0c30c2122be6688732915b22bc4564d838a1e18aa6c0c0c306c535fe26e8d7d8e66333c3064d7b85760afc331866102a605642b58567187d35e665e8734934f28ac4d34d778992164c27f40538bce014a6bac265056133a62188ce89ae716742cc87449ae3201c13387669adf0f041cb4cd58a5a33523f7c5a300de1a5c3f7416382c619c26b0c59f09f135762958d590eca18fc4038805022602226acc01d0a561d943b4880704d935462cf84fe9a9f201c41c4d419a82303a6a4c76f005e00c453687770e922a026a3c3b31a8b011c09a4d4197921ddc5a84d3f9a7e2f143bb8b4c9a7f1dc43b98b409a7b218c69cc6ab17f534de0d881bd0961349e1ec81e90299349621683749a1b149c3b24d038f061d9a67ec43d090933c619c84ac99bf096c15749a3942a268a66ac8050ec932de11f876c9957140c3b64c8589ea188a63fc4511acd31d611f876694d70f5c42b48c1951a230469c846e94632334518888a92af08fc1cd49378742215a02ac76f0f261e1c02a48c1951a230452d8d3912ae20f44268a7f10b2000452980e907960f7c52f8a5718fe29cc42a876f0f261dec49b8a6b150624c42878c7498ff215431d876f0ef624dc2818a83126231d612588cd13f61d5a4abc8590002294c4608a5b004e00941e583df14be295c1a1836512ae230c4998855126f009c011876f126d31863588a4a94f728cc4f74a4b888e2212522c6b11ace328c31549c79452271a4e1cc6105112696623862a92a328cc4e1493987ae216249bcd25051123961eb885a91930bac1bb48c18002294c1eb8d3710b122ee63989ee80ab015454148b783860532000c0011519015602a8a7e916708c43b0c7910e8d11de21a843308ed16be28787528b5b23dc51589168a8716b42d7447d879a33c223bc7e500dd0a1620d8372800b01d446088e4800303a400080f514be0a141d0800510b211dc52d83b11a0511e6687888088ef0e8442d8c8f08ee295c1da8d0288ef1dbc01480230c2e1e2453588bb150511c64fd8a3313390a16002800101ea03cc69b8a5f050a35bc0e88a7b0386346c52d8029004e0094011885910aa35041e4876f14d6295c238828d126624e446188c9137226942a585d115221c3c3398691070229ba238c76f004e009423c835f1512256c3c0878d118e2a0c53f89f5109a0152142ca5f1ade008c0128135120a231c4d1893714be00a4013885910aa35041e4876f14d6295c63f854705120a34191850f0a85000653980e900020a14237c3a110b10e0e4dc8a2f13c50a166818a4d148e0eac1d883b514be296c52b8cef191e098431d86390b9207040444001995629cc00280e90002299c6578a5f050a0e0c6578a5f0052009c0118c750c76216442a8a6b0a060f6c3b78a5712a20a22142ccaf196e297a000c0e9000a29cc655846f035210ec5258001148a11242238a5f01fe0e6468d83c9073e23ec52d8a57047e22dc14288df119a01d45188c8508fa2a0c699847708e222ca23ec39f0c761d8442a446f88de29bc23e888f14f62a2442a876f0f321e345358a7f19aa212c6ac447d88de29bc6a08a6b19be29ec42c88550ede33546ac883d1082213c4258a5b14fe0efc1ea877b14be295c541824b08fa349a66ac0290046) (q (ReplayFast.packedGroup 6 0x28cc48f49899466273a183c989060d0b7e4c482de91c3262447041ad931206b20c2c989030925e64c4897892132624484491393d2244a46cc9e911b1252e4f489d6929327a44e544c5942a1312474ca1511d1080e50a820290a3288c4284947944a2142424ca211091248e50f88489243286c424491f942e212248eca1d10911c8e4f68722898b2634262491593161312489c98f09890c1e4a5830685bf252416f48e9928e0b7a101c9210405239e48e820291c7247c10148e19246080a0d6c915035906164898184815b239c05648d991d202b203ac8e300e92356470807480b7236402d48d391a6016a45fc8d500b5002e45f800a917b22f400548b99172002a45ac8b500153b2e3898c6c98d70e9c6354ddb8eee376a71ec84d1c79333e4258cce9c731c4471c4d7f8ee235fa6aec0171ab9356600b8d5898af00e462b4e6b808639aa6e7c84b1b9d11de3ef84769a6b1c6469a485d87be2172734c0431cd132d63ca8cb49d930f7c74b4ec78786396a53dc77314f5365e4258d9681fb00dc07e4329811e0ca2193c08f064d074e04681d283ab02340ea40c9804a0322065c02501950876013821c843f009c10f40ff806e03fa07dc03701f5095e01c825684ab00e412a42598072096228cc03b0a31147601d851c8a3700ec28d44e38052138a270c02909c1176604885d88baf02442eb40c7804a031a762c79310b531ee44b8c7a9caf026472b4d3b808634ea6b0c0311ac137163c48dc49aa300c46a84535808614d2297c0430a5d14ce02185328a63010c29844fd806213f2027c03d009d17ae04c85ea8bdf02642f745ed813217b2070c02d01c1038e01680e281cb00b4072433d812e0cf219dc09706750d0604b834083d702540f541f1812a07c2025c03d0095013601e804c83db02540f64c658086319208ac03f0229045e01f8116823300fc08c426d808209b208dc03f023513e601884f881cf00b4073433f812e0cfa11ec02f047907be04a81ee84e301041384273808209ca137c04104dd13fe01884fe89f700c427d45018062140211dc02f047508de0178236847300bc11c4235805e08d271dc5931c7535de0188d769d871e5442d4ec183a20ec42424ebf8bb6156275ec1e309693aee2e685bf10713ae641985c110753ade2638768941b28545064eb58092053a4acca2912b128265178a089d67179c38547d78faa1f5c0374eb18a5a173a46dc8db00e937ae2878dea9d5f17443784ead860a0c0c1c24eab88ae3aa635a888491af016c4ee88d69d4f1ae4752c5f90c553a8e419859d10713a861a180f5074e0e246e98630916322c400548d180b623444a74993944e264a17cc2f905ee0e1274fc8471b953a7602481449d371744281855e9d331fc428187649d2f01240a64e958ce61bb2749cca31b953a463f988809d1f133c39c4e8d8d4a18da745c79510ad21763cf885c9d1317e45e84e87914a17a441c4e8589e61d12741c23f01d20e7263cc7e318f13a0603a88db1299265e51589969cff1cd439b871509c139f613283969cf70d2c22883fc9cf330f44418e7788862dd273ac269073d384603580690fd91196420883f01ea3844738437f837a0dfa231c4650106118a739c6c3110939c607a864b0c5d39be4228e23110527fe4ff8a29146e220a736c131025e07445a48047178139ae29785bd0b9620d2734c46118c9399e34d869900dd399634a869700dd1abe35786f10b5618aa248c49f09220e5a731c06b00da10da730c1c108cd397e3208dc69cbb0ddc1b9819301c5396e22e81070731319e6338e5980621d2272bc59d0bd535fe3888d7e9cab0ea41a5843d0709394e3cd8dba9afb17cc3268d7c943328644244e5184961c6462d4e4f844a1d1a662ccc50a8d39366aa85469c97092c71887529a3f010468f4e49805a00c430f4e4797222e3c5cb8b951b9319342f98dc89c8b1e343a64e4385ce10da720c34506862dca71fc84f109a2f52636c4dd18da1ccc6288a1c9c7b086471e8a7a9ba31c443898c149b1b36346e88dca996732cc14448db9456236a71eccbd06c138ee26485729c731d4c45d87329c6f21246e8862a88ef2a0423b8b669c6b01d407d88e1142623f2719c34506c1333e3068ccf0e7138c662c83849c5f33143064e2d8686313a54cc799153138ae11f87569c07026404985030a1e380a4ddca29137527ce51489f29c5328dc481ca291205388e7118a389c4f22846a94e259142357a6f2c7110ee637924d0ca29134125ae4c4896a9c4728043a94dbf9b7e2c4a710c62b0ea6370650089c8953302640498a9900f6157c2b084e70a692c2e04c80970fe21fcc41b87d3161536fe7108b1710c221d45878099012e01e403d8d531b81368e04b80950876368c6df84b29b47025c04a8da29c4321c458b4e1f9bc222026ffcdff15c9387621d83969c371dec3b349998f26026404989989c0f026404b8e069c2f385c5874e199626385e3ef8099012e224c3c6883a999308c43bf8748937f26fc66483629c2b110c4414e1381ea0eac6e584471c23374c1c34c7b812e02541e88c7a9c1f1c4c39a4c5d870e31741c248df91be01d2706c7790e89382e3f888369c13242c3764e078fbe20da702c9b9070d279e4f489e69c0715645794e0181d20e1a6ffc09501260f5c6f94dfd86f2083439a4dfb83a2372c6fccdf50dd9) (ReplayFast.packedGroup 6 0x25244a88a3b13c2221422984431dd916b6315862d0b6214e437589e11976221467e84531c69048e32085f90cea2c0c5618933138a278c51a862d0dda221467e80e90386067c229844317022ebc77683c509660ecc0918857073a0c7c3b7823f051514fe1a28eeb0a7e17cc2d68b4915be295c54f8b450cea190478c8cc3131a183438884dd0e522d345a08eff0f0e24da78ccb49168a19042f989c51e2f28d4316888519fa03a42218b3b19a62cfa2d6ceeb0b5a3c4c5f18ef30c9e2ea478acf11164d3c4e322864116563bcc5d68f1187ba2162787c7111e1b33f44c7c98d146916b62f98eeb131e16b46048ef3175a3c2c4e28a350c5a33f40748cd316fd3c2e1a2898d1e131c4c4d4c861180516b62f983450cea26a44e289e30c5618b437586ed0b5623040cf8f09074a0ebc1d985ad0cc6274c4dd8f05124116b60cf815302b2074c2d680fa9e1302442d5803b043217cc78487150e2e3c144db89c11312257c33186611c66054c0ac857d1df13c1638b87150e2200ec3068db909ba02f47824f09812208642f983451242248c42489d319ca257c33186611b72291c71981530afa030c20781d3117e246a4d4c6750be60d146618d5b13162634641860d1b72291c33186610e221c5438b871309ba137c06280c3017a055c783862b12a2278437586ed0b52074c2b689a912353c1e01d85b11e0b146c005899a931f08642f98a7517de2bec57c8ab917c63bcc33a8ba91e06278c51a8cfd110a2dec22a8453078a3bb41d9898e9e072ae457c8a73068a330c4c68eff0c1a1c441d084dd17ce2ef43c388568a7f3bac5f88b4717fa2f84237853e9e031c4c53cc86117ed14fe7798bab0be208643208aff14f22bf455e8a771dfe24cc4e289e3146a18ac3168cfd110a22040748b7d08aa114c2db83c5000a215c1ce89b50ede08fc1438289063e12cc25681c319d21bc42bd853f0bad3bfe1a28cc31ab626341b28e330e2a1c5c06280bd081e22b44678efd8cfe137c3064efb8ada3bde45a89aa9deb30a47758bdd151a301c5a98ad318222fec5d08c2717da2dbc33a85f3068a3bcc77a8a37146a28ec4dd89211316279c77b8db89deb2e847798bb7068a19d410c8b1115a62c4c5478a8d1dae3bd41d083c3166a030c1b28ccb1b713be62078c3e9def1c5438b86630dda027c0bb80c3115a055c48b81d29deb3bcc1a285f30cea0864442888108aa114c4c783b31dda27944f189bb138e24844c586110c561c5438b8663013e16dc61b4eed8be619d437586ed0a86235448d81d302ea05f433186111376274a4c7c885131e27944f1895913163bb4719498f910a114c22a83450dd61bb42a181c3186a12bc4c7840719d238cc2bd89551312247c33087150e2615b2779c443148e32a44424ef19a5230d2777c5f90c593bb61f68662948f10245234eeb9dd22fc435c8be29dd31aac3588be09a7b34f46034ee786960e12772c61f098e18ea771c5bf0b92157a6c5cb49167e362c58c4ee181be10ac1ba4edf81ea18c276ec1b503d93b6e63c806f09ee1d2a76cc3150632082a76bcb8919fa2e8276ac7830ec917162e485c509993b4e021803f0c753b4658f8cfd16393b3e5ce8cfd17093b360e886ee9d97172429a4da18e3236826e7ce591b9d39de221845116e939664428cfd1ced38f667e8b869b9f2e345258b729aff1c4c3994d2f805e396267ec45111092b6604186d695ab00bc016837695a3020403e86d6959b301c59a86531795013e049804e95932b1459d83ab16312b161da83a916392b065478b1300dd2afe59480f516f92aee30f81950c352ade0888398954300645504ab3980e2fb43248b34956301ac0b64a2f808601043b64207840e28ba556c3a107ae0efc5998b8703a233f2554cb1b07962d5a552cb8107962cb2550c0d7153b0ddc1ba82eb046d2a5e27d861a95271e1c42d4a47868a0ebc10c8360946710f41d48482945f0b8411a4a2d869610f41d4824b070a34bc2414a2b842e31ba514c84b1d95289e3b98e3c944b212c6bf4a238c86373a00fca8b003d288653a8a22943f29c45104a1d94d2287a50dca61143928665498a1a942f29f450c4a15951e285a509ca87142927b65368a1293d329744f649dd94aa27a24ebca8513b9274654089d6939f29644e849cb94ca273a4d6ca79139525fe52789ac807b00ac01e4033949200ca044c02112fd013e015804e809700ac025404d8056013200bc0170111005600a80888027004c044401f95a2007a511cabb003d288655b801e943f2ac400f4a1d9552007a50dcad9003d2866560801e942f2b5400f4a15959a007a509cab3003d27b6552801e93d32a7400f49dd9592007a4ebcac5003d2746550801e939f2ab400f49cb957e007a4d6ca97003d01fe03f801e80fb01f400f40438086007a020c041003d00f601e801e806700cc00f497f948e007a040c081003d00fe01f801e80b725fc02d400b92fe002a47ac97f11e901d64ee8074917b277445e48f393ba23ca46aca1311a922fe50988be9173284c45c49a9942626b245aca271169249e513892691f7289c47d48ef944e23ba4c7ca2d135124fe516893e91db28b4476493d945624f2494ca2b125123de51588f6924328a4490491594522452471ca2911c526365178a1891cf28bc47340ad945e02b24c5ca2f13a125c65178970923f)))) (q (q (ReplayFast.packedGroup 6 0xd9412180f508223c6e0648f0f917223c277cccaf1755234617b88d106513bde67e888116fa1fcc5fc83c517ea26ae3c088568a7f17e429f89ab18122dc45aa86470c920d147798bcd19063bd45c58f0f183526ae2fc89ab16ca191c3248b5d16363bd45b4871113222d5c669834b131d26ae2fc83451356191c3248ef91dee263451a888519a6110c6414ef9868a3bcc6418cd3146e24843888f2517623bd45d24cd387d2373c7888ed0990721641e283cb164126ae1a2886118061c4c4c68a3511021fcc6028d53180114fe2fc8c8319a610ec4d58b7115ae2c545488b55068a08647798d67177228dc4ac89c7124218b438a87170a7e19e433b8ef91e222cda4d5c43b0bf23c6c59c8a5b15462b8c6b38f1f146e28d451c8a3b138e24844c589e70c560d441a5835316ae3c9c45a89ab1e52198437586630b6215f40a98caf11a615b41f98b5a9e53296c5518f27116a2b8c33c8677195e234c5ad83f31e393c9e28a850716d23bd45ae43f3842e102c19282bb07e53c6e21d85f9068a3c6c77b82190e2e1c5421d85f907d23bcc6b38a37147614fc4ac89c713ce19e433b862b0c5a024401d88c11df23c94231899116413c963898f111e31334e2fc8cd31672296c5518ae316e23c7c7928d67146e28ec51e89c71242279c465862d069603a45ab839907420f145548b5b01e6074437886af090a1224205832311b61bb42c38183119d3c96228844316ae2d6c1e2886110ae2dac7918a37138e18b407483989e4722043f98b6d1e431e045b44f1f8e263c764308b6a9e2f056461f4cd38bf20d146698b551dee248c4c689491e2d3bde3898e4790c22d3a669c3450bf208647238cd31ace28dc490853f8e261c5c38a87110bf228dc51a89f3138e262c315862d0cc6198401d88c102b23bdc29f4cd3868a17e46698f1b931a3c1651a888499a719dc33c82190bf21c5438b8cd315ae2c545488d671de628dc5dc8f1112b2271c59b862d1df30ecc0778ef91c65334e38985f91ace3bcc51b89c70c5a03a4767871319a63c4478c8dcb1e093c664308b309c8f08641a285f90c06391c48f8923131a38dc4f089551292252c51a8a470c5a230448d4f0391de234a48dc1a9012200ec22988810b6e235446d88f112363c6433186ed02a63c0a78cc3450cf219dc467840f06ce38cc04e83b30191391e7238ef308a23c565dc8f13995e2e2a723ce471ab6291c3898ecf195e3c2e2288f0590c22e12781c3ed03a60ecc7194ecf90c22eca723c5f9138a18b43158a350e26391c1f488611d9d3bd63c388548123024404686f09c8f140c51a8ef311021fc472388611ba1391e07487650f02334c5da4c8398122d245b28ef3068a2eb44308c030e26263451a8caf19fa2dfa0bec7811801048e091843b02f926461e58858926f2bfc00b8013002a26b2394c9e70c5615fe2bf86ea89c7138c00589948aff13042d586110c1a02f429c8585126d067e4b5838482fb3bac0cf87291852221451b8a35147626ec4e389e7180e2fec6088bed0bf218ac3168bdd1316320c33a86110cc2183437586ed02fa027425e857f09ba024401d8f1b1e322ce4474c3451319067e7758b971722298c5558b9916b22e545c986750c8222140cf85f3146e330c4c589c71c8e397c6dc86630cc214dc26b80c5017a23a2394ceeb13222f545e88bcf16be2f7c44285f9068a28dc394892093233bac4c88be5168a2f845b08be3110a086477985f30cea28d45d48f030c9e3c524c8c5f113222fcc5b18bfd110a0d1451b8f01124126462f88ef514fe2b0c5ff8b670cea19041a28885146e28d451d89bb138e24844c589e70c1a36e431584c10cc21bac2bf8539017a264277acef50c822d247898b649deb17c477a8b3916ca296c5518ae3110a19d451b8a35147626ec4e3898b13ce18346dc862b0c5a198437684dd09be135c0be809d1e353bd644283450be228dc51a89bb138e24844c58c830c563bd433a86610b623c1277acf0b1811048e0918ef4834326245038d7b0f7d048e7758123172e2e445318aab15d62e645ac8b95172619d42f98641033e330c4c58e470c1a36e433186610a6e135c06280bd11d225244a88a3b13c2221444086ed034216cc1828ef102b523a6315862d1e32068c4c6815b068e22d4487419f97222e5c3208b950be619d45758aab138a278c51a862b0c5a1bac3768885110216ac0cf8305000a23544da891111d2198c4e989bb1c8e183429b84df0bad23a60cf80a502ea056a25dccaf17510fce3e588e882473bac0918b5f16722d945b38a5b15462b8c5b18b610cea17cc32084bb1986262c30686630cc2137426f84d702ae054c0ac8f1b0c56252451d88851102114c1f985b3186a263438b88b09e3727c42d88f19131a0d4445a8f071356234c3b9856d0f9628aa78cc7110e2e3c1a25dcb5f16ca2d8432085f3138a28d4316888519fa03a42218b5719a62d6a091c3451dd6048c5ea8b4317a62f3c5ef8ef3174e12ec3248f11164912ee5e885f909762634394c7130b5b21845ec453f8b623c1c2b6877709b6160c39b44bb97a217e44e28a350c5a33f40748cd316f1048e1a28eeb0a7e29fc5a58ac316062ffc5f28bf30cea17e432081231986262c4c6860d1b72198c33084bb018602f40ab857f0e5218ac2d689918b6224de2718991132e22b438e851a8e53) (q (ReplayFast.packedGroup 6 0x110c5c58bb9184e3bb4640457f8c8217c451b8a3b1376271c39489208a67221467e8443171632045dc403b8a662fb42998b6f1dd614cc614857f10c22fec60383450e4a17e401d8f4f1e36307a7a7c3e9110a220422187f118323b5c5db8c230fbe20cc3b38747066e09a411a48c193ce1baa2bfcb6f17f60d142fc8f271e3629ca01dc5f9146e28ec4dd89c71242279c315862d007623045ee86750afd3c9e7938c189e8325cc4e98d7b07f514ce2998eeb1e8221527a6ce771dcd3d2e4428ef708862eaa7a4c8b911f93d1e136801d040a319a7a0c78d0f263d147a08b6c9e8b3d145e9864317813d16320864717753d063c68f4117f13d0e65188809e831e346028eed8bf21e4c3c68ac11dda3cfc3154eed938a25246618a3b110a110c7768bdb018619d43084f3f8a1e2f22776c94912a228ec4f08885012211542298bdb159e3bb2560c77b0f1a305a167c12315820b3c79d4f3d9e6e2e2a79dcf3510a93ce64658a3c9e6f33f422883a504963cda79ac78d18490b3e77583e9059e2ce45b28b6316c23cd4323864916ba2c6c3c98ef510be2da41d083dd07962aa41258dcf1cee3cde4dc8ee69e6b17e479a8b5b0886359c51b89c70c5621543bd879316d2143c5ae4f359d2632045ab8cfd146e271c6e58f1116353a4e3c68b6c99a71c64260c50f1c410b3e7758345059e2fc45f185f910c2300c78d8c9118010b3e77584c10a66191c32482cf177e2fde3c98854859f0d1430185f917ee334c22184091ace28dc51a8a3d12b224844b888cb07f60ff4100815302b23a4c79a885f0742120c1b182f5059e03244788c770e320b0a79ac78d0f262f22669c3451906334c51b8965167e2e9473b8b751dea0e941c28f1984962ec25fbcbf71e363a4e42a877b0f262f125fbcf251e321e4c55fc3dd10bd130677584c10a6735945f544c1868a180c2608b470a662eac22183af0812359c51b8a35147a25644b888cb0a830d8c1fe8ec1090a05d404f819d02ba0324477890e8a6721845fb8ef7146e25944e38ddf0a66210c2a08bf50ef6215c78883a1078a2df455f8aff88a20e1a2a0cb470fe63a4c2a08d35049632045be454195fe140c2878541177d3a4e3b787930ea6143c5df45339e3618b45fa877b10ae3c441e28abe89830d1430185f90a66295c54f8e93167e110c2048d67146e28d451e8959138e24844b888cb0c5618b41fd83fd1d821304100815702a6056445688b911d623f406480fb07460d8a749c861169e3c6c5a6877b10ae3c441e28b1916763a4c67e4f1b8e321fcc4c68a35110114ce2fc83450c0614cc22183af0812359c51b8a35147a25644e3892112e2232c71983630c5618b41fe8ec1004e083c04e803b0982054c78d491b91d60322299c5331922246a799c5cb0a5d3cc671e8f29878a2ed24cccdcb170d246e48d87191aca305a2a0c4f51e5114ce2fc8f2f1aa61e343ef874509ea13bc2678f2d0a66266428787750c5627244a489a31476150444085d10fe220c24ccc999174a2ecc27a87930fb21d124cccf25133213d43c98f2990be15741ee804a9e4b21845e3491b8bf20d143018e37131a247c4918503138a278c51a8955129618b444288811182246c3f8820d19263ca47928f2f90c23072796c86118293ca63f98c171e4b1f7c78fc78d0e8d2b060918c2716de2fb45a98eeb1e4a3be46038bfb147a232c78f89711ab60d143018a8d15a62b0422183af08123b041b183fd07f638cc241815302b207dc10a8323019223ac49e88ad0e3e0b0a560cb13151e210c53987190e3e1c8460c8f291566191c5e584f50efa1d243a287e905da2b047338f2b81b6188a794cc19176e28dc4e38965068a18ac31680e91e563c9c2818c190ed208fc7948db517120e941c24f298a0630643b28f2918453cae281886116222b4c546843b08aa11442298b891cea3c9c3b4876504d63ca440685a70b8e237c45a809b142a13bc2664f298fbe20143a38745046a13d427b83370bd620ea793c77918453c961a28f1f131a17e45fd4f1f946a3be644087f114e61fcc6118c190fbe1de43a288310eca13d427b853f8b7a17aa091ceeb0246304c5a58bff16ce2f945f983450bf2304425d8a37147a25644b289c71242232c29f8baf08860ebc2048ec11c66120c13b8385154a216229fc861181a1c646058f11165a19246e58b81078a215c3c08c0e8977221467e888108862e045d783c510c2215c60687f3181e1e04605412387d2048c25d8c270a7e2fb255cc735186a1f24620453f96de3bac6038ab90a7e2fea57cc45508a6310a29fcb53068a17e44c68a35110a110c21d88810c060fa410c8a8d1dae14fc559864717962edc54787f114e61fcc6118c1907860e641cb8ed5020609a429180428a7f0d142fc898d146a221422189231296252448f895513c214fc71b4ab98e2629ce4308c1e8a7f246c31644bb8c063bac29f8bef168a29cc57c8ab917c22d845f18ef304320d145d4886117d21c4c77c8a37147625644b2892113ce18042ff84bb16f611441d28385070e38cc1b282430822103c45a88ad11a623ac33b80c9023e048437648d1851223441464ef999fa22045bd87f317d60f144d58be68a7f180c29f8a77157a2d1c5b18bfd1de608641a28bab10c22fdc3898ef7146e25644b289210bf617f477c8b7d08a20e941c283871c66) (ReplayFast.packedGroup 6 0x2d0c33a85f30146391a0bec64f1b09028e54f8a5715be0d1478d8b4d014628dc51a892112e2262c7a787211af6198c330815302b2055c2b38569116a234c46f840f08a60fea051c88519fa2d442218b3b0f02320459f40758076028c03a8c0917fe2d94603885910aa26a43b783a1068a2d2410c87131eb6258c51a817d175a0f145bf8cfd08a20e1c6c5c6a50a7303a431c417d8886220c60287f302f901d6051807516ce2dc45b18f1d167214e45b74aa98c0222d229cc6ab10b2215479183a1146e28ec4f989651bbe279c29c8aa916b60f145ab84511dce092c5b48d5316d914e642a876f0e261ce45b684cf0f02350c30d8b6916ba19cc29c8dae95531aac7918a3907e6110c51e88cb146e377c51a876f0742362c1a58aa903a2122413b8b6d1b423c826c5c21112ca0e843898ae31546296c4908f4f0c0222d46c58483090a09dc0e883851551362e504898b0e26103446987c90cee159c3e083ef0cc901d6051803b00ea3b3c6c547cd8f9a016c5084ecf9d9e304c785c86118193b3e7858ecf0ede1dcc3bb8f3d1e4a21547984f0b8d5629e45fe4ecf9d9e3c2c6138c1b1aa63092785ca731e5a354c797451d89721472767cef31e6e3b3c78a8c269d9f29cc3888ef304320d1442c83a11eb628d44428f0b078a3b3a6c5c0751c8e2d5263bc2c318ee23c203ac0a3007601d45a58b471b161dbc42a8b529b171aac5a988591b162d346a98b509b170e843898a9f14ae0d143f98f1b110218042ff8a37146a28f44b28ddf1eb6232c6d087530426140c458863b125603a457f83a1167609541e283cb05ee2cfc2048d8a80eb028c01d807517fa304c35584ba9e7b215461344bb9de62ee46128c271aa6216460d83c51e7901d61a280750d4a1aac5f98bfb0e26086442a863710b21dbc28183a11eb627f46d78bf51aa62fe203ac0750ede215460887730eee3cc45e5407589763d744998a3511021fcc03a8f311dea350c60b4f3198463d5c60c40759de622043f98f610ff22214229845519fa08643898f5f12b6255462889890e6a1ce43e487cb0f5600a426780750c3621643398f311e9619946a981531ec72c1c5638c429ebf3d8444087f1110a114c22a8cfd068a38cc1b2840f016e01d430e8e490c3e216434d86991b7e399c27d84c71dca18dc0df86d50b7e3cc46a98051106e0cdc5d8407595a62c445e58f5f00ea011c4a9832905193d7625d8ef31eba3d861d083a5076621647afcbb717122cd40858f590c76172476386d49ebb086438983451eb53be60f684b089772fcc60884bb10aa28dc51a8a3b1bbe25c44f38ef917861e646074ef990b23be46058d53181d3be65818ac314fe0d1479b8f1b154a194c77c4f578f063d5a29dc653008e074409945398a7614e43754f5b93e2356c39c8de706c9048e12088da8147028c0918c069eb3042c31c41238246028c69c4f4f8e3e17fc4c64f278492091461b47a58ba220da091c0a3180e028c01d8c2716de3c9c3d28123146e28d451d8ddf12e2279c5a98bfb1e6e2e245888ad316262a3c546834514e61fcc38c8f1b1e9e2f2c3ba8ef90ea62b347aac50318653d3e27a861b1cce1fac3a24ef98bfe180438c87f3068a1dd46d087530492091428688b51e5222b446f845507fa10442078e07919e34be33b8f5482471d3c44288810246110c3f887f30fbe381c41888331d9e0cdc6978f4e8f4b3c9c77c8a3b13ce28d44b88a371bbe1dbc3d28b1316a63cdc5398b890fe61c643a985030c6e18ec0df810b0daa2b3402585bf09ea15623d2c76f068a2d4c5fd8f3714e62e243f987191e3636843a98249048a140c3d284f50c762aec30f8111021603823d2c5ff151a2b4c30088b5115a02443a783450f4a2f2c3ef850d11be3ca422a83fd080e1044207887f119e19cc7aac5d50dd53c9e7938f550886221451b895908122d4c61183af0fbe38cc10687469eab3c9c60c8f551eaf30ec64c8c8b0b9a06fc36a4f5596262edc6118d2f0fbe33543a28f5109ee20ec67483371cce21fa7a9c7490e8a0bb411a4f519ae617aa7a7ce671ae633a443f4e1782160e624d3c28d051607d412c40a3807621543c68c2510aa1e34051872997f212fe3558c04814721543c680a316d906761258da0814721543c68c050e520d1442c83a110aa1e4c3bd878d0ede048c51b8a35147a25646ef897111963bb44308ac1134e1fcc78d87191b421d4c01c85030c6e18ec0df86d50b4e385c221840906c638cc1fd83fd090607d417a8485011e028c25f819d186d3ca630085ff02ae30da70bc8591c2e3cdc7a8865319063c3e58e83dd16e9385e59f8b411e22194c58c49a7969e2f1c79b8653170a0f2c5984729868a21543bd878d10b239240918a37146a28ec4ac898b13ce1ca43398e171cce0b344308c0517f20e841a289591dda377c4b2878d0ede180c04886eb0dda2b044d388430c0217fc60e87f31b421d4c01c85030c7603a47a783871e5210240e881cf06c638cc06481f51e1d3ca67948b869ea32e941e28b769e9f16ac01c845508a630d4458824516a1269e49086610cc63c6c38d857d0b52054c2b689a7119d3bb6012802706c91ca642c83a110aa0b3e30e861b016e1cfc1b1840710fd048e4408f2f0fe6305a01dceeb02461c94167803b17be2ff46048b7115ae2a445f786750c820d142bf888519fa))) (q (q (ReplayFast.packedGroup 6 0x1144789456d92ba241c672895b13463144061864f008e137477f8d470dce152a26ac4d5043215b2741cc930a56319a26ac3b301860d141b2895d120e33944aa8cbb0fba256c675840f0822101c3278a91162a2b5c741888511061ad43598caf17160e1c1c28ead01da090c46d8c3511be22d4467860509a93a0e21d845117160f1464084ad095e1dbc18f81c3050e3a0c097446f9e6211bc6134f3196aa0d146138f311772110c79d8a470ad93cee4aa8d5b1976359c4428bef0d4a18e4796810b17153cc67888c269e5b258c51a83871b162212791c86300753a4e2048e929e43247c78ec9ef0e693c560858c989e1309a42968ab89e030f0c2564eff89ba1ddc306884318e13bee17d8303050d13562fa84d50c193bde2a186ea9bdf2ba456e8def15f53bc654087df15153bb63898be89daf3c4452a4ed1881e08547194ecf8bea1c7c4904e9381863b046a583629b0b17c43164ccd881207242424cbf868a1044062836285eb28f44658a3512e228dc4ac8345088610241fe83fb06c6120c04f815d05ea3bc225dc03b09762b6e4318c26959706d42584ab9802e004c0204aa58f7e160c3e14a9f808e152a53cc7790e8d26be38987fb157101d61a28443081201d246ec2190e6d12ee01d886317be2d5425d86a50d622fbc42a863901d2237479a8c1291bb1dbc42c89af068a086453c8bb9078a2e2c228838712c63d6c38888dc94f30d142218a47081225546ad87dd13060e1c7608b8b07962cda25dc4bb0ad926be1d283af135d14ce79a853294e703d459b4541947a232c51a8971146e25641a28443081215024d7c3b319062e2a25dc4bb16a9237660d86dd8f023092051c2ff11b901d61b183fd09063b04242809f02ea0c8c06488ef11bd00ee03a803b16de2d945af86dd16be2d945b180a316ce3a4c42a46dd8c9a2d746a18b6c81471aac5518a5b01460d2c5ab89af110a110c36e49af86a60d4433a85f3146e28d451d89bb1316279c30686610dd6135c26f84dd0b5222b44a0c9b10bad028e3558aa314b6028c4428cfd08862d5c36eccaf16b5028e33a85f3146e28d451d89bb1242262c4f3860d0e2a1c5c38986630cc21bac26f81590b523bea01dc03b0146301a0e9c8010ec9028e03a803b17a62fc42f98c0903a62ffc05188548c1325e451e41d396920d140e989551e12247a0e9c21908de0d141b28a4701862eb47888b2a81471e34602403b80ea00ec0e980a28c0b1a0433f8c4089870d9442186090e71074e2618bdf17fa309c35581d3110a33f42218f1483a71aac33a85f315222b5c1a28a37146a28ec4dd89211316279c0be86610cc6054c0ac815703a615b679d8c128987130c2b686ab17a22fec55286ab15fa2af453b86b30d6a0d1410c86050dba2464594885907420f2c1ee8b7d1cf22eac73b8a47081225543ee8cb9123e0e1c75683fd0e2a1c5c61a80a511611b7630282190d562bf455e8a770dba1b844a08b2910b20e841e583dd1dfe2eac73b898303f1250610c8afd157a29dc1a283b301863bfc1b2890112aa351c48f8bbf0e223bd45fa46058d561a941a2860512822ca442c863907420f2c1ee80e916fa2eac73b838719fe291a4a0c2190c9e0ecc061836512ba33941c084dd177e350c5fc460590860864303860510aa21643b783a1197d15b644284430ada2fec5d58ef714f115b6442844308760fa42b68bdd1dae2edc4d78b3511e7042c1e183988adb2214221834507d215b42f9867511e625044d7c6750be60d141d980c302fa26dc4e0898912be198c1f6836291e70864479494589ba26ec3064919876616b2479c859074216b46418ed107ba373a2d6c0c3199a05f22b6c881110a110c67e8ba716f232042d687f3153e2f6a261ca35131628dc1a288f317ba2a345698b1117f617cc33a86ab1242198c3308153064305640ab8a73098628d44c58a3d1af61c842b385690f5e22c445688cf186a103c10a832105bd074e2618ef30e261c5c458800b123226bc0e986ef0afa16a42b648f3868a23cc35586b50d662f444a28bf310aa29e457e8abd14ee28dc6ef8a350ede1dec3c98bf5177e1c646d78da1131a14242fb8f2691e723cc5e88945154b2a945f94ac18bea17dc4564aa590aa1e345fc4945868a3c0410c8a37146a25144c64a9b8eee31c24a2c95913e6215442c876f07421ce4304836491e728dc4dd8a9b154a23cc2d685f30cea05f44a0c85510b2320c4a083dd165a2c743bd8f37165d250656d8f3716e923ce51e88cb146a262c4b88a3712b20d142218409075e3b041fe8e3306c612141fd84831dda054c0ac820f042a023419182c3128a250447988d7019219dc2f986611242130c45a886115952a9651b89bb154a0d1442a8859158217cc33a8f1b02fa2b6c1ee8b2d0ef62cba56dcbaf0ef62ec2560cbd5174e1dec1e28bd71e6e2de2552ca3d119628dc6ef896512b20d142218409075e3b042418e33050209dc6d0838510aa21645608aa495373bcc6c2846f04320d147678711108628dc4ac834506ca3bb451a88590b5a030c78e83dd15b62cbc54d8eff1dea19345914f1d8e22210c5778aaf17623bfc77a864d17493b3e51a898d0be616b26c2ca35068a1c4c4c685f31b0923464ac89351c66104420788d09b0b3bcc5d3885510b20f145bc8bdb1e6e2a7e3c08bd681472d545a98b470d56) (ReplayFast.packedGroup 6 0x10241d78ef3110a303c51b8a3d12b2377c4658e3309060a0413b88550ef6305c6d08f2e91a3308c468803a9e6f332c3094e3d91463242468c8a308d630945448b0d1fc22f244308c1d192e3c443b78b3310b20ecc02383c51c7a2e1c51b8f3713e6305c3bd8c0f04321c4c46884db0e713f864518ef5182e3cdc6578b869fb3314448e4cdb8fd2336a045c08b1fb13f7e016803114e21a44311408b812a0264045870e9bb307a46ec4fdd8d723f6e4318bfa9fb3025404c870c9faf1a4430e4fd5851a0a2417b83289fa71c644c64fd18d0e1b1c3844fcf80b626d27e6c6690cc205640a9867b187d3f2e2e8870e9f9317e44edc86317f11b1646a8c3513b61b142f98c4109b219ec3064fc7875e2eda7e2c6911dfd3f0e06186129f83191c7dfc50f1f7b1d4c421862a9f6f1e0442d451d8ca6147201dc07300762dc47db889316d93eee1a983fc9f730ed40e884889f6f01cc5b74fb584963b9a7d9c71d048a1d527d8c4c90b2613ea7b8c4431ee13ebe3be88c49f5b141c17a4181839e06043764fab816e18827d4c09d01f9314e1068c529f1f1a2c30e4073807601cc03a8c091126301279dc7470e961e4c27c4e9387663602711c7fd0a1a388c69942f58bf618aa161c9511339028e1d88e9280eb01d401d807316aa224c5a8407580e60d1401d807505862b5c58a8bdf1f322ee4454844308120ebc7498b371f521aac35a86b30d622fbc79d8f8f197e2e2c17a8c3d1e5a25c40514fa9875e110c7498b3708123bcc4428c13146e28f43c6895912ca232c719848304ee3b9c7d3cb8b1f4b0f2c42d4fa187ba2a4a2a0c5f10c550b0e44b889310c60d145ed8bf9159e2a245868bb51f421aac2f986750886102451a897113160fec6bd8f2e80eb0d1430180750a822b5c5488bfd0d563e945dc844308120ebc4428a37146a28f44ac8971119638cc1b18ed107f60ff47cb8483041e054c0ac832305853e9603a854100e63e6401d4fa3931227827c6c3b3149a3b4462045418c0601cc01d889711263e342a08a37146a28f44ac88cb12e20d145fc8acf15122ed42218409075e121424183631c660ff41fd8ed1039e0c8c04f820f05870324475893d115a3d3c1614541807615040394fa197f233dc5da4f9f888622127c6c03b00e6224c44b8541147a232c7cb8bb48a83224c2a088851eff1aac5fc45419126225c2218bb480eb01cc301803b0caa3e3443180750a823e7a7b3c5030c6e2fba03acb1515ae180c1a288851ace183c35286b517de18e40748f67166e3d645c583a5070e3cb479d87dd12e2260403a8f9e9ecf221435a860f11062c5456b8655068a0ecc61288a1177210247cb8f7f130a260c4ac8971149a0d8c7b383fa9f1f1a943588f8e9f1b00ec7c680729f3f2ee47ccc8a118493e3e7ac8bee9f1b110c7c0886317713e064508d39912e309263bc86718410c863e8874480e7301c01d8b53184e31dc0398f8f17ba2c445698a8d184e2d4c51a898b146e25641a28cbf15b634e45fd85f30cea263433083210cc501ce7c08f8f00762b6c5a98c2717f63e647cf8c1900e631de1d78f8c80e72c445698c270c0628f44658a3512e228dc6ef8959068a3b44611889b176e110c2048ccd00ea0ff41fd84831c660d8c039815302b2083c14082770192368463b4f9f96a628dc4ac803b1846226c5db8409075e3bcc7198c11041a3e763bc87df0e8d3e4633c8f909f37307c3898c109f3328f4465803b1f1a3e5e2218f9588123b027c9c5c90da915061d785409f23054c33145818cc616043344f8f80763e044428443184e3e365db8f8b9136308a655c23f19553e2602385469f0f06ec05a45878de2161c3764f8584d61db27c1c189016203827c0cd3d184d3dfe1a284091d823df61fe8f7b92e2260a28ec0470a9214742a541a78efa322a051c34506c60ff41fd80bd034e028a7bcc67517f518163028c34927f24fc1614a4d868a10445264e93868a3a4a7bbc45508a630d27bac5d30a16152257fc34b15fd3dce2c885ea9ee307442424f6f95ca004c00b801513d13db638887730e71049e09381349ed700544e74f69802a28527a5cb891e962cd27b3c0b901453c0e78180c89ecb279c3764f618f1a32027afc7f318313d762e986f09eaf174c61a4f4b8d4a1ac47ac8bec9e7b02dc30e4f31804a008c00081309e4713d43a64f138216052a77fc4f50c353bde1078c3e9a5317f4052862c9a4313bc30d45f78bee02f430849df9402247248cc7111bb5245e3608d208dcf16dc31541d58d663bda01dc03b03aa1b864318b708b1703a47024533818204d226ac783191512ee38b8715116111be3588d8483ab00ec2378863181105d61d7840908860d144aa895d1ab632e465d8ce513060ff41fd8883110a121424181a705fe16e40ba832511b630d40028917119e34a44ef81d502ba1b1406186450bfa36e42c5861288df0d1401d84bb1e462d542378b37076613545dc84431d25135661380c307662a4458a8ad7068a13541b1895512ba32e465d8ce50dc208641078215182614cc35a86b30dce30d422983fb05fe220a373c60502fa17d62fa85f711611b8606183450766195461384d506c625744838955197632e43278b1515ae1b9c1fe83fb1ace221444181a705fe2fbc35286b3186a34a43708539025d1b860d381cd0dc205742fb89188dcf)) (q (ReplayFast.packedGroup 6 0x28f446581f90b16272a031c06314ea019c53e8c5b14d22a1c5304ef198b6019c530806314ea29a46308a7c950f259451b8c608b170044007800d20fd0856209821506c10b56209836105aa120a031c58b20b62954084802b005a051c0318c5b00ce40d431c458b801a003c0088a1918b629a4530844700ce29f4447806303de416c52a8343074600b4015814701d20e1c4b28a37110a1aac81b40678022003c0068a1920b62954530834318b629a41d1802d0056111c03386a5150e223437f8a4b0b16051a0cfc8490496067a543cfdf18b629a453083430746219453284091de1019e62d8a6914c23f7c427800d0022003c0338a2106860e8c018802f10ca2184431863914ca2a1c4d680e90be6408c3898a810e9621bc008800f001a2a3c54588551aa61e348484ef1951e2a2c820885480cf0044007800d1432316c5348a61088e0044007800d20b6295477b8625212a0f7c4e7909714e217c442783430746019c01788952096275c125838512c626343888a811de23cea825d04b10a942664308a129def0044007800d142911161a183a3088a03e41c346c1842a3bda285c6c10a1618aa0fcc3a3087a07e284bc011001e00343018fdf14314256016802b001a052c0a790938362046a848ca810e22275a847c78910b5416e008800f001a416c50a508d89ae22d2845c7191245416e008800f001a28640068011001e422c82d8a7d1c9229c44278c5b14d2223c0519080a117316c5348a610022003c006843d2101420e008800f001a286282dce4914e2030c427811d14c20d0c62d8a6907460d54008800f001a421c1b190831502416c844c85910aa1e541f050878022003c0068409210b420450c50839c9229c4061884f06aa0044007800d14322574672811d18b60044007800d112a216442a83e10f3e29b432884dd0c2617cc81b50658f324192840c8651395316e008800f001a316c83fc865143141f66bc83648adb030c427856ca0f704c46c983889d43092c2878ea0a0f322843cc885e9e6f08643bb8f36a0c71e6c83150778ff2236a22bc45701e20e1a832c0310056419220bc41712fb22fc4be4cf1913633c262dc011001e003462d8a149a9300c4015876f20ca352262dc00d001e004450c8c5b14c141d67248a1ea0e740dc50c50718e2238da62dca6508a20d2c007800d0022225c4308a8710aa21643b7904b07b6275c4e787f30e32316a802c3dd005a00ac802506d92d60e2262dc24b20da316a837c02d005e10b41bc506d87420e9456a8a5c999b1104666506b88aa3aa2834c26108b60e72833c80109a9418e015802f20c541962f48560a0c70ce415950619146357a82fc76520bb1da4403826c9c171c441258ee712c6259c4f88ceb13462804399828b0a961d543e3831f0ba2382a82dc895143141664498a18a0af04240f750558e2a1c5c456456d843215b41b2406580ca00ac0179053855e0acc185833e9e6f13744278c7106ca210c79b4de58022003c00687810f36275c6f289cea0a30f7c42c4f13805a00ac78950418f1a41045404dc3909e17c432280c31b86372a827c6451c2541360a7814b036207ba825c011001e00343c0801e9b0f19040e88d8720930e0c376504789ba086466750458eae03cc79350438f3e216a820c011001e00343c0879b0f32275c4e7891914d940fe26f84d7187d311e32085f11b96311c0be503d83861bb281dc7191c4140e60838144a06f218c4d65035836a07ba819c88f0d62373a707c21b1c1d40c61eb902f81ba0dd2816c62f205737043ab502988e21522239c24b01ea143c3ba80471ce227244e68ceb121225ac145813308e60e2a813c7990ac14096219843500dd408e21e8387204325ac4244fc38be219147e149bf937e184a80fc5e90abd40762638534a03708c43a35019836a07aa80bc3bf077a2aca636c84b18d940567ec8732942f2c0400a8013142d404e38b83471241387611f8e1ca0230efc1cb4ccb86c6332c308500f836e0452806c0b906920d8a7b0c8a11ec1345e30e861f032e345a805c79700921572804c6910e09401e00a8017007d40160f4814ea00720043b350018c76172469d4fff86ca3ff665e8f6c9ff7208c3874ff989ee38327fbc6bd11013eae2678faa9feb179c3874ff3898e13e27f8c5f30cc53fbe05780e09fdb0cdc41b4feb91463c42749c1331b0324244e64a2d9312198249fc15902a60322107c20f16a12346309865d99ca248a140c3b11b01083e611803b050223441078c24859f02dc7eb420f976a0ebc2048443161a2b3c1a2886317f21af435f820f12aa356c65c8cbb13060fec1fe88830906197417f8325123e30d43db8201127d083e44a8855075e10245868a89159e0d145238e3306c6303c1078c91059e305c5ed85f31d2602f45998991170e28b412583231dce30d44b188b10e362632468c8d118493fa630e861f0d1e3f9e2a784c709f53f96341861c9fc71c4c6ed48d19146218460e8345195e2e1c22883a511a2303c10c8713114632bc5c38451068a21641ee8b331fc625546ad891f1f923cb45f54fe3868a0d9405b80c31fae2f6a468c8a3195e2e1c3528861183a218c5fc86b910aa2fac3b7877b0c6e305c28187190fe6392a140cc23007623441408c249fc31c2438785bf0bd90b3e34882ce9f7f377c4e3864b1f7d0a0644a8bb50886) (ReplayFast.packedGroup 6 0x73e0e786810dd939960c980e089732f9c7da8b9285eb12e417a400d801a409272ec00d200d336e0068cda9a2f003468b4e49801a3c2255cc00d157137960068eda80ff003403f4ad1801a2b4203ec00d00f900fe006803e810300340404041801a01026a4c00d1da5010e0068042945f00345174ce9801a399a63cc00d18f131a60068e648faf00343eb4c3f801a39723f7c00d0fdd01460068050951f00346744a8b801a31a2037c00d00dd1f6e00687da9503168427d4a698d72220252cc2e7067d285652c8897142929665348a8114b210b4006807f06e60b9419e82a110ae2852540c00d008200fc534839b001a2a0403e807f14e127a6216849513d12a062168a69095929f60c684b094e321942344a6d832207b2534c3d11429296644d8d5f1429295611b837293d306341ba44df86ea0de41ea823680eb17c470940638d621baa015c2491df61d52010c217042230fa008c213068e0d92007c0f5025d0036006800f002228540158021111a350c54540318b7e17aa015c00f001a004483a8a6d0022003c0068a1500422234031802b13222952015c00f001a004426f89e900622a0401585f120fe030c03a89cf0766296203ac06300422234008800f001a0f246a48856805f030c52c402b8022003c0068a19001a00440078a21005629f4010802f111e29a2017c00d0022003c50a800f001a004483789e914422a2c015907f004222340318e49078a29c46a18c811dae418c53680750766273a015d073002200340078a1500220034007802b20b22872015c011001e00340158a18805b1e6c42f402b80c60084446803115020044007800d0056277454790651fbe346c536885910aa212c4f484dd07420f240618de5139e086479d402b80c600b40158011001e0034085802f029541fe008800f001a285483f8a55004222344c88062a0ff0044007800d1c9229c4328864f13da2a3c53e906520e70044007800d003d3cee4fc895f210500860318011001e003479d8021005e2952010c0631e760044007800d004241ca81bc047153e019c2a34cd190c22862542c8150e1529d63c28d6a80433cec0318011001e0034010903714392966426877709ba334479b402194b20084542846b1e760d5408e827514ea0f9a82dc7f118e9299644a885494b33cec0318011001e00345328a5880433cec0318011001e00340108a658792285252ec41304360d7a527c11314931b4c31c458b81d20e7a0bac157088206b2032c325042e0a1a017c3cb142900862c5886b0b16018c008800f001a273c79d907314ca01940188a8120b629a44268a471ab62a3c008800d001e00bc7248a7100c63cec1e589dd130619545278a4900423dc40ba402f881200bc52e458b8022003c00689cf135a162c53280311502416c534871120fe00c4540884d210d40160239004a0ff41fc52e508780622a04008800f001a291c1a28955123e17cc83a402f805a00bc2038378a10b1024513c345144d420e843835ea0e741cc52e507f801a00440078f3b00c641ce1df8a14a0b73cec0318011001e003481bc3c514293916089839e95ab17e481b407594fa00c4540800f001a004456a89e9109a137403a89cf1c8a41cc4fb8ce520b61832839c031150213744268011001e00346f2801e80eb003c006801100e9416e33a9072a0b3348c0314f3784323cdc4228c709c8b00c45408777001e00340088ad513d2211c2f8856d1442391452a504b89a61c5439c4f3b8022003c0068f3b1429255e0748956a08308fc15750378d7218b2811c1d1025d401628485469e772164008800f001a2864449801e9e271ae44424ef18bf21a9c31640658022003c006806520e93916789806280eb418c00f4065801e003400883a1151e2b544f480311502212c03289cf075e0ecc50e8a55200a29f403a908480cb2a3c1d08011001e00347228ef100ca286477bc89710ad3bc61d08011001e003482c88569c8b0044006800f1a931e6c00f4c5b8be22632530c3c3021635b2018c031005e2a3c8418a8b0fbe3912528c31704dd137e031802d005e0efc1bb41fd878607a4255412b83fa07d41b040678b561762031c06314ba2984008800f001a019c1a589cb143200b4017842306f1019e0318a5d18b629a4530802d0022003c006802f00ce10f44e5837908462862033c011001e003450c812b00ce316c53484df111e29f226fc011001a003c00f8a8f00c62974016802f0256019c008800d001e0ddc1ea89cf111a29846a98d4913ae092c1c289671402368484c44778c8a372a095c06314ba0e8456a406780c6297462d8a69005a0044007800d005e3bc44b1896712ca27c46618a01130a2a3c1bb837907aa0f5c20389cf13ba12142418323064a07140e881cb151629f4033889f1a92354c4eb84771aca2a043889075149e292401087570eaa16dc61a8c4109be3db439982110b1e17d4306812b0c2911de008800d001e2974016802f06f229440188e4914e2212c50c8a8108ee3912778c011001e003450a8a61070a018c52e802d0022003c006802f06ee0f544e7824b150a29d6008800f001a286400f81f99126354a033c06314ba29840168011001e0034017837707aa273c1258a8519122a2a031cc5b14d22984016802b0022003c00683a30686416c52a806714fa223c2238063070e03a40a381c31de2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce1aa80729c5b0eac85d4dc38686370a707c77b1d05202e1d38e2c90131f2c70746a19012021c405469d8d3a01ac3504f378be63f32793c84d1eb525f6426897c8adb1ddc79b40278eee15b2010c027004111ce1d484729b0f213c6c3420f86aa083a2d6c84f0b5900e601c8f26988f213c6234dc3874e370a7b8c88f1ee1028e42780a29d07069c7414f6395063d8a463c84f118d42161d79084842b0ebc10a5013909a404a7fcc7e11ff1383e4268e0e9f2f223c7cb417d909e05f27bac6471ee928ae3b98a2a9e0f12f47834daf8e3236ba85bc7f311053f7e4038fde8023213400845f7909e17da65fc84f197d291e4268a46a0d30f04834500f8166403a4ebc05d002a004c00b89d6943b017400a8013002e2872686cd0d145f01740098017002a28ba852c1bf073d3f065a982651831347e02e8d1e9573005455c4f5d97be11bc5f74e2b846a1d2a70cc9091381380e1e58ec49bff11447734b1787ae3b1202ec05d162d37a648189350266255c1444b0f874637a2582ceb709f10176587805d1c322c126f8c873115137be44b88549b8b242c0314dbf808e0ed41464dbd8c6236966518d669b47042c1de839a9a9b00640704d33987e42dc00c909698f71e3464a4b1381860e9c1b146b38d6634ca585c0dd16130f4c1bb4b01879a0dca57dc61d015e18e257bc4471ccd2bce8368a0495e3228455f497d874a086446e8cbd1c6510664be841895db03741bc4a9784ba0e5a04ac01901c901e61e980dd1d6901de00c8205187d01861a1838880bf26344e2405d9626025403b8af71b7e017c578872500ba018454b861d00f22b82574c3891a9a0a22572cddf1c552b867888d5f01c12a5e00d8a968917006c0704097995e3c4408a409580be2bc4587807b9142350a03cc897162d01de58b80771bfe2c2203bcb0f00f601e403b805f15e22c5c63d8f6f112e368c24587111096025c04a8ae5096612d46f88407083a11a442b837d21361dbc3cc8ae115e608646ed8c71076627bc6f785f1123d2b961d083c507b62ba457090a506861dcc7188a9895bb045c84b405f962e017c3f88b1315ba36f2495c92b04b12b76589805f09172b7458b409985b20b7424540938b1e1624379408b8d663d7202fcb13218e0264045876f0e4a017c584877315c22c3c1e48da50126431411d4a998e221d52045c08b0886434c576408b8132022c580888f0e4a01dc6e28b090e222c4c8668afb0d62222451b89bb138e377c7e0875515e608fc54c884b109a2c2c57b8ae5077e323c30b8aa1022d2a665798afb1612380c57b8a99161d380e0458b010d62180c3208e02a19b2c4c6e28b090e2202641be86251bde433451b8a3d1bbe232c3aa823f21a2434e4328b16a1a3022c580888f08d601e403b8aed08ce3e5c8088ae4a19b022c580888f1105371604c90cd15c2371458950cda19a2c5a237c64108dd433e1028236a19b022c580888f0e4a026413a8b1308d601e403b805f10ca2bb423390cd077e0e5c134823706e621cc42c50cd811601e403b807b1ede378e426803a8133022c580888f15d202645708de321962c248638b12a197111c3888773049627fc3aa50c9946e271c6c250c7962e37fe0fc8b0e9bc72c5c3f88b1315ba36f65848de3161d2c2e425884d1bfe2bda56ecb0f11262c2a04cc099012e2c3c56e87f116261e6c6de88388127025c04982b3040a0ac2629c88f0d56292a56ecb1315d2111c0458b01111e220c587879b15d2111c51b8add218a2b9256ec96512b236fc04b8093109a0e8c1a18e6715ba08fc57b82ad18a61872862cdbd1ca52b764b28959012e024c1d183431cce08fc15682b1041a0f7c4638adca187074468a89e10de13b7e3588649189e374c76f408b81162c5a860c5f90d72360a85fc885035218b285ec0f30d8618b2373c3c11cf916e62dc86e6922f254465d89169b67133c3a2408b9b66022a85dc447189d30c63bf8c30a17311242259076a16f0ddc0578c3ea16b071c37650b385b2120a858c39f053a0e62857c9b30bad42b62f884c0a157074470450a98696277a853c98d12c6313a852c097012608fc1258ae107b61e6c1584df186860d146f88ae8a14717e44c78f12a143053c0a680af0235380e03c807700f62bdc2f8862b1c06133c3068675162e218c49b501d81ba1872652c55f203a1582184c459077201a484f8189031a10142558869061232941b9509f87720dd284ec339106535e63bb82191af2291a84dc79b0792215a84ccb73033a2e7284bc39b14a20e6284ac1951ac2424600d80e2946710f41a58a331ef73dec1fd507586ee0dcc0c99074a10f0dcc841c41f084201ba83fc37706e61d1c3a481930b4241d6177806ea08b31cc4a88fbd0c5618c43fe88430bf617f48224fbd98e625447de507387aa0f5c0255071929628ea837c31b08d2021440650658c961302831c5a3032e01ba554c5ff1551061e338886b035e061c0b648d5900a1b342e745b39316212c3308ff1110a16cc0d2809f02ee0c1446a88df186a244445a84bb02b60d444c6505990fe4096310874306f1401e2f487049fbf1e1413187669f6b228419b84ac94372ba400a8013002e286a79dcc3b193206fc08a4f0991360ce441d4edb8bd222943874ed78052009c39b49dd95ba005400b801313b93b4e1a1884d20e1399e1a183a30709) (q (ReplayFast.packedGroup 6 0x46e424985550a9e13d42788867010a021c2348467010e0214431861d239e474c36886c90442474456d51d38c3a473c431863704422b6c69191d1995e22348b2cba31bc7304c6f18b708443006412e83c1073645941108257022d473e8df80df044e01ba0c4c18902d9124e8e08492a39b472461251cb97962fb43238c06a2cb082c8b282a8a3931e346134493810a21ac0438467003a006427d806b0b2616640b6867110c617346138c250926228442c51c7829605340c680e4a38b2e7c5da8b6d180a028c59951c397b617c45f5511fa23e2d228dcd1b923832b6c4318f34a37f10a48dec3b906e546ee5c985f1172146e600e84fd236f2b6c3cc8db190c6309224bc885146e377c5e68bef184236c460d4493892e124c41b51b5879e40ba7afcf5f183d46ce60687f3181546c61ea9132a35f304c56b8b1518362d545c58b7100570d0c01551ad97de1ac460451ab97d61ac4602503b97d6305c60e8f3f0fe640ea8d4cc171c3e307279fcf3f182d37466e88c0d0e32302a8d3cbed0d62301a8d2c33305e1343e6878732a3470dcc1bc83d301c546868d091a3164a19245e951a38c82191459551a197c62f3c3278b26a33f166427c519d98ae0e127b4c0131ed1466e346861ca33308641d78288a32f1e3c4625195889a113c61a41ab838e1bb40d58132a32709243fb87549feb22947fa51918b32167c387518f86721e14158518d895a12c41e181ec915f212c457492580de10a449250ed844643b28c5c59f085146261a9891ea30f043c31f51859856037430e859f19d200348c1c22d06f546063bf87669e2f054c78b490d8a5224328bfc77d221945f633a817ca2f7187c55d80e0a2f31bdc30d5177865a0aa28bac635073d45ce083839ca2e314ac021516f878e45b60278146a2d71dfc3b451618a5a117422d9160a2d314ac3b6516787823442373c26507821e1465986e68a670c3441b41cb839614ca8b2c333058d458e22e8d1f0772116c72e839aa2c300548aa515f817600828aec805100e39728adc83910620ba419d4927924e234a8accc791069455e1dd8e7ca2ab14ac29680130085454e0c781ea9443005c0098015144145461dd8d10a29f09ac724863e81ff027407f514d832a038a033c54700ce152a8a5c2b1055e0b9419f51499a3201ba8a3c06b031a17b43834c3f987e038c0348236a28b1d9c1358d0c9b870b9419e490d8f161daa17ec5bd0a5d0b4688a861c843f149431e41f583ea0bf4168821e8cff24343774417988e03d44638dc30d0219fc811821b082d450e2f88e36a2830c2c19e50778ff641da89fc7851e11249606c8374885310ac214806e84af036c037421f84ae249410f513d8906352c1b0513b87960f2402551398f3e44de1e4885aa0331c3c80c8704a26b1e1c77b4e1f8fe6387c6d0513384460dca898ca47109a1c446534f338ece3ccc3b4482b90561c22897c77d1a19109e213842500dd44b62b38c42a257143c71b50b385ba42ca831c3a9069a090c6d44f799ef2301a02ec05d20c541ce02e9072a10f0174843507f80ba41fa006c05d0019336e02e8cda9a2f017468b4e4980ba39226f2c05d1bc9005602e801480270174009401780ba005a674c05d19d131e602e8c789cd301747344c6980ba31a26aec05d1ab91fbe02e87ee80a301740284a8f80ba2a3a545c05d1515012e02e804a809b01740264c6580ba3192037c05d00dd1f6e02e87daa2533c4c5fe4dd5878e3752344c05d0d1a1a2403751278bf21a9c6c15125831e40ba891c3c71c2d3da602e80171ed141d602e823120361d242d09074a243111c5da511f96fe092c6004d8f9082363a88ec89f1a85420e02e9082a2370bbc176837aa23303641e78374950b204c5424f6b80ba005c7b550c780ba00343ef8e84996701741cd8769218e1d9a4bdc0af022916de6598f6c835314342e9854880570e9412587730e22213410c873913de27e463987dd1276257c54c8757070a0e24015828706c20d942db81a905ae11b40bf88db12f5445e18c826ca22b0174347869300dd444e3238d82a22322246f08a98a21f017400a8013002e272a476c8ed11f1443602e84f51dfe1d143a48abb0b460bb4037510b87b6216444b8b70a213092c3ba8756805b0f6c450802c9b83370431851078b86132c2b8510582220e7a76cc2251db1440e00d8116a1af06dc86b48d58a5a178446a5101831a07aa87fc7790ecd43f62928636a1f71fcc5b550f98f3a40ca87bc8a5213924964948924a1eb1e7441d50f3866e12d2878c05d106620c419b85e718d22a3c43f4f73821e01f23ebc5bb1ee50e36228834b07191bf602e86fd03ce1f5c41b50ef84c235ba662c047198943b612f82aea1bf137486f50eb84d61d9a874c45121cf2634872ca351115438e2e48d1ea1c3137428790df8ee238e286ecb5906962d5a6cec3a31b39436e5cc8219167943661d183af1675435e059816c9cbb01740098e5c8b2316ec2c885eea1ab042431c50d38c9e0744824817ca047030c1d8902283e307bc0f8818d0092052a62ec5f10c8238dc42485170a2a25ac62e50d180ba005400b8013143114d629a90cd8aba157c2cc84fea18f06f463250c5899e157285dc049056540ce02482b09f9b0c6455c4f5b822618e255cc05d15713bce4268ef2804f0ecc01344738c9611ca741c46b2065) (ReplayFast.packedGroup 6 0xdcc8679011241d129e56d86dd15b64a1c7f291c1245a1dbc6128799244e227c7d8806b0b321c1438792830d4a219c42c8dd1027e406469184a724864762945c88b25133c9c51a5203a126480a943cadb2382476c27e52859372399a93fcf8324fe19c2941c6c7246916ee33887050b7638ea24bcbc917d62db4599864b092d4a0659c88c316ad49fe36986d112f614c431d527d90a60f2c80c50d7a1ae18e27fecc0b169a2ec45238b689e8b08647fe8a468b9f3d145de85cf179d49ee1bc837307ae038a93cc5031b5d39561258e54a4ef3e7c5da520fa41e378491b5275872e04e41cf5273971e110c5d25271910a48c43f99268a4df18e4936c5c90a6149ae8808708816702cc01f5247973a2e5c5cd9247172549a65cd8443176149960df9264a4cf111c5c65265836e19c20d7c6cb035e19c26d6cdad1c2a2e8a0d7c1af0e15498e1dd8372a4c330042d78bc0a4bf2fa46e58b30a4bb2fb45ee86451669496e5c98b7b175210f425c4a7d869638da493c19314f90876493821ca4b32ed421e8b86a4af0d2c5c45255815e00fa67eca3519f9494e5c38cfd173d494612d820aa49f05ac03e524d845a0dca110c22116dd492e608884d16dd49265c6844716e5437631d80af1a9136b65d48dad1759390672090dca48f1ac470f524588a22de2921c7f124832f3460d8bef212616bc91fcde1111548f6403833123b148ee6038b350c9e2f72849cba308a22e2a550c14f1542424c0a552398aa61c1291bcba3183630845c587f3187948d63388707035e0622919cba308862ee2918cb9d08862eca917c21916e148b63418d5082db21ac0b6522b982e1fcc60e522987a20dd2913c78d0f3213ea776ceed17c948960de8e5ca4473014910c88f1769487e5ef85f117dd05b6431816d184948761bc8373077a038a0b6c86302d9485e0ca819706f14726042921c82db47240b64add972603d458f4391877a0dda0b6c86702da19ac1c8453388520dd2246c31b0a650e460b692170d162b748ed8add072205b42cf92170d161a2434184fb003a3094165879b0f02294490f8337114221646af848d0471487e2338463037a323c8eed1fb236e3426604888f17712b760b692170d1b1a2c613439182da167c7f392170d1a18dc34586890c321a0c043808306360c5c18691ed23ba006c00e84e70eda309c1c88c2511423fb21c8c46303de0e443d088a91a110e463cd8837009e214c1c88adca3bb05b490b859f0d16477427d521d810e11a290bc863242d486e44b8f10a4330cdc8f1521782da167c8ee850082db219c0b65215a1060de2909cde1216d484630e80af0c75483e6108b8b183606745aa520d97be213c5b8420f96da083c5cf50999736426459e520b9746083c5b850d7a1ae19c225ccb7b09722d12904c42906f1481e5d08b6f068a0ff2902c0a3166d473606980b482db218c0b64f319e62294a0b6d1cd02d947f61a2840907f90e460a38391029d05b6435816ca3f327bc3f98a30a3ef1fcc44551f59c761324040416d90c605b46124493a1b62d620b6c16d092610ec8fe88a523f211a4043831b062e47dc35286c723ea309c7889061240543ee87d8b68a40730845c58b7117de306c59b87f32403202c8ffc9b9111547f60b6849323f211a4043831b061a47b441b88a1184d47e68fc816ca3f7304c4268b70a3f347a4613416d984a05b4249846723ee1a94186831b010e118c21d876f1cda1b1c61387990f361e0444f8d1b13222e8c6098c2117722dc45f78c1b16aa2cdc5e68a470fe6192c2878fbd12a947d63c191f49cdb47b436b8837111a229c30e87990f361e0405b8d3b0c7603a40858c211772306c5aa8c09166e2f3485b83b50ca638a47364493810a124a8fbc16d010e020c71d81898ce2062430e51f58eda47ce263852ea3e330843f98c1aa3df0f4c1ba51ed8aa635de2cc85ea82db21ac0b6423984720bc2568c5f11c412ac66a48ad08cdf004c00f45cf8c9a2f8a110cb8907462eda0b6c86302da10e41108d7723da06e4337910b1562173c56d87990f0e1a82558c01700262ac427f51ed82da35dc33881c108ce11a461391eb984a47a64508caea3cf143c8a151e3913620da8efc84b18210626058818882db05b46d851d18c761b5a0b6cadb10c6474c18d830d087205b43cc879b106e140444688a1113e214c0368313046e0dcc8dbc03b1745442e27e850100362ac221cc5530b321402189c06b00da10e2110c54f098e13f20b6c86b0442124c00a83131a3e05b4750c7410415125e60b8b5117922e1c5998ea117d5124e0e081b923be19c20b6c867236e05b211ec8a910b105b68f182211c760c3418d808323a2007400c84cf09f614c4035806d0b3205b4338849315b608f444688370f420a8c42c423d95b61a944318dd1061a0c6c041843b0ede125c10686a510c6374400c876f0d8e187431d823d0f36088c15188591152442c4428a3713e6304c8f2c84d0e7108f610688630ede1e8411e883701ba0dbc4508115179a308460d8b551772302459b90b70ca60ed40e880471bd228da8f1c8630dba2b6a8f0cde10339477e4338e3aa3a308848db91d0a3bb309c8edc799184947664528836a3af34544f751d58f3e309a8e9cc1310962f7a8e8c01d09fa13e43a085930927124c8dcc1c1037219c2249c0151a3e0c4c105422190d6))) (q (q (ReplayFast.packedGroup 6 0x1e6c3cc876f18b618dc2818ba3179a2d545dc92e51715316e62d8bee8b77306c56d8caf1fd62b6c3c685bb23a61e6c3b78bef20c218dc42c8e410a060e8497e8c2117be2d545c592c916e14bf66e88b8117322d2c8d984511c95491600d81149fd72b6c2dd9245183516ee3418feb0c3a418430d8f830b75491656d879b0f1a1e643b78caf18b542a69228b9098b737448e992fd215216bc4fe8ba317be316c5c550a996822f1c5dd8b8f16ee17c4854819ca5fb4c0c9828d9d0fe617c42878b4f25fa2e12983c7f317d14c163f98bc6a6071fcc5ec52e797462f345aa8bb925ce2e2a980c2e505d612c297fc3a516dd4bf61a589df22114bee4b983fca5f32e9c5ad88c716414bde60b92f5976a2e1c72a8b50a5e710f462752f1845a498a977cbb508122db2976c719258d4bae0d981bd029914ce1e6853298b70d2c62d52e1a3864b845c352e9866612aa971d2e318314b9e28792e59caa316488452e39caa2e22970c34b13194b7e00a801713a128ae3e58a2aa5bb2f0c6058bd525222f9296dcb9b17262e3c8dd8d82a5b3079c38552d787b212ca96acc1318e22f7a969c105007d261e4c390b6a3173d646d18e170da21b4c68f511ba2361a228bbcc2b203a462c8da425b84b645da968c18d031e0dd28c4c89b10fe12d40f1805095832b048c488aca59f140c65052cd8e7232f458752cb8876439a565c1c115954b261a1871104320e940ce84c313f94b1e1a2891e8dfb0cc440186fca58b25ac1c5419f8696067a961c5f116f14b063f3842f10fd285e00b8a16898727c46ad84c313194afe00c80e2a57b0f3411682a8a57310ec2218451176e4ae45c452bb972e0d145b252b9951e0f0467852b796b23e7c5ad456f8bce15ba95ac3d903d212d2959c3b51ee11bbe4d986ee9b6f016c62089b51b6d145e3fe85170ea536de61a85d71b6d1bbe61a85d703921bba046c08d011e12227b5c0131ed54ac62f285a48fab0844146456f8faa025c2b752af81d204ba342c2490ffe2a622b7c7d50ade1a142d252ad883a21fa4cac89910fd13864ca84e0a5572d2c4618b80a553148402152a7a2c60e626cecb9b0fe62e7262bc34b23fa36740d180a518ad4a965cf8c3d170d4a865068a38a4f7040c01f522d8e361d4a2c2c005136a1612901c0b9007147765c590931899459608e80fc8b0b151c2a485850bb102c639f80b0a217067412584511c613ed650487bc9cdb2f342878bee9c7f118422f80149bd7092c0ce834318b236a26e0c705094a1c1a492c3cf124933ce341861a8983190c260432991b62534194482d8fe63882280cb49180606745bf4097812e167c0588adb0f0214043458c248163218c05880970b3e309c4168c2495c31c04258416d9686092c5bc40b1812e1a2c612816d012e1a0c34586190162167c3b7878d0f36489c7f3801d0c6e219c4358ae123ba2a741df922c95c322846578f111c4a46b49014ad18e2216ba52ac043007e18f2280c77b0f0e1402416c78d0f321402346cbdb16da213c107466b9bd6143c6e044399c7e2d7c4258b66835f2e3c5a08bc516ee39545d24187a3be2f720b6c68d012d02c6335809782da02c456d886710c6025c61284c9003a21ac33884c70f1a1e643cd87811ba2061c8e9910b0872020c932826f19e60e7c0d7882b8b9e2e8c5e68c1b17de30245c58bdf0a1e1ac41a59142903320645b841af913e06ba0c3c7810f36132400e886b0ce2006c0c3876f09d620ac416818901064994137839f245920b63cd878d11423c444168f830c39025e04b8c24905f17344064819979a2f7c5aa8c131812009c59b409790c621ac4178adb0f0202c443384c700362064684888d1abe34244468caf1a122234352885907ba480c3698096905b10a41e88fb514a92066058886710d620bc56d87990f361e3400e801b15a220648e9850100d601b4189823724f646da40ccadb02da02c400e84c910ce20bc4358ad10f021e6c3c6876f241e459468d901119de2064416826f24ca021c9198e6c95a31e043cd876f114232bc9074097812e18ea417c86301621b2c433816d15b61e0436387990f1a1a943b7886b15a21e0444f879900361dbc30e8ae10e1e20bc95092a398422f3460d8bef24661fcc91f8dea95c3006c30e8859031a2b8409f81eaa543249c5704ad19ba230845e68bdf18362b445f7529f8c861914591529d97862f543288b2ca5370eec1ba482b90561c1a568c7f315a149c69388880a5332edc4478c0695a3143c3218ad0a52f2d7c10c8b42a52b484444251c1a3822e22949cbaf14962e02948c5f11b054a3e19d928d8b7e173441b52879766292c5c240b190d602c2941c33b106d49fe9158880a4eb2e142238bb2a48f17242e6876ca4870d0c5c3522fa45e2d52908d121170d47665d88447170547062238bb68163218c05844a795562bac5cc8b3d173600ac5b940b195b61b742538adb250e47040b6876f184a1e643cd92271f6201ac2cf91d90c3a219c90888a1195e2b8478880b124fe19c43529202a423187443391fb1a12490c86b86d10d4a14c431d921101c2042c6e7803b146e377c84c524390ce34248fd920f10ce490c4c89275111a08fc01d9246a48703847c18019015e19c41cf826f15b3021c56c51d9a44e1e6c712806d0626219c3b791d91a3648b6684920ea3b3219c3b7888d10a6) (ReplayFast.packedGroup 6 0x1d68d08bef17722e2c03a8b36a6ef1f1c41952e7a5ce2fba902cadb01cb481407253678e3231da99ecca3252131763888c1281cb424c9b8886301c9249e3cf885481cb0d149b38c5d0d921b2c3528355241a4ddc5ef8bef0be2248c4a49291179a309407287990bd200b40258ca481cb228c99e81e907ba41e43cd804f2142053c0a681031cba0394198845b124d4dde1aa920d17be2fbc2f88bb9088623a451a888b10ce47c29bacbaf05022cb262ecc5d240b218c8a18c1a9017374c40551438e32218c63b4e579072395c4194c5d98ba424e4318c1a98bb4d9c9028db110c62e8c1aa8863241a1a9462e931d20f2173c5f7834523ce2f3283cc3dd20f1317643186a517be31745f791a1068a0d5490688a10d4a450c2878bcd0f32320262ec355241a2fbc604834515222c5456b8b3721262e2c1d38c5ca6e7004c00b9372a40b48146d84cff948e33fc72a4ec980921e7c77186d7037e06d476449ed8026005c00a89eca6e7005450f5205a40a4dc64318ba2a40b4814997c8631a114b364478b2aa40b4d9c98e884f0d4a0d5401d9205259a213c5dc932f17dd4816431920518114d0e20483450502291c58c531d90c62f7a3d2c31f0f494b3644992c98f364d0a93ec59d0bdd2c4e4278b12888311048fe473d8bca1cf20eac46b03a916ce2f985b2882f190420b519d909e4b226d6cd091b59461600c931ca18f1e3c863511988564462568c77115a13f0e4278fc29daf0f4c8c2430988420c226dbc38701f203dc8ce45b3804a16ca048c0911b6d105e1d38416935f1fe44d7457f909e15fa261c84d098539fe76b8e7e98ab210462a5235909a4b32522c647148916de1e2927c86531dcc2db408f811e0ca26f5c3af1bd5451e3419234a09f17c482750e1832a451a86fc84b21bd35e64268d78a00b1dd48024281909e0a0237fc84b21c11bf637f86fc8d0b1dcc3424efd90963bf299bc651266d464e38c9192a2df45bc0a450238c9e408a878c8a521e13a0e1f48e82a3170ef48c552918c864a4295ec333257948663f39218a2fb17cc8be51278c8e449a724c26b1c914b0644d92c0a6df1a2c30d50ef88b643ba84ac3b91a490bbe30c909480bb0bbc02e50bb87b242ea9b6c1c90dd9093e1278754a6d71ac4748536790c64d9a9b4c327090d4d9e613868d90c61a329b2d27317822e945ae80a316454d8e5e08ba516ba3e5c591536188122c3a8e2d1c5173d18262218e150c1247f29afc84f11d126668d091c317d62ccc8d58998a5c3303c42592e08b2f165c3f651c5976a110c8e252a5982e48ac9524027981e2db45998bc9004e2d429aec83b1d7217aa9adcba9111e2f8a9a7cb65111e2d6a99fc36326674b1c4aa532b89ba2e3a379cc0d178e376c5a7468da67e16ec99586f307a20f6c42a888d11421a32996cc590eb1477660d8e4110ce2e2c5aa8c21179a1dd48ee923798b20672379d32b265a223499983bf0de616ec4338ba3177248dc4dc934ea6b326e457f5333a41a4cac996888d26654d5e684930ca6ab07444c3533397462f7c6048bb916e246dc9199332a6a72f243ba8b50a6a34d2c11882b3055e0cb4139534f98364d1c9a6cb8b1caa2d529a5c22b20fd4d262cf8744a68f08c41ea907ea68b0b9441d534387be215a9a0c3df1d891bce379933f8b76321c612533d91462afa99dc3bf10ad4bce1a583ab25e54ce628185d10aad4a7e5f3929f17ce2da45a68b2f178a17c499bc3b3005d41061069040a66b0d2c8108e548de71bcc612533381460f7c59b5331869626344b18e2ca65f17c47cf88e914694cae2dd885aa41f0bac03746f398361bcc604506b87be216a379c5bb10b64cb4450932b0b76216c996888d07aa0efc4338c1316aa1dcc90741d583a239dc4c289e5146e3dc424481d50de641ac73c840b081a0bec2ea8c4298ab211c62a8374a6572e8c5ef8d091bc60f7c1e4932aa40b2ee49199204a65b16ec42a532b9a1239dc59b8bb901462dc203ac34b00e94ca6388932789ba4c5a992c5a30b3620ea991c77516954c864d1854aa63f2d445cf8c17181e2db45da930f25e947168e28bda8b77218c2dd531d8222425a98dc88f1de54c6679c8f96a62f19743065315972e223c5c6531389ba333a988cbd3111e2e9a4efc9df0b5d315e21e8c56a61f33fc523530d97462f7c6048b3717722dc4985d23301454c2613790108cdf005433752a5983a2d445c391e1254940a68148752a5fb140c31b52dfa4aa2a72962c2e505ce0de22ddc5bb1849490600992de9b2308346c845bb90ce16ea550c0dd07ae2a827f5cf2713f93d9e73880f5075a4b144e64e2189ba316a67dc4dd06ea0dcc05b820d19f5382e1028040948b143c52245bb98362b6c2dd88a1111a1e346e887990ede2e8c6108bcd23e22ee470a8a371bbe36bc2d78f668b77306c2dd8adb0f1a37443cd87990ede2e8c6108a9115ae2c545e68c1316aa30248f88e0b235a2fbc920850f0c8e16bc4c88fbd0cd638845008b3712aa2674074883f1472011c44585471eea10ec7bb84db19de3e345b84e0b8c7218dc42c80e90a060e846d78a0512d62bfc5c583c51a3634246f14c5b808e11441d68e0a8b7716ec34187050c36208c04b45bb98362b6c3c685bb1ba21e6c3cc8c5b1a3621641d08bdf17462f346098b5517722dc41a284091bb5316e56d878d1ba2)) (q (ReplayFast.packedGroup 6 0x3e0e883ab001d5006610871318254ffe29184cc893f127c25290a0a7fb211c1fe53fb9ea220d29fcc3bd07314fde19a822d05654fd65d88b6923fa2e6a9f9c2290e8d4fc66048ba317723e545b84239859608e29f7c26522954fb61d78b18a7d702dc339861ca70307bc0c681910c393fae3888343221208647f552e7a7023f3497353e981a2187a88dd01d01ba0f5c88d83d71856025c42d4df59bea1bc29f3cbb116422ea45d28b3f15e62dd29f2cffd17354f8e579850f108639c2579c50f04960eb407a8af322114f862979032a7bf319c7a9823500da13e29eec265079232cc73e53db97de4bcc59b4c3f987e2a728ddcb93172246ec5b98477163d1b263648ba6a7b30f5c54953d7a5a207ba9eac96515294f4e6b88014a7a32ee42238b8aa5872dec961862aa79f2dc457b8bb8a79b17242e68764a7970c3c1858766a7930c4418a87668287050c02553c7981e2ccc5a8933717914f162968636a7871d8c41a53c197be30243208beea77f40cc68f8c650ecd4ef63de92a111054eee609861309ba2f32020c04100861da2663c897198d4c1600b801514a94b265b383431701443e3b4876506322032827c78904c61da2013c027180940ce3b48fcd0ec93b4e2e385c30ec91bf63b385cb0ed11b863cf83df20651a362878ed28adf4c145e2438d913e4b22072c81901ca1b1c435868c81cb20642b7886b01ca413c37088a307a2218c37e838d174542b638c87be931f0d0c4c746cb8bc64062364cba916ea2c842f884768adf20646d8889f10d60394346904f0dc21a9436486cb07a231ec1c68b9317362e445c7910f1732190c3b887110ade367485653239a7e2f0c9918c0aa76b3dbc7b58a1d002e275c9da8a1aa77317c44ef53b785ce20ea9dacdeb14254ece176823aa7631e6c64353af803a3d4a9d6c3dd03d2428294fd29f18154eae4aa8b0ea5874b0c5bd4b1386862c4a9d4cbef18362f3459b8b5508e62e2a9d3c23306f147761ef8ec28b231644266481980ea206403d8db0903301d46d888a110c600b478891dd1c4a20628eec0751b622284016886310d63d843c68c7b10ae0e848ee53a587b63b0a9b9d373221e27b450d8f6b13ba275c7109240a74700ec887519d8ee646729d0c3a7118d4e7613982b0a547042c1e592a31c2d4b5613082b080eb21ac34686a510c601d496a939ca73f092c59f534d972e4d345d6539d983634249c6cdcf146e2594997534d96fe39545a4532f97464d345dc52d59b624e64997518b9836304c388938c80eb36c499788631a1201d4435868d0d4a0efc9cc8867273a37448c58d33041a216c3b7879924e228dc4f992d517994e761df939b8f1a216a9ccc79b19814e5e3cd906aa65f21ac6d8932f0872218c68491b71a121e6c9cb532f90d636c4997878d10c648348db9397a0d64c329cac83b10620c3c19d539398022d243ba8500a427306c5dc8b55179a47c46108b8b0eea230c2239212a72337846d0481997be2cdc40c8b7118262d545e68847266d4e3e0898e5ca717306c6048b3717722e2c61081d107564e2a9c6c77118e14e2e2238986a7134e245dd864f16454e26326865316494e1e0e88b36a50f3a4494345ef8abe15742cc85eea5ef4bdc5cf5385975e2e0472a8b4aa4cf0e1c57f9266a7071e541ea8ec8a6cb4d945c753819572452a9a9d353182d039e0ca80e69d170f24745537f887642da9becbb11c3e2eca9bdcc0b1c3e30329bcd2131b5d4dc61d183a916712a561d18a94a6cf08bc3a652758de2242c7484889911247644448e9124e94c761178746a5cf0c3c15852a39a3e0e6a916c03f00820e6a4fdc9fb1105197632e817ca2871c443b88cfa990322846404417868617c423b89c5139a356c4848416a193432474850cb87ba3b12846c9bb124218341a7834d211941ce8f89072a10f48ac4414889a4562222841c461021a33ba4d2c5f1134941ce60d8bb918262d548658b8aa0471f847424ea380d208cc5454d0187ae34026c0c795268d3406841908706ea08cc06c806e85830b0455245158a2a48b2581c78d06412b0e5a183af16f205b41a18da8839b073437648038c82408c6c08d848ea31e7c835407590d601d237ec79310bd0e366d888631836348c4318bdf10c60e345f7456f8662200c37e84b5085215bc751438d8d1a1b24839886323a61a942f891432522190c4e289cd138e330c4b58a371a022e2c1a58451131a222c388871b0e3a1d443fe87ff16062b0c1c6920581f203dc61b514390c62f32827d04f26e1424e1d48da8a0e71e64839504f8dc2413c4318c1b26ce309434686c9113e1e3499d9073268e4b9a839c89f0bd2217c8398ca4a09f424c370886317de3174612931d0d1a1a9444f904f26761dbc3cc88672545413e44f85f123a62ee45c5834b209e263459b896314d639543cd8b549e1b0d2c7864f5d8f2e41d203ac07515b53b26118934b10570acc157830b04e501d64318c1b00ea48148a186e110c630944318ba3114232bc4318bef10c61a3463d91d3263a1a942f88c09171620ac3208d8d20f22cda6d2c9fd221101d68499371240a01d498e4ad99b96374c97948eb91d6031a03ac68d10c62b647308d0916e201d467780e917de30249198da51eb901d668486a500ea4de47648bb917162d5472c89b91ca94de673b8d0917de30245e685f11489) (ReplayFast.packedGroup 6 0x2c2c42d8293054a0e5c2488263029d05560aa8f2e895340c406e887d05630034139c4f10c45099e3c493dc82ab0f2c2fc86a70c4a1e9c42d876f02aa2d443a8908f1792191c81d415584ce24e444683cb13e2216c3b78c250e260ac40aa87350e6e212c2678bdb2062037443e862282ab099c49c888d0796216c3b78c25112e262c1398713041a085c1b981550af60032133c9c50952099c61244a987961d445e491270c8e305c77880e91a21099e13388971321099e3d3922104cd127e4258cfa84e717e4353827284cf1a9c4e28a3504ce4f6493f42b1984a1f243e585f90d4e1c4c4c58939112e0554139cf91035b21945cf4155976a0efc3538a89159e2c3413a87a7119e234c0aa93d904ce271c51b8885217222020aac6a715122b3c586927f245646a460b8a37147a08fc12282491bbe0e5c1cd85170a2a10ec07488db116a07240aa81ac84cf0efc36d804f1792191c77880e919de0534131d2eb27ad097e6c8861282c719c40b18167145e099c020425b9da615ca004c005133617c46c2862b1c6a002428d41e390c2309a08dc06f19b63a12066c04907b2098c83c8339231e42ec55c81dd019a0bac25a889b184d0336024807906720f648c790bb04be046c0ee806f04760334705852309d2156c0f192d7096a06f40c9814483c7209ca1f40cd87b2033474e411b80d601b42f2823b09e631e49e1855a82030f640249421056101e603c83d90092052c69381e31d2e033c0ee810104b609cc08d849f095212ac254827300f23a5c0ee804907b2052c06e878b2872098c00b90cc89574754652855d0bde16649fb806e895304048ea80791d2e01241ec814b019e349c0f180dd0202096c13981dd0236127c0218523099612a400b9069065a070c652882b0562174411683711a3e3f34188806f2816167444687c51dd62fbc6048bdf1836190493a8c208953206456d449f8c7a148452a427384b601e410f827303c601243c585270abe176c037822d066642ea139c08700f23a5c0ee83d9009209cc3cf913910ba127c25491b1273909ce0808c2684b70404024825b23aa3b8a12dc0791d2e077402483d90296033c69386d702364aa402480791d2e077469391d08237088c12d8014820301241ec80790296033c06e81e30a6a28542168e9703ba040428f8017065a218c08d90f9062e33c208dc07900920f640a580cf01ba078c29a8a151d2e077428f8017065a046c68f86e11845046e03c8e9700920f640a580cf01ba078c29a8a1503ba147c00b9069065a14842918503085a349c432940b112e3bac614811b0462061c4308dd117ba178ca068ba0823701241ec80790296033c06e81e30235040602483d900f2052c06780dd03c614d450a842d1a4e0404037822d23450406272855d0ab21e742c84079820245dc08281e319be14d401f85210c6e43b403c879f15b604048bb81e319be041429a803f0a4210b4084810b009209cc72e86d5065a227495a4273810e16fc1398559257a139403741e387b203640f18eb4820301241ec80790202040c2998be101b204dc66f842d0a6a487492a822d054201bc25584e522c6147c75f4cdfa3aa01e25f0c10100f21e7c84a8c2682030404299c0dd0c3e40742cf8532820301e43cf83d90092040485081372885040603c879f07b204040ee8eb501b22f8234ec86b10ca1a725f0c1bd184e10b425582a12345178e2f985f117c114d6111811b885a468a03cd0ed07b2012408d80850212041c0ee935100f2178c00e85348bc7046c1ec81dd1d6a495402490ed01b2460c2ae84cb010a04246528107105608b4037859b24ca06f41b884af111a178c03c80e90c2e30a46138eeb10c2432208dc3d90236185ca21411ba1da0f6402480dd019e036409b8cdf24aa460c2ae851f0a42397408d832d25a9337e00e82232696337c00a94450a4a43328c1d25509ca10a40378333288d43b61ec80490f16098c8768e5d0a4e460c2af80cf0b8235ac645811aa1db1e2c1ec804921da04040de81dd00fa3ad429180d90abe15742cc842925d201ba131c263065a0ac2a24cbf9180a3bc45f55447a88e0ac4255839504e5511e0438083065a0ac468f84aaa3070f640248eb50abe15740f185990852460c03750c9983e2f7460c90c917d9511601f811b0446097415754439a4a309a74ec10103ba3a72a20ce7d04ca32ca21fc323087e3ee2a1fc77d0e8950f627a8abaa24b037c1eb9125029d4c1631c8109260950ee44c90069ebb0f4c7ae54398efe40caa1bcb75167e2c841d6942b96ea2ebc590834b285550d61d58b34a86708cc3a3466f802e19baa18c77f2035284e00b8013002a284aa17c7b107f531d663a83848e9b133c3b7874ca5af077496b542d92b22c3aa15cba91766313c3899020a853252431754278fc620d2a12c7790ec9508e9a68c00a60b004c9825421a1760814139540f97661c64a0742e185c20b12a0fc23107a60dca8c0c26523014fe608393f8801f003c592541d97ba506e5e584dd182130e65e98c3917fd506629086369d9301247645417951608bc037541588163102a09c7131c6d50463bd9032806f00dc71a540f971a4b1c5ad4cab92ca271c1c28cab0a8150365f68a7d1711502e258813f0959502653684b0a80f4e145cc540598263db45aa4c5d983631743a94e9787b23a5aa01c22b0e95)))) (q (q (ReplayFast.packedGroup 6 0x50944098854801f140c6a9889f011a08ac53c87e10fbe1e049a583d7077e0e8454592171ae2007464a888d102643fc11f8209001e0584707400fa42e003c0b0c0df0c39003e3a484cf18ce44bc60491a102d621ac90a81610a3e3bac05b84210876221451b8a3b1376240c4e389e707024b0c364800f058905ae5d18e7702d63b9c5c5416b92ca28dc8d68dce811b1e04695808d15f614ac0468afb098e33246a987810e8a204c87f823f1126140c2918571113e32547db83a107ae096c435816a84b7173c12d4afb8f02509475a816294e7178c744452389d2148c66481628ae302343c08ea31ff213bc55d806e858b2c9c5f188cd1751096e5f7825b16fa2f445a38bab177e2ca42f184471ecd096e35c85f90c5627344b58bb91716111c539838a82d72fbc5c58bcd166e2d545ef92330be23d9a046c781011a21520b3d3cb1a9d058e82e9424821f2cdc5aa8bb925662e8a046c89f112602343c080411b023a8c64a810f010a020c0b1815f1d7e03a40de810d04da1d9c3b487f11002204c29782c5118a10845ef8e9d1f6e0e845c58dad146e25944e38aff08de2e4a0b1c10f01060214449808d0f0201046c08ea318f201bc3a284f30b2614bc0e9876904da420c0b5886c821f02343c080411b023a8c64a811902c6043c63c806f0e8a13cc8f98e6b02cb021c19d41638ece1bf44038012823350944029410821f1e0402080d300d6224c0468d810ec6342c1df83d704da046404393c9016a05940b3857110da1f443e2408d8f02010466a8afb021e40cc00993bf1f9a14a49e593c91d6e1f7c63c87d10fc2096c6438e57111a1e0464380d30a523f34724823f11ca32547db83a11da603a48078635084221b48cd81630ce62e2c5dc8447071625a44b28907130a02345d18ad7179a2cdc60493891e620752210c42108093b4e05a863902ce1b5275bc8351066227c7a8410f8f0233546c08ea3192a020c087833b1d6e335c75f81a71ea2456257dc78100821d9c3b4880722aa043c66b8ebf18f22bea75fc15f23992bee3c08afb1f6d386670c81349d6f043c3b1826d230e0704677416b821a05ac67780b52372034c2cf806e9d6b394c409901a9d3b215444f8d8b83f2302257dca7919aa08ac1b7804115f640cc0098529100e4f2c9fd4afb821e3e1c31c499b9496111c9ea8a36924f2dfc3558b7c8dc3302459b8b8b16e22ee45d1811f1f2d0cfe30e861f0b3e13ec00d84c71dca04540df863685370d0c5c540e1924e21c4070411f930232ec4c289651b9e362c93340e19336025c835892710b60f2444a811f053601341d08cc1112e2234370861b0c3a218c74e8819098e14b427d806b00da038457d86a50daa020c19f82ad047e21947209295146e28f44b288cb111236a41c284511719206631d8637037e206274ec2911d3a3adc27d4e9d80d601b407080190475266e04b8927133613dc2778e9d0c3a3ad4117822500de03546a44eb590de1d1a74ecce910f64c7208fc09710b60f248358927023e266c27a8a2f10e218746c8c90d12f5266e04b89270c3633a443d9366823f025c8358cc110b60f2449383a1112a225c44686e11d3a18e4352886110ca266c6e78b331b2228ec05b811f0242279c30e86730dda30126c8cb9f16da2ccc9298a3d119628dc4ac8e411b222ed2444c88916fd3a76074809720d6330442d83c90742249c44a8897111a1b84430886513373904915899b1cf339e49248882933728dc51e89651196349c933888996ae2c745ba8f9716e5025e4938895112e1b843ca879f10a61e2404b8ed71112042c7ac8c33145e172455d936f206a1b546f6837f053e0e72444c76f112e22344cd8ce90c3628bc07488611ba238d4915896712ca280451b88890d4a18dc281875323b2220a4cdc897111a266c31d863701d21a944308889146e259471a4d2796ca2eb46938b7e9c6b48445da8b6d152a2e1a693c4471529266e0368fe71335025e4938097133721c430d40978f12249c429879f0f2a28bc4cd8d27012e33a443e924c812f249c44b879f10a61e245178111022638d431b88950c3a037c04b800d1d0b493403740978b4213ac04b8865245a1b5454b80871cc138d62638d3b0086021c54b8e0b90ca119a693c79f0f1228bc3ca899b0222349c31b8fe700d61a64070861c9a4f1e543cf88630f1228bc4cd8113124e214c3b78895112e223437086a50daa021c69388710c3936461d88f9708122ffc66fc84d06c532969bd937d19be3292693c111009a0384035806909f60cfc00e886504760aa411f886126f648ac9be8cdf194a2cba66fce1f24624442652d26918022da45cd888717c33ce47ca4927924e215442c90510f2a1e241ea83c914ab1b5c4cd8a2fa00218e24cdc819121b02140df88279a7618da40cc97b022a187400d869909f51b863cd892e8daf187c8bd80af003618e4936863a8bcb03d43248ef085373cec64c8c3b015e043c7c786d51dc6173414d890c8bb7030c3288612893337b424c8e168b2308cc0374573803a156e1028f328aa31f7c8cb45358a12143461b41cd8cf20732299cf7917b9147e5fe8c090cea2f7a28bd38917821944595451596ce2fcc5ff85f30cea434a272c551009d132e366821e895722b420a88ce89231c844c642a59552237a149c503218905560aa8c2484c70f2c818899101ba) (q (ReplayFast.packedGroup 6 0x34244858d591836308461287190f1a44349094d599a123024434938d10ce2f3a485cc1b1a12304c839886912152bee30f859f0c39242e5aa87731716092c9c6932f0d4a259c31b8a01259d09ee60488af10b62cdc3398d0917722e2c0a28afb00960f846ac861f001e167c27d8c3b1b9a1a942e8890b1d9905163c083a1166e2e2c01683d517722dc413d8c8710aa2bec604888d0c3a1b840e886731d6e2f34329886b02893ade64c8c3b01d21a944cd414597fa2f3c0a2427b805a09ea740c8af18112bee5c5878103aa0f545b88343005a2ee47ef827507422cdc58a8ad7190e33546048d0921a207440cd84470dc221ac5fe8bcf18a6266c51b8a3b147a03a44b289e7119632647608489179a0b5c17c83270ca6022c74046e19a122e2c5b883430dc109ee6a988af113e30220eac1d501ae3ada0eacb8b16aa0e8459b80b7162a2b5c5488eb704f6322464a8c091a122ee445781d11e762f343298047026a23fc4818cbb03aa314c57d4eb786d20f82457c6db17de2cdc3248d09115d3ad602880df1fad3aae084810527a600fa74fc635037e40ca74ecb5d174a1b6c591936510d62efc744c5f30cea1aac8694e83818218422d9c5b3110117d67db83bf0be931f61eb912501ba31f40a5814f112e415a73bc3d71bda385c0d993d69ccb324c704d1170ed137ee64c84d5021245726d6cc310a5609943bf86fd230244140208e751db24e3a6cac59f06f2485c30c869e9b171c14386819103d535c679e81349a9f1a447eb8e6510fd33261e48ec2995715a43fa87bc8b031d4c3aa850d0a1200e461a81590c02160462048c1918228ea63ed125223630ac80e8c758b3e1a8a61fc2bd07f530e62069414979f1aac5fe4afb97462b764358bfc9217242c52548af966e2ee44578b8a958b1e04695827a957b2a740578c3e84f709ec558c78119812516435851e915f46b436f8a4a84f719cc2fa81f91912003c3c08c951a123edc1d083d7115e2cdc5aa8bb91716074413d8d590c3a186c05b80d701be352479d8d71179a3ec466a90d10ca6011c4a2813517fa23fc539ccbb18a509ee0e88447235a2fbc68a864901ea359c4c088ff146e1224099896504f60e2a36fca3712ca271c36f4985a3ea2ac403e886b0311251643586d321ad22be6448d8a8dbf3a7c716460f898e417a26fc89310fe1f9c02887e501be188426f8607803a13ea2fac1f9021d11de2918477157a29dc5be8bf315fa2e545a38bbf10960d2c0ea877709ba26ec4b289a10c1a3b9c8318457153e17d41238f5688ef0744303884b08ee2e02303c5f303a21aac37689e513c226ec65d860d18a64a4c26e8b76821f1e044728c89192a3424457810f0c0b147c2b8cb3717722e2c5ef8bfd03a2193c23bc6ab028b3824629410f915e1e0464a8c891a12003c0a288e510d6043c4338477146e2cdc58a8a9115ae2d545dc8b8b17be2e8c5628a4b0c9e1a940ea8c3b179911de8e9896513422c545488ad7166e2d545dc8b8b17be304c5d194010c9e0eac831834b12423d3422b85f5047e091c63e8c35179a0b142e980470eee152a087c781192a21ac29188af191234244728ba3021e240c4b289a1115e1e0464a8c891a12003c8e9814511ca2cdc5aa8bb917162f7c609864f158a0744773823f18fa2f3416280470eee151c2a581350a061b7c30381d328023c32087c523130a28dc5c58bdf166e2d545dc843f15ae2a4458a810f1d56102c307860485872f4c61c85170c1905163c08e9d08ee0b0c435800f10ca322428f8781192a34248e985e31dd62ee40a28be5179e2c9c5bd93d91496173c5de8945146d05163c08c95058621ac6448eeb10ca342423b8bb91716318459b8a3b13ce28dc4e389bb1912147c00791d30bc60f5c9ec85cf009e18b437680e90386051405b93bb17bd11de161886b10ca322428f8781192a178c7758477177204748d08d0903a21bb44f08cbb0ae2292c5bd4571823a46846848dfb171511de644811d23420b0c43585e31dd61e0464a8be3175a2dfc5f884471b96271c51b8f1310ca3422161cc89001e1e0464a857105864f648d0847710c6365477583a114e62b745f18bad16fe2b645cb4add94e63bac8d0852318ea2bec6558add175e212c5d34cab97ca212c5e74c7597262e445b98b8d172a223c33a8dfa95f7468457d8b75175250ac1a581d30a063b7a57dceeb15f62b7656c8add16f12bee5bd935b06963c345258eed146e20044b28c7495bb074456c8b7d111e3a0c33a8e0894e73bac8d08523163a2c7c5958b21164a2cb45938b290696223c630884b214628dc3898cab10022cc223bc781192a32242b882c327b222bc23b8b36915f322460444779a12148c5f78bdf0d62359c51b89c708ee2e2a2b8c5e310c6487a161cc89001e1e0464a82c307ae29ac6ca888d17de173c60491d30a461ac46b38a37138e18ac28181d3171650047868ba2858732240078781192a07e474e8bef1a12474c2e7852318260b0c28181d317161ac46b38a37138e46ec92f87130ae10b0e2e782c28d931ac46b38ca30a810b0e5e68b3716aa2e2c5ef8bef18260b140238e710eee0b0c2a345e394e6178c5e745718a4650dc1a5884912d64f6a291ce77249110867738add07150b165e684dd1825096e26e88ae82d7179c9ca408d96fa111c5d5400f8f0202341158a79001e) (ReplayFast.packedGroup 6 0x2e123accb57266e010c787471d8d7220b238dcb4f07922e1231ec355087210241b0863d26864a5a370cbab168e291c5f9463da6ea2f522d6c96512421c44a03456587a23372209c84b22850b061df837484f714a43c38c3b047b3b8c2f741d591ca39dc6d1810b053e139431e4033808e161200fc845068e0d2445a803911be1ffc3aa40178cea17cc2d6401380263da200ac3390f3a3a1a009c017002a004c019801e81130d142fc815901de02e480688d912b9010e1a2913080832b5435c8f42807b08647934033802e00540098d49002a005c0098043007a00cc4f6827b0f3202242ae8041135a0754433898483ab1a2c8684041802e00540098089006627b43cc803d0086157427a89d104f6285c2b28a1d111e288402084131436314c51b89c70bca277450c8aa110ca3dbc42693a28113288400a80170026287c021803d006627b413d8a170f32159450e841314360754866855f0232174407289370cea223c6e28c528083005400b8013008600f401989ed04f6285c3cc8565143a104c50d81d51a92157c51085d1088e223c358875121862772019c017002a004c11e92410582277401991dd139d00ce02082c113ba004c00a80171a922884021823d248204644eb850f0f1a104c50d8565143a111c125803325ca44244e58a0512d6399c7b78c2b09ee3402019c24b0eea0ea428781d5002e0054009897f011200cc42188450e3a1c6438d8da91426259c4b487d119d628044a487470eb218bc285820d1df64812160c015002e004c6a482c1144108f60098015002e3524510823d13ba0b062b28a1d0826286c0ea8017002a004c50c8863126e17e435c8ad9210108f61608d5313ae1c440098015002e35245108d5313ae143c2098a1b0aca2874223905112723dac7b7824b221231647334041802a005c0098a1f00821e0407289370be608f44e889d70e22104c50d879b1ed6212c2b28a1d1432219499a89ca80830b0402044f98be61b82020c4f90082394c7b74041915e24dc00b8015002608f44e88a1f09ba212c02089d70e22104c50d85f303aa0d0c98b8675190e285a457c015002e004c0218ab90ed2039227cc017002a004c209804309f226b482f80e489f3005c00a8013047a274450f884b09ba159450e8413143607542f984f9142e19d4370c60d14e626da27cc015002e004c50f823d13a23dac3bb884b0a6e104c0ea8a1910ca272c27c8f6f191229ac9b944f98826286c1a58565143a0ea400b8015002608f44e88a1f081224646a989d6847b005c29b85650f1a08f47b7934721a21e3444987df0e8a13e42cc806d272908f600a801700261e342b28355047a19cc50c88930fbe219443f8e6309f21d1211ec015002e004c50f80430232039449b85f30826286c4eb878d03aa28643ef823d109e0d0c6d993168acb2ae400b8015002600f437085651ede285486846e18f3633b2337c78103a5181612583a5068603d49f18dd300c115967b5841314360d0c4508017002a004c6a48f111442277403d89ed10aa354c3c689d713a21c445794413802e00540098413078a48b2209c013002a005c72e8ab91432382c1cf42c19126434211ec71910c2284a0eac017002a004c7b482c113ba07541e5922c83ab075416089dd0cde004c00a80171ed23524510803d20f24eb44f68647142d07560098015002e3da411e8d491442286c16089dd0cde010c01e8a1d08260f5c1ef8f6f1ed6075450b86470d62223c4f687990aba133c27a89d11de619bc7b48017002a004c4bf8033143200ac0fc89d683ab3da420982c113ba0f5c1ef8013002a005c33781d5113e354c66893b488270b044ee866f1ed208f40ea8017002a004c01e8e5d1f6e05340a580dd031a28640f7838d10c24ed2160c66f0026005400b8f691a922884021803d0c9619244f6827b142d08f67b48015002e004c021803d143e08f451086410c86285c4f6801f04f71e6480f423d802e004c00a8d4883ab3da400a80170026007c00a80170026010c72e863b047a27b400a80170026010c01e876f04f607544eb89d10ee6273c2af85e9142e28843a8864913b909ee11e89ed002a005c00980430ede00f42af85e9142e15740ea8e5d09ea039450f86d50c8218f4510423d83aa275c3b78017002a004c3ba8771139e49049a38cc9005a477484489dd113e194c50b41d58ede010600b8013002a0102087c56510b102a668480a9028a0394435930d1a0a3424054814510d64c34072810f184905166848605181102a6054890b184a1e047db827b03aa1872054c0a907aa4e6411e40a9815230244578bb9166e07445c583ab088e342458a8a9116e21b84844834307d222a43c6885b07c209d40a28c1b1d6e25949e78a9504a2094c07486390d4a3afc61091f127164a1c38c8f2d0826105451e8a0911961224193894d129e24f41608c409d7f1e34581910d145d3ade60d8b8b088e28dc85b8d5990d23082054c0a91836423c3c483df10aa051445440a981520f7c828856590b61e6c45440a998261c448fd8b8b16e22ee41d18d0918122cdc45786e107d23564128825310d60d0c1d18447162a2b5c5488bfd179e314c796898d133631ac4c580a9155203c42098415121e237c469815b0cee15943324d5997722e2c6048d09088e4f3c4b28a3718a642dc63bcc7717f9242e60d8c09115e))) (q (q (ReplayFast.packedGroup 6 0x1f7c3a3822b041a1d1475188651aca2e844308c1f127a2d4c4208f8f085a3cc443f8d3d180e167c492806f166a065484a837517120e84228816318321fcc8ff8c4c82c72e240b1860f0a06358476f852917d93e3e4328ba110c2307c5a98863176e3ec47c79395088634f494c8c070a6630642e885991ffe2214006806f171228ec06c89e7065a1baa6b2c8931ac93e3e5db92991f1d3ffe1d481f9180e2b4c5468b11108220fc5fd85330d56314c51b8a3512ca262c8318da9070e19847f88247034602942b58569186d3e3e0fc8c1f0fe6301c5698a8d1622212c420883f107a2fec29986ab1d2228d44b8898b0cc23fc42b3856b0ad221945d084431af605640ab83fb0072102c4738f8e9fb72edc4208b8904960ea46d48965146e314c7ed4f9590c24c0a06cc0d91f293ec644c8c69272a21fc2f3800c9f2b0ef41ba4f8f82a63c5c02d856b14221f3c7814f31885a227443f8dbb18d1034e069807c9b771faca194c598a9a467a0fccbdd18b22f6c0fc920d001e474a0fccbdd18b207e45ed404181d201020e3c3b3026604c40e3920298b32f745ed8dbb01ca2f445eb8f3117b2210462c888d1126228444f920d23a62e9c5e9878d0d563a4451b89651a563e1e5a18b7902da424a7bccd1b1aca10e27b7c6b9111531666dd8b4317ae3cc45ec885910aa0e843b7878d23a610e41df886507a22de40b68b91033a31647a64f69a41a474c3c6933a9b773da48e9843917b61e6c4498dba9ed333247b48bda9ed7225c65a4f699b0247749068893005a42227b3c59106e53c7e3e88f1e867b12bc25a830d06793d5e3538ad89e9308346f44f438f26046a79dc83d0b5e37845344f3190c22f7a787c94b12ed3c0e41e93bc9df750a44914eed878e45ca772c01d1e653b8e42d88590f3222a2065c133026a02740654c9f8dfa1da479991f3275d07561e58e171b46327c0ea4ed9912a2642769c1b303620e7a322cb33170e2fac07a864502fd25861d2834314f625846264ec198b2230a75fc34b20423b9a4c7c98f14953ade0e080129d3b350c28b419781b6065c30e4e878a5a4f3431b4e85810a021c2334e679b9226dc5da8b9f19763e7a72ed0430099382e7a480fc9bab2f246e48c0e9b8b28dc6294d498be6434a28ad2230a2a352474e4515965a14545d74d4996da13745998bb50703030c0e890490701341e5c38c17183a0d0c84540d581aa01f2680c343274133ee1df9097010606f49844ceda5a207b2668c8a525b132b68a5808325cd30be2958b018c6e1b3455c4ae789f630bc03e4ab98c763a7c31b4aa797da2cd43258bca944344548a447078d9e18e40d88706943f1d1c3a2823309ee01ba50ec0df0d261872196c1f124ba0cb431d8637037e165c3c18c2294372e8450cc865184d1f6e0df85968b431df42cb42ed85da08da2cbd3cd20650cb692e852903e32cd45ee86511795061e3c4906a81c7038c0f88861030d07c621683cd0672226c028847d032246220c3c86f079a038c216818704ca45448ab909524c604dc65982a10969061e2d18a1903e21dfc0c383cd01c601e42168d2506e602dc06782ed04460a8403e87ed0b2e4ad42d08863099a140c8b885cf1dd614cc5f689a517b907c60f8842d160107c621683cd10ca0cb2071c42d0b460f3443780e31a4a0dcc06980af0fb601448b3886503e20cb650d8a1d095a0cb4147880d8ece1bf44064a1d836647249df4a1b896a12bc147906f0ecd038e21683cd06ea21bc21685a301c606344308a1b08fa1dfc7084a1b885a0f34430837520ea038c70892d108f907c64318a19046210b41e682750ede1e2c15084ad0876061c1aa8b11151a304459a8b89183e2fec5ee8ba117961944389834b03e128663c48a17912e341a03fc78506720aaa03ec07d00fd168e04085a10b46186a040c3cd1dc210a4742407f810201fc009456d8186194410c83a50686231c65e856c942b212c9944a13900e201400949ed8d722ff2293c5271da927765c9834b16f5275e1de8e1693a3186c30e84f1139f037c03749cb847e27ea46acc9918761e0c46a8e9e820b335431b8639020a04249e99170935b14c469d801b22f526166e98ad492ff4b440f5493d8fbe22ca136c20504d924de0b3915a8427079402841f781ba3f5a0f8c5f3145233ec26e891d12421f243e58407262e31444b983fb0cfa31c40fb821c82ff3c4c6518ad4800f084c426800700220d840bf8f02809301247ac810b1baa06d40f84919a30236b41328c3118ca06f41cd430591020c14442490b87b232b2457c5f913bd1d6610c884d0d223f5c30d80b7099e3ffa26fc86516e62254485886316fa21847298b85167621543cc875916f21a447eb885906db0db426f475996ee242c5c08b830ee61fcc38888950be6212c26e84c116f624e458e86510eb222ba260c5f30d721302485c895170e1e343ef8ea30e8e215c634836b10fd1d6644a88550eb22e043c68b868eb32e0c5bb85090a06180c0728b7d112a216442a85f3170e21943cd886116e62cec5c287f30eb2225442c8861170a21543cd8b3b10ca0e843b78ae7154e0f4449c8b750a462c7402386370c761a9436781151116026c51b89f3120631c46cb81cb004122be6d789fd140623a435b8b570a8e24e40238b1c905b180c0728b7d17061dc438885f316f6190c28788610e3a) (ReplayFast.packedGroup 6 0x2e3c5a08ba500862f12838cbd517222d0c5eb8b5f00862e9a837cb5716762de458e933716ed417e5ba8b5716764c6c5bf4be18a462e4c5f18b2726b62d845d48b7b17c2292a82ec5f90ae111de404808e83f317d47108477173207e45c044778bea388482e8477163941760fc932b20b911de5ba8b7f111e19d423b505d806607e45c68b9709f319d427c41f98be6374429180331d7e0d2c88f867503f13886991803317e62efc5a38b29172a2f445be8e2117e9352e5238d4b1f2d415e33a9316a0a72d8c2f98b5ea0931144627402f96b22e445cc8b3d005e2e3a811c34b266226344b1925a93bf2c7c5938b3116462cbc1a587f313bd407e0428083101d403e59e834516710b0e5908b5b266e2e9a086c9551c6502d605a807c807f043401f41f99ba2148c0198923109233944b582c3035e403c355892703f22fd2807cdd10066248451b85231b9e222c98893272365403622891f6a0032f9c35c8bf48b5b39044ac85ad27c93ffe72093e51ffe313459c8cdf16953ffe5ab8b811676086442683609fb71ae456c48cd96ca2d6c9a788cc9f1f1e1c2948c3b0b9a2ae27bfcc3918693de636693c49ed307a445284b49e731e3c8114f31873233d40d88cec9dbf20d425188309d8331a421790f2895707a444d83cf085a12d488c833700a231a43a0401180222974255835e9c132e7c5fc8beb0d723e7a4cac6911329362656d8bfa9a4b38243b24c7b888633dc79c8fb89613033c584491188063c3c33348c19296283a3a0c42d0573227443f415d90820ff41fd8d2902ba243c48888b5057222fa305c8c11f3d17be3c98a648b0321945ac457181ea0eb46e58dd315fd048e28181228a671e4c9a3443987aa08c4a1882b305d210e223dc869174510e61189052847b08f431b41a78f26373429481a70b8217ba1fcd0710cc507e66268b4682471fc4649403383f2212c427803318462db46078c250246301444a886110ca20f453290610ede1dec3ca8d1b182e4bdc9158b511d822e1a091c033184a048c4318f7e824700cc0fc8c25109e2db4611884b181e048c599864f07f21dec0728bf90cea10e466e812303f2212c0198c0f18463094599864f07f21dec0728bf90cea21941248b9e88731e4c5e4879516a2011c3bd8c170ede21945cf8acf161a2a24420883f07420f441df8861176a2e1c92c92f5183a0744125896712d2259467589e71e820a2c23d86ec87f307e40198c25184621940918b330c9e2e7c1fc8ef70a650fe60fc80331846048c1fc8bc91666213c5b683a107a20f545a88047176a074432786db184a21945cf922304923e7c3058a37120604d21fcc1f90066048c599864f184a213c5b68c2310ca2e7c1fc84390a67092433a89da88730f4489a43f9806607e4611884f16da30940918b330c9e212c60780e517f219d45998865173e09241e88ec4849348845da90ab1f3d048e36d803303f230944278b6d184621945cf884b181e048c4468897176a3e7c51b8965138e23943bd87930f2a305c5e492f7252207545f5412383f2213c0198b6d1272308a019c03303f2212c0918bff23a610e460888931ef2224c6a98c0b170221945cc886317e6394c6af8baf270a25946e2412383f2212c8e98439182221945cc8893107a322460588611ca646cc6a193231ef24aac500906112ce4e12019c033241a309c00780e50f1a048c446889f1142302428f8d2b241a309c4728570828b29145f74123a41a309c00780e50f1a3da45358c8718f60512019c033024607e20b1c0690d3d048e4278d6516dd02b6172833a80671f7c0fc883d10c2218c432893d1aca2d4c60f8bfb1742048c3b787790f1e30645e587f309822fb476f8033085a21fc0568d3d02c609248a68019015d092642090951a4a2e241d0910a815f453400d80af24de43720b1c76f107a0f3c1b98375046608ac3a080cf124a01f42ca84cd0a061d4c5008a39111610ec2288e17171102b6216869518d208cc904874b06e60f3c177403383f2218460f8c190fe6218c5fd883d179613045f6886517422edc22181630db60fe485b888b0d4a00cc7ac86371712140c97240338d7e1af4352844303f21fcc41e8bcb09822fb45698a8d16222cd40f883b5008e00cc8c98daf1f6602b42818535120214cc31f40339406281435b858100660af41248323060d1606502893b1406241c02383b50a06142431f80e9026204cc05d847f00720a2a056c6bf0d4a1fcc420883f232636bc7d985030a6a18fc0ac80bb01d202b21fcc44303f230643f9883d179613045f68ad3151a2c4451b8a35120625946ef897113164b8c6d08daf047e140c284850d1b462cd40f883b5008e0fe435286bf0c7e00e4299c0e91b110fe61da80470396464c420883d0a6600e42c0815908160aec1fc4533907e07140ab81350c16198a0b1c1f9176e218460f87f310c62fec41e84c117da21945d08d3d2532301c29981629dbf07e46b28861183e1fcc4318bfb107a13045f68865174224f45a9888d1132226c69e8c070a662edc0b1cf9f1c3e19347ed8a3b047e368c4f388cd1669048e0fc88651aca2e844318bfb10c2307c49e8b5315a62a3458887df108220fc41e8747041a058c4468899113634f46038533176e3e7c2218a3512e2262c3308ff11af63e442b3856b0ad2055c1fd840b1e2e233c09188e682c7)) (q (ReplayFast.packedGroup 6 0x17f444989910bf60ecc57e878114ee1e645338d651386211c421883f0ede29bc57a8ab517a22e9c2ff8865172218f42218d7910c2256c4aa8bd9260631445008cb914561f247d98f1723f92bf64498cae94ef2fd42f98bd694cf2efc2f98bba93872fcc2f98bd48bfb2d1c2f98b428bf72c942f98b288adf224c2b78caf112615bc4c8892f0f321e042fd8d1b0dae28bc08881130bfa1d663488fd71a9e44047fd45fd8ade17ec4498d65125e1e6c3c087991322346c36b886510b228bc31486370d4a218408980e90742211c42188630ede1b542fe85a70eb213ec25b89c3269e4c5453b8baf14ce2bbc6418b3f174a2ec45d68219008e194c7938901038d29de4238843111e110c5a48bff1802300c10c87f32515270e4238843107e00ec9388b591732436c9444759810e01b43f2928e8c5326b47f380870b9616f403687e5250517f62fd892f0f021e64449856f1322346c36b84cf10b20e84432879b0ede3594430883f0bfa4d3c31492cd164118a63ac888f175e2cfc5d2862917611d665a48bc117fe3004314c219008e0ca22fec83f00762c7c6ce8ca48bf7224c2b78d1b112615bc4c88865108e210c431892f0f321e043cd876f1aca21641d086290bf217ec2fe8bf3177e2d1c53b8b6316522bf45d58bf50c96086402387591e4e2fc44808933133e07440999199035203cc01c4629908e210c5d48be5177a2d145f38b93164e2d843ac8219148e2f8c793895b0ca607444808c511a8e379c8f2456f90ca210c431892f0f321e6c02787810ede35944e1856f152a2fa455085f9059e2fcc5df8b4716c62df45fa8629074a3faa54ac92f1aca224c49c8859059e1a9431c86370272187430f86991fcd15be449892f0f321e046b2876f0f36210c43289c310c62a545f48a5510c2148c42c83a11032140c1b6856f16fe2dd45c18fff170915be29188470ade302c5fa8bc517622d345cd8c01165e30543558c53111e194c0e88a37147228ec63d811f090a25941f989e70646103422b8e4b9a5e022c7b1456f8a46211c4219083168215bc725436d925e1e646b2869106da3f5a841c523108e210c2808c4d2846417e59f8b4f1fff223c9bc450192ce25945008a37221214045a38c53167d206631b863b103206fc72ac97b0c3d2fa65d48b7b168a2f9c5c98e5512ce28044618861260d270e431892f0f321e043cd88931e22270c54a8b731abe2d825b9c8931e2224bc3cc87811aca389452a4a95908e210c2fc8bbf168e2ca45be8af317e9270e4498f1110c2218c49787990f0235941aa8a5513862dec2fc8b7c9387211c431892f0f321e043cd876f152a2dcc5de8b4517ce2fa45938219074a011c12589c303392dce2fc8bbf168e2ca43028bf4897324bc3c0834316e6213416787990f361dbc6b2889310c221946e88cff12c627f478890990686277c22883a7209212e2785c86119ff37444c64b739aca2d9c9648b81152b3594497878118161e6c5a583a504962a541c2845110ca2e6254acd65125e1dbc3c08c0b0f362d2c4b38a01033a3c2a167c92f0f021e6c3b78d65059e2d9c5a58b81175e302c47ecdeb1e150b3e4498d65125e1dbc3cd87810f320b3c67f886316e62a0c5b48ac717ea2e0c5d88b4d109a0864223886517364f944ad895518a232e482593f502ae05643ee88b9888e18948318a9510b222e41f088fd22c9391e32684f896e724bc3cd8e471ffe2dcc59f8b7504960e947a6886517192dce7238fff0e2224bc3b7879b0f021e6467f90d921062cec4328e4116e6417c2048ddb0eb22de2841c92f0f3643641678343125e1e6c3b78447152a31340748865167a21845a7900d146e377c93c863a9fff24bc3cd8b3916ae2d6c72a85809c8f1c4449787810f361dbc4b38a011c8e422c9404e47925e1dbc3cd87810f3233fc723853d909a259c5008ceb12c627c43888b3f16ea092c8848219074a14f41444e4792c6356c497876f0f361e043cc8cff1c8e2cec523886516e5391e4b28a37125e1e6c3b78f25088e222c3f98e469e4b21344b38a0119d6258c4f887110496442410c91990a7b14f47b64cff96ba2d045d28b77178a37ac79242cf90c624bc3cc87810f3635944328e41059e2f0c5ae8bbd177e2f140d7884d0bf21c4481042cf90ca24bc3c0879b1aca0b3c5a58b9917ca2e045d78c0b105b143c34692e4859f219449787810f360b3c5c98b6117522dec5a28cff17cd0b3e4328e41125e1e04431879b1aca0b3c5b48bf527ca21342fc86e192aa247c346c8611ba10b3e432892f10c61e6c1678b7516ae2cec5b98b7d0bf2010a167cd65125e1e6c3c08863105a2194370850f0e2239048848b47167a2cfc59c85f9087a4dc4204884d0d1a247c424864712aa25ac5a482cf1ffd1b864fe8d5b210617e45b186e11729420e5008a390e223904430891d0a46213487d888a905b21944164b078c861c44895482d90c6178c49787810f321e6c6b2907120e6420432190831aca24bc3cd878110c6178c29180330b5a28dc445897321021e6483990711c82224c26e882d10b20e848498b07094d424e49787812117218487d4b078c861a345418b07158e2fd45d88b4d27ca4fd4204895502ae05641fd8ddb12a212ec17f850b1869420e5a58b9917022ebc96e8c0b1ba63952840cbe517262d845d48b4500862f9a839cbc316ba) (ReplayFast.packedGroup 6 0xcc5dd8b43164a2d7c94b816d076611ca29ec2790e2239042b78863125e1e643c08d6514aa14f45bb8b7d16f62d5c58e850f0c96213435c8e368a7b24bc3c087991aca295413c87111c8215bc3cd853d16822d1459c8b190a1e192c07a884d1df514f649787810f32359452a82790e2239042b7824b0a7a2ef45ae8b2301ea21341d29021071114f649787990f02359452a82790e22390429e8b1b15e62d8229ec92f0f021e646b28a5504f21c44720856f10c61dbc426821909720e9429e8b290d722c9a29ec24b08e7011c62f4279805e24bc3cc87810f3635945b38b4b1786302c5ea8b81165a29543028be4805f15bc49787990f021e6c3b78d650c0600cc01784730a7a21944308e411ba233fc491896313fa339484c854704f233741d0858123664aaa2c0c603006641bc2288c4d16822ce458c84dd0bb5151e90d802e8a7b00bc253c8931abd11ce57e802e84f3302c13c8bc485871a5454742458662478a0fcce5b0025067e21e8ebe805f24bc3cd8799005e2d045d281f916460ed43c08bc51aca2f0c3888603006615bc4498865171e49cc8398d1b033e2dda0fcc92f0f3200bc3c08d650f3615bc4498865127241ca017c02f03f218f44318865125e1e043cd86030f3235944498b290ca2346c71041f9805e224c68d82c30c4a14f4301802f048a21941aa80330ade24bc3c0879b0ede359444985230d1a07e436d84df10c221641d08473165e2c640cf8b1e88e7148c26e8603006619442398bb1169a2e6c60a804706963afc4c69317123a091c4b1899f0cfa19ec1f98457153e151c2d58f6288e719442918603006611cc52b8adf167a2d3c1a58ebf2652247c63682510cfa19ec4f787cb043a31c2239c6510a46137430180330496011c62d8329171a2bac5558a631b3a2e7484c82170b5a365c2fe8a0283f3180c29e88931d3a00bc12284dd10ca00cc49787810f361dbc0fc8b3f16ea2ec45c68c5b164107e6017886510c6180c29e88931d3a24bc3cc879b1aca2b2443081f8858714f4301802f048a2194019856f10c624bc3cc87810ede35941618581094e1a34497879b159221943c0856f0f321dbc26f886113be408c59e8b9b08e62e4a29ec63d005d129e77586030b9e129c29e463d912624e22c0c60300662dd45d88ba9171a0d2c38886b90c86479a29ecc0117c61c44287871d1351129e30180330cea372444789b71976254467b92da848b2194019856f125e1e043cd8d65048a0b0e4498d1a848b302c5cc8b81270a0d2c7858962805f180c019856f125e1e643c0879b1aca224c2538991048a2d9c5a58baf253a2cb41d78865005e0d14370853c848b224c25389910ade218c49787810f3609e41228b4716c64cdc594427996d22d3499b8b2e848b24bc2b7879b0c06224c253899109ba00cc388824516722c6432880c30c2626dc48f8865201d09162b786031126129c13c899100660b0c2c08b1b0ca2091436d86750d5637241c188cc848b24bc3b7856f076a091410b821114b62a8c57187110c4a180c019886516b2110c430909316d616b46cb85fd140628ec49186850ea6222c1a986bf0a6917f61da8651008e1374301803319ca241c35b8613039640148af45ad876a19440238603006627bc4fb8cbb18e63394483888b0d0a072c35e86bf0d890916328804714b62a8c38884dd0c0600cc7b68329199e27bc4fb82450cf619d435b886500ce40145ac8ac11361160699b804310ca2c7a13cc4a70ade218c497879b1aca224c13c8bf3168e2d8c99b8991165109e6432892f0f02129c2b787990f361dbc6b2889321021ae44c8929f0c86180c6c189c51ab609e45b38b99165a2ebc29ec345076218f213cc6431b06272450089a3138a27c42878603006613743888b071942151c6388279201d129e2b78863125e1e043cd876f1aca0b3c2fd84a710ca1ae484044a79aca24bc3b7879b0f02218c2fd82cf0c0600cc2b788930a7a2a0c5b48c0b158e2e0c5d88b4d23b20d0c26e886504321afc25385ad27ca10244b98955246a0ff43ee871502b222e229ec92f0f361dbc6b28581175e2abc5778b3f16ea2d6c26e824b074a14f47a6802a8b033594497876f0f361e0443185fb059e16045b38b4b11fa2e022c0c92f0f0215bc3cd8d6509ba160459d8b5710ca010c25345818e2224bc30180330ade1e6c9b885fd1672111c1258ebf0b0117f6497879b26e21c4426e87810c0600cc2b787990ede35941a185fd14ae2b7c35e84471092248c4b5897910ca0e14253840918ae218437985090ad6244a2fec34326e2092c55a45fb97e62d1c5be8bf517562d8c1a1824b17a115be431892f0f321e043cd876f1aca224c423856f0bfa270c5338a77145629bc2f98b7d049617ec90d89391756414c5e8c3a9156b3c946d445fb94de17cc515892f0f32218c2b78a670f021e6c6b288930bf621943288e2094df28ac497878110c615bc53b8d6513861e6c3b78a6f174e2ad4106929715eb0f44216837294df2de42fe884710863e1c4b38a0114dd2ad62b7892f0f361e044318a77145605b45bc879914ce17f4421876f11263c442fd83ad008e0a244988c7314df3e544614a2b90c615bc4498a2b1a36414a515c8630ade224c4c885fb125e1e645338d6513861e6c2fe884710861dbc1d98219145631c465e88c6945724bc3cd88630ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33942398b9f0b5b219461245158ea22f6c6d88bf90be619d48ee8c0f00661b6c6ea89b719ca061c60b8711123e11cc1a18b9f170e448c6198f5908c23e4a25cc51509723bdc61244b997b62ccc32783550db616b44358c2517f2047c82184b88a2b1b6c1aa83df07b60f245999221176a2e1c28a862917b616b44358e8917f1145636d91ab0a2a2faa314c0e10c511b1606e904c8c7b4ec46d845fd9d2217f46d7462990aa216c1ed88a88bfb1a9497e45fb821229222e7c5cf07be423c07245db9f1e322a2e7cdb1005a21ac07285cf1b621e244318c8726ad173e68280e48b5b488c8e245ab896a12b40d98a6c8b032e1c4cd8b6c8adf18e481a81468a8f0f54616437183260bac1b884368a2b03d44cd4501805e2ed45b68b511bd6307226fc895184912ee0178c051db22e1a25cc6750d561452167cb3717be0b3c5e644a78636004a0e5c1cb0cfa3124480449388f22c849f68b1a88f311e41d983b1167d11e65ad83b516710b3e5b88b55266e304a0bec5310b7a02146c5416d966e30240be8bde823f2184070802f17b600bc070811f01ca05b42f98bf882db1e5483580e1005e047c0728d8102da0b3c5b68b3322fa2fe2167c02f0f2a2994602416d805e1e545328c0501c200bc08f80e517f21e54835802f16663dac017811f1b022db467280e1006605b47458d0685232fe4599801716d909e63ca906b27060f5472e42778d563a420b6c88d005e17cc33a86ab21a62ed208fc8651ed605b4649904f10c2047a0b6c02f01c21e54532906b0a5214ac633820d046205b42968e1b009a32b41d083c917b63904019827904ee4be414888c716d90a4658e8b1b26c22c7a13cc02f0f2a29949114277805e2e7c3f88d5b1306255465d8c3d111105b629480e10f2a14ac63382911d85047e017882f0c6d02262b4912c805f224c08f8caf023e224c68d856f125e1e643c0879b1aca00bc4329072805f224c08f8089132200bc49787990f021e6c6b2886502da2f5c5978bb117363ff45b48d5b0dae260c5178f970222044c3ac8c0082db2194449811f01122644017856f10c624bc3cc87810f361dbc6b2907110b21b5c1d084cf145e03a4088811310c218a431b875904f21a9413b82cf1ba205b2167cbab16c6010c5ca4279981a2d9c5cc8b2d175e2ffc2048443111e4d520b6c27702da09e458f8653172d09e6167865304f109de59c8b3d167e2d24426888f007505b60b6849304322c6c5ad934f16d62d9470f827718f50db665e91e482db05b45ac8d9d262a11e48f2416d90b20e84167804702da09e65b28043175905b60b6884d16b64d3c95b81d1146e240c099416d8e7200ec4f7888f281d0226432811f0ade218c49787810f361dbc6b2889302da02245c68b99167a2e545cd8b930e22264458f82790926011c325850f14c62aac57586b90e3a41948228b9d0fe224c44ce87d31b7e1e942a440898ade218c49787810f36359413c808917e62d1c5fa8bab00862d8a044c16d04f2224c08f899106fa15bc49787810f361dbc6b2908106da2a0c6058ac7169a2cbc5d88ffd16d2011c10c83b312b6257c4268409068a33ac4248089233236fc38b84bb064624aa239c84d068a248a1b6cd65125e1e6c3c0856f02da09e4840850f1126047c4c8837d0ede1ae443088591ba20b3c32590650e3a46cc87d871b00862eca167cb2d1632320c0218b1a84f3224c68d811e835f143c8158d8282db047c2b7892f0f321e043cd8d651126346c839411f8ade24bc3cc879b009e1e046b2811f04f20db443281af154241cc13c836d125e1e6c6b281af10ca05b43c082cf16962e645c08baf105a2f92167c27906da24bc3cd8d650f32013c08f81af15420b3c3c0886502da218c3b7871117d21ae42fd44658d722d1a1b6c27902da047c017892f0f321e6c3b78d6511262f545dd8b4316f22e9c49c8b5f1e4a2b0a13cc11f11263c420b6c11f11263c44017892f0f022f5c0b681af952a047a0b6c02f125e1e045eb811f10c61e643cd804f1aca2a8480082ce823f15bc431892f0f321e0413c886502da2f145c18b2f1736129c1a58bb1023e2f9c800864b1c25047e0b6892f0f02224c13c802f17ae218460a84a717622e0c4328b9b0696218c5fa879b169a2cbc1d68799178a3594605856f10b20db460086ab0ca6314c44781d1146e28d451c8a3b023e25944c583f313ce10fc22b8f911c9505b613c88650ade218c49787990f021e6c3b78d6502da21846e884a70a4606bc5ba8b7709be2c745c28b7f124e1fcc447906526f22fa42818818835f09e4253892f0f02218443287990f361dbc23281af168248dc5e3446584f221942538523125e1e046b288611ba215bc43187990f361dbc23984b910824f9c5f48ac90a1e119458c92e5163d12e66e884b9049637444ef83ad0a02143c5c9853d88a23afa280cdd1221227f45018cff129239c44ee44b9968e2d1458c8b3d0a1e192c35c8a7c88e724bc3c08d65112609e40b688611ba2219443187990f361dbc5b988591032148c1d0836d0a0614049a6905f049644247738a01171a2e5451c8c5282db2194017856f125e1e6c6b2803317aa2d0c5bc8b25172205b438883ad21523afa13cc865005e15bc431892f0f321e046b2827916d22e0c5eb8a55200212e213cce4104f200bc2b7892f0f321e6c3b787110a7a) (q (ReplayFast.packedGroup 6 0x2db404b8b87008a04ec2c0888d184a41443b78c1716a237ac7974581976a2e1c2238b6d07460d0c60b858117d617e435c8f130b5a28d45a88795181e1c44426898c8b0328bc07485810d4a1aac6128637180a34ec2de88952011139606d919a8273309490d8c2526de2fe42548b6d012e2e1c2728b51074a0d0c09d813910b216ee4468895180a1aac2d64139984a13945a88097170e01145e4813b182e1c0c4b189671ab628042dd883d2212140c79f8beb0c3e04e431d470390ca4bda2ddcc2509522db404b8b8709ca2d441d283430c3e02dc1b192ef0359139682884a916da4774607884d0276305c3888097170e0d0c61280e126de2fac5fc888d112e484485144a981ba187c0228097016212a42724547a24a01ba272c0dd07ae2c2c8178547045a01f4275819700dd12a600c801b27d22c2480e82310b3e2b9a058c0dd07ae013c8928c2b01622a8427b902f241e0dda058c7031271025e05884e517d62aec4c884a91eb20f2c42d8045105e40d44548ded012e013a272c3cb0eb2011409d80b10796216c3b7899109ca3b6461244e58c4a2f2460288a92356191c9b78bf90bf2218481d40b1816230921c8c0dd072102c609d83cb10b616ec0588bf9182e01142728beb132222341be8bc9112e12ec5da9127138e28dc4328e088b7704ec02284e517d60f2c42d876f132222341be8bc9182e303c6128711112a12ec8d589db0c8e305c2fc8a451c3a06ba272c10b145d12a68bc8f5883ab0d0c38883a50ee600f20aac20504e1040e2f98bda808b20bc5da813b184a05545f5875116a201145b6893911ca21944468895173e07546028b8706960ea42d686a50d5616ec5fc4045984a12a444a8c05111a05545f5875116a22ed41d783550276218c5fc86ab0e2a0d0c5c3810b0796380c08184e507320e6c8e3885b181e10ec11f80450ede086468988848e2b30942548895180a04ec4318bf90d5622340aa8beb0ea22d445da83af182e16b408583cb1c0613941cc885b181e2f6c21d876f0e2208642618f048b5b305c5c39211252a142e4dc8c4c89cb042c1e58c330e2a139442d44a9984a1d441aa813b13222fdc2d6415582aa3092222c24b16da0d0c0198da90a16258a0aac155088a2db20aac625176a04ec60b8b1710ca24e46078b9f111a22543888c0523563e7c51a84a917b60394970815517f1142e7e98f2e888b0d543128445181e21342858991227220b2081c0190206425a285c625088a0d5409d850b10ba16b6432931e8a172e1c1a1813b182e18942228c0f0e22213444692112146276a222cbb50276305c3c98bf723ba380c532888d16a22e1c90891ab04964a14442413b82762fac22285ad0e2e309444a8c050c8e19045e48bdb1526246c1e58b870a16303c7d784f510f63cac66d491ba7b22db238bc5ad088a04ec5f583dd114630143238a93179116b6612813b0e2e46ac2d689b719761114446889710ca23f65da8f9f173d1c5e26f84448b5b111426f813b0b5a301438b91c317b600cc5b693d917920f5c2228d0b211e303c02784dd0c26309405b8897209a233621a83748e2f2db41eb93d902762fac0c3911b1a16013c5fc8c0f02aa2a822d6c4451a720d54222813b0b5a303c3bd871711fa23345f58bf917b600cc607877b180a22a433a8dc7099e21bc3a248fd80661114446886b23ba083a38bc77b176a0d5409d81871a160f2c5c383430e2e3014466ca6518491c5e68583a117d61c5c11f8a871b511c5e3bd910d193d16b61aa8445111a21340c385ac8e2b0e640a6814b25d6036c0f7450b827611146128895235630145da818716a20ebc10c884d111a2fac08e8acf15120d0c890850b082a218c5fc8c532146266c51b87150e2e03dc4ac88ad12360d92285c219109a2c3c4aa8cbb149511164c8813b17d62c345678a89170e20bc5da91211922303c42c83a107be0f5c5a88b6d109a08646128ef5179235044328b9f148e142c4ad895518a232ec3ee904b1c6a418c7a6844501ee189c45a82471116237c3fc8f2e8a172a245678b0d170e2ed45b6884d043230945f58a4712b6255462887dd12a2412c71a90631e9a111407b88b5048e237c7e4850a91733074431871320ae2fe2449c3430432247c9d5488986860864790413b8dc2165c5c38bc9027624e44728d050ef6013c607870300662f6c61284dd112e22545da8c050c9a13e44ed470387ae407463e87031be504ee09d882f87ba1d6209dc13b184a2db46858c0f109a061c42c882d911a20ba09dc3df0b2e2f244168c911a82165c1ef8b51184a0474444922311262fe47e8813b1aad224e5448acf16da2e1c1a18bb5224232446078219109a30943128865173e4bbc523895b12aa31443ee8cb92096418c71a83fd02ae0564705488996da32446078853909a20be432820e905b214c4168db117f120b64168bb48b5b16b4107482d8caa22345c38b6d07460d0c7438c25112a218460286ab18a6160451b80e912ca18e46d486d5047e020c40647a5803a14ac73247698f0e14a477a8c8b0ed222343f889ca8eb33374612459787963d6461985970e372adc38d4597986614b47ac81c125450e568b0845d0ed2165c1ca914e8e3745c431a8e748de707049df46e18f0e176a28ac67509ba1ddc6be44b997b6145459984b90f121e5460b80e5181e1c445fc917d0be6) (ReplayFast.packedGroup 6 0x27c4661825f0e7122e660e8bdb006648ac3bd8c0f0f0e1e2461288630ede1c4c5448b0d105a2fe45a88bc9131a31b4328804709ba267c3e587c911724c5c033867d1f9d2e7e5ed922b0ef61e1c3c48045278d17964168bf9180a17945f54b9d8cea3752405c82d17f230145f58b6d0bcb2e1c40585e497374e0406881469733374c6274b9781e605d25cacf31012e11746764b938c962b52362c3d7224a1b123d2c77b0f49025e216809706e5207e56488db20ee3fda1b6cd23176a299434888950ede216443283c90c3616fc5a884cf148e08641b6476b86ee08cc68b83748abb13d43c9855c8abf3264294855f0726207c3b54b919ea61d243a282051026386a5becce908662df25c7c0df086a40925becce904660de467482330d36336c30c874a96f701b43f48e2a8b43326408485a10c6d137e5fc882d22fa2db220dc4df008a2df431b863b0d9e2dec5bc897b08352dee5be86370d9e348c5bd8a2a971b122c6a690dc9457011430d861d22021c3c8c88a2a96fb21547f4885910aa01145be84c705de3f9c540806b2322166480c849d10fe30925bec61b16f71a446124b798c6e18ec3678b7392f6491427d861e96d7475c39b4b6980de445438285990c352d7e921892096bb0c6c91245d9936617625acc5f9214d010e5da8b510086305a5a7c1e100252d360178c12968f0d144574b459e8e327a5a1c24b033d2cf63c48d6a830b02fc0c24b398bf21aec079862c964b112c7544b1f8d9a43f2584c6cf1eb50c0e3ab83030ea52c1e1de902e95fb01ac2f3859f20312bbe1e583bf0dad2bae42d8d2b07961b5a573c8a5067227762f490f48d871e14132876a82d305a420245df90663ae440744af877e3eda248c9b918fd106e347861c869b011c4ee4311869a1242184c59b0bd50b86295852d1d550a1636190be8413116c22e8012836f458c4eb40b3914a10a425784ad03ce0cdc037401b8f06177c418401988360c241dc84591ada0e5c00c84050622082417082848033006c0db8018803702cc0db801a95c70cd487a4adf8ffa09f2564c6bf08962212563c1e9114a242a561c8951de92ade77a8529114608f40258ab587b6423a031cdc71986278c03144a591423242189c18727b202c20f7c3bf1526061c4c880dd072240c4027814b05d644946f9810700de12940f7889506252ac61df8397191e06f48814aaf877e09a41cb8c8f155706f408b4aa3a0c2186c50e90190b3228aa550c205046929f63c68c8692af0444517455d8ac215742de927d118918c67488a37138e377c31889571a691a9e099813501d202dc517861e8c5f1a9c6fc91268b0b192c28785f9133e27143178c9d01e616124efc647148a38744ef46df8792043a2f6cc610c921ac436f45bf94fa2e8a2dbc87f032616dc2f680850b7e49aa3f7c64313ee33946e346fb84ca0e7a253c61700963bd46e687870a5208f437d8636802b0ce42f4879d002a20ec3e987df0fce01443f78cd103ce173456584a709612a5602987df151e29e443f822f18d12a1e2258e728d6b1ad485a4049878e0122261c843108e130a541cba3174229f60178b9e94af036c66d874509ee13bc52b806e94ef1d1c50f823301be187434d868910d929be28184c494db13a49ff4a67869622d445888df232a30fa531c5291601296e7eb869101b6348466d8a2114af4fcc06841e383c6307a52ac03f02bf057c05a4a4987825102515c5ed0b7a1b3431b49df8e2206ba4eece190c21276e425908c8953165c2544893909a224a444c84d1111072e06081ca8cbb213c32e46c98c821b224e5c88f18f50e0632783808c17223c30549c98d6236f238ec7190e391456425851493531ddc79249a586fa3d32307c01d0c1d24be01792b892570d2c82449278e3232aa48dc84b1b9117d64478cf682df1a44a1d40d7956217d203ec0d700f9057e0af807c82d305a403e4111822201f2068c0d100f9033e067807c8137026c03e401b803605ba00cc01902dd045600c8114822f006408b485d8cea4db2349c0db0d263212417cf3b17dd20b60228b328a2f4e2428b8bd28eb302dc074814a8e2f30249c38bb88e2b1e4c886470381b6051a322cac916422cfc1d68b748b7708ac10545ad8d722dec2238ba88a172d243558b468a031f643e88c2489772e8c5c58bef16aa15c459b4097896a025c257444597b619145fc43a3a6763a0213ccab7152e01f20a7d34b01a60dd209dc22524a104e631286db2355025e1868dc2808b04ec04b80e517f22f6c01980451792309409c8b8709760f2c4c886750d563374446814f1992303c4328e66829f309409c8b87132222341e58cdd0276025c0728bf909761aac5ed8675008a2f243268ed90066305c02784a917d6143c86089a5138e02dc4f2903d029d04e6612813b012e03945fc8bdb006601145e48c1706fa11144468897112a2ed49088c050272193462984f917d628dc26e83a312ca303c5b682790e051116612809717b604ec0728bf90be6305c280885f07420f7c1eb83dd16a211145da45018ede309409d8c1710b2414449c83dd10c21402254c10b0796013c8c28e77238d0e8e1a18bf909721aac5a88885074a142a09cc6b9267a3c4a04bcc2513b604e42548b6d012e2e1c4178bb507460d0c09d906b10aa2d442dd8c248b031c647e98da4827320bc5da81390952))) (q (ReplayFast.packedGroup 6 0x395c2de8838806b2eb40168c0480472c34011803518852c3658a8b11005e2c3262dc3db19b9168629485a0989f1f7c54789949893178475d8704987f1a3c7fa4ae7867230fa00acae7002a1f945474c3f87b243e261bc5c90411014e3c88052985b0374585822d05a1305621691bc8d8b013c36280b1112e346a606cf591bda06d49c04c0b877e41fa4d5c8a113552ffe273861a97eb2234648459399ea0c86980823483a71f44190880110ce1f142c9910703a52fce5fe8ea717dd2fc68f88c5c97d30f3c7b443df80de4454698419787be0374817901d2236187c0cb8c74950b2f2c6088bdd283a31c439d876f26ed01760f48f690bc23ae441c8ebb00ba2a125f3cad3151a30da5ecc79121391bce9e686f297af3134125932c97a32f6c140882c978f1e1484e49ff9b46294470b485d89ce122c30f46a196fa037431045b590fe416406f8cda8b5b1ab442e44df8b6216d4330446386a2247a222cb09002507f610481fc86830bac0c9806e834f28dc51d89bb138e279c0d3408d91020234441431d8d0a1ffc22489fe8593418461283d1112e486c1b68097885a025c1b98ced0106370a160c4df180908f65998bb5170e4bcc5f5408d8b5a0232069cc2510ca034a0d3ce5f0c82133c37593390a81034e069889717ed057e5a88b33170e15c45f540d38066034c2df85ef177600ea0aac03b111a2afc5dd40d390c61e4c06981550e8d034e3c980d309d21d143c9815590de2152069c8650f2636ec430822b05923d0c21a8b1701a648a4160834114ca118c2918bbb088a012c3c9823d034e14940aa86a1063a004c7b9815e977b1e048014bbb977634223b5c0dd0ed52ea64468ba91e222eee0179222976702dc0da8146975322347888d08826707441da8132974f342c0078e2707c12bee0df897b15f52e7e7138e250dad2dce31b863b037e2dca4f6c5e713d91616287895b1ab62804181858496bf1dd47268f6c967b1fc470d4b39908e2bca556c4cf19e527b6347901892532234451803a91731a4443f8fd70c36064c2a99019027e1c3a021d11d10aa1e4c3c385bf17f2303c5b681030085214e4f68bee88bf118422f80128e93021c04186d88dcb3c1c330464f914632d2314cbf70c52432c454462997ee3b1445483db009615720a0c79309ea216c0a0861e897303cc0778c3686db225c1e8842d095a12d40d989e903d90c3e59e8d75061e4fba148c541138a330c6e3427b8ea22cda12cc749040a3d4a0d6c3dd10b50546074815101690196032882d184a218c5fc836d170e193c12c8beb01ea1ae42fc862d139a25ac5328c050bda2ed477b83a115fe06b212cc64f184a218c5fc882d00ca299460286ab04f62f6c33a825909722db450b8865049216fa12cd22b00ca1fc46458c2500ca48ac5328c0510c62fe413d8bdb0cea1aac3f8864f06da2e1c0d6882d16a20eb453280450696092450b829104b2009a13dcc2510c62fe4032922b14ca3014355864f06da2e1c60e87f90ff620b40228b0d15122b3c42a885b0c52223444b83a100960f845da929504f6219451b8a3b147a2f242df896513ce232c697834b155a115c7bf464f984a20b4022922b00ca2994602864f0ca619245ed8bc917d618a4025827a86db3094416886317f2019464d8bb514ca30141b68b6d035a11de98c85f486db019469542a5950e328c85e4259841a383a032c82d245609640328c25054a2ed444b8f1110c62fe43c38bc90ef6303c3c4876f183a2d44389804706da3014355865308ee32c42b28819170e2db4281884d11120d0c5af87ab131a274c51b88650cc2267c92986e50a9111de9158787179230943bd886317f2096403282a5176a1e245a8836d180a194c0238c0f183a1c4c3fc87fb159e225c788876f17d6214c1e28b9516da213410c83b310ca16fc47492c7126627144f7828d167211da429cbeb24561e1c5e48c250ef6218c5fc825900ca0a945da878916a20db460286530d562e1c2b881ac86db348c20d8865170e2fac2df86b90c9615c2152c25900ca30944318bf924561e1c5e4877b181e1e2460e8713105a2d441528895083621945f585bf0d72192c2b88b8706da346c5b642a5a4561e245a8882d076a1e1c5e4804708d609640328c2510c62fe460292230d56194c0e882a5252a28dc51d890313ce04d49f586ec893f279451b849e903f3a4c56a42a5905a48ac3c38bc9180a194c23592230f122d440238c2510c62fe43bd8c0f0ede0a944298b6c8223044431d42a583a20ed423588651a360efc2df8df10bea0dcc7a48a3684b33074612886317f217cc5ed85f9108e210c915878717921dec60787890ede1fec3fc8acf15122c344168b5117d6011c20d8c0504b22db410c83b31e4e24cc4b189e3146a0a24146849f176a32c45c3845704860a9224fc6ab0ca6223c192881f039a381a12ccc2510c62fe491587870ef617cc5ed85f917d6106c60286ab105a2f24329878916a22c3456785ff0c02210c41f8c0f0ede21942df8565176a09242fa86730cf219dc51b861b004227cc7474065983a2f6c45c8c25173e2db443285bf06a20d2c422922b0ef6303c3c38bc909ba00cc3c4874f10c61dbc3fd8a89161a20b45fc8b51170e194402383bf093e101c006842d0af62ed41da81cb04be24cc4c1899f1ee2019c4d889b500b624a412c806484bf) (q (ReplayFast.packedGroup 6 0x34e60198b7d0c35344e0328c22995b0e6c1cc823f1959341e52a8e4899ef2f5c67b4cff9f22022267bc70711b622b44438353146a25c42014ccf8cd219945548679103532f618088be996b2d4c97f8b88995332a41af41d583aa258a314c62901a532ce45a88be96c72d842fc8b62995b10ec5864c71915a1c1a5f3c77517cd2d365a68c0e843b1374638873305b6087263ec8bb0e0d13f68f884fc97cf143c12580f50c960eb4738902d139a2114836460597de2f3459b860516e12c3691f8a988b832c345f34585961a17042c244b98b822c3425c449f961a170424f4a678b822c345334089961a17040444c39961a30e20e3cb0d038d001e586800682bb1704586815c80232c342e080108d832c342e086c08a6b170458685348b67170458685b2803f2c342e0801e80131704586800898af1704586903e843b2c3410e4417961a105a624cb0d1b6d00de586803689c7170427147cd961a1f324edc5c113b52b062e08ac0811f17040474c41961a315a377c5c1161a1bba048c5c1012130d658685c123292f5e2e08b0d1e2d2be62e0905495a31704586907680572c342e0802a88332c3420c41a18b822c340d04aa98b822aa2542cb0d0b824112010c5c1161a0082531c5c1161a3cda4d7cb0d1f1925fe58685c1135d237e2e08b0d1eed236e58685c115f122f62e088bc8017170400548b18b8222c246bcb0d0b823d02469c5c1161a3ca245ac5c1116922b62e088ac919f17045868c34917f170458688de91772c342e088da800b1704586800490732c3445f4825961a235a02dcb0d00b5206e58688d290232c346204707961a233a2bfc5c10afd00e658680388dfb17045868d7a8cd7306c5f78bcd23e2308459b80f50cd51b2e172935c8c6b1fc444345c387ba052a2cecde115a115e63c6852f98f2287a27fc7750b5d13f65aa8b8b18362f34736877517ad0dae614901d1565084e6098bdf28020b1439c419998fa304209ec59d184e1674611888d1906089c634886103321674102822b0446083400e8863027a050c10984ff09fa208c1b544fd90ca21fc00683710bce16947eb84fc89ff15e42e188050ed90dae3b78143111a21840288eb5102220943b685030e1e07941968f9b006622345a9941d17962cd45428d551f11084e09e8c83044e31a40cc888d040a088c7d887670dfa4f4c02888150d9e076c38541438f06298a09ec1990b3a320c11382050456088c10681f3028617a409e414390c2374443188650db61e8c7d887c71d6a050c6d185c103e200cc9918dd1151a2fec5a98c1117422f7460c941d17962cd41b587350be6333c284804713de27dc33d8ac10d6e26c4033413d911a320c1138c6910c208ac6e8886310ca06642ce8223041a329438387050e1e00cc36680130286084c18d848d061a20e43e3813d0ede140c1b5cdd11822306460f8735117636ba109c205072e0e7c1b58635027a21fa0a1c03317f62f742f9814283331674641888d044e08ac111801d0d9632b46138c69033214bc10980870676206c382870f1d964a3409ec22b044600743f2887709fe04f240dc087067631a43d18c488a5f309c4308dd110c617a49918bfb17da2f7460c8c1f17961fcc2604213995a320c2ce8c2710c60074446822718d221842bc81990456088c109887f1f6200343d185a5247246440da86d88427223464182270b3a309c6348861045606646e88cad10c61b2c0198205044608343e380510426079496881db07ca045c009839f061a10ec18d88390ede2fec6088bed1832307c35c91f90e69084e446870e833332b4641859d184e218c446822718d221843658205003a084c1b7836b10fe01443f28577103614bc2f4878327a6076c38581bb0331206e92385e10e09084e6568c830b3a309c1138c69111a0814111881b010a021c92385e1100a0cec3858837042625fa40dccad190616746138863111a089c63488610d96088c00e85790a5e17a43c18fb127a601440ed870e8a5f0814115801d09fa3b94297876d1022206c43f85a5001931f660c8711028731f460c413d8ab2012c0a1813d06e932b62ce8c228d971674611888d0d96218c6418227222a1674102886503ee329455389cf0fca21fc1b58cad15570e6c5558396995b2edc5fd8bed17122e8459a8cab8bf23f6a4e7d115139e18723f6c7ed0c35329688a89d08d97309c2cec22b111a320c2ce8223044e1b2c612911d041a24e442c8d1b07420dbc5c582d10066306c5aa8c13179a2cdc5ef824b008e0b141944c9d97fa304c5e68b3717be17cc1628651199d1fb657e84fa8d9722346348861005e24e442c8a6506d61e8443f8e110d961fb22cecc83111a089c1158c89127230944308c6910b20dac43f8e110fda167480c4bf9905a2d445fc864b0bf2322e35c8570990b20b45f58f571809320e5dd929898fb2e845db8b53266a2e2263dc91f18eb495c5d04c6d8382435219ec0cf06e90ba625a82e90679319e36686cf0025317e0f48eda98bb4d7443f833719d12a5619c87851529310e19b8c6895af3b1c5099144924b3ce4751892495a71e1c55bcfa1156d1f1610387c4925b1b347ac45c18b822b4a215c3cd125a1e44118842b15152b3e791822f19d11706567802f15ad155e3be85291916155c2e08ab8975b09948ab83bb19652c563ce909c96232fe40178bfa8b7b) (ReplayFast.packedGroup 6 0x1a445fd82cd180e4a648d3817b10ca2e847cf8a35147628f44c589e711963e441b58c2b16690dae21f857c82f7022c344813900660584348841919d20544611869b00a21a2c2b18c1116a61ddc5e5815d001a1dbc3b98c19176e18646ca8375258a089c8d38c070ce621944388ba1107617442a6860b202e34920b0c6890066158c09c8151184630445a98777179605740068419176e022c5f68a8d107e0584431899510ca2fec6039299234e21845d085f5203a0dac60f8a35147228f459a82a513160fcc4658f91087e02220b0c0330fce27420aec6990fca13c495841518d1204e420c8bb7011630440b08407084600342198ba10af605440ae8c23166a1a24019869917da1dbc2b18841107e1f944318ca50bce2fec5e58aa70b4a1ae43b884eb1c2630645c482651e65057659a8bb708862fb45468841107e301c94c91a7156607446b382a5146e28d451d89c712e2279c31583fd0dda12f432d817b02b9054601980dd176e110c34c8bed108220fc0fb836b0c42301c94c91a709d6359c51b8a351616271c4b882230c5a05441fe41618d1204e420c8bb70116304401987430b462fb4344876f108220fc59a816117962a9c3b88c19175a2e247ee8e1282c300cc0b08995180e17b45c483bb249a33a44e8416180661f9c0288ce902c11d0e09c8c228b4703748f744198d1204e4045886317f600cc09c8419085a2fb435c85a316a6308c8da872b0d224b04652472b966a00cc4328ba1113610b45f6883f156615c45c490950772037c2d4c05110fe33a419b85aa8b4704e47c58033030710b40c14419885a30446118bcb11361ddc5a981838102168c34c887e81171a2409c8c110ede00cc61185a917961ddc3b88b531832022c431886117f6307c2b48567030610b4071833901024c9443f4183806633547ef8013033621945d0886317f63b5c59a8a8d176e2eb45c48183180e1a4461787ec83070eac221884103a2223c2fa8a37147a25944658489090a0be461c88ce81171a240198ed7166a2f2c54683550ede210444688991136301c69e8acd176e07445d68b8923820eac5258a37147628f44b289e71196115c1c286ed0116161c244848505ee060c4678c39083116a6344813918221cac3b7874316a61dcc2d48c188e8700cc3448c230ede16a460c87430d2217a475a889915c627423a1c0331dae2cd46118c071a7a1d0c4308c1f0fe61f6c69889d1001a1f9c43f47db806621945d08861183e218c5fd8c07151a20fc41e86730d3233a443a81a101022b8c4f08bb7253217447664743984600cc3a180df00a23b5c59a889b176e07444468a8d0fb6186c698886509ce00340378ba110c2218c03e82cd066a08b4178892f249a307c5fd81f3056a0e844c387f30ad615a42b3840d19ed1f6e0198ed7166a308c44d8bb703a222345468841107e19cc3458ce910fa2fec166822d24c62e248e083ab1e5a292c59e898b147628f4129866313ce232c2be817909091d0e019861d19d221f411683788b5330ec29487db193104e63b78033005e04e407088e51a82129c0afcb4d16a21dcc60b413990ca16fc3b78a65005e20fc42d8cc11a560f5c5f5882d180a04e4324815e894700cc7fc8ea300de037c29784ef0b5229e41158a551aca4f845098087284a0bf473588310676128c84f45a980663fe4751806f01be1d0c90b861c82cb4e549ae81650bd515f60e88ecd0dda15f42d4865310221bba6c7c63921c23fba6bdcbc10eea30025bac90312ca2e0c1c4853b963a2ddc5ba853b16750e2642083891b1e4e7a5c1c84123b20e1c5c14b3d98a626e46d4452f80662aec29746898ede309c3448c1b167a36745aa87751af536763b78c1b167a477466493a51a2f3094685c855113e02a259ed1fb18261dcc381cc2527322d52344cc270d121a8e8fd876f1a56216c1eb83d1184a32240544689984e1a248ee8267274a309453e80a880c32fbc07a83a7107e46b46e589cd138e25ac51b8061110208fc59e46899b3a2dc43b780331922342c4468c2514fa389c7fc917f18122ee40278b9109de36dc20294250ece08fc29f866d0d1201bc1348b8b07c22bdc27289651b8a2ff2344cbb914fa30245b880330c3a08d46f28689031606445e786a317160f844cd80e90e051a8e1c980b48cdb01a4a1382e5151510160198c91172213bc8bf8ff914fa342c40988071426200453c84051e66081413682350726187403480b50cda1a8a202c207006618741bf8405046a3dcc03486390da61a8a202c03327e601bc68b8689031610144364db7806632445c884ef22fe2f347fc8e2714fa22346858b5516e2369453c8031142636dc64f837f1b764fcc0378e4501b60f826ddc03324aa03441cf8ba69b6f1fc405b8c09006608143b1925501a218ec59b8717235a194c6a38e29110100c653c94250ece081411a925505ca509c73580310c713696648803318f2204c06d80d50ece09a45d34d9d801e30926bdcd7b1799365e420883d1d5a094c3aa4d8191de206a6bec7910b230eec83a44ff8b2246fa238cbcd17de39b427f84711f1135ee8868032971f00cc5be8b8e944300cc036806b144135b631d80e915fd35ae01986990c35357e0198b7d1abd359666a8a1321d6004a6afcb8f10fd355e3c78f22971f336c5c7803288330b5c20c4d5587fa353e1fd865b0df9)))) (q (q (ReplayFast.packedGroup 6 0x11c125835d20f506ee1f08031006606ec24c886110ca2df45c78d390c3a29dc3bd82c79b2228ba146c943117d06ee08a81bb0aca30920ddc033051a2164446803107c206ec28181150836140404588a910c2219443880651cf2186c51b84cf134220b45a88c051792194c7c4428d87a200cc08a841b07c200c40548033022a106c6028031022a0f84019841b07420f44911886100ca21942df85231cf2142c11f8a3712ca218c0dd828d0a5a14ac5c38aff01d218e435286d501062034249836f00fa082c16384fb0c3619cc4168bc90ca60922285c84113f62e1a146c03107c206ec28181150a02022c3d0885b10aa0e841e8888d051a218443292a48a0300cc0708499822a3092249c0330c3a21f430f43e1822a01120a3ca570c3904560188033011621040178115272e013c05891fb16aa29f43c68c0910b606b41d08b8b17722dc40a38c1b03231d0c6f58c76828f00cc01791fb0f1a06b453e9397020a33546db8e9f0c3a051c0c8856e822b00bc018882f022a0e263cd8d0a822b00bc41780310c8a04548fd81bb0a060a347db87810bc90a365aa8b8b0116210441e8c1b04961d5c502896b27a20e120ddc0330c762dcc57d8636822b00c4017882f0c8a00cc53e878d174e2eec1f085790a5e037c8cd84cf09de28bc462861d0bde03a408a8673242e169c04d820d03762cec5a48b3f0a162dd451b8a4a83771914420828d03762ddc5e08bbf174a1d0c5e2428d96422cac58e8b2f0e862ca20ddc6450116210402381bb16fe447c57441bb808e19140458b750ca6279435a81bb120a23fc67589a30fba0a247c48b83097a00e41c48a5e83771914420853b02663c6457440318d4e33240278a2b15e612645858f610f1a2eec695885b16aa124c6048bcd166e011c3298aef099e00c451780e9037604cc5dc41bb808e1e34045890511fe33ac4d18cbb1f12152c28185d10c6e1a9444087f1037614048f841bb906a1d1c18f820d051900c6019878d10b62bbc27784f71a5633246b28cd502260dfc7228ab90c7239d43b181bb016a36940184aef80661e3442a8d2b19922e4457744998066303478883cb09312c2e5158c2495e71a9c5158acf94fa3092515c033005e32c45678691112a2c245154acf99621a9c664872514ab00bc91188650b7e218c43080330c062a244168b1116a22ed460e8c051396159c0e883b5088611dc19287d900b6251a353c03301161a9c017886110c621940708cb1083616fc25183bf1a3621cc1b9820d151220b45888b51176a30746028bc91396011c32981d1076a0c8c6f4849e8d4f309401991fb1a3622346958781121a38949cc8c1b16aa013c60686a6946718e46478cef0c76070487146a780662cdc5e68c0917721c5c0238653076a1a9c045890511fe280465d85fd184221a443385bf0bea2ff2486c89f1a35239e03e8cfb220523164868a2e90fb167c7f38b7290f7187430d80b7255e28ba417c8a1006601ec41748518066210441e8b371772306c03d88a1179a2bcc5f7882f9c4a2e7c42a91fb09ee13bc91343e1a3f60f849cd476b905e306a2aac3d70ed5151e1eb885b09e215542a346898d122eba413c82d1792194c81d47f7907a49845f145ef8daa209a0a0c0e1005e17bc2ae81410095093e2b3856b011620f40ab8bd702a602243fb824e8fb71e5ca1e8cdb159d1f66420840d02a63df4242474384962cf2365c04704960eb40458841107a2ba414480f101da24cc4988c730fba44244618d970f72239c29a4689909a2d6a065cd810195182e03e861c858f01b443082c68bcb0f5c1e88d2b1a150e8e45483a28b47021c04193e0880b47ec6db840489472db44268b4c88332154070885b112e0f821f9c4f7151d0c3e15f8bd682c303ac59a408b81160c3c34481610fbe308a187c689011605841878c230ede00cc46287470e8a13dc1f98ce90d221b2a1f9c6890ede022c1878745006613dc3a3887f06821872187c68910ca1a244308161183e05845d0830f16de2a343448033108220fc431887318462fec44d8995176e301c69e8443081217d451a89711316353c903430f82c22a3404587250d121dbc019860306aa2e3c69c885110c6219427a84f717f621845d08bcb001a406c50f8c1f1abe2d4c0b98567111a1dd441c8c2318320aec44d8bb709460c942058a331711058604586890ede00cc0b08b8f10ca218453b416181161a243b7803302c20c3c5fb8eff10f62b3a187c689011605847b5803323ba03843b78a65005e0fcc5dd85e50b7e1d0c3ec806510c638547758a37147a25944659363061e33245f086470b450c3e01986890ede29942f285bf011605847b591dd17760fcc01787430fb2019470a8a3d11964d8c51b89c701c2218c775804d107e106430583c9061e305a3a1cc4500661a243b7808b02c221c43a38745045e089427b84ef00de035430e460b9b062faa2f2c8650d11168e5958be316fe03d469344198b7e2db492c85e487e73dac0bdc02f17690586344876f1bde1a243b7802f011605845b6817b17690dae2df8f97166505ee017886100ca124c0198a6510aa2eec432886f10e216fc3a3861d041a02dc70a8409195105863448151805e01120a0c1410ab9022e344808b249604e65a6802f109a2db2045c6890272022c5468033107e10645db815116a60584339868b19d2) (q (ReplayFast.packedGroup 6 0x22445a81c902ea03e40b041af80622a342b387070ad621042018157049e2f5c0448ad118320c1c1268785175a2e220cbc031011a11ac94c8c07151a00cc3018841107e20f45fd85690ad6159c35585f5146a28f44b8898b14123e4409c840b081230e402d894f128e0c9c17d82f7057a33dc3df872f11c104e60188a8d108220fc6aa409780622b6a046c0311b1200c42359299180e2a34420883f0ad215ac2b386ab0bea28d451e89711316232c7c8808d166a025c07c81390576102c1fd41398e0e22ec56882bd060e090467b40f9806211ac94c8c07006607240ab8489090e47f41d08407205e2dba04bc83f0d5617d451a898b1f2225c40188a8d00660c8c192808902ae47f43318b6f0ce64072046c83f0062301c35585f5146a262c7c88a3d119625c42b3856b08d64a6454688411396074421f832501121c1c0ab8175080603ac030c2bf115900c6019884100621c54030802f10c2218c43285bf012e04e430b808d17762c44602882d15122d4460e8bb50e5207442fa83b51396110c3ec8a37147a0c8c192808912ca2e5c0ba845717d603a45198b86811b00cc38a8097005e04e4046869114ca03e42a9861a81f322543488a1d2031025e01785650945018601891db00c102360199031127203741eb8df111920b42030c03300621c548fd885b07a20f5c6958d16806300c40198061011a0efc04b84af04ce03e43bd819710c2218c432806503de2abc54e80b710b232c444688951dd6220451b8c05105a2f245f58b51176a240c3238daa832f01840468115012d04fe0d88398822b12bc61240f980c234ac046409780c202346958061011a0efc018808b107e20f404b80f917de302460d86b1179a444c32389c7035e28dc11f90110876323207cc09700c2023407bc90d1849025e030808d077e336404680610066025c13186c4812f00c44318eeb10ca16fc017886100ca0184046808b107e03e401783bf182a225c1b682a117290236030808d012e03dc08a813f031300bc0198d23112a1a447eb88590c360f243d08a210e7e16da09fc0f7012e00bc430886510c60234030803101163bac5b68cb10b7e01945dd9277146e28f46ef88cb0fee0dac5da411581ee025c43285bf005e2184032886300c200c4045883f14ca326c77580f9977649dc51b8ddf104e1fda07bc06104ce018404b80f7005e128c392877b1936295207bc02f112a32442514097811a01840188b37179a47ec04b877b27ba2d5464f823f04b2133c07b87f11926140c8f98085279a022c2b18033107e2fbc3258f89133a25443158bf3235a21ac341818881ef47ec3bd93dd16aa2cdc0458b71159e2fbc32591ad01ee3d8461240f78766011c38b8bbb110228dc48189351a8e0d741444097a3f62f340468b3700c200c4045809701ee22347458b55006620fc41e8bef1836192c832847110a62ab48d640f7812e2f340468b370062022c2b18033107e20f45f78c1b0ed641945fe86a5235a3f943418f830ce1025e03085630fe247ec61291f10fa23c7c66487c4811b01847d281511e6a47ea030c061005e01140464061812e02340198061032e02c204bc08d0066025c07b806180c22e2a07bcc2d0161025e019802f0d2222547eb861b10b204fc8c88fe0811b00c40a282fd00620f8407b8421011a00bc4308865012e01942df8bc1177e114444a86b910b2222c1d08a3712ca24aa046c42101ee0f84018884100c204542499061093228dc04680f910d2148c894449981ea25944e38e2d174a2e4c5d5449385fa3022210c0f707c20bf4018886310ce21ac0308115181216fc83080f91cf228dc4b2892b0c7a191207cc065191247c207bc3e105fa00c45918b37012f2104017886110c6219403285bf08a2025c5298b2b16622ca444a8a650ad215ac35c885911160e8451b896515fe108462480f901ee2cbc3c48b190486091c659409790c6210441f864b012e384c35c8b10812f21942df8451005e21840328863006620fc04b84931fae02dc232889521121a22232c64b01ea33741d083db125625a448389490262372c023846489272d947759200812f21942df802f10c20194431808b0926418444b836d07a22bd450b82a1012d124e325883f107a2eac24986b920ca2ec2249c83f17561ae46828571167d0bf617e83e1971600bc5c342fd85fa0f8420cc02f17910f865e682fd85fa1ac436d8031011620fc32383e100c2045459b8e811b960f444e38a3718fe22042df88690cd63edc03243e18c8e1ac441f802f10c2219403285bf08a2222c51b89c706df372c41642fd806205165f7802f17d50456446883f022a418442a8bb9184a1e043cd93a8822b22346128c091776394c4478c9516aa1e044284061a3f604545fa8145166e47ec08a8bcd00622dc45f7864b159e01820a2d1fb006604543bd91dd0062327c12c84ef047e06b4648888d10b60e842b1884127a22fbc5dc89fb070a1fc44b28c93146e0bf48f98c6122524f34604886b228d04565e691fb006220fc6128a7d0f1a302408a81ad17764f440a28c1a822b47ec53e8031022a2d540ddc02d1d0104563028c1a8063045461281bb07c20454018803308320dbc3bd84a286df06ec28083e1022a00c401988410dae28bc46280e912f618747eb887110b20e847978a89105a2d445c38c051792305c5b686530d96) (ReplayFast.packedGroup 6 0x2cdc60d838116aa30943c68c871772342438b8d0b076a11c46958b7110ce21ac61085bf246610244c34471984a1e346438c0900ea2f34329838116aa306c3ba82a108e22bac6958a2f16e203a423b84211746241447f8869140232ec2fe8c2088e330943c68c8718122f3c150838116aa0ed403a8bcd008e194c5ef851f0be627d486989e516e2302c1df8f48870330943c69397005a44dc68541bb878a216a08cc651198a184a03acc25023211c45dc8bf7111a1e4c42d8c87181206ec70183bf166e2dc438a8bdf0932133c03a851f179e0e0203ac7930bb601d224cc715023211c43c98c870376380c38b885b227630245fb888d0aae2c0c2b080e523e2174428f8bcf0cfd06ee3c98c8708e22e2c9e88d0b221a2c5c5b883430ea22d54604811908e22ee43c9885b074200cc0aa8ba310d60a843a18769183504666128a7d023230940078b7109aa487c5ef84c917162fbc3c98725181246b49e081bb093241e459b84bb128a311a24cd1ad18122e2c5b8834317be00cc5f78a9117723a046848c6102aa12642bf41bb984a13249a081ba89ab45fc08c44c9823245fc76283bf16e20f2408c84391772380c59b8bef00662f7c069911d181246b46848d870076126628f886b1745124e5b88d870a3e1186435930b0b7d10e61e28a92823311c4230879308723b141e4811910a910e668491ad18122ee42308e03166e2fbc3c98d2b16e244340728bdf0872361a230cc1b171611843a88b1721963b145aa8c2516e22ee41d0824b223a0d0c6048b3d17fa01d4272847f98f2465a230c46108e31e4c64b807b274a18a2230cacf1d0110e63398eff0a3d09be102826e8843011c09943d196aa2dc491783b305110db6264874486d71f849a4435d80de10a40ca8374860f02f40628c70858f00c4781408d808e10fc163808c86030ce43c285bd0ec90bf642283470692479400584e085f71a6c02842f7878e49ec1cd42c791f622fa15cc781100220ca103c64d208d05a630d82c70c39046644f871501a5019e3c6917f001e29e4103806710da04640e982691d0e359471f8e448233003c53c8207046a0bac172811908c205a208cc78d0232359473542b384621e541ea82af05660c2c21c8a591b4e20aa150cb1117f9098e0178c1684ab06544664241917e0c0412a41e38aa209020e9c55b0e8d019e3bc81d2806300c403381e284b30eb4626424f91b6222a0b0c03300d613dc5bd8d4d0c4104b67c88fa3039903fe263881881f32a3c15c408b951e4692033c0310066308c07f80f9006200cc611812d01fe061460c8067176e022c2b18c272496219444d815d085a45dc0b08ba1010206bc43f8b531a7a33a40ba833717120ee42d5418589aa30ec64c8783100a3a7a0b0c7e710ea274207fc03100ce2edc611803301fe0584925842d030a06be75a8994830b00c40338bb702c2492c01980ff085a46d4611889b025a06140c181af0d3233a443a833726ba16ac1dc8819049b14fc3ae9218835f10b444d8033258221fc3f2805101be48243108607046d061601880ff1a7a019c5db8161249610b44328ba11846226c04580331832061443f87e500a2020406f8b53212a05d45c4418591361a64674887501020cdc3d1935c82c303fc4318b110ace15a401888651742308c0338bb711362a340458033107e1f7c12081af18322dbc3f98161151e313c43f8c071a7a19cc67482cd066e4d743c88b5302ea2e24126888b0876236c25684111f22054c1e184b113b22cd40e18184849b00c4546883f146e28d46ef898b049e198a0bad1e12019058601984f71ad504b60188c270062019c5db812d174205840ba8bcb17da308c0458033107e218c58882411832072455391cb03d2313c3488ff484831f7c44d8ff90ef22a3c6278c5c8393143c38e41af885a357a0bac03117da308c0198c272496218c44d8b11085a46d435c8aa702ea020434c81978fca21fa0bac031249600cc613842d236a2cd45f6883f16a61cac2b88691132a2e2496087e5213e473c11b8c1482c300c45f68067176e308c2b1803302c2309c9258863162205742168081236a1ae45a9872b194a1f9c4ca41618062308c0198551184d019e0188067143504b60188a1880cf110c03340ff8062309a07cc78f221902360e883b5026603fc09a406780622b6c04683e908d600c461187a700662fec436889901f205844b98971120624d44b289a1138e28d40cb8f9f11161fcc60c806703ee3f5c925877914ad019e0188c230f4e0fa4436817516a61fcc60c87fb0fe200cc348889917f6159c2b486db08d6022c41f8b35076a04b45f681af17962a9c02390bd1d4e2b4428189b1284a1db40338c11047e1cc414441afa00e1e0c2f4874922b504b60188b35183200cc348889908d6022c2b18fd711aa186c05b8bcb099e011c09680e90c7218ec367850322023f2c2a2412d876a2bfc096847f038a32f44d341978d221a9435c8bed1fae18e43848137036244020bac03100661fc43f98c190f0a29d43b38b89047e2bdc6ff8b6f075607dc59a416180622a3442083fd07f6054c0ab8139857a0aec04440f9806600c42038409132a3ad45b740978fca273a046c03118462a3441f8c07011a2d4c04b8bfb032e15ac2b386ab0bea28dc51a8a3d1bbe25c44c588cb1f2204e4205840910362dbc0d782bd057e))) (q (q (ReplayFast.packedGroup 6 0x2794543830500b102e6612802d04ce0b8202bcc25191230243c08075166e019c6098a9104ea012c1368b8b190212bc5dc871716e247ec23c922f1a962e8c02b885510b605542af8bcd0ca602e48258739099e136c30f8abb016e122c6a68d47013624046ad8010817301d459b8c25191230241368b8b00ae1e0442d8275009621542af8bcd0ca6011c2578067182632045dc89f713f2241c49d842107a203a411f86390de60e7a02bc26d1716309403a8b37191230243c08c8117721c5c6848bef235a1924093853700ae27bc4fb8cbb13ce0c1459280598de2161c0c040579522019c6098075166e30946448c0904ea012c3c0826d171632045dc8d090e2e12bc5b891fb08f248bc8d68bef0c92049c30182f5017232ec29b8d4b17462204592821500b2015c4bf8d58842b2c94440830503021bc44f28959042a0d8420a881b12fe264c3e68e7e8303150c0c040b993c225543788587042a0d841b285d1082a02e48138707099e2be439c42f58a6e19244228847054a0da439c8735099e163481382fd0ba237d417a436993de27dc65d891713ce0c143788587030322ec4a0412780ea2cdc6128c8918122fbc32491ad04da2e2c2578b7100ce304c3c08c811772352c5d1827508f21c5c6848a91179a0da407781550302211c1a3812713de32ec4a88917060a3eb425c412780ea2cdc0238c2504da2e2c2578b7100ce304c6448c090f0232045dc8d4b174609d4917847923f61c5c548904b0e7222d426d88691842202440d80bf024e00420c0c26d171630942578b7100ce304c03a8b37191230243c08c811772352c5d1815517de342438b91fb04ea11e491791ad179a0da40798a9103020e020aac06702a90606023864913ee27e448386b713ce24ec4af8d471eea161c0c08dbf042a204419188ce870301d459b8bef184a3224604826d17161e046408bb91a121c5c03384af23f609d423c8c13245e2dc46a58ba3235a2f341b480f30c922a4439c84cf10d2308440483811a8e02dc05f862112fe19cc4b743819202241447f8d5b19d632ec1b08dbf08da359a1b4c0470c92207c56e426d86fa09b4170cc250f0201d4685426d9c4e3092113c49115fd01d603a8123a0d602c63cd8c2480eb01d44c880b1032221ac091419180ce47ec446920b113e46da091c12300ea26441e58fa5032207567ac8c330216385c0d6c5c90736070468f41918542306c446876f00ce304c5f788530bf2476c5e687a1113e277c60440b18246306c0588075132222341e58067223603741c882a1153a089c1028da3191e40445f7885301d210ec2fc9129146e271c3198e6d1dc6151c88a8622824701d436e8fa4816347ac03ac0751f323c4203ac12300ea06448ed80b083232ee45aa8b8b1836092c0338c1316e2309457b879913522f320aac8692801048e36e807597162d540338c13035a216c42a8bb927a20e841eb888d16e248bc1a1807517de048c60d86e1179a1ddc7968d5b1e4e291c23d940082470d0c0ea8c4c80eb216c1eb8b8b00ce47ec42a81ad0742309444f815517462d545dc93d1111a2dc41a18c0915ba1d0c8518b3d1836500411f900280cf2b3c170819117de01d45e68c09235a3424323826d166e3a040338c1b1cda048c4348c2123e218c49b583c9146e2d543ba8fbe824701d40c88067183639b4170826d1d022cdc5f78bcd1812191c6848f35235a2ee42df92331f3e272451e80e911964fc42c883bf2696425a033c06705c209b438b8191166e2fbc03a8bcd1812191c68491ad177221ac2df92331f3e28ec51e89e711961bb49f88ac51849019e170826d0e2e06445f78075179a30243238d09235a0a84033862f0dda048c60d406785420b84136871703223a0459b8bef00ea2f3460486471e6a2ee433980670b220e8c1df934b158a2d5484b83b5008e03a440f4067854206445f782e1177230241368b3716e211dc5d185f906d23a0403a8bcd0c8e3cd442a8cc911522d540338c1b10d21dd40e48c2080cf34846648c9f00ce187413480d518f10da6170819104da3a0459b8d091e6a46b46048bb917de2f7c695849284db3cd47d382e11e6a2ee4223836904da41ac5aa436985c2342479a8c0903222fbc03a8bcd14d61554454921f001e291460d426d85c22ee41d4827506fa3cd4604819100ea2dc41a183691836324464f88a9172208fc3078b3d0b462ff45a2826d09ca2a2a1b4cb7106860b845dc83a904ea111c1be8c09032201d43a7874308e213f2170c19100ea0b8460d8f35184a3d8401688a1192a2e2c5aa885707ba1812170c4a51849048e4f289e1138e32ec753812314d1064661281911c4e30940c882e10f1a0da46858a4f1ac90dfe5dc846117bd0da6612878d190e34245dc82e1166e06440078b7118120a845e7836917be147c6a44369984a0644170878d19aa0e046858ab91aca14ac089837f00ce39d41cf8c7901aa341a170cc250322003c5b880750702013c3c68c871812165c42d8ba91aa6389c5c583a117720d0c17082a1179e314c59e899b146e08fc074895921fe284c409840514f208341b28bb30c710b862cb87a51c4e1e3466a800f009e321c2fd8ab927a60b845cd93de83230e045aa8c250f1a321c6048075179a306c3ba836911ca216c5788b7107420f2c5dc8b8b06860642238c86717f90da6612878d06d2) (ReplayFast.packedGroup 6 0x8fc1cb843b1d1a222a054c2670055024602b83e910d9015e0158bcd00222f7c01980671826039443585bf00ae2dc41a285cf16aa48bc3bb8867042627e44af80910b2e2cdc1d988c68123487c0774075822a00aa02bc02b00220454072402b80ae00ac03a818716a901d601580571716019c0088bdf058a2f340198c1304ea1ddc02780750686086404880a910d60a8405c8bb91c8e30240778c25113e1e04801823f018103be01994011fb2084a060c067182608641d28343002200cc6d4896312ce27c44c68ceb11ba500414387c7063e0ae205cc02b00ae0f744d58c24815301d413a802b00ae2e2c00880330b7e02a45dc83dd0b7e0d5449488588153019c60983a506862f340088bdf0812291c6ed895528021f746ff8c25047e2ef2048c067182608641d2834300222f7c01988430be6130c39c8bfd12c627e4435895f0b7e0d945238aff016e2ee407485c280eb2dc40158011012100ae02b8b8b00ce00445ef82c5179a00cc6098c1b01ca0a842f980750c9a30240548b5500562dc449c889f008900ae1258711074a14f401540a9979a00445ef80750c9a302402b838d008901d602b8b8b00ea2d5405480bf16e102a60088bdf01ca0a842f980671826306c5e68343142a147c1c68c2480eb00445ef80e5054217cc0338c1318361c4402b8b8b058a00cc13a824b00ea2dc48d783a50a7901d600880e50542019c5ef82c500660f5c49c885b0f42228444f8bb909f2302202bcb8b00ce00445ef82c5179a00cc6098b370ca2015c5dc93d1075601d460d80e50e221dc415085f301720d3c054804704960ca406081cb004219ec3068a25137a162499040c1a00a14244ce8c73221102a6033801117be0b145c58b37179a194403a80a90e062dc205fd399184902e6033801117be0b145e686510152039415085f31826306c3b88711075600cc5488059131a285448f80c112c619ec4f78da904b2094410e40a980222f7c061834300b101d6008807516e2024606b8c2480eb2e2c59b8057179a00445ef8067182615b45aa87891a2d015e5e68057184901660088bdf0066019c6098c1b01ca1c4415085f311a1015e0088bdf00ce304c0168e2516aa15b45b840118022015c612807500f61e64685401180ae0044612807500ce2f3402c81690172342c3cd8067179a016403a8057184a00440b480b901521a3c5bc850327a2306c609877117161c4459b8b55075a092c048834b174621a488491f1140a2c344b586a50a720e2a05cc8a1173e21f442a409180ae2e2c0088c1b049601d459b83ad179a01640b4806718261c445dc80a91b521a3c4b38b791402140c884405980ae2e2c0338c130022306c3888075166e2fbc02c8b5516722f9a02cc057184a01d4016838880af019c609801118361c446128075166e2a4402b8c09113e24346a1909b16e247ec9178bcd1a7e2d54023805917de39b43258b5f099e134c26d8cf30542214c2fc8a851c6e41944ce834706921ff42a488b10bb1016661280571812227c84d8b5500ce304c0088d431a7e2f346918bb9121a48bc8fd8b7100ea215460d8b370dae133c57e8f6d1fce27bc4fc8637197624ec4af86a51b7e291c5d18869184247c474884751115015e6128011183601d459b806718261b6c02b865323d21b7c5e68d0916aa012c3cc80910ee634ac8fd91b7245e21a461091f11d2228dc4f98ddf280a0a4c6b440578db6309402b91e91a11015e02b80111836019c60986db184a47a436f8b550ee601d402587170f32350c6958191012201644348c2117e23a6c93a40598db630948f486df00ea1c5c4fe8a0313e2279c757805881231b6c61291e90dbe1e646958d43032221ac5e7405780ae2fbc36d8c2523d21b7c5aa8bb900ea2cdc5e6804701221a945e786370c7203a409989051402140c0088c1b00ce304c5aa877310ce2fc2048c075166e309402b8bef23d22ee436d86df16aa0ed438b8011183602e474888850122308205cca371476240c4f38e9510f5024661291e90171015e36d80671826004460d8c2500ea2cdc54891e917721c5c36f8b550ee60c7402b809113c232ec9b58d67184202e64349232812301d459b8c2523d22ee436d86df16aa0ed40088c1b00ce304c3b987170d62189454886ed0de219cc2e88059179a39b40238a8511fe267409a8fab1f11016603a804b16aa004460d8c2500ce304c3cc90271a56133c8fd922f1ed9015e35889ef13ee32ec54289e7150e143c02c4011984a01d459b806718261e046448c0901722d5402580570eee2f3403d8a931dea342c3518bb91a121c5c1d083bf0abe2dc49178bef235a192400880b70c3a02443398f6513ed024603a80b90096019c6098b5500ae1ddc5e68c250f0201ec6858ef5166e322460486a31772342438b8a930742157c1df8b71245e46b46a58ba3002202dc30f84cf017e2fbc3248a9102aa1874339873b0dda27844f588691976232c6108a87110202643e4802395a21c1a008c77717de19240938bcd026a0a0c008858713ca27844ac89c719760d9444088470fe218ac2818ed480232fbc3248127025e03cc07781351a962e8c5488011146e28ec51e8959138e279c465836506be29747dc8847082a1124357809080232fbc548830503021bc44f28959138e21ac1af8a5d00222fcc20a85110045049e47f89031976)) (q (ReplayFast.packedGroup 6 0x40c3928863054220b45e483b100162994348886100ea1dbc3ca877b0c3642246908c1d0c3a2d4460b8189016e064c023871906c635342c2895717d5002e41683b1151210241a2844300662f6c5e880d70be6030c328895512ba332c65d8cb919ca47f41fd861302ae056432b820109a2222c458800b05fe1edc46787fd0e45040e05c80bf0b7e10241a2835508860044021802f094621840178c0f00ca218c60e82a10e26035c20d8beb01df17e435c90e681af2f6c5e885f3194d02fe43280108173004443280110086054444a802f0b7e05ec430886300ca0a8405c9061017e2994691876f10b239041d083db01ae2d9c5968bc314fe2e0420d8b4b08a200cc5ea929d1386011c07780c301ee140c07480ed023218e426884d90229035e44a885907b60e842df90611a463904532886305422184017877b01ae040c0198b8700ca11440778503183a305c5a8858117910456352888b146e015c4ac86c11a0103de1c38d93026103be31b863b0d4a03a4702888a81af05443488168817f004402185bf02f602e483088630542054405f80d716ce2cb45e18be517020e9c49580f50c96261206bc863054200bc0a8864f1c7a2fac35c849681830fcc30d40bf802232c40bd40b9a0c21c9443182a110c216fc0a8802f0172106c3488d231c82187405b8bc9017e2c6c5b18b6108ca2d5a05fc02f00ca218c4268beb0bf21ae40338713170a1194598406780ce439a05cc02f17b605440178b33005e2f2444a8d6310c60a842f9802f02a2348c8378b6d0ada2d42058c7bd0f7e15a42b58567057a0afc15d80a5123e26dc05488110cfa3a0a054c8df119e1afc87340a586a60fc4458888b0d7e233a04aca07123e1ef43df8351012315ac2b382bb18e101d644a8a650d2221fc39f861a80870044532879f005e2d44008801f19623474532879f0f26225442c8ac310c600bc6078c17176a2db443285bf008642143e388b8803f00bc00f88650b7e019e2288b86803f00bc5618a650f3e225442c83a1003e15944308c170ede30745a88b8716da067412583431c61007e5618a650f3e1dbc017886510c200662df8c17183a4bd45a89237170d0046612801f191200640488b37002201d43a8806680eb007c00c86a5187646b2008c01f00320044370921e80cf006404880751a1230245dc8c250022007c06b8b710e9e1e645ef803300ce304c0528bef00e62e8c43582a10a3e0252052c091166e01d46848bb9184a004400f80d716e20064019806720ce165ca00898f1715025629b864100b2069c5348305050a292c2dc8008812301d46848c0917723094008801f01ae2dc45ef837f0542147c5e78d4880eb309400f801911423bd200fc019184a447400880e518122f3c28f8bdf054217cc6128019012201d400f802d1772434c13d40758122006400880e50a3e30245ef82a10be6019c6098c1b0e2230943cc888d1a122afc42f8b37078a0a6c32e401f96aa02441aa801101ca30245e78bdf054217cc60d8033236e007c78d8d58803f019c60980910432306c3b9801101ca30245e7851f17be0a842f98033152201d44db89bd197631cc4c48c510d6622143318f6d034a135c00f4091803230943cc8b711a5638944728d0a80eb00646128799002205b41a18fa680b327144e38cc3146e371c30884d70b65015e51a898b146e26ec33e861102ee198a00cc019184900ae2f98dc7136e32ec4a8898915920c1456a8663014a00da00cc02b003201d4027805900ae2f340088bdf00ce304c06b8c1b1272228444f8c090a3e39dc5e78a2317dd006601580590796019c6098075009e48bc61280190216385c6198f5907364bac87140198032015c033801117be0b145e6803318262fbc42986430122147c51182911836140c3374091979a00445ef8643005601641e580570542019c1628033113e024442f8781231502462f980b880eb30949cb805980222f7c02b82a10be600ac03382c5179a00cc6098a91166e0134328807516e20b3c99b80c30c2626dc4de89c118e631444658267183601648c587110ee20d1c1a4820d04360d6c1ab8091047e32843aa8c250a121ffc01688b10a6a2ee44a781c508960c9c2404091879202c415740758056045405f8057179a004460d802b00ce304c3b883bf0e2234cc1068c9d01ee147a00cc01117be015c15085f30056019c1628bcd0066304c610940101222e8c0548b550eee01d460d8095166e0b3c32883bf0032097c2098d33146a107c8678237072e04f49bf409580222f7c033940100ae0a846098bcd01522d543bb8075183647c42608bef009e00ac0488ba30796042c5308ded212e052c254818d184a243404a4075815200445ef8057054217cc015806700ea0b3c060859717dd03065e6801117be190c01583cb00ce304c0548b550eee013c02b82a10be60b14019922f042602e64f789f712a2339456a87590c2502a6015826700560f24033940100ae0a845e6801117be304c60d91f10ee213045f780a902163d643528cac81532f340338c1318361dc48f880a916e200ac1e4801117be015c15085f3058a00cc59b804d0ca2030c3098c25136e26f43cd8c7318a22a64820918a815300ac1e48067280200445ef8057054217cc1628bcd0066304c0548c1b23e21dc42608bef02462cdc328825f13fa28d46b48a990a06) (ReplayFast.packedGroup 6 0xf7405f85bf176a20b45b68c2508ee0fc2022c50f0bf238da021cbd7011901060d089ee8033191c02a400f8716011400c800f00860f5403b838b01e6043c0204077871601dc1c4800f017e027c9388a37138e010c1ee8db105422f241af8beb2182305a079c01907aa010c026879526960aca04fc3dd07023ba202fc5f900be24840798a0b027101de0058bba8033006400840558c922c8a00cc0bf00aa0e24021800f005e4d4c00c405587ba218c1508d1b0d562234021800f005e02fc2df9277147a232c1e8404380aa14cc02140558716012c02180110426034a021c0430022003c1314043801e0e246e883dd001602fc2df83810542027c30186750be600cc008802f00ca010c1df91390606057c55e81f3190601dc808843b037a216c23382f30d5623f48738a37146a0d4c73789f3131601547f8866102ae12f42d88cb2813f010c30b809f1a3634ac446876f0f320e2403283bf0caa003c6e883dd001602fc35588fd146e377c3aa8753047e140c64790111d0a06f436a8637022e101204fc011005e2f6a021c61700860e2c5a84043817e148c32280bf0b7e0f841a58389001e31344b38a0100223744017806502be230a020c3dd01ca0a84355800b177602fc0198bdb11fa28dc4dd8b9c801f0104008802f001e1dec47284a710c6010c1ee82a10d564e2405f85bf17b619d41248b32811b333c33b866480871dec05f886110aa21bc53b400f8082004401783dd017e16fc0228bb5105a2a2425381d11792194c00780e107562d4402388630542218460e89cb0d560c8c24f8249120619cc6b8400f802200bc0228041094e2ed41ee800b017e16fc5ed800f04ce0f8402183f0801f00440178c0f008201142538bc917b6137401983dd176a003c0058d4107562d4443182a10cea2e745dd882d008e0f743298a89176a02fc2df89bd1382330c4d189091196278c54f81ab087e027c2e988cf011a10f40bd41398f7e04e43de4041828a003e008800b1776003c3bd8040801f1894007800b02a2468401783810bc60a8401983dd0d6202fc2df8bb517b6321433a83e1013e0efc55789e5137636e45ce80b70c2e2a72020c02f10b6002c5dd83dd017e16fc1d083bf07c2089c07a882c801f0e041c480bf001e07bc189400f87ba003c32483d2801f0a84312800f0082099c1df84af155e2a4c54e80b700fa12dc558823f105a303c6a083dd176a07441d58b5115122f240238135120a23fc67589a312a20a241458f751de2084419184b8808302fc1ee86b107c20a842df838b105a17e456c8bb4801f0a842fc83dd0d62003c02083e106de189405f85bf139a25ac11e4041801e01943bd933b111a104c0208cee8827223405f843b1d0a048c281910e880b2a74473909687e717cc1f8410f8016038408743f190c60a821eec011005e0f5e0058c0487a70044017882c87a3002c5dd83bf07164d4c00580bf0b7e2d445da83ab105a2f240e88653008e110c7b884071b4e08346f48a3711fa421c43387288797055c1ff43c98a1e048a1d5c82d076a2d421d2c98b06ae19821d1cef50f0e228455b40fd91da03f21c6c8f91f51017e2fc805f0c590e2e017801087132184008438190c600420afc011005e057a1bfc1b103d90da641f80310cc10d7e3238653164d048e0918f1285830b045ed435b868a055c49092fa86af15ac2b38c7081ab33a406a434f8f221d12194c33505e10b5e16b826886070e6c03b909684d32044857411f8142047a0ebc3bd001a03647b340cf84d22a740eb80ce85ff149400942fd869222d217ad41925a50a36146851a85c32b4461e42cf87720e5a162ccb707090ae62f48d8a81ab2ffc06a429b97fe182a149c815102e22943f28051151e1a5c0f384b10e160c6c0e085cd00250a0e4528eb301f1014e19c805284f72294099887f19a20142136c339079a12b212fcce10c1506de4ff810b036e275c8b085c50c7d096619c8f6884af0f4c3cb8ec88483004461340d58c36187427880d500dd087619c84ad08fa42740d98a1284370f845c442158e22328418182408427002c017855c840f13dc35042018f4e1c647cd94251831069698792e283231fc450990e70d4a1ae486a8bec83131f7c7ce877904663ec20c3c1f7253106060198bdd0be63f4a088c5290f0636d4617811082f717543718c39090905de41e80310f7905b63c784f50bd205ac2b0822f009505ae88a8efe82b7159c33d866082ab0f6475e40b38772179c2f08209016505362f48edb02674864634413186724ad2093c1e90d2230fc96082570c39048e6518ea6823f02741c3411980da05aa08ac1950e1d041e0ef81070299040e1b2895512ba247c67287270c29035e26e87771afd02e61a18c17008a2ccc6078b5104321c446538d00815326247f8409f905a27d45da40758eee081a033c09f02ee056a021c6030a2e180c0198011005e17cc5e48c85023e303c26e84f88017002c05c80bf0b7e110c0218011112a00bc544882d16da2f24430806510c63074150807500662f6c2f9865114ca1dbc42c8d1b07420f545c38b51008e072c0338b4d0ef6305c38c8b4280cf0d2c2f987131452019c75f87cb0f921af41238811015101d644a8863005e2f240a886911546216468d8beb07aa2fe45c3400b817e16fc05c846b0022010c0a888950db600bc1aa83450812))))) (q (q (q (ReplayFast.packedGroup 6 0xff43d982bd057e055c5eb8aa9119e134c282891488ff058c54184430f961f24389872500ca05a40728381068a11fc252897107f647f43d6865921cd12960b18a830946019223fc44308fe128e51a85f488ff0d144b8898b07f647f437e82bf0bfe2f5a1c1ca8306a20062194c98b065215ac3304329931626347f8835117ad0b2e1c189f484fb1dfc1d09441044108be38c87f504f905b63c8833527e620cc0b6822f065105b618a82ca82d705ac349847e82d705b40b587e31aad127e1e0833921de2d3c25943a984360ea40bd4499822e086c541832d0bf23afa100c0f30066045c2fc86b9021e019433a8e5f05224c5c4db8503197608043f8888a835b042c61981ad1eb1125e61986370d9a0b2220cc345267d0c5e6d1831713ad016635c8058800f00740034003868e000a10ec785043909363c1824c82c305841c041c5838a1062249c77d1249124632a86d889031954436447b8caa1b5223cc6550d3d11d632a857688e319542ba41718caa05c2150d24f054111b634582a088cb1b4c15044618d8e0a8221cc6870541108636882a0883f00742958d24836f2194120402b8d7200aa02cc5f900b1001e1de81b68007000c003421d879a0872126c06d0499106e4278cca83a700740e941cb8be6072a02bc5f300ad05860b0824088331aec5cb41c98bf2072202ec8a500b910563c18ad6882701ac4f641f9878607e2183c791282d056e2f9815a81af212c06b408b80da022a012c025060d10161de89fe8003000425c43e7911e2c921f2c89d1d8103363c580cc805300a462b43e38052138a1f0c3b9254d006e402801a802b227400a43dd900a149a1edc67512350f161e383c487af1a6469843d58d9e43521e9c4c718b10f46274900a878b042c68843bf8ce20a821d5c10b078e0e6a1d1c83510620cc40a04191a5a618ea005c00b03210e2e0058f5e830f002c0c341a580160692100c00b0401060600581808443002c1104389801632d21c0c00b24950dfe00591a686df002c63d435f801631d219fc00b0b810cb60058f9a8647002c625431380162a9a174c00b065907c600581f08593002c91d42c180165072159c00b28350a2e00591c08513002c90342678016477a131c00b24b9092600591ca847b002c7e0422780163f1a109c00b1e95083e0058acc83df002c55941bb801634f20d5c00b07c9066600583e682f7002c5a9416980162a320b1c00b176d057e00588aa82a3002c60f414580160f8a0a0c00b114d04fe0058bca822f002c5f6410f801630a2079c00b17b903960058b6e81c3002c59a40d38016304205fc00b0f4502e60058c22813f0ab41ec804c806f0c1401b407b9dde17e40538d291246252c331407780162f742f9800b033101960058c0680ab002c60c403d82a61c1a017c00b171250d45db402d801617e45f6402790c2090200fc9f314f500660058a8d1742307c0ac815306ad0046216800f96fa16d2005c00f021e002c008886305420e2c25f801f003214dc016838b001e00446638863243605445ed80270ef6326c1f080bf0b7e11444308065111628dc4dd82c0805b0e041c5800b001e00b44468caf005e02fc2df83e108a2202a016c01f001e2ad41c5802d017e2db4607884d041d00d62d5887e805f003c0088cb107c2007c05f85bf08a2006429b802d19ba0e847208e2701c23504430806510c60a8420d8b51180a3cbc355888b181e28d4389803d16d900b60078f811922007e1c08011005e007c5ed8011017e16fc03d83e108a200b401a86db005e202a016c00f00aa003c016803507c20a8435580190a6e1b5c51780e9002202fc2df8451001e00bc4308cdd00ca0e849ac888a806b007c01a800b17a6003c04f80771962302204fc00f2436302203bc0bf0b7e0f8422892bb16ca006429b800f16561b5c0b483a7145e1864074833f070e4e944b38a01002221849c9403580160a8403b83890032003c6008be318063c442fc850f1656192c38e80190a6e003c2358d7b006a2d2203bcf81001d007e0088861002200bc005860300660a842f980bf0b7e305c1608b6d183a4bb44db401981e6006400f80770716034a03bd3a5001d007e00c801f2272003c0dd809f0172045c03b80e50bc600cc00787990022486c0058eeb028204fc21784312282051421d815110c2374403290e682a302fc2df834516d9051600783c507320dfc6fb413f8016003c1e2814510c221fc1748e1103da117409f41458b564504036816282834684072800f078a0e6c074944901ca271466182c0822f003c89c82c90f32320205cc439001d007e00c801f00221e1c6f7800e803f027c007838b0022486c00f868d01ca178c05f85bf07c20d2c019898d138a266204fc38b001e01ec1d180e505420f84019801118b615945ed85f301722db203dc055001d006600c80f3022e0044007807b028a02fc2df886301c20504658815f0542027c1f086ab182e3cbc0ba8b50828b2b4c0074117801e01ec5f5410f8aca0042079c4190021006600c809f00162f0204fc00f00f60f5a03bc00f017e16fc44688971146378a00cc00f0032015665880108033003c00c802da436004200cc3e1001e02fc2df801900f60044431856508a21b6c312880a80330f8401680bf0b7e1ac45a0801916460e0482e82a0805b003c01683db20862f22007c38b001e) (q (ReplayFast.packedGroup 6 0x1c4c095415d8d023a0a030c0e902160182045c72504ce1c4c045812b82c6320c423806502d206ec1f88f9f0cea0ca451a408b87d20d7c1a280e5108e099c301806502d2226c216909f0772305443f821d03760fc43398195065211e44e2806d219e08dc1cd92bf01d2368c030c46f022d00b605c824102a21f1c079815d113621945418061011621fc6748337005a0d7c1a280e5236a0ee401a402d81720574079824111361f1c0a88061011621fc67483370ce6219454183f103761f2c3e4871300ca05a401680e5236a00d41d083b904361144095888b146e28d44b8898b14120da425789210f6612e2095c451066e226c3e387f1087e20cc4b1824d058900b605c824102ba226c3e3815100c2022c43f867301e6219454183f103761f2c3e4816902561044383802d0ff21eb42548ad111b627640ab8979080500b6426889b10fe33a419b869910ca2a0c1f881bb02a21c4c11c8785125e4d748738185005908e60b488651506104440d884d06aa226c43f8ce9066e19cc1f881bb02a21c4c13f823912ea25c45068a350f8615a4127427f87e20afc1f58aa921cd08e65418151047215a46318a0f141a252c51c866507da222a11cc16910361c1c54181510e4a236c201815902ae22ec179823903e62aa41ab8c6311821982095c84d11361f1c43f8ce9066e1a64339886515060fc40dd87cb0f921c4c032816902560a8c0bd8219061e0d844ad8955141a32e44c484af0ad21ecc13f430f874212b421d81f8854705a449781f882571fe43d684a91e1e09fa045c0f310ca2a0c1f881bb11361f2c3e4872500ca05a43e3840710f210b40728381068a022c3f887f90f5a09fc4bb894b025605ec58a830084ff10041fd815311b504ae10c87ab0f5a1fec3fc83450f961f2438984a90cf2204438388db119e0c9c0ab8973011a25641b388e304fe04aa045c34501e61f2c3e4871302d2022c2fc81f9022e114c2288455030a086c09f86e702f608643bb8367061e25cc4e982a281171f2c3e4816901150d9e4f989590e723eac1b3430f868a054c1fa8839011223c43e18a0b12b238cc1b383b3127d022e1a2871303f211cc490845308aa126a030c725048202e4079815d10ca2a0c1f881bb02a21f2c3e4871300ca05a43e3805507160fdc0458407085a2a3c0728381068a018410d81f90876114c22a830f08e6248424dc94b14163e4404487c307ea19a2187c7cb0f921c4c0b485ff0c020f5c09f8771061e27f456f8a99047e00e46b7817a861f262c504830f0cbe1964257430f931625c4151c4010f660afc04641f99116439c51a85ff12e20ff418783fa80c340342288a3521ce129c4b88f4f0c021c1c03083fa81170e2c02a8865150606ec44d872502a221fc34d8ce90d320cdc04580850106407c69b85df1fda1dbc2f591ed0f3a187c0bd8175043607e41f08d4d0471022e44d887f19d20cdc34d805510ca2a0c1f881bb0e261c9404580871d721dbc151849b03da00d42588d9f078210ec0728381017e0d1487e802d21cd126e8da8f59078603941c08117095a0d142fc92ca8547219454181bb043629c40ba84b1095a05ec1ec81ec8117226c43f8ce9066e1a6434d867300aa219454183f103761c4c392801301160a8c08b85f90936086c1af900d08a228d4873898b06d1126e104918c85470cdc31c8637054605ec3b9817504363d641048ef88547004c8778b1515c63f342a68ae71ca9022e19b889b26ba17ac05f8837091a33c418a82a301150fde12080b901e605741f8889b0f8e0fdc43f8ce9066e4a34565847a87ef1c9412080b901e605741f8838b00aa219454181bb1136054403281690f8e101c54783d7027e1dc425f847b010606fc80f81c109364274858821b201a114451b8a35094e0fda24dc05502a205ec05f81750bbe086c24d8398897f4a342ee85cd067202fc76f415d848205741f844bb81ca086c110834319bd12960a88055071616749b5415d848203cc0ae84a390ca2a0a23fc423160d0576032816302ba128a1e5c3fb080630e41e5415d82c6110c03281510f961f240b4815d087f262c4b886ab0ff21fec3d687ab095219e440888cf02ae19a4423840282bb057412088711412262c0b1844307d201943558c8302a21f2c3e4871302d2221c51e88cb087e1f0c25782bd057e19e4046882507de254c23f901d01c23dc40e883b526d110fe4c5897102c6110c03286ab02a21f2c38981690f6612e47c8843f0cb6100c1a9835106ad10fe01880650d56058c22189710972262c1f486630706439a0aecc8302c6054405c82410f961f24389806502d21f1c43281bb07e22a0c221815d10fe19cc67484a512e2262c50483690952221c51e88cb095e1ecc25c8f0d0cc63e4410d8157070602241fd840901ca4bc4583817b087e038225cc8470cbe100a257c7c30cc20afc2ff804289531fe43fd87ab0cca055c0a98c7c82bb058c4328a8307e206ec6418065080e21e423f800d02ba128a1e5c157119d057622187cb0f9205a44b884a70e0e0c9c0ae8886864f1eb41e58ad082bb28f44658a370f9605a43e48443094e20944a98a090e260fdc09f901d02ba03842b18f7103a21f0c1da8487057a0c9a253c98b12e23e440a993fc87ef28244c589710f961c4c253884706a60d441ab87c307ee19a2253c7c90f96206c408871307f6) (ReplayFast.packedGroup 6 0x262c4f383fb1a5e1ecc16982bf0085059630e8c331eb2042c69080d10a5a39d4636847a82bf0fc40dd81631506049407284090886320c032821b0442396459e8a35047e25c41fd82b50c3a348430d81471d420342095c13f00ca05a408b82491f5a34bc5eb412581ba2df430e40938482320c01680d3006e01940a887c7023a0594072886516fa003c541836702be024c02a877914ed024e069812b02c6110c0e88987216e103451d812513ce024a0b2c24109460544120816300ca320c01b8f97088610244c1898112e232ec1fd87ad0376221a092c16902ca0b7402d400f801e003427b81250c4105960b1844301a605a4095805b1ee20b4c7bd415da16e3a442238212825704740b1802f076a35f40bd4099a2fe50c40b24037805a034c0d1803701c204ac0bd815d043e02641f683668133058c10381631906075403281d102d209042148a3b147a279c4658093076a074404c8485081a016a0b2ca791ff21de40b2421f834604ac4208c83007607520aec0b9005a034c01b82c901e6068c0b180e119061f1c0ae87790e8a133c1208847108201940dd8237059618320aec037059203cc07081a302c604ac0bd83b500ca07446418847108200b40a8816900aa087c4c390b705ba28dc51d89bb13ce024c0ae805a843f068c0b1820788860752095c02d01a60904095886515060d7c1a280e5040b08c45be92631a320032095c24102560a14072412b806e03cc01682410346058c03280e103a2320c422884101a605443e3943104620e2c4328a8306be110c70a9263147a101c00688cb090e15ec16c812a83ab06dc541403787d200dc079802d01a609044328a83068a03940e7c20703ad06469b58ca3222505961198164806f1f1c01680d3006e180c08780650c9a04fc2d0838b00aa068c6418845108205440e782050d4a220451b8ddf03aa087c96981910a06149469a822504360d0c12580e51eba05ea112cc830092368c1cf803b08be2a0a10fc5a100aa13a429083d10e8a30cc0bd876f1186086a0eac10f0b4208fc0ea8d350a060644274836d0999081617a863883ab08fc3b787971c3e09c435282a2839f1f1c01680d3006e180c08780650c9a04fc2d080550346320c0a881cf047e08143a3874b0ede153c70f86a50645073e01680d30f8e00dc301810f00ca193409f85a1039e01540d18c8302a207543c780b883ab07cc423884100ca05a49f987450e8e13cc112822b00de039401d817306860d24541821b02160e7c21d8e3f216e087c2108a350d4a19d41d241cf80ca00dc326813f0c06043c0d18c83005a034c0a882410172073c0ca816300aa42dc51e88cb21660e840ea822104ae0ea201bc065048208dc0168241006e068c641816301a601940a887c707ea0c3c16682d905b60b4c05c828707f226dc65d8429837622121fcc0b9108e21043e3860d099e383442088470c1a133c30880b70f8e015485b8a3d119642cc1d0835901ca500c62a8377084608c4202835e850f058c42388451082054421d828b0892112c70b91230216275c1d0817b073e039411f8aa1068e0d247ce805507160fe44db89310c1a1d3414343f9997631cc50386b31a6a1f0c25e833e87eb068c6418847108201942c4858d0c1a330c4f181bb0dd50c3e1208845108221940958a82839f058c053c443094500de18780e5005a09041bf81a31906058c01b8a3700c73e7c251403784820dfc08b8847138e18b443280a701d201944208c83022e018c120837f023a058c0698a8306be0d2c2218f9f077a075c01b8a3d039e232c1208c8302c6034c0b480b900b624f479c82d905ba013c45b8486861f0904142c345094500de08b884713ca27844e38cbb122e0a1401b40638b12163c2c6806280b7016c50887ce834700b4069830f07ea06dc0d1824087ef0f0c07980650c9a043c09f89d71b461e3c249934b14a100de423811706fe00dc31641a386be2a0c1a280e507860d441a5835301e604740328169085a425460a81d7283e02dc115833d096e13b4458800711f2045c1bf810f07e2211c42086751b7226dc4a889891b0a198c0d180fa87eb0c3c01680d307ea06dc541835f068a0f0c072902f01ba10a427b862087eb00b406981b715060d1407283ed96fa09020cec76f0ef20672187c30f07d306dc1af430f861e09021b3c2c91dfe083a187c02d01a61f1c4328a83068a0394216825510fe0c0e44d80b884ab30541198231045642541dc842d10e22df412a835d006a42442cf92550e8a0c0c1cd877922810b1642386ab07f22202054c0a9136d00b6120802d094506760ce805485473d64087427fa33a086a133c89b25590936126880721d5093e44d841d043a44fc43f8805061106563018065059219346fd813e805b09040dd802c80db0af415f833e805b1f1c0a887c90f96090405c802d00da0652126c4650842004a067c3bd13ae0c5c6d1810b1cc2033a11cc3a10766385c07042378cea0fc203ac3c51e2a05ec03a813e843b226c5e341958e4a099c3e5871300ca06543d583f31242274c1f886750cc10656032816907e2022e2f986751242439c4e9845308aa33fc330406d87d21c94133860302a21c4c0b4884706be0d14072808b0716087444d842d213e0ee460a887f03760fc4339819508f20ca40368a35111610ec1678cf1219d0876392826702a2))) (q (q (ReplayFast.packedGroup 6 0x1a4468c80f880c3018410d800f0f8e090419680b90d22265443283f115060d7c2288141024e03e421680e10bce03941c083a716b2045c40c861b1b8217246338d3b100e09120a0c3f1132a1a4430d807390ca1a4444c861d016e01cc06e80a388260032039ca83080e034c10d80e50702088473184bb083213ec4aa85f9098e1f746b6811680c3003c3e380610482034c05c816f11321a444ca88650bd2186c387861d03262a0c27884e7036a0f7c07c800d068207ac57182e305ce058c07280d102f6082c41d88370ebe0692030c00f1f8a0902022c06502c6320c4fa404386fe04fc08b8249008900de3308fa30dd900b60879316802f19b441a828f1541003e01680d30f8e018400b80e5001e08ac01b403f8ef2183c3a2400f805a018400b80e50f8e034c0078233006f29e405c400f817200b401b8151001e03cc030801701ca06dc05187c701a6068c01f80330ef21d14267815f00860dfc0d340438ef21d1466a8e3b090201cc0a081c70a520f4c6b0804308ca0a841df41c79a4a40cc08983e082831de466a874502824e541e98ab882bf034c3e387790e8a133c05181bb07e217cc0af860c834f045c2f88dc7262e26dc3d789890cc20512051c0a300c9068e07980650592193408785a1027d005e00b81d480e7107c1268d5c802f00fc0bd802d01a6018400780f30066054401b80650f8e01cc05c8241190605143bc8f9d0be61aac33a8745041a133c00b8117021e397c0afd317136e1ebc516401780ca19d435585f3002e065410d860d262e11444db87a91461028e33a814480e7003c019803f00e5005e1ca88f30472005c070403f817200b406980610efe003c01b81510f8e00fc19c80a3111a09045ec883b1d72022c5098f511ae6048c21d811b151e076425840a3805a034c030803f001e03cc019803702a2028c0af811706fe034c3e3806504821dfc10e913f0fe220147a883f1110219d40d3415f887636b410d845103a9027e127824080ff0ce404f807e81471f1c045c0d30efe090410e913f0e8a20141f884cf07a62ae4100403f80c200b406987c70efe003c01f808b0ece0a3c7ce824081170c7c641816301a650c407280f30fe2284c402882101160a2c1108883147a232c2418241080e102443f869d1505022e641816300ca0994618850301162a0c22f8dad1dda0e7c08b837f01c203a4401408b8886028c36480e1078a045a01fcc8302c61f1c01680d3001e0184a1880e50efe03cc019803700ca022c3f88a1302be20ec0a08f9d1c9e1d1410681a304ca30c4263803f05ee0e7c070843b1cd2028c54141a381a61f1c0b1943101ca0a2c1108883146e25641b081658812128a0afc0d30fe2320ca18877f0e8a0f4c13e8c3104360a2c4fd823f22d5022e3bf88350e8a0f4ca1240618f8e00b40698037001e022c0a2815100aa1c641c580f3006601942f986ab0cea060478d90e7138a223405c8241190610ac19c879110ca03942ef8a830cba1144070821b00c241a2045c1d502a2019401b800f006603cc02a838b02f6022c0a2c3f10481022e38c81690be61aac33a89211092439c04589d308aa114c16d82d31fe219840ac856b0ad200e4470833e801f003c120409388a23942021ca1307464552007c865008600b406981a307e205140498a83008600b4069803700ca05443e3815f01c20d9c0b2888d0172003c43f8a8f086213dc31087451a9a1e445bd41658d561fcc38c80d302d209dc78d8a35147625c450489e7039a3bfc09f8d2f00b60b7416987c30cbe10020afc0c10c3a186c80e80db09ee057a060c88d018221fa0a2c1510fe62a0c021802d01a601940b487c7107e05941f886ab028a271451a80b9111640348cb843b043604fc4799113022d05960a880931506010c01680d300ca05a43e3816507e2051451a827682cb223405c800f10fe2a3c27b834f02c105163558031107e1fcc38c898b14120da47c887c30b1e0b4c02d40939506010c01680d302a200dc03281690f8e19cc5be8ce908da0394166842f0d56024c070816500aa0e2c103888d017205b419b817b0b56465c1d98145027e083c02387750352262c1b4821283531dd402387191202267c4fe8a3503521d4c6d0888b0a1208fc0e3843b0b15084e38c8d5b131628247e98a4d00b616242c18aa52052199415e82bf0a1a234a103c0e100ca11b43558ce9059a034c5be867302d23a4451a8a3b1316279c1b4803b0fb604fc1078d2f039a016a049c093034701540b2c1e3017105761e18c331eb2458438d41238efe4c72049cce9085e11b44388123146e28d46ef809282471fcc03286ab1116403405c843b04360cdc780409390e21fcc38c806508da1aac674869b0d3219cc3e3898b06d226342fc81170172465c1838337027e05ec9ae8775033a1d4c7aa821a808700b4069815100ca058c64182410126038402180550716057451b8a3512ca271c6ef8971131606ec1f888651506048c3398b7d0d321a6c1b4815f81ca01cc18380b88247048c77f813e82471c640b49127022e051c80e876f01ca1d4c6d0822f0a0614246208c330435010e04980e1048200b4069803702a221948bf87c7008633a434c80b91f3a1de4172887126b9010e0b18a83024a0394204844322fe04fc641806502d206ec1f8815f02ca045c1248f13024628d451d850712e2) (ReplayFast.packedGroup 6 0x3d6458480e103e2004c509860d065626f441b8833134617443b78785153e05ea002c19d0016003c12084450016003c08181510106048402a838b0e32020c090805505e61a5463484390ce63d640b1889910ca2a0c22182cd01e617cc392803302d2362c2f4813f03e2078444586bd0d7e001450887cf0b06163498b860d06a60d444de8535098a0cfa0f0c0f3006628dc51a89bb26be184407280b7038700349d3413b8b7604ec0cc419d83ea003a090c7791ac9043670691f32849040e007810301e607d4007812103ce229408180f3021a09049608b688243043400787c705060902081c00f114a1f1c0f5819d03d6180c019810d001e229400581510f8e19cc120843918d21a5434b85f3066e05e411781c303d21c04070827b03c212b41d083c1077205ec07280c302421e3c0698219050a040a0f0c1e11426015438c87f103d20384301843b08b2116c104849518ca2a0c11880e5212a305411684ff257e09bc55e839a846317cc3018033068a030c96390e7136e1ae43088497022d08be007824118d20cdc00581eb021a229425882090bc21c320bcc8a510763ae43808178844b03941dc8373045602bc84f4213a472171c2d241f58d2209020e9c1d323e60bac618823483d704340078241114a2a3c2f386950e090436007800b0f8e07ac120832d021905e610484b0821b22940868c6708b60cc4877821301f221fc2f3883b247a05e405f8397093a3b6a086c1f501c2219454183f101a6229408b85f9021a082424f849102f607840df8cf5073203941c083a1068a4b1c10c895506c2231c203899501e504360708865150622942f0928d0b9a0ce4099817b01f21d0443f816101ca101c9638219076604320fac1e907860f947fa80f883d71a9400788a5001605443e3824103ea0fc4103813f043e045c0f585f9024e3b1c07984910c8607540ec421f914a319c22d8331042603e443f85e702f20e5c24e8ff484271be443c84b0840f22942f4878f1e7220ec62180f883d722941f881170bf207d435281510626075487881d90e8a1d1c104849f092247cc0f0901f1b6a164a0ecc5e10b9a20c20eac76f0ef21e3c02a8cd3027d067643f824080a72294029417986620c6441b40bb8f2202ea0afc71f03a9002e0db800a824303840798033027e07c41a6400b8016090205ed0d503e102ee0ce817a80c30e9c070400b8016003c1af8a8300c203cc019821b02a202ec069832d07e211442f98921146e21244bc87cb0f9211ac36d8169017a100c1fd817902ae1c1c4088a4111220b8205ec46b0db61eb40af40bb8016003c05c846b06be2a0c03080f30066086c36d815102d21f1c39283f10be611440fa80bb01c207a409081c70af6163c2c680f907ca0e841e780e5017a1ec40afc92121ce28dc35f86bd03b102f622885f302d202f4201815902ae057c51b8a3513762594767898b0622185430683871162056c313838c82bf05a461e81eb1122282c0af8a3e817b25cc4ba89711376283451a8615017a07aa090c7c7059a0b741698c6907f60a0c4b886a521c902ee541821b0016003c22887c707e21c941af806101e600cc0a881690176071c16682dd05a631a41fd874112e603944ac8b1281771f1c007800b017207d4541821b08a2018407988a507e217cc235835f00661b6c0a8857b0b1e163407c8a8f18d205b40bd83ad017628dc4dd89650c2a1834090838681770eb422885f302d2222c61e86bf0d7a224451f8a431176091c7738ebf12c61c7c3908cc3117a02ec30a41f58fe20e2c3bc90f083d705a461e8aa511221c7c39088ad147d07663d682bd187a22ec51f8890838f17cc02d867d02a6071c4b989d308061ecc33341d58e4200920e3c5f31d9e248439087b10f5e2f5c488415f9d9e057c49040c592e628dc0e3400b817209041f88a8302c6002c07284090442086c21e835f00c203cc019815102d21f1c2f981d503b2015438c818106de0d6c20c89211d7e27f44aa80c512e6094c1288b0f07f6083416d87ad03d61f2439680250e0e1d4c28988ba83d71d8406941d983aa09d403080f30be62a0c0b1800b01ca1024110821b087a0d7c019815102d21d3c0ec88e9258e248475f8a3512aa25cc58783fb05b607d43e481c683b32a0c0b1800b01ca102410d843d06be01840198151065a1ec47ce83fb041a50b44b941d580c203cc2f98a8302c6002c0728409043610f41af803302a205ec03b81a700aa3e741068b0f12aa32e4a1792c6834f1c6499a407782f603cc2f98a8302c6102410d80d3065a224a005c21b1506058c21e835f00c203cc019800f02a205a43e381a70482034c19680b911320fc43e487cb0be624844c6891f12e628dc4b189ef136e071c203887f0ce631a40e6817b075201dc4d2823f001608341728a9b027e17a43c1883a801717cc1bc8373016e06ac30a800b1a060aca0e6c0f300660cd411689dd06f20b046eb41c787fa0fec0ab81530f5a0af4383888b0d7a22ea0d3ca8300c203cc01981510f8e071c05c8a79034e05ec49e8240838f02e4118817b150601840798033001e05440d381890481069e10d816300aa1c6499a85f30289057e39088ac80c3086c00781510f8e01840af80b9048206960b18691132a219430d8fd709ee0dc40c9800d060e3e7454580e502f601543b78dea82bf018400787c70482)) (q (ReplayFast.packedGroup 6 0x72e07280f300661c645418345018a03841d593b9022d03160728a83068a110c07981690502256406283f0838b2264069805502c605ec05f8119084e00345418f4501c9070e041889910fe17a424681c5106e0c640e141c5913217a4246808310fe0c2c0e1c70507e212441cf870f0216454a0dfc7730ee205ec09f832f13b90436005800f0482034c02d8055000a040c3e383f103621244086816f0ee204fa0d8c89910fe3f5c30d8193029234ec1ef85e90a9e4eda0a4cfd70326226431d8c3301463fba086c00f0482040c0b188651506110c3e383f100b60e2c002889910fe101c0a880550e32045c24885f90d7205bc0a4813f203a4194070405b80b60902056c6cf0e1102163bc80ad0106021453a833b106a17a4584810c815b284c53a90eb00261784056883483331de4509942521d634347f9418f9ff229e4175834105a1016e0028103001e1f1c44c887f00b603cc0c780a3001e1f1c02d80f307e2002c0818005113221fc00d88650276045c2fc81631506110c20381490ef23e740b581d31c190526072834502a205a4069832d07021f243e58148831f003c3e3805b01e60fc40058103000a226443f801b10ca04ec08b85f902c62a0c2218151080e05a47eb80dd01b60dc407284371f3a0d1416680d3065a0e043e481499242031209dc1850c362c240098a13024235941358f8522d21fb47f383171cc5016e1f980050f8e003c44c887f00161d3c081805b084a0bac21982e715063e7407280d3065a01b40bd823d13ba1e1415582ad078e0132036c6030066058c9998a4680b7180c3e38005001e2264081887f00360544005840702c601b42f485e7027e01bc213800d02e6063c0c98a8301ca110c1a2813b00b605ec1138fe301a61de47ce8e0d15422c1202dc0e500b639f45ae8a7480b70d1409f8603006605a41d0805a827703941a281630886179c03781730bd204fc301803302d206640a4839b074204ec02dc3c701c207c40618281083625544ae858f197233941fd861305a6137402d414981ca1d3c11e8265071e2a840a48f9d01c24cdc0694199873e0e64132813ba2da0662036c7c7000a003c44c800b00da20dc41d8a130ebe3b4c38581c1214901b63e3800f02062264002887f0036002c036832f002604ec0e081bf0df504ee38581b103661bea036c7c7001e040c44c800510fe006c005939506762074041848d04d61c146cd91751f09006e04385e1100a20dc41882e70f0a0cea002c1030016003c3e38673000a178412088990d2210e463486950d2e00cc07982cd0be601b440281c3003620dc069832d058204fc19a82e705ca05ec09d81170d72190c98b8dc7136e26247f8866110ca0e0a09dc0f30be6021c6338eb10a5a11d48b4892d0c7e03848488393266e0dec072406d801e090421c869101e617cc0198c691132054400285e10b4e19cc081816300161f1c02a838b0e3207140ea86b90d7e045c09d813f10ca2a0c22181cb080e10cc17380e510760d14474876f124227f44b9875323fa0fec284815900d9072e3e3800f00160014120805502a21c640e284390206058c3398c690d2200cc079838b03aa1ae408b889902762194541813f0d7e17cc166816903ea034c0b6817b125a1dd407081f1076a011c0e5805b0b121634717854a83eb04fc07980330b4e05a426e8771125a07c4989860d262e08344db834506a631cc07287530eaa498c284803902f5075638c82cd02d2128c0e3c5f30886222c51a898b02b60ca20e2c15100aa1c641c5800f048210e434880f318d20b3401980050ce6040c0b186a50d9a071406987c9038e28d4053888a838f17cc0b483290945070e04388050ef2460441a866d0675067635c929082770214265810b0571001600781f5000902be3bc934514f1001600780050dea1bdc35286730206058c005815102d21f1c01980f3038e118463386cf0be612341208c690d2a0b34195883710761fc450983150632015438c839f072e042c05780d30f920672057c7910f1e04ec0cc80af0385071e0a8800f0016040c0b180050d4a00cc0ea81c701e6045c2f886f50dee19cc0b487c70922066c0e0824118d2071416680d3065a1f2411788651506110c1a2835306a20ca407289c5146a4fe444582630fe21fec3fc8831067e1e0c7d6813e838f003c00286f50dee19cc0e381d5887209020e3c15100aa1c6407981170be200cc352810302c605a43e384910716407c418876f098204fc3c7824101a61f243e5819d90ca2a0c221832921c900f62318ac0800b0674002803d0482071639280f3022e17c401986730206058c005800f02a205a421c8c690d2a1a5c43282cd15061ae422181c501ca10241a281c7045e056c3d889d912f20fea0e2c0f3022e17c40a881d7127a08cc131818915160e2c0ea403d833a03cc00281170be200cc339810302c6003c0a881690482034c19684390f921f2c35c822f10ca2a0c2218329068a0d4c1a88a3511161eb43fd87f90952274c4ec89bb12f207141ff8327007907162f8840d1872206c01488cf11de18540e280c6845f24844e986610f56029c8734005833a040c005800f0f8e001412081eb07160cb45848f5901e610e42f98899006619cc15c81f1045e0b046ee422f80aa034c09f877125fa1d4a0f5c0f3087217cc6348899006619cc088813f0582) (ReplayFast.packedGroup 6 0x2a0c45786010bfe186c08b84cf1c7235fc281850d13de18dc40c8cbb18e61a9463390ef1b42222c0bd84550071012e09f80d30ee21e9c0548719202a133c30d82c08017015406080e10f4e02a4025800b00a20a4c0f3814c801700540bd88990e8221fc1338207001603942038a83144e034a025c05501820054025817b0bd222643f987a701521c640b484390d2231a41618133006603cc19b87e70be620ec103876f01a6045440782f3062a0bc41068c6f13de32ec6398a07123e36bc7d987bd215a249c25e80a4822b034c07985f300661fcc3d380a90e3205a42d385cb0ab2133c6a88d7f202a12dc4f78cbb18e6281c3428fb3215a029605284a2818322643f9871901822a3c098817b02a604fc62f85e918d2045419b87e70ede20ea0a9c8990e320304547813102f6049c07981e90fe61dd408a887f0e1e1f7c41485e101a612ac0fe827f01c9045609380f3006607a421c83e50be60f0c1e7821b19f20392060c1e90d2a3fd2035c11500ca02e434c806b10c2226c028886507e221fc698842d01ca2a0c081813f02a60f0c0a281170bf2030402a86e703c605ec069832d070208643bb92c71e3903061f8869902a60f0c0a281170bf22194541889b00d6014443f842d01ca0d14698813f022a06ec43081510e32064402180c10701054e43081510206219454181690d32226c035805110fe101c1f8821b02a601541c581f482a7086c34c889b00d6014443f842d1a6204fc430810310ca2a0c072840703c6034c30d806b00a2133c2cc913f02f61ddc4be41459eb2385c61b8c32822b1a6444e81e9038903360548151027e034c07982c10fde035a04fca8302a202a43df82bd0f7a05a409c8569003210347dd833e81171df42948d2480fb01bc08a837480c344cc03e405d828a009e1c48221017205f403083a10482226c0ce802703d2046c12c40278482218401388650385009e013837f04420e24030817d01720904430815100ba226c08b85f90672086c07283430f0a087489f824f26ba1fc4541859908a2439c706838080bb090444d886106720cb438c879117b2015470681531d72033454a8d76804f009c0ea80b902fa01841c48221074206dc02e809f04420e24030817d017206dc0e98bc702d6086c5418451074208841c4806102fa02e40db805d00ca1e140a881d5067203941a18bc710764d7448587f114261f5c2cc859b038206e430d83bf006603cc04586ab0be61c4c873405d8f0a0ce456390f700ba284c5ae8cd6836f07540db81c3817205f40308389044209040fc81e90386046e08d8ac683f302e4110824111362a0c1c4833902fa01841d081f9096a12b40ee81d883f3019405c82210482054402a838b0206086c0b4840707e207d622887190d56403451a89711412129c73d81570271076644d848f239211a443f8309091907561c48221017205f403080cd162a074e44d82408213077408441cb9e1a128a0e2d1910c35070e44e92b510fe0ccc63441bf98ce4c120cec0cd162905f6110838900c202e412081558672014444d815480c3086c03080e48213042474b41558862055208dc8a5151e10c420e80510586179c8e4848d1d6e0a0a080c43102350336573879d06720c640808805019905ae0ee8a1282a7226c19c8f090fca01445478154821b28d40188fb48153001405c40838d72071a02dc603006619f40a980a90c19002e1da83b302c61d0407240058016003c3e38103000a016c0418241017f054402a871902c6226443f886515060e2c1f88443017e043401980f30be605ac08b86b91116439c51b8345138e03940ce90c7027d05ae44c815110fe0e2c05f81479eb22c248a98708821b058c44c88651506110c02a816b021a05247ac8d2102f9043609f81170d72222c51b89c71bbe43042d783130ede296a05fc16310ca2a0c22183f100aa1c64352888b146e28d44e38ddf017e05ac09f80c5022e16bc860876f028e0c4a062c6cd036102fe44c83f110ca2a0c43f80f303020d14072800d086a24f486385e7023204fc3b7819d1b42045c11f8da32031020e3e3800f0016040c002805b0482020c05f838101ca17841c5889910fe101c0a880d30f961f2402a871902c605a443283f11506110c1a281f90d4a1c1205fc5e1010e226443f8865001a10cc74280c502320cec05f928d042620da062c5e107760e5c062928d0e0903162f0829903b21c12041c7c7000a0904007889910fe002c02d81030106004c40780c5001a10cc2f3883710620cec153829919ce06f41cb40c581a6016c02a87c7001e040c1208899000a21fc041800b101e041c09f87710716054438c80e50702031443281b115060fc45a38116820f17a441b883105ce1e7419d40c58702016c005800f0482020c009838b0f8e001444c815101a61f2c3e4887f00aa040c0b1813f05821dc40e28107018a219473140c585ce101c213806f018a072c0ed819301c20a5414b9038820f1f1c007810300b60904002889910fe0e0416081c501a6015409f87710016020c40780130716054420387cb0f92058c2ef88370bce109c06281cb01c20a7414f81068107016c005800f04820e2c3e38005113221fc069805502060544041810d0066070c16081c5037e098444c800d0776179c2468396837f09843e381c3027e22640df887f080e1f2c3e4816310ca)))) (q (q (ReplayFast.packedGroup 6 0x226032808908da1aac339821b02c6314c51a898b06d228f44658a3b13ce282451b896513e633a421982fb088e026419680a902a2034c0b4806f017603840e88ecd10ca21c424284890ba20d7c541831f106e115c20687f1027102ee61584cf0e760834576408980ca086c0b18089022e17b480e80e08113022410d8163088e01bc43281bb06be373c51b89650175022603281510436058c2238099065a02a40b4806f0d4a221451b8a35147a25944c58a09119621941f8835f15062cf480e80e103a2115c7b884890816103417c80890f8207ec1f7808c813321840a88099017102ee70086388133086c0b1806f0fbe0694432806506be0fc449e8c53167a05ec51b824b1bbe015405d8125013200fc50f81ab10e6053a053c44302fd026e06e8c8280df047c1d081630136320c05380e1076a05ec0b5806f023e026c64180a7111a104c05c40dd8d22223443f80510171029e3488391160e04f412f800c8137047c0b181530742029c074812907222c1c175809b219e0e6a04dc12901ba047c583839105d633a421a800d08fe047405380e906fa0d5413a8223076e18844b684eb11ee026c05a80fb033605c41f8412982c6047c1d080e1076a05ec0b5812900df003403780df06e904a61eb886501c22a0c0b18443029a04fc08f8163014e03a41da817b22a2015409483c907e1054e0e780e1076a08140bd40a782c6047c053815302f60ed4070839101ba2c1c175800d19d209ca0a9c3a1023e029c0b58ce902a6037c1eb806e82a70ac41ba40a7814e053608b811f02c6053406e80e1009a0ed40bd816b19d221940a9416b88664bc20a9c163023e053406e80e1076a05ec06f83a102a60dcc978822304be01ba0b0c23f047a1dc470f415382c6047c0a680dd01c20ed40bd83a1001a0dc430d84eb04be09e412e839b055206f41868466829b0e841bb837505d633a430e40a782c618941f880a7049207dc18940a7814e05fa0a5c17f07e1047e0178ed7022b0ea40b140c9823e0322052c6ad119d00e63d380a9067e00e415f80a513f900e60b488bf067e00e44a18fb30eb61dd428c40918f4e02a40b487bd01221efa060c0f30be600cc3d380a902d2247449090e7141a274c22a87bf027219f437e408384362a0c1af90e8809701dc44c804b201a1a94803407d81e617cc01987a7065a034c03b8899015205a403e80550716002c0b180af0d4a401c04140af8886222c0e38a350576029650490ac810703cc09f90df144a140c61981f080fb03cc01987a7065a034c054874f02220b0403e817b047a1e141e280e1009a07c430689bd18a21cec106807f055e058c1d083bb01ca0d1420480c3083501f6160813f01e600cc3d3832d01a602a413a80d7009e02ba03bc7a7015219cc21c8691006603cc2f9807d00aa21945418077014a034c19680830f0a1e0c0bd804f027e0b0406680d7022e02be4fb8ce50c2a183405b81f11bb2042c0b1814b1af20ef407240838f4e0294196807710ca2a0c03e805508721a4407985f318d21f9c0198673113202a40b480830dea17a42f080af027e0b040bd81eb066a045c41986b90c861fc40d089b70c19020e3d380a5065a01dc4328a8300fa015463487e7059a1a440798033087219cc44c883b10620cdc3f8880502c6020c1958c6703d5020e0b48083022d02be63487e70d2200cc33986f50bd2178406681eb022d029603b8865150601f402a84390d2203cc2f98c690fce00cc339889902d23e743bc81231c1a083411982e505d602bc0bd83d301ca05e437a8637068a058c11381170886102435c836112b2235a03bc07d00aa31a43f38691113201dc7ce87790246383411480af07a6349203bc8651506086c228835f00fa015421c869101e617cc63487e7006619cc44c87a70152034c1968921123e28dc4f789b700ee039421981cd02f6035c09f87830bd2050c41881170fe23dba03bc03301e617cc1af87a7065a247c4aa89211416034c10d8a83015205a41aa80a500ba32fc03b87f11426066c09c40778fce226441990f1066a01da052c76f0f0a22240bd407d98d21a440798033087219cc44c874f0e321fcc005816300fa17a4052886502c60b340b48a8306be071c35286b9022e2c247ac8d8a814b1d3c005816318d21fcc38c84390d2203cc2f982cd006619cc3d380a9124225cc50590ad10ca1e9c05487bd0ad605a4052407d8fe61c6421c869101e617cc63482cd006619cc3d380a902d201f4490897314161ef4856856b10ca02965418443038e0afc35f809e81271dc4514407d98d21f9c432813f0fe61c6421c869101e617cc63482cd006619cc3d380a902d22a0c1af81c7068a1a9435c80e5022e10cc7ac81f1144a034c11980538e960bbc1bc400b913201543f987a701521c640b480c101c2002c09f80530ce610e4348869518d20b0c01980f303e21f9c2f98a2501a621940b68a8302f607843ba80b10982282c08b892106be0d14112405391324b04029809300a21f9421881e7050a0394432835f01660ee403e40938e82099c07283451505014e09f80c101c222643f98719014a21943ef83f1150603e43a0887f0bce014c072817b02c21dd41d988af0126045c10d821f1b810296052803307023ad43a040a5809602941f980f2814b012c09f80d30ee203043f987a701521c640b4886507e2) (q (ReplayFast.packedGroup 6 0x218400d8003111a006405c8c8310ca17a404f8691010e186c30e870f01b604dc04d80511c8618ec2a7883a8037000c05c8c830d22006c3ef899502a20694051821a8037000c64180b910ca1a4409f888d00320e0400d8dd102c6039406980a9150601543b88d7907160d140bd801d132a05041f888af004e045a00ec69100320e04072886515060d1406987710006223402883f1115e045c7eb861b031a036c540870f0e120224026801d104620a463393b30175009e0628146803700641c08003190602e44328691027e22340b180e501a602a4541832d1af20d14221817b004e26540a0801b07e204ec53a81170fe203ba013c7850009005e3f885030d85001602886911fae186c0c68a810e1e131c40a876480072184001800522fe015400c80e502c602a40a8838b0e32219454183450886182470a82c7002d0016430801901ca058c054815110ca2a0c1a28443000a01541c58e150e320b1c3048017a77a28dc490865f07e100164328a83003203940b18003000a02741f880170742009c1d7891902f5005e03286ab088603940a880a9014e02e47fc8f9d0ef2083466a85eb01920b1c3f8801721fd03262218409068a0d8489e8955063e32ec31a8834814f0194355844308120d140a880a90fd61f7c6748d13058e221c51b89591e7a0d8a04ec16310ca2a0c221801901ca10241a28151000a019408b837f1ace28dc51a8a3b138e25c44f3828907f60aec15f812b07e101ce1a382fc80c3055c220400390ca000c00280190c06058c07280d31506019422180730c4a0fc43558885146e28f44ac88cb148e3e5c0bd80e100920174030400390ca01cc00c8381000a0fc40b1813f01ca034c541806500060e8401383af076205ec07083c51866042c7ac80550a06172423d85f50ee21c440e08a3715ca0e72001c01901ca2a0c1a2816308120014032813f0c4a180c0308003041e30cc0858f590b9211ec0da916f016e0d8c4aa803b997617d2001c60300321894002806500c22a0c0b1837d00ca1aac22180e5068a180c77984770bea00ec0708a37147628f461983c512b2377c4f388cb0a06015416a8d2f199a1dc43888e2300060852030c6ab02c62a0c22180e50812373c10d806108ee28dc51a8a3d1336259425388cb013a032466680fc80c3058c25d821b14e62552002c0610d2202e444c80a71fae2c2406a80d1000a44043ef8121018a1c2206acfd70d22044404f8b1f0362036c02840058d22029c30d806116123f5c05c88651132218400c80d10fda4404026801d098e122c387870902c604fc00280e501a62a0c0a8832d029201a43528d79132a08ec0bd8161104620a415640d18d22186c7eb8865113230cc49680db098e14c4028813b132902ee13082ac810f0fc444c869102de17a438781e503be01442488995010e173408340a781722184030869100e61f7c4ca80a3831e02fa04fc8990d22027a039c01907022194430816301ca045c541832d068a110c85183f080c31a4400c806100e602e444c886502de17a438781e503be01444ca861b086e390c17182eb09ce3f5c946883701a23f34105407380c21a4405c886107e2086c0a8861d0c36036c0288995034a0cb403940618d22018405c8899013f17a480c870f0133063430e406f80d20352030c06f10ca0224189816300c20fc2044c8990d2200647eb841301121f7c43f8193068240645c68f9d0bc226b2044c6910c36226407f87ec80df006414580891fae026443080e501c2086c0b18151015201bc68982c718d5026600c80e502ca058a044c21b01c20c4c08b80f5029501be84392951ef21a946c74019803202e2030c21b01c22a0c6558116803300640c38c83111a018201bcaa9117d006643080b900321a440328163011233a42198b0701c20744978817b16fa0cb4069815108da19cc054806f0d56026429b809f022e07bc2fc82a50dda00dc4f289e10ad615a44e38cbb1d4e09dc182828c813f01bc04480a9003219cc348846d19d210cc5be80d3065a2c1c978817b00ca058c07081d10d56026416688651506061422186ab03a20544054816900aa0e2c13b831d130e4ef451d840d13ce15f204cc0e100ca04fc10780470eee1bb44f289e313e6240c4c5813506d202dc6fe4019803207dc05c80191132018605181ae8033407405c80610aa20cb429b806502c603840e8816900de219454183f10376110c00c811703de359c2fc8a37147628f409689c713ce232c2c386af0de23dc416b84888033058c541844302a202a40b4818500aa0e2c938861d053627444c393bd146a28ec05b81f3059a10342b5897114120d5c00c809f06a6180407588d880c301940b180e100de0184203842315063dc44c08cbb0bea0fc2030c20f027e038404c80d300c2045c03284a502c60744044806f10ca0fc454180a70bea18740748a37016e45444818d4502f5018604c80d30112083c09f806502c603840e8806f10ca2a0c0dd8443017602dc030817b008e04d468a88fe80c302dc0a88275077605841cb839b00c23a145ae80e922d204bc7149270817704fc054929b0c420de40bd84cf041a1ddc5b54099841e04fc032816301c20744044806f10ca35f43ef817b0376011c30e80b701be04d450f88ff0ef232ec938408990c202e404c832d01121a4444c901d143a406402885e90281) (ReplayFast.packedGroup 6 0x2e419c889b0f0a00140c28fdf19aa0c0400987f1033600ac08281c125ad00ae3c28001149200ac01dc05d07e221941c0800102d203940818151065a086c07081bb150611444458a37146a25645048a4d027100be69b8acb0c71001605c87850002226c00a802f0d22001489f85e701f100be00080b906721e1400a803b00560e0406980f305820cb4017403b87820f140268d74805f000405c802b0206039400a805d04360d0c4328a8308a20fcc3c2891d1d7e314411f873b041a01fa015c001113620043e98bc6804f00041e6842d01c6009c3a040258be619d432e401f821630cc084906905fd007600083c104f22a5c037885c80230f0c0a2400f8f6a1edc531840f07f500365cc8dca8013004400040038d520292000c8610002320c001803300121c940b4816300ca03cc0078151001a068c164810f0c9a01541c5813f0e320fc435586750be609dc00e80af1e3628dc51a8a3b00920b144dd898b1412279c04380ab0cc2056c49387bf01ca15ac0ff807307c622c448786150dde01c4033400d8002000c1f881630172002407980650d5600cc00f805507160034251401f81e617cc03286750fbe00cc7068865099e2a0c306803b136d0026000800300ca03cc0078151065a034c1f880090592043c326813f000201943558c83003a01240bd8f1500aa1dcc012827701ca007c51b402593ae368c21d823f2722221200ec00100ca000c07985f30d56320c01981cb043500260008065000603cc1f8815101a60cb40078163190600cc00486750be61aac0a8816900aa0e2c13b8f1b144a0b1451b8a351476015c05589bb1412279c77e860d124e42b42d686eb09ae09a40ff82b7067d002600180330002320c03280f301a600941be86750be61aac0b181690e9e007407290d301c201d408b80590a8201ec0048a37146a26ec809898b07b61b92004c0650d560f9c44083050ff2002200ec00100ca000c07986750be61aac0698163190600cc1aa8063146e28d451d8057137624844c589e71dfa0f6c3088661008a0072012c6750be61aac0b181690516086c4428f0d146e28d451d89bb13b6262c4f38611121e3fc42d6806680331c4c3e58018803b1bac05085690bae031c47a89b48033085c39a400980ca03cc33a8033021e045c2f890d300b2002426e802a8003218400180f302c600bc05c88990066054403b8001003201541c583f110ca2a0c00686a50d721c1408b85e91eb207c200cc0010172054403b800301e600bc44c83f10be621945418017022207c403083c501ca05ec03680d30fbe1de47068cd5013d005e0798899022e098c321813f0bd21e0c38781df03ca284c02888308003054405c80770152000c079816302d200bc44c803310ca2a0c000805507160fc400686a5200e04fc00b80d30fbe02fa00bc5f30e321dc404984dd144a1ccc1a9867d012a27ba006c5f302a21c6422180a902d202bc873888b0cfa0d441a98a3514120242000c865150602e40a88077000603cc017889900660fc42f9800106aa0274006801701a61f7c7ce8e0d033221fc17580ad03b610da00bc111027e058c204834500da13740bd83c5003900360b18409068a000c07985f3088602e403b802f113200cc08b86b9001a034c3ef8f9d1c1a21fc17584cf010a1fc4060888b0e421c7c51b8a35137625c44c5861307f6056c15d8024801b0d140b184430e2601b4a0990e7002e05ea000c86507e22a0c0a880a9000603cc0b18169005e02e436d80e50112034c025817b00020444067807d027e0acc070867d0cf61ddc06b89f713f21adc81b89b3102230e415d8217064a0b7a000c0b9005e0394025817b0112034c196800301e621941f885f31506054403b80a902d2226401981170d72028c43f800d02321dbc3c1813f056628a406b825b00b60d441a989ef13ee02544a880190ff21fec56a803d000223aa051c6b9009605ec04480d3065a000c07985f302c6110c0a880a911321b6c019805110ee05cc06c80e10146267c4e28a351d4e42f4445850315a21fc44d88ed50eca04fc15980cd0ede19ec81b40a382f617cc4f88a09131a035c1a88353027e02442f487830fe224da036c71300d9026e2f98cc31ab6262c9af86131c66056c207815e80c3275c1de81ac80971e145d6402f90c2086c145800301e6058c0b480b9006602a40a8802f0fbe219404d8a8306be0fc42f9804b00aa0e2c38c81a701060dbc490817b0d7e255450588b3027232fc072404b800603cc44c87df00ee0fc42f9887f080e2194541816302d200cc7ce8089041a039471989551972262496380611cf60fec390871f02b20aec3dd8a670d7a298a017c1510436000c07980b9006600bc02a886515060d7c1f885f3030228d4025402f865a0544145800301e6058c05c803310ca2a0c1af80a3022e0fc4019832d02a203cc2f989211416247c4f7898d146a034c054821b02c605a40a1813f1452035c3b7817b19aa3f7c633801307aa02f4070802f0162416c0cf40a386be17c4424892312f2252c1f885f106be2a0c0b486b90106056c3fc87fb07960aec3dc86fd0cd219f4011c1570045027e0f88b01037e0f4c0b3409d9cc6065a04dc05d127a0452044c93d0311021e0eb84050fd213cca01402786e608b4634401d81c2030c1d889be803703c4467401989a215ac28389128007))) (q (q (ReplayFast.packedGroup 6 0x27bc4fc8cbb0fba26244af8d2d111637fc76883610ff6090c2088002801f2184008800f01ca001c10d834300ca21941f881a315061aac00e401190c2034c079800f021e0394002817b000e086c0a880b9233a065402a400f90c20044079803301ca001c10d834300ca05a402e815110ca2a0c22880b90fbe0fc433a85f30d5600747ce8e0d041a133c98b860d01361c7c39089b7146a32e44c4800f1115007600e81508023218406980f300660394003821b00ca00140bd816900ba0544196886515060fc422883430cea17cc35593171246248475f88d719ca090c208840f0bee00a2003c005000202e444d801107e210b44309095182a0ee405b80130066219407981bb00ca2a0c33a85f3003e1f7c115823310fe09541ae83f7067a16542cf836b0c22133470680070ede26dc281805507163ef408b401f80020fc42f9867510c20544081800502f605a460a820d065a005406982090a2a04fc1ee805507161dcc0208c6e802b00041dc8c15085a226c00282cf095a0cdc8674013800210b444d91b51dc216a2008c0b9000a000400983f110c205440bd8011022e00540f180550aa2092409f87750391005605c801307e2004408b85f906fe03943ef886515060d14032886102a200cc079810f0cea005470684cf04024c5c6e3829108aa114c38f8721136e26247f884df02b20cfa00ac0650172004c1f880f30cea00cc00881170bf203943ef886515060d14430815100aa1c64021802d0f1e36ca008c0010172004c4328a8301ca0194002817b02d221840a8810307e21aac00a81e300aa0e2c2a8813f0022038410781a9141205dc0b486ab03520ecc38c801f0c0223a200fc7190d5605a40d48d5b141229343df82bf0121005603280b900260fc435580e510ca2a0c1a2886102a2005400ec05507161c6406040038bfe180445888d306ae000c04640158002226c00281211f3a11740898e75046a0c8476380691dba18e2009c38110c20394069832d017201941f8801309461894355800110c2040c002817b002a1d3c312800502f60864000886102a2040c0b4846b030a04fc3bb873513de27dc4fc8cbb140e1adc49d895f003a1fe400f815d01c1007e1d980471da23f544a6894f132e26bc2ea851c803b0d1444587bf08760fac11c8360802b0d140a88055071629ec4f78cbb18e6281c48f888b0d0a249c30085ff08aa00e2009c4a307e2045c2fc80650d5602e4000886102a200140bd821902060d1447492c708e627144f7894b14f61cd47c880550ede1ddc09f811702d210540f780e11d4a3a6402f400581720014009801f000202e400287df0f223c24727889b10c20ce475c8bd907e200ac00a873d003a2a3c238887f007a1f6c23c80e7142629b40c58d370169007e00080b9000a1f7c3c88f0911360ce475c83c1041212b46b98a8e803b000444d815503390056000889b085a0f3423e826d13d221940d9805103b2000419c889b0f3a1cf40ce8a8f0069001600080b91136001408b886101a60cb400f803301e617c4012821b005e015400e8015004e0b040728343124633947e180e103d2046c098401d805e015410d8005022e03cc2f88033017200040b4889b00ca0dfc087801d0fe22f1c0aa80e301c203946c68416803b00141bf811701e617c4019801c805f001408b80f30be200cc05c886102a21d3c3f9800b06fe0072012c01f01e600cc05c800110c20cb406980250dce0152012c0010782001408b85f1017221840a881030672226c3a787f30dfe002c09f837f0f3a1cf45478cf1096a10ec22c820921ce2a0c75c834500a227a4072401f81720004430832d000a045c44d886507e22a0c2fc86b9004a086c1af8451003e01543c2818307020174041905b0931007e002811707e21ae44328a8301720004430815102061d3c3f9900d021a007a012c001017221945418861065a0f04373800b004a03941c08345003d00960008339113610b48da80810fca00d200fc0b9000221841c580550016001408b83f10d7217e44328a830672226c8738043125e1e7439e401d90ca020a002c0010172226c19c801d000a1f7c3c888611e12004c015801f004a00f2015c00111361f7c75c8f50804b02e400e800500261e443ef80011e12226c19c8eb917b2284c0918f51020200ba009c00111361e4443087df17b22a54009401d8002226c21683cd04da11f443289e90366014443f8373045a31a4676807900c20762002c00101720094432889b00560ce4002815507b201ac00f8a8f096a33c40ee81ad03b1001600080b91136009443080050716015401583390076011400e879d04123aec87e4045800202e40158025113621840028055071600ec1e081bb0206034c6e88381067204fc3b88cad0226011401a84b50b5602640284045800210c443c81ed1fde12cc310843b099e343c445403b81c203944328a83068a06ec0a8805d043600ec80689b908ad00960028861004a000405c889b02aa007c015838102060544032804500a9007e00f819c808b03cc069813f05821dc46bf89f719ca0f6c1f84025804a0fc201ec00106721e7444d873d151e2c542ef887f203e0c6ca044025800a21846e8802b01ca03cc03280e1050a0092015c00501722184005401380020ce444d82930bbe3c2418d85e7151e2b8407c400b8002002c0a840058002) (ReplayFast.packedGroup 5 0x17cc1748c8b123e045c4f7814301ae04fa004c00900021d0414992c10956001460a83b9001a0bb48678aaa801f00042168691132a4b0404b400d800210b400a80b308b6319c13d40098d2e00042558005002a42541dc80b304124afc84892df0266201484b40078702001c43080e501a60cb405c800100061a444328a83068a00140bd821910c202a409383f101c20ecc00485f9022e187400d80b720f900261a28849258e257c4f783651f561cea003c0b910c20e04069832d07e2054405480f301ca00140bd8003000217cc0058077000e01741d980e118be013c09f8dd90eee005c514835904b5001e0a885f3000a05ec000800300ee128c10c8345258e27bc4aa8a9b118e04fc62f80e080072184001800f0002001c1818008800f0fc40a8832d01a602a405c80650d5600140bd80070436003c0008003085a219454191b5001a07bc107801b030a05d402a400d800211ac001842d001e001c10d800502f621941af8a83236a004c1d08019006220fc070845100ca1aac0b4860306aa003408b801b02ea01540c2813f003a007c0088cfc803b0004216889b059a085c15d8ce90f8221fc505805113e6037c6cc87368023011c018883f08a200743558169003e24044b18a35002237fc57f845711160da411f8247048603b43f889d5067e1db42698a6e803f00c441f86ab131628241b48f910cd205dc33b80228033038422880650d562d6408b801b02ea01540c2813f003e083c00c401f8d564054490891d1092274c628896b1f221cd457f84db09a603b4010401b8ee61ddc02a8185027d00662288b59022e00740b4817500aa061409f801b00320aec4f78a07197212e43e0401d8ff215a469692a10f79006e023801b1266258c00e401b808e17fc30089f112e21cd46bf820d0422136c1bc88b117ae02dc20180f7057a006a00ec5ff0c020d2c00e8385070e091c12180f1006d0076227844d186a023c3ea88b0802319e433b86e90195003e43083f10172001c432835f15060194355801d043611440a8800f0002000c216800511361f7c7ce887f1c1a00fc11584cf1ac2022c100400f90c20cb40a880d301e60194002817b000e086c0b4803307e2219433a85f30d560d7c5418083124224743fd87f913a6056c7c886fd0cc2198c2b5815902ae0cfc01082430405000e4308003001e0194003821b02a202e4002817b000221941f881e315061aac02a855102ea1dd409f400390c203941c08065000e017405c8151065a02a4069821b068600140bd816907e21aac4328a8308a2258402a80030ede1ddc09f8185022e12642fc823f19c6439a001c4510d5608641a187351112)) (q (ReplayFast.packedGroup 2 0x81c3a08c69066e08cc5f48052800b02e40018001000e218400287df040e054400580771f3a1de496080090ae608d2004c0030002001c3ef80f90bce227443f8779247a20ec63384a10505001e05c8003000e0fc4000886102a20cb405480d3000a05ec43284ab001e2a0c0708033001203cc005821b06be) (ReplayFast.packedGroup 0 0x90405c8001000a10b400180070fbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h56 h59 h60 h62 h63 h108 h122 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1453 u61 61),Z4141,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z310 71),(R u63 (R (R Z3232 u59 59) u61 61) 63),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z964,Z3926,Z964,Z964⟩,Z1608,Z2342⟩,⟨⟨Z501,Z3433,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4000,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,Z2476⟩,⟨⟨(R u6 Z651 6),Z3614,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1336,Z4070,Z1336,Z1336⟩,(R u6 Z1914 6),Z2678⟩⟩,⟨⟨⟨Z35,Z2894,Z35,Z35⟩,⟨Z872,Z3841,Z872,Z872⟩,⟨Z1513,(R Z4160 u62 62),Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3308,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z990,Z3946,Z990,Z990⟩,Z1627,Z2378⟩,⟨⟨Z531,Z3483,Z531,Z531⟩,⟨Z1164,Z4019,Z1164,Z1164⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3654,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4087 u60 60),Z1375,Z1375⟩,(R u70 Z1950 70),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2918 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3888,Z899,Z899⟩,Z1537,Z2224⟩,⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R Z1025 u5 5),Z3964,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),(R u63 Z2399 63)⟩,⟨⟨Z567,Z3521,Z567,Z567⟩,⟨Z1215,Z4036,Z1215,Z1215⟩,Z1820,Z2583⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4105,Z1406,Z1406⟩,(R u71 Z1994 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3910,Z929,Z929⟩,Z1572,(R Z2297 u61 61)⟩,⟨⟨Z468,Z3386,Z468,Z468⟩,⟨(R u70 Z1089 70),Z3982,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2439⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨Z1291,Z4053,Z1291,Z1291⟩,(R Z1851 u108 108),Z2630⟩,⟨⟨Z775,Z3758,Z775,Z775⟩,⟨Z1422,Z4123,Z1422,Z1422⟩,Z2045,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2853 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1482,(R Z4145 u62 62),Z1482,Z1482⟩,Z2126⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u63 (R Z3236 u59 59) 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z975,(R Z3931 u56 56),Z975,Z975⟩,Z1612,Z2360⟩,⟨⟨Z507,Z3439,Z507,Z507⟩,⟨(R u71 Z1139 71),Z4004,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R Z2484 u108 108)⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),(R Z4074 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3861,Z878,Z878⟩,Z1518,Z2181⟩,⟨⟨(R u1 Z383 1),(R Z3314 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3950,Z998,Z998⟩,Z1633,Z2384⟩,⟨⟨Z537,Z3498,Z537,Z537⟩,⟨(R Z1187 u56 56),Z4023,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1780,Z2551⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4092,Z1380,Z1380⟩,(R u7 Z1962 7),Z2701⟩⟩,⟨⟨⟨Z187,(R (R (R u57 Z2929 57) u59 59) u61 61),Z187,Z187⟩,⟨Z905,Z3897,Z905,Z905⟩,(R u63 Z1543 63),Z2230⟩,⟨⟨Z443,Z3337,Z443,Z443⟩,⟨(R Z1055 u69 69),Z3968,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨(R Z576 u108 108),Z3534,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1226 57),Z4040,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1824,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z749,Z3721,Z749,Z749⟩,⟨Z1410,(R Z4109 u56 56),Z1410,Z1410⟩,(R u71 Z2002 71),Z2759⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3914,Z939,Z939⟩,(R Z1586 u127 127),(R Z2302 u61 61)⟩,⟨⟨Z474,Z3408,Z474,Z474⟩,⟨(R u70 Z1099 70),Z3986,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2451⟩,⟨⟨Z618,Z3578,Z618,Z618⟩,⟨Z1295,Z4057,Z1295,Z1295⟩,Z1866,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z784,Z3763,Z784,Z784⟩,⟨Z1428,Z4127,Z1428,Z1428⟩,Z2054,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3817,Z849,Z849⟩,⟨Z1487,(R Z4150 u60 60),Z1487,Z1487⟩,Z2140⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3290 u56 56) u60 60) u62 62),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z979,(R Z3935 u62 62),Z979,Z979⟩,Z1617,Z2367⟩,⟨⟨Z516,Z3446,Z516,Z516⟩,⟨(R u71 Z1148 71),(R Z4009 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1757,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z674 70),Z3632,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1354,Z4079,Z1354,Z1354⟩,(R u70 Z1935 70),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3880,Z886,Z886⟩,Z1523,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z3954,Z1002,Z1002⟩,Z1637,(R u63 Z2388 63)⟩,⟨⟨Z551,Z3508,Z551,Z551⟩,⟨Z1198,Z4027,Z1198,Z1198⟩,Z1795,Z2561⟩,⟨⟨(R u71 Z717 71),Z3689,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4096,Z1387,Z1387⟩,(R u7 Z1971 7),Z2707⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z2972 u60 60) u62 62),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z913,Z3902,Z913,Z913⟩,(R u63 Z1547 63),Z2238⟩,⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R u6 Z1063 6),(R Z3972 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,Z2419⟩,⟨⟨Z580,Z3548,Z580,Z580⟩,⟨(R u57 Z1234 57),(R Z4044 u56 56),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,Z2607⟩,⟨⟨Z758,Z3735,Z758,Z758⟩,⟨Z1414,Z4114,Z1414,Z1414⟩,Z2011,Z2780⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3187 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z948,Z3918,Z948,Z948⟩,Z1591,(R Z2324 u105 105)⟩,⟨⟨Z480,Z3417,Z480,Z480⟩,⟨Z1105,Z3990,Z1105,Z1105⟩,Z1730,Z2460⟩,⟨⟨(R Z630 u69 69),Z3591,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,(R Z4061 u62 62),Z1312,Z1312⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨Z790,Z3776,Z790,Z790⟩,⟨Z1439,Z4132,Z1439,Z1439⟩,(R u57 Z2067 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2890,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3835,Z860,Z860⟩,⟨(R Z1506 u62 62),(R Z4155 u60 60),(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3304,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z984,Z3942,Z984,Z984⟩,Z1623,Z2372⟩,⟨⟨Z525,Z3470,Z525,Z525⟩,⟨(R u71 Z1155 71),Z4015,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1768,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨(R (R Z1371 u89 89) u123 123),Z4083,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3884,Z895,Z895⟩,Z1531,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨Z1009,Z3959,Z1009,Z1009⟩,(R u1 Z1644 1),(R u63 Z2394 63)⟩,⟨⟨Z556,Z3514,Z556,Z556⟩,⟨Z1207,Z4032,Z1207,Z1207⟩,Z1800,Z2565⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,(R Z4100 u62 62),Z1402,Z1402⟩,(R u7 Z1978 7),Z2716⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3906,Z924,Z924⟩,Z1561,Z2283⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u6 Z1073 6),(R Z3976 u62 62),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,(R Z2434 u127 127)⟩,⟨⟨Z599,Z3566,Z599,Z599⟩,⟨Z1272,Z4049,Z1272,Z1272⟩,(R Z1847 u108 108),(R Z2619 u59 59)⟩,⟨⟨Z768,Z3741,Z768,Z768⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,(R Z2035 u56 56),Z2784⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 Z3194 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z954,Z3922,Z954,Z954⟩,Z1601,Z2333⟩,⟨⟨Z493,Z3424,Z493,Z493⟩,⟨(R u7 Z1118 7),Z3995,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,Z2465⟩,⟨⟨(R u6 Z641 6),Z3596,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4066,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1904 u69 69),Z2674⟩,⟨⟨(R u1 Z800 1),Z3783,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1449,(R Z4136 u56 56),Z1449,Z1449⟩,(R u57 Z2076 57),(R u63 Z2820 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2836,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3791,Z814,Z814⟩,⟨(R Z1454 u61 61),Z4142,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2117⟩,⟨⟨(R u71 Z311 71),(R u63 (R (R Z3233 u59 59) u61 61) 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z970,Z3927,Z970,Z970⟩,Z1609,Z2356⟩,⟨⟨Z503,Z3434,Z503,Z503⟩,⟨(R u7 Z1129 7),Z4001,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2477⟩,⟨⟨(R u6 Z653 6),Z3615,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1339,Z4071,Z1339,Z1339⟩,(R u6 Z1915 6),Z2679⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3847,Z873,Z873⟩,⟨Z1514,(R (R Z4162 u56 56) u60 60),Z1514,Z1514⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u1 Z377 1),Z3309,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z992,Z3947,Z992,Z992⟩,Z1628,Z2379⟩,⟨⟨Z532,Z3486,Z532,Z532⟩,⟨Z1168,Z4020,Z1168,Z1168⟩,Z1775,Z2511⟩,⟨⟨(R u7 Z697 7),Z3656,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1376,(R Z4088 u62 62),Z1376,Z1376⟩,(R u70 Z1951 70),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3891,Z900,Z900⟩,(R u63 Z1538 63),Z2225⟩,⟨⟨Z437,Z3331,Z437,Z437⟩,⟨(R Z1027 u5 5),Z3965,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1659 1),(R u63 Z2401 63)⟩,⟨⟨Z570,Z3522,Z570,Z570⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1821,Z2586⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,⟨Z1407,Z4106,Z1407,Z1407⟩,(R u71 Z1997 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3911,Z931,Z931⟩,(R Z1582 u127 127),(R Z2299 u61 61)⟩,⟨⟨Z469,Z3388,Z469,Z469⟩,⟨(R u70 Z1091 70),Z3983,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,Z2444⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨Z1292,Z4054,Z1292,Z1292⟩,Z1852,Z2639⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,⟨Z1425,Z4124,Z1425,Z1425⟩,Z2048,Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2854 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3805,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1483,Z4147,Z1483,Z1483⟩,Z2136⟩,⟨⟨Z315,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z315,Z315⟩,⟨Z976,(R Z3932 u56 56),Z976,Z976⟩,Z1613,Z2361⟩,⟨⟨Z510,Z3441,Z510,Z510⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2485⟩,⟨⟨(R u70 Z668 70),Z3625,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),(R Z4075 u62 62),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3866,Z880,Z880⟩,Z1519,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z385 1),(R Z3315 u127 127),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z999,Z3951,Z999,Z999⟩,Z1634,(R u63 Z2385 63)⟩,⟨⟨Z540,Z3500,Z540,Z540⟩,⟨Z1193,Z4024,Z1193,Z1193⟩,Z1786,Z2552⟩,⟨⟨(R u7 Z704 7),Z3665,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1381,Z4093,Z1381,Z1381⟩,(R u7 Z1965 7),Z2703⟩⟩,⟨⟨⟨Z188,(R u57 Z2954 57),Z188,Z188⟩,⟨Z907,Z3899,Z907,Z907⟩,(R u63 Z1544 63),Z2232⟩,⟨⟨Z446,Z3339,Z446,Z446⟩,⟨(R Z1056 u69 69),Z3969,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R Z577 u108 108),Z3543,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1229 57),Z4041,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1825,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z751,Z3722,Z751,Z751⟩,⟨Z1411,(R Z4110 u60 60),Z1411,Z1411⟩,(R u71 Z2003 71),Z2760⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3915,Z942,Z942⟩,Z1587,(R u125 Z2305 125)⟩,⟨⟨Z475,Z3412,Z475,Z475⟩,⟨(R u70 Z1100 70),Z3987,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2456⟩,⟨⟨Z619,Z3579,Z619,Z619⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,Z1869,(R Z2645 u123 123)⟩,⟨⟨Z786,Z3764,Z786,Z786⟩,⟨Z1430,(R Z4128 u56 56),Z1430,Z1430⟩,Z2059,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2887,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3823,Z854,Z854⟩,⟨Z1492,(R Z4151 u62 62),Z1492,Z1492⟩,Z2141⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3301,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z981,(R Z3936 u62 62),Z981,Z981⟩,Z1618,Z2368⟩,⟨⟨Z519,Z3458,Z519,Z519⟩,⟨(R u71 Z1150 71),(R Z4010 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1758,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1356,Z4080,Z1356,Z1356⟩,(R u70 Z1938 70),Z2687⟩⟩,⟨⟨⟨Z88,Z2907,Z88,Z88⟩,⟨Z889,Z3881,Z889,Z889⟩,Z1525,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3956,Z1003,Z1003⟩,Z1638,(R u63 Z2390 63)⟩,⟨⟨Z552,Z3509,Z552,Z552⟩,⟨Z1200,(R Z4028 u56 56),Z1200,Z1200⟩,Z1796,Z2562⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4097,Z1389,Z1389⟩,(R u7 Z1974 7),Z2710⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3096,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z916,Z3903,Z916,Z916⟩,(R u63 Z1549 63),Z2241⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u6 Z1067 6),(R Z3973 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2421⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨(R u57 Z1235 57),(R Z4045 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,(R Z2615 u59 59)⟩,⟨⟨Z760,Z3737,Z760,Z760⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,Z2016,Z2781⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 Z3188 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z950,Z3919,Z950,Z950⟩,Z1595,Z2329⟩,⟨⟨Z481,Z3418,Z481,Z481⟩,⟨Z1110,Z3992,Z1110,Z1110⟩,Z1731,Z2461⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4063,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2651⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,⟨Z1440,Z4133,Z1440,Z1440⟩,(R u57 Z2070 57),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2891,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3837,Z863,Z863⟩,⟨Z1508,(R Z4156 u62 62),Z1508,Z1508⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨Z368,Z3305,Z368,Z368⟩,⟨Z985,Z3943,Z985,Z985⟩,Z1624,Z2374⟩,⟨⟨Z526,Z3472,Z526,Z526⟩,⟨(R u71 Z1156 71),Z4016,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),Z4084,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2911,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3885,Z896,Z896⟩,Z1534,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨Z425,Z3324,Z425,Z425⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,(R u1 Z1650 1),Z2395⟩,⟨⟨Z559,Z3515,Z559,Z559⟩,⟨Z1210,Z4033,Z1210,Z1210⟩,Z1801,Z2566⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4102,Z1403,Z1403⟩,(R u71 Z1988 71),Z2719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3907,Z925,Z925⟩,Z1565,Z2285⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u6 Z1076 6),Z3979,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2435⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4050,Z1274,Z1274⟩,Z1848,(R Z2620 u59 59)⟩,⟨⟨Z769,Z3754,Z769,Z769⟩,⟨Z1419,(R Z4119 u56 56),Z1419,Z1419⟩,Z2038,Z2787⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z957,Z3923,Z957,Z957⟩,Z1602,Z2334⟩,⟨⟨Z495,Z3425,Z495,Z495⟩,⟨(R u7 Z1120 7),Z3996,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,Z2469⟩,⟨⟨(R u6 Z642 6),Z3598,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4067,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,Z2675⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1450 u61 61),(R Z4137 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2078 57),(R u63 Z2821 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2838,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1475 u89 89),(R Z4143 u56 56),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2122⟩,⟨⟨(R u71 Z312 71),(R u63 (R (R Z3234 u59 59) u61 61) 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z972,Z3928,Z972,Z972⟩,Z1610,Z2357⟩,⟨⟨Z504,Z3436,Z504,Z504⟩,⟨(R u7 Z1130 7),Z4002,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1747,(R Z2482 u108 108)⟩,⟨⟨Z656,Z3616,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4072,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3849,Z875,Z875⟩,⟨Z1516,(R (R Z4163 u56 56) u62 62),Z1516,Z1516⟩,Z2170⟩,⟨⟨(R u1 Z379 1),Z3310,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z993,Z3948,Z993,Z993⟩,Z1629,Z2382⟩,⟨⟨Z533,Z3488,Z533,Z533⟩,⟨Z1174,Z4021,Z1174,Z1174⟩,Z1777,Z2541⟩,⟨⟨(R u7 Z700 7),Z3658,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1377,Z4090,Z1377,Z1377⟩,Z1952,Z2698⟩⟩,⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z902,Z3895,Z902,Z902⟩,Z1540,Z2227⟩,⟨⟨Z440,Z3333,Z440,Z440⟩,⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2404⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1822,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z745,Z3718,Z745,Z745⟩,⟨Z1408,Z4107,Z1408,Z1408⟩,(R u71 Z1999 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z3912,Z933,Z933⟩,(R Z1583 u127 127),(R Z2300 u61 61)⟩,⟨⟨Z472,Z3390,Z472,Z472⟩,⟨(R u70 Z1095 70),Z3984,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2449⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨Z1293,Z4055,Z1293,Z1293⟩,Z1854,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z778,Z3760,Z778,Z778⟩,⟨Z1426,Z4125,Z1426,Z1426⟩,Z2049,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2856 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3806,Z845,Z845⟩,⟨Z1484,Z4148,Z1484,Z1484⟩,Z2138⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3264,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z977,(R Z3933 u60 60),Z977,Z977⟩,Z1614,Z2362⟩,⟨⟨Z512,Z3443,Z512,Z512⟩,⟨(R u71 Z1144 71),(R Z4007 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3627,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4077,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3868,Z882,Z882⟩,Z1520,(R Z2193 u59 59)⟩,⟨⟨Z391,Z3317,Z391,Z391⟩,⟨Z1000,Z3952,Z1000,Z1000⟩,Z1635,Z2386⟩,⟨⟨Z548,Z3501,Z548,Z548⟩,⟨Z1194,Z4025,Z1194,Z1194⟩,Z1789,Z2554⟩,⟨⟨Z709,Z3666,Z709,Z709⟩,⟨Z1383,Z4094,Z1383,Z1383⟩,(R u7 Z1967 7),Z2704⟩⟩,⟨⟨⟨Z189,(R u57 Z2955 57),Z189,Z189⟩,⟨Z909,Z3900,Z909,Z909⟩,Z1545,Z2234⟩,⟨⟨Z448,Z3341,Z448,Z448⟩,⟨Z1057,Z3970,Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨(R Z578 u108 108),Z3545,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1231 57),Z4042,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨Z752,Z3724,Z752,Z752⟩,⟨Z1412,(R Z4111 u62 62),Z1412,Z1412⟩,(R u71 Z2004 71),(R (R Z2777 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u125 Z3155 125) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3916,Z945,Z945⟩,Z1589,(R u125 Z2312 125)⟩,⟨⟨Z477,Z3413,Z477,Z477⟩,⟨(R u70 Z1102 70),Z3988,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2458⟩,⟨⟨(R Z627 u69 69),Z3581,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,(R Z4059 u56 56),Z1307,Z1307⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z787,Z3774,Z787,Z787⟩,⟨Z1431,(R Z4129 u60 60),Z1431,Z1431⟩,Z2060,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3830,Z856,Z856⟩,⟨Z1493,Z4153,Z1493,Z1493⟩,Z2142⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3302,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z982,Z3940,Z982,Z982⟩,Z1619,Z2369⟩,⟨⟨Z521,Z3467,Z521,Z521⟩,⟨(R u71 Z1152 71),(R Z4011 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4081,Z1365,Z1365⟩,(R u70 Z1940 70),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3882,Z892,Z892⟩,Z1526,Z2214⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3321,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1004,Z3957,Z1004,Z1004⟩,Z1639,(R u63 Z2392 63)⟩,⟨⟨Z553,Z3510,Z553,Z553⟩,⟨Z1202,(R Z4029 u60 60),Z1202,Z1202⟩,Z1798,Z2563⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1392,(R Z4098 u56 56),Z1392,Z1392⟩,(R u7 Z1976 7),Z2712⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z919,Z3904,Z919,Z919⟩,(R u63 Z1550 63),Z2276⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u6 Z1069 6),(R Z3974 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,(R Z2432 u127 127)⟩,⟨⟨Z593,Z3563,Z593,Z593⟩,⟨Z1269,(R Z4046 u62 62),Z1269,Z1269⟩,Z1841,(R Z2616 u59 59)⟩,⟨⟨Z761,Z3738,Z761,Z761⟩,⟨Z1416,Z4116,Z1416,Z1416⟩,Z2022,Z2782⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3192 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z3920,Z951,Z951⟩,Z1596,Z2330⟩,⟨⟨Z484,Z3420,Z484,Z484⟩,⟨(R u7 Z1113 7),Z3993,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2463⟩,⟨⟨(R u6 Z635 6),Z3594,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4064,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2657⟩,⟨⟨(R u1 Z795 1),Z3780,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,Z4134,Z1442,Z1442⟩,(R u57 Z2072 57),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2892,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3839,Z866,Z866⟩,⟨Z1511,(R Z4158 u56 56),Z1511,Z1511⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3306,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z986,Z3944,Z986,Z986⟩,Z1625,Z2376⟩,⟨⟨Z527,Z3479,Z527,Z527⟩,⟨Z1158,Z4017,Z1158,Z1158⟩,Z1772,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3652,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),Z4085,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2916 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3886,Z897,Z897⟩,Z1535,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨Z431,Z3325,Z431,Z431⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,(R u1 Z1653 1),(R u63 Z2396 63)⟩,⟨⟨Z564,Z3517,Z564,Z564⟩,⟨Z1212,Z4034,Z1212,Z1212⟩,Z1803,Z2567⟩,⟨⟨(R u71 Z729 71),Z3712,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4103,Z1404,Z1404⟩,(R u71 Z1991 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3103 u108 108) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3908,Z926,Z926⟩,Z1566,Z2289⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u6 Z1077 6),Z3980,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2436⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1289,Z4051,Z1289,Z1289⟩,(R Z1849 u108 108),Z2626⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,⟨Z1420,(R Z4120 u60 60),Z1420,Z1420⟩,Z2040,Z2788⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3200,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z958,Z3924,Z958,Z958⟩,Z1603,Z2336⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,⟨(R u7 Z1122 7),Z3997,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,Z2470⟩,⟨⟨(R u6 Z644 6),Z3602,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,Z4068,Z1322,Z1322⟩,(R u6 Z1909 6),Z2676⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1451 u61 61),(R Z4138 u62 62),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2080 57),(R u63 Z2823 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3801,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,(R Z4144 u60 60),Z1481,Z1481⟩,Z2124⟩,⟨⟨(R u71 Z313 71),(R u63 (R Z3235 u61 61) 63),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z973,Z3930,Z973,Z973⟩,Z1611,Z2358⟩,⟨⟨Z506,Z3437,Z506,Z506⟩,⟨Z1132,Z4003,Z1132,Z1132⟩,Z1748,(R Z2483 u108 108)⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),(R Z4073 u56 56),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1920 6),Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3854,Z876,Z876⟩,⟨Z1517,(R (R Z4165 u60 60) u62 62),Z1517,Z1517⟩,Z2177⟩,⟨⟨(R u1 Z382 1),(R Z3313 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z995,Z3949,Z995,Z995⟩,Z1630,Z2383⟩,⟨⟨Z534,Z3491,Z534,Z534⟩,⟨(R Z1186 u56 56),Z4022,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1778,Z2547⟩,⟨⟨(R u7 Z701 7),Z3661,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4091,Z1378,Z1378⟩,Z1958,Z2700⟩⟩,⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z903,Z3896,Z903,Z903⟩,(R u63 Z1541 63),Z2228⟩,⟨⟨Z442,Z3335,Z442,Z442⟩,⟨(R Z1054 u69 69),Z3967,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨(R Z575 u108 108),Z3531,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1225 57),Z4039,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1823,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z746,Z3719,Z746,Z746⟩,⟨Z1409,Z4108,Z1409,Z1409⟩,(R u71 Z2000 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3148 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3913,Z937,Z937⟩,(R Z1584 u127 127),(R Z2301 u61 61)⟩,⟨⟨Z473,Z3403,Z473,Z473⟩,⟨(R u70 Z1097 70),Z3985,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2450⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨Z1294,Z4056,Z1294,Z1294⟩,Z1860,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z781,Z3762,Z781,Z781⟩,⟨Z1427,Z4126,Z1427,Z1427⟩,Z2051,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2858 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3808,Z847,Z847⟩,⟨Z1486,(R Z4149 u56 56),Z1486,Z1486⟩,Z2139⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u63 Z3274 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z978,(R Z3934 u60 60),Z978,Z978⟩,Z1616,Z2366⟩,⟨⟨Z513,Z3445,Z513,Z513⟩,⟨(R u71 Z1146 71),(R Z4008 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R Z2487 u108 108)⟩,⟨⟨(R u70 Z673 70),Z3629,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1353,Z4078,Z1353,Z1353⟩,(R u6 Z1925 6),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3875,Z884,Z884⟩,Z1522,(R Z2194 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z3953,Z1001,Z1001⟩,Z1636,Z2387⟩,⟨⟨Z550,Z3503,Z550,Z550⟩,⟨Z1196,Z4026,Z1196,Z1196⟩,Z1794,Z2559⟩,⟨⟨(R u71 Z714 71),Z3670,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4095,Z1386,Z1386⟩,(R u7 Z1968 7),Z2706⟩⟩,⟨⟨⟨Z190,(R u57 Z2956 57),Z190,Z190⟩,⟨Z911,Z3901,Z911,Z911⟩,Z1546,Z2236⟩,⟨⟨Z450,Z3372,Z450,Z450⟩,⟨(R u6 Z1060 6),(R Z3971 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2415⟩,⟨⟨(R Z579 u108 108),Z3546,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1232 57),Z4043,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,Z2594⟩,⟨⟨Z755,Z3733,Z755,Z755⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,Z2005,(R (R Z2779 u56 56) u62 62)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 Z3186 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3917,Z947,Z947⟩,Z1590,(R u125 Z2318 125)⟩,⟨⟨Z478,Z3415,Z478,Z478⟩,⟨(R u70 Z1103 70),Z3989,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2459⟩,⟨⟨(R Z628 u69 69),Z3589,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,(R Z4060 u60 60),Z1309,Z1309⟩,Z1886,Z2647⟩,⟨⟨Z789,Z3775,Z789,Z789⟩,⟨Z1436,(R Z4130 u62 62),Z1436,Z1436⟩,Z2061,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2889,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3833,Z858,Z858⟩,⟨(R Z1505 u62 62),(R Z4154 u56 56),(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2143⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3303,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z983,Z3941,Z983,Z983⟩,Z1620,Z2371⟩,⟨⟨Z522,Z3469,Z522,Z522⟩,⟨(R u71 Z1153 71),(R Z4012 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z679 70),Z3642,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4082,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3883,Z894,Z894⟩,Z1528,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨Z421,Z3322,Z421,Z421⟩,⟨Z1008,Z3958,Z1008,Z1008⟩,Z1640,Z2393⟩,⟨⟨Z554,Z3512,Z554,Z554⟩,⟨Z1204,(R Z4030 u62 62),Z1204,Z1204⟩,Z1799,Z2564⟩,⟨⟨(R u71 Z723 71),Z3707,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1399 u60 60),(R Z4099 u60 60),(R Z1399 u60 60),(R Z1399 u60 60)⟩,(R u7 Z1977 7),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3100 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3905,Z921,Z921⟩,(R u63 Z1553 63),Z2280⟩,⟨⟨Z457,Z3378,Z457,Z457⟩,⟨(R u6 Z1071 6),(R Z3975 u62 62),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R Z2433 u127 127)⟩,⟨⟨Z596,Z3564,Z596,Z596⟩,⟨Z1271,Z4048,Z1271,Z1271⟩,(R Z1846 u108 108),(R Z2618 u59 59)⟩,⟨⟨Z763,Z3739,Z763,Z763⟩,⟨Z1417,Z4117,Z1417,Z1417⟩,(R Z2034 u56 56),Z2783⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3193 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z952,Z3921,Z952,Z952⟩,Z1597,Z2331⟩,⟨⟨Z490,Z3422,Z490,Z490⟩,⟨(R u7 Z1116 7),Z3994,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2464⟩,⟨⟨(R u6 Z638 6),Z3595,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4065,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2663⟩,⟨⟨(R u1 Z798 1),Z3782,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1445,Z4135,Z1445,Z1445⟩,(R u57 Z2074 57),Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2893,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3840,Z868,Z868⟩,⟨Z1512,(R Z4159 u60 60),Z1512,Z1512⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u1 Z373 1),Z3307,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z987,Z3945,Z987,Z987⟩,Z1626,Z2377⟩,⟨⟨Z528,Z3481,Z528,Z528⟩,⟨Z1163,Z4018,Z1163,Z1163⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3653,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4086 u56 56),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2917 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3887,Z898,Z898⟩,Z1536,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z433,Z3327,Z433,Z433⟩,⟨Z1022,Z3962,Z1022,Z1022⟩,(R u1 Z1655 1),(R u63 Z2398 63)⟩,⟨⟨Z565,Z3519,Z565,Z565⟩,⟨Z1213,Z4035,Z1213,Z1213⟩,Z1806,Z2579⟩,⟨⟨(R u71 Z730 71),Z3713,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4104,Z1405,Z1405⟩,(R u71 Z1993 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3104 u108 108) u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3909,Z928,Z928⟩,Z1571,Z2294⟩,⟨⟨Z466,Z3385,Z466,Z466⟩,⟨Z1079,Z3981,Z1079,Z1079⟩,Z1710,Z2437⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,⟨Z1290,Z4052,Z1290,Z1290⟩,(R Z1850 u108 108),Z2627⟩,⟨⟨Z772,Z3757,Z772,Z772⟩,⟨Z1421,(R Z4121 u62 62),Z1421,Z1421⟩,Z2043,Z2790⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3210 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z960,Z3925,Z960,Z960⟩,Z1607,Z2340⟩,⟨⟨Z500,Z3432,Z500,Z500⟩,⟨(R u7 Z1126 7),Z3998,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,Z2471⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1328,Z4069,Z1328,Z1328⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨(R u1 Z809 1),Z3787,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R Z1452 u61 61),Z4140,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2081 57),(R u63 Z2824 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
