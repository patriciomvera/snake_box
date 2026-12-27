import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 123159932829786) (lf 57727112241161) (lf 57727112241161)) (lf 56629748359235) (lf 57731273498665)) (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 10330428900450345582600) (lf 12080021521) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 1540282755446259734) (lf 8523604031)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 69825498701911) (lf 3227943))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906183) (lf 1925227)) (node (node (lf 5570207763) (lf 15704342533) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 14966972619) (lf 131407344681134)) (node (node (lf 50031738740763) (lf 15301640209) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665754) (lf 104576584825607806998102042) (lf 3260675)) (node (node (lf 2885984291) (lf 12483084346) (lf 2885984291) (lf 2885984291)) (lf 106115557171361) (lf 123710025179345) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 1966206) (lf 129205167038635) (lf 129205167038635)) (lf 12175328513094859710530) (lf 129758144315562)) (node (node (lf 46732801187861) (lf 12080701492) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 68725718605901) (lf 3293453)) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (lf 97322144410151951708749891) (lf 7181492323) (lf 3309887))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 6241755211) (lf 132507057873069)) (node (node (lf 47830433718291) (lf 835591) (lf 47830433718291) (lf 47830433718291)) (lf 1515671) (lf 1531274456545771588) (lf 8255266907)) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 139103053766813) (lf 3424537)) (node (node (lf 8412526040113556504708) (lf 125358553464916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111478853827) (lf 128108474179749) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 16107913306) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 66527500738633)) (node (node (lf 139273) (lf 14227767301) (lf 139273) (lf 139273)) (lf 11745452199) (lf 5436465227) (lf 61030076833871)) (node (node (lf 101715631349909) (lf 12885426193) (lf 101715631349909) (lf 101715631349909)) (lf 12416622745) (lf 119311307448473) (lf 8523849793)) (node (node (lf 87046201075363972919820304) (lf 128654940913716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691405487) (lf 69825364451407) (lf 3457321))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 15301853284) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668971721) (lf 59930565173291)) (node (node (lf 5570256915) (lf 983045) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 16040845519) (lf 132507192074449)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 122610245001371) (lf 3449251)) (node (node (lf 6644129827) (lf 138550948364346) (lf 6644129827) (lf 6644129827)) (lf 869299194305118384) (lf 123709890961569) (lf 3506485))) (node (node (node (lf 6198790635083801870468) (lf 3539315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 117108257235091) (lf 13422362631) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782356) (lf 5704933443) (lf 811059)) (node (node (lf 6241624093) (lf 10201251864) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 68725718556749) (lf 3244303)) (node (node (lf 95119098552483) (lf 119860189937736) (lf 95119098552483) (lf 95119098552483)) (lf 1613893) (lf 7181459491) (lf 3178821))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 12685025453) (lf 7315529805) (lf 139104127639757)) (node (node (lf 10268893331) (lf 1966087) (lf 10268893331) (lf 10268893331)) (lf 1368215) (lf 1531274456545656852) (lf 8389501021)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 139103322218701) (lf 3244315)) (node (node (lf 56628003282983) (lf 14228062292) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 129757741613220) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 125359358771296) (lf 128104447402149) (lf 128104447402149)) (lf 113263053914246) (lf 132506789388489)) (node (node (lf 1187977) (lf 14630469637) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 6375989323) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 14227767313) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 123159866572952) (lf 8389599329)) (node (node (lf 106113677893785) (lf 12080627764) (lf 106113677893785) (lf 106113677893785)) (lf 12819325103) (lf 105785658228184424664121374) (lf 3195179))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 16912449638) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 109412288167125515646877738)) (node (node (lf 84672462880915) (lf 1032197) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 114912858317001) (lf 132507057660081)) (node (node (lf 120409073885339) (lf 983057) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 120960977551514) (lf 3383707)) (node (node (lf 11476983971) (lf 12885606464) (lf 11476983971) (lf 11476983971)) (lf 869298094524989600) (lf 1013431976714764448) (lf 3359035))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 1053944579064422562) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 704519) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 5839151123) (lf 206716307046456)) (node (node (lf 14832345243) (lf 16107372568) (lf 14832345243) (lf 14832345243)) (lf 95509714830349899919622172) (lf 123709890978005) (lf 3195157)) (node (node (lf 125906229436579) (lf 128656283091016) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 57731139018789) (lf 3162439))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 14027432139) (lf 132507057823917)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 120960776315076) (lf 139104127525053)) (node (node (lf 12819112095) (lf 11275272232) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 8265136760400524181660) (lf 3211553)) (node (node (lf 11745435815) (lf 15033172054) (lf 11745435815) (lf 11745435815)) (lf 125908377247941) (lf 13208364209916567371814) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 15033368672) (lf 128104984289445) (lf 128104984289445)) (lf 12101532526851584983048) (lf 131957033566408)) (node (node (lf 1204243) (lf 15301640197) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 14027448523) (lf 132507192090799)) (node (node (lf 1269787) (lf 14630469649) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 104576584825608357357961290) (lf 3187075)) (node (node (lf 7084274890716363292816) (lf 12482953274) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421873) (lf 122610177917086) (lf 3211569))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 58829979623499) (lf 131407411765419)) (node (node (lf 46732801122323) (lf 10201653272) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 1032209) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 53332555816989) (lf 3178765)) (node (node (lf 55528088969251) (lf 12885737536) (lf 55528088969251) (lf 55528088969251)) (lf 5570601027) (lf 6913040483) (lf 3522875))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 981897982156300482) (lf 13429788191944442740780)) (node (node (lf 6641530511650192507012) (lf 15033171975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366442524820) (lf 51132995625029) (lf 8389615675)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 139101174472891) (lf 121510733455565) (lf 3227927)) (node (node (lf 125906229502117) (lf 13422805064) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 13134550210374361710628) (lf 3457353))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 14027432133) (lf 139104127590573)) (node (node (lf 10330320810210796666888) (lf 10200743953) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 66524279119897) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 14966579355) (lf 105565196386356) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1826911) (lf 3522851)) (node (node (lf 31338833174565) (lf 1966166) (lf 31338833174565) (lf 31338833174565)) (lf 8412670172895966150788) (lf 13208364209366475784230) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 125358956118106) (lf 31338833158153) (lf 31338833158153)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 1695919) (lf 12885426181) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 88520954929301) (lf 12080783412) (lf 88520954929301) (lf 88520954929301)) (lf 11511308769138242289688) (lf 12617996332616565440534) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (lf 11732417495893935505438) (lf 52232909938767) (lf 3309863))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 16107995236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035269) (lf 61030211084363)) (node (node (lf 1812127763) (lf 15704563818) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 16040714443) (lf 132507192107241)) (node (node (lf 50031738707987) (lf 15302008932) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550600218) (lf 122610379350219) (lf 3326211)) (node (node (lf 6644080675) (lf 128655343566906) (lf 6644080675) (lf 6644080675)) (lf 106115557105825) (lf 123710025179297) (lf 3391797))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 16912449656) (lf 102816082649251) (lf 102816082649251)) (lf 12175328519692063703115) (lf 130857655943338)) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 8855446076609906966672) (lf 1007699)) (node (node (lf 1946378261) (lf 105563317338136) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 68725718605853) (lf 3326221)) (node (node (lf 55528894341157) (lf 12885934144) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 6913024067) (lf 3350935))) (node (node (node (lf 1679533) (lf 3473789) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 7315497035) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 1106022) (lf 47830836387863) (lf 47830836387863)) (lf 12819161239) (lf 1531274456545771540) (lf 8255266875)) (node (node (lf 2080595991) (lf 11274993704) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 123709890928845) (lf 3490073)) (node (node (lf 8412526040113757855876) (lf 14227914836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907571876035) (lf 129757943210180) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 14630715482) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 66527500738601)) (node (node (lf 270353) (lf 14228168788) (lf 270353) (lf 270353)) (lf 12819226795) (lf 5436465223) (lf 61030076833839)) (node (node (lf 119307817394325) (lf 12886089792) (lf 119307817394325) (lf 119307817394325)) (lf 12953526441) (lf 123709622395033) (lf 8523817057)) (node (node (lf 106113677910169) (lf 16107601972) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 69825364451359) (lf 3506473))) (node (node (node (lf 1613957) (lf 3506535) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 15704342630) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 59930564976683)) (node (node (lf 10134659219) (lf 1089656) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 8781650092566125297862) (lf 132507192074417)) (node (node (lf 120407194837147) (lf 15704662122) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 122060556427466) (lf 3482023)) (node (node (lf 87650737709102135901454371) (lf 12483280954) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305118368) (lf 123709890896033) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 120410282221763) (lf 59930565189677)) (node (node (lf 99516339626131) (lf 13422878792) (lf 99516339626131) (lf 99516339626131)) (lf 11363446580124630417428) (lf 5704933395) (lf 679987)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 68725718556701) (lf 3260687)) (node (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (lf 46734143692867) (lf 1876069) (lf 3195205))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 15906250925) (lf 6241755205) (lf 139104127639725)) (node (node (lf 10671562903) (lf 1966215) (lf 10671562903) (lf 10671562903)) (lf 104465954029718) (lf 121510599237781) (lf 8389500989)) (node (node (lf 6375858207) (lf 11275124776) (lf 6375858207) (lf 6375858207)) (lf 139101174472877) (lf 139103322218653) (lf 3277083)) (node (node (lf 10846892702916925472774) (lf 138552693194836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747322053) (lf 1062977070777794724) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 15033221216) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 132506789388457)) (node (node (lf 1319057) (lf 14630821978) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 7449731143) (lf 69826438291503)) (node (node (lf 7969822186296669536392) (lf 14228267092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 1794139) (lf 8389599297)) (node (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (lf 12819325087) (lf 123710025195727) (lf 3244331))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 1032294) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 109412288176132714901618730)) (node (node (lf 1220629) (lf 1089662) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 123709085573321) (lf 132506789224625)) (node (node (lf 102815008776339) (lf 1187960) (lf 102815008776339) (lf 102815008776339)) (lf 103366643761306) (lf 122060489179290) (lf 3178761)) (node (node (lf 93469629776035) (lf 119859653066816) (lf 93469629776035) (lf 93469629776035)) (lf 1597507) (lf 1013431976714698912) (lf 3391803))) (node (node (node (lf 630801) (lf 3473785) (lf 630801) (lf 630801)) (lf 1417261) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 1106006) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 6107586627) (lf 8523849851)) (node (node (lf 10805813397) (lf 10201530392) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 123709890977997) (lf 3227925)) (node (node (lf 99517413531813) (lf 16107765832) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 13758980293) (lf 139104396091597)) (node (node (lf 13745439023113) (lf 16912539772) (lf 13745439023113) (lf 13745439023113)) (lf 66524816023605) (lf 120960776315028) (lf 16980476124)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3244321)) (node (node (lf 11745419427) (lf 15301640278) (lf 11745419427) (lf 11745419427)) (lf 7822338331541218279556) (lf 108202919607636519910162470) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 138553498501216) (lf 128105521160357) (lf 128105521160357)) (lf 12101532530700077023240) (lf 131957033566376)) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 14966989007) (lf 131957436268750)) (node (node (lf 32437673631771) (lf 14630920282) (lf 32437673631771) (lf 32437673631771)) (lf 34638576115755) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 8264866511433774596240) (lf 119859250413626) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691421857) (lf 1843297) (lf 3244337))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 15704506474) (lf 129204361732267) (lf 129204361732267)) (lf 58829979639883) (lf 130857723322570)) (node (node (lf 29139004497941) (lf 11274616839) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286643) (lf 132505178579145) (lf 1085498367919390896)) (node (node (lf 837756402579759250) (lf 1187966) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026797) (lf 51133398294605) (lf 3195149)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (lf 6644342851) (lf 7181475939) (lf 3277117))) (node (node (node (lf 1417361) (lf 3375485) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 1053955576194228418) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 15033491552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101167217803412) (lf 51132995624981) (lf 8523833451)) (node (node (lf 14832345237) (lf 102265856147496) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 139103053766869) (lf 3277079)) (node (node (lf 6641602578041397330052) (lf 14227783764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 13134568224772871192612) (lf 3490121))) (node (node (node (lf 1433735) (lf 12080021509) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 14832771277) (lf 9298240007368016167116)) (node (node (lf 10330428900450345598996) (lf 10201735192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953443865) (lf 1540282755446358086) (lf 139104060407996)) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 53332690034775) (lf 3178789)) (node (node (lf 22542605918217) (lf 983126) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172896167501956) (lf 1908841) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 14630568026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 927837191354318982) (lf 12885991488) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 119307280507029) (lf 12482723857) (lf 119307280507029) (lf 119307280507029)) (lf 12953526453) (lf 123709622493385) (lf 8523849849)) (node (node (lf 35736342749209) (lf 125356405981236) (lf 35736342749209) (lf 35736342749209)) (lf 11732696719620923834398) (lf 69825364451415) (lf 3375401))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 15301804132) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455598217) (lf 61030211084331)) (node (node (lf 3422740499) (lf 1966085) (lf 3422740499) (lf 3422740499)) (lf 106114751766697) (lf 14966972615) (lf 132507192107217)) (node (node (lf 10404224882845128286226) (lf 835601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178115550791936065562) (lf 122610379350171) (lf 3350935)) (node (node (lf 2886000675) (lf 16107651130) (lf 2886000675) (lf 2886000675)) (lf 106115288670369) (lf 123710025113761) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3473779) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 1032312) (lf 129204361715875) (lf 129204361715875)) (lf 113813212455107) (lf 1941613)) (node (node (lf 83418980732527781374738436) (lf 12885426183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339638464533) (lf 5839167571) (lf 1007667)) (node (node (lf 6241394717) (lf 109961363914776) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 68725987057749) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 116561655005256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13624713411) (lf 6913024035) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3359103) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 5436448837) (lf 130307900350669)) (node (node (lf 47830836371475) (lf 15704342535) (lf 47830836371475) (lf 47830836371475)) (lf 1564839) (lf 1531270608053633044) (lf 8255135803)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 106115557138605) (lf 139103322218709) (lf 3522841)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 129757943210148) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 138553095848026) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 401425) (lf 704517) (lf 401425) (lf 401425)) (lf 16040452267) (lf 7449747535) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 13422362641) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 123159866671256) (lf 8523817025)) (node (node (lf 123705863954585) (lf 12080578612) (lf 123705863954585) (lf 123705863954585)) (lf 12953575599) (lf 69825364418639) (lf 3522857))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 1966182) (lf 58827026571307) (lf 58827026571307)) (lf 7969930299079227113608) (lf 109412288176133265261609034)) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1712209) (lf 132507191877809)) (node (node (lf 102814874558611) (lf 1966097) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 122060556427418) (lf 3514795)) (node (node (lf 11208532131) (lf 109964048269376) (lf 11208532131) (lf 11208532131)) (lf 869299194305052832) (lf 1013431976714764496) (lf 3178809))) (node (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 6107619411) (lf 1666398938913718322)) (node (node (lf 10537361557) (lf 125354526933016) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3293455)) (node (node (lf 125905424130211) (lf 125357748158536) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715075) (lf 59930162520133) (lf 3227973))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 12684992677) (lf 7315497029) (lf 139104396091621)) (node (node (lf 10671546515) (lf 983047) (lf 10671546515) (lf 10671546515)) (lf 1515577) (lf 119311307415701) (lf 8389369917)) (node (node (lf 86441664369572614550798358) (lf 128654135607336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 139103053717709) (lf 3522847)) (node (node (lf 96218610196643) (lf 14228111444) (lf 96218610196643) (lf 96218610196643)) (lf 125907840344261) (lf 56631493189671) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 128657893703776) (lf 128105521160359) (lf 128105521160359)) (lf 12101532530700077023300) (lf 128108474212521)) (node (node (lf 1450129) (lf 15033171973) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 7969822190145161576584) (lf 704529) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 51133398278171) (lf 8120967233)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 864796144299262110) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 16108044394) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 29138736029715) (lf 1187847) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 132505178595529) (lf 1085498367919587536)) (node (node (lf 120407194820755) (lf 16912449553) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 1810525) (lf 3211529)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 1013431976446263456) (lf 3440955))) (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 3020251173) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 117110136316053) (lf 14630469639) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 6107586579) (lf 8389615723)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 139103322218715) (lf 3277077)) (node (node (lf 125905692598437) (lf 13422755912) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 13134568226422340206660) (lf 3375433))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 14832738507) (lf 139104396091565)) (node (node (lf 31337759301653) (lf 1032199) (lf 31337759301653) (lf 31337759301653)) (lf 31339638497305) (lf 118761551593620) (lf 16980476092)) (node (node (lf 10671579287) (lf 11275321384) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3359011)) (node (node (lf 783718705347707014) (lf 835670) (lf 783718705347707014) (lf 783718705347707014)) (lf 8412634141899923931268) (lf 13208337187768711561254) (lf 3490133)))) (node (node (node (node (lf 73733) (lf 3457381) (lf 73733) (lf 73733)) (node (lf 128105521225897) (lf 15033417824) (lf 128105521225897) (lf 128105521225897)) (lf 12101532530700077006856) (lf 128108407095464)) (node (node (lf 1812111379) (lf 835589) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 16040730831) (lf 131957436268718)) (node (node (lf 32437539397651) (lf 15033171985) (lf 32437539397651) (lf 32437539397651)) (lf 32439015923739) (lf 104576584825608357357895706) (lf 3219847)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 123710025212113) (lf 3309873))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1966200) (lf 102815948431523) (lf 102815948431523)) (lf 58829979607107) (lf 130857723322538)) (node (node (lf 46731190542357) (lf 11275395112) (lf 46731190542357) (lf 46731190542357)) (lf 31339638579237) (lf 132506252353741) (lf 1085498367650955440)) (node (node (lf 981871590655615122) (lf 92369177608216) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026781) (lf 68725718605909) (lf 3244301)) (node (node (lf 29140078370853) (lf 16107700288) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 6778806339) (lf 3244351))) (node (node (node (lf 1679505) (lf 3391869) (lf 1679505) (lf 1679505)) (lf 90673421238059478307651620) (lf 1679437) (lf 139104396091627)) (node (node (lf 7822230220957683957892) (lf 15301640199) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 46734814781461) (lf 8523833435)) (node (node (lf 14832607389) (lf 105564391079976) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 121510733455517) (lf 3375385)) (node (node (lf 8412490009117514285188) (lf 119860995244116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681115943859833552900) (lf 13134568226422339960868) (lf 3162443))) (node (node (node (lf 1695879) (lf 12080685108) (lf 1695879) (lf 1695879)) (lf 3154468903) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 10330428896601853558792) (lf 11274616849) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023593) (lf 1540282755446358038) (lf 8523735135)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 69825498701915) (lf 3227941)) (node (node (lf 57727112241189) (lf 16912449622) (lf 57727112241189) (lf 57727112241189)) (lf 1630279) (lf 66527500755045) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 128657491050586) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 1187857) (lf 13422862408) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1695823) (lf 69826438324327)) (node (node (lf 88520954929289) (lf 12483436602) (lf 88520954929289) (lf 88520954929289)) (lf 12416622761) (lf 123709622493337) (lf 8523849825)) (node (node (lf 35736342732825) (lf 12080431156) (lf 35736342732825) (lf 35736342732825)) (lf 12953575611) (lf 52232909938719) (lf 3408169))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906181) (lf 59930565173323)) (node (node (lf 5570224147) (lf 1966213) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 16040714439) (lf 132507192107185)) (node (node (lf 10404368998033204142098) (lf 1187942) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124557991190806554) (lf 121510733373595) (lf 3416479)) (node (node (lf 3422871587) (lf 12483231802) (lf 3422871587) (lf 3422871587)) (lf 7121298999747529801888) (lf 123709890961617) (lf 3473717))) (node (node (node (lf 110512261243017) (lf 3506547) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 16912466044) (lf 129205167055019) (lf 129205167055019)) (lf 120410416455883) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 12886007872) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782372) (lf 6107603027) (lf 811091)) (node (node (lf 4093878293) (lf 116558433779736) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 53332555767837) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 13422477384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 111063963566275) (lf 7181459523) (lf 3490115))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 11879686309) (lf 6241787981) (lf 130307900350637)) (node (node (lf 10256524826167014998022) (lf 15704580202) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564823) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 123709890928797) (lf 3162395)) (node (node (lf 56627600613411) (lf 16107864148) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 127558718357668) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 14630764634) (lf 97318121824421) (lf 97318121824421)) (lf 113812943986883) (lf 66527500509225)) (node (node (lf 663569) (lf 1089622) (lf 663569) (lf 663569)) (lf 12819226791) (lf 5302214727) (lf 69826438324271)) (node (node (lf 6789122479188201341064) (lf 13422960712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 119311240331416) (lf 8523620417)) (node (node (lf 123708011454623) (lf 138550545711156) (lf 123708011454623) (lf 123708011454623)) (lf 12953575583) (lf 69825364418591) (lf 3162411))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 983142) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 109412288176133265261609002)) (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 12396644407632502292496) (lf 132507057856721)) (node (node (lf 120407060603027) (lf 1966225) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637210) (lf 999920078253801626) (lf 3547567)) (node (node (lf 11476967587) (lf 116561118134336) (lf 11476967587) (lf 11476967587)) (lf 869299194036617376) (lf 8302034753247350751392) (lf 3211577))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 1053944579064430763) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608667668) (lf 5839151171) (lf 8121032761)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (lf 95507501207548606221221916) (lf 105181121531399715726917660) (lf 3326223)) (node (node (lf 99517413499043) (lf 13422608456) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 647199) (lf 1089543) (lf 647199) (lf 647199)) (lf 15906218149) (lf 7315628109) (lf 132507057823949)) (node (node (lf 711652314142883974) (lf 1106040) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953542185) (lf 121510330671253) (lf 14020088513050138345532)) (node (node (lf 10805829787) (lf 16107503656) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 139103053717661) (lf 3178785)) (node (node (lf 11342766243) (lf 14630469718) (lf 11342766243) (lf 11342766243)) (lf 125908377215173) (lf 13208364209916567371846) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 16107962464) (lf 128104447402121) (lf 128104447402121)) (lf 99135754491495030974873608) (lf 132506789159081)) (node (node (lf 1712273) (lf 15033475168) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 100949364644900102929465414) (lf 132507192090831)) (node (node (lf 7969822190145161560200) (lf 1187926) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 52232909905995) (lf 3162371)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 123160269275294) (lf 3506477))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 15704457322) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 130307900137643)) (node (node (lf 46730922074131) (lf 1187975) (lf 46730922074131) (lf 46730922074131)) (lf 11289668610479358230546) (lf 132506252353743) (lf 1085498367919587504)) (node (node (lf 120409073901723) (lf 16912621692) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 53332555817045) (lf 3227913)) (node (node (lf 29139809902627) (lf 125357211287616) (lf 29139809902627) (lf 29139809902627)) (lf 5033730115) (lf 1013430876934635680) (lf 3506491))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234859) (lf 129207314768067) (lf 13429788191944845393964)) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 1744981) (lf 8389615707)) (node (node (lf 14832378013) (lf 10201579544) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 123709890977949) (lf 3211543)) (node (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 13134568226422340206628) (lf 3408201))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 15906480331) (lf 139104127590605)) (node (node (lf 31337759301641) (lf 1106046) (lf 31337759301641) (lf 31337759301641)) (lf 66524279119913) (lf 120960574849172) (lf 16980345020)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3391779)) (node (node (lf 1384489) (lf 15704342614) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 13208364209916567142438) (lf 3539285)))) (node (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 15301656676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128106595147973) (lf 131957033337000)) (node (node (lf 3422724115) (lf 1089638) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 13893198023) (lf 131957436039342)) (node (node (lf 50031738724379) (lf 15033573472) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665770) (lf 104576584816600607743361050) (lf 3227907)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 106115691323553) (lf 123710025212065) (lf 3195187))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 16913399932) (lf 129204227498147) (lf 129204227498147)) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 46732801155093) (lf 12080021511) (lf 46732801155093) (lf 46732801155093)) (lf 31339638579221) (lf 132506252353737) (lf 1085497268139327664)) (node (node (lf 981886983952629915) (lf 98966247473176) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504365) (lf 51133398294557) (lf 3260685)) (node (node (lf 55528357437477) (lf 12885884992) (lf 55528357437477) (lf 55528357437477)) (lf 6644392003) (lf 6778806307) (lf 3277119))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 5167996997) (lf 132507057873101)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 51132995510293) (lf 8523833403)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 139103053766861) (lf 3408153)) (node (node (lf 8412526037914533249156) (lf 123159530176596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 112713432342723) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 10330428900450345598984) (lf 11275477032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023577) (lf 1540278906820018198) (lf 8523735103)) (node (node (lf 14966841503) (lf 12080300084) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 53332690001999) (lf 3309861)) (node (node (lf 31338833174537) (lf 1032278) (lf 31338833174537) (lf 31338833174537)) (lf 47833655337027) (lf 57731273498697) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c42687310ff2247c4898b8d098a16ec45a8871010e191c2ea8b6f079e243c28588fb016e138c2a580570e721cec38c871d0e2e1dc400280e109fa03ec0b087130311143648984c5036a166c286854509c602cc5c3c30905b515162dd84c5116a21c404385450a8e24dc02b87390e321c5c1848b8905ae0f3c1af8005120e0ad45c34b8f8992132c52d4b7986d22de25c6c5bb0c920f5c2ea4b8b8b76175427484e10c92132405b4b89898a139405982da970f1b8c36640b7916a21c404380b7017a296a5bdc097012a191435f471b90b21c6a3a3c74700e101d64938075125d17ce319862f08c610fa03ac097012a01dc03a8b7b0be6191435086ba970302ec1644b7b8bfa24ca579c0bf15e517ce40c81b5125616ec2ea83c90be6243c1ea891312662dec5c0890305f223ec2838b85923e2e0e385893a97030bb416d82d701aa23ec17f890b06d22dfe49b8b7d8e0a24ea5bdc92b0b7606d41e485f3121e24cc368884d0e62208c5bd868712752dee2f78407122d2de638a890a8be7025c04a80910c2e1af4111842f04521a140f283fd05da17cc4118731109a1b444994b778e72015a5bac5790b652dce2628b71817e138a5b7c60907aa17525b6cad30ba92dae27d84e507fa0f242174a618e3229825b4c40709f52d9e5b3885480b717ec04a805a96cf2b5c2714b65817e0b225b1c6d105da0ec202dc05b125d2d861ea85d515a213825afc22f0466146c28c811f024610f421c8a5a8fbb215c3ee4b5d878a11cc1fc4ae996b62b6c3398ae896b71bdc37a856f16252d662dc8a2e962f12f458b4adb86da2b6a5aacb5516af15a433b86f296ab2bac37986f50ad62b6a5a9c48300ca15ac3414b5188fe0fca5a6c47f07f1016e02d805d012e1a0c35f4b49969219dc33c8b4c969f2d2433a8673169b20bc0328b4b86da1bda5a4c6f30dea0dac4174b4785ea00fc0804a6b94d6273c306896a94d717fc300895e905f158453545178dde216c398882f107e18b428b86cc968b0c5c0cb81149687142c2da4b4186d20b6253fca7f0da12cfe06a850702212c060ab848316012cf615583a8967720f43ec4b3987de13e259bcacb109d2cb63968854964b09b40324ab9957217ba57acacb09d12afe42887fc957729bc27d48a590ce1fe244aca9b102d2226444889c90ff22a443f82f910f62cb44584889957e226243fc88d1152008400f88b1166e21ec3858705114a22544568b2511122bd43f987f50e561cb440e87a905960b3c55d86c9066e21fa3dfc07107061d2c41c87be966f22c44548b2d8e161c144528895165a22b259ac4ad0b652c964568895165a21ec0118021003e159437b86f3066e1914336865d059e226445087a70b762c92596c87100362cb42b4856b00ca2cce33a8b3186de1bd2596c87100361bdc379837106de2cb2597c4070bdd2b861888ae0965b19cc032474f86a60b5a392c0710e4a1d3a595c34306412a1641188670fa921fe43f88710046008400d8a850dea1bdc0a88645090601942ed867911312ca6266857b0a352c9e3d582ce964b1cac40e85da96470e1c1d54b2186be1be258fc66f00c91e361b486f68e5f1cbc3c64b1d95a62a5a55fc02300422afa58dc3ef0bc52c6633986be962f19bc35f4b15870e0cba589c67316012ae655c882a949f293c3f84b118b7217ba587c407161b16e42fa4b0b851e0212584c85f0f452c1e30186d0960b1f5c581c85f10312c0633a806495ff20543b14afd8d0e17e257dc56315f30fac278476790ae1d9a57bc445078d2bd6011801f15e52a16438801b15092bce26284e48f131cac3c44af18d9a1e84433883e95df0d641974aed87ca13c2575c67900c92ba62b686f295cf217c42e4ae585560eba556caad04112b8e0eb82d695c30aac1d84adf88ae14ca56ec5510a591eae39787aa95b70dac0324ad989ca2b5e39687f495ab1764569c4e515a3207441e87f2959f1fd4566c8150f512b2e42f87ee959329cc3d34ac790ce2192562ca9b10992b0e54086d0958310142f74abf8b72176255ec7d9107a214a542c6f706661bd42b5848315091e0642587808f631cc43d84abb855a008400f82ca955b2ab43c44ab988321f6e39687da956f198c37a4ab5881613ec24a85ee956717043664ab1899a160c20584fa95470c145514aaf8fb22ab639588530da12aae3988aa9909a1b42553c6d1154b29fc3d14aa386d20ec2550c3690de92a7e1568343058d2a763d08a9b90ce208a54cc47f00c92a5e1ea85d8952b16e42eb4a938dc2131c3664a8388ea2a0a548c5e70bca12043388064951f09243214a8d8fde206427285d9016606d416e4a8b8b76191c3164a8990ce20ba543c5bb0c652a161328064950711dc3794a81903229fe42f884e905320f44144a5394a6001253ec0b309c529ee0da85e894f30cbc0bf852c94ef04e42964a75879e1752539c72b103929be53787f894e3120c31d4a6f8e621fb2536c00503862962535c55f00c929a61b1866894cf18f4321827108ee0192532c6690de91d1e3a38a6380ae1c7439d4a618e2e001252fc4570c8129760608a5b800a296602b871710ae1ce252bc0050fce215c38b466b8e8a215c3f346698cd619a40324a5586a60cba529c0710e3621643a34a518e8e01c2527c72910c1293641f88671099292e1e2863a949328f451185fd1459) (ReplayFast.packedGroup 6 0x984196466b8cd601c25dec24906592eee1f185e2976f2edc2f74bb9899a27725dbc6c709fd2ed625f86bc95c70c2c1a98ae297670fb42f14b1f83ca037c1754a67866a0cb40a78a668cfb19c458f467b8cf6018c33e47d190ae1f425d8c52b04e2053c5418064975f15bc2b68064975b15a42b5806486e70184031837296c316e45b04bab90821b325d4c1cd0bc92ae601f8ab8960b2c1420c4b0b80722c2a5d3c027005613d25d2c26906e52a4e1ea8a930baa29cc4224b9983822e645ce4b9b8b7216ec515474590ae1d125cccac9058d2e2e1e2845a971317bc44a85d4970b009c0ac8b1296371b345c584fa959b009c01584f695570ab41634aa389c229fe56885d88fe321443f8481b90a2206a3b0c8510ec115ce2dc8601173501de18583b080bb0c5c1d3405980e6025c049805900ba01dc2b985b50ae1249e20388ff89f617bc411c8290ffd1fe62f78aab104515ce49985730aca2e122b9c07700e6025c049805900ba16d42b947d990a600fc41e87d908311fd61fe84fa8fdf184458d407780ee245a3a4c7f5159a0b2239dc90306d22a8a393ca7f0fdd01de499891b00ee161449d46f18c221afa275c5bb0bad061e3a48070812b101c27f407789d6246c266893b0dba23fc29a870d0e0a24bc48589370aca244c0c3850b11f602542fd8b6700ed025604b809501261afc5cc86f10d0a0eb41bc87030e4e02fc03b4187921e143c0c3884d10ce1fe439d84fa91ff24ec2758097012a024c29a82ed171215944898ba311f6142c487870d125e242c1d886f106d21afc48182f711fe184c4934ba385fe0be4485807780ee240a5d0c0710e9620e43ad80e6973f17042f7472987fa1ca25cec1c115292e6e0e085d89733025c04a86bc972f19142ea4b95817e0b2a5c9c86b104f21444134b918cba24ba0c3c097012a024c36885fb125e1afc378866d0762248c18b818696cf02fc5b386d095471c344854077812a024c551407380ee01cc49d85970b32155449b87051265249e4918a6f124d2e2e3fd885f108129be262840707aa13ec53784e097131c1449b4abb957620625c1c1c1059d2dee1fe842c96d70c045964b63914a2132596c60f0da124ae336892e90cb200459686d08e631cc43fc84fc8ffb0cdc16347a3898a1382394c6850bdd1c9e26280970122219443587310e521fb43fe8b6a80b724ac03a805b11f61c9c48980b30b7624cc3d1891f0a16245c48784c50c120f5458e47a3970624ca393c50709d72e14499405b80ea1c9c3d184eb00b624ca40cc4c509c5016e49b85cb125616ec04a80930e26016c48585d7076220641768a7e951b213c368473980ae10fc3ee8738949b2a042eb472b8d9a293436844eb925601d43d185bb01e21c9c39584eb0dee017402c8b6289d724ac2dd807501e21c9c3d1872b00ee01cc02e805910ea1bdc27580db002a02b422d85970a651cae395891b103b155437b472b812e024c03b80730a261cac27585990b651cae289893b016624cc2e580970126024403b807300ba016443a891301b6131c00a8a8d07f2243c48b85990b0a16cc29a84e30fda1fcc398872b0ff2207427d85d707fa17ec2174b6389d615c23d1c7270c8a24ac32386f5126d1c9e495893316c6191c49b8b9116c624cc19b80b300ea240c17c82cf0f461c9c42786d1125e17ec5bd4b6392660cdc0598075125616ec5b1890305f20b3c3d3872b103a175c5bfc5fd124d2de6385891e96c724ac2dd82d505a62d8c2eb88190e4e213c5bf836912160bfc3684b63812a02442fd860b045223fa546cb6f07aa2b4a52cc6870bdd293e56985da80eb01d4499485d949e1bba0c3c60b11fd01d603a8727104a213c0c3890b036a24ac2dd80950122249c2fe86d105da0bfc17e871511f623fc48f821f0a16079448b890f0ec7101c2fa4187836a24ac5bf818711fe16ec18580950122087c11481e50bf624ec493872d8d0e17c20c3c09501260704305890306d22d8a05bc305076101d603a88ff0382240c05b81870e3a24ca38cc3d30ba915162678a60830f0c1448540b780ea23fc0e08903036a0b5c05b8917126601d447f885d108224ac19b8545030e24dc36a850d8c8e1bba0c3c60b036a0704481871911f60c0436888550e5a1d8c429872b0fb216ec1af89070dc614345bc891f0a0a243c16d80b3030e1cee2038926830f00fc3058419083611940c3454580ea23fc0e08903122e02dc499860b1082206449585bb0a6a2dfc1b4835f1216241c17e86e30da2215439687630a1a151439d471981aa0b6a2a2c1c1120606d423582db016603540c388fa8a1b134415a86cc830f0c040e08903037206fc45a8871010e0da45bc890b123e1414487803f079a0404002818714b102de499891700ea23fc30581c1120606e40df884110321fbc0da892b12262e34286891f016e2e2416b83d5121e142c47d83010a8902de49587ef00ea23fc0df81b90382240c48b88191266182c4898b8d0b7613140da88b510e2021c03b805d00b221d418488fb016e14d45c982dd151a036c1e78015013202b4002845b0e2e1c6439c80570a7e14c448d40b7971a2e2c27183cf016d2e4e49587ef103201d447f81bf0372070448189330c16245c4208913171a143417685458a8a24dc5c8c3690e3a242a39dc5d50c8a1bca38ec70d1275151636888550e5a)) (q (ReplayFast.packedGroup 6 0x132c05c84e2984320a43a64493892613ea5d8c55b0de61bdc6108bb098a31bdc37a8679105d313e2c08c36989b1a1c50a41b18362092a625c4c513fd31263a48818988f29cc2eb4c45858a2a5a621c089011a0832613c9331156309a620c27b0502081261fc3bb0f8d30f62dd89f6987713242e38774987308fc31e4c37898a13f261ac4c50ee930ce156834101820b22618c173075930be008800d007130b632d8a3e9857199c2f44c29807e1072613cb4f147930960e085dc98430db456d8a83090214c461084f697631bdc3798bb10a59308e2508b8a984302b44604c1f8a762fd260ec2f70fa30ab43e844dd85961b1c26e85d8983713242658a609833183454b44d589aa1c7a32bc65700ae20da0d5c2330355305e49288e10e8d305630789cc9827171c608c4d30f8d303e0f481e714a5303633c86f4981719b435a47d1867e06f416347c98fa21f22604c2c9066e1bea603c7b5100e2d7c18f4c058a6e138a601c38106fe1d1a600c12314b515be5fc856f0ada19a456d86f49237246c008800d001e1f0a5ffc3db000a1f3a5fec2ad0f8d2fee3dc8a8916be18ba3e9c5b90b7e1f4a5fcc6f30dee0db433447d38066123c20680050fa52fde29a86f297eb0f5c2704bf38e3e1f825f8c5b90f8d2eae27187f1100d2e6626684fc95df2bbc17e82f312b12bbe4ae82f712f121d619c887491ef1b7c36e899a91e7126c252843291df092453348eb81ae0d9c16c48e7860200fc10648e39452182c4ba48df8cfa01941f885e891b70a3414881b291af09245ea863c91a72f5431d48cf8106128432188670495232e36c86d51345231e25284108e5b170439648bd917a230e51d8647145123060bc813a917b28ec45b8a2880b7016c49148b99736191c2ea48b78b761752457ca350c8e288a44fc6d90da626aa449c17d01dd223e1f5842c910b0f84216404b8122012a440c061027521f62f4885f835e217a43cc1c1153d21de16d82d904da077243ac2ad05de070416348678c760994321485f84c2076a42cc1bf1529215e3008b988033229c00c4851911e215a425c88b10a12126442884a908f22bc4244845912e211a421c8ab108920fe45988429073228c41f4815910e20e2408c87d1029202643b8810900b227c404480391362012400c87910051f9644088008f87224c3f24085870e2bba026c8750f8500d60128034809700940264049804a0122022c025009500b6044802c80830224020404381120112016c02d008501060168040808b00b4022401180220212007c00f010900360068084803323ac00c485791a60062428c8cf0031212e4638018909323cc00c484791b60062422c8ef0031210e47b8018907f239c00c48399196006240ac8c10031204645c80189013238c00c480591be0062401c8bd0031200646180188fcb235c00c47c3916e006203dc07b003101e603c8018807700ec00c40398072006201ac035003101f603e8018806f00dc00c40578f86015a002c7c3000901c640880708e7f20e439f472390721c8a390c8390e411c7e425871e8efb212c3be475990961d623a9c84b0ea51cde4258736856f216415b47df90b21f7a3c8c8590f211d4642c87508f1f215c3c7477590a21dd23e3c85f175506ae42f81aa8f8b217c40247b390be1eca3b6c8670ed9125e43384968e87219c3a147b990ce200a3a5c7c50e9505b63e2816c8f3f1f143dc47658f8a1d921e0c81507811e5e40a88088ef3205440046cd90921b323bbc8470d991dd642186cc8edb20fc366474d908a1b3224bc7e5092d0f063e383c0856f1e7c15b425d8f2e09720d5c77703551d2e3bc81aa8e871dd40d5416d8eda05b2038c74d00e11cfe3a5807080af1d0c02b473d8e7a015a391c73f00ad001639180048e431c84002471f8e3e001228bc6d50a2d2d7e3718b5e952716ec5494b898b722e225b0c5ff16c12c060498b0096cf0be45b3471780421c5a57ec5c115f92e763008b9c8533023414c418981160622062c01f0189071601081c4838f00840e340e7805e039a0f5c03103d51036019840c87b7008c1ed43d980460f621eec02307b9010e00e80428083007402044af811e12ba022c01d0089030e00f80c295171b545454b5180562d425a6c02b1699104601d841087ef00ac1fb404d806a0132260c0970981130e04b84c281b3009c06c40db804e036a06ec02701b906660498198809300d4024404b806a012a0cdc093033503be01b80ee87e700ac1f941e38052078a0fac03903e90fe601583f887eb00ac1fa43fb80560fea0f0c02903c1077601481dc83bf00a40ef41db8052076a5c5c47317152d760158b5c8e2f16e42e185c5000a071c38b88570ef52fbe023811497db11542954ab38b6616b40cb850e9083217c4208ab297d706541d84be98cba1bd25f3c19107612f96254849b0d792f8e35b849d0d7d20f60238432906b20f441a4be1808e045a5efc1d504511e9642887a49063217c4184bdd82960eaa5edc179065d2f6626689da97af12f42d94b018dea2c0437b4bd58cbe198403247458e8a01c25e9c4490c752ede2038bb6973f101c5cf4bd181760d34164474180ae20443a04bcf8b0a2f3626684fa979706541d6471b8e3600123e6c84b0f992f2605982c88f9721643e54bc786b21bd25e2c047021d2f0e0da81e504412f060238434977f) (ReplayFast.packedGroup 6 0x3ea0dcc1bf005706e452d40258c22006200dc4c509ca070400583cf05960b3c36482b11a2a175c38f825b0e79002e0dd82af0595002618582ea800f001c004800b004a22cc421870d114e212400d830b1a09006e0048007001622ac45988430e1a212468e8811004a1c2c44b88a7097e34cc44d88050bfa16e46a6880105ee1b44429884d1052229400d802b07fa231c2f785ad0dfa15942aa84fb1116131c3e1401b8012001c00588ab1166210c38688491a3a2044699889b100a17f417b86d1109e2c0c5ce81c118d211b45848acb0e16225c0128d4d10e6006c282850b1116202405f83cf05960b3c6a08d1504b62dda012c0070016002401288ab101a328c44b88430e1622ca406c8ab000e002c004802510962e9c56685650a21009644388ab1a9a34cc44d800b0012001c26b84c507aa210c30488b3100a1c343858849112e3474408880d004a202428782f916ce1b4429a8d28901b0024003800b1156210c459870d109234744088d4d098a34cc44d82ed061a0c2c4048d4f100100a63688027966e1392012c009000e002c4558d1d1022225c42188a71a66226c3048027004a065c08780df0052200417b8ac3101900a601280290556087c17183ae901b34cc44d800b0012001c42186091a9a0f5426288ab0dce21bc00d81c105ee30946a18a9715a61b4436086c90b7e02e4060884f109a1c8468688a5101a11bc69e854e9a9f02fc56948ab800e0024005884711661c144554d4d8016002400388509a9305d40774ca18d4a16ca569c60d07aa2b4c650437b83860b3a0b6c12106f605b2015cd33005600946a44d4b909e2c0c54b4d49885a10c425f861a9a8f0ab442b4d45869a02ec1674d058c2e341269ec4cd1a7932860e08ca10d922a5a6a1c3cd0b7a17626a0c86f00360ac41578a609a7f15543794d3d8b0a13f269dc733008134e626284fe9a6f14ac69ac4a90c7534ce0058009000e210c69988470e0a22ca699c02b0052229c33685e8966b040420d8183166934c61868197074d122e24584ae96eb060c5ba4d2f8daa2102696c4c70a7a138a695c73d0efa071a62cc1bd18b1100e2c6840309f534a642688a510a62cec2038b69082a15e425685ac997332e43684749817e1d245b94ca1838218346504d278d1a1d12692c09d02491eee3bb86cd0f8e2b5c3d5884f09ca0b2c2e886d086a30d4439187ba9947001c00580091096141c6514d23876e10fa66bc4c719ad0d3e39187bb069d335e05f8cd69a431db44264d1f86b20cb268ec02700520da416e4d1b86a60cb268cc4c709c5345e23284670f4534560a481471031344e0f8838d05d50d260e18349058d3446123863c9a1f19745e34d0d95961f1c2e684e09a172a9c1634d099586175a683c197075d34160128029055608a2681c5bd0b7e2982680caf5104932861ea8a9705961b1c6504cff8b7a16fc52d4cfd8556006262ecc5d059533ee32e863a99f307045514cf78bea038c6074cf5818233ce1eb83cf14b533c6250853089d7070c27546658cce19940324cef81aa0b62341c06100be1a0a676c4ff104617d2675ca85083533a6204840b14a50dbe1b7837100c92a6637a86f306de0dc454c4b258dea1bcc2f2815d1649339e1b08363175e019424086f299cb131405f874909c9338e1e1841099c312fc2db4235865e098c19a41a584fa069411a4cdf90361e9466ec5d70d920b1a66dc1730331325e64b85d4923f247c007800d108929b60dd8a6c99b316fc15787c699af0d0c29e8acf85922b3c2714cd586261d3a669c4cf07fe13fa668c0b505620b22667c00f002200da666c15906ed332e0ae8376999312f42db4cc7832e0c3408b4cc58cda1bca661c3ad0b561afa660c2a9075932fe263851a997b19b437d4cbb85521aea65ccaa5059132de0d08255046d32d60d181c6840b06941024c93898a02e46494cb38a9615246014cb189ca32be56b8776995b065c2d84b6585e22d92655c55109e532a60a28188994f0cdc5554ca58ad61bda650cacf09c92fe65fc856b1941325e539874c95d702fc5a346778cee2baa621cc4303822482451cc97140e228c5a44c9f87a2105264bcc970cc600a401585e880e701cc64f4ca3804e00ac445856509f101ce049809700e616da650cbf914ca0dac5d64c9f8126025c2da4c9d8aca1bda106c033005e13fa104c20d041209e414c4c9b8a421464091811f0a76296a64cc4ad0b6d314e156834118a5325e55b836d16a931c63ca80a318e10bbe17b82ef137d32562f786c709f509ee13d82810415324e07384fc99230ad41904c8f8b8a079c2f84c8d878a11cc1fa47378e6e1cf2645c5c70e3d32261ff8c828f9b1f341ec47f5898a1fd2643c4730a61321617a8b649907133c27d4c81898a13ea63acc750a5531fe32d85e298fb17a463cc85f0c8114e629c8c7898f728dc2dd8a2498f3047c28d4c77807e106263ac1790a6131ce0a680ad01b131c611b832698df06dc1654b81855a0d045c04c6d87020dfc5284c6b8ca62162238c4710981240e481800d0022003c4084c698b7218042ec454d8a9a1c8c4064c67801e210a053c50109f6029c0734c6581660b32631c09b09a213f2630c687145d317e1f785ea98bb1ea457f80fc98b70fbc2784c59836e296a62bc4d1014613f262ac3e909e12f265848bc909e5314e06082cc8997))) (q (q (ReplayFast.packedGroup 6 0x234e02c88d2801f0164007400d80b20032008c05900212d2602c8b488cfb016433e4b3780b22cda533c05914cd2c4e02c8b12970b01645c24ae980b22ba256dc05915b52b4e02c8ad2959b01645664a9180b22a42536c05914d929a602c8a6891670164459482f80b220ba455c0591155012602c8048808b0164022406580b20192334c0590cd1229e02c88a69b4317f40e18a9504b60b1a6cfc5b90bfa17522aec0590aba15640324d618b7635826cec26d03c1319e02c801118cd1a0602c8b490d010d7602c835c9b3709c413782de9b33034418982d89b2f28f43888a1697b705fc5ed4d9589e613dc28283f49b2701642b1856700c91b5e6c98a470dae283a6c9c6d30dba28326c8ca3f0da629026c7c6410c760a341254c5180b231443794d8d93761c3451b4bd597aa290a6c5c0590e161c144c18811131d362602c866d17662c926c3c8230a01114e00b84530499361600a80ee98d705d46354d838b722dba6c0c60907aa10526bfc68713112e8e30b8ba29afb0aac5f24d7b832e16d2692c78f16ed059628f851902ca34926bcc6170d7d35de2dd872a9aeb0aa41d84d7380b21adc35a82a9097a2cdc53486fa9ae319146b7c4ad0d6911c624c84709adb01642d2819516261aea6b5c22b0c5d324e1ea8c929ad31f1c43487029acf12944914d6584da0cb26a4c4070d0e2e22689c3d5098a16e45b48cdd0ff533a61ea84c50b72101c2ff8cdd0ff620945b486fd0bdd33765818acb0baa1ba42704cd787aa326e2038c938bfe2e22635c0af02752d6e02c800d16b5132626481bb14b9305e5ae85330a56054423f8576982701640078011001a211a607c04704512e8e023822697230a4448bc059122d2dfe3728b7e9173188445c44eb8c9613aa34ec059029a019234dc69b01061a725bfc4c719352df605f8c92837300840dc480d804220325bcc03319d12d4e0188c0e9617180c4934a59855a335a42cc89d182d14e637285388fa7180442c43bf877e1f4a49dc6e11825233e25488ce91cf183c47349378b822962499c60118d50a261858d1283630a240d84887835e221a497c3c90855201602c800f001a0044402484980b2003c0068011109124ae0578d48924701645854917801e2d4a3b2c7650fed244e1ac86f6921f06d41e485ea9217213c5848aaa920f2b2c3d148fb90be0cb245ac015027521c618382d68e7706bc0ee4731849218f202cc0591275037600980dc80b324cc02c8b7881b3005406c471d8b7217c22eec229044e06b40f044958cba1bca249c28114a10516266858516d1025e0b384fc812715241e884e080b3016449b8b7d1265024639288130b21021e071858f09f901d624a849280e7036c16e405b88ae14aa02cc059012e024c04880730b6615e46b286451266021c1768ba311f6142c2838917121e244c262892f0cda1974491807500b60f54304810f0bba037c3988816810f24ac48b80590dee24cc49d873b1266248c02c86f7066e359432280730e3a021c4898505121e1824368884f16062c240a28cdc8e3b0cdc3d0871d121624bc1ac865d120e01d455540879266021c5bf86d0810f24cc2628097012601642d9857900e6229427e86f7066e3594322884f1606021c1ea86090bba05165c88074810f215457f884f16122b2c26288b5010e21c4487850b11f6038405f8b7309ca0b3c00583cf101a070438d81450e6a010c080492b9256359637980598aaa01626b1c1390665358632385d69abf13144934d5d827214c26adc5791ab322945b44d5796061fea6aac2ad05ea215a637c2af18dd354e1e485e29aa303542794d4f8bb21b241654ce38866338c21a4d4d860a0b626a0c2ab0d6d34ce00a80da9a5309243204d1d85b60b5c0ac8d1c86bb0d6c1ae80648bcf0b6c16b85e50bce05642408d1d84e20192682c32f066a0574131806499ef2a6c4528c9509f6140434886c7099e134467b4c959536229464a4cf18906057403244d589a61352673cca30ad62cdc5698ccf86c21bd2651c6f70de60d8c5694c83898e1caa628c66906e21bda620c2310c6530be25f85050b591c66328871897f71b845fd4bf985561afa5eacbb113821c345234bb18e0a1c4c4e14baf804600842ee465580ae20dc32a4bad99e214b25d3c3d516d92a661da8c82800f001c54c4b75800e339a1b7c00706dd2d6e0038cce8cef001c33b4665800e1992532c00714c915be003856e964b001c5924b55800e31425a9c007185d2d3e0038bb091bf001c46f48d7800e235a477c00711dd01ee003807a91a7001c4694079800e01e201bc007006d01f6003807c8073001c01c403b800e00ea580c00716012d260038bae8cfb001c33e4b37800e2eb2533c00714cd2c4e0038bd495d3001c5ad4adb800e2d4a569c00716252b360038ae89523001c5a44a6d800e2d52534c00715b522ce0038b4e905f001c41748ab800e2a42032c00700c919a60038668914f001c534489b829e04ea44bc25104e5222e2b286f2809b013400c488784c2092a437c36902ae1bda026c369009a19d437a404d86d21bdc003886f062201341b486f5162619b40ad81dd05b921ce0ab819a90df01341b486f5000e2c4c16c815b0ded20460038bf8901b0f5c1e78a6c88872ad42048443078100ae54a8859005520260f48c410be1200607184fd02c203ea3e1c4fd16ea) (ReplayFast.packedGroup 6 0x26ac51d89ed13b2264451989ff055a17046ff4e079cba39646f3824f071a381c721ce170b263764008800d1c86304a703c52b1cc218445c584991cc2109c7034e6188e60f141f94e5f995e1e8a72ec6f317a9396e4d3898d055a0c8272cc081171636d2727c2ad06720c826f3cde7070e379c1278df10272383c29583290df238247274e538d0e1c0a728c6bb0c31393e1c88e170b26376460987091091383e5c583c500f9379e3798e0f049e2f547288e09071a393c6f38d969c9f365c7298e091c9e2e2c24c85ac9c9f393c2974d7f9afe261a6a4ca25146e290c4ea89fb145e191c6a44e519c2e2f54704838d1ca2164c6ec800d1826395e3828c669ca3383c70b8c2f1ca139565148a4713fe27644618a33080e2e22729c4271ca332342954e4f9c1a13ca2d0c5a10d75393605780ee9c271c147094e4b94721a1c5184e0f8de6383a6f3c5931bcd383e70c8e0e9c93211c41f8e438e0a210a6f3c0111bcd383e70786f31c85391e5208a3d1c8b1c2c50b4e4396ba36d472188811c4614aa721cb5d0a612206008800d11020fe2720c2ad1c7f101c6934e3d91361be2707c6f31c1d38ee71d86df0db6268a71dc9ab0dc628ea707ce3b071a383a706c0ad1c19232e46589a90dc628e271dc2870526107c35d4e319c6228f271cc8bd148d107e211847907f50f0e23c86ba86eb01840318374851f107c1e183f6849f0a3c1278e091b650a3e1278e09001e0a2c491828f0bc206ca719ca3d147e38c63828a409c1305fc5d6c1770a590a3e71a807f051e005c0098df1027638340308e0b07e90a3e1278017175a38242f0828f001e04dc0bf852f1716113c12483f30c7a184434f428f851e387612181b29c132eb41278b5d1c1205fc6d94e0f9c1e28fa457c8af147d382629781371b65380e36a8e30975b093c70e8423084e38cc2f08611175a2e2c71a800f1c06382271bc89f0dbe26a271ac293051618f25d6cbad1c6e05fc71a4e378a5e04ac71ac00f12460a2c0d94e33802e0fe45ae8061175938c67108a469c3b005c1f9806108e62eb65d68db582fe05dc2974bad802604ec298424f9c3a36d412784270102004c5d68e0d09e538be71480d7039e0192706c14d0275093e0408e1d0106004c71785e11c1a1284254863b049d38365f680810106004c127cbad0276017c1278e0c9c5f020470e801700260fd4030813b175938b64ff8a330ec62762705c42709e52cae1568b2a9b6b38740418081002e382c6da8447093212841f984270c220e546ee8e069c5717042f84e2593ce13144fc4e0593ca17044f14db59c3a382c0408083072a17847128e050b2612a431d8db507da37746cb4e299b92389e18282d69b6b005c1f98db51c4d38160408017002614bc09d8061029e052c1f98427084616bc7024e278366018c1274e258102387404183951c16005c009861111660fcc030813b1c4614ba705ce1d01022d74009801707f2018409d8e251c1614ba712cb5d010602041ca852f0b2622cc70b4e238b26385a710c6d30db628e270fc31319dd38765d683290df23862630cc61146d386e5108687143d38661c38bd59bda2f5270bce171c2b3854521870b1435385e50e8a450e22291a70ac7050e0e2862709ca3711722892708c2d705ba0c2406d4b9b973628842e08a1e9c1f290438489bc8dab1b4c36a8a3a9c1b0b940d9458193f6160450c4e0b8b2638263798d969c0f16b46cb4e058df2365a18ac2d705ba0c5406d4d979b2e28fa701c59502e216ba700c17b02ea0cd26ffc407098a10543ed87769bfb01840318376994b20c44124a6d994a29b26fdc2f9160d37e60f4868b0be137660078dd89bef11e423f85b69beb0a7c6f9c38d075d13261ea8b0315962e3454b84cb09d21324270419b905e0dac2b08555010a0e1c09b83a9075a0c340cd4df1975a2e2c2984def975a14c45c584f69bdb2ec44df87091489372e0328dc91b952d0e25f8b429bd7011c28581169bd30ad43b647c183a60b7a1c2c0710f820e12600c11f1801379e00680189bcb1bcc37b836d0ced378e18682ea9bc3011410f4ddf853e087a6eeca690df5376e14386ba82a7054c0cd4dd9801a004441f4dd7895205fc149800e8efb1df439e419982aa0662428c011001a003c4284dd5801a003c00c448b93621c544f8441d8832122c20e4dd38a0e364c2794dd183a20b6a6e7c317032e0442693c4c51635345e3478d26993f345c64f4dcd8d0e17045854dcb81a20b626e4c36706ca01926e3c52d0a5604c4227806499b716dc66d85ac9b772ba46dd86f50de615b41b74ac9959221e26e2c0eb0301370e193832305660ad41a3834514b537062b38b129b7f072c16b4dbd8dee1bcc6ddc67306dd2bc643a85b915e136e6024842c848b09140074db78cba222a6dac1ef0c3d36ce1c8800e9b630d5c1aa80649b5f0d8c1b080649b5b10e43a34dab8b0a249a6d4c56509e5369e34b8699001936966d289690c0a287a6d2c5fd0c1625aa6d1ca270c1625ca678ca190a6e282a02cc05919e1341602c8d049a3b016468e4ce780b2339a651c0591945179e02c85e690230164408400780b2001a5bac05916e90dbe02c836e8cef016433b48a380b2228a332c0590cc9299602c8a648adf01642b74b2580b22c925aac05916a92d3e02c8b4e91bf016446f48d780b2235a477c05911dd)) (q (ReplayFast.packedGroup 6 0x4e434e8241047a383a122c24501dd07ee0e08aa2819b07ec06683750ab6155450b4375819a07ec70b8e330aa218445a840cd8de607ec71980cd06ea385c1f886130c2217841e485fb1cde2f543ec8a45146e28bc4fd89d5080e24dc41587db15721054283819719311f663ec87050ff328c44fe897313ae263c51c86870b820bdc20387f88fb326ac523897513220bdc1a182ad0da21f64427850717913ab628381970af216c271fc5071aa10dd61ba8e16989727544f489fb0d0e17046af437583f638cc30883f308f239843098c4b019a232c2f0802506ea3a845ea8ab30af2399c4d38a3713aa28bc4f489fb131a0ab42e08e3e9d4326ac5228a3b148e28cc4ba89d90476264415682f71a5e213c596437586ea3834297859317aa0c1474582a30d762e4446d80ab05d53a2e48b8b5b05d5356651989ed13b227fc11d84e51ab21fb21bacb870a1e0dd2735cabd185102be0578036989703340408b8b18e909160be82449103214c4ab8b3b185116062c08a44848b05d4297423b989627b2066c1fb048a0fc471985e1004a39ac70b8d3717aa220431e8e97047614b40668cbb04c60aa42d283ac819b092c06682a30b4213ca440c6991b4e220211dcea111be08ec7454e6b83f609141f88e331c2e30e62ca852d187205bc35485b2848b07ec71986111cc239ac31d86410d2e31d41224eab854a0eb269bc4551a6d3aa611d8ea7853609ca69ac4551a693a964c882f313853786185800d03e20a2414f80e91bc109fe22a85930a5508de192832104fe08da74cc6d91d313a8e64a884c97bb053c5ee4ea180be04bc03d824a8847211c4228711108507163be81c4815702ac01b41fb884607ea74fc0bf00353a7631d828d0c8107ee0fd8e329d1b27f44f5898f15e62552744c2ed075d382e0e982d68743128c5c5437585b60b741ba83a10b6d07ee0fd8e0b1d1a1252705ce0b1d12385a705cbd51c1631d464684271c2e3a6e0c78ce09d07165470b4e0b83f6382c741861700c2018c2398e910a6223040098d8e9d330d0c1924e0b83f6382c34c8da70d2e220600788809d2b0bb41754e0b83f618742138e9507d6382c31e84f318d6115474b80cd0476390a74bc2450c793a565ae863a9c7308fc3204c39825604d461c8064819b019412580cd00f531ae29583f50a6130e661c8078971327f45188b6913ad07ee0fd84239d1a1bca1fac1791c19084630e83071cae084417541fb8bf63a5470b83f5084e108c30b8b9b1d1215e471d83c918d62f542db8183032e07ec45488ed1262269c5128a3712e2290c51789fb1c26191c343881717122b1c54d8a890812102c3818c8f0c5e31b418d871b09a2325a0fdcb9b0e0a26a451388ad11e224d45188a3912e627f44aa868706021b444278853109a21545818829158e229467b8aff0bb21c743818409081607ec1c08b5318c60402635ca451c7225d4539885317aa16dc0cb895706021b421face951c2e3a241fa80610b262e2c2ca861d0a6231ac745828917a93a567488e171d123a4e21384230b593a4664683f508fe14aa747c1c1131d3a362ad8b4c9d17003409d4e898aa22d32743ca2d0d0e28d270cc59309550a1e145828704e50ca61208640804b38641948025199f333c4174e199c320ca273ac7051ce93a164f68e2313fd3a0e309861707e930f661e89f29d0308f400c4e7f82f62d6a5d6c82f16ab0d845aa4a1796a2184470b88cf9522122a2cbc01508ae233a245ca41142e1c3c4de439592ea2644642895686530ca42458bad02fe009473f85550b2e020c54883949cff38cc0bf8e170b2616746ed80109b6b36d45204e7d8e1a26f273dc55700c939e64f58e77898a27f25d6c025091600545d64e719ce239d64f58e2313f939ce4f489a7146e27ec517898d098a1e8c2e082ad195d39c638289ff132225d44f682f71c4539be7148bd49cdb056c0ae82dc9caf0c1c16d448b804a321c19480250a6a17ec5a886150c2238cc2aa8a910792001c4f38a3d09162bbc711c7270f45379e6e482d89bb70a4c6ed432986520094643c55b0aa2385a5d6c3c5119d0ca60128b5d083e2d3400a8329175a14cc0bf8555105e321c0088395095232ec7234c878aaa321a6dac9bd0e1a28f2643c17f0106165a551c4c515452eb60128b4d083e2eb40bf8c871c460042643c28705261aec7194bad804a2d745a68015119f14cc194c15102ee04ea127c35d05b90096012824f0df20d841b18329190e0192127ce09119e36d41278e42919f38240128de7049e016c53b852d00f601f419486f91103304c72b883e804b1bcc440802507d2093c7048de71c6a390c71a852d17da04ec0a786f91c9100966f388811c6a093c5d6817f119e004400680251cd52eb66f388811c6a093c02d8e6b0c222eb400c8bed97da0032735ce611cda0fca440c6f3049e379c4408e091c1636d41278e091c85382e295852d191a38347054db59c6a379a440cb5d1b6a39ac44088cf0a5522065ae88810a6139b60318d8e9cd70a4c31d4e599c86381e53b8e0f0a55379e3798e331cba3964127838d1c86093c72e8de71c0e0fc42958df11716128c24c8e0f025e39a665d8064957328dc4ea8a2f12e227ec4a985c10d0e101c55c47d9948a27644ba8991146627fc4ab84070fb237ea733c705147227ac4fe8a3113ae39962628dcc9cc7) (ReplayFast.packedGroup 6 0x541fd8427083e07ec09d816f0b6907ee719807308fe097c0668b5d02e6305c2ab806506520fec29a8025079217ec30b8bd51b620aa41d482ed060a2e6c73889e912e228944fd81fb1319033627680cd002a01cc4608561078a05cc299813b00fe02042aa882f07c6005c2f0847f05ba22cc534861f0d3e0a9444b490b8aae16a446dccc100c9230671984ed019a0f140b98533002a01cc0a8813b02de097c23f806507c6005c2f080250bf623045258a5f0d56098c1d68bd4918314cc0a8813b02de01fc040847f00ca14d41e48e3b04a21a845ea82a90d760ebc13984ad05da37247318e73061a1b444278acb0e0a3a32276c8c100e613b44608e32919f16ac1d648c184be05cc039847f0c223984299815100ca2d5412f807308fe184473081730a6605442bb80650652184c29a8025079217ec5ea82a91b620ea469882ed11be39d455c47d98b722cba0efc1df055236c4139452384c61902198cdb10661126e5cf84071b0d05ce24d807302e6155472344ed8aaa233a24dc07302e60f0e2aa829d91660b720b9ce171c6601cc23f855700ca167c46087d90b2a097c0b98535004a0f242fd829d09360fec30b852317aa0f0c1d78dc9066e0bb427688de893723040b985790936148e039847f0aae019429280250469097e643807282e7230400b80730a46009452f8d351d3a1f64008817311b6363c131825f075a0b7246fce851489236e120882f1c2d23060398025019a11fc2928d048fb3164c2ca80108f03065c4ab470f8e1e22dc4c4470f916e30944b64283865a0a0c1d4469b8b460eaa0a5c2a3075901ce03983c5029614aa276c1dd134e290c5128971131a2b2470941dd8e0a1b444d4898f144e0914485414b80e60f1400a81dd029614c463a8e3c89372f542fd85e107c60fa41f38613093238a475044999cce28dc6258a2e829738cc0ee8073078a0054012853118ea230444d814b1c2e0f0c5ea442393d20fde26289fa87cb0c1416f43c38b260eb4151801086eb0aac18583a6842b085414a41dd8de60772195ce7d14810b7616e8a45137e1c3c50c42dd85ba1c3438589b485bb287438a89c2851f363438689ad135e26c473289b8849f1e040f5421b849e27420eec073078a06cc298813118ea0a3c00b8e431c662f541518579079217ec10d841f0d761a140ee83df1caa399c6a441dd9c66390c5ea82a303ba0094134cdb10659086e14780171c8638cc5ea82a3004a0f841f2861d00ca36c4134821b07510a3e00b85e107ce0194134cbd51c8636c411c8ea6849f279451589f7048713145b441e3838225c20eec239051a0f0c03241b398ea34dc74e8010833b36c45ea4073804a033403981b30de606745ea84731b6106ce5de86fb036629dc72441b3977a06cc6ae8c7500f6390a0d9c529065d0676298832b0c8101ce37980cd04d2308c298813118ea15e412782dd033a07740398025079217ec70b8bd50b26003c12182a3065a0d5403284790d761a145c881b303ee185c72a8d490e0a22b44788a3113fa275c4c78a391b9a2e7c20384d1099e20ac414871b0fb6214c39a84191bf601020d9c1e3036509a60ee80cd1d2214ac7498b5d051e385a11ec96b0d0e25b20eec6f30bc20b7412780cd004a0dd4611853118ea077411e832d04d22a8c1d0c49b09521aea0eec13100ca11e40ee8e1686eb14ac1ba8b8b074208f424c832d04d21aea1bac52b0a5a11cc1aec13100c90b760668e071846357463a807b0de6390a169c03700723a52147cb750df5093e3798e32848b3a3c4b9421d847a0192108c249066901ce066802500e6084423f84ef0aba0d74109cbbf049d08460668b2100e6084c21384ed043a32346ae82110c3a09140e58422848b395c30e421180e6084c21380cd09da08746468d5d004a38fc1228210843b17841f8824e84270a3c03984f3019e03345908423019a01cc0128b211aa213cc06b80cf051e0fdc1ba84730a560fac022861d18ea11e416e81cb0d3612a4122821305ae087472842138c3a0b4c728821305d50dd61ae837500c90fde16e85e107e2237c1ae8375865a08f421142dd86ea0fc416e428f80e603345908025035f13cc14780cf1aa20fdc0d78c8d0c3a01147488c750b261a6c03d83071d151a6e0e5800f048607b4150832d05a6087a0d7c4f301ae0fac0d743f7851e033c06b83758c320fac16ec35d00ca3a04196428f81ae0fc40d7c35d00ca0cb41978241047208f409b8e5880e70334012807308fe2d345a8835d0c220cbc09c87d880e7009406683751aba06bc21383f707e601842f0807316422f52086c2dd021a0b5a0eec59303b906be0668b21035e385a0eec00f15c6236c14286ba835f285c1fc8063019a2c841fb8025051e185c34d81dd035e0cb41a98bd48d37033401283751642357450b83f9051e0fdc20f869b00c22f546708353032e3a4c19680db0b260b7c1d286bb051a1a8234dcd291c910a3e066802506ea326450b828f083e357430d80191a52072c34d8e191791326609b85950a5d2f2657181ed1ba92b8e70e800e942f033401283751642285c6ae85e10c220fcc030807317a92a8e007824303e606ca039c35319aa01ca50bc0cd164200941ba8d5d0fb2187c5718bd48d3f18ec74e869e8fb317841f6835d049e0cb41978e810d390dd62398b5d06ba1784196832f049e)))) (q (q (q (ReplayFast.packedGroup 6 0x16444ab8197145627b411d873f01be05a40b180e5021e2da458d80b30ff60acc6ac8acb0f660f2c1e8881914c2370c2a5822f16ed1cfe20385c1012a33b43fd87ff0ef2079c5658d2f1676215404982b50da207fc20c841b0796295c2574591860200fc07186d1109a21544528aff0a0203fe0b080fe814f27644ff8a33080e23d449c859b0a261c9439f87eb10261d6c2c8875712ae029c51587fb0ffe1de44f68acb1676215464f86d1095e106c41481ff1c591d5e180803f0da2214c59d869b8832106c23284ae870b27644ff8a33080e0c1447a8939072e0de41c2815f02d6059c28087ff0ef220a442a8e2d0da2079418082eb12ae03a40cb83af07560a8c154889b1b923a2c30f84470a61107e4ff84070b8223d44588b9f104a20ac4148acb0ef2214c368830112ae065c51589ed047634bc04a88ff05660ad406f8169083d0f7646586110c26012c2fd83dd135225cc18289d7146228e434389fd173e20a4429882b0ef220945658a430b8223c445686d1060225540cb8a2b13d61264262858f012a297c3e3441f8eae043a1eec6110c26177c2e585fb0e0a0f744ea8a2f146e1a1c4fd8b9f105221b418288cb0b1a1c0c24c837911d6154433e84f709e231ac067841f0bd214b416a869a87bb1c144ea8a2f146e1a1c4fd8b9f105221b418289a711960f745258a9d8b1e1c0a525c9d5145e28dc34389fb173e20ac3bc88251596101c47688a90b36012c2898a4b01e2065c51589e9098a34bc27f8a5f8566037c08782b50eaf02cc07384e50eae0f2c38d4a4b93aa28bc51b868713f62e7c41587db104a20c420385c112e224c44768953157200fc20d8465095e1f9c3ee87451a4631021eec70513aa28bc51b868713f62e7c4158779104a20c42e089a7126223b4465870118da12643e584d70aa213dc71f8c6b086e2ae4644862d0c9a0f72515c5511c7d1fe61bc8b1e8bbf177c01240738c22184c07e85fb14961fe42ef80728ff317ec07e86130c22385c52587f9148a25d44c882f7151a29144c8897505ee291c4d58343055a2c2416480b309ee3a823fcca2b0ff2290a515c705145628bc51b897113aa26344d384f10a0e1a1c156834309ee254c05989fb05ea2e7c54e82c89497385c2a88ea1119628ac5188a43135228e44b989d7131e27ac15685c105ee2cb44278e770f8d28ae3828a2f146e27544c689a713d21a1c1568a2b104a2e7c4fd4a2b87ee34ba07ec0fd1c6509961aa8265065903f607e866f0cfa04c45ea89b59b622c5244bcac5173d1d0e4eb840713f903f607e8bad0de515de1c98db281fb03f47194529827229dc11a832f0a66157430f815d08ea15da214c61f05a316cc21485b081fb009430980fd029619ac1688dd91d06052c3358dd9112e052c33589b51bb10b463a180fd0cd6184c01285290bd207440fa8a2b02fe05f45ed82d105d528ae3358e42942f0c4c6e545298cd6052c43e86410a52285c0bf8334942f003c721474381fa19ac0a58613004a1d0c47d8a17112f17a40ec8896942f052c33588fb136b17a409b885f136a076c1c98210936b09b419948fb801a319a3a1c0fd004a1d0c2f481d903a2385c382861f14ee230602d8846912f04dc6e38533089e0e4c682474381fa19ac0a586110c26385c5ea87051b1628c44b989d718260bdc09b838b031e2b740c089eb01be2cb442688a513fa1a7e26280948cd71a64688461f8aa639ea288cd6503b5052e22a86970c7503f63088613004a17ec07e8579029628cc51d8a4512ea170470b8bd50b2616546ec83910546144411d855109e213dc28385a30b420eb414683530bc331cc19a4511946627644ff840716d22c2c3ff87790d0a2cec41488550d7638b436884ad03fe106a276c3871bc5052e07e85791c06184401285fb09da144451789d5146e27ec3438b9f105221b43818e1717aa12641bc85510b2616541a98a5509e204e42d1814b18cd14462bc8e1717aa126438285510b2616541a984f11826168c1c4814a89db03f42bc8e030c22184c01285fb093213b4517897113aa290c51b898d13f61a1c2e08407173e209458488311c2e154427884f70a0e02cc47f8c7312a61b2c29882f5059210dc375862c89db17ec2bc8705146228e44b989d7131e27f434382f7080e3a8c368448d8aa213c207ec0fd1c2d07ee27884f701aa144207ec1fb0c22184c01285fb0b36154456e8a770a5613c427b8507016631cc20f84ed127223d45198a3b12ea27644ff89570b82101c180803f0da2214c42a8b3b10522bfc20d84190bde37e407e848d08ca038c33584ae89db02cc30886130bf61c145188a3912e6275c4fe89550d0e101c180803f173e20ac57f87db1669107e2f481d903a21a74225884287f71a1c47f43f9836e0abc0f3874283f707ec70b425f865e0ccc145824c83f71844309802504be2f5455984bd1b6207ec1aec35d0a59097e30980250aa6155c0328bd51b6207ee2f4838703b223ea0b9c387121505be5178937146d033600881370a65009612f80cd16ba01cc23f83f902e607ec29985550ac220bc00a802507f604ec0b7841f0c360b745348eaa883f097c0668b5d00e611fc1fc817303f614cc00a856107f604ec03f80810aaa20bc20f8a5f04c61bd220fc41f0d4232ec16e43fb80e6333c0fdc07308fe097c06683f902e6305c2ab8b5d0a66) (ReplayFast.packedGroup 6 0x4d426e8bed036a3aa20efc2d114f6063c34b86991825000e5ea8e1702e6000c30b81df06ba0f0e25e8ab283bf2f543828e170006185c4eb82ab02e601cc5138a3106aa2efc4aa89eb07aa312c4c78dfb109e2b2c74641c980be2c4c0e488c080070c643828073144e28c42dc89eb126a23c45ea8e1702e617ec289861d12e60b440cb8195031e25544fe8301098a1b444278853109a20a44528a91166a021c52880031572077c52f4003946216e459a883116122b2c58184c5126a23c44568e031472392c3e3872d171a323c74f800283bf018c589824102962a8c0ef4173878605ca264c011123d05ce0b985790a6a01cc38285fb1c2e2f545188a2713d6164c2ca85530c3e167c15489fd182629bc4eb861703360e341d683af066e372417681dc833736c41c483ac82e70f0c039819b0c3a05cc29a87050bf6385c5ea88ad11e224d45188a2713ae27ac71b85530c3e0aac2dc83d504a6165c51c8e4b121637244c784c9104a2dee59789fc9217275c5df804512aa2bd44c7831103a6211416f81e5016634043964597935214d42cb898f055a27f42628e5e8b2f155c58982ab0c3e154c61c8dc915c2165c0e48bc9108d066e1e1819a89bb2c0c58484dd0f8d066e29a80730e0a17ec70b8bd51462289c4f585530c3e0aa42dc819b14722dec28585a913fa25542628b67131e372405b419b8aa612fc29a87050bf629ec34b86991826063c5a185b512aa27f41c784c512162d9c6e48d8a82e701cc38281730c3a32244178555054e066c16e4c8980e6187429a8e1717aa28c451389d713d6154c1558db107aa2efc4aa8af5131e0e1c61c4b518026036a57acdfb017e2bd442748458622074c10f417382e620bc2aa8b5105b905ce03987050e1621145cd8e1717aa289c51c85531b6205cc5bdc4bf1462185c4b985fb1af601244aa83010da2213c4298b0310521cec5bd8936908b01cc644861d1982157c41785550cba36bc1538241019a07246b188449983385c5ea8ab90aae187c1558db1162609040e480cd1ac6211a644cc890aaa197464ccbc705b9322670b8bd5097e2ae42ab861f15c6090434b8699182604dc1c5818f1c020602643c99d055a260a63ac30b167931c606f81e5001131ae0478089122a101c20d42c385861392633cab91871292e1538a4a98730aac1888dc907512ae625e8ab894970c441b283a889d313a427080c1171d035e2a88a4b09ee383406b8b1318710d6e1ad8e0a98cb074c4384c4b94ee017c1ad81d30629010639a87e900821072620c61f0b5a16cc0c9850e8297052c612c00f0d323a5a11fc0630aa22b7402d8c391c1a36520e4c1c9047e09ca60bc1d3054e017c03183111b922eb45df8ea905be2fb406d4bc9831e16ac6d386ba977f0c5c5dbc1970761219e22b8866975b063c5704b979462275c6c189ea971705542d94b75889e34a2335c15b00c9033622b814b0cd60332525c4bd14952d564c683431aa92d46154819a94bb0ac452e4b358d22102c2f74b2187120e2c47d4b1f83ea0baa585ca810e752b8e5898e68959338dc36989c1182636c434c82a3071235b41d64ab98cbe00945254aa39b9229ec35586970d32304c0c780b6952307a4349871c94f712fc52f86611975297e03281950851295e32285d69497197c2278553090928ae2278484891b1414246473b8bf60f245cb8024835f14142a884f107c206ba130c2610e75232e1eb86510ba921f62aa8dbc8923124469140038fbe1e44001484389020092319c19716850ade1ac86fa80070adc001843f0c5a18cc32581a48f9f1f3c1ec48138aa230ba3abc1c11ac11cfe26f82ce8dff0ac45bc4591945a1cb451a441f93421a1c4d143dd819e13da039c07315220b746da812f8cda34fa07ec7170f8d02c60748036814f170c2f740739c6603f42ef80730cb6029c09785e903b207446c7844f08ae0194058883e825f291c4d586130cb6177c4c882ad068617a4522897513220bdc2fd81b51a15029e039865b01fa177c05385e903b207446c7844f08ae01941ee8843016304bc06580b105c20b641b38bd487bb177c05380730cb617a40ec80fd03a2363c227806508ae2f5438283051b92211c06582d8814f03f471b80730cb61844309804b0bbe17ec1ee8a2f148625c44ea898d134e0d0c70b82ad17aa107c4fd86ff0f4a2afc413859105ea254c0cb80a705da101c5db85f701be07e4632810e8dff26344d382ad02961ed44358e5b063e0464115863d0d0a1aa434c870311f615e41c7818f03022b742da80eb0a1d107e4c689a7148625c432d814b06f21c0437f89fb083e0bb417a8953032e0ebc1d582a305520ddc47d814f0b2a371220fc407192a1e8420f469b8e4a1fac34d45918f4a107e53d8a9e87bb03f471b80730cb6188430886130bf62f546c58705115a23c449a8a31135225cc4eb82ad05ee1b444278853109a2c243d98829114a1f444fe840707ba1a1437f86fd0d2218f45c48501191208ac36384d1064e17d40b18b5287bb101c4528c95191e2cbc5db85f70e02163c2c685c303d201c46388b5281ff05a407f43d1831204021c2c343055a0c7a072c2f7060224fa053c68510fa18f2039c6110c26012c07e85fb119601cc70b8bd50b360f7449c88b111ea28cc52289ab148e28ec4ba89d90b820c144ff8407083e1a243458385014e)) (q (ReplayFast.packedGroup 6 0x204c1558bbf008a154413f805b051e14b474881dc8017000c5218bd51c2e01cc5128a2f0bf6002c51b86470d0e084c2bc85930b2a126447d8617097e0a8c4b88287134e0e341d482ed060a14a2143c9e913f613142c98579145e16e42fd8b21075a065447f83fd00360094240826500c9084e001800b00e628944f485fb042627541ea8d48842701cc0018a251486002c51b864717aa385c517861712e2084c4d386ff05a2065c4a98b5500062f5470b84bf00e6290c0058a250426269c37f82d1032a063c2d6842109560c1414383a889571aac15182a911f6019422384aa850f385c25f807300062f54521800b144a084c4d386ff0b5a1084168818f032a0e7c1c688fb1086019414384471105210e18280630a56128c35d826f1a391bfe4fd861712e2289451b8647145e14d430f82a90dfe16a40cb818f0092254c5aa82a9097e27a42fd830507520e3447d8843085a00945ae88838d4612aa421c2a907fa129c0b786bb104a366c56580b310311bfe1d880b705da14a64c683431a8d084e30b8971145e28dc3438a430c8e27a436985b9126222a42fd821305a229dc0cb819501b6254c4fd8387098a14a44c68b9d102e2a6c452876d02de2a4464780870dfd14a634386470da616e4196822b0c5e20cc40d8d6107cb06d41f242138c2e25c45218a370c8e27a451785350aae154c30f82a913f6210c0cb8953070e14a406d8213131a2dcc5688b9c90870e1c1d6400b80062f5470b800b0b26165447d82a30d3235b41c683ac8017385c00189e914862f540398a25145e002c4ea855b99d227ea147c2ab1572319c5708bad12460654422806480172ae453d86ab0d2e1a6447d818f071e0eb2001c0030016035e2ad8ae9092a1bcc5698b85029e37ba005c0030e0a01cc2fd8e1717aa28c4513800b0c3a275c06b85790b2616544fe8c13051e28e472586a98936165e06f8288851f16542c98c1305561a646b6823f861637d206bc0d717aa1c1470b800300e6289c00589d70aa228c42fd81df1472392c11f828f131e27f45cf882910a637ec4aa829d8a0e32b2147c9d7146216e42a885fb1b9212f42d9818f13fa2e7c4128b030e760f7444d8adc847f275c2a88a311b620d4c25e898f13fa16cc5cf8197105225544298dfa83bf2ae456e8db11b92053c1bb8b13047d035e5ea87051c2e000c0398a270016187415580d70b261654609830b03930e341d440d78e0a2f5470b80730006289c005861d05562efc4aa89d7146216e42fd80d71c9607244c78dfb10a620a45bd41c99c9628e415589d7146216e42a885fb06222b845d683a9032a27f45cf8871071a20940da81d318262c0c54a8065096e1cec32284470909035e38282ab177e289c005855100b62b7474881c901ae077663984f683930aac53b81c91b8d002e51885b90aa224d447888ad0bf6185c40984bf0a0a25cc2bc85b713fa065c4aa83010da2213c4268b0319ee1cec1fe801a8007002c001829c82e7070417b84dd1519000e00588b3000504d65538aaa8037168c0cb8db88007000c005887d0af205cc039870d0bf626dc4d789b9118a24244418979136216e426284951b1a0a3c36d86870c2e23fc577895d08121b444278b0315962c243e38cd9171a006a005c0030af201cc38285fb1c2e2f545188a2713d6164c2ca85b913fa304c26282a30016380c51c8e4b093223fc30b84bf07fa10244b9838d026a0cdc0ef835d131e0bdc0ee435d860a37241d785a3032e0124421842c83bf131449a88f1115a36c41a9845d131e0bdc368884f16062b2c58487c719b2006e2758a5d003504d62fd83ad0752168c0cb82ed00921b44585842c80172f540018e170b261c142ca8c13054627ac4fe84c500e6289c51885b90af205cc3868ab915921a646b6819b1352002c30e89d7080e2c6c1568d8b1b922b82005c2a303361c142fd861719c225cc285895506020e341d683371b920772001c003053a000c459800310fa05cc039870d136e26bc00584951b1a04d437986af18822b4a09ac9791106242446285fb0c2e12fc577895d0b5a142c36889b11286213c05f8b0315962c245c6801a801719d4379400382e601cc3828e1717aa28c451389eb000638dc4d4800b026a28e41ae861713ae077c1e183d50b7217ec0328dc9032a263c2d982ad095a37fc4fe41df8c2e077c0ca83c300c90a1e25e8025090a1aec6ed84470d41077e1558076826b002c382807317aa385c0b98ab903be019430e81950b6204d40a7852c826b2f541558e17177e143a005c705000626a471b8073144e28c42dc89eb17aa385c0b985fb00c604d451c835d0c2e275c1ea800b1b92263c15689fd04a32acc2568dfe8017275c51c82a904a626a471b89eb146224d447888ad177e01144aa800b131e211412881e50c8a1cb444a8b96801716e415680bf1bf60be43dd884f16062c245c68c3300162e3a128c2a900c630e40e98845050e09cc0f7825086bb1c1400189a91c6e01cc5138a310b7227ac49a88ad17aa385c0b985fb0c3a25cc168819712aa27f418084c50da2213c429884d0f8e20a445282b3056a2a4449b808716f104d603189a900e6289c51889eb0bf619840ef861d13ae305c4c782ad026a098c1ae818f0b661aa431e435d80b619840a588471b4e18f209ac661055216e45df81c912aa37ec17c852d109e) (ReplayFast.packedGroup 6 0x9444ff41df800601cc289816f148e002c44f89ab00b6072430b81df078637220efc16f06220aac30b8003175a0ea41c68dd9096e2aca0eec06503a638a20e4c9ed145228cc2dc8a4511ea22c449c85fb0c3a25d4168819712ae0c044ff823b0da2213c429884d10aa2c0c56587c7105222944658933056605cc46f8819079e02f40668b7682e716e43e382b3056a2c0c465854b16ee1f740e48a611172110a02dc00313da002c4d58a47113e01cc5148a330b7229142fd853500b62644156817312ea185c4ec83d513da27fc11d8e5e80b7016c70b40cd983637a4530405b82de154c30f8dc90552016c30b8c39177e0114172884480b705bc30f82a90aa6372429a800313da01cc5148a330b7229142fd861d12ea12fc05b81970b52255c02483010da2213c4298b03159620a439d842d07fa17bc182868513fe1aec40c80b31b35002e001816f00e6291451985fb1c2e016c0058a3b019a14b4409852b0c3a276464682ab13fe08544c881dd1b62077c25e8477032e1aec4ab8685112e37ea0eec215177e077210ac13706a60c441d484f706b60e2434e84471bb103360018a4700e605bc02d800b1186385c5148a330b7229142fd89ed019a264410a8617055627645b78a7310a61b446fd82ed12ae0e1c68340cd8006291c039816f00b6002c4618a771c2e0d4c06682ab06220e1c1d440cd800605bc0398a29146616e452285fb0c3a25d41688197032a255c06d83010da2213c58183e50bad016e70b8003148e05bc0398a29148a28cc29a85530c3e15446d882a9019a27b4461805b1322085430b8bbf13b2255c1ea8af4842b28a45228a330bf625d40a5cb9d05ee2b0a02dc003148e01cc0b78e170aa6187c06688c30daa15444f682a904a636c429a831900b60e1c525405b82de01cc0018a29148a25d402d82ed06021e041d8405b85720e5c51985b9116224e42fd86d1109e2c0c5658ae711961bbc1a78d1513fd002e53b800b00b636c441f865f16e903361aa8661048203340a5833282df2f5410a816e83930f3c26c87c7056a0acc53041778ce61bca0b7c16f17a9052e29381391c7220fa005ca7700b620fc1248bbd066605dc0988b130295000e0398003145e289400581c9116615e42fd82dd137e155443e898d13f6084c4d386df06fa12546c686870e0621ac3d2882710ea2e7c4b8861713a9072600588b30392002c10ac2dd0aaa1bcc3578b8b15a5084e2aa8ca28393002c459816e835f05fc618416f903a0b72083c28b065d002e0398003144a28bc2fd8e1717aa290c369800b035e15e42c9859513f623ec15181c90c3a2754689840713d2084c51b816f0d0e20944148b0310da358438181b506f20c2c6f081f105120ebc10f81071125084e2a885950b2623ec1518699050e084c589814f0a6218dc1c68215075d084e2a880250b4213c20e4c5950b2623ec4fd8579066e1b4c51785b90bf6185c25f8971039228dc3238213134e0a541ae819712a60a3c2148d55131910a66e483eb09190a3e4a986870c8e27ec36985b9126223b445489e9098a0a3c47f883310c221ac205862f0dde1c0c1178cb286bb28bc2c9859511f612fc30b8971039228dc10989a705460cdc6708421071a0ebc1ae82ed1a8e263214ac3370a6a15442a986ef13d2372442d84c5131a09fe156876c84271a1c15185b90bf60d546d883531642187c4c68b9d102e2a6c544872d0c5a18bc0f2843704560a5435180250909072630b8971097e16542c988fb05460cdc55c8699050e36c46e48ae30d76269c4c685570c8a0ab467088570a160bd44a941af80160cdc0018a430da62f5470b8073144a28bc2dc8931115217ec28981af13aa072451b86470d0e12640c7827f134e084c4f4855113f635245cf83c9104a13dc4188e0d085109fe5178a370d0e289432386d306aa36c413f861f078512660018a2f039228dc3438073144a290c3238e1717aa002c0d789d5066e1b4c2dc8931115217ec28981df134e084c4f485510b6616c44fd8d49097a141c5cf83c91b92209427b883118e610a631684370a5d084e34386470da616e41ea8c931c261014200881714e62a24431862d0c5e1bbc117854b0a921ce20efc3551b62187c5eb41c997aa01cc0018a251c2e002c0d789d5148628bc0ef855b13d106be19b8a430da628bc2dc8931115217ec30b881312e227a40d78a370c8e1a1c0e489a713f6084c0cb8953051e20cc4308a8b0dde10dc29a852a851f13142dc881b157e209c3ba88b7156a021c39682b5079e2d4a109c81313d2185c4b8833705a210a45a1853506ca254c4c682f5055a1d220e4c33706aa0d4c214898d032e07045ce8953104202fc17a8b26835f204c4f48ab91b62372453d89a7131a1a5c34c82ad11f627ec0c784c505a22d0c3b6853512a61fb45b9400b97aa385c0398003144a28bc2fd800b042615e42c9859513f623ec0d7861d13aa072451b86870d5107262ca859311f60a8c1438076835f16542c988fb054615445218a2f0c2e12fc28289710b6e065c4a98287146e191c0d789a716aa0c140e441af945e1a1c521864712e21b4c2dc8387035e26345ce8817065a2a246b5428785461a646b642139c2e002c0018a430da62f540398a25145e17ec409861d042628dc323868704ff27542a88a25145e16e4295843713f618b46528b9e8427))) (q (q (ReplayFast.packedGroup 6 0x10a44f489a7055a27ec26286d90f8e1fec3ba88330d9a1e7c3b687a10fda124c5128a2f11da24c44548a37148a1a1c3ae889b12a6065c31985b313aa0f7425b84070486100c27f87010b1e203c14a8119014608cc118852f030e116c1d9871e91370d0c36c82ad017e2dcc64282cd0dd215242a5862f04aa08cc695475d912a10a44f489fb00060ae429a85570c3e2dcc33e82a912a62f8c35b81970d4239cc14983c9075a09b42f54493885222544d38003184e124a393c8350e99124e1568a2f14861b641a18a3d13d227ec26287c70ff61d34414876d0eba1e843f680db13aa18cc25f8953017e32145798b7305920b344b883d70a6a152c17681b50ba2124c15585b301c208a40c1803d01f110a644a8a2f17aa155439385b90b8228942148a368e4f22545ea8727144a225e0978a3c8e4f22545ea89a7137e27ec4f48a2f000628f42aa8339055a131439380db0eda27543d084bf16ca16b42858952907b142c25f883c912b0b746138e16912712ec58c45478182151c27148878182138a015c6010055220e2ff8d1290fb18446c4487586ce36623ecc5ff0fb1218e5998b371b7921165368b5714d100ae5d7802a90871b84603401b8b4a006a41fc6011521209e2e08df887f317141fc481d8cea32ea409c2ad1d31203e36c8b2a8fa717f4368468189061a023c0c2f718dd124622f84908e770c145a044538106114a39cc45f1a45016613880588e4f1b7c5224493956a24c447688a9036a06ec0e081c312e2298c5bb82ab14c21c9420489530bea17bc27f80e309251c9618b8c0e8dff027411b46e388ee19fa260c6bf17c6130236ac2c904fe1e822a2c4d10a89179e0e885e68d5f0ff449746a988fe178a0e6c1cd0cb6178c2f28e6118f1073632d85e30bca39840ea81cd1b1d1a8e74e88870c81036e26285b901b5053635f86bd0cc21a8206dcc21098a16e43a68a7307aa17fc3ec8dff0baa1a146b840ad815a053406d46378d9629f416c461b890611ec35f436f8abe20bc1b7826f0de9186665784e08b4309bc16b459798422cba168c2d112a9164667585ee8abb0f544ec454f8ef21dda294c3d505b20b5c05981b5163912ae0d680388933274434389d8891b386c514444393ca1a1c4f644298cc61bca133c26704da0eb21f2c72710310f7625e855315650f0e2658bf280e703040394385986a27ea1aec4a308b50d6e1888de6869f113c538432b80223752168c9eb13fa2dcc4c742958db20e1213fc6e304fd0a3e17b887885172494635890c8507192c3e9425189ee21dc16d81cf0ab9085650f89e1048627ca0e4c1950b6506ce18b83ae82df115c0d940038006002c520407381722032005c00300e6288c00580730006186430d8a3d0bf60cac7228a2d039215542dc89510f1a262c0b782150c8a09444898b4e84a328d436d8e8705f228b42dc88e9125a144c4f386d1109e214c4268b03106220a44528d9f171a18bc3168591126e0f3c13e848f087e1f8c4fc8e25010e1c9210ac5550f1a262c17c85fb004a1bec246833706b2279c4d280bf055a32e20b7c5550f1a262c17c816f0ade08544f389a5017e1b7c1568e250f7505be2aa802502de3772109c5b9042508563348561114e1bda109ca95101a17520f6c97705f225020efc6df17f9072618b80470aaa065c2858b4505a2164c2ca8df516b505be25c8a2a827707b46ef40d780ae203c2a7400b9c66000e09d88b30276035c001816f0c2e276409d800b146629142fd82dd13da15e443e8ea513fe1b445b1824282df04ec459800300e6291409d82dd12ea28a42fd887d13220bdc368884f02de22cc4e14173970a1bca0b7c87d13222c2443a8213135504ee09d8e1682970c2c1c382ea8277000c09d861713b2291c005857900e628a45228a330bf6164c2ca89ff1bb2344c4f6814b113e26ac5ea816f0da20bb40b9899103921e046fa41738aa2164c2ca8dd91c7e0e341448c67112639346f883dc82df164c2ca8dd90c2e276451989ff080e15e442688a50b2e14020a5c13b0006002c2c985951bb20a8430b8a450af201cc5148a330b7217ec5ea838902961b4417683af0752065c1a9895705f226420a5c38913b228cc4ff840710a6213441488a51c5a31c4280413b8006291c0058073148a18744ba813b113e26ac5ea8e17145228cc2dc85fb0b26165425f8dd9054605bc0b9814b0da2213c581873b0919052e4ff8a3311ea22c449c851313da08ec0a586d082e70c044ab8197071a3a220a5c5b9109e214c426885516062b9c3e38829114a24cc4658d9f056a05cc1e786ef068e00aa09dce1717aa000c039861d148e002c52285930b2a12fc6ec816f12ea28a451985fb0276052c4c8416f8546191446186990d7504ee2c985951bb20e241a983050505002e0b788b30016385a02dc5091aa1002e02d8003001626ac523889f02de01cc5148a450aa2204c30e89d9027626440e4829d12ad07261568343146616e447a88b1127217ec17c86d1109e2c0c58487c70e3236846688b81153e2ddc0dd8a61099e27fa09dc8130aa207246e48367097a16cc0c7813b002a3a441ee41c986220aac2a88bad15c20ea40ca838d1c160b646ec80651c1a111c297413b82762b7202dce1700b6000c4f6800b1356291c44f816f00e628a451985b90bf6144c0e4861713b20f540ef8991055a) (ReplayFast.packedGroup 6 0x223a195c4bf08590b4e0068011001e1c34385870510921324423881110720b4c343880485a71c2c264832b001e00440068705108e218c3868849084222cc48d884b098e240c67387e5055a23dc4088839108a200c2dd87c7109e1dd44358851100a16143e9870306f20b4a210c011001e0034382832b159a211a1efc4cf0b8e1f1a1e2c50718a90e9e05e84e286c310ec344862c862b01640ae8314867701640ae85e9062b11fc1e2852300c90ba630586d11502358214fc33d0675089648387fa843327c426289de8217042c46f89da841f230c523413b940628343238a06821b275c1ea8a268217237c5dc41058eca0402081c6db0dba281a074ce0b00c9031e0ec806480bb06d4167405b88021014529404d8dea1bcc1b08b36807713540c3403981d200e4284805b00760da402e8427084201346328064809b0c5c5a08289018e0c54026810b06d20c5c7088219074e0e3c57b801080bb00ec1b480e90072142402d8317008e0174152829f00ca04140638315009a040c086820f071e0baa082c3171681017601d873b01d21c940e98065062e011c113803b06d200e4063810b09562e1402e810387be00442078bac80bb083c02e403b8072040c085850b172e00ec39282d5016d040e01c850b172e0ba2074c05b062e03440c88bc480bb0e3c02e403b8556365a01cc05b062e011c5a280e9020600e401d8b9719c610c4261847914ba019201dc05b1546011c18b8113018e00e40c5813b020a00ea01cc10300b6011c18b8113018e2d145cb8d97062e011c15584b5044e1c9421981ad081e00e209dc1cb0276003a081c047062e016c08980c701aa03a418a804d1546062c081840f020b0a240084103808e0c5c02d8113018e03540748315009a0da45a281dd07be10c421686170962109423d86f881d30c5c068819117c1016e18b822501d2016c08280d102062d6c30b8e3296b70da4708821905ce0e9a1adc40f085904161128617020a0c5c5f0873b032e365a02dc10501aa13d41ad847f00b5237e26384c513dd0c560e58369062908960758105062e011c5c78b7d11be2d6c20780e90449237e18b804711bd2e3e0828317008e031c0688103175e02ac5c78431081e2d6c46fc29f11bd2ebe00b8224971f02ac1ef8dc900ca0a945c74bad896210ba5cbc6171b2d04162858e17020a1cea5c7c22705c60e9a5c2c08300fe0a7c1138923074d2df618b804717c210cc218819108f21f066e487c100c9089601b81cb03de0892174c31705b2011c174822707462f8428582ab1682365a174c317008e2df4174810e96fb0c5c5a08b7b832e385a24ec49d095216d204fc09f028e296a5bac4c7141d2dc640684e48ccb19942f481d903a2363c23a806483670de40cb81b28abb27b42ae8a2896432c844f44b6583b217925aec4b3178120e6008800d001e20e25abc6050da12d560c581b2969f1de427f457f881615fa595c033005e34e4468457f8afe320255dca3d1576288a593ca3d144618244e94b2193aa0f545124b1d8cb6354a58cc8ab03aa019219dc33b14c52c3e0178ba096170ea41d78db11b9209c40aa837695eb264c13f897895c7292c4e78add8c12287a568cac50fa504261d6810907510c3e187804712152b264808c4311f92b0e0238ce29577182c4b74ab9944e2c445184aa783aa0882551c31717dd2a460e885e894f728e42dd8a2694ef01242174a7193ae27f45878a2694db076461541cd8b86073252fc2a517bd297615381d30451292e2fe860313991ae6153822904de1ae202ec18b00b928ae51b8a250c8e290a4a0c6090c16257a3c1c78306691d764f6875d13fd24be12086610c7924a66d883aa893312644e749218b8218ba14dc29b0335247e12086650c81110e22189e2921f228447289290e8d226644c88dd12421d1a485c2a111bf07c411348c19462289c2dc88c0820f041c19948c18bfe2a5a261c433086211e426148a7995e2dc2451c4c515750d3e1a78064913719bc5d9489780be076445548958c0e357a012c5e9004a17923c1c2350499029e20480a68eb300cc017803119d907ae2a5881881471b6436f8a468017028c4f48a2f134e22542ca859311f62914005889703d616e42e08a25146e28f40fec2a30cb61a6435b41eb948a1b7c00582ad13f628bc1c2883310c2309c52285950b2623ec2bc8a43147a0d0c26281df0ff6090c4ea82ad0dbe1db43d08869104a09d4476893111520a8c25f8bb50d7e1a1434c86450e0628dc377862f070215242a5822f04661d0439e8c030f061d642058b3516fa17e416681fd03d5225e0518895134e27a44fd84c5145e15e444d85b9144a225c5ea489b948a26fc1be86df03be21a43818bd50d0e155451e8495146d20564e18b6512ad1d765b9895689270034008800f102910a62658212884b11f426141cd899e102458d40a3800628bc44a8429014628f42dc8a250b8228dc4f482b90cb610943d48ad7039a27ec4a98d5315e5109651b8a250cb6269c28988a314860d0c15689e9057207344a980bf190a0b24166897105da06d415585eb04521afc2128044814710a444a8493144a211452180a314790f7615281d50e49028e4f489a7055a27ec26286d90eda1e843f6834309262894214889500060ae4051865b07ba116e05f8af3121e0b321eec953039b18cc0e640a3912a)) (q (ReplayFast.packedGroup 6 0xf5456c8a828c6f13342c380e309f912d625386a0850317d414085ee87f70aac173c4bf1af10a166c9829c82131b9c0844251899a1caa107c18f0d5a12f43c8420394962b720f9c6b717c61a820c5c03f020904ee1548d928027004c084ca2b0e0a083a06ac50b19c1004e4b98013131e0bdc5154013915e0bb45cb86cf145628e432280d5041e004c08480eb18262dec4614109815e27f46d18a3105d6079439688251596042403f818b03ea0eac0d68dc905b62ba425d80b313d6206453e8e16821302bc1758b91182607cc142887702121aec25d8dc8815f0e341c781e0802703545cb86cf1456368c00988af04060942009c8af01aa12d41078e03172e1b3c32280df040627f435a82e71462000c43a813b002629544d484cd0b0a28ac6d18a271472192c3248a7b115a24d447886cf1a7a1c2c1fd87fb143610243e38ba1066e02ba128c9fd115e12d41078e0305da29ec51c86450d6a1aec5188e4b000604ec2c284cd04a207941758379073235a43818cef10d627ac3f88e170c6e29f629a885084a30bb439688251c2e2b2c0cb88510a162cfc29a811114fa27aa101c4a90c66385a06aca31115e0bb45cb8a270c3a275c5158da312e629ec51c864513fa101c10189eb15d203540da8b0518d20f24128813b099a0fec5234b0593ae27f42038817103e2a6c3ed8a71165e07fc3428d6f0835080e51889d713fa101c513810d040629c40fc81ff160a2302101c82510562c0c3ed8c6904061062367c6cf12e62eb44e046cf8d9e2ebc5d689b6975f1b3c32389bb175b0bf45154ba185da0eac0cb8b9797421b3c5cb894f0c8e25325d0c97312aa2e5e1808a2a971f37241d583a9032a05d61548064815f0ad415987c50f661b2c3628c010e361484315843b18da0c8a009c0af02ea004a057c0af02ea00525c3c69115812df61868bb696eb065c2584b5b903213842658cf4969f101c26687d70ff613fc55880e30d352d163f684e2967306ec1b08cd895cb065c18683ae913f028c71d89ab113e34fc47b489f8cba26920d7c30b0751003615584bf0c2e003c35f865d0cda19d45698adb0392065425481af075a0a4c00646c7862e37aa1b0c6c30d8e1b2c26e4105820a138a09ec01f15c9027e00f809e819f17041b04079819e01e2096c12d00f104ce09980788193032403c4139827201e204cc09900f1005600a813c8027004c09e40ef802603ba340c0d30ace2ce2334c0b31a59198e2f380cb81960b62051c0a3113e26a22d7c2111bae2a3a2bbc66318590dbe22a857685af065c28585ae84d70b5c135898a85af0ab44d2838706b2244c0ab86f484d738cc39d836905ae0da43c686f502b60dbc33b826f0cd2120c56d86810ae1055e24183ab0752055c13580649683182c6bb4b258d92101c26387fb104a090c55884ff165e17d42c380a505022e8257bc40715e313341fdc5c107f52ba606a8b868e8f04843a34ae58a3614640a183b714b52a8e5098c4d143921ce1d883a902e221ca081c10314761b845074a9d887636b2541c2ad0eed29762b48a6892b72c041d841ab83ce06aa48dc9ff099a283a48bc6990d7505ce574856502e636a2483ca73152d240e040807f0d4123ee4ad82ad12b103b64d582ad132100de076803691372dd44f6488f8c22226a0bbc177111d1b3e4b6864712d10546241805902a1130e4818b3682ef256417c893d15de065c17686cf12ea1c144b9896f1186130c0f084b702ee0e1c4ad82ad12062cdc47d85b292070dac6ba48fb959a25844228969096e164c2548965103a2cdc428895f11be191432e8a9312d9237e37d8399074105de1768aef12b20be449e897512de065c382817712e5130e0cb838f02ef130c2b4817691870a8c6f9488f92ce1c2c4ba485d832e0c4c1b483b110ea0aa45698b370cb121460cb850b0b6d20de2e287c7034e17d212fc25f128d1ede2b286fa8ccb0c9c3db851e8cb30da437d425b906e1962003c25b0cc6314455b800702ba1992065c0cb00f1212e05682d8804f2a0c23f80268f6f1e5c3db4849969e1dda34cc6970d320782214c63d09461902132cb03159610a20a8c32f04ca054403248478b8630420ccc39b03312106696853d10b920e61c5832c900b0e2c0f040e981a21cea03dc0650ae20a945df407980f201ea03ec31111d63724074407b80fa01ec0f04803890213da3f2cd930b6d1e466d8838b07591d960cb850b15451be64f4853d1415148e2d985b1097e143a264cc6d153a2942261ca69075500462858047002112c618b8ae489571e4438d8123046d124e266859688f3131c6d54363809a19dc2b583630ded0fee2c283fa8863198c37985e3084f11fc592435f8dee15ac5324351890213c212fc3d51289096e1af86f50dee2adc33b867902a239b40e8825e828f0b2c163814704b60d42169c03f0d35078647d82d31bb1053636482af05621c7c5a981870d2617c201ac6e11081009e3318c7c801b003426488fb0e163762006c00d10a100666fd80bf004d004625f8617086500360068dd8801f0aac30b8bb4801b10c40078011001a245c213803500320aac25f8617044e088c0a6831103c1109e2188615084d10c624988fb100a10c448d84cd0b0a373441c88110e0a304a218c003084f0044007800d19fa0044007800d006a245c1858226884b0ab457844218972) (ReplayFast.packedGroup 6 0x282c22f82f517a2334426d85410dde19340de802111da06dc51788470e3e1e4c3d98237024229843f3871b0c22275401f83f90bf6166c6368b530fa20a5413b820b0f161f6c1ed403b95ce1b641a1848703fa1c1401d86ef0a2a000c505451591da02ec010845f0f661b641a182ad0a86150407e83211026095460140fd8a82150c47680bb08be1b6415685150246136c4b88613144a28bc0e180fc89b723b40108c590787211c517403b896e07f4382895311da17ec24380810176008422f86d9055a19143748003141600ec0908123023e0f0c3268651146e289434c86130c221aec4b889d5145e0a5c17a803f108e2d4c105878513f622940a2403b8176008422f87c50f661b641a182ad0642204c380838106fe068401d851a878702ec12c864511da008422f8c030e8e28dc32a869903821aec172c2ab12e107f638284b716122b9c36c8343055a0c644a981fd13d232144b882ab0d7e1914377800b0df107f605d86d9055a0c6425b81b5057207f44b881c1144a0b942c984a914161ad44fd84cd105d0b9625b83c317c617ac15483f11b26072403241fd896e1b9c155830b0d7e08841728a5281772c2436c83430dce0ab415c831915560b341768e311bda385c48d80bb03fa254c05f82f513d225c41558613175a2f8c5f284b7078719c433e8d93039107f605d82ad0db20d0c5848aab059a02cc718891b148a23b43738e171bda007c176845f0f8a2b9c565819703fa2ec446180eb13f6078424384db13d213143e385bd0006282c37c8a2f0b9e161428c86ef0b86171423183c3088116f636c89fb13d213143e384b711da2b9c56580c505521d444ea80930b7a2acc29a861f0dde282c32286470d6a1a5c51b45bd896e164c25486f90b791d4625b863310a212a429a85bd95b21ad226dc4b70a0e331c6bd804b094a0fbc308842a83fb1b9c70b8ded032e02ec15686d906862c2455582cd016638c448d88ed003e0bb422f87b315ce0aac30984b1018a0de414a880f028602740d481e112460a4c0fe8aa70d6e28dc322822f04661bbc26d8dd313d1136e00f854909b62dec39e41a9832e12c44768ae71596057c0bf817b0c66373c4ea850713d227ec26287c7012606a42de871f0b8628ba2dec7690e7a049c12b853d0ddd02ee15686d906862c2455582cd016638c448d8a25148a23b43738e171bda007c1768ae715962c0c05d897105ea254c0cb88c3176203ac0f084b7175e1d442fd85351ac21bbc51b86450d3232ec30f8d930b792ec608781110a16012a5d7cb09055a0d0c16686e71c2e37b436c8aab1c62246c51280bb12e20bd44a98a4511da007c1768ae7159612dc06282a90ea214d430f8d930dde16f650589e9021616f23a8c19710a216dc2d985070b2627a4590810b0df21382062c19717422eda05dc2ad0db20d0c5848aab059a38c448d86e71c2e166c6f6801f05da117c3d98ae716060ae418c82ab018a254c05f80bb0ea22eb425b8be30d7a1914529869716b21bbc2ed8379146e1f1c1fc8295101e08bc28a854c975b0aac05783af14a6063c1fd81e1008a242a3a8c003141628bc2dc87c7099a27ea062cded1c620aac0fb82ad0db20d0c5848aab059a246c47683970dce385c00f82ed0f662c0c0788b75032e2edc1818379015e1eb43d7880f17421d440a1809d0bf6185c0628d03152e275248dc6e71c2e37b417682b905ee0be4382817712ae0aac5ba8197176e02bc5d080030c26246c5148bf114652e8625b8be30d7a2f9402c8ca0972f1a6431e4b7b99161f1a323c6d90b92193c3234a53875237f4585482f945e173c51b87c70cb616e451245cf8b9e282a3e8c8ed1152294a3e4c6131a811d1e45488ed08be1ecc14a880f0462047c3a345cf93f6173c517477d8c260aac33bc30b0451191e3d9893b0c52300419245cf899a34ba27ac2590efa13d22dec6470ca2194c22f87b316121b641a182ad03be33642de85cf180208dc6298d248b23101c343859088bf117c49844f58b9e32d222fc7051271109e1f7850509e910361dc8c3e87f311b423586ee87b700fc614841d08d2119c37743bf948a0c04368884f16122e043e8884d127222c447a873d14660ab450d84d504660fe21ddc3bb0a32320422f83bf091e0f6c3e4840c872b290433b861f072a29140018427148e19c41538bb117c61afc18580af0b560eba33bc4271c2d0e5621383951c2d177e3028a32872b155c2ef855113da187c0018427148e19dc4d5882f132203b41a18ded1c660aa45f180af12ea29145238ded1c660aa457286bf12ae0e5425f8b0913b2213c5b5482f884e154c30f8a4703b238a46f646778c3e000c2138a47148237b4154838706aa330a213c003105e158433b842704da1bd25a7c19b03c1109e21386770bd519e64ba82f71489177e33e8a40884f177c4178679084d16fe2df8b3f85661db20b2c7230e7a1dac38f83b702c92c160578d3095d312e41f6843487270e4c0f04add880e1e9c584882905022d3a56cc6450ddd2ab60c7879087230cb41c9839103c129f607180e114a508961128c8082db038c0b64a7b879e176253cc5fd1465292e52581070a5a14c425081e0949704dc53c4a1b8c0a00d454648af860200fc55646ff818a000437f40f387fe0eec66980f3083121de2c18587030d21d620389ac8d9f0a4c73f46ad8b72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5448e8863125903a618082f711f22404074836914c906a61318b36834324e40bdc7051269049e044808f155e106a08eca471c962ae2079c18f0b56245a062c313176d02ee188874e8153141457d403b80ca364c57c402586861b9c1568b090076291405489750cf2385c14782c9145202cc6f68025170230cc4ab89ed0a0e109c0258cc6804b37b45848343055a00ec0548679059202cc5228975051e28a405d81b7183a1b9c70b88f50042117c3d98ae715961b6401280c50e821cf43ca875309aa1f1c08e86ef0a6a14f44f6842713b2183c4ff86d110a6213459d88a5024e08dc37f80f31801049e4ff88f500420ab449d8c59077e318c7568956823b191c32a40c58a2619e416480b307f215043778469018a27b444d84e0818b25d421385df13b2012c06289570a0e331a062ce6b16d500965848343055a00ec0548679059202cc5228975051e28a43738e17148202ec0da8ae70db2283c06283f9004a1bbc2a4846713da109c65589d90a0e183c44086d0804b19340128a3a818b00ec5848a45015225d41478a29141e000c1a180bb036a2b9c36c80c507be1bba062c0bb00422c2401d8a45015225d460e845f16ee1b9c70b859b06860ab433c82c9036e23d436c854d183602e43e38c590b8628ca054c0c5015237b2062c6e71c2d02a601d8a41055602a452280bb08be1ecc36c82ad024e0bb417c895716ea02bc1bc80c5052a203c00181a104aa283c091811c824f00ec5208a45017606d45848ae716061b641a182ad059206cc0938a2903fa00ec52081271452184c1a186d916062b9c05d81b5148a2c2415682c90366276405982ab015207dc010845f0f662b2c0cb831716ea0314110837912460a540bd81a104aa04440e385070efe27b411d80930e81049e01d83430db202ec5208b09055a0b240d4809d055602a422f81c3037604740938957062e09dc5ba4127855a1b6422f80bb0076290405481bb16120d0c16481a9013a070c08e8b0315ce06d452281b3055603c409341b381660aac1fd86170c8a1c9437789570a6a02fc4f684270a0a28a427c83c91b3e28ca0d4cb0906860ab416480b3015200ec5208a450176117c3d98ae716061b64190881306f2068412a8b7512ae334405f89ed023a06a41fd84270a0a191451486ef146614d46cf83c909f106a61bc8b75055606d4093c0450ced04760fb88f500422c0c2fd80030c26185c5078a2913b228cc38b88470e32296a07ec50519c102a601d8a410f662c2436c83430dce0ab46f68e17055602a41648b810286255c0d98320815300ec5208ded05561b9c70b8a450f660bb417c895716ea0de4057880f018a047c0018a0e807737b405d8021036a117c3d98ae715961b641a186e7055a0ae418c803b0e0a28f470b8197037a25c4155831709622edc1bc8dfd052a203c0d08255035203f451281c70c261dec3bf80c504421c94491817f023a1d041fc81270152048c505821713d2152427342178aa20a72093c19709620aac18b861304420314491815f0ece23b453083c3024d04764768141023a047c33e8a61141617ac1d983f30aa2382207ec7b3147a065c4b884b106f2203c18b82ab042e03f408f8a0b000609de06280ae842f1ecc1bc880f0db20ab40548b590f8d03f60d480bb0f6628f40cb897109620de414a82550342203c476845f15ce2b2c36c8343055a03f410b815f02fe09dc37785350b620a741718b7113d109de328827685c7141c2114217832e25c42588317055623b449180c5145e0b8c00182170e2e04543e38507021506a605d87b3147a065c4b884b106f20a5412a81a1101e06d4010845f0db20d0c15680b3028602740d48a2501fa0b8c51288ed15961d946e7850713d22c844fd87a3098a152467f87c681fb25c418b80bb036a28f415588ed08be2b9c58186d906860ab45d1822113aa17ec0018a2f14161c5c09080fd0e3209dc37741a9813a050c059819709620c5c1558613035203144918220837b00ec18680bb00761c1451e86e71c2e07dc0e08a25036e06f4476802108be1f143d98ae70db20d0c15682b9063227ec1ed80030c22282c0258a2f0b9e13342c28417108e12ac2438c6d0a2a203c377851908c630021edc3430db22b9c01d8705147a1b9c70b81f70176065c010845f055a0ae418c83db0096105c25b80c50b7a0aa428387e4882f065c46180af03c22b941d580eb0552333408743db832e1b9c285875119c202bc57283ab0552332a01dc6e71c661b9c01d8e1483fb01143be403b8176117c36c8343055a07f4382803b12a62b9c0da81c1144a2c2464289e905ea0b24059842713aa00fc6688bd107b60f7c377854108ce282c4fd8025146e28bc202c6070b821642012c65b00490f7e32285e487b707040de88ed0b3600845738c590786153437789fb07be195201dc70503fa00ec37382b9063225c41858bac84ef0084391873d09ea1dac38f87c709a6049a0fec7050bf602ec010845f0f662b9c58186d906860ab447689530006282c0fe89710c26185c51289d5145e070c0dd88470b721f1c38c84d518021e4c39e82370a8614320fec0bb0006282c2fd845f16122b9c36c8343055a070417a8a2517a2334430884db13aa28bc1fc8541007e1bbc234846303fa10142c48691092e1f5420b41fd8176000c58482ad068607045128ae70db2) (ReplayFast.packedGroup 6 0xf7c3b5456d8ada2d245348c0c8a9b0efc16b41c587aa2a5c2ea82590389151618382d682cb36c41d4404f809e1f42003c007009e05922a0c007009e21da28ac04f000e2b72286c007009e29f2281c04f000e2d6a27ac04f000e2a72274c007009e2c9226dc007009e1efa09ec007009e04f214fc04f053d0996003804f04c9132602780070991016e003804f00b5027e003804f013d0536027800702991356003804f19e5051e027814685a7001c02782d2838b013c0e24091800e013c04844d3809e2c3a259c0070a8912c60038bfe8957013c32b40cd800e0332039c04f000e01ca06bc04f01ad084e02780070425125e02780070d3511a6027800709d1119e003804f1801118e003804f1a2d117e003804f17f510c6027800719ed06e6003804f0371109e003804f101900ae02780070055108e003804f16fd105e0278b7887f3001c60d43f3800e013c63643e1809e001c6014005800e00121efc0070e410f76003871a87b7013c00388428787001c38f43bf800e2982190c007009e29420c3c007009e061a183c04f000e1d12038c007009e01c217fc04f0e81015e027805685fb013c39e42e3809e298a16bc04f16ed0a2e0278b5284ef001c0278b5e84c71a64469420d880e228a0ebc607165d074e1a98838838f250460a8968836f142c53b41a18c2e10aa0bdc96f037a288a0a9c9fd07ca27aa06ac19701a9001e470800711a104a634b88ee806712fc0cb830d09862142018c1d710e200be30981d706ce22aa003c8f5000e23b430185fd11d2232446e870510fa23c2003c8ed025223542668007005e233459587590ff617042dc8acb11ca2374018843111e100c629e88e9163a1e8a017c02f11b21c4438a88f111d22b34462402f825223542668031005e00cc47a85850e0a140c47888e90ffe159424a882915fa2392094c8ed11ea04a4478870d11d222cc462412982a623b2003c8ed000e22fc00188d5099a17ec018802f006633b409485b905ee237445d861311d1001e00188d5099a17ec018802f006633b42e085b911ca237400388f102a71c1447a41298da22d8c1064127849209040998129089a0192005c65d154226340a9812700161bd20a9c65d154228943798ab7086229a43098026824f19744ea86f50ade27a41ea8a2f0b721974550898d06b2269c45982ad1416131c3728153024e0aac3b68971102e15ca0a9c359134e29a44598a0b0dca15bc4f484c70cba2a844c682ad07aa28bc2dc84bd19e21862093c04f06b2269c53488b314161b942b789e9098e1974550898d055a117419b8a2f0bfe0f542dc8621115223b435d8a450d0a077c3b686cd104a205c3cf8b870bde17c42ec8401033e070c60084ab18da0c82005ca690cba12ec43e8a25145e002c4b8861717f1002e5228b590ade29a41ac845d066e18844fd804f134e1b7c30081c1055a27a445486e7098a0e14005876d03be1ed450588170f421fec41285850bae314c64282cd107e2cd432b80b904ae30dc18f8167161d03a630b8d40811f15245fa401d809e007439b8042809f013c498408d896e2f942d6408b8ac63322035c2ab00d500361fd800d011319cc534406b862e2e8a034c3591226054437a4067825a0192029c53d0f4501461ac804d02a21bda027c04f12121c3449c404f84ee054c047890101d20224045808d11f2049c02786d110aa2bfc08080b3017e109c488404f80ce01a4028806b009e014c42c817b0341049e0938914811b24540a9808d11fa06dc093c90d124a03a43018407024d06de0cb830b0a1618543b2804717c20f740758ae900ca05640ad8b8503c212cc47982d682f7054c04688fd0c0624b4486866d07f5054e028805300ce01a4035804f113203a40a9805100a6019c034806b009e226449c8263123a213c4298b3b02f624940478901070e24140128935011a23f418585fd125a0aac0db867315a629a45f541b7811a23f41fd828a82f7215457f817b011e2404074892d011a23f4044808b16ea23e408080bf159a24420d9c84f0fa5054e3e98924811f054c047891d0366242404688fd0e2224b40e3893482a706dc48e808d11fa0c1c3888715126a24240a9892c836f24b40e981b6851f18243684277923a098e3858938838f0da45808ae082a70aac39d8369167a0ec41c7815281d324e40e380e911f20be417f8901121224b40e9c08d11fa074c0d042378c262c5a0e9c2ab025e0da40e980b7166e0654569865881d30bb4047890105e624240cb808d11fa24b41558b75176e02bc49c84b70e0a24d453486730986237c2d9408f836624240cb892d0366242404688fd15c20da40d0408d926224e40e389151262023418088f905fa2424176893900ce01a4028806b009e014c42c8089011e065c074890f080a24342858705125a24d42618ce0842f15e4319420b86a62c8a074c931011a0bf448489390e0a03a449a408d927224c4496817b011a240410588631239082e49c870b126104be1b48e26811b019c034805100d6013c0298859126218140fb808d01120ae410b884f10a621343c488a504162b2449c8931038e24e4033806900a201ac027805310b204bc6738919120a24542668bcf0bda077a10bc93100ce01a4028806b009e014c5ab885883fb0f8427841db84ce076a0e3c70b123906f630586d0836f24240d9c713126a)) (q (ReplayFast.packedGroup 6 0x14cc05182630b5e164430fc61f1c2d098e120833304e219020cec0a308ae098c00b819c84c704c409b8263147d06760ce80a317aa385c30f86a50eca08d20cec0a30a62113c0ce8a4a8d4b1b5c5238e210102020c22a8e430a651a5658986b48c7f1b74290460989c2138c05e84d48bbf22a44d38a370246047c1cc456d880e133458d44f58c5e13d4316454f82420c8a239c4cd0a9e13f2234c48308ea18fa21cc47309ed0e965e98064873310f421c854c86930bcc1a4436b85620f0a03dca0f00f628043858a0a86c31bd44498a68860f15b46f241fd86d22fa20b3c16702d630da03dc07b141d04d61838d3b092d02260fe85de80f701ec4d9870d141501ee504808900f60e6435286a70ce62b4c534856b032a0eb42d98127852605fc25481e080f70e6450583a5130201ec4e483fb12ca0bdc25f81350df6214419b835912962b344cd89dd055a3214584884f037a049a09aca0b074a260403d89c907f6259417b84bf0a6a159459b89dd06d60aa435f85fb0c22280c36883a51302070450582f7109e0d845b38b7d129501ee1d2898114161af450186090d2a283450285b900f611a44b281c1026a15943a089dc826b0e944c086bd140611a44b281c10d2a283403d8a0b0c121bec19b8359026a266a234c6bd140628142dc8a0b0c12022434283a5130211a45ba894b1bf6214c4148b2f13dd11a635e8695141a01ec5018089074a26040578387141e1a5c25488f7140e11a437d839b0e8d01ee1d2898114160bdc17c896512962dd40cb807b015e237c3a344699416182444885350aca2cdc4ee825307aa1b444278b0315962ce45c684688e8f2f5c6ee46bd8d2a21145064237855608da359c4bf0c221ad2044c08907331a5450640898112049e4228a0281130224504810307321acc09385a50d620eb2359c3991412022450583a51302042c37d86450cba2b4c50381950b760eac1d682ed05562594229c1bd0c16070452643999412282c1d28981066e0d64534899b097a19cc35a86bb0bf60aac4b282f7038204d2081c10314d215a425e86730b660e8c35d41038206049c56986b11795049e25e8d731bba1acc467410382161bec0e48ad280cf091c120812703c2112422980668113282c1d2898102061a5417b82f9141a25944a580af0112282203dc5650ad62cdc2b4836b00f5022615584b70d76022439e41039416283c3b48a0f07320de4505874714121aec35e810b0cba2b4c2fd8a07020607242bc86d1109a2b1c7298a048e8f1d1c0574765871220123a3c4b714110e661cc8a0f1412282c35986b11ae61da21ccca090732282c1558965141e1d1c50187650ed31c145064765821632f23a3ca0b074a26040e0860b0e0a283408586fb0c8a197450381bd0b7629321d2ca0b074a1d1a3acc2ab06220ea23aac65105c51d460568b148e8f28344318a088e8b2044550878d04de2b6a3a0cd4b03790d4603e856303461cec66485ad031e0d441cd874103de03bc175474195da177a1a8c07d05560ea4057835107411cee0cb85070116372470f469594160e963828a0e834f0aac5db407587460e9416f4071914a01d454d807110761a5430184070bea1db40d3824f16d62af4169473781ee125a391c603173d171e2dc8b0d0502093a070c2b101c202d462e45a7879a17521edc6e10eea0f6a184c9e9098e00d2105c1970612082a221c025151910d61fd8b750a1d0fbe30883ef0a0a12fc20f843503aa012220fc5051b26316a11ec4390a76146210dc31717cd068e18284bd096e02bc5c740038006068c39b86f48347318453485690e75000e0d186fb000629a20d1ce8718c22b4c1b68723159a1cf442e8443047a35fc17b81a280073a1c630870b1546065c0018cc883473a1c6308685032e000c0d18499165a213c581821b19923774322866d091a2e6c5b7421b832e3a1c0e5c30d0985068e25f8ce10217207459b40039d0e1a140018b370b4e2072001c50b1d0e2b340cb8c6103961a143a0845d0ce612f437d8d730cb21aec2d9833706b217ec0018d7f055615e420f810b047a0ab417b86d1109e213458481df114a2aac1648c1d0346381410d85c70db11d0628584991d0e31845348ddd0c8a19b42468b9b040621746bf873d047a0bdc0e08d088e7b0aac5df473b8e162a8a39bce8715a615ac391caa30e163182390c1e519d91c7e4c480bf129d1c6e1e187e08e2f056c2db4115831a03ac08a45cd85961e843d4876d15ae17342734715823e030c1ef875482871ee465f409d813a050c09243a78dbe18b4317843b087a10e41188233045e0c6c3b687ed0e2a0b8c29f83a68e2b1b7c1f983210b1635a218dc6df056a0c6c1ee87030b160c82389ca890eda18b431782b30dff10f421c822f0a9904ce099832e8df321a43e2886b0fe214fc27181430a351aa602b87ea835b06b40fa466f8cde1aa236cc0b90182153234dc9ad0e1a276233bc6c9055e0ac42ec80050f9d195e17f879c8cab1aec25b84bd155a0782288c85f0a210dc60ad837105b1093e127818689eb08c411784f48c8f361403c461582fe359a2f6c2610c85177e03c84f2891f2b4c37d8b49055221ca244c48f0912106a063c0c71c5115061e185408b9f184462f45bd87e212120e5c8b1113a1a1c45040bb839602ea2c8c1390a611626327864d05ad14e629c84f48ae7) (ReplayFast.packedGroup 6 0x290c0c783ab0b660c1425f898d13aa00943fd89fb028a28ba172c2e5031e04ac46d42e583c212dc0e48065116a32ec1ae839483b3095c51b8645070e0adc5158a430c9e19345228c6105ca190c2e48b15065a04c40ec8065055208e432a81e10952128c1ca41d983b2263415b8a43072e189c51b464383b2263415b8a43072e28dc6d88627846e189c4b84631888e0782313c95305ea22a44478a2f13f627542e084070c0e00fc0eb8825105620b458487db0e5e31dc1e485e9036a351432b820885cb191415b8a451456095c51b86271b62223c51789fb13aa2bdc2fd860705ca2c5a148c2a305221aea126c5c1049918ae151828d0d75189e32282b7145607645228c61070e28dc196862b0556189a315c38707520c2c313c85f0bca28bc4fd85fb0c2217042668585049b249c4ea41d9870e0c141a9874f075207640e882a3049a346a0bac5530aae05d45f186bf0eca233a2f1c1370b2a14b22e7c4b70b2616ca2e4c137065d15fe67382568adb12fc378418b92a627a40c589d48ac3184c155818f162e1e4228fc37916e90c9e5b9898c84b7131c12d853f023e15843da8807064e18ac28f4561898e30ec3ba85c90c52189c23386648a9f155437945458b82101c42442238e7a184c15587c9008a07cc148822284af095c5224539911e225c6e5451d8a6e131c45345098b0227542b689fa84b3184c0f986b705260a34196425785ba19142848a250a8a158412b82590a8e385a12cca37145e27a450c83090ff6391c16e82ab0c2607cc28e828884af095c4d386451932385a12bca37143215142b089e9145e31844b882570c8a153c70a42578b821b6c45484c70afa14dc3ba86cd1ad214e4403838106fe096412b8cbf0a32048c21e843b05161d2c02745618ac238521f4c3e90bc515862bf82dc8abf15842af45458a8a0b7212dc05704b515fe5668a3c8a8b385c3228bc70a8a269a0a1c1430fd9157e2af80648a13172c5158509134e191464c45098b9628ac3228509143229142be854f85ba151e37a86f30abe29a2284c5cb145628dc2dd864b148a142432286490a8a318451786db0a9e26341fb8a831ad22b5c3bc8a19115227ec2bf854707c1153e55082dc8a731b6c26385370eea35a4403837f070214e428c451d81be14722a2c2dd055a2a844c6451d989e27ea284c5cb147a28ac4f48acd05b90c96192831f023e0f821fac39507ea01ea231c6db0d1a1a3c311851d02420fbe08f8544863b1b6c312854f08c50c3e37087c5049e10f428c42ef88120f3c112424f8f8a1f1c65f82b308cd064e41887c50d961b243628631063a147a0c6c5c10d122b020c2c1850a1219f43f7418587de107c33885ce826b0ab436a400193620b74577897905f2250c4de82ed000226b4285830f17a9000616e897905f2250c4de89b915de0614321860313862f5400086dd0b0a2bc45e789bb0ff61ffc6db8acb0f8a2cec41489af193e20dc3338535166e206427084cb04a604f2000c2dd12f20bbc17c89b9137a2bbc4a1818517aa270c32186030b3615540b989af0cce1ffc5b48095080615e40b486fd000209d409a818d0b6612b40c98cc5136d064e3ec8a851b0104d62aa81e1096e16cc0c98ad30de5000609a84d30faa000454d824f0bed199e5ea89c3105224dc24a89ba82e7141c0b94643898a26bc283817317a916662fa8281049e0004269418587fa004443a89b082db06140b640678e62019a11ec6e1047915d602f891e8a27144c2cc45718a2615d2298c5130ae10056289801488b3144c22c413f8a2604fa03dc53100f514b6296807a827304e403d445188a201ea2acc55900f515862b0807a8a4f149c03d412b825601ea098c13100f504de09b807a8897112c03d455f8abe01ea2cac59500f5164e2c9807a8aaf155c03d45558aaa01ea2a9c55300f515462a8807a88ab115403d4447888e01ea22bc45700f5113e227807a800f007c00344f58dc213d231cc4c70df10d46188835082db161c0b6415382a6290a264c6df0991168613885a08077141401d46358c262c6211ec4c70479187e00f86d8836f06dc215450d90fe14322d7c60f115d135601184d48b23142c5ae44b1804612c20abc05902ad14262848680819f1b84067453386221f02210c50508410a6e031829a8a5f1a6c4ea452b8cce2d92101c4130405149653c8a4483db07b44d343df9d4a29121e3cda3148506664718a4482e305c40cc417782ee25c21cac52b00f50e4e297807a861f0b7430b830f008e045425f883d03c2129c25286b518161ae42d6865d15b50dbe4c78a4305e627021a7c3c91b3d02965cc84cd014a315c3bb87970a350cd61ef875a8667185c56143158c2e011c2858ce284c7047c16b419d8f1e0efc65b8d4282df12e4217412785620e62051ce0301461b5a033c63d00ce18ea051c0a3024e05bc09c8249033a190c1b78a66833b028c093813704c505be0518127026e04c422b816f0a560674131c6991b210676433834e82df028c09381310a4a05bc5898d90824f049c131819d0da6291422b8531072a28a453c8adf0af2028c36186c1065e0c5402c83c70c7627fc1fe868511fe28ca093c26308ae14c456f812710ce187a131c0a304c60ccc120861f1495098e051826317aa36c42278e17151e154c2c842638146098c22a86390c6a0cd471a839284c7))) (q (q (ReplayFast.packedGroup 6 0x16c2bf89a706fa0c3c15682b5056621a438186250d1e1a34231880710161fc43cf805d06460c74131405d898a0cf414f82fd09aa0c843a984e702da030a02dc6e10eea201c28d85190232188c6b4837906fa08d44d34051805e095c2b28bd4805f00bc6308a44805f095c02889e9005e364c15485651456159c2a88a370c8a27ec2668a450b0a02d4142826d115500be02889e9047e095c322829d12a6076402e802f071a02bc1cd839f096e1edc35d8a2b0d0a128c2de805a805f095c02889e90c8a222c017408395ee27ea017c02f146e095c02e818f145e170402889e9047e0a740ec89a713f6020c0f082a3148a0ea40c083051319020e4fd802f146e095c515805d031e28bc2e0805113d208fc14e81d9134e020c5228181131a0c1471387591a9a06b40e8864705d500be51b864504ae017451785c100a227a411f8c2f13aa0e8c08186bf0d7617ec4fd802f0946291457b8394820728dc12b8a2f0b8212dc017405d80a227a411f8257053a076451b86450b661d1c25b8a2b148a318411385b3096e02bc25e829d12a60eb4151805a80a308fc12b84d700ba014408185b3096e02bc1d5830d0a45040e02e864504ae014437d8a2b09ae08fc0cb81d9134e040c1c680af073e07cc25b86110a1e16b2081c19509ae040c4c681a3018e223c5594103946e28bc2e0819712a61bec52184d7004a0d0c3af81250b5a10d44b889fb098a040a092c19712a606540c184bf097a27540328aeb055206bc4b8405180ba135c12b8a370c8a14d40928555166e1b8426382a9050a0c9c0c1819712a60a441d482ed06160c144b8898d017e062c3088a25038217341568051134d0a4651785c1032e254c1c389a70522218c4c64291898e02fc148432784ae049459b82a90aaa131c29a805d146e0eb405b83b1070e263418689a712a628bc05f85c1052309fc5a242858d7e2f8c2d58290824b290c515805d04ae191409289d5146e28bc2e0853513f60dd414285fb0c2625c420f86850d56075c4128acb064e0e1c52289a715ee00942a98557018e2632193cae50752254c1828326883f32ec5228af7080b154c2ab806486eb12f425b85ab015e0dd41d689710552181c032855715ee2912142ca2f13f628dc2e086bf0d6a0aac151868512e2181c3508a45083e2bdc2ab4125945e28ac11f8257146e191425f86110d661afc15189fb0d4218cc4a986850c8a0fec25f85c11486193432780a30a6a22a424384a7148a06dc20f83c90282155c3d1858905c616143f68767158e22943dc87030c6e029465f83f30249093621984a719c505c60228a5f00c905761fd8045121607ca081c0bf05ea04d202ec4d7047e095c3228285096e01741268ab30b6628ac3198171074629a444981031d26128c242405d8c8a095c142805d148a27ec0ae8a2f18c2107c2028a5d1455107e25b8be30d6a0aac15484a712e201942a9847f0b0a06dc44a89d4880b13142fd86130c2225c44ea81d708f220942a98db11b92269c0ef898c80bb017451b4285946e089e017805d8b8228ba017c9fb005e131402e402f93f608fc12b8a3713d22914113828506d2068c6e483651456107c2b1802f07e227542d98971145e063c30384f715ee3834296428593d2089c4d3825713f62914057898d050a15940c04285931a27a411389a70c8a095c4fd8a45015e0a146ee8180850b222c6fe4227847e095c6d883550ac60a140ec418198c228bc12b8a371456290c0c2802513aa20942038b2f03ae2bf42fd897103ca0c2c1558b75008a089a02ec4d713f608fc12b8645148a01744c68369034637245158c61030209362d98ab307461bc20c0ca45146e154c2c280b5162e1ad415186a080bb29144fd8337047e095c51b86450302269c6d88359145608dc6308971049a254c0ec80bf05ea14d42a9847f16e616143fb80b50f5601742f5424d897a065c5a18a2f0b66275430384790aa5060615c89fb066e02bc11f8257146e191418c82ad04fe1fb43d0824d145610144a98197061a2b9446182a903c20ddc0758bdd0301101622d8c8505cb184c4b8424d89ae0cdc53484bd0ad216cc2d68197086a254c6428970847f095c322823f1456093437d8b370b3e167408582a909520a4605783ac849b29a42b486f2847f095c4228a43047e17ec3088a2f0c2625c41268a4518c2275412b838d05462b944a9803f00fe020c51b85c10af219144fd851303ae357c202849b104a27a425680df0aa20a440ec82eb134e0c14012898c849b28dc4ea8257148a27ec12681e115ee164a126caf70b2908fe51b8a2f047e1a1c522423f8c8a095c17080af146e290c51785c1049a07841518ae50d7e12fc0d1859d0b4a27544c681d9047e269c4b88025104a0b92170c4b709521ad2126ca37145e16544818a4513f61f243598971027f27543038af6816b17ec308824d145d016e37d8a43134e38ec51b88a9027e0de40578a45096e07242d980c703060e7c4c68be3004a17ec30986110ebe20944348a2f1c5624dc4b889d50e06323c0f482f5007e2d1c07f80b500b504fe4d38a37027e0b821aec4b70946072473442e18df6290c17081e1096e07240638065131a0aa401283a917c620941858611145e25c44ea85c105cb075c4fd42e1831e0eac1708180827f269c172813f06ba291209fc1e1027e12dc0e4435d8df6) (ReplayFast.packedGroup 6 0x26ac71d8a3b13860a341ef80ed13220ce451985c1006a286c3b6884f12ea1e843688613102a180c4ec84bf0d66142c023824c85cf053c15089ed1b6a28ec5148a3307fe38ec43189ab0bfa16ec45883df01da26443e9884f16062c243e38b39171a13ac61983f905ad05063228ad30baa050426a42a783821b8426385bb0da22d0442782af05622c0c56584eb0bb210ec26a42a18e1a36d41b98ce70cda153c0a789af098e26e44dd85c110c62bd4426899312f20ab400086d11436180c4ae89ad05ce0a9c15084bf0d662cdc35086fb09522e2c5d243998da2388c42785351612329c37d41a58d0e17f426386dd0da2213c4298b03159620c43e38b39105213ac21d843d05621cb41cc878f034a2a1a21ec43b049213ac16b443b898e14fc44341818a6a2cdc0c084e104a60f3c30f44338c8a2b4c2eb85d50282109a216c9e513c2278c4ed89c50bfa2bda1b9cdb510c62e6c0a783ff1c761c344d789b7137225e44c98001136217f415686d1098a34821afc0bd0d5106a637981a90aa90cee2ca8b9684db1b742c280b50e06275434284bf0c2e1ad20d4c8630cba339c55b86f303520dcc1368b36835312540d4835e84db09b421486410676116220fc55509290ffe6738db487832d9c4ab417393d227ec2628172873711b423787a2871b187c16543818af21fd21bacb0315961f1c1618a9686db187c06b8c4885d316540f042738dbe227a124c4c7183d080e124813282e7021c4a94155879610f41ff83c0829f053c6da8db705b9053e0a78db505ba05cc0aa414f9b6a0b742b28cc505ba36d46738e3b0a5e2e6c1018a45145e31844458273131a339c4d382ad144a17fc569814f092627ea101c2dd11160db413982dd1b6a0004297820317360ba4569436d8a5e080c5cd827305ba36d46738e3b0e1a0f7c076888b15a6053c12889fe85d309cc4bc8ce713260ab471d8565193a0ba412889b0829f15940a78c9c86d70abc1b5436387fa171a19ec11904210cc610185a6863b113c03d8137863a04dc34c4327931225ec4bf8987099a16146e641558aca14140aa431b92c623ec128414f82b2053c27b8c8d00f50bce179800082ab12fc66d85b702aa1bda174c159029e0ba427b4273851a09ca174c07b184614b2149c57b0afa27fa113c451044d0a364318db484eb112c03c42739b76122a119cc610fb228ba045c1970a0e022a0e5c387032e2b942838cc701160aa434e89b483270704174413b81aa04ec572418b955229120b5c6e10b76291415c80ed04a1025e0b580968053253c38f82f90051042e370862100a222a431686ff0c5d030e4f484c70dc2188402888a90e9a1dd46b48835100e0e0431784f50a7e09da042c37d0db61c0c0618869045e20c44904033945e00544df86870b8215542b289e9098e2cdc12985350db6188402888a900661dd43da88330c5a248421e8ce7134e0df406182330b160c9a026c5ff152500ce59b8675009a2cdc4d382ad1662263200aca2f002a21144ea8a250d0e18840288acd13d2335c4fd4015945e005431080510066254c0428b4b15a5021600689710cb21bec15b88450316263419b89a71a8e289200aca2f006600340248971097e1b6c343862100a2170445485350aaa159459b8a5d021615ac4f48253055219d448184c70d7e21142fd8a25032616a400a86a104ea0a4c1468273036a2a5440b8ac715362a243b68937191e18b449080cf077a0c6c68f89a6802b28944f484c70db61a1c31080510b8222a424384a7085a0f245a688b7192e0ecc00a8817158e2a6c544883f191e248418d8085134d064e4f484c70db6188402888a9075a0de44fd83870b0a269c3818d69056a0acc43486390732064a019c1cb006627520e5c5c10db60cf4534873d12e22b344f481970d0e181c0e586fb06621ac425b8b048397065c0e54331866216ca19ecacd13d2065c33984bd0ad21d1c32c8851056e15e44c689d5134e39044fd43318af2357c4fd432988aa0e52193c9a7146e014431782310c5a22a427a843b0bbe0cf4648804e8443019450b82d90a1e1c5a10fc553080a3724154866101e60ec2022c21f0442185c02243239b7e01e2033c06714a90c7609882fb11ae04e217dc4570c750a9632981c30bad0a161428a5d10a212e4534424184820ca43b2852706610a7e22a8764847f11542ba823e852336c40994285977e1bec1528b3684df18ec497844f00c9098e29e85ce84370aac10d8ad28453011c30b85dd04de08a20ecc19703b219ea12dc71b0e71076612d867f08fa07620c8c67d03220d5c1d5412b825614b212dc2a504e22efa10dc36d0435095e2238394847f101411ac455044f164c1ca41d9966e16da0e8c2b905ee05da0d6c9fb05f22522028c0511479050e29f811f028613820c5c2fb05ea26fc32c898c830314d468c855480a3191401780511cb905b60a289fa824b16144fd410399ce269a061c4c70db60df438188690f8a08f418740b58b0a090a028c0511489017659f80cc80b7018c02f857080a3014402e805b148600bc38489be80b7172c4f489fb098a14d401789bf04ae28dc45486e70aaa2cdc1b18a450dc2094c4d3858506fa218c4c68339055a096c02d823d0c52202c3cf831e80bb01444f489fb098a14d401789bf04ae28dc4548a2b144a31ec2aa8b370c92192c52286e10b0a)) (q (ReplayFast.packedGroup 6 0x565e38000801b0bfc01f879d0411002e0008029002a00340058003008238ec3858a2913fe28ec4c8867912ea03b40d440419c7628444b38a1513e2260c64382f7035100360058001037e2b3432e80151a1e0934001800d145227fc4588a1d132219e44f68975033226ac076857b038214dc0de83990dca0f94427884d07aa030405c87c509ba3434452826507750036385899d13060ab400181d10e161b7c508896713e208644ef860b038206f41cc884f081a0f5c5848cd9183a0e32005c001037e002c4c68c7b148a000400689a700530e1c034400d802a27ec2668a190afa06fc000800b146e1b6c15681df04fe2a0c3fd87ed0f2e2b344f480c3001a14dc28e8c4f0d1e1a3405c8b290242134a006c9fb099a286460289e8800700040018845000206fc001866d0c262fe415583610349000e0df800100520034001827114662e6c5228a2913b217f4120886313fe13340df8a33080e291451d82dd1c7607dc0768991006a094424980410a8a209417c86890b0e1662014c00313fe000c0df800105560c2c5228a29146617f400a8a1d052613340148b9b00820da405b82730eb221bc4f680af15a601345f1861713b101060df82dd1c7613345198a4500020aac07689910f8e11cc58d884f01be101c368828913b20be430b8957043607ca014c0010556002c56681fd01d227b44c88a29143a1a6429b8525071e2d541e04015848206fa001c015000206fc155830b050a0b740c08e3b17360a842cd800d15c60904126842d0052287c4fa89a1139e1614026832705860ab40018040809b0cd40004029850a00540c081bf00020a840068241085a09345718b9b0616013424680030d0e126419a8028809b0a1400a8181037e0004150800d048210b41268ae317360b7471d830b05ce22344f989f71332271c0268645029e25fc19ac3690a51053e13f814f0d5a205c62242e7850a00540c081bf00020a840068241085a2b8c5cd82dd1c760c2c2c28479132a218c161c42d049a166c5cd82ab064e0ab4020851f1ad10a8600a82a10e16284a150c015030206fc12082a105ce17ec161870b15ee27c2173c1bf00020c2c155800105ce29a4339861b0de50b9e4ad8000830306fc16e80010cba06042a340e984e2197400082ab0d7603a42388cfa85bb00041858359070e2cf20c0c6dd002a06fc138800103fa0a1416e84130e1606044ef42dd8dba00540df82710cba00040fe828506160aac1618be317f202bc1d48a69097606044e242c38c2e1c2c4e542a18e16285200ac28513d206fc000800b18f628945178001061627ec26281bf001628dc36d802f05561a1c66b801513aa160430b889314d22cf41d88379070e02bc6b489a717c60ab4569886f13190a160df8273959a000212fc6dd0b0a11ca0d2c66d098211ec662418195c61c2c50884c71306284c4e58c87133a16e43568c830e9a0b14483414f8da2213c5658249109a131c36e8001167209fc0c081a5056e2682014c98900522742020c4c70dba2b8c5cd87c70eda1f5c412884f102e1fb43688889029e010450f894d130a37ec4e6404183ee01044bd8987152e1cb40da81e50089010612484eb08760be4171894504be01020a7c14f131100560008015146d09ae0c7838f075d090600085470cea2b4c2af8b4a83b31d941d6402987aa00a20dfc12f147905ee12084550ae904be0978e46829f0be44a740e581ca05da097c001108a09c4520814f025e3a1c5cd8a490002288c71289f9131628b451a86db02f60bb40e882f904d625442cb89d30a160764142417b8002279c4c58a350b7605ec1398535037e09ac186830b12a22aec5b3417b80021b6c2dd8273037e09ac156830b134a2aec0bd896f06b2213c0e086fb1606295a139cb2713a61b441ea8375109d09c6408800084db19142e987fd0df509362638bd8837f1b6c5a085bb12de1eec05980bf12a2065c363412f80021d14097414f80022114000856f1492053c0df80a914d232720dfca41146a27e44e98af7145906a62668b40829f00042b289130ade151c4228c9d04e21b8c53483f510050496393862e810b2b2c04284cb0ae5042e0dd82c68003000416e40e7866a039a042c4c71596021204ec409082e0f0c118868b0fc217ca011c5bb0c96008a042c7c509c6027465f4023837e175a010cdbd1666157a00fc023003e00846a7887a8003053c6da8001137e29144f48085035228941ff8863131a269c156837d04e628bc2dc865d13f60e14262886b03be10943fd897104da107a042c001148a36d40a789e9137e0ffc4d38a2f18c209340928084809b131c2e085ff009a0f545b085d5056a14fc3898816810b131c51b85c106fa1b6c02888a9010a35a4381853f05660ad443488310215093651b8c6100660144431898d055a28bc2e0837d0db627ec1c284c50f6a20cc6b48e4f0c5a15e408c8437072501ce5818acb0f8e0b0c2ed4001849a00046da81a914521494431899107be053c4f689c31162197431086e70da2213c5658b0907fe26ac0768c33069228cc4ff8073073612aa039c5b916122c0c2eb85d50426099403982b10a6a3022146ca7b029900066da824d051a06a44318ce70e1a26dc4dc899312f200042dc87d3109e077c26289b0851b053c38689ae835319740d4424d829e0a844f68db505ce19b42a784c719ce) (ReplayFast.packedGroup 6 0xebc4a98063066e060c05f85dd007a0414080854b0ebe01cc584837a80e7000400182af0562135415689a70d9625c420983fb05560e1c185864515ca2c2c1d7807312a611740c1875f017e007408040a3931a28940008003145e16e452189fb098a2f54051876d102e1fb43d081370216084c329810282170d342a580c1159d040e00185b90eda1fb43d08137102e084c08186eb021504de05c84cb0dda0b22081c0030b721db440b821309aa1ba430c40a38002000c2dc8a4311520ab415782b1134e0e1c05183cf06d6040c02a86530696070c1098cdf104221843d5873f0ddd040e00183d7079e0bf430f8103069a152c3fb87f10f56218416785d30ddd040e17e861f03d502de26285b911520abc1588417009e13fc2e383cf09a6070453f8af281471314051895301aa2dd429a8cf912e1028e26280bf15e62db43f9864514e60fec0f185d88033006402689ec80af015c16b87eb077e12bc1e6840108290136000804c8033000400c806b816e289a00fc131162604da00cc021003e2b8c051812f0b721c144ff823b13b215742038883003201ac3eb87fb104a213c20c869f156a2c34368816903fe1662051c001148e39e44eb810d146227f42dc806b0ff620945b486fd0fb101ae0018374803f008400f806b0146040c2fe812f8e0a28ca035c2f303a218cc008806b0c2a2dd2081c00300021c144588a3313fe08ec3e9884f16062b2c0128b3913562f5406a83870a6a2dd4281893312e9028e000801f0042028c176836f03a2069c06a805907f5028e0018001146216e42fe89fd1cf2291c00f80210fa6213c429884d16062ce43e38829114a2cd4051810302be163c34c8bd5186e065c06a830d001e037c5d885350166054a081c10303ee0d8c0084103800216e44568973048a0a32051c0010b36047451c83fd0022028a00fc4130042166c00080030206291c5198957047617f42dc82f9017e2d9c00f87d30a960ac442786ed19ba2c2421382ce82071c140008003115a255473c8a3113fa0be405f85fd0b721f4c00f83e5109e214c4268855055e0ac45658829114a2bfc7468b35010e0f3c0a6836b07ba1dcc39a870d008632a408040f384d61a62074c00117a9039629a82628187000c2628d270d5e186205bc7051451008e3828022814700040018a27115a0f1c4b982450da20a9c2298b41109e192432582af16062b2c58485030bb2035c26f8149170501a60018cb0809b1c144f5404186ae0762019c54b09a900a63828990804700045238a2912ea064c51d40219322002e0008705131d000e0518001801600044228021147a002c43180028043002c0018863025d000e00180290002000c566812e800706fc000800b1022000a006c0f30759000e0068a2518f6090451b805113d226340018971001600042638a450066008417a895301aa27543068a93057e2e9a010ca37098e000c4b88001001600cc08181c1055a09fc40b87a118322e544ea80d512a500361208003001a008c0108974804700345144021801a000c4c881d113da28ec30582a71321007e05f87ba802b1d940f0818f0755003636e800b000600040068197002a25a44b6817712b225842dd830d098603540e3895f051e320c18d884f05620adc5818432802b002c000800d032e000c00a898503a20c3426180d5139a2cb44f9884d0b0a229410a40158016339c305800b000200340cb86dd000600544f28989134607440e0830d055a130c06a89d107aa0a3c6418c3d0732213c3228b030e1d00560058001001a065c36e8003002a0bb40e884c301aa0c9a00ac00b0b76182c0008197037a213c5818b09002a070415385d90bae265c18682ad098609b200ac1bd109e2b2c58188550b76182c000819712fa25dc18684c7171a130c5a080d5056a25ec1ea8c1912fe13840aa853f0371003636e800b00060394006896912da25644b0893d0b76131c05f87bb19ce23ea006c00301ca002c673800d144227944c489a3129e182c0e082ad0da22a945ca400d800603940068947127e00544a6400d8016339c00180e50dba00344c289e1133e131c1568020801b000c072800b0b36003420985bb0c161b740de884f109a2c0c5658b090046007c020897d12ee131c5a085bf056a05045fb86088083182c0de884f1606008c58485bb03820a9c2ec85d7132e19241568b8112761f3417e400d8c16000c07281bd109e214c5818acb16122cec011801f001a25f44bd84c7171a0f5401f841d06be1392006c60b037a213c581802310a61e2458485bb00020e5c0e082a7008217644e28b8107a60032020c60b037a213c581802310a61e2458485bb00020e5c37382a7038217644e285d70b5e239c1e983cd04f20a640a3836b0f3500a61398a3c804f010451b40219b4a2e6c39540158c160a9a005c001037e002c1828015000200843c68aa106e2120c298401580020da470f88eb091d002e0df8001159a00a450c81bf001609044f4853713f613344c6866d002a269c1568027146e38ec51785c10a1218643088d52808328bc63085c1018500a60df800b009a01040058001060e06fc005804d004e19b400a8241000600a2026c0270cda0054120800312ce27c44c18c87142a0bdc2668a1b142501063858990804f00040018ab7092a009c534402983a21c2c51d897501da27b451984c71435)))) (q (q (q (ReplayFast.packedGroup 6 0x6f600186cc8373000c3b641b380061f1a0d6c003163506ae00088ac8353000c28d41a5800614620d0c0030a4106660008a388327000c381418b8002290a0c0c001131d05ce000895482d700044f54155800228c20a7c001148d052600089d6828f00044fe414180020dda09bc003063d04ce0008a26825f000c317412b800618b208ec0030ddd044e000897281b300044d4406b8ca61d52003c001000e01aa05cc3fb1b82008a00cc01f00320a7c03d40198032007c6d8832e800f00040038e168033156432f831c801314d406a4007800238cc0008bd50012001c00882ab003203640898991023a154401189d913fe1f4c4278853004a20a44d587d90bc6007c34280b8823b044c4c880d90032001c0048011036600944d580c112ae27fc3e98003109a229442988290b7217f415581f7099a336455a86370b8e0c2c203826b13b21a6400741138e0a0022082c6bb0caa12f4123826881b304bc00440b98a5a01ec6b68593089e2d3a050c4bf001e1ca40d0401980121c1451985fd147626440848b9b000e00444ff818b153602840d980110aa227fc51985fd1322042458180251b3e2a544d583c9036a00644ec8407161a079405c80c18e7a022c6d840b985560c2c02240198002004428284bf001e0fec00c81a109f2129c34180d90821028600185fd031622945448a9b03ee1334067876d02d60abc1c38b7512ae18dc3e985c7109e0ff42038b0313b2141405c40098002001c5238e3317aa03040008a310bfa00444fe80a10fa6214c4268829114a2ae45868bcf0dfa07942a8850101be002411a80ae818300045188ad100022f547198a310bfa001c050811c817312fc1fd81a10c8a0d3a050c00107fa28c42dc85fd00221d0c28284bf07f6068432283c90baa2a043e940238a0a003c74d8698800f0044050802301821c1451981b30002000c3828975038228cc5ea8e3316062c243e28025173a24cc63489ab0c8a1ba4375865101720b1c5c186cb055e0ac4003813d1a8a15e44ab86330096072a05cc5510172178c30e81038d321ad435b84b70079030601480a0817315442f18c2f01fa164c14381e0816f15e461740238142008c01440a180023694008898f048a291c7198bd50142000451881b3000227f451880c113521c344b988ad09ae2c0c5848b9d18d211b40a386cb070e1f4c429884d1052229405c80b70dfa2e22060c0010c4225cc06081b281f318cc06a813b1b2602bc33082a90741030600088ad16062c245ce8c69183a2aac2368341095502860008a470e1a09144c780110142000451c8a471c9625cc5188da513fa06cc00088ad09ae2c0c5848b9d0c92051c56880b98b72075c05386768143000451c8a47146225cc45681b3055a16e45818b0903be2e74634828315560b2c1dc86490682028417e81ab078502de00089fd079222b426b84130a0a04ec33b804907660ed41958bcf0822231c2a8832880e704cc0f0406f8b2a04aa034c1950081011e18681970a0e230c2e7811503c100f615181e080670004719402d800228fa008c0011c6600040088e16803b000470b401980e60fea008c019144a28bc00889d5148a00044f4855b1485004600c8a2f13d226345128a45003a00cc1fb800100060bb42dc89e9131a290c3b6881700220a9401640118002000c2dc876d0f42290c3008971002201a42e88709059a26fc19b834305560ea41c389a68023000c05980bf12a6142c023801102260ff44fd80df109100b60008003148627a42dc876d0fda023c40b87c7104a1e1c209898d005a138c29a8ded05da16e406a895305ea25c430b83fb001e0aac32286850bae2f0c38e402d800216e452188a9018202fc05c82c505c6176439a87990f5e13540168709060620fc0f38299040d00ce0008a45097e104c51785b913d2290c45486cb055a0abc15882bd057e0aec01e85fb0c0225c40198653149e0f3c1b583bf0f7a1f8439987ad01460f24021806f137e0bc44a9850b0b220cca037c00104a610144b889a705da290c1cb838707f6003c15585e306062c2c1d7869908ee060c0378a368147000c420406f8d0a0e5c037876101f2037c0a58b9109520e52037c0030ca620cc4358a8b12421ce4248822d00de0e0c3814033800228bc30089710b72290c019864507f62f52019c00300662184377854b09aa293a019c81b0fe2176c01984e2807b000415689a7057e0af415882af0d9629142dc89e9148622a456a83cf07ae0dac3f0803d09aa194c1098817103e2a6c54488a515ae138c6968ded0a6a03542f181ad12a605cc59a82f5016e10fc4b886931516003c34c8a36807b000400188a90b721b2c15e82bf15aa0f3c1b587e107ae0ab44d38a451486152c27187ed0fe62a6c3dc8a73152a35843228bd507f60e1c4b882f513f6254c59a863301aa2b94220857905521464202401d8002000c00c8a25145e16e44f4898d148600f400e86530696070c16387a70f421e94539876d10c2176c26c86ee803b000401e8019145e28944f480a30c0225c452284130b722634521859b17aa1c241fd80730002000c4f48953017e290c45489fb098a1f1c3b6810b0ebe1fec3f6808f05c600743b8817307a101ce1558317045100f60008019145e28944f480a30c0225c42fd85b9131a290c36582ad134e2f541fd82ab070e0c2c1148b0b0752) (ReplayFast.packedGroup 6 0x2ec430380b30bee31240f280e5015e0baa06bc613055609ac039400983160d0c1568a2f019227ec51b802f098a170410d813510c202fc08e800912a5033e00c801d019e166c38281ab030205540b58149028e09a406c82830c061b444278853109a2b2c58487b303be2cec4528c9f1866170c2e282430e02046c19f80d70c3e054a08dcc33055a06ac555836d04aa04da067c019003a03a42cd80070e0a06ac0c0815502d609a406c82ad019208540cc85c104fe071c3f687a1109a20d461986d10c0a044c1fd86450cfa04bc0958557045e0354116846101ad032630884bf0cb601cc2f2818f0b2a0e3c13384050b65006600c80e880df05540a48147042a1c8c0cc40478c0a180c4af4019803a154400381850032011c4d3818b131a291451789d513f6009420387d7104a033c4b88607126e28dc32d82350192196c4b8818513aa15444a98c77079213dc2f48c7310be0cec2964047800e007400c8551030a166c08d81ab029e06040aa8149028e036414186030da2213c429884d16122cec4148937033201bc089804b183a011c0b9803f08622e0463b841b0b1a119435484ae8237001c00e8019030a1c14519899101c327644d58603088500662a880190082061402580e10aa2178c0f082a300d2011c1c3867d023612f41f8862b0bc213da08dcdb100ca08e41c840e18aa212dc2c981c9072a19f4223835c8193141c14e83c509e6165461280c880830aac11b8db104b219f40ca85cf008101be30982370aa201cc0378634819f0aac30982370aa2061418580a9032e06540b840a98b9e02bc1d740738cb6040a00fc01f042218f431d826f05f6091c22a835700e5025e309865b18fe2ea41f483f10c6a04b44da400d90b60472003c00d0bf6001c5228a25145e17fc30089d512e203a400e83fb0c8a003c34282ab000e28942dc898d03160044185805704d6269c34c82ad004a0d0c51b8869012e14d42a881570a2e0de40c9409780220074007830b055609ac282808d00d72e4415b405787f60aac185838701520992006c00d01d1008e49783a480370e1c0cb808b061a24a2006c007148a00cc00d8397131a28940c58a2f001a014451b8c61004625c40e08757102e20845638a9b151222943d58827019e2a7c4fd8585099a064c04b84da8047001c522800d18c2289451785b90066006c00e8011055627ec2c284cd0046269c1c3830b124e0ea44ea80a91b61008e00389fb099a16146308a3700a2289451785b9131a22a4156811b04f2000c29a879704ed00360038a25145e16e452280330036062c00e898d0022008c4b889fb099a01ac4d3838700ae03f40a8800c80af062c2dc897113f6133403589a70b36012c0e589fb13aa101c2668585038216e40c588a912a600fc4938431035a14540708691102e1f541578d4512661c6402b40fd8a0a12fc07e8e9b01aa30bc0ca80490a2612945898885024901ae15688790f5606f2011c007145e2914019801b003a0aac4fd85850526006c00389fb099a16143108a250b7200744c6818b115200444d382ad004a0d0c13c81b9037e20943cb881710b61e843da8b35153e070c0dd80230a6a364c08e81a9034a1984328811f0246119c1de83fb02860b5c140819d13a9008e003818b131a269c01287fb13f6006c00e8011004605144ea401b800e00744fd806b146e01440088551131a28940c58a2f18c2052c4b881c1173a205c4108a9b15121eac119893704a22a7c4ea83fd0456269c07e8c2f00360fac6d882a4829701ac003801d0022154408d89a70183004406085510bc60aac1c3830b075208140a582a7008908162f181f103de07843c182270271046e1558007145e27ec51b801d131a28940c58011004a2094119872d13aa07942828617011a0ada035c011003a1544003829f046a28bc003818b131a269c1a182ad144a01ac42b82bb12e101ae0038a250b72062c4c689a7004a20944fd8b350f0e0ab41cb88a90022135c32882bb12e2070443c88090f4e1e8453987b1037231a426784d100d6046c3e583dd07b2079c3b1411b831626344d3834307e60c8408d821280d721e43d087b10382194432980250f0e01ac1f082d70f320a54259829904090aee0038a250b72062c4c68025104a27ec00e80110046275420385f503ca0ade155830b015e2b9402282eb075209ac153c0ef1b390a961c3832c8543311c0e3429385262c4c0ca835700ed0a7e2a88018801b364c154835500190a4e00389fb099a28942dc801d05560fec4ea89270d0a0e1c08241258a0a30bc25f80fd1d36035446381950d3201242108e688007000c09240858006021204ec00301390176001805c8287000c192405b8006050a000c00100b5093e001824e851f00042b840a580060292146c0030c7101c60018070850f000c3894285800616fa141c0010e85054e000815280270004009413d800604f213cc003150509ce0018d6884e3000c424426d800620da086c001021909a60008e7884cb00045854263800229c20e6c003039909460018920848b0004460424180061862116c00105a1036e00180da8453000c2cb40cd8006033210dc0030709086600185f2842b000472542138006396a104c0011711081e0008e8c83fb000c69341f3800238520f5c003197d078e0018c9683b3000434141c780061d320dfc0030ee9)) (q (ReplayFast.packedGroup 6 0x31dc0268a370792122432d85e903420cf42884029830a27545228a2f13f6006c0a287ff1676254c203802f12e2181c57b8c77146e0f241c3865b005217a40948510803f062c69687ed1512131c51788a9146e014463085c1014606e4095834b069a0abc093400b81d20064001801d0b36001c0058a33132227fc266801f02be15844ba860500d2276402584070da2214c4268789167620a44528ab1012a037c02689570036024a034c4cd029e12fc308818513da14f47118b670da20f244ab884d036e18cc4528380803f27fc266814f1466007c4ec86030da2213c429884d15961e2459d8829114a2ac404a8b6901be161c03489ed0a7a0f943ae80b3032e002403b4069946627fc4ec84070b36006c017895712ea0136169803f03d209ec2fb401f93fe13340a7818513da14f400f895716ce18144ba8237055636c41c381ae803f053c0c289ed0a7a184425f89ff0c66002428984a512ea06dc30283c91c45002e0058003003e043a017c237012e0aac6d8804d0ace06540cd802e809b08dc33e806503aa088a017c2ab0c2608dc0f08635096e2f940e440298d3207843b282a300d219f4082401f803a006418c8003000e12fc30881850e0a06ac0aa816b028e161400f865b00e60fec359815f02261a1430286d1109e214c4268acb1052325464780a707fa02140db853507920354103401f800e051c2c2818502d6131c0aa81ab042a066400f81130c0a286c3688af110a62134205840910522b1c452814d02ce064a00fc23707f60aac6d8804d0cf900660748019134e062c4c680250ff628bc52280290006007400f816d13a9007e0c789a7031626341a182ad0102001c0c289e913f614f43a4895301aa18cc067800102fa05fc1868bb10756056c0a0401981d200a4001801d000e0064519814f132226ac07680250686213c00f8b0713b1007e0a78a33010212fc0c289ed13fe14f43a486d112ae1814285833312e900660058029003a000c00380190e0a055406e802f0e0a05ac2638155031e12fc30881470b0a007c29a80c30cb60fec089860507ca2d9c059817301d601de1868bb0803f0ab403b833f0682063c25f814702aa07340b581ab01aa33842d9801f02e605fc310865b017e10d4089860507ca1b4429d884f109a0b5c58487c5114a1f743c084231562110203bc18f028e05ac03b853518921d2405981730a1618cc0be830d022101de0a3861102d6035400f81730cb6354c672402f830a043a014c029134e001c00e8003131a00bc4ea818b004a1fec517816d148900be0c58343055a28bc5228611030a27a429e80e900e628dc0288c61004e170428b4029800600bc014810b029d00a6014802f0e0a0384519402f805e14d4001801d000e12fc308818500ee0604061807301d1030e06c82ad029e051c2c2816b02aa007c0cc850b0b82030a03bc029003a001c0c28611005e14d40018705146626ac07689ff13da00941a1874901d2213c4ab86d10c6618142898d7d12e901360ca8076805f000c0178021009a043e382810b82aa03760a381490c0621940a2404d946603840a7402f81d2007400381850c22000c03980d50042007e00f814f1356255c52c89ec803f093400c82ad0e0a06ac0aa814702e605ac10a81990b0a02fc2e081fd026a06fc139840b06820cfc403823d07c1006638280d8801308dc6d8873c800703a400c804d13d228bc522898d00060074003801f146e00bc63080090b8225c44fd84c501ba2754025840703ae181c47f8825105615e4418877904a213fc11580df054a024c1aa8db10a1e101425e85ac81bb27a44b889fb098a007c51b85c1005e062c2e58413097e18440208953009202fc06e875f0ff62094087842f07fa13ec2bc810b126d043e1f683e31b6226d41528131043a04e2085c387008218442fc82010202060c44785231b6205440ba40dd898a170456588311a5e2bcc5b9812b055e0ac423583b7096101360018019003a001c026899101d2053c4f68a330b36172c00f8a3b001217044ba860513fe08ec368884f10a6213442a8acb1a5e20a44528aff055e0ac44138ab501ba2764121809102d2025206ec23b13fe053c4f6859b082601044ab875d017e2bcc2a488010962024454c404d8016013407440cf897e0c52026c04d0e0a0552026c007003a000c00f804d0e0a05240378ac5160d024e1c38197061a13b4461810f075607d40ac80dc809b00640018007003a007c004804d0b96104c020870502e6051c1348113042a066405f86050b82054c368884f10a62b2c58481b31052081c3c082b1014e11ac25840418c66065c06a85930b2a101414d81e0803f196c11f8765003e1a642f1855302f61012004c2370c2601046d885570cfa05d2001c019003a001c0018a33132226ac07680e913da29140a78025109e2c1c4ec86110686032411d8a3b0b821b440dc81350c0a1e8405f8975153e255c15581b50e49000e00c801d000e033c0c588a9131a28bc4f489a7055a00943fd882510d203a400489d513f6131420384030216046c51b802f18c2170457e8003037209f411787ed0992024c171411b93d227ec262818b131a00943fd800700122754517840709fe037c1218579104a1d7c1a182ad0dfa046c4a9850f0e9214d42d88183031e2bac1728072823727a44ea8197080e062c18680d712e2) (ReplayFast.packedGroup 6 0xc018802f009218440d1867d018e1acc2b683ed054610bc63f84b4807b000c18281a311d619f406383f10ac62a4427b848500f211142f480af05aa0eac1d4818f007900ee01d804380060c1403081950aae2e3c2e780ae8077000c018802f009200ec30881a30cfa031c2b686b30aa60fb4151816f090a127c35040418006068c18288eb0aa219f406383f11522121413a84f68077000c18286110bce14ac63f888f00ca0f8c6e480ca805f000c18286110a7100a6001830511d619f406383f10ab21fbc0fd4023808e273c307896a8013000c3348d4c800b03a40018009026605542fe85b9028e053c06c81ab060a008c0b582690da2213c429884d15961f1441881b310522b1c4528285056a2cd400e8033034600a400283c307ba1f8c1f9802f0b0a09240c986930d0e061c22081210c7d00be0018155028e16e459a81ab07ba0fcc00287e3078609a401d821f005e0084104403b842a06642648231043100be2dc8b35035603540b98087030e1a4c41f82810326044c04e857907f606640e48b128053102405386fd1901008e0018009026605542fe85b9028e053c06c801d00661cec0b986d110a6213441488a5166a008c08584cd179e34f42828285081214341a8883f0225008e001830511d6154400c806f0a0a00ec00f84f300c638ba004c0030e0a28a451985fd0b7226ac4ff87110066007418281a3001208ec4f686d1109e21345818acb15ce33740d9828511960f3c2ae80230a6a2064014802f0ca60d1408e402f83660ad456588b10c12093c10b89568053000c29a8405043e094c084809f0239008e2fe86d1109a16e414288b1079e03343b78733109e06cc15a83dd114a214c4148ab507aa2c0c465885515fe2b9c565839701aa255c011806d004a01544998653068a0624021811d09be0402012c2d70a961822011c3d5079e14341908c370f8603fc05e804312661352004c003006600740d183050e0a28a451985fd0b7226ac4ff88b10e221cec4ab86d1109e214c426885516062b9c3c48b3b1052229457f8023099a0024558863703660a140848a3b117a0ad454a81b51c4e38a416d83370ac602cc08e87c30a860a1c34580710a1a276405b8a988047000c3828a29146617f44ff8033003a1cec4ab86d110aa2bfc42688a510a620a44278b030b721c442a88019021228ec45e8a95079213dc27880b30a0a27642038331031a2c34140819f0a1a03ec2808161012100862bc8ab2803f000c2828088803714141a8400980060c1447589ff03461cec58989570c6e2ac4004826b122d0026001873b12ae166c4ff82ab055225d46c980fd0012276200cc0030aa208d4057830511d62c4c5c780030ab2113c1fa86a305b500462d08404801b000c0d1830504d6191448b810880170ae4001c03300060bb400e800b131a00344a982f505e225c44df82ab0022035c11b861302ba19f41328195015e2e841d84011803a002c4c68003001a254c17889bf05ea25c44fd8a2f148a062c51285b9003227542ff8011146e08cc57b8825018200940f64011944a000c17682ab04d627ec4c6818b0d32004401289a7070e00a432f81048023101c2ff80110ff620940a28b0d0aa2079411a82b6803300444c6800312a60bc44df82f512e20aac4fd88a903160bb405c800f07f6141430b8057146e07b415683430032023429a855102ae13342c2837907b5006600182ed055609ac035400d81d2002c4fd8a2f148a26340c5801d0b36000c1768019032e05dc461801b001a2754025801f13d2008c5738025134e0e1c0498191075603ac010833703c20144072811c8047131430384070fae1fec4128c810806163c37e85f703d207fc24b402180060bb40cb88c300320e1c04983ab01d60d5c0f086990045007e0cb88c30a0e022c08a811703c2034c25b849d0cfa39a2006c00305da007400d800b13f628bc4c6818b030a03544f48535098a007c4d38343004228dc02885c104fe0032010c6110a1603540c2819700e6032407580010222223c335401f803a006c0c2800b003e010200dc01d032e006400589fb148a26340c5800305da004451285070036269c012882510d200844ea804b0c3a08cc08a81170206034c5894021827618cc07c83790af231840c9400b8042007400182f903a20bcc00c895700060be40e882f30032002a014c38702c900661558b750e7a065c0578ba1096e184c0088507093a16dc02c86ba80171c140b94009880e0132001c00301d1001e21b81a48007002c5178a45131a22a40c580190632000c00e800713f61614266802913d214f400f89d5080e090c10682250ff61ffc05f83cb0f8a20a44a981a5001210dc4b8860715ee09b451b80850cb6057c34c863a803f062c4f4853d148a27ec2c2898d0c2200bc4a980bf16e6007c3f6865b00e61ee41fd818f03d6046403b402f8c2212fc4c680d50c66065c004802f071605e403b890300d21ad203bc38b0c22196c10881db0bd60fb41f18290805f18cc06a850b0c2212fc4fd84cd148a161451780730a2628dc0288c6105c2129421583c9005e21a40c9837900d30c340ab402f831627a429e8acb15ce0c2427382c1023900a6001800b13f613345228585145e006400e859b000e06144ea84070036254c0a287fb0ffe1f143c48b3b105200a40af8561071625c4303803f15ee))) (q (q (ReplayFast.packedGroup 6 0x361405584390725006e001800702aa001400881730602044c01881330b7217f4155814f01b206ac176801d04d60fec00786450d0a1a640cc81d9002605ac0a3826900462bc42c284090b42019422e802b0ff62094434801b1a7900ae418803504a20e9c15a82b3045e0a342a640238b72007c2c6858f002e2094588871d03ca01140da82a1152a0ad415988171512027200bcb0314ea005a00fc5b911fe102c20480170ff6209443484fd00371c743fc8192802f2c0c41881b30baa04ac15a82b304b5004e00d80028023000c0038155000a0bb406c80110292180c0a7801d0e76065c0d1805502d6230c0a382690506051457b85850ff61ffc0cc8b0315962cec4148c9f04da004c08980170aee012c0638063004631fc548801f049611a435580f28047000c1e483e709ca02cc5d88dd10161007e0018a91006d005e0a48155048a07e413140138006002c0a48155035607dc0188133021a16e402d81c48023000c078814f02aa06ac01c802f022604cc2dc801d0e76065c31980d500aa05ac0a382690af214d417780110ff6209455880a51a7a20fc06f84d31762058c0598bab035100460058acb0f8a06cc40c81eb056a0acc38a400780220014003806a8013000c0d185050012364c2b18365171e38a46a680af039e13bc1ad80788013000c617801f002e231c2108dc91c5e3532003c003003a068c0368011000a0bb4078873b032e09344618013004600ac025867d018e018c22e8705146622c44d5897513fe27644f6853d000e11fc3378a910bd2092c0da804d052e1aac2348a3b0b8201dc004833705aa2ec406f805d0d3e193c117877904b901de3f68acb09d206e202ec5c1080e037c058869f19da09c41d987fb03d2079c15a8541061d0136001873b13da065c0d1826b176e1aec16a86850d322ec451d80df0e46208c34f4007880e16cc2bc8243044a1fec1e487c5000e1212015c0230c3a1c1451989ff145227644f6804d01b62b2c2744013800601b400e873b049a065c008800505da2d0c01780d50af2369429a8705146622c44d5897513fe28a44f685b905de004c03b845d00fe0d1c1a2824f05ae1fec02e80a5102e00aa03fc5b9023a028c430885b10362afc3dc82851266367c052813c80ef000c0cb8dc9051e03445d882df01be06d45cc8d570bad004e001800505da01cc06a8535032e2d0c2bc850b005e068c32280130ca61944038824f1bee11d43fd8c8107fa06dc355863a80e703540cb8b43118609ac5db81e100b20e82038c0030e7637245c7828f015e0344214826105bd01b6008801d000a0bb402a806a80d3000c02a804305460aa4012840500ca148c02083a303c2111c425839280af000c2a88505003e13c427983eb1c5d015600181a3032e230c01285b30aa610146e482a9018900962c982e88023000c01882ab003a0014176800d04d6004402a8705146622c44d589ff1452255c2dc84cd0bfa015c4f6853d16c2276400783fb0d0a1a6451d81d900d214cc22e80250ff6209431b85ef0be2079402281b50542175c15a82b3102e105c5448231025d01a60598d3316a234b405180990fda0d1c14340578006255c5198031145217f426685b91162068c2cd82ed06a223ac03e850508ba276420380570fb2326c493822910560f342c182b505661f6c3bc83dd012a1fa407b84af0835015e0018a33080e255c0188a290bfa1334155859b05da1a1435d8b1314761a2434580570fae1fec31b87370129015e20385fd0b722c0c0d985d706620acc0da850d0e42011202ac003002200c400e82ab001a00e439d824d0e0a28cc51489d900d227b2008c00300620074155800d000a0bb40368705146627fc51489570b7217f402a823b13da00444ec855d174e337407a87fb0d3d0046001800505da00741fd80110006007438282ab000a0bb4135800f0d3228ec34283fb0062003451989ff145201544f6823b00da255c2fe85b9135622c4054806108ba120423b8025104a02842d18394804b2b2c4188cdd036604bc1e782b5056608bc1df802480ab000c2fe85b9000a0bb403682ab04d6068c2a8835100ae01f405485a313b2101c0388817153617bc34286bb090211dc02a84f680e3001417685fd1b3e2a541e481b509ee011470681f10c620e4a030c04300c101b600182ab032e069c05485531b9101ae38289750602255a034c53d16c101860ee800280af000c03e855905560fac27b806105aa01140f7805700f10186001807d0ab20fac27b832300af112c1fa40538c222eea016c543005901364f6855d00a627fa020c18f0b2a148a016c34702390016074804d005a01340208005003a053c023810a808301340168003000a0134014801d02aa068c02380430292031c0a38269008101363828a410006015c382806113da131c29e8a33000a00c44ba8605116200742cd804713fe276471183e5160e101c1e5884f10a621343c48b3b105222941368ab1179a1a7c2c3809b009a039a030c00500bf00f400e40578e0a29040018705000a28cc014801d0076068c02189ff047627640638041960e154c4268d5b156500a6020802880ab38341c9404b8006018402f819506ce088201bc00303460c145598485089a1284057851300fe00dc58f40478006068c18280310c2200bc024804700c20d9c3318b8f07c602bc207842e808f) (ReplayFast.packedGroup 5 0x28dc028802718c2117c15a82b3102e216c49988b9005a1352003c039001e1a6434b86a701d60e3c00382eb08ea06c4320400f8072003c589815700b200dc057802f094217b2007c03900e211d431d400d800a00f40058017001227a4263853d134e00745178a250b72291400d82ab13f6161453789d5001a09ac00786850d320bbc51b802708be0ad415987ed10b60f0c047811d005a0d1417e4009800a007400b8a4513f613342c28013000a28bc51289710c0201dc02489fb0b7200e403e80450012275430e89270d0a1a546304013800a005c522801d145e289400282ab003601f41358013008a275401a85ff010628da00bc01d0032005c0118039162a0154056804a802f00f4002800b134e00644f4801d145e28942dc8a45007200ac51b805118c200944b8860113f6131400f858f0b1a005c4128869107e1cb405384c905161f7c15a821b03c620cc2488a8a804b001401c805513d228944fd8cd713aa0fec01f806108ee0094144892b00f500960128394807f0fec01c804d080900ae01c805500fa010c03f804100d200d200cc01d00ba001400e8a45000a002c4d389fb00ee254c5128a2f007200ac02b897113aa29ac01f8019146e0144630823319362094415882910621f6c1288a8b0462122439c87df10da132201ec0051151002e0c58005810e03a4019801d007a0014011800b0ea2018a037c0230109017602e80230aa202240378c750272089c3b24089820e0094296408781d20014043805c80b7008c02d838b0405017601182a504c20172043c0e9000a008c04340658712091c0324087806602161c38c748007088400140819522000a03fc21f0005019e033800280eb01d4001407d8346000a03cc20b000501de39d800280df02ec001406d94da000a035c0c70005019668d800280c7353400140318062000a02ece270005016e0e98002809b1684001404b85b2000a022c8eb000500e61828002806f0344001402f85be000a011c3530005006e188800280230c4c001400b81d2000c002820b003900160028032800f000c0cb8b8f00ca1b3c0688bb0800b03a4001800b000a0bb400381ab02aa03640a7801102e60c040898031026617f42dc801b02920074017816b021a051c1348283004605142c287fb14de07f402d8b030a760acc0e24023800609a40a3816b055609ac0d181730292055401881330b7217f40d58043006a066410a806f0046373411488250c9615e415a82b315962acc29a8608806b1a6458986ba805f000c155826b034601f40a3802b15ee066434c865f0d7500ae001807d0ac60d44155826b0152168c015828904ae0782015c0ef1256)) (q (ReplayFast.packedGroup 4 0x25c40018a3713f6003409f40038016008c00480010cb6019400e80030d321a5c02d818f041e2f6c00a80530b6a0044287400380ca196c011863b125e019c32a86b30eca0e7c1ce84b70892000a005c0e9001600140038001148a28bc018897113f6003c51b87071432011c09f400f801600140038a4513f61614000800913d214f42638a2f0cb600344ea80b5080e1fec11287c5079206940368081086e363a006c001008e0072004c0e900be0002003c0e9000a29145178009146e31842e0800703e600144fd89e9098a00040188971145e010c01d807d00d627542a986070042249a004c005148a001c01581f2800f00a4000c0e9003a00040378009004600e41c38079054a2c541d483ab04c202b403a4001800a002c00e8017145e289452289a7001227a429e800d12e227ec2c28a6f13aa003c000800b000a29144fd8585145e289430089e9098e14f42dc895305de004c47f840b0032001c0e3825f1052323c286401986fe20fc5c9819280270014005803d145e27ec5228585144a14f417784c70b721a443498007043606e412f8241100e205c07183d703d624cc1f74007801600142c2853d056a0acc286804f1a7a04843fd87c503d5000601c84bf10a201cc3198001000d003e002803d001628bc512860113d2131c29e85b9148a) (ReplayFast.packedGroup 0 0xcc0748005000e00045228a2f0062))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z4132,Z961,Z961⟩,Z1749,Z2651⟩,⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2803⟩,⟨⟨(R Z553 u44 44),Z3983,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,(R (R Z2195 u44 44) u59 59),(R u64 Z3221 64)⟩,⟨⟨Z735,Z4054,Z735,Z735⟩,Z1550,Z2388,Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,Z4148,Z999,Z999⟩,Z1833,Z2700⟩,⟨⟨(R u1 Z377 1),Z3929,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R u71 Z1999 71),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z596,Z4001,Z596,Z596⟩,Z1451,Z2302,Z3323⟩,⟨⟨(R u1 Z798 1),(R Z4084 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1625,Z2466,Z3563⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,⟨Z1039,(R (R Z4164 u56 56) u127 127),Z1039,Z1039⟩,(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,Z1275,Z2059,(R u57 Z2923 57)⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1487,Z2337,Z3378⟩,⟨⟨Z860,Z4100,Z860,Z860⟩,Z1661,(R u57 Z2499 57),Z3611⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u6 Z1914 6),Z2783⟩,⟨⟨Z478,(R Z3967 u115 115),Z478,Z478⟩,(R u123 (R u91 Z1358 91) 123),(R (R Z2138 u44 44) u58 58),(R u57 Z3122 57)⟩,⟨⟨(R u7 Z695 7),Z4037,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2365,Z3434⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,Z1721,Z2583,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R Z4136 u56 56),Z975,Z975⟩,Z1760,Z2661⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3917,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2818⟩,⟨⟨Z565,Z3989,Z565,Z565⟩,(R u91 Z1404 91),Z2264,(R u64 Z3268 64)⟩,⟨⟨Z763,Z4058,Z763,Z763⟩,Z1562,Z2396,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3789,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1003,(R Z4152 u127 127),Z1003,Z1003⟩,Z1842,Z2707⟩,⟨⟨(R u1 Z386 1),(R Z3933 u124 124),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1204,(R u71 Z2004 71),Z2891⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,Z1457,Z2317,Z3333⟩,⟨⟨(R u1 Z811 1),Z4088,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1635 u128 128),Z2474,Z3569⟩⟩,⟨⟨⟨Z188,Z3841,Z188,Z188⟩,Z1048,Z1881,Z2759⟩,⟨⟨Z451,Z3955,Z451,Z451⟩,(R Z1292 u58 58),(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z653 6),(R Z4022 u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,Z2346,Z3385⟩,⟨⟨Z872,Z4104,Z872,Z872⟩,Z1693,(R u57 Z2506 57),Z3632⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3882,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R u6 Z1921 6),Z2787⟩,⟨⟨(R u91 Z503 91),(R Z3971 u56 56),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u123 (R u91 Z1368 91) 123),(R (R Z2143 u44 44) u58 58),(R u64 Z3172 64)⟩,⟨⟨(R u7 Z704 7),Z4041,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1520,Z2369,Z3445⟩,⟨⟨Z905,(R Z4120 u124 124),Z905,Z905⟩,Z1727,(R (R Z2592 u113 113) u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z4140,Z981,Z981⟩,(R (R Z1798 u107 107) u115 115),Z2685⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3921,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1973 7),Z2823⟩,⟨⟨Z576,Z3993,Z576,Z576⟩,Z1412,(R (R Z2274 u107 107) u124 124),(R u64 Z3276 64)⟩,⟨⟨Z777,(R Z4062 u127 127),Z777,Z777⟩,(R u91 Z1571 91),Z2406,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,(R Z4156 u115 115),Z1019,Z1019⟩,Z1849,Z2725⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3937 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),Z2038,Z2901⟩,⟨⟨Z616,(R Z4009 u124 124),Z616,Z616⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨⟨(R u65 Z830 65),(R Z4092 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1639 u128 128),(R Z2484 u128 128),Z3589⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3861,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1056 u69 69),Z1889,Z2770⟩,⟨⟨Z459,(R Z3959 u107 107),Z459,Z459⟩,Z1306,(R u57 Z2080 57),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z668 70),(R Z4028 u56 56),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1505,Z2356,Z3413⟩,⟨⟨Z880,Z4108,Z880,Z880⟩,Z1704,Z2557,Z3642⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2792⟩,⟨⟨Z527,Z3975,Z527,Z527⟩,Z1387,(R (R Z2164 u105 105) u122 122),Z3204⟩,⟨⟨(R u71 Z720 71),(R Z4045 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2377,Z3470⟩,⟨⟨(R u91 Z929 91),(R Z4124 u107 107),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1736,(R Z2616 u59 59),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R Z4144 u124 124),Z990,Z990⟩,(R Z1823 u44 44),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z368,Z3925,Z368,Z368⟩,(R Z1187 u56 56),(R u71 Z1988 71),Z2836⟩,⟨⟨Z580,Z3997,Z580,Z580⟩,Z1428,Z2297,Z3318⟩,⟨⟨Z786,(R Z4080 u107 107),Z786,Z786⟩,Z1615,(R (R Z2434 u107 107) u127 127),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,Z1860,Z2742⟩,⟨⟨Z431,Z3944,Z431,Z431⟩,Z1269,Z2048,Z2908⟩,⟨⟨Z625,(R Z4013 u127 127),Z625,Z625⟩,Z1482,Z2333,Z3372⟩,⟨⟨Z849,(R Z4096 u115 115),Z849,Z849⟩,(R u1 Z1649 1),(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R Z1900 u69 69),(R Z2779 u56 56)⟩,⟨⟨Z468,Z3963,Z468,Z468⟩,(R (R Z1318 u89 89) u122 122),Z2122,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1511,Z2360,Z3425⟩,⟨⟨Z889,(R Z4112 u127 127),Z889,Z889⟩,Z1715,(R Z2565 u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2797⟩,⟨⟨(R Z549 u44 44),Z3979,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1391,(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4050,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2382,Z3486⟩,⟨⟨Z953,(R (R Z4128 u56 56) u107 107),Z953,Z953⟩,Z1744,(R Z2620 u59 59),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z965,Z4133,Z965,Z965⟩,Z1751,Z2655⟩,⟨⟨(R u71 Z313 71),Z3913,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2804⟩,⟨⟨Z554,Z3984,Z554,Z554⟩,(R Z1400 u27 27),(R Z2196 u59 59),(R Z3237 u59 59)⟩,⟨⟨Z739,Z4055,Z739,Z739⟩,(R Z1555 u27 27),Z2393,Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,(R Z4149 u56 56),Z1000,Z1000⟩,Z1837,Z2703⟩,⟨⟨(R u1 Z379 1),Z3930,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u71 Z2000 71),Z2886⟩,⟨⟨Z599,Z4002,Z599,Z599⟩,Z1452,Z2304,Z3327⟩,⟨⟨(R u1 Z802 1),Z4085,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1627,Z2468,Z3564⟩⟩,⟨⟨⟨Z163,Z3837,Z163,Z163⟩,⟨Z1041,(R Z4165 u124 124),Z1041,Z1041⟩,(R Z1876 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z442,Z3952,Z442,Z442⟩,Z1277,Z2061,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z638 6),Z4019,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,Z2339,Z3380⟩,⟨⟨Z863,(R Z4101 u127 127),Z863,Z863⟩,(R u65 Z1670 65),(R u57 Z2502 57),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3877,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u6 Z1915 6),Z2784⟩,⟨⟨Z481,(R Z3968 u115 115),Z481,Z481⟩,(R u91 Z1365 91),(R (R Z2140 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z697 7),(R Z4038 u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2366,Z3437⟩,⟨⟨Z897,(R Z4117 u115 115),Z897,Z897⟩,Z1722,(R (R Z2588 u113 113) u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z4137 u124 124),Z976,Z976⟩,Z1763,Z2662⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3918,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2819⟩,⟨⟨Z566,Z3990,Z566,Z566⟩,(R u91 Z1406 91),Z2267,(R u64 Z3270 64)⟩,⟨⟨Z771,(R Z4059 u56 56),Z771,Z771⟩,Z1563,Z2398,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3791,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,(R Z4153 u115 115),Z1004,Z1004⟩,Z1846,Z2710⟩,⟨⟨(R u65 Z396 65),(R Z3934 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,Z2005,Z2892⟩,⟨⟨Z610,Z4006,Z610,Z610⟩,Z1462,(R (R Z2323 u105 105) u125 125),Z3335⟩,⟨⟨Z814,(R Z4089 u127 127),Z814,Z814⟩,(R Z1636 u128 128),Z2476,Z3570⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,(R Z1051 u69 69),Z1883,Z2760⟩,⟨⟨Z453,Z3956,Z453,Z453⟩,(R Z1293 u58 58),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2348,Z3386⟩,⟨⟨Z873,Z4105,Z873,Z873⟩,Z1695,Z2541,Z3633⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2788⟩,⟨⟨(R u91 Z506 91),(R Z3972 u56 56),(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 (R Z1369 u89 89) 91),Z2156,(R u64 Z3173 64)⟩,⟨⟨(R u7 Z706 7),(R Z4042 u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1522,Z2371,Z3446⟩,⟨⟨(R Z919 u27 27),Z4121,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1730,(R Z2593 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z4141 u115 115),Z984,Z984⟩,Z1799,Z2686⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3922,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2824⟩,⟨⟨Z577,Z3994,Z577,Z577⟩,Z1413,Z2276,(R u64 Z3277 64)⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,(R u91 Z1572 91),Z2410,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,(R (R Z4157 u115 115) u127 127),Z1022,Z1022⟩,Z1850,Z2726⟩,⟨⟨Z421,(R Z3938 u127 127),Z421,Z421⟩,(R u57 Z1234 57),Z2042,Z2904⟩,⟨⟨Z618,(R Z4010 u124 124),Z618,Z618⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4093,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1640,(R Z2485 u128 128),Z3591⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3862,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,Z1890,Z2771⟩,⟨⟨Z460,(R Z3960 u107 107),Z460,Z460⟩,Z1307,(R u57 Z2081 57),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z670 70),(R Z4029 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2357,Z3415⟩,⟨⟨Z882,(R Z4109 u56 56),Z882,Z882⟩,Z1705,Z2560,Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R u70 Z1938 70),Z2793⟩,⟨⟨Z529,Z3976,Z529,Z529⟩,Z1388,(R (R Z2166 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1528,Z2379,Z3471⟩,⟨⟨(R u91 Z935 91),(R Z4125 u107 107),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1741,Z2617,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z992,Z4145,Z992,Z992⟩,(R Z1824 u44 44),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u1 Z370 1),Z3926,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1191,(R u71 Z1993 71),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z583,Z3998,Z583,Z583⟩,Z1439,Z2299,Z3319⟩,⟨⟨Z787,Z4081,Z787,Z787⟩,Z1616,Z2435,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,(R Z4161 u127 127),Z1034,Z1034⟩,Z1866,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z433,Z3945,Z433,Z433⟩,Z1270,Z2049,(R Z2909 u128 128)⟩,⟨⟨(R Z627 u69 69),(R Z4014 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1483,Z2334,Z3373⟩,⟨⟨Z854,Z4097,Z854,Z854⟩,(R u1 Z1650 1),(R u57 Z2493 57),Z3602⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3873,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),(R Z1901 u69 69),Z2780⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,(R (R Z1319 u89 89) u122 122),Z2124,(R u57 Z3116 57)⟩,⟨⟨(R u70 Z677 70),Z4034,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,Z2361,Z3427⟩,⟨⟨Z892,(R Z4113 u107 107),Z892,Z892⟩,Z1716,(R Z2566 u58 58),Z3658⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3907,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z2800⟩,⟨⟨(R Z550 u44 44),Z3980,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1392,(R (R Z2191 u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4051,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2383,Z3488⟩,⟨⟨Z954,(R (R Z4129 u107 107) u124 124),Z954,Z954⟩,Z1745,Z2647,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,(R Z4134 u115 115),Z973,Z973⟩,Z1752,Z2656⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3914,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),Z1952,Z2806⟩,⟨⟨Z557,Z3987,Z557,Z557⟩,(R u91 Z1402 91),Z2260,(R u64 Z3265 64)⟩,⟨⟨Z745,Z4056,Z745,Z745⟩,(R Z1559 u27 27),Z2394,Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1001,(R Z4150 u124 124),Z1001,Z1001⟩,Z1838,Z2704⟩,⟨⟨(R u1 Z382 1),(R Z3931 u56 56),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1200,(R u71 Z2002 71),Z2888⟩,⟨⟨(R Z601 u5 5),(R Z4003 u115 115),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1453,Z2306,Z3328⟩,⟨⟨(R u1 Z804 1),(R Z4086 u56 56),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1630,Z2470,Z3566⟩⟩,⟨⟨⟨Z164,Z3839,Z164,Z164⟩,⟨Z1043,(R (R Z4166 u124 124) u127 127),Z1043,Z1043⟩,Z1879,Z2753⟩,⟨⟨Z443,Z3953,Z443,Z443⟩,Z1283,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨(R u6 Z648 6),Z4020,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2341,Z3382⟩,⟨⟨Z866,Z4102,Z866,Z866⟩,(R u65 Z1673 65),(R u57 Z2503 57),Z3620⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3880,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2785⟩,⟨⟨Z487,Z3969,Z487,Z487⟩,(R u123 (R u91 Z1366 91) 123),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1518,Z2367,Z3439⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1724,(R (R Z2589 u113 113) u122 122),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z4138,Z977,Z977⟩,Z1769,Z2663⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3919 u107 107),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z2820⟩,⟨⟨Z569,Z3991,Z569,Z569⟩,(R u91 Z1407 91),(R (R Z2272 u107 107) u124 124),(R u64 Z3271 64)⟩,⟨⟨Z772,(R Z4060 u124 124),Z772,Z772⟩,(R u91 Z1565 91),Z2399,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,(R (R Z4154 u56 56) u115 115),Z1008,Z1008⟩,Z1847,Z2721⟩,⟨⟨(R u65 Z399 65),Z3935,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),Z2011,Z2895⟩,⟨⟨Z612,(R Z4007 u56 56),Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨⟨(R u65 Z821 65),Z4090,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1637 u128 128),(R Z2482 u128 128),Z3581⟩⟩,⟨⟨⟨Z190,Z3858,Z190,Z190⟩,(R Z1053 u69 69),Z1884,Z2761⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,(R Z1294 u58 58),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z664 70),Z4025,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2351,Z3388⟩,⟨⟨Z875,Z4106,Z875,Z875⟩,Z1696,Z2547,Z3635⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3884,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u6 Z1924 6),Z2790⟩,⟨⟨(R u91 Z512 91),(R Z3973 u124 124),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1375,Z2158,(R u64 Z3174 64)⟩,⟨⟨Z709,Z4043,Z709,Z709⟩,Z1523,Z2372,Z3467⟩,⟨⟨Z925,(R Z4122 u127 127),Z925,Z925⟩,Z1731,Z2610,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4142,Z986,Z986⟩,(R Z1820 u44 44),Z2689⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3923,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R u7 Z1978 7),(R Z2831 u56 56)⟩,⟨⟨Z578,(R Z3995 u107 107),Z578,Z578⟩,Z1415,Z2283,(R u64 Z3283 64)⟩,⟨⟨Z781,Z4078,Z781,Z781⟩,(R Z1584 u127 127),Z2412,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4158 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,Z2729⟩,⟨⟨Z424,Z3940,Z424,Z424⟩,(R u57 Z1235 57),Z2043,(R Z2906 u128 128)⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,(R (R Z1480 u89 89) u125 125),Z2329,Z3352⟩,⟨⟨Z845,Z4094,Z845,Z845⟩,(R u1 Z1644 1),(R Z2486 u128 128),Z3593⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1892,(R Z2776 u56 56)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,Z1312,(R u57 Z2083 57),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2358,Z3417⟩,⟨⟨Z884,(R Z4110 u124 124),Z884,Z884⟩,Z1707,(R Z2562 u58 58),Z3652⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u70 Z1940 70),Z2794⟩,⟨⟨Z530,(R Z3977 u127 127),Z530,Z530⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z723 71),(R Z4047 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2380,Z3477⟩,⟨⟨(R Z947 u115 115),(R (R Z4126 u107 107) u115 115),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1742,(R Z2618 u59 59),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z995,(R Z4146 u127 127),Z995,Z995⟩,(R Z1825 u44 44),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u1 Z373 1),(R Z3927 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R u71 Z1994 71),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z586,Z3999,Z586,Z586⟩,Z1445,Z2300,Z3320⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,Z1618,Z2463,Z3550⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1035,(R (R Z4162 u56 56) u124 124),Z1035,Z1035⟩,Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z434,Z3946,Z434,Z434⟩,Z1271,Z2051,(R Z2910 u128 128)⟩,⟨⟨(R Z628 u69 69),Z4015,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1484,Z2335,Z3375⟩,⟨⟨Z856,(R Z4098 u56 56),Z856,Z856⟩,(R u1 Z1653 1),(R u57 Z2496 57),Z3609⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3874,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1079,Z1905,Z2781⟩,⟨⟨Z472,Z3965,Z472,Z472⟩,(R (R Z1320 u89 89) u122 122),Z2126,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z679 70),Z4035,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2362,Z3432⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,Z1718,(R Z2567 u58 58),Z3661⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3908,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2801⟩,⟨⟨(R Z551 u44 44),Z3981,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1393,(R (R Z2193 u44 44) u59 59),(R u64 Z3219 64)⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,Z2385,Z3491⟩,⟨⟨Z955,(R Z4130 u107 107),Z955,Z955⟩,Z1746,Z2649,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z4135,Z974,Z974⟩,Z1754,Z2657⟩,⟨⟨Z315,Z3916,Z315,Z315⟩,(R u71 Z1144 71),Z1958,Z2817⟩,⟨⟨Z558,Z3988,Z558,Z558⟩,(R u91 Z1403 91),Z2262,(R u64 Z3267 64)⟩,⟨⟨Z751,(R Z4057 u115 115),Z751,Z751⟩,(R u91 Z1561 91),Z2395,Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,Z1839,Z2706⟩,⟨⟨(R u1 Z383 1),(R Z3932 u56 56),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R u71 Z2003 71),Z2889⟩,⟨⟨(R Z602 u5 5),(R Z4004 u115 115),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1454,Z2311,Z3331⟩,⟨⟨(R u1 Z806 1),(R Z4087 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1634,Z2472,Z3568⟩⟩,⟨⟨⟨Z187,Z3840,Z187,Z187⟩,⟨Z1045,(R Z4167 u127 127),Z1045,Z1045⟩,Z1880,Z2758⟩,⟨⟨Z450,Z3954,Z450,Z450⟩,(R Z1291 u58 58),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z650 6),Z4021,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2342,Z3384⟩,⟨⟨Z868,(R Z4103 u107 107),Z868,Z868⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57),Z3629⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3881,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),(R u6 Z1920 6),Z2786⟩,⟨⟨(R Z495 u27 27),Z3970,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u123 (R u91 Z1367 91) 123),(R Z2142 u58 58),Z3158⟩,⟨⟨(R u7 Z703 7),Z4040,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1519,Z2368,Z3441⟩,⟨⟨Z902,(R Z4119 u56 56),Z902,Z902⟩,Z1725,(R (R Z2591 u113 113) u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z4139 u127 127),Z978,Z978⟩,Z1773,Z2667⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3920 u107 107),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2821⟩,⟨⟨Z574,Z3992,Z574,Z574⟩,(R u91 Z1409 91),(R (R Z2273 u107 107) u124 124),(R u64 Z3274 64)⟩,⟨⟨Z775,Z4061,Z775,Z775⟩,(R u91 Z1566 91),Z2401,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,(R (R Z4155 u115 115) u124 124),Z1013,Z1013⟩,Z1848,Z2722⟩,⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R Z2035 u56 56),Z2897⟩,⟨⟨Z613,(R Z4008 u56 56),Z613,Z613⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3339⟩,⟨⟨(R u65 Z824 65),Z4091,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1638 u128 128),Z2483,Z3582⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1054 u69 69),Z1886,Z2762⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,(R Z1295 u58 58),(R u57 Z2078 57),(R u64 Z3070 64)⟩,⟨⟨(R u70 Z667 70),Z4027,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1502,Z2353,Z3390⟩,⟨⟨Z876,(R Z4107 u115 115),Z876,Z876⟩,Z1701,Z2548,Z3641⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3897,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2791⟩,⟨⟨(R Z522 u107 107),(R Z3974 u124 124),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1386,Z2161,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z714 71),(R Z4044 u56 56),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2374,Z3469⟩,⟨⟨(R u91 Z926 91),(R Z4123 u107 107),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1733,(R Z2615 u59 59),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,(R Z4143 u56 56),Z987,Z987⟩,Z1822,Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3924,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,Z1979,Z2835⟩,⟨⟨Z579,(R Z3996 u107 107),Z579,Z579⟩,Z1418,Z2287,Z3317⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,Z1587,(R (R Z2433 u107 107) u127 127),Z3533⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4159 u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,Z2736⟩,⟨⟨Z425,Z3942,Z425,Z425⟩,(R Z1237 u27 27),Z2045,(R Z2907 u128 128)⟩,⟨⟨Z622,Z4012,Z622,Z622⟩,Z1481,Z2330,Z3353⟩,⟨⟨Z847,Z4095,Z847,Z847⟩,(R u1 Z1647 1),(R Z2487 u128 128),Z3595⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1067 6),Z1895,(R Z2777 u56 56)⟩,⟨⟨Z466,Z3962,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z674 70),(R Z4031 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2359,Z3424⟩,⟨⟨Z886,Z4111,Z886,Z886⟩,Z1710,(R Z2563 u58 58),Z3653⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2796⟩,⟨⟨Z535,(R Z3978 u127 127),Z535,Z535⟩,Z1390,(R (R Z2168 u105 105) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2381,Z3479⟩,⟨⟨Z951,(R Z4127 u107 107),Z951,Z951⟩,Z1743,(R Z2619 u59 59),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,(R Z4147 u115 115),Z998,Z998⟩,Z1828,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u1 Z376 1),(R Z3928 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,(R u71 Z1997 71),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z590,Z4000,Z590,Z590⟩,Z1450,Z2301,Z3321⟩,⟨⟨(R u1 Z795 1),Z4083,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1621,Z2465,Z3555⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨Z1037,(R Z4163 u56 56),Z1037,Z1037⟩,(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z437,Z3947,Z437,Z437⟩,Z1272,Z2054,(R Z2911 u128 128)⟩,⟨⟨(R Z630 u69 69),Z4016,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1486,Z2336,Z3376⟩,⟨⟨Z858,(R Z4099 u124 124),Z858,Z858⟩,(R u1 Z1659 1),(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R u6 Z1912 6),Z2782⟩,⟨⟨Z474,Z3966,Z474,Z474⟩,(R Z1321 u122 122),Z2135,(R u57 Z3118 57)⟩,⟨⟨Z686,Z4036,Z686,Z686⟩,Z1514,Z2363,Z3433⟩,⟨⟨Z895,Z4115,Z895,Z895⟩,Z1720,Z2579,Z3663⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2802⟩,⟨⟨(R Z552 u44 44),Z3982,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1394,(R (R Z2194 u44 44) u59 59),(R u64 Z3220 64)⟩,⟨⟨(R u71 Z732 71),(R Z4053 u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1549,Z2387,Z3495⟩,⟨⟨Z959,(R (R Z4131 u107 107) u127 127),Z959,Z959⟩,Z1748,Z2650,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
