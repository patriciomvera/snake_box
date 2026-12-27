import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175194349) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 1105925) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021021) (lf 5973401673)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 15435874311) (lf 58827831861283) (lf 58827831861283)) (lf 12953575609) (lf 6376087639)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527523827993837576) (lf 15503777959)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023577) (lf 117661166649416) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 62129722662957))) (node (node (node (lf 73733) (lf 1024085) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 12885426181) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 119311441666201)) (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 12080021521) (lf 1417261) (lf 1417261)) (lf 1630403) (lf 105785658223678075989245982)) (node (node (lf 119309428007061) (lf 3522871) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827363070096) (lf 109963242962996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 16040714439) (lf 1135039063399170220))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 57728185999399) (lf 16107044869) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372719) (lf 1558297154224209946)) (node (node (lf 117108525703317) (lf 3162391) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 819217) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 6241853473)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 4362346525) (lf 3375473) (lf 4362346525) (lf 4362346525)) (node (lf 11584834534455803985946) (lf 139652607492186) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1080978823360086160) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 17114587327) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447385737) (lf 12214255623) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588483047582) (lf 8389369941)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 100065759117336) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 6778560549)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 15906726059)) (node (node (lf 1368227) (lf 3219847) (lf 1368227) (lf 1368227)) (node (lf 68723839311931) (lf 136355548954736) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755513507862) (lf 9372026984762365821102)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175177961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 1089553) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 66526426882073)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 16107044871) (lf 96218878664867) (lf 96218878664867)) (lf 12953559225) (lf 6376054863)) (node (node (lf 84626873552489231146975240) (lf 3178801) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494582086001678942224) (lf 117659019165736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119310502125765) (lf 62129454243941)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 128656283091016) (lf 101717107974313) (lf 101717107974313)) (lf 7449731147) (lf 110016824881924623227781164))) (node (node (node (lf 1122437) (lf 696373) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 14227767301) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956087) (lf 136903762026649)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 12482723857) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 12080414772) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 126458199326806) (lf 136902151184537) (lf 136902151184537)) (lf 5436465225) (lf 62129856929871))) (node (node (node (lf 79791760533807327459983364) (lf 16980353213) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347790445215167578120) (lf 16912449541) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 122610245001371)) (node (node (lf 7822122132367603810436) (lf 3424537) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 1585318752055590944)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835849238) (lf 131953610063926) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 981897982156300482) (lf 1080992019110232232)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559963) (lf 16643981412) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237829) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 17114833137) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 12885426183) (lf 128105521160329) (lf 128105521160329)) (lf 35738356162593) (lf 105181121517887267174711324)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 116558433779736) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 1612349146718330950)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 15772246187)) (node (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 122610110881991) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 16175145137) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 11274616837) (lf 56628003266595) (lf 56628003266595)) (lf 7084401006900703232156) (lf 8120901705)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 16912449543) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 8523603999)) (node (node (lf 84628054252200188107210760) (lf 3375413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 128654135607336) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 66528037642343)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 139651399532616) (lf 136902151184567) (lf 136902151184567)) (lf 14027448523) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 16712016089) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 14630469637) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 1794139)) (node (node (lf 83418980840616371454885892) (lf 3244303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234853) (lf 13422362641) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 1144036915530088654)) (node (node (lf 17044376608787) (lf 3277117) (lf 17044376608787) (lf 17044376608787)) (node (lf 103366442524836) (lf 136351522422836) (lf 103366442524836) (lf 103366442524836)) (lf 58829979607107) (lf 136905372803303)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405433495704) (lf 138552827412566) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 7583965261) (lf 62129856897071))) (node (node (node (lf 7379382255801213173892) (lf 210015244632158) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 1105937) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 120960977551514)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 16643981329) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1892547)) (node (node (lf 120409073868947) (lf 3375433) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (lf 1679437) (lf 61030211084363)) (node (node (lf 864779649611399312) (lf 3375481) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 104466222637210) (lf 131956831289446) (lf 104466222637210) (lf 104466222637210)) (lf 120960776315076) (lf 140203907735727))) (node (node (node (lf 253969) (lf 16980582641) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 14227767303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35737953509409) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 1612349146650951718)) (node (node (lf 85837127663781805736280084) (lf 3359063) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 12885721152) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 122060287959238) (lf 62129722499121)))) (node (node (node (node (lf 1597587) (lf 991333) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 12214255621) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808193998979228) (lf 119311441764553)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 10200743953) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703145) (lf 126458065109076) (lf 106115288703145) (lf 106115288703145)) (lf 13893198023) (lf 1135039063399416012))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 1558297154291458122)) (node (node (lf 99516339626131) (lf 3424531) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 1144036915261587614)) (node (node (lf 50031738740763) (lf 3408193) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 105565330604086) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328519692063694914) (lf 136904835915945)) (node (node (lf 35736342749209) (lf 3539307) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 128657491050586) (lf 34638710399003) (lf 34638710399003)) (lf 132505178595533) (lf 61030076833871))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 11274616839) (lf 101716168335497) (lf 101716168335497)) (lf 7084410014100092207262) (lf 6241869901)) (node (node (lf 30238650327059) (lf 3490077) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228243495) (lf 17046683665) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 128658297077922)) (node (node (lf 981886983818403986) (lf 3490121) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167352037526) (lf 119859250413626) (lf 101167352037526) (lf 101167352037526)) (lf 7315497035) (lf 1630363545496281130)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 140203773452463))) (node (node (node (lf 1302673) (lf 139654890193088) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 14630469639) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 995415378645057692)) (node (node (lf 6715326495144419672198) (lf 3506473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 138548666662936) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453641) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3490135) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 136352327729216) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 122060220711062) (lf 111225344864161882050265136))))) (node (node (node (node (node (lf 286725) (lf 16175194345) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 8120901719)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 6376087631)) (node (node (lf 31338296188951) (lf 3326251) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446957) (lf 105564391079976) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877768) (lf 131407143297191)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 119860189937736) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 68727060930637))) (node (node (node (lf 172037) (lf 1024053) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 12885991488) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956091) (lf 136903762043033)) (node (node (lf 1234000593027235859) (lf 3195149) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703019) (lf 12080783412) (lf 3288703019) (lf 3288703019)) (lf 1663171) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3178809) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 16040845519) (lf 1957999))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 16107217008) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 1187940) (lf 15906250925) (lf 15906250925)) (lf 43435608825923) (lf 6241787937)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103861798) (lf 12214632502) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 4362346521) (lf 3408241) (lf 4362346521) (lf 4362346521)) (node (lf 1414163272302936090) (lf 15435874404) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1080978823225868432) (lf 110621361574202983892762670))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 12214919222) (lf 101716705222793) (lf 101716705222793)) (lf 9371806279240076607646) (lf 6241820701)) (node (node (lf 84023517546408279781031942) (lf 3359011) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 13134568226422339960868)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 100344827939109294114947140) (lf 130307900137643)) (node (node (lf 1400995) (lf 3375485) (lf 1400995) (lf 1400995)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 1540279456911376406) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204357) (lf 16175177937) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1187973) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 5973385289)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 16107233392) (lf 102816082665643) (lf 102816082665643)) (lf 12953559201) (lf 8523604055)) (node (node (lf 84628054144109948558278664) (lf 3211569) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 91882494649641645491191824) (lf 119858042454056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595147973) (lf 66527500755045)) (node (node (lf 2214846491) (lf 3277151) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (lf 6375989319) (lf 139104396091627))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 14228168788) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956079) (lf 136903761928345)) (node (node (lf 84672462880915) (lf 3326221) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 12483436602) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 7969822190145161576584) (lf 3473723) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 126455917625396) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 7583965263) (lf 62129856929839))) (node (node (node (lf 79791760605864921497911300) (lf 139104060407996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826474012186542088) (lf 16912523388) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 122060556427466)) (node (node (lf 7822230220957683957892) (lf 3473689) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 1585318751787155488)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396149973036613654) (lf 136351656640566) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1053955576194228418) (lf 1117020816129196200)) (node (node (lf 725166411895472272) (lf 3506545) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 103916399583387) (lf 16912449636) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237781) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 17114833089) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 12886007872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738222010417) (lf 121510733455565)) (node (node (lf 100615985504407) (lf 3162407) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 117657945423896) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 1612349146718330918)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 55528088969251) (lf 3473789) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311917) (lf 139654889193596) (lf 68723839311917) (lf 68723839311917)) (lf 122610110881943) (lf 62129856913489)))) (node (node (node (node (lf 1335431) (lf 16174948529) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 11275378728) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401697964) (lf 5973286937)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 16912539772) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 84628054252200188107194376) (lf 3391797) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 131952670539816) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 62129454243913)) (node (node (lf 2080595991) (lf 3440993) (lf 2080595991) (lf 2080595991)) (node (lf 101717107875993) (lf 117661971955796) (lf 101717107875993) (lf 101717107875993)) (lf 14027448519) (lf 139104127639725))) (node (node (node (lf 73735) (lf 16712016057) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 14630821978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 83418980840616371656237060) (lf 3260687) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7315365933) (lf 13422960712) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 1004422578034032798)) (node (node (lf 50029859676187) (lf 3309885) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366442524820) (lf 138550545711156) (lf 103366442524820) (lf 103366442524820)) (lf 12175256455500821782594) (lf 132506789404873)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405299277976) (lf 139652339056726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7583965257) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 210015244632126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866527) (lf 122060489179290)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 16644186232) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1892515)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (lf 5436448843) (lf 59930564976683)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 136354877866086) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315028) (lf 140203773485263))) (node (node (node (lf 385041) (lf 16980582593) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 3375401) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 16040927463)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542185) (lf 126456722931776) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 62129722712141)) (node (node (lf 88253503491431971867082756) (lf 3383707) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 122060287959190) (lf 62129454063665)))) (node (node (node (node (lf 1597603) (lf 991317) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 12214902838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564735) (lf 136903762043093)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 10201735192) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3424567) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855234388183685070992) (lf 100067638165556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3539297) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703129) (lf 128657088397396) (lf 106115288703129) (lf 106115288703129)) (lf 14966972619) (lf 1135039063399415980))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 1558297154291458074)) (node (node (lf 117108525670547) (lf 3490067) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 954873085387358340) (lf 6376104025)) (node (node (lf 50031738707987) (lf 3440961) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (lf 120410416455883) (lf 128108608430249)) (node (node (lf 2214846489) (lf 3342701) (lf 2214846489) (lf 2214846489)) (node (lf 33539064422427) (lf 131956025983066) (lf 33539064422427) (lf 33539064422427)) (lf 132505178595529) (lf 69826438324303))) (node (node (node (lf 630789) (lf 1720444884026638398) (lf 630789) (lf 630789)) (node (lf 128104447402121) (lf 11275395112) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548590) (lf 8389369947)) (node (node (lf 47830836371475) (lf 3359007) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 17046839422) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 7315726437)) (node (node (lf 981886983952621714) (lf 3539273) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855785096552431766) (lf 12483067962) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241787981) (lf 1630363545428901930)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 9372026984762366017742))) (node (node (node (lf 1433745) (lf 139654890127552) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 14630838362) (lf 58826892337187) (lf 58826892337187)) (lf 11806208974138999439392) (lf 1135028616763637916)) (node (node (lf 7895918115861830975622) (lf 3522857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 139648178307096) (lf 62125695688745) (lf 62125695688745)) (lf 57729259986953) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3539287) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (lf 1695823) (lf 59930565189677)) (node (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 1777753) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548869) (lf 16175194321) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 139269) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 5973401625)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 15704342535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12953575601) (lf 8523604059)) (node (node (lf 48930482233367) (lf 3457325) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446953) (lf 109962437656616) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485861384) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3539291) (lf 14832607389) (lf 14832607389)) (node (lf 94300641405253634983526424) (lf 13422592072) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 5302214727) (lf 68727060930605))) (node (node (node (lf 303109) (lf 827477) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 13422362629) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211759) (lf 136903762026697)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12214255633) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 140202699612375)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 117659824472116) (lf 33538661720085) (lf 33538661720085)) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (node (lf 106115288604825) (lf 119861129461846) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 62129856929895))) (node (node (node (lf 40134926082057) (lf 16980484317) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 16643981317) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117047) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 3375385) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 1585318752055656528)) (node (node (lf 102814874558611) (lf 3424579) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973103861782) (lf 126456051843126) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129207314800843) (lf 1117024664621465800)) (node (node (lf 87045020344130017658339344) (lf 3441009) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371814563866) (lf 15704342628) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 12482723847) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 8389369933)) (node (node (lf 87421443301523) (lf 3457315) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 105563317338136) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 1892455)) (node (node (lf 6241361947) (lf 3457357) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 14027432139) (lf 16040943819)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 139654083887216) (lf 35738221977645) (lf 35738221977645)) (lf 12617996333166656798742) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335429) (lf 16175177905) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 10200743941) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 8120901717)) (node (node (lf 139273) (lf 3326211) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 6376054815)) (node (node (lf 84628054252200188107210772) (lf 3244337) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645356941328) (lf 11275108392) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 110514274869385) (lf 57731273498697)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 136352864600136) (lf 136901614297269) (lf 136901614297269)) (lf 7449731143) (lf 132507057873101))) (node (node (node (lf 1351813) (lf 8121032793) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 14362001413) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956063) (lf 1117012018962432152)) (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 12885426193) (lf 7315267629) (lf 7315267629)) (lf 97926090784102505085681668) (lf 140202699579599)) (node (node (lf 7969822190145161560200) (lf 3506491) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (lf 58829979623499) (lf 62129453998121)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5436448841) (lf 69826572574823))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 17046683653) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 1237015) (lf 3490073) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 1585317652275527712)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091751) (lf 138550679928886) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173263995074) (lf 1117024664621220008)) (node (node (lf 864779649745649808) (lf 3539313) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911211163) (lf 17046683748) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 17114800369) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738222010401) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 1612345848116068390)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 117660629778496) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 1941613)) (node (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 119311441649815) (lf 62129856716849)))) (node (node (node (node (lf 1597575) (lf 8892402629997261095088) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 12080021509) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697948) (lf 8120901657)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 17046683655) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 136350717116456) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 4228112411) (lf 3473761) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297257) (lf 119860995244116) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 139104396091597))) (node (node (node (lf 188423) (lf 16711884985) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 819205) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 52233044189211)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 90673421238059478307651620) (lf 14227767313) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111747289283) (lf 1144036915530088606)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 139650057355316) (lf 101167217803412) (lf 101167217803412)) (lf 12175328513094859710530) (lf 132506789404841)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 14630551642) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 69826572574767))) (node (node (node (lf 237585) (lf 210015244501054) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 10200743943) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 1810525)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 16912449553) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 1925315)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 116560715481146) (lf 104465954168998) (lf 104465954168998)) (lf 5167996997) (lf 61030076604459)) (node (node (lf 2886000675) (lf 3424633) (lf 2886000675) (lf 2886000675)) (node (lf 103366643761306) (lf 138553901154406) (lf 103366643761306) (lf 103366643761306)) (lf 118761551593620) (lf 140203773485231))) (node (node (node (lf 647185) (lf 16980517057) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 139103053717709)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 15638257863)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542169) (lf 128655746220096) (lf 35737953542169) (lf 35737953542169)) (lf 15906480325) (lf 62129722712109)) (node (node (lf 95119098552483) (lf 3408255) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 118761685827734) (lf 13577312605488510992464)))) (node (node (node (node (lf 873787397950718084) (lf 991285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 12482723845) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 119311441764505)) (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 11274616849) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1614019) (lf 69825364418639)) (node (node (lf 101715094462601) (lf 3473719) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497320592) (lf 102266661453876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 66528037642341)) (node (node (lf 86441664369572614550798358) (lf 3391845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 16040714443) (lf 1080994218401956012))) (node (node (node (lf 1237127) (lf 8389501021) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 15704342533) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 12765570287955624935450)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 954875284410613892) (lf 6376103969)) (node (node (lf 10404224882845128286226) (lf 3473729) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 116560447045686) (lf 34638441930775) (lf 34638441930775)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 4362346527) (lf 3285391) (lf 4362346527) (lf 4362346527)) (node (lf 1414164371881812010) (lf 136354072559706) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178579145) (lf 69826438324271))) (node (node (node (lf 368669) (lf 17114718431) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 12080021511) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548574) (lf 6241869853)) (node (node (lf 47832446984211) (lf 3408159) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 92369177608216) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 7315693605)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (node (lf 104465886920854) (lf 126456320278586) (lf 104465886920854) (lf 104465886920854)) (lf 7315529805) (lf 131407546245323)) (node (node (lf 1351843) (lf 3539321) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 138554169589866) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507910) (lf 9372026984762366017710))) (node (node (node (lf 1695889) (lf 139654621692096) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 819207) (lf 58827831877675) (lf 58827831877675)) (lf 12953575613) (lf 1135028616360984732)) (node (node (lf 7896026205551489900678) (lf 3195179) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446959) (lf 98967321215016) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485877828) (lf 16040911047)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 68727060930661)) (node (node (lf 774711505958748292) (lf 3539327) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100906021045) (lf 5973401685) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 548899) (lf 16175194289) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 1187845) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 48934106505241)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 15704580202) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12953575585) (lf 6376087583)) (node (node (lf 48932092846103) (lf 3522863) (lf 48932092846103) (lf 48932092846103)) (node (lf 91880723694654925561987088) (lf 116559507521576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614661) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (lf 6375989323) (lf 110016824868412175078228012))) (node (node (node (lf 565253) (lf 827445) (lf 565253) (lf 565253)) (node (lf 127005875314855) (lf 13422862408) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 12215001142) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074917) (lf 119858847760436) (lf 4094074917) (lf 4094074917)) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184553) (lf 14362116182) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 69826572574827))) (node (node (node (lf 79790579942186610048679940) (lf 16980484285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582308) (lf 16644087928) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 121510733373595)) (node (node (lf 6641530511650192507012) (lf 3408153) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 1585318752055656480)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396146674501730326) (lf 128655075131446) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 129207314768067) (lf 1117024664621465768)) (node (node (lf 106113677910169) (lf 3457393) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 16107044964) (lf 105016045559979) (lf 105016045559979)) (lf 12544200349672429617172) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 17114833145) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 12483354682) (lf 128104984289417) (lf 128104984289417)) (lf 35738356260913) (lf 8389369885)) (node (node (lf 100615582834835) (lf 3522851) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 109961363914776) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 61029808136231)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558569) (lf 139650460008506) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 16040943787)) (node (node (lf 24741763391523) (lf 3416479) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738221977629) (lf 138555109113976) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755446259734) (lf 1974385)))) (node (node (node (node (lf 1597573) (lf 16175145169) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 10201636888) (lf 30239724199971) (lf 30239724199971)) (lf 139100905971869) (lf 5973385241)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 8523604047)) (node (node (lf 84628054252196339615170568) (lf 3309873) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 126455112319016) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614601) (lf 57731273498665)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 132507057873069))) (node (node (node (lf 1613957) (lf 1693419987324829752) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 14362386518) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 1117012018828214424)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 12886089792) (lf 4094009381) (lf 4094009381)) (lf 97926681115943859833552900) (lf 140202699579551)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433594024) (lf 136353804124246) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62127843418185) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 17046741118) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 30238247673875) (lf 3522841) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 16107315312) (lf 3288719403) (lf 3288719403)) (lf 47834057990211) (lf 1925351)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 864779649745617040) (lf 3252619) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 104466222637226) (lf 128658296356966) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 17114800321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 13422878792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738221944865) (lf 121510733455517)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226791) (lf 10201366552) (lf 12819226791) (lf 12819226791)) (lf 8486466154191170060422) (lf 13208364209916567142438)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 119859653066816) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899516968988) (lf 122609976533143) (lf 62129722695729)))) (node (node (node (node (lf 1335443) (lf 1024121) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 12080685108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401632412) (lf 66526426767385)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 17046757502) (lf 129205167022243) (lf 129205167022243)) (lf 1450199766641705027) (lf 52232909938719)) (node (node (lf 84122774184073) (lf 3359031) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 14227898452) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 139104396091565))) (node (node (node (lf 319495) (lf 136904835801273) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1089636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 51133398212635)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 14228267092) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 50029859659795) (lf 3375425) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366241058964) (lf 102266795671606) (lf 103366241058964) (lf 103366241058964)) (lf 12175328519692063703115) (lf 136904835915977)) (node (node (lf 2214846493) (lf 3506539) (lf 2214846493) (lf 2214846493)) (node (lf 34638710399019) (lf 126458467762266) (lf 34638710399019) (lf 34638710399019)) (lf 114912858317001) (lf 69826438324327))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 10201653272) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 6241869909)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 16912621692) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 1925283)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168982) (lf 117660227125306) (lf 104465954168982) (lf 104465954168982)) (lf 6241755211) (lf 1630363545496281162)) (node (node (lf 1306066984232058915) (lf 3449251) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 104466155389082) (lf 139653412798566) (lf 104466155389082) (lf 104466155389082)) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 9961593105864873607174) (lf 16712081601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 139103053717661)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 48933703852103) (lf 15638257831)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 999917878962077846) (lf 13577312605488510992432)))) (node (node (node (node (lf 1089541) (lf 1024101) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 12483338298) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 136903762043081)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 11275477032) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 119309428007063) (lf 3506487) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497287824) (lf 105565196386356) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 14966972615) (lf 1135037413930401964))) (node (node (node (lf 1368199) (lf 8389500989) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 15704563818) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117051) (lf 1558296054712582170)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 954875284611965060) (lf 6241853521)) (node (node (lf 10404368998033204142098) (lf 3506497) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 2214830105) (lf 3342703) (lf 2214830105) (lf 2214830105)) (node (lf 1414164371881811994) (lf 138553095848026) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1080978823360118928) (lf 69826438291535))) (node (node (node (lf 630829) (lf 17114718399) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 12080701492) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 6241820749)) (node (node (lf 47832447049751) (lf 3522847) (lf 47832447049751) (lf 47832447049751)) (node (lf 91277957943850287122169894) (lf 98966247473176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 128655343566906) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 15906726091)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026781) (lf 139653681234026) (lf 35738222026781) (lf 35738222026781)) (lf 12617996333166656798742) (lf 8855513644349823500462))) (node (node (node (lf 1302663) (lf 138555110064320) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 1106020) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3260715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416605737) (lf 100066832859176) (lf 35737416605737) (lf 35737416605737)) (lf 99135164195684672269221896) (lf 16040911015)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023593) (lf 116561655005256) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 62129722662989)) (node (node (lf 810740302977712260) (lf 57349) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100906021037) (lf 48934106603593) (lf 13577312604388730732592))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc2fb4c7f8b66009c0108c590bea19fc26084ff199625424a6ccad18b231a433f859f10aa27c44fb889b112623cc48d8c7f129a2862082ca2d000a033401380230042041430d861f145228940e18113118e23244658891112622544b6899312ae171c3308a4910e229042d986cb09fe336633f84c10bf104160028027004600840828a4d10ce21b45248a410386044c46488cb1126225449d895708f211d418283e9142228546498cd50e0e334e5128cbf8b661412082ca2d000a03340824cbb90422922650c38d1071041601180210386044c08288c49923332c46240058c0a0012647c15107ad31ee63d89dc800b00146334c7b849623ee44c88fa800b28b40028a21019a041c2fd886f10ee184c3078a4d148228945148c7b18d2138462c8a39098219fc640c7ad10a227c44fb889b112623cc4d38c7f143233643778cc10e2a20e41d38a1098ff0e446408839040633024a6ccd9068523d64eb88f4800b001450c8a2d020e033400089ff129a106c0cb8cbd01c62854461888b1162323c20d8cbd142a17ec50289ff0856108c03b8a1d0af631fc1ab8203072a2844488889b13e2327442887bf1a2d24460128023004223cc488824508ce0ca24a6c94d149a33746698cbd1921312e0d882ef08bd25366378c65071a17ec41c8707040600940108ce31422092c4798105913627c464e8854800b034c5168107020a17ec0668a05000a27fc65f8341085210945268cf118f6334c43680771472292452088b10c26222c512894d09aa32ec012802119420c141248c4b0dd932fe2fd8ceb149a31ec669886d147229245208613144a32fc65dca1119aa32ea65fc025004232841068cbe99d731bc6758d1798f628e2675cce3142208346754ce38bf633546714d138d1e2162679c79519e531f663e8a2098eb344c2668c75135534563d686e89a271c1c10182270e8628e45128d11899a1bb2662ccc51441343e3d687090dd5343626685dc9a1710e41ab4d09889e0f42683c68b10a9341620d8cbd1975340e4288d019912263a67fc0250046008408983291226231a647ca4d19a6323a67ec2ef011533ee4b786cd19f3224c4c94cf78406319267ac68f0d96160e2c188509983009401087070e863302489c9e7122526764f3899c99e71e5c0374cd998d2139451c820d142233641d38838919b26644664cf18c2a2914669886d14922904309860f0b5628945148c6918b21304272867f0d4a28e451887af0cb61b243788cef98c2263a65fc24b060a23dc65f847898f7184c3078c7a99db1edc3784ceb8c1e28a462c867f10aa33a64fb889312360d0a673c91719cb27cc49b4ce38c26289266ccc6319b1338644989d499bf118417583d491a3277c4684cdd8bf621842f94cdb93aa275c49d4cd994721d0c1068a1099af27d444889b10eb533563a18c9299a7219c30a8a448b1f21542c7885299a310a41a148d393c2234a667c3f707a133164398cc4999b17742c688509997226c4f8885499930e541228a10998f0ff41e84cc59492330e40f8a349983092c5084cbf912a24f265ec38d06ad32ee4118a149973225447b4cb78d4632d62a2865298fb208c63e4cb3896a1742658c87710a21ecc52049e593ce2792657ca29104a28d2656c821145132ae64489109953186c41c4ca7872a328a652c3911402319464d82ef0466076423e8330989331244f84ca3844e0d62650c71510da290264fc68510a9327633f85f299370e1c1ab4409881201ba64cc38906b1325e26085f4992b1eb4282885319122542649c3a11071324650a8c8f90462922646c7ad105e214c645c9d1191327cc4f84c8793aa32164eb89c499071a942fc421b89961ba2001ca05000627fc03b821b116223be4e788ee924b226c4924c7f98fe0d72640ca0714020e441ad84430882022a63fca0714021134225808a98fb21cc5244c7b9452289463cc4e518d131de2608c6898eb14044acc89712b131ce4ba89d713ed31c64e7894c8d271a4c26985dc98df2854636c827146931ae32a863898cf319c5224c698c3217d2633c819146931961c6835898c7139430f85f491ff235c4de88fe98c327cc4d14c5f81860e8c424833298bb02f42e94c5b880601ba62cc61b0be5315e167828292bb25744ef894698ab1dbc3ac49af93e626ba629c6d3003931462b582bd00dd313e2b58650989b091c625c9a3189327cc4794c4785160f4a622c0df01ba30fa621c91d188327244d44c3f84260854608cc11001130f622986af10c930ee0c283d098730f440d8864c986f05443264c3589821692619c0d7068930c61068342985f19c40374c2d88023072457c8af11470184443c887114530ae11282f498531e94375488191020022613c00900c222044ef88a0984b0d0c611c9d1184327cc48b4c1f93461ba260ec7930f2201ba60dc54518331aa43254c1787e20f4260ac42f10a5304e27285f0982301dc44289e1115d303e4578076981b27cc4e84c0b81de17d2604c70106b9301e42285d6980b030c2ea4c0390322dc2600c36b17ff20645a1437786ee2ce25fecb3917f70dfc57f4bf98c0618445c04bf786be0cc45fa8b3906ee2c6a5fac36506d62c7a5f9cbf117922f4c3848be097e32fc45e18711178d2fc6385871d17a12fbe3018ba68c1b2fbc306860317252fbe5cf85fd175d2fb640c881b172d) (q (ReplayFast.packedGroup 6 0x1402699c0d71a6310741a24d1b81860cd2611c655094a175a4abc20d0dd91f2661183448dc3346c54f81f11546079437087c912ad34be55d861b1a5b209455b49578bf6209455b86250c522acc54d8727008a207c56b8335015a0cc42038aaf06fa070c08988cb112a255c28285b310e22b3a48bc91713e623123e4c8250f922adc30d8aba8f930e8c54d839d155e0e34553883706be17ec06b8825156e18945598727008a070c08888c51196226c44a897112ae17842f185050d1613342d98adb158e1f245674d2b87fa117a642cc851191346e0f28099012a346c563881915a61ce413a83a1104e2a8a442c9e1110934a60e1847a9a4f0704457c8af00ed349606b85e28f93026c04c806700ca1f24434879f1029346e5658d1b159e1e9438481e50bf6026404a8819104e20943708ad315462adc1d086250c3609ac5598abb040613342d986eb112213f2691c4cd0b6634863fa89c1183f27cc60f4d1b83ca346a68fc75b0eb215642994d1d837a109c23c4d1b8132025440c882715a62a8c39f83a104e934661ed84749143228403048838cfe1a143258abe9103220c4404d1784fa0a0431d8639026a04ec298852d184d215e2118856882b126c2b384bc8827105403484129a0b089c13944098816102267dc38f06a933c62b984bc99a7334c6758b050e422e12675c72d0e3e2c32671cb910e4e2f32669ccd3178d3376022811299b32ecc30d8ba299a72e2c3938b12999333245c38727161d3326386870f160930be3398c2e998b101c1994cc38c3a17d2660c41d08e932fe2e78528997708741384cb1843e0d62657c9c912ad32b634086c6994f10bc6834ca584060d62637c89b12e2177262fca4518be31ba64ac76d0ff532063458c7f8852215263ec68b1a0e31d663985dc98cf275c4ba4c5f8002283462f8629195d317e6578001141a030c51a85d3103e317c5244a0793e625c2502c305049d27fe0da812a916f103c20688b692db13343744583817a054405545818b02160a45bc79500dd223e189848c9117009c0108729197d0d061f88330800300046334005868211e2001c077111e22da000c0cd0002035c50c8003000a040c445896c92a716cc365488b92a632f4632841b11162884439886f10ee29245268a410d16341c4f8889b131e1b2c36385b30cc228943128a2891170df450882271472106c6618a4910e2219c5208a4d111628943128cae92a7254c4b6ca1506ea31f24a9c35f10721c1c5008027004232f4632841b05de254c508837d144221bc43b847d149a29041988d0703b227c4119889b0e6e254466949538e0e009c0108cd50e72289463a8a389123268c4f989508007000406b80cd000a035400144678d0218ea001ca19000620d423381c31989119e01180210226231444d89f108ce2884439886f149229346828d0688cf008401181131192224c49d88c5113627c41ab841b08ea341c5268867089e29241f08a1c8007286400181c3144221cc4378391149229343458823142a20e4383886f149a0e4401280211936319420d847d0406215419889f104ae226c50888f30495000e01080230226232c44a88f71192224c4c988c5113627c450c8467144221bc43b8391149a290441c8d0b0d16287442a86cb10a232c421885b30f5a000c6608a2488cf008401181131196225447b88c91126264c49d88c5113627c450c80251122285467f83e9149221c44338a41149a1a2c42a86cb10a2106c21584670b561eb41ab8003199122460128021197a31941c6841b040620e423a870707b2092c1988257142113fe0a88652800328b400280cd0002040c27f861b0c3e28a4512895314420da41ba88911432285420d8cbc92a7009c011887310ee254a448c4ff0c3628a430f8a2512da29341b4837d143228446538891147125b6013802310ce21b44a9ca49148219842d9891199f6171a448c88b148221c465d488b804e00842d98713192913fe013802309fe28844398877149229044458a290cc2171c4b6889113223274363488b89fe28841af8027004231642fa867f10721304383888b144a16cc28086cb19f22552445c7370e8628441b683791432329450a44ff940e28041b4837506fa286450a8a11197a319411185f50be6167c0d8808a820b12642764001945a001406680270046008408280010c36187c41a8a29144a13fc510887310ee29244a98a4089ff106c01380230042070c08988c7112225b42e386611492219c526842906ae2862000ca2d000a03340008a2110e629246568877148221bc5268a01004e008462c85f50cfe13042cf888b144a16cc27f895112aa226c44989f113261b1432a85d1093213b442887a70d9e28f2445cc590bea167c260867f09ca320451c4001945a00140668027004600840008a4d10ce29240e18113118e2324448889312da264c4458c59145219842e3488b8cfe1a94363865b146100060828197083628b40668a05000227fc214842b1432038c65e835711860d7450a83951116080c50888b1122201dc44d8c9d13e2253451c87010be925363df8850820b28b400280cd004e008c0108105144221cc437887714922934520894d0c36187c5148a2512a719842d985c712da22444a9899109fe3364362494d804e008c010894d144a16cc63f8a290cc2171c4b6889112a6264427f86c50982) (ReplayFast.packedGroup 6 0x38c632a86c69c5f035c5744e2d98e6355a715c2b9079d084e10986ea9c531edc4284e27852e0f3a712c6a510c9388e46281109c3f130470f4173833e05cc0e54e219c2a2e7a70fc5a70a4138766ee8b229c371c245cb497593ae25d42f04d9b8fea268e6cd89a29c331d0c6ba49a793ee1eb438489a69c2f1d0c41c4e1590322e5a709c9e513851e6e03b88ad11391e663cc806d0f3538461138354934f275c4d386ea9c1f1c846aa4e0d885e0efa705cc1510a638262118b389c0f08b41ae4ce580d601a43ce445d835a06c462c445b88ba021422d497186d2070c6ab847519ca25c2702c69f10a9380e6cf8c149c03035c30385e29bff352c4294dfd934e275c4fb88529bf7070c0864df985da0a6a6fbc6770cea01ba6fac6890d9615fc2ee4df3891211f41aa4df180d601b42084def8362117a6f6c5b30f4a1c4c3b887f49bd70cd41988181019137a61b38de7883a0d0a6f2c8251645378e4128b9899fb00fc67e4de1805600bc2ea4ddf858210426eec829104e2e5a6edc61b0ba53766547808a9baf06b42fc48ad93be22b26eac49b0a95374e5de862517053746015818119e522de51b88b7165136865948829172d36664328d97887e21fa6c0c44f06b935ee18287fe92df275c4b7499f93ae267a6adcc670bb9018e0318d990cda356a6bcc9f71193275c4644d4b935227e269bc7690ca525564eb8954982718646094d1b817a0cca490c943124132fe3b483d69917314c68a8ac695a702a41e84063958634b456180631a6d2ace62089769557322c4284a9f9b9224f24cbca9f0e86149a031cd9915862b4c55f8d4b00c6282c033884910ce21c44398adb159e2abc3428997157631645558dd10be213044f88ac71af2139c25c85d5014a04646d0838d018d27c63848d151ace21524cbcd1b1b322afc4338adb0d0a21cc5578871159e2124569809b012e025432a89971b2e27dc4fa89f113ae279c4f9897512fe24dc31d812f1af635b45598d810982179c2ee80cd0c0a2a6c0958125106632fa6c0c09b012e025429085270b9e1d0c54f830508f220cc0968d809adb18046b64d97957e1a146cb8850932f1a144cb4d1b9b322afc4338adb0d0a21cc5578871159e21245698d4b0caa0d7c6e88abb1a36374c55986010b661b144cbc991132e279c4cc897f13f618ec683812f1af5374e1af809b012e025429085270b9e1d0c0968a9f06fa2a6a68dcac30982346c56387090f5a224c68a4d1b86be01945058a5300fa20e439b873909d62a7c00d837d06e607f454d8d1b1545374655585f110721c1c2608abf0d0a21544fb89d7134e345437a8ac69b9f185c4174d7b8836108c6bd4aab883601e4031842315560f440aa80a90be537363d38d9f1aa5372e4fc87fd1b9327244e34dc78e26371630084cd1b8716cc27e4dc18846214a6dfc7ad099a36f663a88509b2b035c1b48d570852358c1a24d7f868a31141a148b1916201da569cabf00c6019c33c8ad30cf530364f88c0d105d2b4e2fd86551afe2b4c312861b15662aec433887115b61a0456785b30d8a264c4cb89d7133225d44fd85dd1aa613346ca4dbb899a36e62ee8977135327244d486e89b6f1cbc4174db59a021b1a6d9c42f10aa35a41a24db183861b1c6d7c9d5105d36b64cc89969b5700640a889409137033444d898e9b53070c6ab8da79b461b1a6d2c0cd0bc1368e503898e9a9736646a58d5b00fa01e433686b29b4301e45298119014a03e26cfc7f51b3b27c46cdc9f31381363e061812c9a97352c6c78d9995ae207c5614d979aa61eb46cacacb0d9e2b1a6c9c839072221ea6c8c3970255363e6ad807d00f219b435b4d8d8f4a1ba26c5c5b30c221b126c4c0cd192d361e097863a9a97018c03386a50cf635fc6a54897912e265a6c2c0bd066d360e6bf8ad2998703bc66143af875e030c1d84d8183862a6a6bfc819158535f63b383d69af70f445554893934e224c4fb88509af3026c04a8d7789ca1cdc30f85269aeb187c41c4d7383861b1a6b8c20d0dd535be3058d6d8b661b126b5c42919d231fa6b4c9f71237275c48d4d6793ee35964eb89a6912f34f444b89ca9ac725e44cc891e9ac3005c00c86d899f3128424e852298a7294c50586d118a5275667c89d49abf07c41944d5d860a09326adcab71ab320945614d5781ae178244dc89b12e217826aac3050fed354e3d388509aa319b43254d4f872a0d62370c6e1153634b43148d369a9b0f6442546e19a861b8440c8d4b90ce2b4a697c1c312a51b86370806700ca018c6a58d2f0f3a212c2e586789a972b2c56d86e1020217ec03e807b00ce01940318a0b10322b4c4388873159e1e7455787a71096070c32a85cb0192005c00c80a70536152c1ea8653155619fc3638d0110ad34be4388d369283152c32948f78846327a370cd371a5e04046a185db015a01e45298063104e20945518ab7065e0cb405e83fd080e172c0a980fb0dc22aba44cc9fd08ea225644c89408dc3070c4128ab70c4a2acc4138aa30dc217ec47b8a9f112a19fc340864d157d23de04c8095106209d244ac727008a0df408988c51196226c44a897111ee178412580d7040631945534d49899a351e3db86e89a8b1a2c4284d43903e2b5a6a0c38d066134fe2d987f49a7b16cc3ff4d3b8f6e1baa69cc383105d1b863708d3790322b4a69ac4a7098a))) (q (q (ReplayFast.packedGroup 6 0x2bf41b28afe9d3f3a7c750c6850d162e9274fcbb30d022f0274ec28d0ed53a6e35686af00293a662ca859f0a4d3a5e74184a10be93a56581872116ed3a4e2d885ab115d145e28b851b10293a46062840506653a3e06b85e49d1b3a3457f838315c13a361b8836f15b93a2e5a3877716853a2632d8bc09d0f06940e54e858e4a36c2741c041007a17d2740caf515e237b45734e7f835e03f273ec5950b8139ee0e186c89cf3167c2784cc19c12330273bc423085e2ce2704c855191a382271ecbdf0eee2f3268acc8d1692354c5a34cf18f4a1d5a667c1ab02a51b863708ac299832d4463f8b3694cf299c5ec8777178d32362178854952f16cc022850292af2c645eb8957169d2a4e2d187e3151f021435c46b5805a00ac19a46b18d6a021c3584a8b810601fc35c4a87835e03ea541ca830c2218545734a8395ee184c5c64a7f896e1482528c4b30a41291e5288a4694f71c843958bc894ef07741984053812a014a539c20503d60a041a381d7123929be5358aff06d22b72535c37d06ce2b82533c7710efa2f12531c61515dd297e32d8bb494b72bb406b8b4094af17540c185d094a703d41ab4a518c0618545754a4b8cb624ba50fc017143d291e5d7860515ed290e5928603166128fe035815294770d7c1d1838d15ea2d240e18cc094672b7c1cb8b1a945f1c245874a2796860e5c5774a1f817a284e19a833314170b140fe4a098a8e150432184b90ba1280e3128a018e6e20e24f9c41d06ce11ca4f3c1c306fa11ea4f0c41d06ce08341a18ce708e5277e3028d568e231c4464649d78e12345200eca430039273e51789d6939328ac4e749bd944627224ccca1b1379263652589989307291c4c6497f949e260a4beca3f12fd25e6513897c92cb285c4bc4961941e25924afca3b12c1251651b895e9287284c4a24935943e250a497ca331269249e21c8cce920f282c497403b9412249a014c029007500c65018030803f007c48342e1805a38f2045c2e119e1014e0148052809f00a4027405180520142024c08d0091011e046804680970234025404980660122023c033008d012e019804a802b005404540138026022a008c01101150076545801c93af29dc00e49cf94e600724e4ca6b003926f6531801c93332a4c00e498d951e00724c1ca97003925fe543801c92fb29bc00e497994be00724b2ca5700392586541801c92bf29fc00e494594b600724a1ca67003924d653d801c925f294c00e492794a20072040c081003901fe03f801c8083010400e403f807e007201dc03b003900c6018801c920f280400e40838106007201ec03d0039018649a8060801324d40044903926a240a03bc98d00ed24164c68960914f26f4453488d937a2232444c9cf111123a64e788e89187273c46148bd939e22f244fc9cf113d23f64f0895e91d7278447e48e793be23aa460c9df1181125e4eb84968147275c05148e593ce25fa471c9e7124d22e64f988b8916b27cc45a48df93e625f216fc94305bd22ee4a188ba833b250c0ce48dd928624ba467c943119d05c64cc81709157266445548db9332260a46cc99912f1158e4e48562856b272415a41d79392075a2b1c9650ac5125e4a2849685bf241c16f42b5920a0ad20ebc8e503ad22ee47381d69173238c0eb419d91be067245ac8db033922ce46e819c82e323640b840a39172028a455c8bb014501de45a8076914f22cc03b406191560182452c8a500c12236453806080132234004488991120022622c035188930fe01b8c3e9c670eac719488b8c22222a185c09106150c260488308861b024418641c5811e0712058c02301610c1e048830683e700940f940e3806a038a070c03501c1086601b8218842f00dc10b44d58072135226cc03909b1135e01c84d6895b009c256404980420122023c021008d02ce01180b28b6b024c2da404b8042012a71ec2b91c7939c61ce834099e302647384105808204122e1c02f19e1170604d85c089e3010427844eb808213aa277c04109dd13b602084ec897700bc25d40538076014a2dfc09b0b850c8604d85be818f00ac06340c980560322065c02b01950c6e04c831a863f026418f41cf81320c8204bc097039d013e01d804e83a3025c0e840518076014262bc2a318ad072e04b81ca81f300f407c40fb807a03ea07ec03d01f908c601f823081ff00f407f431d81320c720e6c097039908d601f8234846f00fc11b4233807e08ca25ec02f097912e601784b8897f00bc25f4201805a08020fec02d03f907fe01681fe82e7025c0b94e3f805638fa6eac5671ba9105601784149ceb07dc0fd829a9ce718246ab4e71856e0c72737c1c306ea11d2736c1850cfa39ae03684189cd336744294e678836214a732c5450b49398e1b18c329cc3340436549b5939226d272fc04d0259386e70d8b989cbb1d8c328491593ae245272dc9d31363279c4d84e5983560f4272bc78d0f1e01ba72ac291079d22b645680769ca70af414d44af8a06141424884ae9ca30b7416d83429c9f1a4442a48a980c226344544e4d8d2a1772725c65b172939262d98d9f1a89271e4e389c91329391e5d08e45903e2e5a721c0d706c60d1c6b185e4910b22140044887860e0184443890a9c831dbc5cd4e3f814e05d40654e3d83b6080271dc5a71c7313042934e3783be0f3a71acd9d0fed38ce026862b0255) (ReplayFast.packedGroup 6 0xf5a823cf8b008d40361798460a00b0a5422883d69ffb0fa42394f3185360f52213c361084e037c1a241ed83da3cc268cccdb08e91a7634e84c90bb9293e1b0841d1a31288e3d388528343068407f4a1b8e7220e2017c00f001a002c0179024925f1a2479c402f80160034007900d001e00340058ffd200a288c50d800f001a002c3028829139200bc49786811b2a293a822c20d099a390a821cc21131d41063dd88ac886f10dc0698344805f00bc015903f8cda175a81ec68510aa40ee31d841b025e0f42498c88d12613ff64e788291ffa272281cc4930a6540de4908346a06740344b2501781be1782802d037142e003c006800b200a260c007800d001640cc80b5037801e00340059005204940be2fc861909d94016006800b001e4014015802d205d40d61fb83cea06700ac0169031880e0cda817c39d066940b640f898ca0570fc41e750298c96292a689c7b31a25059e23c816708e5409e31085f29a9b1db46a65025903a260a811c2fd1ca21fda810d017130536f634e8dbca03f1a046b6501d903a259280dc81b1305406640c8982a02f205c4c6501592b224fa809c0ed039940461828246a01f0c144f9500d90462632805c4cd1b1940260968129034207326b7cd0d1b4635ba803c82712c93dc62928f710a5140164b28827146d400e433898c949f219c5275001836a1b1a7ffc59b0ca13ff630d8de09ff73e2423a4ff9834a0732515ca2b104a28da7fbc68b19813fd61d18ff381860cca7f8c5e31fdf2acc37648919122140a7f6c4d109a630427f5c40d081e01ba7f4c1490ca13f9e24c84f09fcb035c57d4fe3904e2f327f0c82317d53f7e1e882bb07ad3f761f089e085070b5c0ea82829fb70f441ea82eb1ca53f66182872b0ff93f5e1a28fc5084e22b27eac38d18ca0d54052844d01f53f4e22783ce895b15542564fd188ae03ea7e7c38d06a9162e01c88a30b153f364d187f69f971ab43eb88649f93069c07c4fc78da21b4c4be458b8b16066c6074fc5868a0b641a34fc3844e0e541384c5b9d22316a7e0c013002a00f27dfc5f50b3e04127dec093011a14145584fbb8d3221427dcc0a5018d36f63d984c91b793ede38e8b0c9f6b04447d9c8cf12f53ec62858faf893212e27d0c3731f413eb66b2896c9f5721446a987ad179d3ea66e487f49f4f024c04887fc9f4b1ed44294fa188463e8476088549f470dec1b98b789f430f6c76c4f9f8e6220e27cec37d1e91136630984d89f3719546a64f9986fa070c23c4f978c423b8a7cac7810fed3e4e10386ea9f23126c2b384b89f1f3d4c2eb4f8d88463d127c5c89f11493e2644a899a9f0f3df427e455f8b62157c3fa44c5898a17727c2c1c102da1b1a7c1c6190ba13e0630e85d29eff19b42e94d4b8ace19424a6c7bf0996352c4a64e9381263a4a7beca0712a13dee0788356940318ac5004d9181de188c6c849ff819a27fa46fc8df131d3de62118ebf87b63afa7bbc42310a93dd63658edb1ee706ec4574f718b260c827b7cddb1ea61932470c8e10c953d8e32e8f629edb108c7b5c3db1cdd3da62cf86b69ecf18042d98d6d02d21b2a7b2c5af0ee61fd27b1c1350c753d8631d85570c813d7e02285009ebb3d4c32848e1835619420e2c1c5114e23827adc6cb0ab61b1a7acc4a51e113d5e066810e9eab08a41aa4f5382ea029c0634f51877e3d3e471893889b3011428184d90a093ace01c80331d6629b27a6c0470a0510ce2198431181d3d2e2d484c90a053d262118f4787c23d160e1847495472a8c008801500262592725c6611c953d0e0bf812c9e83004c4a14f3f8026260a2d6c6650b593cf604f85e09e771edc5e94f398b521b2a79bc0ad1bb53cd630d862915d53cce01180210002043a798c1e9184d3cbe05085e09e5b188c7714ccd8d3a3332795c69d18ea2532794cb2f0f5a2caa793cb2d0f4e2cba792c4c109f93c8e34585e09e43077c14c4c9d923227d41a28855019a327278fcb7d083a2d3a78dcf1b045a17e43518f0a9e3b188427285f49e3708b42748f0a9e330234048824e9e2f338449448ff8f5a2dca142c13f11fe0a1278acbc70f4e2f12789cb750f4e2dda788c61f0a513c3e3fb87f505f63a4a786c0d715b93c2e00a8011007d3c2602285049e0f1dfc2d887f49e0b01844c486689e07166c6ea4f019dfa0efa77fc7a718293bf646e89fc9df71eb460a4ef9995e232a77bc65f0b593bd66b78af49de716cc30986c49de319fc0668c589ddf01844dd44d9892213626e6c76f0b663732776c5b30f4e1fd2775cac5150222ba774c72f17093b9e02281c302213b9630e8ee381de17ca770c20b040e304276fc61d0ba13b764508edb8cb216b62d686c49db30c142394ed781de0d5a76ac30513cd3b4e1068d3a9da32f642d98b889d9f36b43624ecd9252260468b83bc9d971eb46818d6e9d93368c6b64ec78bfa18045bf4ec598e62142761cd071cde3b0644a89fc9d7f0c141b984729d7b10bc1a24ebb93ea214275cc3051a793ade2198431115d0ad60f783dd05fe09f415a4eb58276309a759c5b30a053ac6049808f0d953abe5d3868117692afe55f80150022004c49749e1860a2782756c8d302793aae0c680a102be04f215ac77b05693aa60e2888d11c13a9e01c858509ae253e004894e9d4b2c9c3408b2491a7234c6074ea39d460dbc1bd8b1a9d47)) (q (ReplayFast.packedGroup 6 0x4256214820d212911c623886ca9a4f06f469351078d0a196c3624c87990e20ba882c68b1aa5440e2278354a203179487fcc731a0d43f6077838b06b143ee00b80c6a1f337ac3f48017215d3bb63968eeca1ef0f8480750f5818643ce1cf8334a1e3376c0528c58a1df10a484a5037a06e26b27acc9551eb2427a876c60320a543ae0ed81fc92630ff442543ed92620fb23cdc79b008d43a631385d2a1cf030c19b50e5843e0d52871c39f0c4e030c72f49bf88ea11ec16983088f8726fc3e150e18f661ff286fc019018d43766b388588dbf1c9c022837d03860c142d986cb1326265447a89551b92093c78486df1a79436e3148f9ea1b30ab4159847a8ac315842ae86cc9e731a3c79c50d78d0a2142791c5fd1e4543560ec81fca1a71e0445050d186ce1c3c10686eb135a248466850c192ea27da734c7a71cd2383a6c1c27504e607641004d598d0a31fa6a1c49f09d934b64c786ca999b30846194c8b8d2a343262dc01702a5314e0cb85e095b70bf462d4ad7899a31bc4a84acf98ca118234fc0d50d3e1782565c38f1c212b1e5038c8919992b0e3968a05808a0df450243eb87d611ca55bc42918652abe2a3864a932f0c1423d4907885610b4820488388e234f23f4c335014a37aa3cfc1bb0d8d1b8625084ec813312842784095855a11ca03ec76d0fd2212c1ec847280c7018c6c1407b82a20f5203cc0b70c59019e4b485b480c7018c5614065912a3b52031c06500c601ec03c807d00ce34b404a86e10dae1b5404c409b87b20ca204ac6252192175a032c06300f601e403e8d59156e174c5618065012a314a032c0631ab22adc2e8849d1586174c03d807900fa019436b8099920e025605e90c280cb2b0c5638acb1ac2019456d88671a8501960328acf0f4a2b0c3b7870900ce018c6ac8ab70ba2127425c809b012a220c40f8d5315ae27dc4fc88731aca37245578c8b1c1e13044cb406590e2018c6ac8ab70ba601948608c5280cb019c0318d59156e174424e84b90e7a21b443885d30136026403d806500fa430448386d70f3e1f9440a50c195ae01ec03c807d017a4302867c6b70be536d60e18db49577127425e488380f601e403e80670cfe1a2c55d85f10be61a1444184a1157e152c32686d70152241a866c7131a7d432e0a88650a193127425c4dbb8e2636ea863c5d7218b127484150c3904e2a8a860c823154510d621a87b510b142fe503869ca17b04b409580a501fd42ee20d8854a173030c2e950b780ee23c410b50b5887242d40ba8c16a16b0e1c19950b387fa0f3a858c76f0ead42be1ac890d06ad3d3e00c80c893e710744f98f4f077942a619a8331030242a2856c33121570fe41fd806ea1530b2403749bf800626fa7d2c2d31f49429e39c8c92a14b0e841d1804ea147236c4fd4dbb8c0e36ea850c6a7029a193284fc61b0ba142762bb818500dd426e2728c790e0a1b4407486d3007d3ab63208639032a05947564aa78ee614b43ab458f954e004c008801513310b566098c79035e03e20c8c8530b1e064416a8c0ea1332dec5b28de71699009e01380250dc5425e05e80c502a93ffe7ff864c95372a6c00980150022258284ac3610685424e0e086630d8d42460d680faa11f06040634df780c637da846d08906860d1410680d715e1422e57e8b2b16362cbc58f89e1163942266188ba8a10f09bc41b826a98b70c0c457400b8016316a7f5c00b1fd53f060058fc09e17002c7854f1b80163c6a040c00b01012a2e0058a8a80ff002c03f403d801600f2041c00b010500fe005803e9d07002c74140418016010274bc00b1d2d37de0058df69caf002c72b4deb801637aa679c00b19e510260058408985f002c6174c5180163142037c00b00dd30760058c1c985b002c6165085830a05e41e950838aea12e2840c69510a141fe31380c6a0f3002c83c507d8ace152283dc2c1063941e630d8e82a0ef05dc0a9507592ca41ce4138944a0e3060c33c85cf0b961482837c2b90531406e80d89c8a0db27244128944a0d705e40aa506983fa0cc249ac93520cf40644c1493590ce24d2831c333066e0e840fe4935801600f401f8c651332241c60e840f0f1600743c887930eda01fc040802912fe417423089bd063a10a48318333066205d40fe8cc704e624d438387390e86257c4bc87ad20cb16cc70150638016103c00e8945008200a404183a3074225844a181fd060a1c8419b80c5097a20d419085211f3225e449e8dc91a79418634585fd1b29417e41289c8a0bb40644398982a03320644a25007871207f2613c68b0d8907ae0f781eb184d28de06b810c8d6b069c07d402b8d021772007c13908420672006c2ff03de091a005c00b001e003451b90070016003c00686b5146e00ac1c69018a03b40744c1505b81ee0d72652c0cd194941661018270a0af1a542f050558d2a2152829c6810bc11ad651b800d0016003c35a9006a0a313347f84fc38e723f0a827c7d30d5221920c8c18f03222152515c3530bf1285e172831c921b0bbc11942d993ca24e2017c2d905a211ca015ca37001e0034005802b203100b6477890c805728ac0178a17005600b441a83349bc30ff419b4a2b9bc228aa826c305204b16cc3fe4a0f855211ca017c02f141e003c006800b10522724826862920494136005800f001a20a46f089c8a09718742ea5049852a) (ReplayFast.packedGroup 6 0x2be454b8be2a2db08bc8b65073a0e62a8a927c49d0ba1458e30c9162a49b115422b8014a497175452b80c6a493175c08d85d0a48f078c72951c18fae470291cc4e7008145b61ae916d2431416e22b905aa46b48d491c522f89d2110c220922ea48b20645e652439b5a1b2a920c43907a148fe63c923d81ea48620b6cb7d0bf62c645e687070cfe2b645268afb10562e440228dcf13b2276c4ee82b5119a36b444a86b70c5e070c7a38db10c6217140898f5b02da3c1291dc825174548e60d885a305e648de008801512fd48d62d181b105e6004a507ca0f05fe093a919c0f50bf148c62218cfd070e110489a8358a45f004c914522d8f961f3489a48e991d22292381c6af01ee1c0c2fc5153a2a60f3a915c3891c2148a627384e900220102913c0150022004c4e752258712328a071c09f01c5488e1ef8e929f8322740254cdb8c2a1cac66d91ea8f9f1f443e78fc0a44344d422a911710c9487e1398271057e0c7290ec7d310c9486e1c49130a4331b4c368803c9bd737ac90bc0c900d207f263dc383008a31ec417431b857e0c6a90ac73b0e09484e2c984eaa42308bc907c45506a9483674d85f899b7336c417520b889e2192904c7c7062a2052903cd030d9148163b581e3053141063de9040a4070224043806f02aa1514900831f0f320b2a900c81110120b2a202c405080601ba8ffcddb213e06042ba806ea3fb193432581490a8201ba8fdc397072a013a8fcc61b0be147de1ff8e54a3eb1d0c3128395107147ce8f98ae506d62b828f9c38106e22ce28f8caf307022dd28f7cbaf15ee2ef45bc8b63169610743408970a3db11548b45185a30a2142449c7b7112634ea8f5c3051f3147a60fb8330a3cf478c5d851e5964a209c5d351e3903e2e9a8f0c41d0779477e40c8ba6a3bb0f540d4815487eb0fd41f9806ea3b710048ecc3ff00dd475e29688aea3ab0cc41d78336856710e41aa409585660252507c2af141d474e1b3820519a1474631385d10ba642742598965018205640a98ccf010e192c36b8dd4a39f27d44718e0ca39b471c59851cb82aa01bc0d483ff23930a3c1e751c790322ca28e2c81f10462ca2874c7c50f8e004284ec0b721d11c6684e8b0d0e322f0a84ec70b0e4a2c3a031c0632139429603190a4a153018c85450ad80c642b2005c06300153fae0318fea9f83018c7e04f1b80c63c6a009c063002500460318010802b018c00a4e9b80c63a6a72bc0631cad22de03188b69ba3018c6e84cf380c633ca204c063081130be0318c2e98a3018c628404f80c6013a028c06300a101be031806e983b018c60e4c2d80c630b2835c3d5079e06a483551c38e661f2c8e0c4e30e0946fe5df905517d546f60318f0b0022005400980410e0946ee3c5876aa373018c337866b00dd46de3408d0ca36b030c0bfc17f0ba546ce1c08609105d46c61628200a35f1b4c3688982a35b0b1c19b4f3f80c6005479f4dd980c61aa43558dd8a35715d42bb85d6a3532f942148b76a34f17bc73f51a588520d126ffc7ad0e2637fa8d1cd8d18860d12855c06321554686162919f830a105a8cec2c9058e0ce28cdc6d10da6250a8ccc06300de30bc29f864a9e83018c00a8f409c27384c3fa519782f244f28cac5f32327029407c4e59836239628c8c429085e2dec7388b649f0f3e1c2f1518f860a3e6457c83a308e60f647f9918d904a2e828c5c01718ca0e340528a12a3131804686518790b246166b386eaa1bb1eb486e8d0ea30719ac3285181885221628bfcba70d0236c28bec76b0dae45ee1758298a2f321cc8b0517793562364300868b1a1945d63458dbea2e7083438d86eca2e31334303900b156617928b7c599093e15228b6c0f506b945ae00c80faa2d31f64432513d834e44f28b3c1b1035219328b2c14907a9458e27085f0a2c32ca48afc81f166545766808d068b5f16bc25484fca2b703cc03f426380c6098c0275159885e0d2a8abc0e500fd33ee1118cfaa2ab06f4749515384ee1d628a8c22104e1453e3db90d0a29b15a42a5514b8bfa1a04362514986c234c28a3c82716b5451658f8b1d07c2422a8a1c6530c9605e40a9514180d219f289fcb610efa2d6a89ec0a902a544ee58f8b1b15be2c7489cc369083a3d1a6e1c71f0956182c6e151378e1a1c245c5513580c600447e051338dd21c3c3848b128b23080c17b826c8acb16442b28320a263088c1aa512f815e0dd46fd512d9c660134895c1cd02f604a2894c1810831449e1ca83d703be08ca892c5fd0e12133425585b322473e1c686512180c6004c00a80111319447e29285270ada12f288ec2e504e5446e0268274a2330134139511785e23c2e0318f0a9fef11947fb4e8586fe3a1255bc369156d36c630a8db08fbb018c0ba806e8fb71f6c04487dc92e318144b841eb804a07aa7f6c0391fd93a1630a8e849dc300dc7704eeb8f4a36ea0e2c08f038928e651c8eea9b630e046d8492f8c0224ba77bc60b1ded3d2e3008f4a9d4f1254753500b8e26402a256c7b710a5124e24984ac9e430ba47904d438b32350a837c1db20dd3f260548fc89f8f1b3c7e3511580c6004c008801512bd444e0318013002200544de46b581521ad2888cb15044e2f4a67ec06319f93c2e0098f0aa21f2e845f58f23176138e671c85dca21b0e1c2228354a21702b41995109919223d40888ca50495)))) (q (q (ReplayFast.packedGroup 6 0x4d2c39c92b125ba4b1a9a5d31125be21544fb89f9133e37249a581e5066a4b0a6fdd1671bf54d3697f9268a6971b8c5c28bc5161a3bb45e3534588824d149a05349a2ce4d2496983912696146c99b534b9af2174c6ea849b1f22020c3a180a5215d4d269698737266d35e66bc864ea68f4d0c43c534588821a8c30d9277802249dc890534390ee4b4a9a0c6a3002a004474153379f22192a43cd31510f221ea6fdd2691af34bfc2e9487997ea459c98a845f267a022422d841b0cfe1ae499b88791bb61cf439f8731015a04142fa80cd01de4d045ee8b7b17d62f5458b8af9171e12b41be86131af237ea9a0c81f267f2d6c5b88bcd161a2bbc98cd3191eed4cf60448dd50c954cee24c84eaa6732f743db8bd4a66f20c443c531590c24c52991c01524e700449395171a6464b1440f8b8516862f145e18ba722e22bba99ac82717954cce5ad881916c54cc61cf8332a62b2fd493481a925fe192c2b3849b26294cbe0ff82caa65b19440a893079d062a2a96ac01100394a761068c2897eb4a7496a437786ee2d2c1b08b7886ef2fd41bb52d5882a4c0c96a9297260e117c995c8731c414c1e20a930318324c1c51fc015002228fc25e5329870e284a96ac4150ca24a5c04292d51c421cdc6b09077109538867109327904a206c5e452ff814e4bfa992c5f50d714b5625d84bf003228fa20bc06b00da105a23fc6d708fe49a41e4884b25aa4b0c97dc83314ed4b5623f92d524d111fe23f916725f6004a991cb8f17ba2f545d88be315f245c45a6504597a22c4c5c58b4915ea41145d6517181ae45c2990c5e909d54c7e1828b70a63b110443d531b895a4c667608f9ca623299c9888bcaa62f207c5f552fb8dae021497d801b002e49a40a992ff00d64c5697a84b8a62711442298012a5f74a7497d531197ba1dbc5f1530f92624a5a986cb0d17862f145a184ad1da7359c769530b97362cf45b58b97173a2e6458387a721a13a8e751882ea613215442984830f5a4ada97dc01b097a105403592faa60f21843275305a3d62b8297dd2fb260706c40d4864ea5f7005c0a986509a93115c22a801288ff11fc6a492fb0a36021c00b8fff25fe174a980d2e5018a07e403752ff82ea054a97ecb2b164a2cd45978b2122ee4bba5fccbf9171a18045d752fb810e11fc00d8017097201ac0a98ffea5f30ccc9614d1197662f5c6888b90a5ef2fac5ee889317a94bd628d85d2a5e7209c5e352f1934637b2977cb2b164a2cb48058b20819704a4095817b01954bb65ae8b7316563dac57852eb90522cba974c44510fd4b9e204884aa5cb1014971c38706614b5e28d850b0be1352623f8089010e006c00b84bd082a01ac0a98d4908be4b5c970c873252d4b5e23f8089010e105400b801b097a01ac0a98d4908be4a2c23e884a9a931aa4327447f88fe006c96b873d0972159c60c81dd1a914b7696e8d65103e4b6a96fd2c717d5352632586a30cfe1b5c7ff83c91096352296ec9f710a93526398873d08361c1c419833125b221544fb8d65238a2e3c5d88bdd1a922f5296dcbc5174e2f0c6a48b84a5b347145f552d79ffe4b561e4884b25a749fc936c81724d94b3e1cd8ff2a58747149604f3b9e762f6a94acbc50f6e2f0a941d24517d1365e94a92c088ff4a0c94e86d31ffe0f244258149079a365c00b92c30d461b5c967851b0a3a1d0c25b85d308fe01ba968c20d11254b3e3a492b1238a4b361d091e8a5632e3c9588be2a5972e9c5e1900b17094b261d08330a58f207c5e652c5903e2f1a961d283253a3ffc1e48149079a006c00b864b0a76166425c806f23f2146c28e87430ba611fe0ee847ea5832f2c95fc82716654af65f5868b17614aee40f92b98d162e9a95bc68b1751120e5f2868b175911fe044808705960c7c23f8483087239c485e80c6a54f4a9c5d952b597ae2dcc5d48b0f179e2bc488292b39d8247aa958cbeb17622f745ea92afa2ee402a956cbad17ca2f445ec92a90f6e36e2955cbe517a2224c5ec4e819d022bca954cbd1099a2e2a953cb9117ca2f7c5eb8eeb15f54a7620a929ca54b2f144498bc2a54720a459552a1979a4a7e4138b34a53b19441e4884b252d4a6e3458baea5074a6c7ff83c9109605241e69287096e01bc94186d30e8e07d41658265215a471294dcd9725164a6642583f710f94a2e94a9282a407477c5d74d978d524a2c6cb843f002e3ffc1e683c90292192c29d81dd21921d0c9015297a52a46345e55295903e4a4e4108b96a5234a442fe860515d14a465c9860f15d54a3e5e3928d904a2e72945d28b0a76476c425528b8c9e4a261e4884aa50f1b4c3a252859bba4732941d26d17cd4a0693f91c7903a471a93fcbc924fb207c5f3527b880201ba93cc7ad0f4e3f1c4af5277902e3cfa93ac01524e74484938c81f128945968559164a4df069c05480fea4db20645e5526b83e20dcc125419983761b1c0cc8110a46f004c91b52699ffe375432852678f8a1f1c89a515183ee4542932c5730809498e34086030bb9498607985f8990f1ca41bf8305190d497e30e90b8a4bb187492c80c30ba615cc6fb8feb24b707ec19c50478382070c82352598186412a8aad15508f1321e3088c871a793ad609a8eb4a42b139490a5257982631e435786ad2269426e399909aa4ab1b4c3688998a4a706ac1eb8e5905760a6a928cb17152f) (q (ReplayFast.packedGroup 6 0x10745b844ff89fe1eb43d38bce89ff2f443db8bd882db12740b64447873a0cca0b6d39b02da15cc9c184471f6212f425c866d2372146414892f90dae13fc32383d521564b0a27fc76b05e64db42d184ff01054be622884531cca4be29c7d1f9271e17d29cdc16d0ae64e0c22384bd0972173c33691b90e6e4b0c23f81f90db14e6639e84b8a72f0bac17282ca9e63112c7985395a70238821b2cb4306ca2ca29c9c74109714e463458baaa71f1a8c89a502188c206c48104e658d521f4c732538d8d4a17c29c5cb470ee22d229afcb35165e2cac590935f16494e1e67391eaa70b2e8c9bfc82916694dae5bf8b9d17262e8c5cc935f899a37fa939cb9b24e62e8a977c2e504d549ce2568b98a46b060c0c28336a0df021c9bf4dfb87120cd26a5cb5701ae2b8a66dd2ef165d12fe1c08cda88c70e2c19a4447893a352c0b684470c864d9c0d88abb0dae19b425f857308c61ae422f8a8b0b461dac837935f2585118e33681b10d5249ca223c4bf1a9605b42b98fb1270a146c28e8519246a19bc2e7866d0966111c6fd938727024dac23144878dae4e32231c45b0dae118c1d4848721794e1e9b592d30e861cdc9c382f326da117c36b854507222434329913d06b14e1e732931d08be448491891c4a6d71b5c2244dfb8cda1cf49694463a71e118a224c1ad03524e32223c16d1a964e1491a84b30cda173c28c851d0a3612fc2b98fb11bf64e2c2248447270e1f4c9b5538b8cda4e2c9c087430e6e19b433786d710664e4403f8a1f228b45145b28b7b16660f6c80d5145904645129c8c1cd08b204b49c7d367010203f432380aa87c70f8c1f08b1ea71b02ac03f538b88ae11549c387d31a9249ca9c3ce6525f31b5c9395235882a48d42e14dfb82da15cc24e84bd0cda21b496944bf9a9605b42b98fb1097e06c432186a326ce005489a84bd18d212e225fc16d0ae63ec425f851b0be112fe2b984bf0b9217c26a5c16d1a96173c3368dfb270e06c49c1938b0d72022422f8463072211f497c538ba7064e1c0d8816d1bf6352c33685c90b9e15cc7d886a30bea44d49c6931d08b64e2c961538d82da15cc9c1873d21914e1e6fd816d1a9619b42e7857327064e1c39e92c310f64e2e1ce9389880a0cca9c3c16d270b15cc7c8923509714e0e0b68d4b270319b49695235803248d29bfc08908c537ee4308dfaa6fb00549b5c01122424c8e0099270a0372d945a68b7b17aa2f8c4f08b169bf705b46fd8019093648d26fdcd4b204205b48dc866d0b92173c33785730972147428585f120364b4c39e87430e6e21bc6fd53159ac2054a6fdc459039a0c7c6fd86d91ac207840f181dd01f60b2c6328412a46b218c3295021810e06a46ea8652a03705b46a5866d0cde022404284471baa194c0a98d610e6e1ccc43f4d4b82da2aee2b98aba90c705e40d4815288ff42ac19b416da64605b442583ff08020f246a5806e82db4df443191672646406c98a936102da11fc3839021096640b68168944a043459c9b0867f08363e449b587a30b4648d400a897920421b3c88a885b13ee35944b69079244d4df6430901aa62b218c991816d08fe0bcc175931526d605442a08f9107aa146c85585d3017601bc9bbc3ff2585406e8b3932302da11fc5578c370c9a02044a280830792212c40f912090c74c8c0b6847f082a4c0c865864b262a4dac43185a3002a12ec041901b26db1cf439b87e2a6d71dac1e68650a0430044810532382da4db48b393772646212c9bc847d10c2117a991d37702da4db48b39379264600640088fff0b464bfc97a936aa6474ddc23f816d26da459c991937d0a3612cc9a08a8aa6fb3e44328815326f701ac8645323a6ee11fc0b6916718364c8a9b5cf9126d612e29bcc64b0c9a3e4497f92f4a6ef11fc0b6936d22ce02249b3849d1f22020428d850b0ba64bfc052864d18d2218435c5375a38e4dce5e49371904e2cc29b7cb4306e22bba9b6c41526064d9c9b4864b0b462aec9b5c06d22f94da620a8a3f0ca14d9e1798e9d22f94d966b384aca6c730dc43c864aa6c300442cd90caa6bf10146c2400b870e002c198534b97122c445e78bab26962bca9aec82117454d6e2fc85f10c463f229a7d34f17453c9e7938b34a6b32d743d68b60a6af4bfc3275089967e42245845355880a0cda9a9c3bf16c54d4605e80bb08260b2c037534f972217fc5d9534d97be2e445f28bb317ae13343d28db8a69713347af53498fd20d629a3cbe917b62e345d78bd3095a13349a2cd671a8d3cce7998a0ca4a349445c7533d97be1dc45f252dd96da2da45b9900b16ed49d61ed83be9bf704941a7812c97eb2dd42568b72887f022422c416d88fe459c0b6926902a20f2442588790c962fd421d843f1bf612745454dfb8d4649d25facbf502da11fc934815110f2192c1e4884b22ce37ec96e8461262b127404052dd88a2306493a4dfb889e4b4c24e9079151521e66ea849b010505b65fa916708361c1c43c884b24d20f6497f817708fa3dfc0a9913d0bf6146c41880191f2212e43258df10cfe218422f845b01120bbc35c861d19320d641af816d10aa27dc4fe8ce1112a20bc5bc8f4515ed05b65b38bdf02da2fa243ccbf522ce11fc98a8879268e37ec231933d22ce37ec23180890d724b4c9a68dda9bf74d2433f91670836129438393451bf6146c2e692d30722) (ReplayFast.packedGroup 6 0x4ecc2cd867f1eaa278484591471cee500441389fd178e2c34a028b709eab3d5435c86d7035e42baa1cc25d0a164e74418884b1fd6159ca1c93c71efd50e6285939d04ba212c7f58567106612ec3a193c7281d50de9d4930ca86b48ec5e6541f8da6284a9ccd3e501f5142e12e92970a164e649614a8f81122a3a9ccc73d273221dc2b98f91082e50cc2e688370665142e12e92970a16507a14cc2990ed550ce9e385d28a174b0ca199297096e09743a1839d080a287c28585cf23720ce40fc902c8a174a5c28d85d30a165092a19c51910f550c65ea8bcb17c62c5c5bd8b4d285f1eb4868450ba52e146c2e980bd0a1614649d9942f0dae4f3aa17c6d7151550b69798b2ea85708bc1aa54299f224f1aa13d2a9175927865b38bd717ca2c645be89e1169d50969e392691baa507604392fe8a330974a1285190e6e3e4425c941d09755096433825c8a3309744378518a8470e749615421a28e2c72a0fcf91097250762b993c71062174a28cc16d04ba4a5c43685192585506e5e19415904e2caa28cc5191f2212e43a48573082e0e849e383328a33146c3a1851916ca2f2c5ea8be3162e2deca0a85cf28222d346f49419883a0d9c48d893b231d505699285d30dae02f44c645198e86257c28c85cf28225054a0bc81f17855056962881f28272c345b88fdd168550461c6940f866a0774509495f903e2d6a28cc7430a32142c28d93250ba6399436b80bd1c2a250c040807f137a257c00e8cbd1fba163a822cb8b175a2cbc3009044a81b2dcc20e8b44a8172d6ca04c82516a93b1e7638b810c162e4a474c8e91761501e19b833107460322a02c8951d7d45765fc8baf22ba309a9c6cb8d17d22fe45d793e91a0e31cc6864de9841a37a21f4d38d1c4a168427643e387c60fa458e54039d823702a00cf7711fe21429ffcb5f17ba2dd45888f9d15e54ff65a9842316d14fee42a93f7a7ee4e8a9fccf0b226a0d6a9fbc7b727d94fd62f993e18b3e13b268acd1527c22d7a9f9c0a900793c7e78f8b66a7df2d8c9f79346a7e32d943308b54a7df108c5bc53ed96ba108c5b953e5835e4f929f5c42916a14fa694d8be8a7cf069c2fc53e5834e193a9f1d3d510a14f866a98b60a7bf108c9eec68b16ad23fe47f8b76a7b70e2419853d98c9a19443548dd4a24716cc2669122a78b2ea46ab8af0855b1ff415687f4a77f2ba45838ed516d54da65b98997161d4c9e5848bad132e2db21f4c3e916a14c7e5ab8b3f16da10748445315967634345a252f997322e4c8c48b7e91d319845c941f391d207ca8e8cb77083a2d228e7d2f916793a8e98f8b0c84bb4b4c9ce8ea304ba021c4708dd50a82212c204887d25a64e7412e88e1082a3e4428d8f7f010e37542a0884b1fd61aac3268f5323a220744138bc892e31b5c70a425d84ba4b4c9ce8ea302da473c3a2851b0a3a142c4b8884b096e3fac9ba4e15814a00f24b8d39d097a1054035864b0ca24f1c89e867f278a1aa435293690faa4efc425886b07b207340928e1516c62ebc5a58b7915ee10744b84e15a64e385297cc41d16d5473e367825c95970ec4509425da5a64e749d58ea304ba1d1428d93b7097a105403593150ca10976969939d275619fc751816d04ba3884425932524d20f6428d812f10fa1d345659283250e4ccc8e78d14a50f2d0c51fc81916950976969939d27563a8c0b686a90d4a375432893c7147e212c7bf886b02ee146c316885d273612e43a69287044a01b46f8829d073e0bd412e8334947f12f425d8a3f00da1cec43587d9039e1b4c97c53d796b630545a153d5a7a61eb45a48c8d16c14f4e5ae8c8d16894f162e184bd082a01ac036865111c244f466780170bea2a4c35c876b01120a629e1c7d51d394ece9e185d28fc702143f153b1829a01fa9c9c1fb06614e0e40f8b4284bf0ccc12f8336a64b4e0c93493b50ba543a62ce8dd49d4705b49d992d3273a21a475193930e8201ac2b393a70ca24f1c470884b10ea19fc0978ccf01520f646f890e927621dac13b928326660f0673b8e091dfa0f02751d3b3278a1ccc285851b02da4b4c9ce88690e0e21d44258803264a12dc7bf8feb278e4f0c2a2867f0dae4f3c35c8a8b010a06bc05b823306ba291c9418cc113ee33847519372a7a32d442148b36a64b4e7425e841500d601b4325865111c2481466780a901124c929e7c5f5014a3a0a9e6c14d27814f2e2fa93c981ea1b5c01e53c78c964ed432853c58d9e1d2a790cf2106b94f0e3269379014e4f0636b807ea77f10549b4876b0ca20ba489e835ca77b0d5c1aa803d045244d29ddc42f16794ece969939d27564ecc28d93b7097a1054328806b199e1ccc6b053b99d823e329dbd2691efe4ed60d592fea7674b4c9ce93ab0cfe4e7c0b687071f2212e425d865100d6212c43a812f199e44f41ec8df1014e3dfc2fd93b127661cd46b053b3943e0d7c9418cc113ee27d467088e3105e2d8c7068b4aa7634ec43a583891bf6095c1ad53b18dee0d729d7c22f06b93d5635186a70bea294c89a8f551d054eb65b2842f169906860968a1f034204a29d5c64b270610529d4cb5b08462dc29d3cf91097215cc32553a596ca108c5bd53a396be108c5ba53a183e22cca9cfc86925a54e7633685c2a73700440a953838c964de40438dd4a6db1b640f1801303c21f4440882f4a5f30a7437b82f48c8f))) (q (q (ReplayFast.packedGroup 6 0x4ef2a5bc20b0f821baaa5ac29100dd52ce01c80370dd952c62a0857887d70bfc1f550eb857243aaa57d1c70e9649b4710881910ea19b494a8b0d16e220241bf816d109624c4a4a83d916b62bbc9dc8dc0813719b42eb884b015a026aa56c5d70c4e3d4aa55c0cd022152a607a84dd0081529e5e88d3b17b152961bf838115b9528e3db8b74a9432d743db8b5ea93f02f42eb549d97b23b443fa4c3fa4ea45240c980a1187d526ea3087f4982b2d8460a8b48a93326d44fc5497a3b237043458b6ca92b189c602549381ce00f2a48c5fb0c1a301452345118bf214442f94f4d913e3d32a47d48523723e3aa3ec0c528f93ea62d98fa8a91b2154428914f0f5a3e1aa45c3f3057a0f3aa44c9b10ead521e8dc8ffe9c4f389c5f45485a3721932a39c20d06913066a398c18a9072e3c2668bb0a90311342258012a723322466592b7095a4e42a3fc3d705ea053c009547da372175aa3dc64d0c96052429f806ea8f3054461b8fdf07a2194c8dc81850ad219f283fd1b90bae41fc2e84f3f80223cfaa3bcd430bf151d62e885d7018618b245ccfdf23710c2e4568909061507a60f48207117151ce2a18082a8e3150c00a514180da4502a37c3d107aa0bac14d546d97a6351c5ed546b873a284aa34d2b91799519e00a814f0ca52aee3368e2089772e448128be482db05b455d84baa86f50dc5e654659cee3c7aa31cb09175235c459f54618b662dfaa2fc483208951768559406a8b72c1c1068b3c84bb07ec19a416d82da127412e416d897615cc33691b90b9e05b441b92c2a8b31ddc5b8545790522c7aa2acbd716322f7c5be8b4f16ce4a746218de8a8a72c4c5e88b49041a4aaaa28c5732191513e9628be2a89b0fd41e9544b87464b0aa24c825178d511e6ee8b23288b2094594543f90661232a1ec81f250a2f0aa1dcb53160a2e1c59d8de916d1311e1ff8c46a7f70a3c1eb44bb893a12ea9f2c15325fe41dc0349062a74318a485c538f873a0cc29bbc6a30d4e00529b6c61b271d4d3e2d187e0a5bb4b745ba534d903e2e129a3ca1325854cb640f8b70902321443db88108c8f191c5ad51d9a7f621428d4c84b096a476285ec825173d42de42a88111aa6453a713cb4b08522de26e5cb7118fe2d0a5fecbfd06d60dbc581481196ea31fc5a34803965e20a45ce450ba69e4d3225dc25d0a16204425d9377287112ee40883d91c4e200c12e850b02da1c1c33f8f03219619444708149079646a443983ff10ce20c441988711ff24c1c36981e10fb60d5425d86a300260bd417b81cf0e864a846e584ff10a227e44fe8dc9112a42dc71a87fd0ede16cc5c250b7965e2d248a78b7706c211ca6e5cbdf1da22f6427f8dcb10a112ee1ff806f0e0e42dc25d874326d942de2528f7f096e423c97e90bd008642dc4139285974e2e145e6917725b542de5e88bd717522e1c7c385b30c02332c4a88504a0cf45dc4b6503390964b0a713c25d1c4e30dc9f2901d8dae40b2713ce271006097436b901d08020ffc03788671062159c996501d84ba1b5c833816d197e0972713c25d0a1605b4713884b203a30dc819501d82da0974713901d20cf432c816501d8c920f42408c84b2351200e0b6825d1006204436b850b203a32fe3248cbe9023200c28593e52501200ea1e9067287e50ec0e9825d0a1605b438393a10cfe3c0c32888e123524a1411c8741109621d41e588031022510c009857b0d464a0c8e38a8d15a22f6c5bc8bd3268e10ac2168429216e224aa21c21d05e94a168d4825d27423c0c328814920ce142c3a5928510954e8612e943b0a1605b49d0543d8a164b0c425825d02da142c833943b27423c0c3288149287a1d12a20c4ff10a150fea1f850b10d24b0aa1fc25d27b205240a7943b20ce142c0b6874527421aa40098293079e50f6961928587fe01bc25b9284a7434e84a1c543b84ba142c9b18f03203b432c80e54398c9619342b3814900dd50165a3842916e9419e3679066a7cb09748fe93b387fe212a833c25d24d2054436990669c6b354c3d38e34a7430a3c9bb83cea6db4db4950539d904e2cb29b6d30b104a4c3295ad2b517ad4d2e43392c2a56b2f447c392b4a2eb2e248ba8bd8a61f4e8458b51a98a164b0a8b8cbe30f4e2faa8a7d1a916913e1e5b98429168938ae4d88758932f2f645ba89971621170e14b83d68a1709740b685c30a1615cc2e791b9106f42ac715847e8a17170c12e89311f0e142c28d85cd106e3e4419a90cb03ba40b2285c25d0b8624c42e980bd2392170c2e980bd217209747c3893102da453c7c884b9274e460c8b8850b261e2a2a285c6a309da142c7e485f4a61f3e1c252825d0b8624c485c816d0ba6453c9d3867f1f2245c436b930f0e7e02f43839399197a4b7c0ee8e71261a3d549a5881f162e2f549688b4ca6972e24579861317122f3c56b934aa61b2d0c5b8842926194c3e3a483a103ee0d0443d51718cfe23842e980bd217224c41f486a90a1640b449886d726da45c28a7c0bd018a453a8e4c6d32059453e25b90ab00de4724816514787e24b3a845cb710eee2dd27c3c25d12624b4a2e1c5c3261e09727aacba916122db45d5914f167d14662d984cd1f0d142e65e838d27ca4ef225ecb4b16f210a49a3425d82da097428c850b273a212c418883310e221cc1ec94391be23ec425e84b91efe4c943a18737278e) (ReplayFast.packedGroup 6 0x2e8aa3bc86d0f91465e5e18abb903e2f5246ec64b232e194a3e4d5070f9254cc46e47c9a5a61f2446e802d0faa1f4c79f86d715764f3655793b10c994e56630893691bb00b446e8d7f90d64b4a46ec02d2a0e1f245b1870717c24f345bc92d32a9a2f245ed876f17a61e943a28ad1151a29149ca864d0c9604bc2958cf1136626e44d8891b1aca23744e187f50fee16aca3b9537175e2d2c6c684d1077e11ac6bf554d883621924d7c9af1381552e49283beaa932d745b08b5f0f4a551e5b08b011aaa2d42aa2cbd12a872ddc5a48de9162555065e78b75168e37a4588553f83862bcaa9ec66d2a291f26a8393cd0f9254cea93939526f238823e4d5070e8a4f34969802d0e0e388440c91c70cda4de4a6c8b5b15de21aca3b953314c647cc5b88ba7168620bc06b841d0f9154ee5d38bad216254e65d487a5175953e65cb94ad173151de326851128ee44f4a7c9534aa6f54cc6b0907702a654d6672884a887f021c21f5477a8ee3892a99c45710c954c604380190a86054c32954ad8f4a42c29e6d2d3279a3882167d4ad0ba10a16288953101e644d20c5c47308ea0b3c0c58284aa631b5401e8510aa5f30bc424952d83f64f6aa95cb7707b62cba9e6c66d0c9a4de455793ccaa53105c2a55527810e02143ef52e9a5d22192a92c4d11889548e5ad83e116e154860d181ad02554e261cc9388aa3f1f7c432551d862e12329bcd3792a29544ea898bd2aa37114ca3c807eaa3315a432955178c9a175c0d492feaa2b193497f85d6a4030fe490055139bd22d2aa88c013002a2512a84d509170922e632288b8aa1f00642a5550d8bae284c19a81f92371540e5b88ba71686540c577550b96f62d345d8950315f154265e18d0d174d4e6e5cc8b9312da2dfa4a0d39b002a2502a3bc6a5035a06a4a3b8652aa0f4e7c0165505961a2dc46f48b42aa07070c51b54778a2251daa7fc6d7010134de0a88d3700f551f6034947ca8db2ec45ab8f4716d94eae074803c805b00b4941409b988237243d886eb05a21fda016d2d301361d1c11c87450e0e3884336946d178e2f0c5e487ad238e53645778a6329fe21f45e28465080e212c3b68ce5275627dc4fa89f91aca33844d88dc9185220bc3ac87f706e20b3c0ea82a3060e00b410b53ab978a19b471484ad0cfe4eac95c546da5a63884336809b0e8e08e43a287070c6220644138bd317c22cc43d694ff17b61dbc43e8465080e212c672950313ee27d44fc8d6513623724a3690b118aa3c1c3fb87f50afa125416782a3060e24164828532aa072f6c3368e29095a19fc9f493ab8836192c7c18c5121664eaaa80d3c70bad53fe336887d080e212c60e879325e953f64fb891b156d2416482890ea9f7226425654f98c9a14440549076a9ef0a4403d54f585d2077c11b54f39ace275aa78c151010553be31385d0a9db10ac74954eb93623152a74c2c5058209aaa73c9b12161397625286e28b7b052472e85bca9cb212c99880bf1839538e1908520a9c33b8c87e8ed70d461a9c67e54dfa33a46e2a6bd4d901865254a6b91b8a9bb45948dc5265a4b2536493292cea9b705ec0be83328137026c94154d98c4e42e2a6bd19d02d9534e26086eca7df20244255201851e07e490050bd85d60f4264bc28b079d12f60778c96867f395c3e38e9c8243005c064409b8e0e026c3a092d3217a534c5e98b8d17b61edc710866d10ea2de4090867f1c52224c4fb89fb13fa23246b28dad112a51b44b68baf097a2d8c19f880902d90cfe101867f0ba2175c2fd85eb0c3a02b457b81c31eda1b2c59884f91932044c085833f169512f6336880902da212c49885d10bae100430e8d61018d04869698e2110ea19b485e94d301361d04383864d0c963e446a188090bae05d409093ef227a17e2090c66d0c9a175c053884b0ba2192c498814f07fe476c1e48f5328f614ec30e92490242260c79f84bd043a0d6aa69d0bd25a6026c3a0870729a619fc40c8bc3170a2f1471489f71aca338496d8bed0cda21d45b88611105e471c1c094d5a4be2bbaa69d0bd25a62aec40c929529a62d6c43a864d16e24ea40978dc1101227d442588e307b20efaa69c809298f24c48e350bda5a6531c5e490bd26e21e2c0b694bb101e52c285ec66d2179531e969878b02da2aec40794b1298d53461ff829107a9533e58e8f77163d52fe21c83f529694a6e1118f0aa2cb0fe49c94cab8106152a3a5c0470a0916f68b2806e813720242de8b1517a61d2c0b692d3297e2f6c3db809b16c632ac42889fd112a38843368875109617445bc83d90c4e2bdc1be8f8c995738843368f8327d1026e2de8bd3297e2f6c3db92d302da2c545e4874b1c4219b443a89311f062cc494d81f11f462144655809aa95f25a4a5754bfa5a605b42de8bc90e9652fc710866d29764dc2a66c15128f232dc1eb86a7052a0042a65c7bf09a61ba2a64cec11eed52be60785b5037a1b222ded4af0b7a1e2c96945bd8e9652bc71085bd25a619b4a63d4bb238d47f68dc91fca5eb46e4a3e80c525e9531685594b48b7b1e342a085bd096e19ac2bc54c3811e024423c4f4180223d02a60c57f0dd152fe3c585410b7a19c42bc54bd8b7a15e293dd4b523ee49eaa5dcfeb109552e64b385b4a96b0f441e7814929693e5e33f8b3915ca1a2c7cb8b6ca77b03340865231870e138426e923114a6)) (q (ReplayFast.packedGroup 6 0x2c6475e8afea4670ccc0c180c9003248cc07a8a5309da3194177808708bd1f264128b42846b1c6c586400b8f92002c11a866d1062174c32685d102ea05b460e9424aae7209c597555f904e2dc2aa8cb290ede2cb2aa4cb2915fa383c58f4235846a002c43387c8aa7703d485754b19d823db29cdcb7f172645dc9cd4235a88e08d4a53cb99292f20945e1497592ea21cc7639497170a2f3495c8dbf174d525e91d87ad1cee2d5c8338b529cef1eb4a4b8e0a92eb21c49474511aade4a1491d8e77294e54ea11ac511046a25d43e4800b10e61d0c76394b1170a2f349d49557174d52c600587c90e861c1c91d94b12a772d5c5aa8b5329f31a2c89254b190e61eb473b94a79b82525e4fb8d65104a4e6a7cbd4b1297539de3d68b6920ce2db2288c7c9001621c42888bc692eb557c3e445118f92002c438928c846b1f2400588710e9208d44ba928f10e639dc288861f11ba17c424f85990a9601ac338913d0c9925d611a87c900163e5c4ba94a69f2f1f241c6800b10e21d24aa8851111ba0774251828492eb21c4ab788730e921c1cab99549020225d4a1a88710e9218ac1c687071b8227dc4fa89f918ce35944d88dc90dd21bac260820318ca03347cb9497160e3c8c5845497819a1c1c1828d550ffa1db42d3816d0a42045c19988491fd615e429594f91e4654ea7cbcb9b1e462eaa4bac33b16fa2db45b58b751f2e525c2fe956713ee03344ba5549aa9255ce5ab8b6716b62c045af8b510d1655c6182876f1c695526ab495492ae22f349d48aef25663702ab8d571247539a63b78e68aae3108c6e089f913fa372444a8d5523d655b63b78af2aad32dc4a98c82516d5529e3e4800b10e608d443887490e0e2d845f28b9d16ee2f6427f8dc113ee319c6b294a71a8e080c2608c652a62187c2f85531819a3c8c5d642358f92002c438823510e64a3ca3b8e779cee2d9c5ad8b01166e50bc5a84e778e0e39dca989549960e20945865531aa5220945d1942f167954a65e692b9168608341b38d6a9cef2df45b68b39160623fc73b868b041a461aa74c8231655002e0059196a5e32cbc5908cdb25e22cb2844d4631886422254bcbe3060a2be454b901513cd30fe20e8c3ea9c700444a2400b80164b0aa1bc64d0c96350c9ad533f955e192c6a186d70bf248cc01e501b97c61eb45f549e9978e1eb45e647e3810e1f8a431c5770f41002e94b87c9267e218c3a183a12036002c41885d080174cfc94b800b10c61f243a183a1203627a412e947d0cd646e44188c0500a2407497d901d2726128ca748653046e02140a952fb80fe020c0408940a03b29dc0f094e8a0373e449d3816d0c9612d43d085cf233927a63e483a10daa097480e486380164a5c3e4933f0e0e1d2431288632a5250dc3cc816d28fa52542e885d5009e195433580bd10de27a41ec901b25f63f3280dd5310642026429049e9a622406c42189e913d6246c6e495492826550aa1bc6d7286e05b425b84b30f420b241638d85205950de36b8625292a17442ea804f0cd602f436a8fcca827207ca098b5a9f9b010404194e290c74a5c3e4933f00161c1cab48fcd073a218aa18d3d717993f3696f9437103e50c2431d2970f924cfc3a486252ad21e640b685d5017a17443359495009e51f4988800b0e0e21ec2028a77205a54c419085210982137424f865302e6218ca1f82f72ada55bc7e686e8aadf13fc3d28bdeaadb120ca295569a67e1d24ab4816d096e12cc3d082c9058e361480e5569a67e1f243a486250baa02f436b86d52059002e3e4838d252e4cfc00595292ad21e646b0816d28fa493436c81e103ba31947e7833508ae030c07d524daa62128c92688dd197955a636b94770daa1d0c9d388310baa02f470a803f18c9002e1c695690f3205b4005862523ea52542e885d5143e19ac43d9301215e55b407d923123f155b604284432ad708cc7e7400baad21e640b687070e9255ac00592b0aad755ac005d09f0cd646e443d81fb001555ae40f9284aad30e3436b94770daa1d0c9d3902d04bb527c05e825d23714b5600992d49da72cf4a308e02982b2f645898b491da63052448c8910dd1559e6328cbd0406106c9b28c28aacb03f405555639aca25b45c95551871a5542a94c7c92a52557e3a188312a6d54a63e4933f0e92187c28885f111ba138426e886f10660a1436b952925f50a1670a8a12846b1d243e4861f0be21374270851128ee1b5c46e8285046a38543b2876928d6116c17a81cf2a9f0afc1608336aa230044a88534583ca02b419a533fa32e1f2443692df268a1f2439f873d267e2d945c792972ab62ec42668b17258651dcaa78b4ca67f4d143e4886d0e7a1cfc02992972ab6557c40f92b925864cfca3b81a0aac3339c6f441a181860e8c31481a0aabf21dc3e4555d9ad20d22aadc61b2a6d55664138b1caaaf133463e5555899a1a2c747554f994e359c8b95537aa6e17caa3bc38d0dae504485786d51c294d168cb87c910ee20c4a3b873d0e0e4d145b28beb17ba2e3c99c8b7b1b8227dc6b28d4712da13042f88bb0a68b1f2443b94770e7a1c1c94b92c72a9e207c5c29345099a2e9aaa7d1f90982207c9a2cbc5268a553aaa9c4cd0c0236e2aa8cf2d21f1553e5e293a90959553600c80f8a7774eec5aa55378be2350c46e553397121edc5c85295a52a2f32a83cb9b0f6e) (ReplayFast.packedGroup 6 0x358c73155b392be2d92ac7c011002a563a0d2c62b009a1d0c74c86b9035e069471955ab802200540098978ab1f004c4e44d218ede3482abfc7a5173555f62b88320aaf73a4c365518f86ce463a98ec45526394c264269308a44303dc91051cb802e472a36fc6130dbd54ee00b953aa76f19b49db53418d4e4d02823c08f208d55be22a916c98f71cbc63d52538362494aa92c70d12d94a7638a929c890f1b54243525d873e49728ffc7e72a4942d603191fe87f70fec85a55578042563a787cfa71e1d4c9699285d08b7b16f403750b7909a42da0c8c09103214bc637292f0aa6f1804aab4fcd80523f328e5d1cb02b135be3058d6e9e57134c79542cf8cda0b3a04dc70901350c2e048830aa76f4edc99050478042411a63dc61718f5494e0429252a96f1c3ca5b483780da20daa12c5cf284916be38f85aea25f183c897514b8cae452a7fbc3b51fed3c6e1178f1aa9c30e2ca70433f80d20cfaa92c6e52add4bd603492f4a6c34d8461b51ff859247fa8dbc601236d51961da9464a9f31194abf53218cda17421bbc32306ed41f61c38cc4a073167c99045558aaa40e224dc49b20f9018e16480629223228c4508c0f1222220288dc3a522354cfe047809108f5442e872821f08aa487a82cc68d037a1b1a488c7b104221baa288c2150dd510563458e288237002c94b95950a2221cc08d9447082a54dc2fd8623106a4cfca1b8655109253e482c8b5516a22b8c5a9891116b5416694b95990a2221cc0059595288e046c20a9537267e50dc617884929f2195482c86230bf65194a9294370caa54dc41a86230bf655ec5b98b8717862bc4488c4ab0b66070c8858910aaf7002c3d695aaaa4b2e645b58ae928c21eb40e186cd1a023702a7cd595251d4cfea3b952f267d105630f85f3107223748528565082a14a2a72cb6916423db4573411ba94e565494b851110e6566482c957b2afa002ca2394f92a4a56cc08d947729ca3fac2a0864aab6721ccabe94f91cee1c4c4ba4e77970a44dc73b5525ab2a4a5c439959920b255ecabe9447105654949e254f996aa2d5c5a994f916b555f676395b717a155ee00594472af60e8cacd557ba52e511c82c959910e656544159291251e54949e28b5d16ae2d445718b370f5a1a2c7169180a78b4a44a3292af26124adc5a289f718ce4f12a92d2970a220e34a3b952f0c9a192cabc85411fd60cca957c7ad2522382c4fb891b2b5e56a43d68e0b13f636b44fb8c67255e2b94abd8b38a55f319c6b2891b0f5a1a2c7918eb10bba317c26995251a661f2282cd5992869144600590590a2245d6ad083a3288d144682c8101252e21ccaca9599001655f41cb88390bf618ac25d94a72b6e4abc9cd95a92b6e56cc27f8dc113ee35948ba900b170a1c2428855b796c22eb45bb8b8b0846555a957cb5716be4abc5a955b396da4b748bb8b688a17108c6e08efd24e912ee5d98bd7152a2b645ef8b7d17ca2e443d28713099a402c2d9850b11223594344868d138a12ec18282fd0f3555f6a53800b252e5654acc90592afa511aa2ad45517ad55ee06b8f22a0b34164a2395b30c9a192cabc957b071a504419a81f72b6b128c36c557baaf650daad9d44720b256cc1c6864d0c9655e425186d903ba0cd2ad9d2972b3221ccaca943509fe56cc70589f7123656bc4128b7116862bbc6998ba6ab674a445ab8b6115c62cdc5af868b1c5a4412ad8d3c5168956be5c98b6b15d234cc59e55a3a466212c0bb8410a46715ac3ce5059a52e21ccaca9599001630bca2392330746046cad090592815046e1d18849185e54bc41c8331066607e408d90aea0b30e8ca1a928f09fe382c4fb8d6520b2525cabec3a3251e55f4acdc62b107155f64ba87092af941665cc8b9727364c2c68781fb009a4162919d447252e2124617865510e65654acc800b2b3648ccad1940aab4f20945ad55a3a86a13fca328e0b13ee246c6b2928f2b46525cad5860b0c1e569c57755abab5656b64128b70ab57382c4fe889513f636b44fb8d65123656940e191eb0d9a16ccad38b0d170a187c64955a79a1e275c10184c10be220d430f8051287607ec13855a5904a2bbaad1c4ff17322e6c5cb930b0e121dbc649861f1da5566e42486730caa21cc41594352b56566c27f92912b46569cad255ab871a0ccc6b080c8ab4f569cad4c825174d569e70589fb1b5a27dc6b28c670d163c8c6138eb10d8e177462f85ab2a4a070c6ab8b38aa4b2bc45708aef0e12549437555a5a5222e4c5b58ae917361a2c6da9104ab472ddc57a84831b6a3702a54c61f0be652a42f855a18c4620e2acfc82517994e6e5cc8ba32a0e2e5c89b939a982b2f945e884ff182954a64128b712a522c32a2acbcd0e125152aced30b1745566e5aa8b5716a22d9c5719061166d56664339296ab2f3dac6738e62ab2b21c494b556191a204fa717ce2f17253d1e5be8afb1e3e2d3c58c95611e8d564eac9871b0e262c4aac9cb8b0e2a2c12ac8cc73194d558e3d687132ac542265d48bad16121c54844557faafe0da456f558f9af60c0c823558d9eda562e7608d06ab13149c2948fe70b42561e21f8864ab0b473c59e8b6b15d20da45c98b6b167a2ba4ac1cf472b03339c699c3691a6555fe1b0836315c955f63898b84aaf7187c7e485f2aaf3029c0ba80c8a4670e3441c861f246555de1d58838aaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x2e745d18b9b2a0e1dbc384912d167a4c2c21483ab24e656844fc87431b92526a896d6051e5a03bcada83970d4e44b2133c863034a099cb0296009a232f5c5be8be5169e2c645ef91ff1a2146665e88b0f0ede383a481cbcf21a22c42299c36106ce2bf2141c8271635099e43183b5034a18c41d595a10e0e1d0cada959f09fe56b413383fd14ee4cc49648e831d2e02fc0fd848f019a30bcaf791991262154433f876d2c16584c4fb89f513f2246c4d88dc9293a1d643e4842928921fdc3fa83030afa14cc4b1890305060d2a133c863034a0eacad087432b3e56b4ada82670036128474b85f1019a19fcb0589f712361f242149444ac2b30bc32288491c7f0a2c1ea4267ab3e56b438387db0db207740f196150cfe1a8c353960b00261b844fb85f512360334b0e8267185e19144248845272e3f7a133d5ad0ca238fc0a481cd025a099ca21841b0f925116b0c9444ac3b19fcb0589f7123614ac324961307ae585cb0d841b2c31586eaa88b2eac330d841a2561796862d1c3b78b48ac2b17c42f9960709da03b4424808908c20f3ab09c4ff2c1627d44fc9611936237243ab949cac1f1b2c6808e28ac1b2c6c59c912f15c1582ea2e8f8728ba38a4a0252d196e62c0c9688b74ac13372448e54cd8be217cc24f8cb79f92194a431c1a5288e1b5c36a85bd205a53340a88c4f196e1a9cb048011201a0a5403d90ab07f21504431876aac13112c226937cac0f17c46a1864a85cf0b9c13956059e5a03bc1cb8ed70d465204857560399fa0d62afdc03d007e0d62adac6231e5a03bc35186e10be933a66748852ab5343ac1e74e759cea43aa0d2d2e1034954265e689e91a8906960d294f7ab522e4aa34cbeb267257ea0d2d59503494e6e5bd8bdd169a2c5c3d295ba932f2dd4a9f89969a6f113c87241a5ab3206924becc3728f625f24bac3cb2b6a19420d2c1a5252d12ee8ff95ba834b0694a23882b12ea0ff496684bb29ee567225dc1a5288e20ac4ba83fd071a29da0d2d29729ee20ac4ba944707fa35840d28d370292501c87590b308363b1cb0094f7034a20ac4ba94471ac20ff469b8149280e43ac859841b1d8e07f416389310c8a19540a786d90942128c3ed838d215e112c06691350b4a169c25d4ec796d62e5c5ce8ba3173639a458344bb8bfa12ec41294688977178463389930d890696a7b86d9105625d4a2383fd07424b2419981fb185e51bca3d95790cfe2a3c0d281011cea3b1c25d90b309fe106c42c89f718ce5424412939aab3b5674b00c8252bff2f0c5e38bcd161a1c54986545d89fe216269bd46f07aa01b403490eb28b9313e0a88d37189e194aafec44d01e232f2afdcbd516f62f2c5f58b1721a22d32afcc1c315f553deacc882b12ea511c36a86d70b7a4a5a567d0eb03fa0b1403d45bd87fa16f4a7b91f7007e020403f803d159d313e2a090aa90c71e844318c4e8b7b30bc49887910b7957de355951aabd71e94af555f597c62e3c6cd8bdcabe7366c5b455f18cc236a2af7d0ab00de0524a3755ed899a45caaf5c715253a40964d18d54992b1c4c81246c38caa11cc23c83d90d8632544254d819e1644d46c0858eabd33e243664f4d995e3d3445855e7a00a413cae39112abcb3f7c14d4425884a0bf423c55e18b665782af1c68b2301578656d87fcabbf13443744fc19f820442aeec68d0d9553b61ba81c30d961fcc23d847907ca0f9c21694ecabb71fdc54f847a8fe30b4c3f88c0f031e1b2aaecc0db111106fe0df86c6aba727dc4e289932ba61b2aaebc1bd0d95575618187811a79574e42c84690ff9366e3d285b320161c4c6cd55d196220dcc4cb55cf9af61fd43d28b10ab9b0bf43fb4ff1807200d401b8ff0ab974484ae4c4532b8d5706a7195c72a224016ae081512009571e0a785c328cd538e228931308a60054a715467810a1aaca33951aab8b11442299112ab8718acabbc7432aed519e2a39466ab831b54a7f512786ae449c1ae55bf86ae0d741ca8232ab371cf4acd53238022005499155bda7062d32722c7151ae1377613a827105c608da4bac9751c41365e0e183691a66245c51b4975a5c2529c4ba940a9a231dbcadd4975823619fc6ee8e451b2e56645478def12ea34445928bb316da2eb47e78423040654a686e8ba69a23046cacc8a8f1bde3444a238fcf03c208ca9e2c895255f47ac56f4d119b2e566408d8a8f1bde4abc9e28fcf197a080c066867f0bfa17844bb8c67188227dca00882117d654a45c887131a2154a60d78a8f226a166c0d2952f0d6a19429e2ca8f1bde0e5433f8b35163e108ca6789f718ce3c8c066835b040643746d052af965e2ddc5f28cbd0846341c06689f718ce3c8a73bcb03253a2ce24bac9751c8a5664a944975823639146cb9599252e512495789750e2639dc5c852af834a4abcacf510f95de2d0c87fcd571ac634ca6cbc11b10da21c45478def1b2e4f1465e80cd10422ec45f593a521fe443a9e2c67f278a56f40d2882117d62dec5a68b171c1235a46f455bda8ca20845d88beb2a6e2e3a9e2d29110422ec45f58b7b169a365457c4e45823637745918e451c8e21c45cb8a8f1bde2e745b58ba3084619fc86e93c52ac7080c7e753c596d62e8c2118b9d0cfe43747bb89f72ac62dfc9e281a528b539167228867174156ee3848e0f134635c2adcc147030d25b6389896cab6f) (q (ReplayFast.packedGroup 6 0x2152868cb872a662c148688b3aa5471ddc5964da190223e1c42a4cb7815e044a2f6c5f10be6533427085ec88e311c45bf860f15cd11c6305861315d1099e2f885f31a8632da0d2cb4d10462c6a08dc80704e5032e13380cb08e2069408d8b671e3e2f5c5be8be5169e2c6457d93871bd1046e23880cb034a099c08d867f210e27dc4fe891b112a4b249518da0a6b71b2c3f98478a2eb149c292856d064136865b993ed161e47ac57841a5a86a36840d2862308e2032c133811b0cfe421c4fb891b288e0e8c41c9175259355145b05175a10e27f444a89f7123645d4951c7ad21f24a8c4129504a5474eec5cb945b21b945d65b993ed161e2d145ae8367060a3af423c80cd036a17d428a812aa1f32d445808b5b21a22cda6d0c471034a1d248ba480387465682238c0cb04ce046c33f81a508e2187c3a18cd51dde200c9c2908713ee27f4464891b1aca22546d090f906be20e287cd0f92546275c26085f5019a583490bc3451d7a4faa87cd3bb16d62ba45918f6b16a9421e9ea8e0927a22162777c7431da70eacad0447188e24a5a6f1ccef16e911c613384710236032c33f94351bc62dac5ce8ae9167a51845bf8b55038632343098e609bc7378c5b993d317a22e1c57881c313f6182c2d992429bc751243d695a50c1e20945b88b8527ae070c2d98e6088e3099c08d80cb0cfe069431183ab2b421c1c6f194352c16344427f89f7294e359496484c10bea03342388b97173a2e6c5aa876f1da511c6ad6944909fe582c4fb89fb1b5a27e46e4891b2b4e3af44128b850c1616cc2388c949bc720ec11c86d7286a55a43838de317322f0c9e98bd1170e27dc4fc89fb0c1612ac2d989551b9236b436585051dee57548234de39bc64eec5cb8b9d13e213042fa86d501d227226f1d4490e9e1c1c3d695a71c1227e44fd8dc91b5a20947d38a3516862e1430585b31dee424c70182ad1dde1e1a065d297034a421c6f180cb288e0e3487c953b2822077490b5349885a3a4a065c61f01de0e5cad080cb0a2a17d26f1d0871bc60694133811b0d4e1a8c33f935b0c4617ac9a4914da29a31929add08700a6378c133811b0cfe06940659349071a1d2441c534990c64d245eb8ba316fa2f9458c8afb17222cd48ff80450386183c057904d139a233c1b98112a6934d24a2b8b6aa693200c9a48b9917362ba4a308b7f0386184cb07534989fe218ca2089f913fa372444a929b29ca20a48268afca5372d4c8268b008197538407783972a76032a843c1a504ce046c35386a3210e17aca238c99229b33f465e512d9e16487a843c39504ce378c0d2811b0d4e19fc9b28839044650d438384ff294e51044fb8d650dd213042fa80f501de511ca97934903ee1b649f284a30ca13a5e1ca8e169bc7378ca3b94469bc70694133811b0d4e1a8c1ca8de30bd64a6c1ac4de3872a0694133811b26ca088ca2386d719321b5407a95fa90c7564c5e88b0f0e5a2e1a133c267252d17b67e482e18ca64534326426790c6358413394350bda56740d2861f294e188c2fd82e10cfe582c4fd8dad1bc517b643181a51ac2099c30f9435294e188c2fd87db0bda334c8438e972b5a19fc35185eb12ea526c449820306ba520422593770db13a5e0d284ff294e209474b50879d8e387420d83fd282255e41e84e9799a62dc45e38b0d15de2e1402281c306fa16cc8268891138a130446494ab0bf1378e4ba953119de20945ce8ae928c2070cb074cefaa7e3b44365497596e22f1c5e28aef170a070c2d9960e85c3069430f86230bf63584a1b86550ce219cc617897523b6032426082e092eb344427f83d32a62378c89b86e919de25d421492729a231f2459e4975aa7e3b4436643d389fe2f0c5b88bc716862e14214871322590b86311861f00a24d6c2fc80f9010a06b41e993fb106e0b840458237210d17b61ca930b0bda25d435186a70bd63c2c6a745ed8c3e17b437084a11a9e087c0414975872a4c2c311861f00a217e407b913512ea128c041821f1062487a4bac64b0b4a19c42df426790c6069413389751d2e19fc35380f90bea13049ca95ff1a22511627f960b13ee27e46b28dc922662dcc8cc8bcea72b50d427f960b13ee27ec4fe8d651b5a22549648c93272a2e645cb89d717394e5627f8825178628d453e8b71178e2ca457786e90c1e53b2964c7070dd2529a74bc5f3299a3f2407c86530c9a021c8a6497584ce218c3ed81a52592511433f936508963a5c2f79435272a25d41c68e1c92eb06949b2867f009e25d49ca883328293a5e74b81e106b95056292849d223d4e56225883906aa1c1c10182e921660f3c1ec92a5272a2dcc4498b74a72b4e544499414a72b13fc5e78b2d2a7e1bac9ca95d092eb13fc0d2936508961a8c33f87492b5a1b8441c85f52c2a0d44a3f949b10a227d44d8915310960ffc0e782f503c625d28a9c76d108e454aa4dcbd917122bcc36f8b10a8ff334c5e38bc5170a2c346a98d9d209951162f884a11d0607840f1944509c25204a3f83cf0582073aa22c5f30e92581c41c8849069e0f3a964c1a510c60e5441c870726164d942f884c109423a0c872841b25922e645d1927317354b26964959ea6cb1a8c353801326814c2e2259130a59313fc2f884c109423a0c872841b104a44b2939d3651a8d44b65e18bc51bfa351a133c863034a099c5cc8b6b172e) (ReplayFast.packedGroup 6 0x334260835f08b22d945ea8be316f62d3457c8bcb083a070c3848345123a246c620893b0dda47ac527847904062c5c59982f70a25116699690372c6e504ca0b443fac8621b4433886f087e2d945f18b7b169a2be45d8841d03860da43028d3301ae565c48f891b119a24ec5e58111231e010c58b8459223910fe80e8867087e40deb1f92c2887f1894b21800b10da219c437804f206e56242b2864b0cd60c8421f904ea03b21bc996886d00a2590c433886f2c724074961911d90ca002c1d09117010a549c90f86d7046d445e432800b05ce413c2ce8d6122850b9e896911705cd4076961845980160e8422c80850352487ca42901d046d116621f845919fa4472b21c8672c8e590a146c28d061e0bd2b23cc052585537e05b85d4a5e34bc4602c6292172030c1d194df0c520e8c602816d10714e2e5a4938b1b362d1ab21c6a50cfe219c43796432c8b4cb45bd5643ac862d945a68af91762181487f564392be51249c191391276246c69991e2ac832ddc5ba877129d158fe3128cd4ac7b2bd45a48bad16c258eeac09138a06f58a4b1c8b7316ee2b945ba8b6d16062ce406b836d1cee083481b5629a62258a45ea5639ac6e504c5788b0f17522d745a2958121ed58de57a8b4916c24b246739138ac6b368c365559796ca2dec5a68af91666565c5d856338c02365ab18c8272b8158be7c890c50ed558b67a081a128fe2a6ab15c3a122c958a65f1939b1795589e431962723c553a65bb94e916e9589eb148d2315ea589c5ec562997162cec5c295bb1609589e6cd8b492c4351fc58949a393464132af9c81f15de2d0c5ad8d97174d548e421881f2a4556b6862816ca7b34f642eb54e996e657cc5b652f1a9d2208c978558f8f3205b265ac6a9196951fe266820d06da035c81b9172a77f004c36c537f96ca4d3e4118b1ca5d72d4c5b0872d160137ae6f58a128fc3010401f80810e0a1b3c3f0518b86862d228a0d49b16e941b65bd8b17171e1b7c57c4ec787462802289c3a10a2539b636880809bcb536c0e64cd7ab6a563a617c45122d12a5eacc807a8dfb4efc5ce467d96f62c5c54b8b8e891315bc190407b819619f436986cf00f6053c0d89624823b139430f94150bea20e408e804e80f7565437e80cb0da601ec39c906d159e39c4a23407b8dfa032c36786d30da219f403d86a3269e01042f4922902a2122441c407b8dfa032c36786d30da219f45478a8b02a24d84af2887308fa450403d46fd8dfa30bc065918b20d930be06586fd20da054436786d30cfa583454790bd01961cdc83686f50e721b3c33e867f252e0ff4617841b1d8e20c42fa80cd01d24dfc7638e6d19ae4bac7894cd79cda3b1cad6828310b227dc6f28c8f92365862617c0cb0e6e41b4647827702a23f7c37a87390d9e19f433f8c2f219614ac41885f501d24e147368cd71e2657bc975d2eb2935335e70e95ad0506526c2148cd710a539b65b8960128fd30be6178e6cac1b1184af255718da61b447e3919b003a25fc4a2957113791bf606586d30da219f4b0686fd0b3e01048de86b902a217bc2f490bd015620e41969446ac1b032c36786d30da219f49a780890b46020c382815126c257942308227159e21ec4249620a69f4d3c67e960d0e094d3e9a791bd0e0a02041748c8ea69f4d3c1768c8f0101589604295e5abca0f5a03dc29b00f557beaf78b9caba32facae88b4cac472e2c3d38b88ac033c545e655d196f610a4a9d4dab82a236ac61b4e6b80d639aaae3d5c716e119f606595d101121b4436986cf0106054461b86530ad258048a0867d0536061403d5601aba2032c36986d10106054432985990b3a30dc2b48089010e580461791db00f60ae443984612c42462e39c86f72316511ab10c705069a0cc4a23561f8ede2c4ab0ec3a9140158563d39498aa330a3c1ea4dabaa3236aab09cb7d1db22c62b06c2f30fc158163d3876f29331d5ca4c8852a3931b448e456038da21b4c9f256018196574436886d301060544a3c8c371fbe30baae8d5d1252d57be3d38b9aabdb10a467452eba6fe1e9c97555e3986e192c9b180410052159429155c7974e2f345a1868b2b8d144e41c851304e557561ca8e10aba3032c367906d1b5619c461b506d8da61b4483655c798ea578aadac8252a2144663a183ab2231515e985913528ad4c2e1ca930aa4cf499c72b876aab4f55e41ea559da8922be2aa2c7151aa954ee5f58bcb17c62dec58b8e6917b954ce29f8578aa5f2f545f58be3169a425458b901b123a1c541068c410dd5332610687ad19d108d666482351709541e5d38b8517862d0caf68b0ca73b4e745e24235846a2f0aa2cce8b280a10a4a2c50c3a1865442a66c2c7040152ae61b8293051651ec040545b903e2d92a2bc3951a9e33f41ab5449903e2bbaa1bc4ff10a53c4630f93d71d2e440c02788331e214fee0438c3d08a6571ca9340cbab32032a3d0c06b00d21e8297bcbd5162e2d3410692f68913122485e4a3d947a2a1456488aea7d728d453e8ac1115d4f96020803d0bf1032e94b887301954f5e07783972c063b5a9eac31527a7088c13953bb97d64e1c9cacd6919813d1e7a38b66a70f2d945bd8b171bd22d32065d59501954dde39f8ed2a34f1b5c0208151189e1a9c8d3801101560cb485ed0bd07a942565ea8b3316f62c5c84a8b4ca1a343445c253659b6a))) (q (q (ReplayFast.packedGroup 6 0x32148e487a3227627b432a85d7015a463a89dcb7b169a2ec45c78bcb16ca2be42d9871f1a6658243fa49edaa4627ac4f689ef1b9236b444a913b16e22da438f8d3ea27744ec2d987f50d9a1c7c8cdc1c315dd44ee59d8ae722722d4a209c86d12f210fc110825d10de104c99085d114ae175498886550cd602b4b22913b169a2ec45c78b652c662be289dc86f2a4627bc44a817f10de0974411913b143e466a8e4c86503521b44170519b8da61b4497d4413887e088412e886f0bf6104c2eb80ad10ce463c5bd8b4d17622d946cb8af8a31f57cc9964413844205fc436897912820214437843f0cda172c2095145969a2ec458b8b6515f244c620e8fe7ab0247aa209d50d0f320c7c3698412928321bc0bf825d1e825454337866b12813d063eb9586928325043ec916905de20c438286d109d532165f1963d16ed25e6437817f087e25e2110c86d087e0884437817f12f3014435486ab07d21b4c9a58a1f0da2020435586a90cfe313ca888a9b22263d047f395aa87d31ce450d886d10ba44b411287050da240e2110c86d04ba10fc02883e9044217ec0bf86d310de334c9a58a1f0da23f1c8cd92552a1a00744bc89cf12c226f44a2830506ce02b42d9804501ae1dbc3ff8c85021d44863688082844305fc617886f0e72219c436921f0442445c00c81512a3603f461b85cb0155445e368803e87d305fc50d932107d241d650f91c8887f18a460283e9a6424b0a12ec17f0d9e09741f48f91087e3606864866b106a50ca4bec6d1274d10fe7c8817f0da60cec36890c9274e19ac35486ab219602046c043e9871a0e541cb83e9106a05fc36981ff264217442ea924b0cd63d4c052843f0d521aac0088455275d10fe00c886f05c20224436829f063e1e649a843e9871a0e5c22788352642174492588b928f109760bf825d07d210fc7c8942512fa1724934864b0d6a21841ab497d9f3e20e47bf958e887f05fc12e83e900a210fc4be86a90d562184a1593f89fcf1b7c00e497d82fe1b4c43791ed1062219c436879914120c7c209947d143e4934afd441388263f9ca47443f82fe20e42ea897d087e1aa43558a87229a492a7f3c29f265d39963fb9549196b209c7514a09844e487a4bec17f1072295c2ea843f2496493436995fa887f029437b835887d3113c369835724221ad4af2425d980a4d2a0bfc86702fe09743528c5907d2458ca548d4924423f3c96143e984ba1a948fc861b02fe556c22784a107d109760bf886704ba47d4827843e92cb070c571467d9fce45d221fc17f10ce399421f44598d6a0d7221fc86d10ce1e6412e8625107205b4b238d6104ba189421f924a84bb32d4433845912fa2d945d88b8f0c022f54266817f10da21bc504867d072a259412e467d97c62f545c7871316f651dc33e83db166511664338459196b32d4433817f1ccb0e349614cb5996a05fc4338e6512ca413ea3b92c29ccb21b40bf8867196a413c504912110721b5c88b825d28ee523c03685bf0daa13bc7329075215e23740788765226a3dee22a886484bb21b40bf8867209e448441c91170dae3dec12e86d52bf5445e9d385c9155d3dee437817f10da219c8278a0922420144885948f00da16fc36a84ef1cca44c488b8f7b00fd44c622b8455225944863a4896500152826433817f209e21b4314839710721d2400586a90d56218442e8a0927f250cc111828d2371413e19d844f200a1b5c82791449fa30dcc56e4cefa4d2527a65ac86d25e2219c21f92c292cb1aa4355886122624fe221fc17f071a358421f81e1007e128c4b28223093a51f4627924d29ba192a627c6a90d5600524b2c23305e224348578a8710c910fe1c68c651fa20d520bfc86d10ce21bc21f817f12fa2594352861b23f2130462785ed2aee58a2627cbe317aa2f743d28b8f0e2616cc6c68d65138a4c443fa496590ce10fc0bf897d10da21bc4b290372c5125f680286d712fa2a8c890496590ce05fc22cc86d17aa2ec498895f482ff10fc436886702fe1a9430d8c5927f611644b296470bd925960bf86a510ce186cb23826688b3401436b8aa3226905fe437932d08b210fc436886712ca1b5c627817f154658c2627c867087e21b422c89650dae1b54627881f2b81259696193112c7e513ca0b9383103e2f14af58b0c88b310fc436886710de1164b2086d72bce21844b295c495471aa44b2c5450ca61b54a78445990ce591c22c417f8daa25920bdc1cd02f605fa4bec08728cd116621f886d10ce21bc028845912fa401436b823719de4b0a4b2d0052bee2594551815119694516a338d8099df58ac1d091b9243e20c4ad685d092fb505c43392c310da451422c843f258a4d34433886d2622478c6cd8af30c261c4cb1591b910da13346cd8d230f4633bc33f897d290a21941e492cc99df33bc6d18e8ea28b2cec9c58b3ea2872c844138b84a23b2b7c80ec82715dd116643392c300a210fc4338459200a1b5c36a95f7189e407488a4c4f8d52313c041501d9b02489cb1695aa88b321b422c886314de219c988901d15e22c3c5d48b87168a070c3038305008a035c69e8c85022140769888459203a1e94b13501d95e62d1c5d58b8928fe2c4222ccbd115ea2d245d69621171510fe436886710de590c005843f0c52301441c83ab228910feb21800b10da219c437843f0c3631648fc955b1072) (ReplayFast.packedGroup 6 0x2b5c27e84a510fe40fc99086d50c5a02dca7f4c4f829a1a945fc867f00f238046a18655102e313a700c66d1a8705343528bf900f219fc8e39475094a2fcc4488819178e2e148918ba6912320645e1488b90ba2184336927b197e1e443b586510796212a3e8c1fb04dd1f3e3e88bce887f133470042318f9e053493f87cf046201e40a6866d10d21934435864b16f2350c21f96070bf218747e481a71c4a1e6e336864b0c9a05246d5920b089e42cc8748f53207d10fe5c68bd317c21c4c5ed87a50b6619b45688a8d17f22ebc21f84cd20161dd43b98891135635944ac8dad138a13f464a904d094a0bf48239475207e1b2c4978f530d1a04043cd4319863207ec13a47d197562e24a928bc48f9f05349c0823100f2192c3268d430fa2222cb0385f90c3a02a40d38fc90f9e482c7c89514911708c43258f91029a1f4443490768e2f1c2c38b8b848fa31f4403c82310c96350c326814d1116581c2fc861d034e44d47e4859d25d2482c712cf912a79222e0a682310c9601e47c8888a9b570f2c628884a8fa31f44435926c8fa301e4118864b1a8619346d587d12142581c2fc861d1c4a11547e450a19b56053443490a09b5705346d5887ea14308c432580891baa41dea3a92809b570224118864b1baa0214a8a8451295642cc8e34d61837a2b6a37cc0c3067108c611886f89ab70c6413a82c71029333e009829326260f3a627cbd517622e3c2668d5a8df305349c086f90d5601e40a68dab24d24b4c60ccd6120ee54d466746f9829a4e040a692d3029a01e437c8c4f1b56127436c82930d4a42cc8e38c189b5701e40a686a51117222c60c4c4f8d561aa462793be98332f6c5f08bc90ede10fa445d475238d1be6354845129c620646ec443f971a2ebc5ed8be11b362f4a03cc6cf046201e4158c66d04b901e603c86a50562192c7c895152142580a158c07905621a9421f87d71b56580a21fc6a5185e053461e8d99237a19b460c42b1829a4e0403c86a50c9619347c8843f05621be49f3937885631a94158443f8d4a1934325814d185e30dc0a7947127ca10fc00987d71b3101e6367814d270201e20bfc729170901e60bf8079029a192c7c8947511164b4a7a0c71f1791262636886d300fd222e3258f910c9a21a4435953d2b46021c03686d10a9513ae5f18bdd21622f2a158d51710c9075e4e9961113b101e6118814d270205347a092d3029a05fc9db862d10761aa436884eb00f21b4c33f85c50c621f64040886b0e0a027405b8203044a08bc81f93d900a6334c93784a50972420c0a3855110963fe41ec812306be4ccc0eb8b8d17b62f845e48b1516962de42d9876f1af62a7c80741d7a666334c5fc882f13b227444ed89dd1842281c6d688952406075c8e8918a83af32bc7de8dc91d663f9c6c585b3111613147b38669130e2624861888100c209e415881d6a1871ffc40c8ea29fcf2da459d900f160901e60a6938100f1356e5f18bb1171e362c6ad899280f301e47a0c14d1bb21aa4355817a80f31b4c0bf814d0da256b4992808100f2175a0bfc6cf02fd39b605e83e892fb544440c8f3e82ff05fc118c86904b905fe0a686d1270205340bf82310c96193461b92d3087f1b4c3798cab10ca15ac944417f846256b40a686ab0d5205fc0a68451087e51d49ba443fa37219ac33686450516513443f4231846225f421f8230983330dc60c4231846230bc0a6825d0cda193461b9475029e430c60cc6d3183108c60a6939f046127b65ed8bc90eee2f9a46ec7230e4a2c12118c23110d609760a692d284630974118932084bb053443f4231829a18b443f866d0d521aac36985d7016e217473691bc8443300c5bc417f9bb205ee40c9510829b05fc110814d0d4a304a0a6c17f0d9e08c40bf822114061cdc43789ed029a1f5c7a091c1069a21920a6c9ed044205fc312873710ce21b49888231140621bc12e84b3284a0b8446e85d3025e195489d814d002205ec3ec91ed22d2106c67e87050a1a049464292c32c7e59147f3952312be278c1f0954a9fcf2d345d88b1716ca3f9c57c513b8c4a1cdc3698d8093db08840bf873710ce21b41188a030d521aac42e91bd04ba12cc4f6902d8da602024f6c6250e6e280c12e94250ba619144f68fcd99424b0a4f6c0ab1cfe3b1c961425d8c4a174433583210a5242949614231844218940bf873710da280c369825d13da30bc7e680870fae138c8e0920b0da208c4af180832aee09640a880fd0a4a173c0554fcd9b5636066c084b3005201048ba4d818ba219ac7e6832109be147a4f6c25d02fe1b4c11086250e6e1aa4355886110ba46f47368151117249a42e8422182fe08843528c5923f213a427389ed0d9e237646e854b05c201ac89e49ed82fe1a948fc84e709d2186c369825d1b563a0a110c17f0d9e088212ec6cf02fd0886110825d13da3e446c049ed84ba05fc4be822104ba20cc0bf843f8da63e44354933b087e432c42e86d1007e1c1221fc66b2191104e112870484bb104c9909647082617544379321044209740bf843f12f30e849614941838211d221fc6d3075a02f4368902c882720d411043e988fe0fe415c83d4844308840bf886d10de3e4420986290b921734470864b0d5201441f486d310ce4d1a209c83910ce563a110c22102fe21b412e886f087e25e47a08413143617ec4a088672622)) (q (ReplayFast.packedGroup 6 0x354c4fb8c672246139430c8f830da63dfc25993cea2472fbc5d391c71aae430a1b2cb4306e20d94861d4d915dd4196943867f20ee4274832866d21860dc48e3881929a9430e832866d007e471c40c925f2c02298c850506597fe19b401f90c306e220648e3960115de101c8a394d910962d6c5c2876d20c9290e2fd8a472172290a861c03f103258045f790a1981a214284ec03f250541fe0218504a0ef00fc43e502d86d22bda813c819178d406600a92d49ef71f547bd5017abbe3b82805cb0307062b9216ccba116aa2cf45ce8b0707c243dc16c8842a00b48d4a034fb791c649d2381c70320b5268e4d18d7085c3053c17040ed81da409a7b2d40d25d93d063748b989e7f1ec42884e9582ce455273cc2b9053538ae18187750fed38063b787ab04fe35544d78c549bb3036c0514d998eea0c043fb4d7f8c8e2d0a6b0c1c315cd34a682385048a97313c5f0854b178d313e53d8fb71629311e0bf8be1178e1c8c5c5417f82fe3d045c6417f8e3a05fa617c68d202d2fee1b58bfa98373d94af0495da9862b6c45183dd08e524d61ee88a28e2f1c5c5c387231785222e5aa958517411d9674a8b708d570a0c5a14507aabe2c7a01fc03f2b32141a354c38d24211a962d984c91a7a358436546498e76104a321d4611739141e01f8e20893f089c8e042c9893e194a0bdc29b1fa505362838814807f05349cf803e82a70ba41e7409788aa08a417a407988aa08a41ae403f807e01e40a68153096e25740bd876525a6005c33693cd012d05ee4ae807902a612dc01f814d0d4a1aa43558765002e02f400887d5012e05ec321909d1cfe02ac324814700de3a7416482c71b09190e8dc8643051a3a7204bc0bd00f219b443594bb1fd6427404b95b918391d964ae807902a612dc259803f029a4b4c33694bb0dae24d2392d5051785152e3928b1289db2f1c5778b0d1d46279c5b842b195c634a45a8428d80c646b20a9c2b102a509763748bd482a7097401f8c1b155e192c3268541051a51f4a4f806f02a613b49e0951489db00fc0a6814f1c0249da0a9c085200a054a146c25d0a9601e212ec25d0d561aa4352803f00f205343369321207e17ec313888b278e1504367828d28fa3074a5d428d988e1594056886b0a460a348e38b6316f22d2c5d78d9715ed0a3643587650ebe212c0c0908f082221840088223051900fe0a68079007e13b44ae84b725a650943368d7e807f053401f92d297ef2f745f18cf117a900fe4ae84ed007e19b4326953d0f3619b4a4f89892a79127e2cc849f05c11e6ea9381a910c9152ea778e2489db257401f814d09da152c9698079096e42ac0a6866d10d624c432594d928722de415e82c72152375457b879b04620f3c1af9163169602b420d8baf148e231c66688c48a970534276895d007e4b4c0a68079292a2bdc336886b07fa24c47c1903f0f36192c5bc9233057a2ebca4880ad16960da446383cf118a106c66644ed92ba00fc03c84ed096612dc5fb854b2372173c1f4847f02a207e480c454b80f212dc259814d0c96152c2ce8d9897ef257403c84ed096e42ac259803f029a19b443589310c9653649b19439058e152c3cd823117ee458c36980ad148e2fcc167498388a2325a276d26d029a00fc4ae898317e601e4a4a866d10d63e0c81f879b23e652442764983829a30bc36986d113063664afb87d726f9260e33689310c96527c2b58caa92bb05349ba48c783860da451b403f829a00fc5e48c4f118e3c0c03c84b70966260c0a6803f12ba50949698d7fa976320e118879c918f053401f8bc9118e313e336927c983306ec74948c7930601e4a4a803f029a2bdc3529491293e175c05691af118e4f1c2b28c470a464b4c0a68b630d4a2ebc6ec886b10c22de490d8d971695231e0a68bdb17c22f4c3d285d7015a1a9403c9495293e2a1c57b8bc90ede49f40a68dd908a21a945d790b310d609dc1748b7906ba070c5a58369146e38ac4634983829a00fc9b9495d97921aac35490cb1306333c8ed927c8aab124c4ae855482f7115490d932910fd00fe15886ab0d5205ec03c814d238e00fca4f80bd096e49a40a3806f25a608c6a5d8feb235900fe12e82310d5601e401f84b324d202043698c18807f053403c91c719062184a6c823110d61a9454385d7278e313c1ae8229094600fa641caa317e5313ea6c91f3015a291c1674c47893e39e2291c747009e148a118c6ab0d5208c40bd4aa38da240b2118c14d25a608c4a6342938e7609b2118c4510d4a01e40a6879919ca08c4a6c886b2166331c52386b505160a4c174815100de0d7404091f30da246ac5f984ed815a0b3e41789db119a2064a81423188a21aac354807904620b3c2a591db2196333c04042cf896e15ac167865084630064259907f059e311a03cc14d270201e40a68c8317922a8c0438c4f04622abc27693a728ea4dc2551c14d19062f245518c4f046235fc93e4aa39906313c118814d23fa40145518e012b923cfa7c7cb5316b654945ab4c83989e08c440b8f8f0dae320c9364f8f989e08c48fe900515463804ae54c838cda4f346bf4aa38dae2a8a276caaf0c9a13b40d38c829c4b3e3c3264e018cda1e4c9d94d7f8cda54f455793a6989f05346bf8c4e9a871294a3a4c4f829a4e7c0a686a517f201e433f8231189e2e346ec8bd3175e2f8426687130b66) (ReplayFast.packedGroup 6 0x3e42e980190cea12e2725c5d52496029400c8c5927c217d216ac0d70c0a414a12cc2d518f2304c05280f31efe1adc74c85a304b248526ecc62929bd36ae3bf90d2887f319c21f4d81a1fe2d3a6b7cb7d07b63dacb0995c315f533f61f2837508f60c0c5f288711fc1245e2e286291fca33620dfc65d037d1ace2d9857f0d7e319c32e865918aa33c40ea82a3092a18dc45188a51d26252c44484d51e7a37622c9cb970cae2ed228ace4b177e195c5d044e38a2a014a26fce630c0a245c46344b1872e3fd4061862921ea20e412b826106aa37cc26f812c826f513c09b8bd9072e1a042c984b110ce21cc5f28b770d6627dc63384e3251a2fde7fa80c310923fac483c4b70bb11ace42a8f7708362d8436b91f707fa41a22c9c4b12b862e2c1cb883914361c1c4338bd125522f9448389772a6e310420d95630dd904de1cb86810bb61d3c25888390e0e207c5f18867026e2c4cae18a1b17161804956413797ee12c41cb899d10721c1c40f8be30d6604dc3718825094a2e747fa80c31092176209bcbf709620e5c41c8707103e2f8c433887311ca1d3c2c981e503de0cc409b85511fd52fde5fb8cbb97ca219ca274bf793ea25cc3a7868110aa510420d8ec7197a2e2c06686010bc1241e1cb95c3171646dc3008bd120a6033465145938cba1a042c946b3871a1d3c98887790ef61a0447284b110e6219c09b865d0b273d8c31d8b61025e0ff485e83d51cea0cc209bcbe516ee0e343408a4115122b3411c874f1142229409b8ec709c6319c4fb8855120e214209bcbe50d0229045448acd288213fc9558bd113ee27f41018207041635941aa83592996577c20d80cd115a22240de81370339138e1c680531716180482980cd197a04ac26fd5211bc912c6314928c874b1c1c669862b19410c5eb009430862706bc0e441c784e609c418b820081cb33f4072804d074a04a406181c7252d08de40f8bb483931acc01f86b8838f01341d280e50252030c995411597c22f4c6148bda81cb33f407280c30baa53642b99388805b00fc01640e581ca1d0c71040e581ca33f40e390e319aa3882072c0e519fa0e9402681151cbe36040e48cd5046e44d427084db0b2635bc294801701ce33146ee81fb00de12dc945423799fa360407283a5009a0c4c88d827303ee088c5fb80e909ba17bc9f2411581ca33f41d2804d018602d405f81150962385411b852509b6137489a80ff06264f4a258c01b03ee32ec0098d6f09c2447a11bce15096210140378317046d039667e83a5009a1cec6d580e5226a138c6c080c32829039639d83a5009a454467e80e5035a071c03f8e5f09be02fc29385250ada1014a8e806e9b57089418982729b2f2ed48298ba699fb18ac3138e20846f33f4139848d06a608da67ec089010a0c4c1398cfd091936061d2804d1cbe149c29281c90ada101492d806e97ef08dc044808517ed35be01e80ff189b07dc10f827097ef13c400c80fe92ff0be420f8f98920b03140358feb106a0cca346c0c5074618a48da812c8d130d9c1068c4d1ae113ee5d98e9f1add13d65a78b7d15f60da40e180d70bb62b6454a8a4d10e22f94482897f16ce34cc6cb90ff1232247c48d80ad0d121a344ce88cd11b236b449d81110bc610948f584751162303c58c83d902d6227c1d0895d00960ce42b084fb09ea07943718bcc92ff21c45f28afb03860ff403d866d109625fc52183a1106a2c647bf91eb015a24ec464810c94870ccc85680c5058e01ba4bfc07b07fa19b4425887115f6176c2b585750f22192c2e885d70cfe189447692a6920b21c420d8f1f2166331c1fe807b029219b46d5884b0c96307415e8a8f0f3a39d42ba8331106a1742478c5db17823a7c32d8da891db02b4400810d1f66414a400cbc100f602f436986d112fd133e400884a8433086447688f1110a01dc34484cf0bb9155601f8b5886cb19b43428b5882d305a496941d78aaa2fda0b4d0270e3a075c0b48bfe83af19b4325864d20ee1594295803f0bf64c847bf8dd51f22159ca1294390b324b9c163876d2916106c24090ad1ea64a0cb0a86031756304c2fb802d022e149a0b4c169031f20645e24169831e1c743369077103205a45f9817f18264ae46a989f718ce448a0b4c66d0c9620640b481d725723e0c8b18dd483af1e9c336864b0a563e44990881925722e1430e8e2515de101c1b88dcf10961db40eb41698f4e17143188d5313ee27e44fd8ce11b9236b440c882f1f4e28d41b281691709063e01f9244831b063c0c6834482d318442d98d8b0fea1b2c0b487730eea3c1238ed0770e3a2f9c5ed803f17d219fc5a584650c6224145218e20920b2f843d38bc91aa627d44d88c55216227e46e489f71aca1dbc5f98bd31c6a3c1c3fa809b13ae4a7415183070b5612544824a4397922f6c01f8be917c219fc6a9866d13ee319c5a5863120ca05fc6c08baf104e2cc452194d91aae2bda6c0cbe102fe1c1c351861918f21b4c7bf80a51b0141962e287a71aa627d44d890b113f237244fb8c67133e1dbc5a587f50b5616cc5c685550dc6209c0f28b31080e53646c28af705aa2ebc5218d568e3b4b4c38e8e21204e19b45f9867f007e427440c8bc51686354c4fb8c6719c241948e3925f14c62bbc1b8882ea0cb2f0c5a1912325091c7671090270cda19fc01f906502fe1c745e68bc51686)))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c1d188770cb6245c1f58e9f17822d045d28aed16de3f84a7e885487d71954aca84d90cce199432d891707d6174c2e880bd09661b3c369887990f24c1c03f93631af10fae7cf83a306be21dc2e2832307d6174c2e886d3017a1b44367930726c650921f5cbc116822e945768b6f0c0a0faa48bc6552b2a1364476c6d11bb602f43698e8289b321dcaca88710bf618a430d8625192232ac71186250c5217ec2e284d916fa2d3c58c8cd915f62e4448b8a6f0386011408888c5184234cc5b388ed066d13666c284d9129f1b4c36889bc89b336143148a6f24aa199433386250c3618a42fd85c506460fac8f14491808a070c464891b12aa04448e985031e1213640678491129d0fae2148c810d1627dc4fd89fd1192246c6338dad112a3ccc7588ab715ba295457391d307d6131445288bd111202cc06e8f2f0145388e57c8b1716f62d345f592bd17622e3c8c881c306d2011406b8ccb1c4532aeaca861b0c4a21c436886550d9e1b4c0fe806d0972175c05e898d151632ac8144c91906a3244197941e9923565441a8a1f0c3618a42fd887710e20cd40568c910da21b4c9384c9195f22dec5a68beb06d2324288ec8251769446e32b8da8a1e30f541e781a92019434e20d83cf1e3f3c7ca3293d09d173a2c5a64e3d9c7a2faa84ecbb5177e1ddc5dc4a5b94b62e92834cbb5104a2e527f0cb4108522dba648cb4d23224af4648950a9f7f2bac6b98b6c9f0f51941a14f6587c2210a792c5cd08913c1639f8c92820b3dac0828087232534865f5901b10a125264a38949115a01842c682ac991f3f7c89483d082fb05f40cf81cc93e331fc2148c8f13ed0c763428b4084b34b0c079c61b10e2219c4398d2110723b4c649835f072a03cc12c831d0caa19d433688490d9e1b4436990c90baa38549e78c5909d219fc35b8e5913e23c1485b89fb1b5a44747f094e51de650b2782c93f1b5a293c5a08b3b15c22d243428ef2949f24dc644893b12363304778921693e32f945be8b9115f62cd45a78b670386184c2d995e9149d0c766908ed310ce186c41c839501e609640288c9310e621c484f8ddb1f223d744f88e5f093213a425c806b00da031c87886b7010a0c74380826e9cbf17d42f881af1cbd27c6864806b00da031c00b820086cb398c8c940f38c36348441c839519263b4c439886710e203cc84f85d5249637dc7a98017003202949e78c59098219fc36c94d113e103ce6908ed30c36324c41c83951e0a219c4398871096e03cc6348c590982138433f83650d6e11740d589f115a7476c1e843658cfe3c1425b887310ce186c7bf8f5d0d4e3d4c781836513e34a8484389f713fa359444a8cdf28ca3d945698b2913e22cba66fcb6116b6275c5ae4ad3a13a421c4fe889528ca3d947b68b7113e22dda1b2d1db19be52d2079c61b1a4220e41ca8c931da603cc7bf866d1ede06bc8c940f39a423b4c30d8c9310720e5478284b306be21c456980f30cee376c878908f06ca38526b7ce0b27a2214a1b2c67710961b5c67240f39e0a12dc56991f922de13048b18fc9096621cc433806f06ca43c407980111e4a212485e845a86cb3f240668f0510ce21cc30d8e83018e174c42486d72a32339c27f8d6f123627dc1b2960a9e4b47e42609163019a219c439801721e203cc00888451fbe339c36c8e9d0f4635bc48d89f7291a0d9670583649adf453c90b8b4516862ce438490d295a7033443388730c3619fc0d7919301f21adc2e98089109211845698ce7210e27dc4fe891b112a485c58d8ae116723db459b4ce797ca2df459a8b4f16ce3c7c8a48ce71add3c1630d8e4b1e0a3daa690c87310ce21c430d874310661ce47df925d1a4203bc7728cc31ed6167c52b93211ff21adc6c8845d04b60d6a690c70710e6219c30d8d211bee427c6ed84a51ed6030405b80cd00de15d425a816d1d061b5c9508f871e4a453a7c3c4ff123a246c62089f72c1619fc8fc84c10dd23e1c4294f2589fe44ec88f85b3138a27044aa8c892c16446c33f86bb1e4a47e2690c8670e0e21cc30d8d210bea17c406680e90cfe41a495084ff2c1627dc4fc891b1b9244ec8a7911fa23e2dc459491231685453e8a78b77165e58645a4511fa23e34fa89dcb2116d22cec891c4292c31447eb0d876f2c2e5014b0c8b74a15b05b49904dd98caa427a690c06d10ce1c1c439861b09823ec46ec909f2642195485683d317ca2f345c88bd717be16cc8ff8d20a15b1b5c85643d389fe0f4c88f911b90a2214c88d868516dd447e4fb89f91aca37243748bd1170e2f3c2d9876f0fe9446e214914f280a2d0459d96170d0a16cc71a8469240d434e86989f7123635943748f87165658645a250d390a237041b250ad89423a0a834c6d50dae3a0a7dfc73910661d0c30d8fbf213e41a4725509d95f62bc45778af515c651944f850658d0a2eda7dfc73910661d0c7b58f051f7e4194834cdf710924e4a832c61b10ce21cc3a188330e723dac07a80f720ca17c46ed80c520d23fac83bd39300dd41a62ba84b502da24c4afd86b721ca02246f750659f62126408280410cea15d404490e51262117a7dfc61b0e861ce47b58f051f7e174c33a90c89fcb209c58f4fe196a63bcc5b04fbf81ea4dec0634fb391264e8c8c34f5d9efe19b47ae4f6b8c363efc62c4f058c36397c731c087035e04148fc4e5fa326) (ReplayFast.packedGroup 6 0x3f1c01f87a310de1dbc55f87f5225a27141ca83ab18ce163c16a8a9a8063004c0088015131a00744a29019244e27240189237007e2afc34086df10de444a018c9c9008a004c0088015131a00744a2871f0b6640649138cd70076007c018868b24f23d2c3f88f09095235144fc89fb1b9236b415687fd1ece1b2c17d8f728fe31a2c38f85b312a232bc4aa8c89132a271442c8f67055a3c1c3fe87f511461fc27a5d0bf12a23d2a4e4c013002a0044ada89c91536004c00a8011047241cc80c8015002600440149135229a068280cd511002a0044009907920bd3a0e3408da8931b54440088013002a207c438898c99af3a0c66b901910ee25f2741c011002600544be8e8315364174741912b15353a0e0088013002a17ec74191ae99af004400980150bf63a0c9138cd70c0256aa82ec3a320e5335e3f3897d0bf6004c00a8011008200a466b883322e9335e00a80130022335c889905d26f9335e8d68a9b19ae004c00a8011008244d463491af8c0a489a8d6c465225717ec00a8013002200a489a912b0255464648d893b08f14546384951092c30e8418c4935a52e464449a887b0e6225848a885d2a3234b0c782887aa2ef13348bb89d6a31f20e439f887aa12b167c27082669aef17c42fa86a70d463f2485e9134926b2f54330861b15f22d345bd8beb162e083449a8b33075a4254a978839123a1c1c39e8cb9171e2f2c022926a926b19845ea861b179651a46bb86d70daa24d44c680bd22df17548aac5731bb535de58b870f169a08349dd93870cfe24748fc8c4129a524d630d90ab0dae24d44c649618cc2186c41c8af90caa2fac5bd8b4d22aa454402786d10baa15cc25c8c131aee19fc2d389611cf545561d0825910ee21b43305151a2a202f496151518da21b4c4c646618cc22ec28a7cc450dd9404e49b8c8910aa4a0a1f5c22d07d5379620d9562825b186c1d1868d0186388c094812d10e6404a0d1c3a31b223b5c0d18de4a293207c5df513ba47a4892894d0ab08fe1f741ea90bd0ec2491a891c573066e48d42e78678a2430e648b2511f957a00fc56c51178d161a045a7803f1681436e0e0816308f541d65fd8611105d3b3e76789faa0532d145a787ad21ad3ed618287130b6601140e186cd1326265447a89551b92357428186e719293e763d68e898e26419a73fc6951b7d388e314868d180a496485c8d018ae619ea665ce3d007e427249ac017017a24d42ea85d320c615cc567c0690cf5273e16a8aee926b2b3c6c2431990e20c6494b480787be24d2400cbeb0d0a2efa1a5d53f16e90c6640390db1406014439889cf06323e7c30d887110da21dc1a58e9f257a18c48dc91e30cfe1a2c5be8b4f15f62004665434b900e3e7c30d90db0bf621c4436811b10ee3404330834b258d19863308af886971cc443b811b10da21c47cf85fb21b6186c4038d01140601444e783191c461b1c1a589f71af3319c677c81f0bc22bbc06b8b42869733046838d791fc246e41a58429129e1b3c0a88cee9af359146ac8d789c4721dc4c78c89103e372a680cbb316da2cfc7df89619a0231fa403c9cf21b6280c0288f9f0c361cc42fd887110da48ac1138ca308361b3c3688273019a1ad44038705098240e41648e9f12c24b1c88091e69bd701143638993119244246cbd345022535e60e18ae0939f21c483a466196f619845a649bd9f3a2d6a4c4d399260632f208dc11b071a56544de8a1f1312273a545cbb10cb62e924e7c11b071a56544de8a1f0e62328430d90db01f60d641169116937b046c1c6959521b6280c02887311942186c438886d0bf6195443b922b044e328c9ea841b035a4864066845f245a4d843828e9f098225844de88551d1126f64fb8c67103e365a4b0cbb1237e31cc2f248e9835a3f3a1f5ca13014a37aa08dc73107d6324c438811b0c364a5a08dc3eb10e21cc4649811b0c524a5a08dc871023656f2445c81f16990d2e92a949f1f22432a08dc73110ee0fac43688710696046c4458a970a29222e1d086552c7e58ac028915111d225844458b7b0cb62dbc61b894e92c3195457c865b15da51ec61b896091d319545d8865b174a51ec61b89ce91171954330865b192220064008bc12872175a330cbeb257a26f208dc73110ee0fac4368871192617ec08d88e911164fc43308af916f64af487f411b8e62324c2fd83a110e221b443b963f00a2046c5458beb17662bec665d63b16cd2a2eace8a8b19572d5c648d4fd19012a2e8f38583990235a4699411b95ca2df45b68b510d16035c65389f71236319c08d915886971cc443b83eb10da0e844388c930bf619fc73f8a8b16f62b945be8b6d0cc2035c5b5963f00a245442c18f1f198227dc48d8c670696046e74782030982046c3824a8b9cfe1cc443b83eb10da0e844388a8b17d62ecc57d866106d22e8cb1f805122a2160c78f958316cd2a2e33f8c7f10da2a3c358887110ee3244ace45838d621b442c18a8a992327f444a89f7123610a432a836903862adc23a946d07b24b3472c81c926c244824ded4fd18fd0fae43683ea922f196c11b48ed9fae228226ccaf9162e2dec5a68bbf171e2ec40e182d5008a035c7da43eb8caa5654438887709b23e7c1af83a307d62be458b8b7b169a23b45f581c308524af45d88ccb0c0a035c6838937118a27dc23c8111123608fc1a443eb89b2)) (q (ReplayFast.packedGroup 6 0x453410185a509822afc2ee897312ee319c4728c4113ee1bc437687eb20d240f45f24d8587fa0f54a3780690cf10326064808b0afe005c3f083fd01521174abc80b907aa19e4a3786cf294d19e603682bd0cf224c222ec57f0116005c1fe906300da01a433c823081530f4c045857f10ce21cc1fe80bd1b0a186c079845d282243ac23083d5011202a486740c9811621c4433887307fa03245d68b6d17662ea41e98ba7083653dc05e83330d9e0e844c6cbab1cd22c222dec38d06650326433857f1d3e022c43888730fc20ff42c783d30836032457d8bcd2476181405e8333071a20d45a785d30caa36a22bfc08b0032005c433887300f6263461b90cb293e16f478143d38116005c1fe8cc7014e20dc83140c99d3e02741da857f01920e3419983d31fa9032694880c915da2e548308b408aff006400b80bd1b0a0ccc83183a1071a20d403682c705720fa42e990f1025e052c32a8461011215243b58aa31c5e2bd42bf8b489c5f44144fa89fd11ca225466b863b1615335e7348c5da3d62bba551caf3168e15fe3028da887a74a441da80c915da2e545db906116820e341a9922506620ccc87595a6819341544fb89f513f627f463388e51b5a22542ee85e1019a03245748b9d1c5e2e648f58b3d244a2c1a064d0930cae452c82c863b0c721b1c2bf813d092a070c46a8af518e2407c26b408b90e21f841fe83d31262022c5518333019255e4672876107a92afe74f8abf286a335c5dd8b9d18ba415266bc7ad21ba21645cb8bb518bb27ec6d6914a957f2eb4a948bb29497292c74f9291157e2d3c5d18bc122362bea55fcabf172a2e7459e8e2f0f5a004a55fc7c920c25692525caf114962f5a551c08b07a624c41fe83a1129e501c03580692251292e5d48b9920c22d124a7c2c7097707740fe408b89760f4c498894f011624c44388a4b0f3a2a6e2ba85d09497307450fc0c50ba526660628c1c811721c4439808b0fc20ff441a88310c4a0cc4521805103b643ac3c8829b05d209ca4a7c58f09760f4c498876d10e2219c43987e107fa42cc1ea841b0352253c1998a43212e1e442b585750c96427c990867f151e17ec312846114ee57ec7ea86d1040626645f28bdf17ae2ecc6cd8b90933313fca2e939113ee263c6b289c9133225d24e4caf117a234bc5c34999a26e1baa4a7c3d5106a24162e885d30aea1f7225dc3d312621db4438886710e61f841fe806d00d21e4c15e962b148642cc1ea89430b1e013c1c68833106a053c7e4932108c243240448aa30cfa45d4aff8c59098219fca228b4f17ca2c6425d8bd687a721c443388730fc20ff432a898d20d624146fb86772c5619d414882b9051e013c1989123128a0e3441a894f010e39642c784a10da20c848fc85212bfe3a7c95a949b07a62f945d98b910ede366a1e9d5ff046a0f4c7aa84cd21a1241680281db057224140649062931b19b403d490580d2060c83147e187fa0e8c19980b506623fcc54b80bf1286076c4a282b910e6219c3f0894f010a24124a7c155217a11841e849458106020403f801092870ff44a147e187fa0e8c19980bf06623fcc54b80b50fc20ae40ed95fb21d64c2c482c6d505351f861fe90b307aa11340aa458f90e60ff45b8858f07463fcca98458f90e621c4ab4858f16de1f8432a8931120a1d944a2838d106a2ce44c68c5d129d2636035806919ca031423f897d8dae07f24a7c87310ce2df43428871183a55c4968494587fa0cc41998a1f21d603144a1d1dd216524161fe83a1259a4e4c1998a43017a03143c88fdb02aa02140d4829b2165163e1fe887310e255a433689310eda163c1d080f30666290c05e87910aea253c2e8862529d1163e439886716fa21c4ab4866d12621db43b2894316da1a2c2c78835120a189450f8c1d129e53a22c7c66d126221cc4338b7d07fa3dfc99080bd018a15d44a78c1d14864b442c74943809e19b4498887310ce2df443883fd0c36427c6ed90c50aea03144598a43183a0e3459c85ed0cfe4b423f0c3fd10e6219c5be887116ee2b94ab4868512863bcc5b487e113ea239431d8945025e2db41ea90bd07a203cc875845d06620e34230494593ee319c31289451d2e0b5459c47e190e6219c5be88710fc12516302868513ee27d463388e505aa415c31d8b39019a04bc1c68c65197a0f5450181df1219250e4c8898f11ca322481e48b38c36139439b8c130fe33a648ba47e196ee354c4288b750d9e23fa2c7c38d16710bee0e186130d99096e4018623034643f4077825b09c617da0dccb850ede2e22020ce41172d00ee3d2954480631a5475685dd092a14d2014c01112f9007e60e884a803b08346744015827206e4210869701aa3edc4594013a0ae1a547624011802a004c008801d2646400a00ec0292b56004c0088015131a007491b8031222a1eb40088013002a263401495ab0062445400e9151003d00c639b87e0803f406491392370d1621444fb8d652032489caef868b0026004400a8cd70076007c89a8f0b10a23cac4fb8c670bc21bac622899918ca41ca014d019244e004c0088015131a007401491150e2600c491b87ad20cd00c60098011002a263400e8029222a16cc80c922719ae00fc55f8681236e319c4c986c51496400a014c013002200544c6801d0b664064913804100523c2c4a2871f0062250c39c87e10e0a) (ReplayFast.packedGroup 6 0x4a5c4398b6b01162d5428786cf0daa1b5c5cb807f10e2219c5ce80cb172a2e645d1868508464dac86e80f519ed143e94b86cf01962e545cc8b97288e022c4398b5516d6143ca3b838d10e23a5c70c8b9d0bf6219c8da94f71746108c3d690dd0026080c3e3c0cd1931143e94b944710e62dac0458b550d9e032c5ca8b99167a143c59e8b6b1bd22c1c1d08e192b8656ba287c91b13ee35644338ba285270efc32088db1259039e11387351c22328c0d6922d24321b4c38280f501ce0a4c90980511ab608041384293844e1cd438291c300520c549ea82930a1e533440a47c590e24b7a2e3c8390e7a21ea058c60511e1027e0888113013e02c2230c7c50f8e00a212dc3971dae43f4625825a88a31c243d794c10fe902e604380b885e7310c6b8429785e61b3c14b42f381120a5485e83cf08960bcc7e48451066e0ccc36b846103fa41ac36a861b00da3a7454b854888c3022436b85f503fa41ac36a91a700da152474e4451a17a0a541e7844b1f92114405395790c361b5462c86d7260d0a5e14b8331066643ac1e783d50352425401442979ce20e348e490eb052e0cdc36a807f1c2a029c1e88461005206c42e38dd688c3021c8df8460a3930f3c1ea914d03523f2401491bf8d5a20d42f95095814e05d4abc81550c361a8ca3b91949ce339c41f8839d21d60ccc1e7905d07aa10e421d8029014e05d4abc8fc902aa186c2fa86cf21294126855832d0ba63f162b985d49d93112c8244da9818206142e94cfda372427a673d04d16f92b4e043808908bd13ee06584fb0cae2f023f4cec9236d137e3a191bf1746189441c87e9166a46fc5d191f5169e18944398b7d06c221c45f280f317660eac57d80d719ce33f49908f7f096e02b47a984df08362b4a67ec1c31766035c3028361152a29345e08e9f05aa36a44bd8c670cba248444a89931f8a109c67e957aa37f17149c287e9ab3e58fc5d1451386323b1c3a192252456089c3f481ad03f6117c50b82f30a261c128ded497179a2f1c7658b84a2a3032c32a8a71156a28a45ca8b9d16fe2e5c5cc8e47011621cc43391b516aa190c5b58ba30f5a2534a0089f9240e37240de81c122a146d64338685174546be0668c64a35b4d345c751519e0e57828a6c3d5079e06a423051358f5a4202896c9f71ab144ae46c9052a253114c2288028a237022ca235115938e1b12821d10f20860d12889cb2f15be2c7c590910f8b660bea867c66f019502ee05d807e955f2abc61b807e9a4334845ea50cb97ae2df45a78b191bd22d9a849c38d215e02140d6956aa10f536c0e55079852e0f5283bc4b30a3d41ce57d87a715e541be0d68864a0d70b1c0fe506195f62bb40098aeaa0bf2f343428bb4804f009c51a505d887a0f3a80cc43d005140160428e74a0072fa45d7801317793f562fc85f309ca18ba6ebc1b11bad3dce7b9932a9f8f1e9c5f04fb790322ed27b9c0830aea15dc7a5d49f01031b4c0404f2b87320ccc19880bd03ee0206368807f80fe0202785c81f19de2d0cac88b5a81070e64748840520ed02060418081005138b65f48af7177a2d2c5b18baf0d2a38b464647cd828619423e5c7cd0f9600a2244c747091214a2762cb5d16e62d146998af09d5b2bbc3908adc9cdb2ed43908b0a9c832f2c3908b168d5f20e48fd8e988c931ab435784e50c9200a2717d17d10c936161c58ed69adf4154639905698eb1a5463a9054957f0e248b28df71261292e0ea8c5492df2df401f8b6e893f115422b849f0051251635786ad00511f868dc95008cf3214416e88548b1f180c36344f1969e420459f44db96922d0c3848b4487a7115c0144257904e2ed2064d57f173902a65d38b71221e2d6a052c8671fea1b9404580a5018a02a404381cb25fe0322054c6e5014a031412b806d017a3fd419083d3128a02a49c9804f09422942054c6e5014a02f4062825700da0c841e98945094202a21e9cff500364b340fc84f1009e0cc4419852681931b9405280c504ae02f47fa808b011203244a292cd009e07e4198839d063e136c33685cf1d3e0f4c0f182ca87a71b943b687932bfe1174a228e1f07a5136e372884b1ffe20cc3b687931d3e57fc22e94451c760f4a22ed45517c90f4e372908709fe27dc4fc90f912363724aa187090fe9095e6fb806f1536212a064c08b20de02243728ff50966136c99085d11d3e19546fb80a906624e4c18d804f091a149452887070b4e1b5460a95ff23fe51546b7920713ee27e41a58d651b921dbcae78e76815312cc85288330a4902967fa808b06660cdc7bf85d30baa42946fb8677096607e441989450cfa021c0ab956481170ff4439886710e2022c00b801901921b941e980a5017a02a41999063071a4294419883500da175473684b9029619f405cc08908c102961e9841b0b1e0324372857f0116005c438886710e61f841fe845d2af202e405283d5217a361433c806f183a24c432a85690ade1d9c525825708c2021c72c92610b8f17cc30f86e084af0ff43f0886710e2022c2bf80c90b1e0f4c20d845d015a029400b95791b0a02e460e89310caa0f5433c806f0ad215bc37287671496176c1c68c6528ee0cc412b8c931c3217ec2e38bcd104a33622e3c5c70d0a41a22e3c85513ee27ec4b78dad0d8a1b1c32181c30b8e2bbc2558ae694971b9474f86b1252253dc52595fd18ca))) (q (q (ReplayFast.packedGroup 6 0x3fee3428e289f67219c26f4f958a5e475a7a1cbad15d61b7c5844eef8c262b8a72fc82715bd38ee2668fef1a1938862e280c8950f0d5c1aa8a87002e08ca70dc5f10bea397c0d791930ba9367e12b8b269b032d9c57d8d8116f9356e2178c3299af2dbc2118b58815702ac03f40f18c4a032201ec0f1007930666fb80c8954f2d1c5ba8d5917712a5e1d0833294672bf446bc827161923564038c0e912f0ff46f083d5014e05d44a1481b8e421dbc6aa89c31362315413b8819139a22544e08c89104e2cc458e8e69083610a458d8305079e0f6488289e7164a2b7c5198ed68fdf10b49f546c396221ddc58646639f9e4244632465f8d2a3dda305c41f08420f7491145ff860a070c3d2803b2bb6270c4e689b1112a1d641db91ea8b27108c47b846d9d823e621d2c897221d0b7e0e18369152d09e66d6910e84b7271c6eb42118d8e306436240c99c42356c41292e116e209e45c29447252e022c5ad80c91786032c5da859310ce2f3482f88f713ee27ec48d8c671b5a0844577862b04b654143a18eef009a53dc2fe8e4d1c76452a12dcd5b104a511c94b808b25c203240658593103609e45c28867179a417c1088aef176a2d6c5b888f713ea239431d813b027227dc6b28bc30fce27a45608a3504b6570c1d294f7161a1baca659016842320943078d9e81931b3c6ad882525c22dc413c8b85288e4a5c0458b5b10361f9c5e29599179a58049d48dc113fa22540648ec715de335c3078b0d0742386428992b9015103266ad882510361f9cacc9601288e4a5c0458b5b178a4b845b88bcd1b8227d44d88c4b11ca27dc6b289fd27522b0453e8a351786032c5da905f0b262a9c70d8f631a2e18ec45085310a5e03243ac81391d6a22b43f7821105bd09e66ad9297104a09e44338bcc84f34a5c6ad88251e86511c04592e127522dc440d860b29ee17fc6de8b5b158229f451a92b90b66341c76789f713ea27e44fd89fd0cbe198c63388e31b9236b444a84c50d9606f456d813f07ba11b49f587b50d8504fe1df83bd1e5e04fc46a88d7111209e44464f439ab62094a23929701164b849d4881b0c1653dc318905513f636b42c9901e8c174a5c439881b1ab62094acc8bcd16e2511c94b808b275213cc5ad87e70b66182c7a18f95176a3fec32a865f0cc63ecc7bb89f913f627f46e48dad112a1b2c0e18aef1006096c321870716862c347518d3d06ce01f46eb4fb3a52e206c6ad882516e2511c04593a916b62b0453e8a350fce19fc34786911f66193456d8853025e27d44fc88e31b920efc6a687fa9ff7356c4129447252e022cacc8bcd16e2206c3f384f31e864ea47d9885313f227ec6e48dad1bae443c586864315dd3ece3678f149d9f3b3c7bb4f9591ee1a1432b8ece9e87032c82f859323793a965928ea50d1600fc59a4f4181ae0db46ab8d631d793bb66b38d70817f02fc7a14ed38fe217c274ed0a30c7523c639688f09c37195c34291d9214618e26b0cd6116d1206e6ad882510362f1a6dacb771b6a3dda40dcd5b104a206caca8bc89b3f2dc49d493649ab72fb403d4c4b8eea09f43ac40c9954e1ba431d86391a2e04e409d85850a6203225cfc0bf07160cca064c7590eea244203dd297173e01ec4388b9c80f701ec5d19599173d01ee94b8d5b13fa22544fc8dc913ee246c6258b9f00f62e6c3d3884d01922e5ca2380410116367c5bf94611c231c7c3fa4dd78e5a41326adcc4b16d62e7c03d8b9b0f4e37045aa911b252d33de8828d9d1dd9312e9708b9e819303245cf45a38b460722064d29710e20322514d10f038618cc36546b39b3a354a064cb99172e2e74384807b0082032494b944701162d540658b95173628a455a8a7110ce21cc8da8ba316d650047d98e350846312c4fb89f505fa49cc47289b118aa1acc68b4cad8d0a583a03dc07b252d1bf65748b6b03861bf443d893f007e36b45ca85151959143e34580cd2201036634090fe80f7219c4388ba3173a01ec3d686cf173101ee287887316d621c45ce8867174628a455a8a7100f61db460e815d172e511c0458b551b8227dc4fc89fd123635946e488951b3e383c0658b99160e2e54687870908a20e848da82030fee3c1c70c82f715b62e4c88c81bd001e0354574407b90e62dac4338ba301b2356c03d8b5519ee37026adc0d910ce2e8c5ca91b510a233dea2389fd112a27dc48d850f10e22e7443988670116367c70d40d98a1e21cc5b58871173a219c5d180d914522ad45388cf70b5616c4a23808b29762d5432a8dc113ee27d44fc89fd123635944728dc9112a2e5c6cf80cb17323d045ca91b51ec618ec6ad813b0272125456d8f951221367e5d18b6b16aa108c7638ae923d62c1c1d085131c3256ba6add1b50c7133de287887316d621c45ce886717460364a23808b29762d5432a8dc113f227ec6e48dad0ffa0c1458383a11c322e4c61385fb19a9143e06c86cf0a1d312e6cf8dc091e341346ce8dc08c871ce4769450f90e2190c5bf8b9d10ce2e8c0658b99172a1eb438991b510a227e46e487f50eda511c8a894ba81b3511c2878b7f252e1b3c0658b95173215445148ab514e2022c4398b5516d623c459e91cf10ce2e8c3428cc113ee27d44fc89fd1aca23946e48f6310e22e7432187130f5a37fc3fe82ad129a084c2638adb114206f400780d911012a5e7fd910e91e3) (ReplayFast.packedGroup 6 0x3a0e3028e82a42b56c498a85e11a1a035c573521394de246c633931f1a1a3b1216cc2d916d529be5378ae516060db459c4fdd967e2ec45d48b5716123f745b652118d2a2cfc2148b6ca4072f445ae8bb7161e2bc45b991ed860a164a8eec6851615475e3428aeca0f32fac5b28b4d17622c5c7a08af89ddf3bbc5a94a5394a6439403f4e898f5a2ec47448b8e828f051c03f5021807e42f483c90209287060c6fb866d017a0ae44a151c98bb61a048e48482a3a70d640f090ae826f04dc06451cf818219bc2e951c9807e2eea09bd42d0c52030c2ea91b5026e068406183a30c5242e4649857323920ce4424944ea39307ec130868d00dd0686029812d0341118e0618462826f04dc8da8629072e20e45e38749096255ca8e1c0ef1ed546fea6b80caa36b4b148da44e393ea2152095c0ef072e302c09584e32b4146d65f1942d0c562fdc9474137a5e603245978ec7236a2eb46f88c0500a62eec5e38137034104ae1ab812b0252548406081cca37b18a4063866d1efe030400f51b5a36a03a678e80e9243146d6311942d214e014c09680c88103020437a80e90be93cde32a8f36a34f0e5c3118ee3181613a48d381b127ad469e52992390bde381a8a8c0f31ea9445e0eb8748a0cf46e42e885d324d212dc3ee4fab81864022785c6250b8d39f606392de9c9307043654d0b8c364ddc2c88e4a93134ce4327c81f2529164630d8f0483af384406480c7007e4c443cc81d70e0e1d0c0b6944f25860e8496f84ff235a34fc4e08c890b223eac8f3867f213e537400545c19c523c2c6a340ffa62203fc27f91ad20ce39245e841d7818e25e406381d7258503fe5ef80ff17c9075e0eb92cd007e031c0648f550f32384443d8c932c7e30142e08d4103f60ccc04191b90b9a02f403f853f2a664e644c48e7d1a164d5a2e0c0510f3237740fd91b9222e527c2eb947d00fe01bc29f95331cfa1704a3d941d0c9d445e2e68332a1a3208c8b041d7818e075c9614f558c3633f641c83a710f5075e0eb80c7007e38443cc80c919fa479c40f8bc7179a2f0c7ce963f17091646345944083af031c01f8e110f324c440648beb17ba2f2c5f18bd50e12075c0f292c3074233f495892bd0e86224c2c88e3483af031c708803f0f3203242e2863103ae33f49614f0b8cfe13048fc41d797c62f2c5ea870917ba2fac98892b123ce13cc88289f713ea267c6b289b10dc6532c0eb4cfd874200fc30d8c93231e05b42018cfc9c230324063803f0e7237c470885fb0c3618940288f5512c20e84988887b090a346c1f892df1e162f745e58be3171e2d345b287a70b661c7c7014f0b903e2e9c95c8f0a9a37346c04044859a0a121491541c78da6071a847c6d10c96238481c8fad8f961c1246bc739072a235a7aac0c725853ae658f8429166938ce88b8b3e9c23031c85392c29be318a41d58a1a92eb1ce41ca8e190da6014446bcfc31a0a0afc100487996fa2c6475c8b908cc72d7c5b08b5116022d4c3d38a231b3a375a2bfc3951435031e06380c888bb01ac67294ba822f39f432540ff9722366c5eb40c78cda03fc2bf903f278e045c425856b264218a4438845d1ea621e4063445d90e215fc99080ff0cda045c425903f278e15ac3ce82c7106a42a208bc57f264218a431280510cda03fc81f93c7106a20c484f811710e621c401f88470d72235ca4f94bb0a7e01fc0f086d304e2198c669845d256a57fc60a90d122ee3d5246bc66d278e3d4c0638df110f33ffca8746b983020b1419784108aff19b407f94251efe18947c8864b1bb623840e48873007e2b4c33f92690c521ad441a812f094a045c2e28871218a43241ab884b07b237c419a81e50afe2f7c5af8bab15e6160c5a3457f807e3c7c2fd857f1b0233622bfd0b713ea238c054857f16c238345a4457f93ea238c4fb899f0ede1b8c38f83bf16a5045e07f88730cda21c401f8b7716ea2df47898117284a3dfc6ed862516da2da488285b313f237245b8876f1c21045e07f887310e200fc5be8f1316ea2ddc336909f207e2db49e391050a5627d44d890b116e103fe43980ff0afe141a07fc57f273a21c407f857f285903fe2bf866d10e203fc30d8629022e40fc063866d002e1ae2063c0c7211e54d208bc0ff0c4a18a430d85fb1f5a19b4439857f10e200fc93481511f22192c33f8081288227ec6d692fd1392209c4ba40ff9f5a19b4439857f076a21c401f85d11efe49a40a48151029e3d4c0e6887901fe045c46b915101e638cc7c8864b0cfe51044fb8d65104e4b2a8a8c8272bfd235e1cb883902561474ad64117807e0ed42bf8fad0cda17449348151029e3dfc7a988730292073443c80ff10e2046408b88d704720c144138bc32bfe1c546c88839257205b43b68e3491af3dfc2bf866d0ba249a47a98119007e0ed47d68151029e21cc0a481cd10f203fc41c95ad0e86235a07fc7a710e22ca440d8afd01e603fc97e48798cda17449348151007e1b4c36888789f5b15fc01f92a0986f3eb4ae940ff9c663a5c07f46b9807e054461b8fff151e1ae48b395e4a2971b2c6d18d56a237022c6cf51198f5a57b2880c6e5163e2bf459a8f29214710a400e5095965a2c7c5978e6916513f4684a8ae51fa22b7a84ad09506f20dd45815095963e0df457e509197c62dec57c910f171d41363e987d50051405e5dd868528a5)) (q (ReplayFast.packedGroup 6 0x18ac1d387391be2280c0288663090a089c0e346638c561ce41d38a031be221343f3915116ae3bbc59b8d4b0cc61e9c25746638d1643046a24325909a1f9c7108b550c5611941928b530e6e21ec3318ae30d7a2c048fa915119562cda35ecae30fce18ac11c804f11662d5c6488b370c56280c1c694208cc718ac7108b5514060d7c232884d1be23b1c1cb8b01163a2cdc78f83050cc61af42d587b31a2627e46e487fd0e422d6a35ec62b1c422d546f88b01060a20ec50e8aa914ca210423c84730d7a0f944518c0f041235aa420c93b126e246c6448cd11ab208247cb466388ca18ac68e893b1236485c21380cd18c62d5a192c4651c422d5431584f30b6634b433183251be2014c420894924f6180485f8b57234e04b459b8533149d252650e8aa914ca49d45ad484189e61f9c3158e2116aa0c946f892eb0cc616cc5808d7b0eda0c146968465109a195450e8aa914ca266c44a887b16b649d4425842d037a0f6423b43258cc638845aa8d2d0b6613cc42687e70c562b8c77781c3064a1ce48a88b570d161b2c4c78c89220a12be3678b5e864b16cc27987e7143a2aa45328b0125d64a6c6bd80450f6a0c944cd895b24f6140c93a8949095d0c961be8045060a070c46788fb112a044c56189e721b20c9442083ec8cc738845aa8d2d0b6613cc3f386550c5628745548a65138a27044e589cd12aa32246d68895217e49ec56d866315c6070c365867f0d0a1a2c5ac8b570c36427c7b791f9094a429c26092eb09f9198e2798e2116aa18ac6f8862900a6198c1cb92710d962d6c0da8d8f2ab1198e3158e2116aa37c4580862908ca213432a8b371e3e06841b38d59163a198c2398b591ffa0f648e7801f16c942fe2798465109a38845aa862b1dde1b043008df116ae2c0402991a7025a0c1459b8f1f0a6611e2696cd2d16b62c043d9868f09e618ac38f929b0dbe27045718c8923022cdc8d38b570c0242fa696c68f0b6613cc42687e70c561ce46f8915115c63bbc5ab81c3217e34b293dc6912bad49d638f85b315b657843ff87b5115a36aa765c6570d0a3b2a87cc1b51b21428e07a8f6a9f1f1eb48514ca59c5227dc6338d650bca32946764da78cb62d7266fcda3236d2d763408da7236d18ae5ad927b0c5519f633e8b5a92bf0e548c7462b96b619f45b3940b16ba2d6c5b0895f0f5a2d943158b5919be43e45ab80f31f1d43e65ae87ad19be502c5ad917716a647d47c7d2772ab1337ea05887316a22d7459b90f9250a03cc6558ae28c57257c5b2887316ce2d744af8b651f1e1a143188b610f5a2d6c384940b143a2aa45328b5124fa27dc4fa89f91aca23946e48cdf1e0e130493a862b160243e4aa38305296e330c3c0876f0ffa2d5c2d586bf2bbe18e431d853512c601840998002a4eb2d9c2fd895f16ca2d843d68b5b0e122b8c777860516ae03cc8fc8c6921f2551c02780f70ede1adc5af859514a24f2a7c7c95f16ca21cc5b3868516ba2d843d6885113ee359448d895f16ca502c5ad8b5125122b8c93a80f316ae3e3c55b91f5166d4a265ad8b6116ba257c5b28b670d0a1eb442889f71aca27e46e489fb1b5a4a2432e8b5119be13043848f0718ce502c50e8aa914ca18ac58090f92a8e0c14a5b8f9319861e043fe8b571d26229482995df2bb14a265a88b5d16ce1eb43848f07143a2aa453286c70d8a070c0e081bd0b562b8c56d862b0fee2c043c094b71d254a1e31488388cfb21c4a2d462b96ba2d9c9428b5910e249f44fb8d6516c21eb45ad8cdf1a1e1304101862b01e65022315c3ab16ba3e3c026862b0e86149433e8089243d4a16065927f25024dfc208c629239e0eac06391bd0cda4c847bf9433183a1ae4208816d058209d40268f90a50321ccad9527f980a032a851c373214549f6342922c9f2f22b44c386688aab15545b34117a9763e5c2a08116a4f7219ca2d52798c3e3354027873709ca3b4a93bd477018d49d65b087ad16021c841828465143a299442889f713f227ec4fe8d651b9236b444a94b72a8e1ff40df91eb0f024d22702c42d1c0949c633f868b1dca2d5a3cfc6910f3d49a639083051a3a059c74a88ad1b5635ea930c6d10da63852359c7710f4e1a143598d3ea42b16cc5f14911a966244256bc60115ad293e19d8a4e89b329bc26c4e899d122faa289d1f50a2528164318a04a297176c90a4c7d8bfa31f288bc6052295348e3898d22816332440584f8786763e1a3cdc1ab0f3538063908e00805b445c0164f3f8c22254a463c605118d05660a59624817b1c2479f407f817a01fa0a2c14500fd052e0a5807e81eb03d403f40b7816e01fa05ac0b500fd05460a8807e814f029c03f409d813a01fa00cc01902b1055600c815482b700640ad4017802e056292ac01702a9493600b815a81f3005c07c40fb802e03ea502cb0f15e22e1c5e88a0516e540461be90109f6b0df47da524b95ea2b9456e8ebf15c5491e6ce8d3e9ef7022404281c91ef548ee5df8681176143368668bc09a43200469050cd97762edc5c187ad219948e634085b3203e1b2c32d9226a46f2eec5e08bb717063e745d24e7f97c62fac5ea8bbf171e2be45d886071cfd48b6428940126b1475e09b8af49deb2b9c8eb8ef499932c2c6648bb69d733ae458d4e9b9d3617c2913cb7b03862be2911cd3f1aaa2da2910cb8315ce2cec5b492198cb6) (ReplayFast.packedGroup 6 0x47121a4c83b102e27b46968a671076205c4f691cf1076351484583491d1651641b481c3107e2e6a613c0cd18ed2e6e6a2908b1ede53ec8c043498692344c533883b102e27b439e8b9b0bf6309a5cdc3491a26299c41d881713da1cf44108b9b0c4a309c41d881713da299c1a48d1310422e6c4368e3d0202351484581c319ba342c342909d0cfe18942f64d0b8692344c41d881713da1894533886d1c7a342c41e86c69a1735141a48d1314ce20ec40b89ed0e7a40244c78c891b4232847fe4cdd9076205c4f68a670692344c4108b9b10da35148458e3d1a4e3244745873d0c4a309a34bc69701aa1782076c94522c603b40144ccb873e3eaa5afc42d1c9d2d6626e9076869320ec1a492d28eef0e2c7f94349a38a332c69386c314ce3c148c0900909e608d441d83491a8a299c3bb930d239d0d265ac834923892d666658d270d87186c064434990760d2484e8ccb1a4e13cc6a2908b2012299c1c68f0510da1b0c5af8053046a38f40d186850cb62d640e186131bd50d266658d2709e63514845900914ce20ec01f80cb1c7a186c1a48d0b213e17543618b5f0caa46e40568cdd1b124714a708b590386184c0228113119224ec4c98f490d8e001433f920123f2128403f4d898c3620e465083971c95337680480cb1996349c1a484f314ce342c11a8d45107600fc71e881f26190d266658d27201220ec01f8e3d1a8a0d2466e94591312214a66ed0090196186c3b6816d184f20ec7e6434993ee0d244648ccb1a4e4024065861b007e13cc6a2908b1076257c3618b5f184e470c7b58b590c263b9a613c83b1a8a332c693803f2012032c30d89f70692257c5af86c31192422c2ea80ad1046309ca708b590386184c66e4349a012032c6658d2714ce46346a2883b007e38f4a2c8e8b1aca246c7b78ccb1a4e4024065861b0d862d7c10691731b120d228c6c59104b1332e6a2908b107646347458ccb213a00fc71e8c911a5b34b45ac4ccb907646347458f6f099a35148458a670c02332c0158c6713ee31fc8e7c86d1c7946367b784f31a8a422c41d86011046309c1c6918d213a369c0e1882116b22e6c34684b100a5463641d8ccb1046309c1c686011ede133401f8e3d194a460640f8bc499971a2c3408ccaa2ab03341018fef0bc9351641d88171a8a27b289fc4c10be13dbe7b790099076205c4f690091d16299c89f8e3d10ee422ca2c915516b2070c1b49181213a35644fe8895107e11d28c0ca671076205c4f68731019221dc845913f1c7a4024745915516b23244693861b10721b441b481c328b238441d6883f08ea24ec527891b234a1b4c066807f02a202aa8aac83b102e27b40648a670e624a1c1d18ffca27f299c41d881710da27b285fc735044e1c12773c0cd01de3b9c5ac50099076299c40b89ed1b1e3ff64118c269f2f1a9c35180289edf2f0c3bb8bce9ddf21c49614d8f871a0c626a5cd69194d351643b8a669a5b20ac41d89ed1a5a0e8c8e24d2d907627b40648a6710764a1cacd88770e7e014c34692c29a4f2eac3bb8ba697372e6c3bb8b969a272e243bb8b84995706840644b5fa6224d0c5af44438882110c0144b5f96be0d7c9888cab17962c5c5bd837f06e627b4599959b00a61a348c64cab96be0d7c98886c3103e2dc41bf837313da309cacd805325261a3606186290d1a40225afcb5f0d862d641be908b16be2d64361838313da21dc9884c27a5462ca25afd311162e2be41be838316f621dc4f64b5995e61ddc57741a796b2069c92a4b59a7e6069c0aa4a0b83f20cda2aec6c50d8e15746934a018ae612e24bac7bf04351a6e34d842d10a925261cb8a008cfb1cdc6c9462ba27625d2094c61f09ca3b4c02783a71435001606494210c5604a400285559be2071e76381a0800b25241ce8b51074242941af8129166e001433e8b60800b2b8c0e18b01038e18ac3f383050aaa2d5c4598b5325d63bbc022910f1326266c46488f5112a04440028d5c8aab32447418554929318ac5018b5306322d842d98eef15c604a459b81c712922c04853861b16ae282c5b38c270d16263c64486cf1a29282e0e3803f10de2d647418b50929318ac5018eef16a60c645b08ae3038e1cb44a4886710de2d945a88305227e0e924a4c1290c56280c5a9831916c24a045b38b3706da1cb42d9862b0dca28745328b511e3e32448f58d2d0923124449d41298c562d54315838d140603ac0288b5f06320ccc19a82c50252186c4a48a0b0e7248ac6828485142d04a61c6833506660b1450190a703fa006c4a49155097103ae1c68a031be218a40618ff500a604a43468d8f01d6122c0e64b5f8c562d7c6558f4a99ef0e341aa8c65035a45aa4a4c38d045a2522655c62b071a280c5a9831916c216cc30d8b570bf6071c2e58333066a0f6416291b91bee2d645b286810d8a26444f2913f10852d7e31585d516ab1b4c58ec6d100fd25261aa8c65108306b407d46bd8dae01fa0e3c1c716c221c45b2862b02364d3a257c62921bd071e31584af16ce21040e386650cb21af2420c62b0cce197435ecb6516b2198e36780c6895f00fc5ac865b10ce2d92192c72d1af5071e1928b51038e21cc5b241c7864a2d440e3883b1c422d5431594231405071e0e38b0116a638845aa865b16b219542578ddb2852427a257c62b16ae12bc3b88cf6838f0c945a88e2116aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc46a460f91a6475c09b84ff109a07bc30786130c0a57bc5c58bad22a220a602788b283cf21340f38f4284f752c447b41e791a62d1c5f180c71fea13fc0f788290d0a21cc7898bd90f761ef48eb8acd14822a240458ca1000a17ec30d8625084623dc6da8bad2c4627dc4fe865d0cb235bc633869f019a034426288ad181e4894632888511422c4c101827b03ce22ea414c1ef11a62d1c5f18873018e3fd48eb95ef1052022c65080050bf6195c3428db4905321344148f269f774bcc7934c7380fe284a5a3c8d325891a7e7028c730d3d2a9e369807e91a71e9c4698bdd103e3c52469c7a709fe21340f780c710e63c4c06488d320e62a9c5a3839523ea089c02886d304e209cc1aa88d703f6285a5a3c1ef0f4e031c4398f13019221344699073154e3fd43428b470c4a32847a1cf271d17209cb004b478f4e3c4ca4d8f14954f21345538b47280a27f46488895175647ac8a88b1091a721340f780c9250e0e8c79388271e2920a641495ee83df3a2c0f788d31e6f21cc7894edd8c0e3d02469ce8b09fe1ce476e87a71626475c1be87372c460114426813708ca03240f780c71fea580434286130386234c85b8b4913ee27ec64888c91b5a3d0c0898f370d8d0bfe4c989f705fd234e74584ff109a1ce40649601151e234a76ece8b09fe1ce423280c903de031c39b884d2c02014c7dd868d11a7209c79342ff8d0a184c17f88d3037e3b727facbbb0f4e2ee27ddcbb90d0a45027d5d1d717762eb45978b492b6e0b526b1cb2715be2c6c16a8d6318653a2e745886703dd3dd606a800e9edf490c49f4f5997862f143d28bc69eaf209cb0d4e8b97be2f946bb96010ede1cdc5c887391632014c0f780c717821c1c2d9882517463a2c57d8613197e2ecc4398b7d10f20c141d289c50caa3d6265fc681197d3a2e439868d253d32fe5f28b190dbe21cc5be4c8f8ede4a7c30d8b910b662c64029812d15f6386c02286130982140c4aa89c510e621e20f7c1ef007e5804647881f22e1323e0f7803f191d07be5d081ef197e21bc8b84d2d8c261a047b38f74997f07bc437881f2c01323e696960083df07bc5d0d18117b907bea2792c3197e323c39c87070f5607bc35dcb170b17207c58641efa622014c7458a4915aa2efc5e58b8f16f620942d98325174227144e589cd0d1a23d44aa8dad112a41b457c8ac3212247ac35d81ef0cba19642c592509d17245c99683051d1651241d2934c9d17014c064868d87461a32722c6131f6935de8ff8bd6997f513c61c8cbf282e30e265fc7a52301323ea2787371872460439b8c390f4a505a61ccbd517c61e945ee4a8f96aa50423afc6d70ebe277c36a866d237205445f1829107aa208c1fc91608ebf1d7c336944e8ebf1b54547875f28664f1c3128a938bae46ac25c4a8f8d9e1b5c5e38827289e2cbc93b807f2c7e40fc14cc6cf0dae00fc7c884b9274e428c0368a93151e0a624efc6d513bd2abe80d8bd493bf1b5c55781511d9219447ff802922ce32fa4d3c9a7217a1934328859b0051269e0a78c3892df1e9c85848d38d3622b48208fba8d333e5431f8639027a1a6446940ff99a603fa402cf53191d19be340868b12dd0d464d39134858331e4272852706a22014382426d819618941368b391d2e49dcb22426d819618945b9803f16fa0cec16089f7123635941368b6d180a58fc5378b03041a3e1c002866f0e7a20e48248d77098233b414b8b748cdf2dcc5bb88ff1c890b0601f8b7d1eae032a136c03f16fa032c633826d0d160b04a4a89df15c909b6065826d0cda5912160cb7316d23e7c93f8ae484db2dcc01f8b7d01964e843458c670cde359448d833b007e2df457280d71f3e2da425b8625096601bc2e9807f1ede07e45a88e8b1ab6456419890a914de080c160816d04d93e7e26686071d1d19be01f8b7d018a19bc2e985fb0c521894572955516d13dbe19d803f16fa3dbc8558f9f029240841e84f6f9ede1b5ca514f9f867642ac0378ff5259a0a3c5728b0314de434c06b94729edf12dc5b4952516e13d26a6286d71e913d5e6d08cc110aa1b5c20d94c51e9315043358ee78ca21b540a84e8b86be0e8c6ad8ae49c9f02b47ab4491a39a0eb458d8afd1c9e3a2c2488b349d172b7c58f8e8b164221b459783050e5a21b4597803f164e2ca44338b330efa196c1d24eb98b66445a745c737140620e459185fb0c3e2c946488ea5166a57c44338b329c9f032457e8b1b16560eb458f8e4f0c4a2ca441c873d165e50bc59a886722bd393e58d8afd163e14cc1d68b2b041a2b7c590947f164a186c7258f6b107203343a4880910da05b459a8eb9164e55746ac449189223bbc6ec449181920eb456f8b1b163e14cc4268eb915fa285452e86e514062c846488613164a393c30d8f9f19a62cbc3d991eb0b661242727cadf109a3ae458f8afd1d16393c59792b310a53a2e58d8b1f0a66213475c8afd1d162caa621cc4318613a2e00e8b1a9bb321346ec4e4f875a1b0c7cf4e3da326553425c85d49bd705d40d34dd9963e2cac58d8533220136765d59539211135165bd8b4d17aa2c5c1798de8957721c455d4d2d903e2f72693cb0d16e23a8c87b8a9f0fed344e6aa8d0b9b3a420266ecb71000a4ea41f094991b8227d44f288e31eca31de31b83be973712946ec4a67a70618a41cb88771072566c39f80530d1a) (q (ReplayFast.packedGroup 6 0x1d246544d8983860df4088495792ae338e6c0810510e2363c96c4957820a36243e28748820b186c4ab810523f217d40d7919322dd04164ab8b1919c62bec5a7836d172201140828d91213e19d496f4d918982186c5c88afb0c2612942b985011bb6256c65780ad119e26540878113019a070c2f98b7d0cfe21dc7798be4820b13045c88afb0c26195484f8ddb094a0414056850112b6233c08981c316fa21dc6c0c6cf0449255e63089570caa3ebc84f4c618c3647e42fa81af1c79255e58c8ce315f62d3c1b6861b1722011430984c10f8a2f942d9850312a2256c6578c61119e26544ab84e709721754056810f019a17cc33f8ef29aef02dc2e942bb85761daa685c6d51a1534b60d492549a171b5c824807f066d339e68587fc97430f3c226844b0051268e07992de844b388496f8ba317ca079c063822517ae2e844d18b1909be03cc5c88bb31d3e32fe389955293472f5c0638be503ce1c544d18bb31d3e32fcaa98b90997f2f343148cbe934718a45f2887313462f3465fc82717ee2cd261cc68d2541268e5be8bd70e2a08e43148b9100a6268c5a791c31dca364452b8ff897432e8c1128bd703ce2f940638afb17424a845eb8be516321c545ef808b10e600145be837d179a1dbc2ff4ba189be03cc5c88bb31d3e36ea112cba310e60892189c0d501a23042112cbe5044a1cdc5c885b3179a1ce40298b190e0e031c5e08ad9149a2a545ef81e719ce209c4e189cb166a26c46d6808b0d1a3154858800515f609f413f852f174234b45d94225818e079c4398b7d17ca089426f91511be22e440288bb31d3e2bec2d981c3222e089c5a7422597ca2c64112900915f60c4c5c8862519424a82189c31316f92e865be8be511662e44189c72d19ce0abe61189ca844b2c645be8be5044a32a4950808b1006429478f8afb116647ac5c88c23127d08965d98e9f2542022c0e388ba83cf08940f382af17660c4c4338bb087c70f6476a4313844a478c157c313055e20ec4bc8c3907c62e8224fc49f2ba9245eb1f80c88dfb0e348e24313855e0c4c0f392c70d5f21bc996431386260abc5d08c391d8e4712189c3130d5e00fc1578917103e2ed45778e8316851abe1578465107621ea189c2af08ca20ec43d8ba1187207bc189845508ae00a48e0834d07c7280c064431398722e843d181ef1292013c11288650da632fc930831328221abc2fd862501120abc11286b508ca20ecaf283e310421bf265fc35d06ae1c0441a87f0855f2e8461c81e7197e0abc6bb88670192280c1c692c09af3127c9154d7783ce32fc157943518722e84501838d1e8532fe01f80c717d50abe15788671742089461c81e71d3e58044138b3510e63b1c04588bb95f618146c042af91762f743d4822524762efc0f38beb03de30e45d09311197e21bc5e58b4d104e2dec501835f0c4a2f2c56a8a9114922ccc763963f214a2be49138b171c820b547419117060a25cc4bd865d0cb2169c4ce8921112a23b4294847b055e397265fcbbf169a145499a8b331d8e21bc57c8e8316f52e861128cbf10ce479c0f78cbf10ce2e846bb8f13258135de5d08c391aee35e406488231be206845904d798f4622ec61c8cbf007e35dc0f78ba11af23ff40644d798c021a0432d901f1326264463388e50bc21774411881f0c760334260812f0e0a1b440f08b29016a02aa5d0c8bb174232fc01f8d77044a219c6bc8eb9971e2d3491d8af9244e3ae26bcccbf007e08dc45d8ba1197e35dc433803f24421804340901b1af2264a476c0d706d223b280dc60124713ff66f881a110462c9a7ddc5fb1ba62bb46978b6e9aef03245d08cbf03de30e48048051044e2a3c9a54c2386fa011439681c30c2616cc46689591b5a044c784910f015a308a65fcba1044a079c0f78b9117663eec7fe8d7720122bec43d80c7178232fc5e65009872e4a1a6bbc1e717223ff458c80531f762e845be8b4f20122bec3468d76a0130d9c45d872d060a08940f38bb30c0216cc0e1804501ae3f0c08880c711962fac6e4933d1a793ff67dd81e71722089445d85b317422df461c81ef1be2014457d81c3044e2d3c0eb8fc397663a7c88b42279f86089c1ca8d0506aa0afc50b4fbb83ce50d27d9c07f06650ea61d492869743079c5d04f378da61b4403f941e9e4f21bc5e64cbb90e64b0a112c1e7044a2e8643788d590e64b7a414cb751712443c579422583de23540648829174232ec61c81ef0f461b4436982250e0a1394745807f25853a2e30d8ddb191f51442ea42258da6186c38085f1279e25146ed85d5044a15cc02788b30971280650085d4974321ec414ccbb174230e445d81e703de20a4745838d0742219c5c88ceb2c02323ca1a4e8b90ce079c6bbce8b166920a67d98829023932ee0f383a32896219c9504ba19742079c4338bde987322ec0f38d771976219c61c4f1387464a1c0644cbb903e3d625a3c3a111ab32a406448d391b6247a45dc1e71975183e066812f0155079e46991d7168e2f8c0f38b490c1e2eb46488f368c1f21344698b4717c6031c7fa88bb2bde195c342860f11aa2d840458fba91ab475c4398db49177234c5a38be3018e3fd442681ef09fe1a1430781e716922f643dd87bd23ae04dc5668a41151232a48a8887306be013c1d68f13216e22cc04589f713f627f4b118005123636b444a8edb1476) (ReplayFast.packedGroup 6 0x2f943658995158a1c7c56040af955a340442681f1153a268c56887391be245445018a99157201446488d80811b07c454e89a315a2318c50d85fb10e62ab4680808f0126023455c8be50d96264c4cd8c67112a3c8ca6180cd0852328c552408d83e22a744d18ad1143617ec4388acd011a01d4039807100b2023c02a80571c32190c9f58ab1153212ac38f80af1f7a3be40894c639a0207c454e89a315a20244046808f06be0e841d583a7072a2a8454c8aad154a10a423c893b1192246c55b8345157203340798c63156a11c465b4d0193462b4456c8d0110ce2b52680cad913462b4471a886d1a0138d64d18ad103e22a741d08f429a03447c32d80c91a022ab44d18ad1223e07c454e87391be2280c6548a9900a22ae47418d81844e2a92680cad9134621bc5684be58d021a2c88f4ac59b922b147d34bc19dca0322562c7a70f5a2b243678ac492b7101c9714109819a04220f8cac103e2256a1bdc05310e61a320f8c37b15aa07c44338ad883e32b04038807300ae01d402a805903e228e41bd8ad510e22b343d687151f4e270464489c51aca343c6b88203154a34047338fce947b1eb467347f9a9a617d2124c4b30ba107c602b805900e201cc03a805527d6256c367805700b201c4039807500aa4fac5e081e503e209243908acd10e22f92124c05700ea0164039805500e228f404880931e3223d44e2881f15aa21c456681e70ede1fe20f8c05700ea0164039805500e21b3c51e93eb03e21c1c3988acd0ede207c56a80c7157a02444338ad904831a1471a41f186be015c02c807100e601d402a93eb0d9e20e42fd81f111f236b4758881f15aa031c4338abd0d0a2b620f8c35f00ae0164038807300ea01549f582490e42090456681f106322a82124c35f1782079411c8091011a092410186d30da207fc5098285016a319454c836d15492f065e08d809b47208455a4bc193462b445e083350746368a5e0cbc11b472a646d489a315a21b3c438808b20ee2b345548aad20e60df44e6889529863f0c6d15077880e4e3a839c05700ea0164039805500e228f43f381e70122024c3fd876f15813f0e1ec8407267e2ab27a6c5fb15b23ac434586c315710dee03a807300e2016402a8057103e4faa122c37308f507c60f88091011a09141b9837b155a21dc5684f4390462a82712c82315a9368e20e8da29b53015c02c807100e601d402a8be527d5368e6a08aa49b03015c02c807100e601d402a93eb1a03209c5504cd9904a2ad25f2c81f15a92f0606180c89347015c02c807100e601d402a881927d5256e40c8ad0860f3e9418347c5977639345d644df97d64ce412e4341a92602aa14cc0a5250508961cc8340814b029414c87c517ca03241128df10e7215fc50d90a715f645445a783a716fa21ec0e184df172216cc7e184f5a6423e447ae4225979a268c5eb80c90f8a08945f28299014a08e438492df09be21cc5c884f51e864c847c886512866052436b895b02a113d65d984cd17ca16cc3008b7d152a2b645e08e9f09ea46dc6dc81bd038625dc3d887af1e99268e06489a3014923561d580c31fe642e460285d51b52340214cc7c51b02235414c92a08a0319fc99b8e24853303243148afb16fa070c5eb86251722171466c861b0bf64b7c438829909eb2f0474f91b71b46140214cc0c925be21c41128625011618a42e28cd90bf63d0c36b84f50daa01fc2de85d7108e0a62836d59510f5408625285d89ffb4fcc2fc4ed781ea02aa608ca8d148a30426d9c4cd19490d8e1b18db2921b43f44868ed69e8700fc7a180c89ff346e445c8fdf1f9231627f1c4b321be17527d7c1fb066a3d1e36a807e9e872f3433693169e8305441ea4f13a6c63c0c3284e7d837e034448841699076101c971801f02d139766098c79035e03e2157c61924b23e0c2ea8a57009e01fc03784dd055d38f69d580aa9bfb23840e4864a9b771754671c6d509711f360c281810f9a151c0554c398cda212a43cc85110f2214a4f0d4b70f8210ac6fe4801a0be207c40048ff8d0a2eea45dcaf516ee2d246998bac90f348447f0401d96062ce45b988ff0039143628681248a4b2c4c57a8b491e822eb2052cbcd014a4a7a27dc4c10a4904166fb83ff05221b541ea86d7014e1752052c105014a21e446a84fa90f33b1c3e2927889f7029427d8d8f1b0113ee08280a51d8e21e43678e7c814b23545be8bd7020a2c6427d8b4f06ce029445d8afb13c2432c7a38f1f12362fac49d887123d62f924f0c08b25bd255e82482969177187c1d185c717ee0322052d2df0192041431284fb11aa2f5c438808b014a0f644f0487995f62ecc5a78b7d1d3e02c445d808b17d513ee46a8105071a13ec5f58f0b26b913ee438947704490abe2b78520822f03ec142410591aa4b7c5be8fe3166a255c57d8b91020a2c644388be5044a2f3436f8e9f022e1b3c27d411797222c645f28b7d179a1b7c33f872d0cda0abc325876d1f22045a157cb9116322df415788789747174c2e880c112b730748d444fb974613ec5eb4957819223540298c38820b014c0828e21174604b4950410581922c645c88afb008a184c30d81050bea47e4066867f11aa2df40e18d891192264c3e2850192a62f92082c10516322e4457d80450c2613044ab84a519c62f5c7b5871b019a14044ad88cf1b122df41c888771b23))) (q (q (ReplayFast.packedGroup 6 0xc2a53ec055187d29e60198055295d29d601980551d6929c6019805520810fb602a83ec832300cc0c841eb806601540f54a6d80aa00cc7eb4a6980aa3fb2532c0331e1d10ce01980550865298602a80331d6d071601981c494bb00cc749400980660022442c0331109296602a80331d9922260198888910300cc4404a558066015460748b18066015445848ad80aa00cc45640038066015400148a78066015445340778066015403b488d80aa2232454c0551151018602a8060914b015445248a380aa228a450c055114128f602a8ee0943700cc02a8d1693470154622426d8cde09b246ed64511ba479a4ccc66d297626647bf48dd99225672457cc9115bd21061b6858a8cdf19bc5b6470ba93a2f3c3898b888de30fe4961467d9ace5492321cb6919222b9a2fecd6518ce3e7ca928aee8bcf17ec30690b9148d177e46e8ee9161915fe0d4924c8a3f0d64420835481b3475c06c8bac8a27207ca8241f19a920d520a0c7410a3d04766448c211982432a039cbf317c22f4c58a8be916961eb4106842f230d00e668a86851fe900de3948d3e806b0ff43bb4033828200cc503811d14ea00d401c8037152a00fc53c86810bcd00de0198a07023a286c53a4033806629a4437803314d207c4540857f14da00dc52e839d140601cc5384037806629a401b80c880e700cc534887310422a4201bc11d14ea2a5434581f1150215fc5368737006e00e443b8625075221cc33e8a5500e62982019c8c50afe29b408e8a7503e22a0401b80350a2629840198a551d8e29741b08347123627dc2ef8c811529177e43388ae806700cc01a81c306d2181408845138bbe29c423288c503e22a042bf8a6d0e6e047453a8033006a17f43218a5d1d8e0e3452a8d8914b2127c836808b0a25190e2ef8a71118a15fc53681f1150200d4897894914a9177e46281f1150215fc5368737023a29d4019803523ea402452c8a550c0a36222bfc11d14ea18042ef8a95023a29d43458039023a29d401a85e512ee32bc54e84f30afd177e54e84f3023a29d401a8039007e29e434086010bbe25dc657857f9d661c7c53e411d83e22a04542811d0cc629e208eca8510e629a44338a9510e207c454080350d0a1c2c3218a6d0e6e35d4378927914ba27c4530857f23f622cc08e46f18c8629b45428867152a1a144398a6903e22a0401a91a71d8e1bc45304643950a21cc5348867152a21c45448a7d03e22a0401b80330e3e268c52a91a70c86298452c83671ab231246ae49a3950a219c54a868510e629a44388a8914fa1b7c4128a5901e629c2385ca7d0c36209453841298e6e587409446f193e229720f8c14103e229d401b8033007229f43788a950e16268c544881f0e12343c54889ab135a21cc4ac88fb124229a493590ef14b22984079839514e238646e18a6c93471c2c43888af90462a42385ca7d14ba268c3788a9514fa00dc40f87ad1a1e2a446208873011627e45348dc114c91bc653e8867115d07c654c81f1152a1bc44368a3d15111bc63788a9883e32a640f886f18e162a320f8c03903e229e401a86950bce25dc62086f1153b2a244388a84953307c453c8037006a00e43408fef0bcd07c60f8814182822a32385c70b14f92a16548881f14f928f63848a7c83e31b94065803f152a07c401b80390d1628f44bb897b18ce3104490899313ee33b454286f115122a6452a8d070c0a106c54e8a6110ee29a47bb81c3000a1b1c32a89de953b00fc54a8037006a00e4721915914ba3d240024a99a012298443b8c8114d11bc601b80390f5a1bc251ec03f152a286e34580350072179a0f8c141151a29f40f889a3951221c4457c81f152107c601c80370e0e1bb44d588d912b207c452e8141151a1b9401a88af1fe2179c302868114aa29e41d191be915f29b43008eb283e3209c53e4141903229f2057c389244a49841994093974e2bbc6928b428123114c1e883cf028230741488c191095023e042808717424532046cbbb10e22ef203ac9630a6901ce3028e4280e32efc5bd8b4d15f23a0c5d8402180aa00847c5804a80b301540108033115d01566d4808d13462b440f88a9d0192024455e8873018e19b402a8a9924fe18a42088f7f1746015e36b80b680ab023c55c89a315a202440648be510e62ab488f8871159a01c4039805700ea015402c808d147207c454e860519223ac45528995158a47d43898ab08123268c5688871159a01c4039805700ea015402c808d1472024c56c80910e122b02049c9a310ce2b42048c08f157201c4039805700ea015402c808d147202440498a3c811f36a40f88a9d13462b4403a807300e2016402a805701e633649f5408d9a0221340f88a9d13462b4439c808f157202345508c9312c22b347a68be5131e32246a986cf159102360468e24811f023456a81f1153a268c5688739011e2ab41d38ca91b45023e0468ad503e22a744d18ad10e72023c6498f42811f1194680884d13462b4430d906c811b34040f88a9d13462b44048807500e601c402c808f00aa015c4388acd18c621cc50d8aad0bf602bc55a808d1542022c5548423196e2ae470c913b0c864fac5588aa5153212ac38f83691f7a405423c4cb7811e024c5f28e611a0d02364d18ad110e2318c0f88a9d10e602bc55a8a1b0bf62ab45668d01011e024c04683751532570c3118ab11572) (ReplayFast.packedGroup 6 0x27ec6d689f511ca211c60e8ba702d2155c7b0812f016510ce5ad8855191a4ea483e8b42854b05740b4853512c623f4030843320aa27d44fd88e31b5a22dc1e282a5077d22de09786370167061c0da858e8147213440c8b5b174e005c51a91c702d22074298852f0a5a028c45b8cf310ea05745b893a90c2e2fbc47b83dd054e35bc4fb89f511422bbc48d88e3173e1cbc5a1813914ea0dac7c3820f1159028e0b4852d0a5e14c43a7884d10322d6c5d380170eda28d440e80c90b8a2f1cb008d5313ee27d447188e51362312c3ac8a1b04fe0a0431b88e10202197445088a50e5e220445e80b3014523865d38a3515de182418980129137213440c8ba70eda28d48e381690192030c0628aef0c1230746798bc5178e5804298852f1aa6004c4fa89b10eb209fc14083128eab032406194d90bae0cdc9989083058e006c0fe472f914229841e2827f050222b406d88808c2f20645ad8b711eee27d447288e3275228d40b48755077a18dc50d42a782d214b4297881916b628d45b893a90702070c47b89f713ea27ec4fe8ce111c636b444a882f0d8e1b2c23a84790c6e0f7440387f3078a242c4b4827f06121cbc2da4017a38e05a431888191056032442594bb080e2dc400b86331d5e497c00c8aef170a185c1c0905f10d22f1c6238daf221d005e40c91c70192212c2038b71297624c45ad882b002e35fc9d4928310d20d0415347e18c4e1762234c82b18ce3384829882f019a0f0e5f99225189d0a9e40c8ba7083615441ec91c7105614ac06485e7054e536425b8aef0bae15e40e1832d0b4e1b2c44d8356854f20ac8e385e710322e9c5e38421083e106c0b480c9170a311ca3a85b3094a1f844948981132627147b1901f0d9618dc23483c31a7a1ff4153858927d51f864aa8ce11b8a20bc5e1835f24563cda1a0cbc71056497c5778a6303860e0400c8b85188e36bc79f4019896e3e0a00bc1690c62005c40c91c70192212c2038b71081e0f644988b5b146a20ac2958341179a3ddc3aa89f50c6e238c47283bd04ee286c5e286d70daa01fc055801924ce21f21a0c1690c62005c40c91c71096101c5b883d9297624c45ad886910322f1c8e3882b0a5603243f084b5096e2e146238611101a2bbc06188e1105e0d7c1bf836b066a2c345a181f7068123860b489d313b6238c6d683bf0c6e362a406c1c3070234646e747e1a38e206406485d10bae15e42fd80c30b4e2bbc0e183811ede11d200cc0c900fe174c05585fb22b600f48ab80a8802f20648e380c91096101c5b8840f07b252ec4988b5b105604bc0ab80170032069c04281ab035201fc2e985d70bf612dc3aa928310d2311c37f8b431afe0dac1df8f17105d1bfe1ab886506ba0e2437f823282d3206429580c924da05a47db803f0cda30e4325865107b219fc09791c7179a24c4203875596b62dc49d483bf1dfa3dda2d8c4231e0105a69368819176a0324295866d0ca204bc325867f11c200fc40c91c7146a2f3442381690f2e1e5443a8cf30f16133c40689050fba2dc40a48bc50bf62d6c9d48f7713ee27d448d8c6719c2238c1e282770eaa09fc14085b11686116c1b58cd1234a080c17a8f9700522e9cae3857b185e037424a8ad48b6317ec19b833306be0e24417906b0da61c620b4c0c9103200fc5e6852b0cda192c33f881710562f1c0b4806d0f2215d438e8bc52c021f846a983ef90fa27d421c89b122a505a640c8bc70192471c01f8bcd146a14ac3368651025e192c33f881d102e20ac43e846502d20b1c03789050fba05740a485fb20fa2d6c5a1842f191a27d44fd88e31b5a0f141df82a507de24cc45485b10aae1b120b4c66d105605a40629030911f054478947cd83ce1f323e8c089071e110c44745c38b8600a2378c1f7044918265778609174d19168dc866b0c8a0fe41f4951900fd194e38387d10bbd0b8621c83f1070e4b8c1e7835505d239d20a7c085029e0b8400d86f12bca06c4251865285933e5c16491f88de31b5417045c3889a579221ec11f02321752170c14f007e0b842e1864d290a19b47ef8291087a1bc404745c385c206c40d788b90b862382170c08705c206c40a783d703c605623e6cfc717b5170e0a783d11fbe15042e187cd00dd2ac61ac835704062ac2608cbaf27d21a0401f8bbc981f2ebc5228af7148e0c4c8014be5838206f4ab088a0974732445b840b181622dba56dc7ad1a063bca56cc4950b0a01d6030807495ab22244584ad19d8a2ea2566c32f065a09d2321c64317012b264138bc292830f9c4a04ab18836461a185c23910c641143d68ab085530aa41854ac591022282560cbc710e22f2a55ec8ad11412ae65e18b71161a3e3c5944ab5970e2ea45db8af101ae181c0094ab1841a461202ac05518212ab602a8e7c8d330154754403380aa00cc34c431380660154189455d806601542ae48ed80aa00cc47642ff80aa00cc17f4aa980aa00cc7ca4aa58066015493a4aa180aa00cc934480780aa201a305c0330c152a7602a8daa842300cc108413f8066015409f41ed80aa00cc0f647c380aa00cc3e1403180aa00cc0184a9980aa453a10cc03300aa08620f9c05503e52576019895c952b00cc74a46a580aa00cc3524a918066015460d4a8d80aa555a544c03300aa5782488c0551221221e02a8886950b00cca764a818066015456d430b8066)) (q (ReplayFast.packedGroup 6 0x19d47f586770caa05a4318882b16e20a9c33f858720be1a1c209846b02d6030c825861d0be217cc24c8a0b275505ae40c8b71161a0dfc5e38ea3019220ac2098a35103a205c5778a63038612fc417841b13b2276c4ee88651b9223346d68c23112a1e8c3fb86cd170a13b42ac86190c160fb40b593bd0be511ae40c80c9238e08e492e81fb15de298c9ed8381038620bc5a189db13ba23346d68895221e10945c288ad0c3222742f983370096393a153c81916e22f1c318882b01920a9c941846b15de36c4209c413189d11ae06491c7103220ac061904b24ba2c34627837f067e2e1407684b3010a260c19b815703ba38f219fcd8b0c2236ba153c82b109a21f213cc8190192005c8e386751fd637dc32a81690c6214ac3f38869179a417c43a8b7101662f141218b5b1eee27dc4fd891b1b5a034c06480c316b60cfc13c8d85266254143f642798192117c22d8ad31bde03dc36785f30bf218643704243848642ec8fb40b390322dc415091c702d20324297852d0166090c6e58679207a1a6c3bb88e527d62bbc5318991037d090e40c91c7019227d44fd88e51b5a18ec09783e90186034e5778a631ae502ce0b4852d10322dc451a881716b6185c7bb83df13ea228403088e5136226ec31d8a1b0f12028e09c8a710eb1005e0b48631002e028c05988751032471c43580c924be417c5318819238e21ac5e68bc7080e1db406480d3168641f497180c5058e30740378bc52c0200646a98b8513f2372401b40d39032471c4358bcd178e032492f8aef10560dc406988550e2227dc5e18ce108d5034e40c91c70192497c577837110d62f345e3876d1056106c2178b5b198e42cca4589050c322e14623882f13b2372401b87611e2902ce40c91c70192028c92f8aef002e1db40b48b710166090c5a182a704f220b453180d30836191c85982bd0ec21e72069c1c310322f1c1c08a351056032425f8b0d082636c4417865d13b227444ed89dd1b9230846d68895068a408c365847508f2034c1558a5c88271c1c6238bf324ae13943ec8412905b20645b882a7178e090c5a180b3238e0324051925f179a10a463f89f713f627f46708dad112a2bbc1c08a6303864d6c41742a79032090c5a180b3238e0324051925f15de2dc41c08017146a05a440e8817105633cc3c5886902ba2f145318bcd0a5a070c1538429076a404c23a84790ff70aac1f642438166471c06480a3002e090c1a0ccf3018a174c2eb86192189090e40c8b71048620ac43e4243a38e032492f876d103220ac4348bc7048625143568861243655bcabe8b0d009e1d1c6438b850c322d642e987f100fe17bc03c42439032471c064925f15de0e044158bc714c6070c1218619170a311c6e789d51e7d09e640c80c90682471a121c819238e032492f8aef0ba617c42f980ad018a13040669261183a04345e18bf11eb226a446540b390322dc40b48631103202cc434905e816720640b486330cfe471c06480a324be2bbc1c08017178e02cc30c8c130ba62f0c5f880c5183a2f141218a63105d090e4ec8c41227e3632059c819178e471c064925f15de0e044158b85188e373c13c89da814705a431888191d5e20645d38017238e05a4318882b0192028c1fe80b310ea21ac9678bef178e2f34577824316860dc406b82d5002623644f489db178611ae41783c39ee6313a121c3fd07f641f4920843925c6307484b9005216502ce05191c707fa20645d380170eda05a44158b7108d62f1c1e1928317de02cc3fd8aef04862d0c7e98d09089e1ad41ab835d071238dc1748e530d9e08ca121c1c306d6035c16a911712f623642d988cf1242276c0888a6d068e46cc44e824300951fee1fe8754878711ac40c8b71238e0ff43aa8819178e2e9c8e3882b15de18246ca8b430fe6214400989f7019a33841e191b28fe721344f48f150fdb1b3c5e1446ba38e0ff440c8ba701921e546798869148603145e6847f08d62bbc5d18b430fd70e244a7446b8eaa471a051c819238e20ac051928310d62dc45ad8ba7002e1db451a81690192211c4348bef178e02cc3f6893b1302264c4d989c508d63d8c3f980ad018603142a985b315de30741c081c30ff62f144bd88d9119e276c08987eb2366312c39580208fdb20645e38b71174e471c0648c6719c2414c06687ed29b22bbc054838108d11fb65e3882b170a311c6868c87105e2f0c586836b244a2d0a235c819174e2f1c0598b7116b628d48e381691056032449d8981132627147b187f30aa616cc5c287ed08d6274450390c30ff71a5c1c081c3150220b23f6c8190b662e145b88a35238e1fb43fd8aef0702070c416c4790c1611ea3fdd4d901911fce5e38a350d8a1b2c32c81b5038606f45778a810ffe311c8718c4e8fd716cc3f58b852366430a235c81916b605a44c08f63138a264c4948ba7178e02cc5b88a35238e20ac3fd855308d61fdc5f98c4f015e4cc4054446b8fe62a044178421027211ac1df47fb8d8a1b2c3fd8659054b06f454040b390322dc48e380c90b1216142be85dd12ee319c6e48993006e1fec3658b851d4606d40e190e315dd028e40c8b5b174e005c3b68a35238e226c0518bc50f1630744238bc7086627dc4fc8c671b9202cc45b82a50b1216142be85dd105a1fd245bc819174e12545f785dc816720648e3801716b6226c0518bc50866) (ReplayFast.packedGroup 6 0x2f8226dc4690582101c4268baf01ca2bdc43a8bf30f9a291c057900301ae2d2a160c875188d05fe00b843508d22f240bf8be110d24a0c1608b8d0e4e1c3458a84db17a519164038a5489b710d4064925d00a2005c57b8b8d10d22914191883b0e0e14ac43a821515062de40e184db1696389c1b48c7f13ee27ec4fe891b1b5a225421b83430d8e3ce47ad847908ea0b440b78a55100e1fea26dd22b244a02bc07b838927aa34aa160c43508d2032400b817f17c221a49418bc90e0e186426d8b150e1e2f4c6098c79035e1f2c84d8f37009e21d416083b089b710d400b84db17a6005c064852b02c6085633f86851aa22ef20b1c01717c2032430c8413018a33cc0b180192975058e00b80c924ba2bdc5f0887516f2070c4348a450caa19b46fb8849177a0a840fd93db1696389c1b48c9d18fe144447289fb13fa085431d8dad112a1a6c0b184748827104c06444db8192186463c926108273dfc2e985d51bee21240fd912282ff032423487e7189e104c0bf8bf30c3231e493085d30cea020c43e446990761c1c0648871011621cc002846901e6186c654880310ce334c3b28ca106be029493c842309b6293c2928ac118ba2c32292c5250e4228ba292cb130e1e2f42234c70710e6032443884690a4a1894314913719a6014443380a50b5a191438f8b77175a2f446488227169119165b48b81170e32441138b3a8b5b2b9c38f91d68a4b11a404580050e0e21cc43888671072324c65080a507461d942d685251d5a475a2d6cb090e422eb2292c5ad2392181429245ad8e42324457f44698e0e21cc41d8ac1174e11a44338839192632845e683a31d5a14de5d18b4288d321cc5b880c910762b0404580050bf618943148b8515de16cc0e18867179a1a2c7308f76886b1c1c0648469103e4b4c9618787168613941d0963f192632a49438b850bf6479c57781bb10ee21b45d18bcc8377207c9698bc70b661914793868b1b7a355c88b8c670376264c4fb85ad220e441421a85370f1323f452a44e5903e1e1c5a192d325862c343c4839d07462bbc2728bc719a61c545e19279103b479c322c87b007e297c40b44e5903e4b0c969878907462bbc1ce8b7106be2c343c38b430e0e032408d8bc3046a0834312886d179a2e8c2148cd119d22e9c48d89891276255c4de411b903e0e8c577839d16e242945868b430192046c40b8ba70c361b444368bcd103a304c2728c791cba19fc0d78e99279e4c6435b8ddb0c8a001240ec81f01920e741d18aef0236205c5d386d300fe3a2a40bcb7117463a0c052803f17691e2638380c91072189411a831919a51e1e96992c30e0e03241c68ca1195218948f38787046a363c6694787903e03243838ca10c4a2e14804805115de17ec1c68ca90e5e2f1c3898bc3090a089a397c81f071a03244b0887710da2f0c5b88bcd099a070c95c9537194a369c20d93a9178a3d245da43459326264463388e50bc2183c31d405586860d14102820901ba037c02a4725a46a19ea34dc1c31cf61b1c2a9857d0c26228c53c46478c2e1cb49108b808c2f2bd45d68bbb24322d222c4caf1176e48645a2458796d21cb45bb45119ab235a46684469802e2f9c2348bd501924b0c5e587090e1a1c3ca278b8f162e18947824469802e2f9c06492c3179611a43128b8f0e4e1c7c58b8961289d11a69618707214e328441c8e4107460e74a27843390da24d21e9c5db1d71005e40b8819002e2f2a1b7ce510a2109e645e88a4848711541e94211a94a20bc6db87291625083e2d9872913f227ec6e48dad0fea0ab46c58edb0f0e197403089ba807318c4342803910a1064e58c88f71601061e2968c4b143618dc397416b8b1216146dc4169938a264c3948f3f054a34f2060d4cf166902ce0608186802f05a43188819105603248e38a35002e195433a8df71fd60a840b58ba71d5e2fbc1088b7104f2030c0598bc7032626044c9863b1ada163c82c86c5025e2e140da81c114ba438c3bb8b0d189e2fec1f48b43041220bc6bf8c24832720640598bc704f2032400b821116e205ac5f781690c623abc5d391c70cea3fac32a882b19c2064c47289911ada163c5c281b521c61ddc6278bfb105d064e40c816b174e032400b8bef02d218c47578c670bc2177424a85851236471c13c80c3020208445b88df7054219d47f586550c7604bc79783e916b63d8c0c9852d178a1b3c99887770e49064e0c98a3514ea4fac45088c101c20dac1078de68167471c06482790186206400b821116e205ac5f781690c623abc5d38df7054219d47f58655146a1f9c4348bcd01662f141218b5b08663b3c4fb89f50aa615f463388e50bba3d8c24a807484f32064064801704222dc40b58bef02d218c47578ba7238e19d47f5865515de034c1c08e83132626444c78b4311ca322413c8869179a40f447b8b5a84f311a45e342118192005c40c816b17de05a43188eaf1bee0a848e386750caa28d44158875178e09e4577886b04222f3213cc0c9002e471c33a8feb259d05ae40c80c9002e37dc15086750caa471c0b48631105609e45e3816b08d621ac5e685870186499492e907d170a311c5868b4306de0cfa2c3c819178e28d48e3882b01922bbc53182118422020c5868c4f1a7108464e889db191236b433c81bf042111ae435905e82d7206413c8bc70192005c6fb82a1238e)))) (q (q (ReplayFast.packedGroup 6 0x3d740528e9f176a1fcc67388510b4e16cc4fb8b8518ce38e2307cb4316722d245708aff1c661b7c59d434d976a273c5a1413f827e2c7a057c01726e6032496986d30da21b3c03f88af069a005c36980c90da201fc9698b7900aa047c057815982b20d1657b8baf019201fc7f5833703fa41ac1188c390caa2ef46088a4706890566064867502b102be06492d3023e0d3436986d100fe37ec05781fb1fd637dc0acc5d70ba612dc316411f8da21b4c1c5949319463cda02ac01716f22ebc3678bdb0da60324368807f16960564608811f16c60ff47f98de126620d7c58a81fd21d641ac41b83d51e82212c20d812f00a9047e00b80c918222d2c5d786cf17b61b4c368807f083a047c097860f1a360cdc998835f162a41ac4258c3900ab19545de85310a5e18ec46980548c1f005c5a5841d019230445d78bc9148a00cc1ec8feb077e154433a8929125624b447185e729b2319c6e488db1b5a27d42ee8b8d1fee2fa401f8869177a2f847b1876f0d49047e20e8017019230445d786cf17b61b4c368807f0a56291405580cd023e0f647f586752306179c5de85e112e6319c4718c7714b1047e06680170d9e2f6c36980c90da201fc5e48a451a360cdc998835f023e2c540fe8d310ba63dfc53982a1123219545de88e50a6214b453a863a82b3005c5bc86cf0da60324368807f0e0202ac07e81ad02b2183c5b14701802e2de436980c90da201fc3078b6307fa05146f08d1b076207ec6fb806f2356212a307c01715ee2d2c5d78d33123e23646088a471aad0d3636980c90da201fc367852b25a6005c4578b79069a175c2e9861d0c322bdc25c90c5038601ac425893107b22d8c3808b4b083a0da423a893b1272246c471860f1a611c0636886d301ea02ac3808157007e3c6c847887c869b032436986d100fe19d433686771bee3fac68d8337057207ec45b83b101ea02ac380815721662e847e9834d09d23eb443e47018da61b4407a81a903560d7438085f8916f1b4436980c920964eac78e90c8915f005c5ed852b17922914064840710ea40c483e8cc517c20e640fe90eb20d601b41188c3910d619542408bbd17d242cc01c87cd042a2d8c4fa88e513621d9650d8c54886b0d9c00b8b8d175e30448ae8c810afa27dc48d8c6708691c9e00b8b4b17d214ac5bc8e27156e246c4fb8c7f20aa19fc3258bbc8d3b03246fb88491415161e5a58be9109624c42038cc116f2389c4fb83671236319c34e8435898a0152146c0c9051a37da1a2c3451ae50f969cb8c96827f2c6c4578b24816700142118f6d2495028e2c38b02806710d441d8707002e14ac06480a326e621c409f8ac1165205fc6698b0d19d6189438a886710722f0c052887306be1d9475187270202289c01980e9174d00ce214883b158228d4064868b190227c46b589f713ea27f406e80df040a082463388e5112a3a9c7bc894108f211cc2ee8005036a0f641f286c1237a2ed4019863b178a04bca688df70166007a393c87102fe0324669862510e61d9443380a5027e20ec5608b0d0e2a2f0c5948a35009e2bbc7ae88b3176a3abc8f286050fe642044fd89fd1b5a2254542417f819204fc41d8ac101e647940bf8b850e2616cc5e18df10da62bbc02888d7168621cc234cb711746070c0529117007e3aba0bfc0c90c4a3a5cae1886716862bbc4398ba3014904fe0648871104e2cbc38f872116422bf43128e972b8603cc433917916362b7c8f280a519222c7a051c4350e0e005c0648469179205fc5d780a317d200fc4348bbd17c2311c5f98a7b189e1c7c435813f1af22d2ca6c83c3802e2ebc57b80d716f20da46088a4703860b5488b897b0afa233c4908a6d1f8104fe5bc80c90caa19d47f580af0f0e2d2c7418af6814710d4234801702fe2ebc5e48a450a5603241e18b79027e2c54627870f0e4e2f845e98b8d0ff622dc32a866d0cee37dc5de82a11822028c4708b631eee27d44fd89fd11ca36b444a8f631216525457b490b92fe1a6a470c017177a3fac06488bd025e472c31d88e513ea341c20d8b1d106d22f606486dbaa322c741f440a382fe005c21a8469019222dc60883c31bee0a8409f8c4f17c219b45de86550a562f2458a8727171a1fec7f5870f17a62de45d786db148a173c89190eb0d9e2f6c29680a316c642cc1f4841b025e3a7468340a39eee27d447289b11ec618ec50d80a3114122de21a80c90a56005c234813f189e2f845e48b150e4e2e343fd8feb0e1e2f4c42580c90f2e33cc06283370da607f23fdc6750f2a12dca5e413f802e10d423483c302fe1fec1ec83fd1fd62d8c2a888b7002e2bdc5bc8423175e29146088a470386341c34f89f713ea27ec63388e31b5a17741df86c7092a18dc0b2813e916f03240618b79084619d45d785e70bae304425a8d0713ee27d487a8c6711c607dc2f0860f8c1e0efa3fdc017086a11a41e18b7902fe2ebc5e480c90ff6136c00b8baf086a2bdc4168b8d0e1a2f4c0578c91169520b600b852b019220b46488b4b07124e4c1998df7018a173467994bd00dd20b6064882d19222d2c44dc389272637dc425482d81921e5c6798df7143d1fee2348b7917e602bc5a5878719222bda3c3c0c909b7030c99843c3886a11a400b817f07862ef426d88750d9e2fca1e1c40708d2032461c887517c20f0c5f944db88d218c426d8c4f10ea) (q (ReplayFast.packedGroup 6 0x18ec09788bc822320fc0ad83fd0bb6005c26c8af701922d2c08886550cea19b46fb8bbd18220b544b988e50c7604bc36d4111802e13645a5883f02b60ff414785db15ee2f24057893127de1db45f0811110d63dcc5f48c11162a355c1b6897b18ce24844fb8c33220a106c5ed90b3182e522c3c890eb0fba4d52088c01716962bdc393801715ee2de41b48be10bb600cc06485c5007e2ef460882d5038625cc4bd9117133a233c490857d0b6604445368347078608f44a384930dc5056e2ed801709b22bdc295883f16c611340ad869d1695223e00b8b4b16c6176c57b869d982243fc5bc886b1c5915fe4358be882b7005c26c852b107e11345de828f0bb62bdc05780c90dee15fc32a86751bee3fac608905318ce264ca96815b06aa0e1c6b98b788aff1a749159225035a15fa34ec0af0dee056c1ae80c924c2174a2bfc0c901f645ac1a2c07f0ba5056e00b84d9107e14ac22680af01921bdc0ad8345069e3cda0adc6b5244a0d741ac815b070e2de2226c0c90cda50ca147c5db002e136457b883f015e032406680d716961bdc912835d06b20e1c5bc828f089a0d140d4815b25fe3dfa1a2c0c90da61b4403f80aa82b706a42bf815702b601ac1a2444d8836005c26c8b15107e2f2405783fd07aa113c2268be9053e1a745f08e690d9e2f6a34ec0c9212e4fbc33a86770d3a05541a2429f819219b499086cf0da61b44447428f802e13641c38b7908362c5441f8bc9015e032487582eb053e0ff46f0844f018a2fa41478df727de007c5f08e6917b50a3e064828f16390a7e36786d3053d20fe26c92d28ecb02948f380050eca207c57c8b8f257a181c83c476595de2c345a18b8525723b7226cc0af0e72032479b8469906602ba193cba70b6611a20ddc81f170a2dc45868aef107e0322057c033015e0c9c4ea81bb10723284853835f073a42941d184d9289e242c57c88f924f21d9401f86cf2ba123e658b8b7b1796513c5c780c9242a308c4e588f91af61b74561490ba89e032440f8aef161a2dc440e9279170a20fe61185b3139624fc6bd883f09d9207640f8b43103a2bba3b2d1e717962c5c57c8b4d01ae2dec5df8a49006601c491d92270c0a0b5432e911712e625ec2d3857d133a233c49085291b120d1c53684a5047a2a7437144d987460e748538ca1023610ca0ddc0af064e275426c83190192189431480510c36479c2fd87650b9a2a1443d8ab703762be45a692bd1aae319c4fb86cf121506ee40f8b8515de06ec5a14ab78da612149944a8589b20c64a2780c90c4a18a4028803f10de29e43548a09151d136606486290c3618942fd839d071a0e8453d811b0cc200fc26c4a7b871a0e74a278a7914e700fc43d4765819202bc312862900a227541938319289e29cc3b2803f10de29e43548a0894f3032430d91e70c5218941e9881f14be2bbc40b8b428ecb2754057831901920c9c43d876514b70fc468d4765815e032430d89d514e61894369862900a20c64193887b14f23a7c24280a5289e479c2fd8033000a1b44367807f03ce4c4468a85d713ee27d44fc8655133e319c47289b11b92009c2f08cef293a296c3b28bca94f30c644954a7393aa3cdc06449d5864e4b0a485c1e70bbb21440524327815e032419385dd12162752530cb2f104e2b0252ccd9f0d560d3416a8e5e945f03244eac9bb139f4794355886710e6029409f8827137b2e8c57749bb81e632a44abc8730759242e06480af0bba0c9c1d4928710ce0d7c0528957131a19b46cf86851215263606486290ba604642fa84e70da602da4abc0c9015e0ea443380a5250e0d7c2ee832723ca1a2c485493390960b2c6fb490b814a03246f886290d5621c436986d10d9e02dc0ff80c7216e174c4fb89f50caa37dc424884512362394485800507ca367c31d812f2c1a455c055490b9d7a0334055812f0c76367a2eec0af019217741d192868bbb02bc045800510e60c9c06488710066242c02789570c4a49e443386630da6029478f8e9f12661b4436790b722ea01fc4fb89fb098217542e9899f1236319c6d684a50caa212445d833703ca17744c6834d0c0a55b4371498d974e26345b645dd8bba3efa4abc90b12ae02ba4d9d1c9175926a62d991151a7d25a64fb89f91236372469f88ba92af032436986d11e6e01fc4ab8675097220d42ea4957819220d42e949338192021c07e86d30da21b3c03f80ab02ae19dc22e490b815e21c4485892b8d9e075a485c0af10e20324b1f887301160c9c4338c9301e6242a494c66d1bf9242e78f80a50bf6001400b80c91d3e330405489f713ea27ec48d8c6711c623944d88dad11763eec7b188e11ade177462f8585092a1b3c0f38de3030e3152470caeb16da34bc5c04327815e21c4064900910e60c9c547963f11b301441134327815e1b4c43980c9201221c441d852b116e013c19388b30c36219c7ae80a511a6209c5608b7115de2c345c28c2313961fcc6eb48d396522cbc58f8adf15fa2c8459386850dbd0c9e06480af20121b4c45b887310e200cc29591e5064e2ca45978b1f1d4a2b7c57e86df164218944338f5d014a2c9c36781e72aa2344a45bc8d723ea0142193c0c91076209c560887316e240245778871161a1c043128b85184623e449f8ac3064e13b2380c87310762b0475180c92012013c8f28aef0c0a21c4019852b10ce) (ReplayFast.packedGroup 6 0x19546fb82a10afe005c96980c910ea2f845e48081177a01545e98a45006614ac3d6821510a227dc4fa89f91aca23946e48d7113ae3e4c31d8f07169612540978a7524822d8a0f9c01725a6056443a8be1080e2c54435884b17d207cc5a5894f12b5056600b8b15051a056443e80c925a6096c4258341051d096e00b8be916f24b4c0408bbd00aa291429580c907b20ff45b18423042a23dc4fb89f51236238c4729513077e0ef4097863714362f6c36b86d510fa01fc76b828e82b3005c06492d310d22f841468b79162a2f2402a8bd30066056412d8bdb0ede1e9401d89c5138627344cf89b1112a315413b83b901862bdc1be8ed50bfe0f647e98b62877300cc00b80c90bae129437181e508c60cdc1f18af684b72c5496980c90dae1b5403f85d714260e2c57b825b07b23fac76a84b7127e308c5c6425b909641ac19b4159851a005c5bc8b1500aa2f4c0648b4b04b608343d2815917b60ec436b86d518e50a3600b8b79162a4b4c02a8bd3006614ac06486751bee3fac1f7886917c20c141468b4b23aa079487582c70d121e8c3d2876b17b50a3600b80c925a621a45f086751fd6195458a8081177a01545e9852b0eee2bdc0e18e45171a12241468c110d8e26444cd88e5112a18ec76a91eb025e0ee46848b62851b4b4c06486751fd61ddc02788690c320a32244d2d3019219d47f58777009e21a42fd8a47051b0a342e7848908d31ab48b1428d819219d47f58df7066e0a342ea81f921d612cc07a86d90be621743b543ef802e03249698df7054219d47f5865516f22c540408bbd00aa2f4c52280330a562fa410a83ef08d22bdc02781c306fa39ec36385a70aa617ec5238a83086a2d2c26c8bdb0a621edc7fd889313ee27d41038d6511ca1ba431d84c1025e29d483883e916c5136606486d70daa01fc07a93cb015617cc27081ab0d6d11a606487771fe62d2c1af8435841a14421f7c991131e2394644903d1eee2d8a147c01716f22fa40408bbd175e1a545e492d300aa2f4c01985e702d627841478207053e211c3c5875517b614c43db8c0e853f4b4c00b8be900aa2f4c29580c9297624c43fd8b6308464e32147c01701022ef434a92d300aa2f4c019852b019238ec4498b8d17b61fec3c594ba84b70c1400b8b4b179201545e980331ae21a246b286dd138a55120f9c01700aa2f4c1068bc90f5a343c62089f925a6005c29580c9042a21420acc033002e0324a6c90b9171a17ec30e8baf182238ea057c06d159d02069698017007e2fa406480550a5620ec336864b0cfe4dcc04089311fd230746798bdb09fe1c741f794408103032400b93730a5619b4325867f0ca204bc01f8be916c6020442583d9080e2de42d88f7681030324336852b278e175c252801726e6192c5b18bc9104e19fc328812f007e2fa402a8bd3148a00cc3b6884701021e2c00f8be110fa05743d6907d10a22d2c03989f713ea27e42178e030472267c6b288e31b920efc2a986e304261fdc15581f28103032400b9373108e1db4336852b278e175c252864b179219fc01f8be900aa2f4c0198bdb1c5227dc4cf86e303ca0cda02ac01700aa4dcc057883100aa02bc39b9143238a1cc45308739146602042838305258600cc295846910ce02940ac825b234e47942d986631b3e097c6734279904e0c1401987f319cd096e51991c514c24b0c0648f5d11a6367c4138685170a2bbc2d9861303861b2c3f9825a82b34b0c43380a5238a2984519830500a60324355853302b212447ae88271b3e2e145778d59184627ea0acd2c310ce0294214815910a6097e36781e682b310a44fb89fd123622548d289ff08f1020665d8055815e020441880c902b21b4c00b80810c322e3405786f500aa2bdc52285fb064600cc2e292d30da21b3c37b86f316aa22bc5bc81c3086a0a7c46488f504be03d4147922506ba0d644fd89fd162a106c1af8dad112a01140898f851eb6283c13c809e84bf2bdc5bc81c316962b2c1b4873517c216cc365899b112a097c1ec83fd08ea10745b14435802e0324295867f042a17e45f480cd01ea00fc434886516962ef45f0841b06d218cc821429f93ee264c57b8b79038603245aa86d3171a0a3c565873512a62f82147c6f70da24b4c36980f5244a0d743a6841b10d221545f4423d83ee37ea0acc0c916aa005c9698055047a41f45bc86d30da2056402a8081015e1cec316423d80aa02043168017175e015457b8b4b25a602042fd80af0192146c2eb903f0caa37dc4478849177a3a0c41b833309022de202ac081019218a496980810192005c314861d1822189c2fd80af047a0a3c02a811f880e3dcc42540558192020430e8629023e0152147cb8d175e032458a874d10d24fbc4048587081a12ec231423d8192030c00b86550cea37dc7f58111162a1d34434887517d22de411e8777169508f6214843482230e7c92d4081907e032408890b90cea3fac05784d902b64b3c040805482b7047c064411189b202bc00b8111175e1bd42fa923d015e136400b8111175e032437a883f1c36032441f80af09b2005c0888baf1cba304c63c873b035e464c50983b10d9e22ba088c4d90bb6291c14785db107e1364057801702b60ff408886f7053e2ef411e93ef08b22fa480184938d9e1f3222cc44f08b2342211ec3fd0bb6032432a86751bee3044829897311ca))) (q (q (ReplayFast.packedGroup 6 0x335a0b8c0a524060014064861b03ce1ba437584c1040617c42fa867f035e0334a0086b713ee2b4c48d8fcf2a823c7c537930d1cee39a4aba41638096032408b80f3014a031c43881e7107601540198a61273a367c297852d0d0a51044fb89f91aca37240b18873273a28cca2089f91b9236644fe88951cca586c3b78bc316e24a9457784ed041647ac1f387ee82c74e7441d887114c2032430d80f303ce21cc732876f17864c3425e86e8822f012c05280c710e2079c02a8033002e032474f817110e651044fb899f123635940b1808b2c7e00140c392030dd21bac2c28495022e475c5d68b77011a4b2458981c30b2618141c6837d047608fc8844117800a029408b8bb916ea2bcc8f68b10822f080c00280a5022e4c3478f8a6f1cee1dbc73480272aea4c7c4d18afe822f0e34ab38fcf19ee06b408b41878c4a2fda0b1c04b10e20154a2089fd112a27e46e489f718ce21cc0648625018e079c41d803314c24e746cf91e5030e0404abb8a331cca3664b0d876f146a2ae45e18b71261a4a947518a27041609e41b9820302c62a520c3c04b018e367c9ce883b10e229840f380550066032452c91f5146639946cc961b0ede28d45e18b71254a2bbc276820b23d60f9c2168aa882e3012c439804b018e3a7c052887103ce0154019944113ee359496d92dd104e05c466d808b000a061c0f9c76f0f9d061e0198e9f288227dc6b292db13f2372478389f5136223944718c67133e27ec866949d004e1fdc69f87f50a6214bc7b18e2b0eb222845408a1b17020a0444081390d7e061c79e88aa82e3475c5c58613255905ae34b8aac82c7106c1aa404b802e012c9b94159838206f454840cf85a2221a040d2471ff5012e00b8081177a01545e9852b01924b4c0ac804b17c221a443a8be916f21a1406787fb1fd61e1c57b882d02c62eba067c01701022ef406492d300962f844348be90d0a21d45bc8159019e0f641fe8849108e2d8c14f84231eee49744fa89fb15ee2a0c4718dad03860efc31b86c6819f03240ac84db0066005c0408bbd25a6012c5f0886917d21a1402a8bd3171a253443a8b7902b22bdc541816b1696033c896416b81920e24a9683331bee0314679884a819f359448d801716f2070c5f48685148a00cc5a58e271ab20da41b789fb13fa10dc6d6889514aa3d6c0df847508f20aac451404b82b24b4c00b8081177a015406487e703e6012c4358b79019e2bdc0e1816b0caa37dc42481fb2a5a2d2c1b48e83175e05c45c68a83221e264c46480c9066e02b42e5810d1c36033437086ad0be505c60648df703f6212433a861908d2104c19085cf272605c403f81e312660994131852882e318642508b5904d229420b5c01725a607cc025886b16f2033c57b81c302b202045de852b0192212ca5d893107b205ac5c684b7003215e45d78c11148e47bc2d385b70712090c365835713260334633905282d7012c969884b002e033c57b81f310d62de43f3815901022ef402a8bd3006613cc309874500a2096c4c989951aca37240b586eb192a080c17b826f065609ca0b5c01703e602045de805517a64b4c025886b16f2033c57b861304b62644471893116c6212c20683d902b214ac3d187a517b648143b5917d243609dc8f08b4a819f0324969801702b202045de805517a600cc92e8baf013653645c691b712ee32bc6a18dc48137030c6fb88490221012e0f992d310d61db400b815917924b4c0408bbd00aa2f4c01980c916f2012c061839f24ba46745d78c111bee53645c68bf90b6613348db897718ce2b5c6e489930a0616bc69e8a8d0d95012e00b8b7902b22f249698081177a01545e98a450066032457b81c3051e13cc02586550cee37dc0318c1d054207eca9682bd17b62d2c44b85310a5e14b43d283691d062d8c20e809b019e084c14094eb1349026e1ef81351ea211d2025c01716f20a3c2798af7038605645e492d301022ef402a8bd3148a00cc064809b096612dc7f5804b0bb618642e980ad018a01fc60e806f03a607740f18a7717b60a84a96889706be14c4297852d16962d8c20e8a75019e19741ef8171125a0efa067c8a3114a252c44484d5019e468a025c01715ee2de411c8baf1822291c1e18b4b0712012c199409b89e6005c57b8b79047203247c18baf1822291c1e185d70097005c5e9803302d61db411c80c9015a031460e8341009622741dc81bf13262654633809b0d2e22b21dcc04b113a005c5e98bdb0f4a14b43f3803300420ee47158977138a270c34b8d65136222b408a82d718a90d0600b8bd317b61e942968531169600cc0b581c30fce08e45228341037e0ee4465897702161a5c0668a8119321fdc10189c51aca04521dcc01717a62f6c3d287e7148a00cc6e48c41136a026c715811518aa22840ea88e7042d0d0600b8bd317b61e943f38a450066264c4c88995119235944d8809b0216045462a81d506250a3e00b8af70eda4b4c0408bbd00aa2f4c01980c9171a2a0c2d9825b132a37243fa87a517b60a3660e80c5218a301a12dc5b3145107ce3f3887d02b24b4c203878725a6101c00b805517a62fa45e487ad01022ef4342885113ee35944eb84950b0a343c4fc8dc913ea26c40ac8033019207cc425876d1a7e026c5c680830f2200645ed8a4b181d07ce06486750105056600b8b1525a603240ac840703e6) (ReplayFast.packedGroup 6 0x36c0988af916f62f541b6820d032e2ec406b8347123a31046b8886f155d065e19d886f014a2abc67492c31ce24eb2098c063103e2dc440f80db04720254004804b00aa04c443780a5232e08349618aef13d20db4674842f1ce20012098c00900aa465c004804b006621bc40f91e713d23bb4a8440db8012513c019804b03ce036c6b88d65138a31044fc89ad124226944f2899d041a018c04a800901924b0c98880270fee0bdc1808131103e2bbc5b8836d073a30c41a3841b019a065c06b8a650cce479c0ae884318b232a474383d9287d04c60648af916f60db41a380cd01ae2ec462c886f0cfe177206dc00900aa465a031c00900960154019806301b6079c084d44f232e4c448128d7081b7018c04a833b14d600240258055006621b48cb820d014a26241798cd080c7036c04a833b14d608e4004804b00aa00cc29580c92586465c0848919123a238c6208d710f4604c43c7878d1cae0314436833b2586067406481b700c642d42e986250ec906de83181dd066d067636b90ab20c504c6064876b0daa1b5c13b90eb00fe0cdc50983d910da029421483bd000a20d46854109841a334443680a481b7025419d8a6b08ca00240258055006614ac06492c3289e0c1406d9197041a4464052803f14f2042436b876b0daa01fc3d185d30baa1a242b981e50e49042619d846514d6083488c80a5007e29e4961823901921b5436b807f20d60cdc03185d281b70024025823921d609dca2783052586032436a86d700fe0cdc50983d913e6001453d9048812b0024007804a80c3090c42f88610b49003e96180c90186003c314957700bf323c2e9400f81924b0c1d180c3281d00260258867009621c40078137021221cc02a805b0a0e017c51983050e9e00cc052823f022e002451a8b29178627a41b9885313ee27e44fe8d651b92225437587fd1aaa082c04a8a94801300cc0648827142a2cac79489e110a627dc4fc89fd1aca37243748f931e0e35542608585092a14d43c08cc312c64794752800900c2000c06d81b70262067208bc6ab1bb2209c55c405f80aa012c007805b10e204dc064862901e655dc8f2914310ce029411f935f2a6e2b2202dc0c90c52061c1bd809b2171003e025810910e621c441d80550066016c5308b7717a2022c0028867014a108c00781171626017c48e8c410dda0834a3b8b48822f21c406480f32c7e2eb4a9b8b8a80bf51dc964400f80960324084883b10e2016c5308867014a01545e8800f10e62ddc04580050846475c26086e700ea2c4c1be80171eee27dc48d94772315005e33f91f90905003e02580c9021220ec438805b14c2219c052808b000a01545e8887316ee475c520874f0066005c6e089f713ea27ec4fe8d6511ca36b437586e90406161424a80751626045c105875f18ca023406688ff0386003c02f407590e203ccb1f942680bf295447e85390a6a3d8c02f85570d35016e025810900aa016c03a8265047f012c064810910e6141c20d874f10e20154019884d027610b421584290d561b548fb8df713be367c342823f178627a442889f71aca1bac374820309820d544198835072a4f2c380423f8066209c5958f2910a227dc4fc8d651b921ba47838585092a1e2429a413b800a4ea42118fe480eb106c06488730116001443380a528ca4fb49d484230f5a3f3c1018d0f188227e4428866f01e651da02dc04b021204ec43380a50a560154439823f0f5a00cc42989f71aca1ba426086eb040627f444a89fb1b5a319c48d826f00ea016c5b78b6d15ca181416a8013235e2ce203ac08b019219b422689290c9617ec3128ad30cfe23847e7914a80b7015402581090276219c052852b10e608fc3d6885313ee246c4fe88950066359437484c104de12542c289f91b9227d4472808b000a1d3c74f827915da2bbc506805b1ec63c1c1ee807484f3032402581090276219c02a80a50a5621cc11f87ad10a627dc48d89fd112a00cc6b286e9098209bc74f86eb040627ec6d68c67011600143a782792c7e0aaca9b8605051e2e0c3e3801285572e0414fc61311c10a3e302914a84f31eb442989fd112a47ac0e1803313ee359437484950b0a27ec6d689f91b922c345088b0b16123c1c02d86051eea0f74556801284df032443380a501160014439887101e6186c2fa9477019a29bc00e9217260a55d211fc08b000a03244388b73047e4c2447b861b089a2eda11fcaf110e227ec4fe8dad112a47ac58780f32c7e2ea495b8605139104ee02a823f2835016e01989f713ea359447186eb0dd20ef41df8585092a0b5c0ea813b0272295447e888500b614d2132c867014908fe02580c910ce029411f80f323ca273ca9b91f5228508fe0258867014a1eb442989fd112a27e46e48873006628cc7328265104e08fa132d2af163d098e15d917c847f1564025810910e61d3c4388033146a2ca45b88aef06ea219c05289e910a627dc4fe8d65112a1ba44a0809515b104260258867021108ee621929c8427271c69f41638ede2dc208bcbd116922c4c17995428213012c064811701e6058c0848171830e0dea084c04b10e2032408b816310e6022c00280f3014a031c0f380550066005c901817123ae2f645bb808d182a23fc58981c30b260df44498dc1071a504411f89f7156202b4464810882e302940f38171188227e442888530d0a)) (q (ReplayFast.packedGroup 6 0x1e0454a43b9a23a2e540588a8f1b3d0d965b780a5223a2e540588b0b06760d9c21483651b3e022c0e3800515da44c48f58a4f17490eae4568a9d1af50dd65af8ec11a3902c683480b115da0f0c39f8bbb1be22edc1d583b9176a0dbc0529177103e2e940798bbe86df2ed4433914884af427c6ed8f6b093a25c2023c5b30c0213343658ad70a0606f40238237913e22c2058c10104ae2c9c1d0963f00a202c411b89610e7248ac2428d0505ca282211bcbb5176e08dc5d283d3229108de1ba8bb48163095c593963f02020dbc32a823701622e9405ed09f017a376a058cbb504ae2c9c1d083b9046e2edc3868b410c2658fc1b78a3107a62efc3328667016221bc4368b6f1776070c21f85b30efa264c4e2892f1a7a577454040b18bb602c443b923687a720ac046886707a6029211bcb4104ae2c9c1d0873919522e9411b8bbf0116219c4398005014a160c5b743ef8da622da1e9cbb522ee2e0c1dc91f5074e2d046488b6e87870eac943436f86de367a1dcc82b1706374c70b437b8c36427c52b867a86df44745ca8bb506de0dd6079914886df2ed41b7887122910dbe5dd8ba5223a2e54b1f8b830c0216cc11b8bbf0116219c4398005014a3a7c7678b6e86cb2d047f08cc8868f35944b643418b660caeb1a9188864f022404281c88307060c2078332842f22c4477821686030db461842f386da356c6b48efe85773d8c46f81be81c7070c1be8d8901c6044a147c135027209e613f827d155109be988944f2b7a58a440f8d2684bb207c52f8b71176a070c5ae41f197a22edc5e7865b0d02065e3b889a8821f2cec5738b812c762da205ec3651ed5025663888b080c732347788ebc80ab0684961404b8c263c244a88caf191226548838d20806728cc8a1850711e22982004c033019201540258009012a018c05e92c3232e56f41c6819715f22e3c30981f104ba21dc2c8886d16f61aeca3b941123a60294022837d17ba02b4066826f021d09765c78af90c264b0c8cb91e710da029495e827883e3002405e8197171e025457c86132586018cade804b071a01548cb8033289e0a3c01f8bbf04ba479c0f891b70406319c88689932035097600481970066015402580bd2586018cade838d012a2be4147803f177e513c5c786130192186c4378e8b16f6096c4c989951aca372412e823f03cd0976a27825d1a7e130498886d527950a3e5c79215289e2f2c5249197258603240528aaf1d12186c654874910f608e423280830aa20a3c4008bbf1a422b6c4fb89f90cba033e6b28dc91a1e0ab40678c94851f0324ad6866b0ba1065e00492c300c656f4025838d00aa02f404a8033103e2bbc5c2828f289e207c5c291972586065c01f8bb514be0aac8f382af99be407a155c81f007e297c5c280c910de3a2c5b8910f132a37246f6823f1789065ea27881f170a465c96180c9014a3e748f38ca91d1608fc0cb428f903e2bbc961838d232e032443680a50c260a3c8f388770b2251dca088b710d762f148e980ad03860114066810b04df232c4628c4104dd0a3e3458279aa6e379471d426f991217020f8cbd5171e2ec491d8e3a81b703d485740bd80960324031800901b62d348fa809500aa4b0c1c681f1215e284c142947704de127405e41f18096018c00480db169a032431292c319421cf41c691f5012a01540f08fcf18ca106c0d680fb28ee29dc6f9953b08d207c206dc0c90096018c04a800900aa207c9618b432c7e036c137c38d019206dea0891d3036e07be03f909322d506de07d81e111d1036e96180c90c4a328439e838d2c7e207ca3b9411178a07bc3cc931123a6031406d84b3096e4b5c0b686d900de2ed453b930103c20fe47e78cdd10c2029206dd2c3019258fca0880bd8192427c07b80c52c7e013c312838d210e02f433d80af0ade0abc2908a7703c248c4270919f1e22171a05ec0c90c4a328439e803f20ce19ac43d840326024b94a549341057e4c74a1f40638012018c96140939cc63daa031c04b01b6002404980630676025402a80c9289e465c35d83a12c7e02f440f8b7115de2e141b483270c3632a48c7803f0386184c5da825b132626544648dc9033a37b40db8bc504cb175411fc6d71e8d02f602580c90012018c35d963f0742024c0048b7b012a2be41b48b8f00c61aec02a919701b6513c025833b0192489c30980bd007e2efc53c83d304b620e45d88993119206740db85d5015a043406685f518b2167c37041b78ae63ec4630419d9bb6427c05693bd1ed502f6064918f0c363a22049c0db00c60cec04a80090096015401980c908ca513c8cb86bb2c7e024c57c8b8f033a0294744861b017a099c353867f15b619546ed909f23263daa05ec05501b60024557804b014a513c2d98bcb012a2be4524919700c600cc5df88011a422b6c4fb89f90aae19746b28dc9017a32541568886833b21bc0254093a32e513c40f8aef170a184c0ce91e7099a3e7404980a518ce00fc4c98eaf14be3bca0cec81f170a0324577861b10de02944f4819d04ce19fc4288adb13f220f47d4419d903e417c52f8ada832f2e145e2802d0d662ed206dc04b10ee0254004804b01b60cec8f3886d014a198440f89bc81b7018c004804b0192186c9618f050d75018e004804b00c6036c098881f10ee2dc2098c87716f5036e03180950472002402580550066) (ReplayFast.packedGroup 6 0xe7465486f50be217d40d780f880e32ec4025800f15f218140388b17050a0e9c0e580510da6033c5a680d7040e296c961420780762fac9d68d6f12562efa067c3a70e72121446b4071807621ec01d92bd1762012c5f5882b092601c2046cd4b1d7901c60078af900e22d3406b8605218200ec4288bea80e300ec5f5804b0722280c5c7885117c62f2c39089f91b9234fc367931080972f8c0078af9179600ec5f58a4917aa2abc3848071011a033c58b804b176244d41a889f70416081c6b294cb2bbe0c4c3028012809700ec5f5804b235a1894142800f019e013c58b807117962f8c5ea8709155e34844fb8d65226635c468784c1169a080c63485f101ee4b0c35b85951be6294453f85bd260203d2025c0cf162e00ec0388bd517c6003c57c8beb09e639fc90a880100950a1601d887a819f40dc0678071001e00ec73f861b12be24d2067c239007601c40468bcb17c62f543848aaf001e2be45f58a4908ca0e9c0e58b8f242a20046908adb13ee27e432e8659019d072e3128e1680e300ec03891ad0c4a072c3a18cfc8397072c961415383c2054c11941cb807601c48d68625001e072ca3b86d7126a1b5403f946a839700ec5f58071235a18945e58be317aa1c240078bdd03964bdc33f85ed2579072e3cc8625071a3284ab3887b02da4bd417085d10baa002c89e91b90cd64c04743840325ca07bc16482bf263a1232038c4f317aa003c01d80710c360a1404987491b25024e30d81d722a2257c36b8297214605b404984b51f6242d43d081cb0fa24db214bc61b213e392c3358082850b00ec2798bd500e2186c0078af90c262f8c2d98bcb17d602f432a866b18c213044eb89ab1b5a1b1433f826681e33b8c605867f098253cc42840719d122f8a025c08d0e5a012c5cd8ada807721b401d40658a921daa01dc2850076019406486250aad0196142803f169a003c57c80650c3e18940388bb080cb00ec0328c93258501961f1803b10de2dec41c800f15f22f545a68bcb17c61c240788285007e02c458b804f0ab60eb41068ed30afa130414b86ed07b201944d640718a2a01c22abcca1258103c614280f1007620e44bc83e3007621bc436931117c62f2c5ea92c119424e6a1f1c28507c63b1c96043e390de2dec4368be300760a1401f80b115f2489c960927924762ec406486052c7e18945018b17009e32841af8b4d228a0b5488b897b0b4e233c44a8529146e47ac76a84b7015a106c1ec95a908fd01c601f80b11d06155a01dc2850e7a01c4988873717aa1d0c58b8be300762d345ee929d0ade2692038c2850e862c5c39b8bd500762d34106873d17c62f2c383803f016229244378b7b06ce0f8c91d8bb1001e01c21f1c00f07c515f65a68b7b06ce0834002941921310f8e142861f10661d0c58b803b169a21bc5bd83670e7a2f8c182873717aa08345e58707244e0f8c3d1857f0afa4afa2bfcb7b169a001484c841d232115f614b8c3d07b211ec36b893b142635948c987f887c72be458b8b7b060a2d345ea8bcb1ae2351434489ad16ca4c3c44a83e3052d156e5d8923b162e2d345bd8367041a2924038caf9244e01c416a91170cba156c4bb897b0b5632e4490800d11d900ee437803a89d70764119403b89d60a1439e8b7b0e6e2f545f18743162e2f74988803b138615be4d8800919e113ae14287370e86413a1bdc0451b110a16436837a81f303e4aa6828486f721bc2b78b8f001e2be43099215007e489c2be803f001e03249138b7b0ade1b945f18b8f17961c7c57c8613242a02c413282570fea270c4e589b11b5a443c365825b0caa19fc27580bd213e47e436b84992145095e12b931084cb079c12bc61b04ae0dec2b982651c950dee01f90c906f515f691d832b176115be5f18b8f001e2f2c38f8af90c26485401f80b110de2dec2b78bdd03ce4c443fa89c3139626c46d6825b216115be3678bd48ab300248584379962e2ccc98783790495155e4378b7a80af3a2c36a80568a730c9c432453582ee069a290c3d907c216f4002844f1a1237ac65e45118e62258408dc11b063113662418ba889ab120c58444bd80125262241c68b0d02029401f80b084e7120c95d80a481c701144bf827301c512267098f64890700fc058868123c511ae40c8b84887f488c69f8b04851b2ddc1b58b48841f104c146820e8737031486342c187361be2107c413080e212c33a886b089a30e436b82c110e621d43a792cf01062a0c7a3935520fa33140f2835f041e11ac21f93e313ee3384417807380e62d8a21fc43f11fd11ae5f48b9117ae2bec58c8b4f041a31ea107d283150619541078be1171a2f4c57b8bbd0d0a2b6a107c83b10322f1c2358bb5146a2e141079430889b101c435887310ea113424192991bee0a448fb88970902250c6624483983a1e4474880c5010612046f090eb21651136336801f0292269a160c873058110fe3d69064882721cc9ba43d3815a40821dcc67719e50e4e33a8df70cda476c8e5951886df0e4ca49835886cb180c8ef40bf809a0e7c05f8cca84e7230c458417184e20afc13940b186de02365da882b016202348a440b1976a4524439911d172a2dbc058911b06c902c60588b0b06fa0dcc5768171164d0d960528cd7000a0d945a080b116162dbc1828e6d176a28c41dc8bb70f5a27846e089f913fa372444a95450ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x22c32a88490cee19d41c986d90942128c2c390bd0b8616942d385bf0c4a3a5c7f19009236a1c1c3fa87fd196a586a2c3cd870161161632a882b10ce15fc438863101161b3c2c28e9f0b0e163c8a1941b10a227dc1a391e48b1f1eb45648f288b0f21c4a1645858daa427c36b90a2857f21c441d808b14c221c40458585109610042c782bf0b0d163e43881e7105615fc439808b13ee160c6b280f30b5e20ac2c7857e8b0b21c40f3882b0afe21cc04585850b0e27dc2c18d650b62163e1f7858e8b631614438882b0afe022c2d7cdf10b1f4b6c41392fc8b0f079c415857f210247922c2d09f219212d4841458393f2372421f4581800a2d8a2bfc0a517d114b6298852d158915f60c98b028adf37dc124455b8f565732033c8a300cd155e54087f688df1ddc06441918846064423788a305460ef2050c41d13a627444ee88e31842225469883bd077e11d423982a301422f9229ac72b049d14861828615038612fc76a83d90c161ffc366876d0caa212a1e2c77f0f0207045f28a9d078a0754440450f87e20cdc199839903f9135e36b86d50ed2166c2cc8ffd07a9025604a84d6891b0e1c6c28c9b091a03dc84344e9870e0d52209c0cd1c0d0e4e33b8392863b1134209424984920c7226fc2490689124e50384c5099a307c2f287af1531121629a83d688db10ec80c43fb88720fea058c0b11f6e2ef21fdcc9b07f6069c60b443399660d1205fc0e50c4e02fca6c434197ae00fc5db431d8ba2174c25b80bb00dd0a0e3d58a54834b2d0c51f81a1ab7a06844338b4e83430d045a281a515fe2d0c9c18b4d10e22d244268283168240a44fb8d65296e27f444a89fb1b5a0c7406481a115c2286423686551bee0a842198b39090a47ac76a8e7b011610b452e83e7163511b69c18b4d10e60d049c18b4d10e22d244268283168240a44fe889513f237245a287ad034a2bfc5a1870f03422b8459c8d551a9a3b52141d383169a2d0c064866d018e11b43129321096e2664141446da7062d344388b4901920d040d080bd08d9121659c8b4f034a2bfc0d08ae1166e3c7c9598e0888db1f9c0d281a110e6183a201c95714050d0621983411692069457f8b39060a06840278ae127062d343e48b3d080622cc5018867167e0eb45a7808b166e3c7c2368ff688071f2459e83411692069457f8b430e422ce40d08ae11676100c3679616868321c4ade41a5868206942498b3b090a0322249cb43092638cc0d08ae1167e18142d99383169a21cc59c81c30d96263c6448867169e3fdc002808b0505124eade80f31a2106965a4887112c20692242d63f0d550d06ade81a115c234440798b3f0c0a38cc4388b49168a21cc59c86ab038658fc1a08b3a886721ccade41a18d56032421981a1030e56f2219c0c9168618a485c809b1115100e2d98c23139635ea1f5c0090c710f8ea52900a87a72aec5e1437980121d5a1a8c6810b1d0d3603b890e85c3299c06542c9900a174c2ea85730cf605e461d40cf829e1b5c23089df0daa433c06791b8857f376c7728fb918b10a5e69683d4850f0d345d34285aade2512138c7d70fb2082e381802883d71aa44a28209071a07ac65e83eb1f9d082612184e9247a17e2100c03f0a424cb20f5d1a70c5507a6052812927c506765ba8b7716722dcc11d8b02826300244b74129825221ea01dc03b019101c67a786d880971ed41048ce8807700ec038804a8077012c0078af9007617ec309820b171d033e72b829102a21dac7648545005100ee0678bd50096003c57c8bcb007604c45d8861b10ee2dec913895f162e1c3c1be81e9171e0674022820303d626ac4d688cd11f6044c1bc824b015a0e340f2833483d7003c57c861b0076012c43b895f162e07a45c7804516f6033c5ea8bcb0e1e2fac37686eb09824ce42fa80cd06f6232c65c947706f107a630d8284833b04c45d8861b0076012c43b895f162e2dec0078af9171e01140ce867f23f231640668d89119632bc62084c1171e033c5ea8bcb162e1c3c30d803b001e2be47af84df094a51dc725419d801e2be402581311762186c43b8b7b0076257c58b837d244e033c5ea8beb033a38a442a81e917b906764fb89fb119236b4718819c83d3186c067800f08363f3c36b8e4b0daa428a098c04b0262033c5ea8bcb03d218945c7870d00762fac345894d0bb6520c007805100962be452481eb162e1cfc1008203050d08061ca85db0a3e05c4138820118ca3f3c20d850e850f033c5ea8bcb03d218945c7870d00762fac3458e3a83d7070c386868b06fa0114637898f11e623144a88f5b06f6044c69a80d101aa3e1451e81eb049507a601d8beb0d16176c5e580cf17aa012c0078af9149221dc5bd895f162e1c3c4f0837d052e264c4c788f51aca322463794cb082a341c702885129061b9c5ee8a550e7a00344758ca116664e941da86d70daa027414381e914d10a5e0078af9009621dc5bd803b12be2c5c1be80cf17aa2f2c387922717d61a2c2ed86c70caa0a145c79483008a31bc462895102260f4c7af42858096082e39e8fcc819f012c0678b4d1b1e4b0a103c58101f322b4a5c40cf80960cec038c8770096003c01d84330c361982025c03b009601c406787391ea9033e14280710096033c1c88ca901f248bc37d835481f3012c03880cf0c3648f42fa40cf80e2012c007861b2586) (q (ReplayFast.packedGroup 6 0x31c01d80c9029e0cecaea90e506ae57940a884a103ae4db417086b480f302dc2278079072a4c2c69b8357020a57940d3806902ee05ea082c105007602dc437844f00f20e541ab80c91a6e57548fa86d50b624fcca498e151a1205e40b285d282f3061433d85730baa05962fd815fab3a479c8cb825d2359041643380b680f302dc433810500f202dc227886f015e057c0c281651f9e32f40d383d705d208cc36795e482bf113c7e98d0902f2069c1ae82e904661b3c14d410580f202dc436886f01920e4c05786d7020a057c0b28d090f3605e492a4165830a10620afc0b7089e3f3c0af8cbc80f301e436b80c9016e01e436a8867089e21bc09586cf28ee20141648ddb0bae18947bd90c9046639ac22c4079816e113c064807902ca05fc07a849d213d05fe0bf93f30d6a1274924417f87ae3f7caf28df90a71059605b80c910ce113c4378cbd06ae0e5c41a82c880f302dc433886d089e04140b2835d00f238dc89381770f3649520b2c0b710ce21b4227886f0192057c8818fcf072e20140b28ddb01f50596a9381af2415057e0ef84851c6d041605b803b089e08b47e791c4816f02c406480a507f600ec438808b03e6041436786d103ce059409391e5016e04ac0bf8013019a07fc7a9815f10960f541e882bd1e61057e1fd803b011603240828127016e07cc0af86d1016221c436781e7014a21cc0b291e5025605fc00980cd03fe02b47e8908113fa22544fb89150d620f641ff899709da15bc66988d3057e357cb0f415f87f600ec0f980c9020a1b440458127016e02c443886cf03ce0294439816523ca04ac0bf8013019a07fc05683b502be42044fe889513ee2454358862511a620d404580c9024e21c466988731fa21b3c052835708360afc3b6884b07b213b47618d5f160507fe06485d30bae02ac31290c5106a212c1e48356825718a46bb41279be20fba05bc3fb0076032433b865502ca3a7c43881050d9e079c0f986d110e6022c05880a523ca42044fa88e50c7604bc19481cd02560e5ca4980b70c52049a095c3fb007621c404588730192041436781e702ca47946fb82a10caa029405883b502fe3f440954165819207cc08286d10d9e186c0b2417f876a02941fd803b10e2022c43980c9020a1b3c0f383ef02be07cc36885fb0c0a47940b2c0f518b217d49298f6882bf2b9456e91d715e6206c577412b8d0a42044fd88db0c7218ec6d689f71192004c79986c70d8a057c755855311a22282082c1f307f600ec43880b1014a0324082861b1d3e05940958655109237dc14891f707aa106c0978e9d261104ae06483fb007607cc082861b02ca1b54095817f003e212c05d90c682ff0324082861b07f600ec0f9812b02ca1b542778831106a18a402886b11d3e17ec4398871014a476c0bf90af019a1ad401e8e150b1e3b2401485d70f4614f42b685a482ff21cc0458871261605fa0b2c0c9011621c436c8587095e1004a9a410587f600ec06481f302ca03cc08286d90b0e493a082c0c902ca0fec01d81f3025602c405286d50b0a04142e980b703fd041633a90c9020907fe06486d5072a20e4383930b01e604ac439808b10e2174c2e880bb1c2a007cadf8d4f07b2106c1e38203261258bc4fb89fb0f4635946d686eb22262dcc5d48ec315e105961fd803b03e604ac0648873011621c405880a503fe1d248048fd1063e1b5416581651bee174c2c280ad1ea602ec70a8ec9003e56fc1ec841b261227dc4fd89fd122a36b444a911309da357c5818b091d862b7218fc0c901161b6424e8e4b0b0e1742095c0c910e6022c43891f50c4a07fc2b7806905961b642578fe30256161a165c3ff0f260a4416583e5063d0a5e5848b811bae2eb20f9c6d303c203241fd803b072621c405880a5052e03cc8fa83951d3e1ac428f85c7201204dc4fb87071aca1b5c01d8871014a03240f382bf03e64b6a14bc0a501621a141fd803b10e6022c28381e107f600ec04580a510e2171c14b85dd0b8628ca14bc9f91b9227d44d886d7052d177620083c9034e0d722e3c6d72881170e36b83fb007621cc0458871014a51044fa89f913fa26c46e48895052e0f640f183d70836425473783731db2475a14bc0c9072621cc438884b19ca0a5a2d7c03b10e214945608bc30e2a2c321fdc5af07f647122d8c6d5279116be41d887b014a16bc05885b10d0a02c405285c113ea193c42845c191ca196c1f545bd8c02184c57545b1a38a20ec064838d1e1616c22dcd0ab148516c606486d50b5e1b5c35e94771d162a5c35884ef215616c401e945708c214f42dc85a48b6332f41e480aa86f7184c1bd45afa38a20ec6c783fb10f5163e058906100262db45d38b0917021b7c5d64329810e02142e142d796d62c1c5ce8b7f1f6a2ba2122c6d50ec205141ea417f87fe41ec6c141658dae1b5407a93f5279504f619180c70162176c4d888e508ca21c40f38009104e4e743ab8eaf0ee61d6c3ba86410c72059445088d1197e450c0bf813d0c0a1b0457795c31d460914586417f8e2a05fc519413d9b72134c9f5827f05ae04f46148ab31e5d00960de842d08e9008e011802506510a5e43881e7018e212c3b6829704ee1d645ba8bd9179e551438591f516210a5e14b83ce895f12742e884af0bad161e06388671d3e21c4415857f288227e46e489f511ca21cc35887db03ce) (ReplayFast.packedGroup 6 0x69e00881e7032f00ec0a980a4830b4634064417f811600ea0b2c4710076145441082d71731029e05381650eda00441a4803b10e2031c42581e70162195443380a50d0a21440bdc9f5028b23941f540a782ca032400883490076476c33a817b1062029c84f81050da612d437a93ce814f029c0bd8737002205941a4803b0e0e219c052887103ce031c058814510e61a1442889f91b92586c05d9143026e16cc65a87fc82f700440b28349007603248ed8675005a068443380a510e2079c06380b1014e0514439868510a227f444a961b07b205ec05d8137250e557c1af842908e63a8c182876f162105ee654898d137505960a28eef02f6219c008817b018e05940f38145014e032401681a1014a3a7c42889f91b9205fc2018737075204dcaa4955f085212f49ce417f99a6450c69f942c82cb05940588011018e05ee0a292c282cb05149a58145258603240a280a7005a0594074840282cb20ec052801103ce05140538cd310e61a14428858314c10516064814507e20e7468d41538d0a170475d4145811600ec01681450a2221ea0a2c0a7005a03240e3808b007600fc058886d02a6051432d801103ce00b40d0827302ca185c0bd877115462eaa0bdc6170b8225cc4e1814f0c8e10fa0b2c0a316d22dd45bb8ae50c26065a0a9c08b10da00440f3803f016200ec01680a70192071c0d09279069209cc2e0897313860a1c0a7815316da0b5457241539c1e185a0a7cadd05aa2c220a2cb550255029e0648011005a20ac6f880a70116429cb1f8961007617ec30d8e1104e605142bf886f265a02c42e0865b0c2e264407e41458192029c04589610742213452d887a8257186c08285d50972126463040fd8d8a1b1c2d98d60814f029c05b40bb805a273a053c0c91be200b439c8a2e80cb2eac5d68ba7170223843b7871f04250046064801100ca1b5c07e86d5028a029c0a8814b0ece413423083cf017604ac0a786752585053e8ed867a8257022c41b850f10f502ee00886d701fa1b540a5904d014a029c05d802d034204ac2eb85d30c4a12e4036814f0116143c46e414f8dae1b5409580fd014e174c312805101760544008814b209a3a7c2eb84a5014a01943b383cf005a1b3c23087a3034246c49618873106a20c443c8ab51bba27dc185959328be25545848dc5160903f600880651af9033e411803a8177004403286d701761b540a28d7c81771b5c0088065017601bc0828d7d0daa029a05dc0651caa0ffc1fc80b680f315dc54d401180ca1b5c03c80cf052a0a4401686d50d9e1da40a783d101fa04ac0a983450ba2174c12490c90ada385405e84ef017639ac437848b0d62004205dc0650dae1b3c01680fd0daa04ac03c829102a6092405e84ef0ba6385405d85d1219215b40a78769019e0a5443388730d620744008c5a5036600420a9c6d70daa03f4095802d0c36054c04589ce82a7189430d85fb00ca1b5c36a80fd0256053c3678079019e00ec8e28c1702bd03f6032814f07a21b5c36786d500f2033c14a8291030a37dc037803b0ae603f40088153015604142ea91570bf618940af8065182e4b0a0a9c079052237dc01d86d502a503f603286d700f20a446fb803b029e0f440c2806f0daa00b404380fd02a71af486840fd81fa02aa0a7c0790dae1b5414880a70796418c0a78df72585053e36b86d5014e01e414883cb20c61d8481940cf852a0a440a791fd237200a42cd8ee680f3019436b80790daa029c1eb407982f201e42bb85690ed501e60328179210a0194037883723ee02da032c02d00f20f340d486d50dae0544053814502a6033c0bc816510ce307433a80b900c9059603c83cd0dae1b54053802d0352054c0678179028a05440b2867b0a7a46ac3b541798ba6175c312962e82cb054c0168079079a1b5436b8151014e05140d480cf079205943b591ab00de0b1c19b92c282cb152424d85690bad054e03c86d70daa029c1e48873088e4b0a03cc6d70daa01e40b2876907aa05e40a9802d109204ac4e7417982ca1da41ea815323b621242b3909e82cb0594433815282cb05e40b2802d0172054ca688df702f600a40d684870176307400f83c70ed505ee17590bd185a1daa0bcc6cf02ca01e401680cf08a63bbc3f1416590e6054e03c80b681fb041407e86291f8a04aa082c61b22dd01e636a807907e21af422340798daa00b436b86bd015606b403c80cf020a0a441e39062820b0f543b591ab2155033e826900c80f31da41ea90ab0ad2159c2eb402d819201e401f802d13be1b3c336866b019e52fc43d40b7a38a00ea016c079018e00ec37e80b700f2031c064803f005a1894501906700da3c2c21c82b307ea054a016c0b700f20324082861b195256b484f85d514ae46e40b284a10dea1b842cf80db005a3cb490090fa82cb032403c814f26da47e422588b8820b01e4063803b016e03240828a8f2389041603c80c7007600fc05b8235287902de03c80c7007600fc05280c9029e47d41ca9457016e106c21c8105201220e465480510bf609cc0b28ca32722263c0bd86551f7e207c0bc8b8482f702dc06491f5072a01e40828ca9107200fc0a79457201201440b28d4f03c210e4063887b0bf63ffc0a4815102e212ba0bccbc31b662f120b8c03b2b3a479c39791ac82cb0d4c35a8171290d041639f8739005902de985839500f2))) (q (q (ReplayFast.packedGroup 6 0x20ac0e38ae7141a076c2bf803f10ce00ec0b282651056004400281db0afe00fc0588305192a27144e18d6511ca3e4c00880050b66196c24480090f061e1437481090c7d076e3d688f0838f0c140088005105647ac4f3842307c207c20b7c05500a600440028b73161e2f445c385b3060a071c0f981ff1656068c0ed8af1132627141be91eb0386184c17d89e712fe0c94210842321b215844e4816f06821a0c51c41ff961e2dcc008800507b60dcc76a936921f22bc20f9c93b2836076e47a88c9038e2e1c5878b7300aa014c0d1838d15e228141be81c30c2601146cb41c79056071c2bf8bc3103e07420e3cb0f16e606841b38011000a503402a8bd1060a069c7bc8f9916562bc43a48802834f004449b8a4f1912032c6ac80b080ab0324438919710e23bbc4368055014a004401d81a7103e4ea20d3c0a500a6388c01d9477034d06ce40f8b71161a2bbc82f9318834f0044002881f16e22c34577931b178901564368055034106165868aef06f62e120bfc4cd18e905b600880050342423475e8f0d263d03fe8eb837d16250156438833b01fe015453740ff90e2029419d805510e20044527833b017a1954ace87e70022001421780ff16d22c0c309871b041a0c040228ce9123a247c3e087bf197236b4125824d0f3e0aa207fc8710076004489c800481770cec5b68aeb06d200440028b6d07c209cc7c68ec11c11029e19d80a700ae219c8f340578c36015c05e812b0b9e08fc72540a7814e0044002803f016202ec43681e701fe2c145c48a25171603cc01d865b0ee221bc5b4841d07c23d944f589e3136a24946788759051e0efa07fc86f10ce21b401f80b1007603fc9964109898e29d207fc03b0cb600ec0f38011000a4c447b2810913de1c4c44a80fe821300440028f6513d627bc6e488951a7e03fe89c91d681772e044368bab007e004400281e7175a1c4c2d9886f16da219c01d8a8b0ee21222053c86f0176029c33f820d04720cec008800501fe219c8fc803b098221b40f388630dde26b46b28921138a550ca1d8ded2a8103fe11c833b002200145b68273083a0d9c01d88711b3902ee0538239067621bc05d827303a102ee43687491952015c095823f0759029e0e886af0022001401f80b11bd2170448c408b82f6216a016cb6d0cde2dd45b98b7715ca3bac5b44011805a00ec05d88732abe0042016c8230023022c43b8109011621c401d8273104202ec0538011005a06845b68b73163e2dac07f803f04da02946028b6910222b944fb8c671f3d03fe04580b110e200ec05d80a716e600445ba886d014a1edc0a9408b817604240538011005a03fc5bb866f16ea2dcc58f808b007620843b88b6b29d258fc1368e7702fe02c207fc87310de00448b080ff034e075c05840ff81920e7407f8839005a029c084803b04e60044437870728a6079c052944113ee3594a3180ff13f2372463381a1228e013c0c28349034e1e64ace87f5016205b43028e1f1d1d0616053874881ff00ec410886f0212029c0088e4723ce189407f413d83b639e205dc0c9017621c401d881f027905fe2e089a48177042405d817f011647920bfc10923ce02ee09e81b3011600440c281d703e6071c0f3817f1a4602ecae191428177022c08480ba83e7042401681a110562eb48eb81370c2e32440f8c03b03bf219c2bf41c7827a00440e34185802204f40c281c7a622022c7ab4185814e04f4292801103ce05fc0168109034206145d689b31626475ca298d710c0a035c01f80b1225626aa0c2c17f027a00b40d095bb0d7604f40bf802d034256ec0458a3282ff04f408480a700222f3c0e381e709b2077c1a081852332209c4e18b2b0b8205fa0c2c0a703be20ac2bf813d038e2f440c28b870e3e07c20c2c82b03be15fc01f80a702122ea401686252aee219c0c241f1807e029c084801103ce2ea45c3860103e207420efc0a70212136409e8011179e071c5e8876f03ce2ea401681a1085251046488e6913f22bc45878dc92b860f0c5c387071a7d071e05383d2827b029c09e8bc2830b162401d413d905604f42bf886d019220ac09e857f007e02c4232886700760424139801103ce00b40d08bc5174e0d2452f8bc70b82348c40b89a5170a2bbc94e86252aee2c3209ec109174e04f40538bc2827b00b40d08011030a00ec214887103ce04f425e8bc4827b022c00888712c361db400880c701620424053802d034210a4438930913fa22544fa88e513ee246c0458fab109a3a7c4159619084e0fac62f865510960f6409e4185830a00441a44185805a0684214884d014e00445e29295097904260538011005a0614084887110da00ec05281df038e139498641df90ee04220e3c10910e206ce40f803a821306cc084803b0116071c7f281c70022079c0c281b3021200ec04580c70162029c2d780c9005a06840ef80a50d0a405c6ec89031ab251144f8876f184e160a0efc10903a3219c01d41c7802206140d981090076029c01688672bfd04260d9801103ce0614053802d034220ec40f8b71178e2c345e18715021106ce361887300762084723886f034e02c40d99147258506ce008802d036617b483386a31f2e0fcc145846d079d06ce053802d017a099c7fc86a308d9061606480f3001e032407980a7030a00440eb80b10076069c30d92c32b3a513c8cb8cd50555) (ReplayFast.packedGroup 6 0x29bc00e8039002221c443380a51e3e05b498440af802200ec13980af007e02c4436865b190a3f7407e898107d503f60d08011000a246c6338ad1029e0b546f48ae4815f09cc02f401d807a1894b1f805b007200440028057003a21c4436803b014a06cc36a86d7068a1af48dc85d50f1e553c05789f71236144c8cb40af8e7a00440028cc11c1619fc3d1814d23f1015e01e963f007251da00ec03d0c4a1b5c26f963f0daa1af4509801d00ae29cc05740578022467c831401d8022068402d803d2c7e29bc0278625007219b443388330162029478f8ed30d0a480c00e84c1245a10d44fb8b13161a35944eb403d80b600e402b803d01e61b5ca3b8f47025500f6008805710ce0294438805b00721b54109922d13f636b401e8b73170e2ea430089c8807b00e402b81db00b621c4433811b002202941d086d5042648b44fb8c67044e27ec6d680510f5a07ac57393fd17022e1430290dd226e2ac407e82030caa147c7e783451f5e01fc01e8ad322f620c41738178844f219c052887123ae01d45d6875f0c0a1f12109c67f1d424e9c35e903e83d71eb491689f713f60d1c6d681ea8237004400280a50072068478f8643261227dc4fc89fb13fa246c6e48dad112a22ec56887ad0e26046c2fe81eb853e2baa08dc011000a120c34786910cde4ae45168aeb1e0e046a0edc011000a015c43380a510e2016c01c9477034229bc78f805f0c86007426a89b303b61362084cb73161e2e1c5e8810915e1057e32d827301762e2c5738b69160a03f47c481c68177196c3f48da716ee070c8eb40578076016c01c805710f6057c05d81f300a902ee02b80a50076016c0f580bb044e06820f5c03b00ae0294139887b00b607ac0af918f0bf6084c4fb8c6719de089e01d805710f6016c0f5815f231e05c62fd8170842700e400880051eee330442a8b7316da2da45b8841b099a1c3465e91551f9d07ae01d82730072016ca3b805e836706cc01d405f814a004478f8a6f00bd05b66b4816c82bf0294008803906be0e841c680551e3e09cc02fd39502d9015e01d805b00720044002803f016221b402f83a1071a015c0878c851fba09cc80d86012426264a02fc86d007207ac02f861b02bd017e41c874903ee3d1c02f415f807e016c01c85fb02be00ea0f5c03b007e016c01c81eb0bf6186c0af41eb802208fc0f5405b80220e8c02d80c90d1a4a1c31480c310ce06ec029826103d70ce420b8dba8377030c31483a3250e1a34008851d1fe60cd48d085d881470704152405b8022029401c80a324fe02c434281bb198227dc633805b03d507c604d93a083d7029401c927f01621a14ae183a30076463c41086230c524be20ddc4b10191028e01c94770746016c43d959b195500e6051887104be00e206cc0b10d0a11c4008800510a227ec6d680d90cae3bd407e8db481b306ec5ce40398072028c43880d9026e032430d80f310e249e43698a8f0256386c273807e81b3036406441bb96d62dfc4788b0681b31b3c0518867014a00e4079887101b249e406380b10d0a068c4e08c89151e42da0d1ccd3087e06e42d987fd1d461dbc8a04039814620ac01c81de81d71d6413c8756807300e405180eb1612068c57580d90191068e5b68871175a004400283050b26198c05840eb81d6032208dc369038610943228f8c81d7028c43380a5214e17ec438803901b258fc0758ea10d9e3842075c0510e722eb4008800511c2263c6448c8d044e0682051c0390076478c075811b01461c1c39c805303d6068c0dd41eb823607ac43d41bb807606eca2741b3814a00440d9800483d703ac051873900a6046c01d8821002200fc058865b03d61a3409b8b970efa0b620f5c0a30e721c1c08d8212814707ac5a380a283d7200c08d838d195207ac43d40a39006046c43d803f0162032465481f101d6046c0518213921600ea0f8ca6f019200ec32d81a1002200141f0800903e244e456e90f7147507c60088005127624e448d88e51a623bc431c411b807625843988d8f023503ae763873701d649e41098d7481d73b1c01d882100722e4c501824b071a207201cc0c9049600e4367803f018e21ea01cc6cf007203660758554807300e42fd8605214e2b945798add0496475c1248aee807307c40668039244a2a3a01cc1f10162120c2ed8011000a068406b8ae515e6092c06c80a90072092456e424b84260c62124c7e70ede079c70781ff83fe270a01ccaf315ca004400281a1016220ac85389612c7e079c06c8ae70b5a1dbc4b48a790072077a0f8c0110162176c415905318ce27dc12490a712c2079c840857f03e2219c53c8c8484932a3c058905312f624844b989b10022001441581a114de3af4698857f16ea21b45bb81e70ab22dc2116c3e103a1084e438803b071a14420f7ca1303de42ba0ffc00929cd07ce079861b231d07c639c849f11b105967bc87ad2805042636f8bc281ff0e3402a8863002200140848b1316ee03fc8eb8b8b0386184c02281f1014a108c7c683d91a82079488489f728ee50da084c38d00a6068c02a810902ca2da40b78055014a36445b580cb1d9602c2084c38d00a6068c0b78011000a04245828add0b66184c0e181f1014a1eb46e089fb1b5a1b2c33f91dd0196002c65441f180a6068c1c6805502cb00fc4338d9102c9042602981a302de01544318011000a)) (q (ReplayFast.packedGroup 6 0xb400e80a5007202bc39b91c5022e2982057c01d001a029401c80c9005a32a41d6813701d2045a01cc0c9005a1d0c8a8400d9c42007470e800d015e00e405bc28504e208244324039807202da057c0cf007202bc05bc01d283502be00e80b7001a00b48d380af009e22cc052861b003a004400280d90d9e079c058868511a6068c4e08c8910ae557a06cc01d09e9033e016801d2859032e00e82588073007406492c3001a03cc41d861b10ce0034016801d002200140528a610a0e28cc09d87ad02ca214c59489fd01e24f12006c0c9005a007400691f5015e032c01c8b1f164a2cbc7528b210c021c4c2d980bb014a3ca461b40bb803a00b459286011d4a00fc05880bb03a100e6065800d23ea00b400e8011000a20ac01c813716ee475ca958b8b175a26cc02b80cf0afe00fc05880bb14c1033e2118ec28073004400280cb001a02bc8fa802d003a00e41e1870700b6029443d841101623a84a0089f713f2319c6b28dc918da033c8db9142819f1eb45b68b81174e142c4ba8f07027204d455240398066032c00680af23ea00b400e8011014a00e406780b10cda036428081ea81b300440028ae716d22e049fe958c819f004400280a5005a1a140f58ae704f62da2065c00d015e0074595800d159202be00e81268067219c067400d80b600cc0068015005a04dc8048629014a21ec0088005005a108c98489f91b9227d447289f71aca0024383801d23ca28cca0d8483060a3e843d687f7142a2ca478395df1f261db43c0802b215a02c2015ca750c81005600e8506801b00742838065015e007400a8adf0c0a070c0168b2f15fa00cc5958715142a120c7e88011000a00fc05882bb1652032c49d893f11ea319c6b28dad0d261a5c01585e11eb613440688911147a0032065c3050022001411689e6802b02bc241801d0066032c00a8a32819700b40088005014a500476080b2802b02bc00e8fd1006600b401f80b1203a4bcc008800507b6120c00e81c30c0a3b5400a8cff057624ec49f88f518ce208c6d6941b0d2600ac2d78f5b09a2178406881ed147a4042057c01d23c900ce0578011000a016c052802d003a4b0c669883b00ca04dc8f28483146604ec019850722863e8418288550f6616cc3008a15165227e44fd8dc91b5a1ffc7b3927b0efe2a92032c01d00ca4b0a057c05b005a00744a4887b00cb20ec8f28011000a0294016801d090628cc09d8a610a0e3e8442a92b315bd016e00e934a80af01540658aea80ab18040574039814a0074008803b000a257c8fa861b10462c7c5958b21164a108ca9b402d90e200ec8e2801d803a00b40648187037500b6064801d0d1a18a402981f111a9007600e80390022001402b8055074200b402d81e703ae02c403280c901e632a401d82570e0e4cb432d8f6513d637244da83792939031e4d780ea80eb06e45c5406583e6032202dc02d00aa1644064402d80aa015c02d802d10e205c4782402d803a00e40168011014a015406391d913f636b44fc8dc913ee3594633805703ce4b740eb80b1019201945c38ae717162e145c091ad037244dc228860500e901962de806519162722063c2731d42031c01d402d80ae007401c803f016221b40168867007609cc32d85c11322270c74081c30d8e1814065c613170101d60088005090636e403a84cd15ce28945c48b8503860aec00490b1136e26e44d88dad1eea270c7ad855680b7015c02d803b10e2219c08d405b9076479c00880050072068402d801d00ae0d2408784cd01962dd4a748b7110da1c340528f1f24e5032e41d963b2b39017e01f80b080b72dcc578963b1751015602f886d0072015c11a8039003a015c02d803b00be0154a1e405f80b621ec02b803900be05bc26c810880bf016c01d803f0162196c01c80570192017c1c680cb16ee475c5c581c30c262d746c88bac8197016c01d865b00ae00e4431801d03ce032c06c80ff127a24fc6e48dad087e1dc441440d9805a2e045848e4515d5032e02d803b0cb6015c2ed848302be1fa4057c60515cd017e01d803f0162196c00880050342029c2ed8483021e1fa4642405b90ce004402d81a114de007406380b100ae00e4438886303ce029478f8c150d0a33a40ce80d92406017c08e820d017a263c56e8b050caa443a02dc01d018e21c401c801110ce0294901801d018e02c4433805b00ae00e4438886301f5016e00e887103ce031c02b887110ce036405240578072015c578891700722f0c8cb8039161e00745e78b7310e2079c5e8805b2331015e0578057016102be00e8039002200fc06580c7014a58fc01d8f0b06920d7c1c681a11e3e02bc52793ff0f6e12f202bc01d00ae245c064862519421c1c39e80fb10ce00ec988865b0402210c4f78895103e13b207dc01d03ce0e34318803900220294342922d13ee359437586e9040613046328fcf15a606b435b91f901f607ba02dca9f038d015e48b86310072007402b8b03161a2c4402d8b130a4a03f43b7801d03ce06840088005083a20ac25e81de81fb00740f38039002209bc00240578c62015c02dc87110da06ca02bc009034200e400e81e700b6015c6b88715289d016e00e8039002200144d289ad13622484aa092c9295a541202bc83b10e2079c2d78d70803b0074064403da3362dc200ec057007200f402d963f003a02bc02d803d2c7e) (ReplayFast.packedGroup 6 0x34e06980628153068405441c78e520cfa0ddc38b1219023e82e808e8003000418941b980120a4a0dbc06d07d106ce2208cfa805f1ab401741a78e7635e20d1c61916b102ce1c48c4c807700ec05941a18c12018a0cec28d0195006633a8018832f47c406c418794c6018a073d0bf0942039a0bcc0c5004500160028f3a82e300149ba416f800a152a0b6c0051821059e002821482cb00145654073800a01ca0afc0050bcd054e0028fd4829f00146234115800a04520a6c0052025052e0028522827f00144f6413b800a544a09bc0051c4d04b60029474825700141bb4129800a4d4a093c00523a904760028bf88237001494c4117800a4442087c0051f4504260028a82820b001452340ff800a0eba07ec005076103ee00283b281e7001458a40f1800a2912074c00516f1037e002887c81b300145ed40cf800a2d2a065c00517c1031e002887e818300145c640bd800a18b205dc005175d02ce002860c815f001431740a7800a2cc2052c00515ed024e0028bd280cb00143a24063800a2f2202dc0050e8d01560028bf280971b3c370403f800a4e7a01dc005148e02fc5fc403980fe28041a2402f89c218842f8402d928a28ac43240238ba6175c30c9082803b14ac31e4017800a47cc5a5902d16f1005600292d2802300142ea8333066e12740ee81fb275603d41d8400f87f238fa006c0050441002e00580ab02a2052c014844b06ba08bc35b902f0be5002e0f0948106b90016005801d03ce0014058800d10e621bc0cb40058016001400e80c9001a00e41ce81d71e6d002e3678005802e505c006803901920e7400784f3000a002c79a88731072479cace80c3025a04140298261080a0b02005c6e5000a005400580a5003a475c00786011b7d0016006886f000a1b9400e800d007203241ce800f09e6008c8f38ca90e92032437280050202029401191e7003a00ec005800f09e600b404980b10cb60042016c1010dca0074064800f09e602f432a801195b6513a005c00d10e619fc006803901920e74008803b04e632a40058800800b003401c839d001e004400285db0c0e133400a80a5005a106c21781a11f9e0d5c10180cd0bc6319c4fb8023007609cc007802f00671c3471d402f803a5422016d537001d007643b800c802f0034439803a801f0324006800f003a21dc3128015014a00b4017803300720e749328ca9009e1c1c01f805500c63f3c65e805b040603dc91891f9002e4aac3af804a80c700cc0069265009e1894221847d22c613842ca844718d229fc52893011c29016e00687ad073a32a43838fcf197a080c07b923123f219fc8c24055801a21cc43b802f232d012e35b80890b2a13ac53f92e4807f003443b802f10e600eca0b80a5002200140d0842f001a00e443992652b3a00ec019803f0b161eb4106836d19d100fe0528011000a0684217800d10ee00e41ce8ca90e0e21cc932959d00662c4c1068301123a246c62089f70dda07a426080168073008c9614033801a0e9c0e5402f801a21cc094402d8046479a007c5db001a003c1c8801d10ee280c439886f014a00bc0588033005a04da019c5db001a21cc1c881cb140606dc961402f801a189443983910022072c50192c31072301400581ef064e2a1c28f81d908fa3502016c03b02a61eb48cb401d801a21cc8d6400f803a0034439800e803b0684006801d10e600340d0886f0076004400280a52b3a035c420808c804721cc006401d80220014241800d074e072c02a8ae701ae0074058803f014a10bc8608854803b0044002905318ce27dc00a8ca701490056437800d802a20ac006857f00660072006c01d104e00340d0802d003a0d84008800507b6107401c823900462e9c5e392b9146a2e8c653808d1ad62bbc4fb89f513fa037c06e8c6711c622541de802f03aa570c5c2860104321eb41a3401d803a012c02d8b28809700740258b2880b700340d0801d00462c94752802d165e00e411c801129f2570c59085b30e3e180402d80a5018245dc4fb89f913f62cac4aa8dc91b5a37c43658b23110612ac77b87811a51016e00e80392b862c84011805a809700740118b25001a06840088005083a00e4415804b0afe00fc6b195c31642016e4128b231be202ec595404b801a068400e8023164a3a940168b2f142a0044002841d007204fca678d6b011a570c4fb89f513f227ec06e8b2118ce238c6e48dad0b6645dc6b6871f0c0213147b386cb165637c4591865718fa3bdc1e286a48073008c00e8011001a0684016800500b6029478f806523ca28cc28381370906329c1b3830500963e844fc89fd06ea28545948dc9112a1c84807816707ba29748708aa08047032400e85070072176c00681a1005a018c37280a7004603cc43d40238022001400681a100c600e42ed86e5014e029420e861b003a00b42998dd9034e32741ed80b31226238c09b80231df644647f389f71bfe246c26584c714f9018e00e80af1656096400e8b2900722c840168b2f001a06840088005083a14cc2488afd060a207c01d8063201e34740b383d9237a02c43678011000a00740168b2f142a079c596961b018e375a031c00d03420044002882b127624dc48d8c8900c502be00e80af019628ca057c02d25e600340d083610022001420e882b1d7e24ec49b891b1046322401d806380c6077a01cc05b001a)))) (q (q (q (ReplayFast.packedGroup 6 0x29540c4842d037a1f2c42c8075113101b6020857f0d0a03643bd87790ede00143a8806d013e190434288e509c5027e3a8857f0f7a1eec34280e901e2106c216813714e2228432e81c10c7a23944c889f50aba1b242fd820709e604740848097981603bc604406d81b21d44020857f0f7a00143dd87a3027e01ec01585810d0a03a40b4877b0ef21dbc078812f00da106c2168cc714e2029c03a8909114219740e083e702c218e44c08985122a22546af89be80db15fc342876d10aa27d44fe88e5112a01b4635893080db03a407880a700da01d6053835f0256043c07380f280db1a144a088a314aa00947cd8638805701042bf80e900ea0024020857f01d2108c34280f101b21de43bd809710b227dc4d888e511c604fc0b4876d0eb618e413f82810caa197401586411096228c2478139077629540b8806d0af63fac060822d0ff5025e47286850f761ef43a880970cba228c52a81390c81025e3dd87bd0ea218f409c8135157901d64fa88f680db1de43bd88a3077a0efc3a9827f050204e453a8a55094e130c24b404182d221a409f403f82d2498c876868100aa3d645e28bc315de577c3ba877309a605aa016c09f007e01543b68171005a115412c921b015e02240b480410f460bc417684e9241e42cc1af902702c605a440c8187146a2bbc5ad8b0d105e12fc4ec89dd1b9222547ec860b1da901063b680af011205a412c84552436013c02d82cd00aa219433f886b02c65294063835d0bd617bc3f8810900ea20bc4ec89db188223346d68f3303a201040eb80a301a6127486486d900da078c0e7809681a704242e886551bee0a842ae40c78cfe0964027805b04521b6425084a3093a031c2fd87f10211031e0b48163294a01543b6882f13b627746d68895018e212c32a80d303321b1a063c1630eda0f647f5884909da15e40cc85a70d95022622a921b010a022402f87d50dae1b5407a80db06ba0ba4859876b046a01ac2b4815710960cb405540af88aa486c98886d7018e0e1c36a80da805b00fc04f8171002a25143b6886b031e058c0b4802d0fbe16842cb859d178203248b185f10bf2042403a80cd015e37dca5d884b0af20f6425a85cd0db208f410889dd112a02ce40c84ec815f01d4084816902c61db420680710422276c4668819030901067108040805b1db40c78169128a00b47728bec805b251443282430eda063c4358197071201c47f58849081e41ec057916300ca0144566921f0166175c01684990db102be4a28865048602bc090823c815f251436c84a109463a6c2d285b7015d01c61c4884b27b60ccc0c181f703f637dc038419986961dbc0e18af4832f2194121857b241621ac20d816902c6176c19d805f032e458c064419780ea042402a876d294a08444ec89db1b9232bc4668dad1e6606640cb8f5900b22f0a0ccc21113ba22544ed8dad119a52945b08b1315ea0114071880d1f3606620cbc76f15e612fc588416396ee058c5ba418f928a017c0c786d50dae1af407a80ab0dfe17e40d48243089e217c2cc815700d238ba0c7c18f209a217c82d80f706ae0e2436b8232831f2514432824324161b5c36a80f50bf217cc2708599015e098c71781bb016a044204fc6cf002a21a40cb90270d9e005404f818f032d027e0b886cf002a027c0cb8445048621a42bd805f0ede09740d39225029e01d40668b71146a1844105923d174d082e2d9868120a625dc6338dc91326082a12ec76f02e21b3c00a809f032e111420d8b71161a12fc0ad8aee84171b2c0de8158832f21a40b4409f802a1b3c434809f02d30364065876f00c5027e369801502e21b3c064886b0b8a05a41b2922b10d205bc02f86d102b63cdc5aa835f105e27444ed8a07119a36b404f820b02de20bc4ed88cd1e66277444a8dad13a2281c4ec8dc913a6239441d868120a60334055812f04ba0d2c5888b7515e6065c7ad90d90a4206fc1f6425d82de20ec3b787750ee618ec5b88aef161a13b432e852107d9027e1b28f3317b22eb45e38b7713662bd4931877b0ef2070c0df888d0d9637d445f806709f2027a105cbab0ede2e9a020c041173905a61428fcb10ca45a410540378c2216cc7248036828b05144c8403782d21ea401b41c78cb2097a0acc7750ee607040ac88a3050501f63088729105e276c6d68f3f037a071c32a85b31c92017c76d89dd112a274450389d91b92213493184c90d4a2a243e182dd00f9086e2108139077d028e3dc821a80b316cc3088fd90fea1ff417e80590996097434388b1113e098405181c30abe1d2a130c6cd0ac2097e32e8a8080b316cc3fe82fd055a3f64308850309fa157c8238f3f0d9a1a1c341865d00b109762d986cb1db6028a12dcbfb019e0d9c0794259a1fa0bbc6c24257860e0c320cbc197132d09360828fbe846301b4118424b8c621ada0aac63102a90926318854c846b18c42a4422d8c62153a0abc63102ad089e31886b08163194405842218c9602c210cc64d016108569d880b082a305440584147828e02c2109c5430161082633980b08287050c0584149829202c2100c66d016107ce29f80b083e319c405841ef8d4e02c20f6c545016107ae35180b083d314ec05841e78a8e02c20efc541016107761b38aa083b70be417f40818f4a02020ecc7e70e15075e08489c883a304246f141cb8c26096a0d0c6010655) (ReplayFast.packedGroup 6 0x2ec2c08185083a06042bf81771ade49bc05841818306061400b816324ba02fc06080bb01d2030c0888df70bae129401d818110d217840ce814f12ee319c6e48caf1326371c0cb8092830b005c0b180c3022237dc2eb81991fd612d4066835f066a07dc055812f07b2497401d818102d202fc06780bb0182160419e81770afe017c434819d029e0efc0c2892c8333005c1af8ff2822310340884197818216cc36588830d9e000a0c2c5b312b236b480f86cb0caa06d42eb8123094a41fa0c1cc01001906060b6866f06d638ca0bbc35f002e05a40b1925d0186003460080cf02da31fc4fa88e30b023fcc0b5c3d91fd6383433a812f0bae12d419a81f7015505a61fe8ff282c7096c5fe80e882c3066c629405980be11ac81388910212015441789d9195e276c4668f331b5a372402c88191eb1051e07480cb01b2000c04980a501821e9469f89c3139626c46d681cb19e1046602a882f13b2276c6e48caf119a36b4799800d10322f1c5e18f5900b22e1207fc619003203fc7f581fb066e0136026802c81ff1e740a3404d88d20064190886b009a016c07f81a302e201fc7f58a76809b006430c804d02c23fac0fd81a309ba29441348330805b006423488690642186460985f30be2137470a802d009a07d405f8feb27b64654a93906e805b18642f985f109ba38544348c1300aa21ac00c8469005a03a403180cb01b2000c04980f30f4a355441383052b76270c4e680a7019e26c444a80c31fd603dc62a80a5199e47ac4f383b70b0100b660988690c3217cc2f884dd1c2a015400c886b02e20c8c0618feb03f229dc093835f005a002440c8bc7030e2f145e18cf11cb620ba026c06902c605842f98fb91c2a0134076811903ea0874187826a82c713747f1804d14a1058642e8945061e19240b082890db105864a2886110ba510c32486d8828f01bc6fb85d30302212a040c7130101050e20392ce825308041ec884d0cfe1a2c1108219025e037c20384090ace175c7a98edf077e2d5a03ccc9f0402058403c840907ee102c42a88531a0e19fc11082190ace077c89e85d10bae13fc069814680f3215464f8201109619fc34582210432050c094814704020864110816119ca3e4462885d10bae187403c8f53216644f40699436828f26cc5118baa8253080400f81750251050e100884b043208840b1801f0f2607b40f3875d028605d40a389050052175c01185090a364c24115870482c714aca1b8c13257226ccb028baa82c3213406f40798402106c426807910aa19fc110821903524bfc094cf910bad01e6100811b08da10ec2408129017a174c03c85b91ea608642cd80b0825308040208221043207a410981490b7204a487d802282a715a41244151a3d201fa0a0c6d70daa3eca09fc6910d1e213c3fe82ad1f4a0d3412b413d83be0882099c149016104ae4fa8009291104a60a88218821f0adc188914c8007000c03140fb8d9618d41df40e78c72237c36340db818203c405d811d098a3b6c53a40c78a56088205ac3d5217a04f2042c085027a023a003ca5511fa1d6c68f8007092a351c676870f042d003e49886d3041207c4368806f02a206dc00780b524c201040a940039c42000a020c1ef03d600a2001c13f02d221d4001402b8356055a001c13f00f60364020857f02d21db407480030402212c1ec802b0b02108c0458093095a27d447180c70bae174c03680b1025e04a2063c57f01d2160421180d9012612b44fe889513ea238c00283d9015e027c2e880c7043219fc2cd80db0c3a18642f580a501823e34386835f1562005a06dc67f0bf615fc21180d9012612b44fe889501760c9c01287e50182189c05281c31f1a11dcb07837d05ee169c07987411029031e2c083d9025e0efa045c57f01d21604211820110960f6404b8181015e027c2e880c7043204bc89e80d30176022c68340d38c3a17e47a984e7154d031e2c083d901d215fc33f859b018e1f2c0e480290c3a17ac2f480a501a6330400b93b881a708bc85f835916aa03ea063c57f01d2160421181ef035e06c405d8d0713fa225406380c302e1031e1ec80e9014a3e341af8357002d02be11093b50161027e7818dd5283a086204bc57f01d2080442583d90bae174c0368201016204bc0b3858108462154045c9f511c604a2036cf030ace3e4487482192976145c0bb8dde805708044988827014d009606c8093000a19f420a4003827e01ec020876d005601b4001857f0d0a03a4215885913ea239401283ea80eb17d407a849d14a20504027402580ea1602001c06d027e01ec0158581008215fc3b68003004a01d632a893102e1009606c868510a227d4472852f0c71000e036807b00561604020857f0d0a03a409f80d90ef61de43b780f10eda000c0498e2913ee27d44fd89fd1aca23946d68895004a1574045920700ea019c2da8967115a04cc31d408b838206f455e40758e1a13dc374402581d203c432a865d109624c445488a307b2029c4878a55085a06f40128477021e0c22001c13f00561604020857f0d0a03a406c81690ef61de43b780f10eda01d404f81c10116106c2168137000625ac04b8d030ab9025e2fd80af012e48fc08440af8afe02ec30085b5240d022e2bf86850115027e3b680750d0a03a407888a314aa10b404540758d0a03a407886550cba212c49888a307b2)) (q (ReplayFast.packedGroup 6 0x5fc425418383fe34fa0bac0d30afe21a422e80cb00be033c07480a5038605d405d816d05aa445c4bd85b3119e030446380ad046201bc0c0c4b70bad05d607480a50386034c2bf88690196017c067801702ea06041ec83fd1fd611d42c08019127224fc060810911c636b42d980fb05bd0606069857f10d2017c4258177029e051c0bfd0c51e9505ee69f89c3139626c46d681cb216105de30c84df02ee03f453b417790d2186426f86d301fd05d6069857f10d2117402f80cf01d2106c20e858107fa24c41e782bd00de00648d5814f16aa051a069c00301b2033c074842901a61f3425e40d3819e03a406981698caa08046ac81638d0a05ea008cb550021034e07480cf01a602ec64880a502c6536405d80630182009406185d70da2420a0b1c0d901d2033c06980bb190227d447189f718ce246c64880a5018605b4214884d00c603c400b89312976212c2c0855102060f6466880c1023a38341de8025098a075413e8a750115034e0b480e9002e497c067842901b2058c42a8d59095a059c10c80931f9231e42f98f9101a6175a0b4c0cf01d210a433f8855109a005c0b180bb044e324405280c329b2175c8628931012d058e4fe88950006036492f80a5038611d41ec884b19e6060c0bc411786ae45aca9381af10c901ae035823d0bae12d407a8a53015611240ab40f788c246ea01dc32f02ee060403f84a30af2203c4098acc802f00ec00b80f6822b108c6b740ef8cea02f40d8843280af03bc05e85d2802f015c33a801706be118c0618777022a07dc2eb84b5292602ac0be812304aa0dba08ac03b001a0dfc40c8b0c820712dc3f040f798060e04075c81915dd015e01d801706be3fac3bb83330662031403781fb07c500ee00b835f00ae033407584630eee0b1401d80e1a1aa0d6201dc0eb0186005c3bb8463058a37dc7c080bb081e3fac01a810100ae033419d8323047253640fb83850bae248c25a88c1013a02ac070818902ae017c01d40eb81d2005c1af80a506fa03cc0c280eb1fd601bc062833281d70d7c00b80e9014a0df407981851bee03ac19980ef0ba60ff42c080f700be05d405e40eb80d60d7c00b80e9014a0df407981851bee015c066922501d60544081801902da212c085c06b003e0364049856b19e615c402a810b06ae1284030410b81961e94558857e8207005c07480a506fa03cc0c28df7003e015c06692250126018c060870d020633cc06f8107828e017a081c01701d20df444d80f281d7005c07480a506fa03cc0c28df700ae03341af80eb02061734658843281d70ff42c086b900d60d7c00b80e9014a0df40798057019a48940c28df7020e1db46e8856b183a02bc032c0d90126032c3d28055014a0334078835706b2285c1018065003202ec0b680d5022a0aec4d289b101d50196028806504e9040e00b80e9014a0df407981851bee0d7c1fe8057019a48940498103020e0d5c1ac8223043e01fc36a84a10946036405785790b4e32b42bf8243241a16dc09640f781d20df407980630afe108c08580bb01ee0672085c57f0182005c0748057019a0df407992250126041c0bf803a80af03a400b8057021603cc1be80a508c6030c3bb8627058a3fac6fb890682170d7c00b80e900ae00842bf81851bee536407780c500de006405d81b1020a01fc0b181f30ff6037a010c1851bee21a40d3805501de03140378019030a37dc07780ad034e024c43480cb00be5364052823909e602ec0d8816d020a414c0e1897712f6319c6e488cf132606fc7ad807f02161b5401080d90f4a38aa077c3330bae12dc7f54057802e03040778869029e032c0b480f3030a37dc02b80c324ba056c2eb80bb023a024c252851880af005c077816901e621a40a7805f01d20d7c0288057016e05d4032910b00fe1b540a34057802e05a40798869029e030405d8057035a080c8288116835b0d7c00b81b1030a37dc1ac8355035a45ac05e83448363087c28f416981d2005c11c837d014a118c3bb82c5097503be03180e9002e0d7c0b480bb01ee06740798f3723a60df407780a4833b080400b835f24ba01440ce83fd1fd606c42eb823d1f2212d407a822106b2088c02041b18d7202bc0bb81f300fd06761af83330337212c0ccc0c519e6037a07bc017018203a41af8175018a030c052805106fa03cc0c28df701ee0ff455f8a770662007c0a88fdb032f02140aa4185881a54b207bc0e90afe1604211801702ea030c052837d01e603141af80f7003e054406c800303071b4400284bc81ef03a400b8175018602941be80f30afe0d7c35c868502ee01fc07b922506b2024c101818481ef03cc2bf80f703060d541018117030b1c3444986d501b1060e1a992ef08bd05de10f817721c906062e684b50866294c10f817786b209ac0d682e508bd05d61af833506660b141fe8feb081e37dc7c085d30bae029425a837d01e608f452980f51e4a055c05541698afe03a400b835f0bb600ec08e81638bb6004c6b7841b084616041fe803507a242cc19983310d6a05d48758943244a007c002403b8bb603a41af803b018602941be80f30186080405e812d1f2202bc0589165120a24c201dc2010bb60d7c19982310bae0ff47f58f910aea02c411081ab01be168c1939205012d005e1af80170186058c92e80bf02d200ec0888df70bae3e440c180e9019e) (ReplayFast.packedGroup 6 0x175a00dc0c10eee0294434878b021215fc42581c30caa08046fb86852a5a1b1c0798993131e01144648c89022623dc42a80ad0b02106c41b4005803a03a4078801701b2000c00d8655040237dc33a82a1081a54b43bb80f3014a070c00280cb02de0c141d280c1004a00d40b681050d8e039c4c88995133623946e488950c76156c8f5819521b62aa201ac7772a5a013c30c8469016e0c8402d8f7119f2173c50586d8804b03a4001801b003a37dc2068005019654b40b780f3060a080406c82410afd001600d80e9003a37dc2068777014a070c06c82010caa21a42bf8685004a13cc00280bb020a1a7c36380e71326263c298852f18ce32247268ffb0cf20252002c017003a006c32a82011bee103403187772a5a03cc07480a5038621a42bf8685004a1f9c15080350b0200442bf84230d0a070c06c800301e2024c0028ffb13c253eca4c89fb07be36b434d4035803a006c32a82011bee10343bb80e9014a070c434857f0d0a009430c839300221b6400284dd240e169c03a4025821200860a286c68037000c06c801d0036118c061803507161ddc7c082c51fd602ec08180c1023a00840658d9b02b6024a010c0630b02007407488690f2a15fc0128097022a033491280e08037000c06c80e901e2005c05281c30036032c033808b07b20ff47f5858100d200642bf80bb02da041402f806305760084079816f1c023b54083893d126e042c15a8a5d0272035445a4021802e03a4052801b01160ff4034857f003a017c0338feb003204142c0840d00060e240d3805700421ae4032408b80ce006c06580e9014a070c00180d9003a03c400b80df00be212c031802d017605b4082808b0b020aec04d80f302de380406d80ad020e042c8f5893b127a232415a810d01aa2972085c4210c16297476a82b51279041e36589c71af5036e425823103021e7204dc01d0036019c06f884b005a05b40748389030a069c199802102a21e74066810a811711647e9844f1c6e0ba4729402d803211a430c879d0486174c26f82bd058600b40f0885d05ea2512033c01b014a0074074801700ce0ff47f580690afe017c0a78147016e02f4369843280d316041ec87cd08463e3449c893711c6322442b86850251019e060801b0196029400e80e900ce018c0a78107016e05b436f80f30712346a033c0df00370294074801710d215fc034801b07b20ff47f585810032108c7c6958b0175006e034806309e621a42bf87e701d202940e180d9003a03c4425879719e61e540ae80c5066e0ccc1c480f303fa43ac00d8023017605b408280670b02133c405808a80cf3ddc4fb89f913f6319c15a8dad1eb61b2c6fa806681172e841ea90b30292106c1248227186a31d2034c0d910d215fc07480a50386005c03483d907fa3fac2c0879508463e34a7d89370126322447b808a80d301a405e884b143e33ca034c01d10961e5c67980c502f20cdc199801b200d01260ef80ae803b0074065804900c6033c07480f1002e037c02f80db018601a432a8df70cea2124422809b054203cc0b78305026a189c87386cf0baa079415c809309661a2410687a30f621ebc123876b197223d411a893d138a166c90e841b03b904d602f80cb018203fc05d82af0d9e024a07fd2590c3a3e4425c849927863a6a034c0c301963e0405d80691fd6040c060805f0bae1b3c2528093236e3df46e34069a9b2212c00f80690186136c87381fd00362a4a06dc04901b637dc42480fb028207ec07e40fb8daa1af419b40db803a012406f80cf01d2005c046858101b603ec30c86d709bd03ee05280bb020a05b487f40dd8daa05e206dc05f0b02033c20e80a50386032c06081090b66034c1ec847505be24e449f88e31b5a03ea069c01f0736212a046c3fd1262007c3c885b9018a03f423f81f704890076024874f019e03a400b88690f1615fc09b80d30186023432a82011bee212404d8d590d0a03cc4fb89f51236239400e85810d9e04ea00ec291036e43c4097801d2375023606180cf126252ec4258f810b02040c1ec80bb02da3fdc04689f713ea27ec4fe80dd1236319c4718dad112a0d0c70683bd08ea11cc0ea81c10546036c0c540d390d204dc2bf80490f16033c0748017014a05a406789312976212c2c083d91f1a24e449b88e319120efc6ac812f03be02c2024c0d30afe21a4065800301b2018c06780e9002e04d432a8df7081a03fc08080c3022203cc0b7830502ea13cc31390e70baa079425286e31342267447d88951386093c68e8d7b0ab601242d5823682eb032c079830502de017c06780c11a7a27144e58d651b5a4a7480f809301761b4c30e86d1007103fe09a8df7081a1954069857f10d2032c02f80d9019e03a400b80a51d0602ec0ba817b0b0210740088093047603fc07940118c32004463c417b88d2260c894894524ae547a0bac0a5026a37dc150865501a615fc43480cb01b2017c0018063019e03a407880c1029e051c2d9910f02f60e944c889950f561ea418288e501e607ec0ba8581083a0b7c1f583df0d0e2aa454084a90ac505d65aa8de0826b034c2bf886900060364074801708ba05d40618135020608c4037413580be497c05d816d10d2032c03180cf01e203040a785b31b36024c0c187ab0f5206241ec83fd1fd616042a8841d037204e409a8a551502257454f87fe8313))) (q (q (ReplayFast.packedGroup 6 0x212a01ec02d005221a400d80971096175c25b80db0f3900b60148869003600b46fb86750b9e172c0308b55009a00f2030c8692a5a013c044402d805221a400d884b00c200b40bb40618052212c3b68869000a005c082803d16aa015441789d91b92018440c8b71178e2c347ac9545178501864258b5510d20e240c281510f3a48cc25081170ae2018201ec029000a21a400b8b55015a041402a82ce80530014014877709b6439c875803d0caa0804032924502c6327a032c41b21663c7a01ec02929b2006a014c01b005202541008df7007a18642ea84b3066e036c0fc80f518d217cc05584e10356092a01ec0951bee080432a800500ca54b404f81050012206495c803d01cd025600d802901be212c26793ef012a0cdc3f58332812b174c2eb84b30a120cdc19980fd03ee094c38286d880df02c478182188053005c002801b018a025400c806f005254b40cd8b5501aa274464480e9040100a600d80950336195410080f100520a645aa8163011500a61dc80c5003201bc30c839312860f94093807f0e8213740d185bb005239642f840f18036031400c806f000a0a6434282a681ab1c6441780b99032061a04ac01b000a005c0828065033619541008df70cea173c2e5952d009e022404f8095017220bc3838819001a14a495c8b5b0b4e3b3a05cc10513a2276c6448a071b5a021c047873309f6393204ac0050336195410080651bee54b404f8105002e0e4c03f8095105e1b4438c409593a627444ed88e5191236b404a808e813f2df45e68afb1632034c7424095993e1a5481d408f81a60932044cf7116aa016a043d1d9193e4f7c3374065800a00e640c829915de14dc5d34021815e027c2e8401b803637dc01c806500421b3c002801710d2053c3c9867501fe047441789d91882030c0888777012900e60328021003637dc3c986d701aa009436a80bd0071019600d8df7004219d433b8201000a005c06f806501861ddc08885df00d2021c6719258810f3c7c08e808880d347dc14881b7011e02e40aa823501ed0196010801b01be37dc36b86770402019403480d5066e1b5415c80f5015603c4025c02b02ae17e4043804a81e3023c5d084d701ed035600d8065012f036c6fb40698cea02f486485d480cb08fc010c01b0cea19dc6fb82010caa0014010886900ca01a492c861d097212642f8867f054d01a600d802110d201940618df702221ddc33a85bf029e19dc1008655000a005c08e882f13a627644e889db11ca37246108a071b5a01a406a86d3018621a404b8ff281ab4b2498f901f2875025e86486d1087a02ac097802b02ae06a443287a308ce0a5c5b64069836e20dc894845310be21840aa81530b4a130493191de80cb006c0108869029e19540028017021220bc4ed8dad10322bbc5b88b85221e2f1a02cc0590019008600d86750cee37dc1008655000a005c03280c30eee04442ef806924b212e404b8021001a41d4235409788fe065c0db40698bbe047441789d313a2239464480971e3e01a204bc1b7025e034c31d4065803619d48648017003604240028df700ca54b42ef882f13a2322419d86770402195406a85d5066e02f40fc85db020606dc04280f1012d040e4ee889513b623344e88c890bbe04242be810317222df457d8b671b621a1c34180e28207274c472868507d503c619b81f9036e20dc04286d127e6106c22592290bf219fc64f80f081ab001400b801b021237dc032952d0bbe20bc4e88c89040203545aa80e981d2022c92240e98b9619dc1008393128601fc19884a10be217d4929834f02aa0f4206ac017021200142ef882f13a2281c5aa80d481c3206401e4065803637dc03280db866e07e406d4065802e001400d820101c22d5403240e18036005c0028201021203841dc80511bee1954087894316aa24cc00e94f513a2194c64480e91b4203c65be8db115f503a6342924481c3053c14c882f13a2322434290b681b70cdc0fd816481a71a043428bb28037034c00d40d590322e145d391b71785026e425878b01bd006e00d884b10d2017c00280170136497c084817f0231026e42590c50259025e0aa86d8812b2064a83408b8d0a476200dc84b218a006a044c82f00eb27446448069993e4912033c1091e3e327c34289f713ea27ec0a688c9123623946d68f3310320fac5778b85168600f45ad86591e72379c21b847508f2201c1688a5480cb042400e802193a2322414c8f1f193d007638b882e803706642eb4005802e03a400e800500360f641fe8feb1092211c01084b700af1b5435e85d6808f108c9dc8d068067030c081402180c603c4060802100be21a4065814f0b66009405d816d023a1b3c04982af099a46dc01981a10cba36e44bb8c6705b6070c0de87af1b92264c1d58046804b1b3c02b40218b0215fc2118021017603043679537012500862bf925f0daa1af42eb80a51f223e340b394c8803700743bb80a5000a03a40e1801b00be009432a88450d9e015c0b6802080af02240c740259096007c3c980c5066e0ccc1c4897c803700743bb80a501d2070c00d80050afe037c3c5884b0dae195410086770d0a002c010c1050041002e30c86d50d7a4f2c07a84e1001602ac01585f28037007400280e9002e006c06580c10eee029407486d5004a19546fb952d0d9e03cc7228092804b212c00f9083018a) (ReplayFast.packedGroup 6 0xa6464f89f713ea319c67088e3105e177c40c839f174e2d0c5ad9053019a05aa008c00b1fd619d40038033000a497c08e80c30aa20ff41ec801701be00b42eb879500da01bc25a856d044206ac33f90390b46004400e882f0e0e177c40a8fad04a243ca008c9d1191233045268b4f01422d9a003c00b1fd6001400b8011000e017c4348021003200c405b8058804300340058feb0cea009c25b8057000a038400b800500163fac003805f10d20044013802b020a20bc01089db119a3ccc20d89dd112a36b44e88a0709e615441ec847b005e4c9c1c481a721ca045c36c402f85a6058434083511bea1b2c0e380f8805705bc0d380548043001400583d9002e0082013c00b0022001c08288691fd60f640028017029e20bc4ee889501660e24077400780163fac003801907fa0f640028017001a206414c8aef174e011c5ad4007801a002c0088027000e00c400b8109000a00bc4ed88cd1e66277444a89d1191227646208caf13a6238c67080df00a20ff41ec802b083600d457d8b6717222f7c10d800500163fac33a8bcd0e460ff45b385db0f2a0cec01c8bd70146038c0c98389007601aa01cc33b24562d542be85d7008a038c25285a90a0900d620d808b27fa4e8c211922b15c60ac40ed857c8063103c1fe86d70daa1af407a804b015500ae4e889dd1912225423a8c9f2bf1001e006800b07fa3fac206801101be009c0188017000a042401789dd112a276c6d688cd13a232244ec8c4113a626c42ed87e7067615441ec85c5107600ac20d8035000e2f3457d8b6717222f7c1a087230386108420f80a308f622b445380e31212261c4c583090d4201743348db0800f0424216842b08464ff49d493a315c60ac439181c319ea01dc48093f727da34ec00381d518ad00d61fe8feb081a00c401687950cea2d548b685d7008201b411040318f2a19d40ef86d70daa088407a81ef008203dc9b38f20805f007441786d30da2177c07a92248057274c4e889db13ba238c64488cd112a3ccc23984752bf2070c0e0819115c5009e084801100163fac33a855107fa0f640028017017a10cc0e9802d006227446448a07006a1d3c0138b6916fa2b945a88b6d0cde327c21890ed158e1314000402793a2281c64489d311ca0424017802b0072435c21180270b1a39345ab403593a2281c644803516fa2db464f808721da106c209403593a2281c64481d3021200bc015803500732d9c5c88bb3083e1a0493190ed098a132400040358836435c0438423109e381c6d28b5680631b4c00e402f93a2277464488951e8a00aa016c675003601242e9402b95d62b8c32f8afa804f10b4215842314aa2d5c47e905701a200c2008c01110d2002c7f583fd000a005c013801900be20645d386810151009e1ec8025004d00a68e88b60804f0034084814f105e00864ee88950041009640c8d7e8043038423a401180163fac002801100160ff40028017004200ac14c40218212008406f800b1fd61e441fe8f1f0cea103c1ec8005002e077c05782210162175c2e9867f035604bc2b680bd01ee316c020827702ca48243678707003a277444a8027001a0f044b284748043002c7f580050022002c1fe8f1f07b2001400b802500520084015c067001900a6084882f01d627446448c9f172220345be4025802e001400583fd1fd619d401c80df0f2a116c2a8840d07b2006c01286d3053a2d542eb806d00de12d4110821502ca01043e583151855009638b8109003a276c4668f3313ba22544e88c8913a6238c78f8025004f2e445be880d15f500964298bf5294211cc23a81c1032100865c887231799006e01085d28023006401c400b800a005c00d80110016030c3bb8627066e136c0f290eb004e017c43480250caa37dc33b8675108a07e42ea86cf096600a401780ed046a4f0a014c16f00be0d9441789d313a223946108a0700524c7c87680cd015604bc233402982de0d9441789d9197202441ea81cd24de049440c8043178e2c347518534804f002c00d84db0022030c19b90eb0c4e1ddc002801700ca00941008df70cee19d406f81f90baa01a425986cf0e32009c9d580ab0056055c2fb819f0a19009e1b2882f13a232246108c9f2195009600d94d90017004400d80271bee19d442280292a5a1b3c027800b10d2009402d80fb057200d4016814b0b92149a016c0990b3200b201ac3210aca00b63e9876a8017005c0028027002200a43678df72a5a03544ed8dad13a232244e988e5108a1b5c33b82010caa006c005808f013e1a5486b86390f4614ac3b582b901f500a60138df701b608fc00840278022001400b884b003e1db43c580c5005200b419b83330daa0e24011816f21d604144178fd313a627644ed89dd133a37246d68895004e20645778b71178e2c342908b5a805b004400f884b0f16001400b808d01ba057c0d286cf00aa20644178aef174e35fc66689d08053026c008c01b000a005c014805f10d200b406187770c4e02fc87381e5006a19546fb82a103f21754259809d007a004436c403d82de0d94417881913a627644ee8a3516e22f145d38b43178e2c3475188e5197222542338681048e436c31c82050a5900d606180331906212a016c02910d2017c00d8005005a00f4199838902de013432a8df70cea00d440c8aef22fe2dc2026c03d005a0ccc1c48337129e)) (q (ReplayFast.packedGroup 6 0x2407985db0d1621444fb8c671aca52dc7c995df299603249678021020a029400090568013007c0038005005e001c031800f0176032c004802b01b100260648007019600b404987ad00220154007800502da002442889f71aca1bac10180130f22020c0b84013840200146f9884a8013003c0038005019205b401680cb012600441c780bb226a27d4472817107d6101c74880088023001c00880190afd004600380cb00220364031800f005602ea008c007000a00bc007800700c600b40188093019600143d680c9002203940b84011801e05b406780bb020a029406b80130022009c2c08363014d00c600380930176032c00280c1041e01ec0b69124805b001c002802d005f21ac2bf402d800e018c36780d9001e02ec065802ba20a00964fa89b10261003e007801f90ea0012007c00502e2001c435857f001e000c06c87cd0192007c02a80250053001c03180cb018200a469f8167138614ac4d8896e803f0324003800f01b200140b8886b0afe007c012802980c6032c060814f1b99007e00286850402047a007c171000a03240078025041d001e002886b000d00664358004800f001c14c400f800a101c79540098caa007a003d027000a05c4203800708de00a4003800502e20e1c4ad8407001205bc40c818715de2f145868383105e27446448d5314464ae420d848d06aa002e171831a801300a4003800502e20e1c83e84072a5a206451a81872c022f14015800f25722e9c6a989f713ea27ec064800918ce35944d88dad010605446fb8757007e002c0f980ae801f2f0c5e2800512b607dc203952d20fa06cc14d800f0192020c6fb801900e22e143b69233010202ba015d261244900a60038171005220640c38aef005605bc58686cf003a0e0c5e192b9105e1eb4555402b82e2001c002907d080e54b406480c51bee007a014c005080e001c3bb8bec8043001420380c50402007a00ec0c9000a41f4107801926023d1a007c005087240d2005c005071e0fdc21c892702e640d43e8951d21ca0a6a003c00702e203240a18004800f001c0b78e8d0016003c40c8187181a0c5a007d0270016001c74688191686061c5ad842f0e221fb2005d02717fe05c400e80071d1a05bc00288192c022f140c38b0d105e27644e88c4119124a744298d531786106c34292b92056002c8758b552061002e00283f7001e3394369800b20d640c200ec0c9063a0012008c2010021001e0038bec802300141fb884b003e04cc0f6876308da40d2003c0b9000a00740038011040200a400d8619004227d44d88171080e047c42584ff0eda002440c87571789008668a8e3300424f72014c02702e10046003801d02e200940139027002220644fb92b916862bbc5d38c671ce5009e002840707320502012c0050032020a003c00507ee05c41cc844d224208943788cc51bee001c05a808500fe3a4408f815500aa13fc11088190cfe2d0c5778371214100862178078803b05c4002801d041e053c2038399023e19541008df7004227444ed8c891b5a435c64f841b109e4004a8e401d82e2053c813801d004320649b7882e803b053c11c800508ca274c4ec89d11362372464480211a2a0c5c03c8685027e3b44100801c8043274464489d91b9200141cc8407224208943788df7016a0214287807f1d22046c08f81550eda13fc00b81d88023345434a8bab00222d5a00ecd5312de19fc06340179aa6288c33f841b0442522c91940118f4e3bfc2784005800a0322006c67f03e204f2005c1212af23f6a003d233023500160b88017000a002c7f5840d081e19d400380c30066497c00688690022118c1c5801d019a477c0a7811d105e274450390ed00bd00761ab835908ae43540e6825502450046002801700163fac33a800700660034434814f24be047441789db1b5a27445038c2113b237244e988e500be04042a883fd002228845a88b6d16d22ddc3378b3924c616cc7b18f3f031a13240e286991ca20ab2008c005002e002c7f58675000e00cc0068869029e497c08e882f13b231044e883fd07b200443a780210052007459f841d16ad0076503805f0d02007420e8a19167646dc03e4021800a002c7f58675000e497c8ef801700160f640028feb0cea001c019800d10d2053c92f811d105e277444a847508e60ff400889d1140e017c2a881c1037a498c01082fd060620649f584c91709008636792a8803b017c3408a1d16c22cdc5a9849300f90046012925f23be00cc0a7925f023a20bc4ee889508ea276c6d689d1140e27646e48ce100be15443409263037a206451a8b85178e2f142648159006d0036006800b1fd619d4002800724be00cc20683fd002e0474008838b003a27446448a07004e037c010802b0836034c1ab80cd21da00b2015cc9f17222ecc8db86cf17ad009e00b800500163fac33a80070066497c08e8011003a27445038c8907160ff401380750836034c015802d97663ddc5ab402ba0a603341ab401d82b60072013c00700220e2c231800b1fd619d492f80330186103c1fe80df005a175c3ca806d00de08840be913d064e37bc091835b04aa014a008c00b1fd619d40038033000a497c08e840d07fa005c78f801101be008403a86cf003900863c8867503be0884058832703561184902401180160ff478f8feb0cea001c019800524be047406180170022) (ReplayFast.packedGroup 3 0x540028171019200640018875000e15fc000816d0d0a00340b38021040252ec0f38022800305c40648019000a000c43a8007089a000400486cf00e5000e0b880c90032001420380010012002c00f8201000e032c0b7884b019e000c06c857f0f4e4b3c01480a5001e04ac00b400f81b2002407982010b02006c17986190175002e00580d900c615fc342801f019600946a9400b800a21d40034001803e006400380630012032c002857f02e2101c4ad80010f9a0364012910510a602ec20d848d001613a2000c0070afe05c4004800520fa018c0b780cb0d9e024c3d68001003a02ea000c005080e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h89 h105 h112 h114 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z2887 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z896 u114 114),Z3896,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1517,(R u48 Z2228 48)⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3967,Z1022,Z1022⟩,(R u128 Z1620 128),(R u48 Z2383 48)⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,⟨Z1176,Z4034,Z1176,Z1176⟩,Z1823,(R u113 Z2636 113)⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1394,Z4103,Z1394,Z1394⟩,(R u7 Z1967 7),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u58 (R u57 Z2952 57) 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3913,Z928,Z928⟩,Z1537,Z2258⟩,⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3983,Z1057,Z1057⟩,(R u113 (R u65 Z1682 65) 113),Z2408⟩,⟨⟨Z569,Z3579,Z569,Z569⟩,⟨Z1215,Z4051,Z1215,Z1215⟩,Z1847,Z2660⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,(R u71 Z2003 71),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z960,Z3931,Z960,Z960⟩,Z1565,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z460,Z3422,Z460,Z460⟩,⟨(R u70 Z1097 70),(R Z4001 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R u48 Z2448 48)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1339,Z4068,Z1339,Z1339⟩,Z1886,Z2692⟩,⟨⟨(R u48 Z755 48),Z3826,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨(R Z1452 u61 61),Z4139,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2062 u112 112),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3247 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z993,Z3949,Z993,Z993⟩,Z1585,(R u48 Z2341 48)⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,⟨(R u71 Z1139 71),Z4017,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,(R u58 Z2561 58)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1376,Z4086,Z1376,Z1376⟩,(R u6 Z1925 6),(R u113 Z2733 113)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3868,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,⟨Z1485,Z4162,Z1485,Z1485⟩,(R (R Z2193 u41 41) u59 59),Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z2896 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3901,Z903,Z903⟩,Z1522,Z2233⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3971,Z1031,Z1031⟩,(R u128 Z1626 128),(R u48 Z2387 48)⟩,⟨⟨Z548,Z3545,Z548,Z548⟩,⟨Z1186,Z4038,Z1186,Z1186⟩,Z1827,Z2648⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,⟨Z1403,Z4108,Z1403,Z1403⟩,(R u7 Z1974 7),Z2779⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u58 (R u57 Z2956 57) 58),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3917,Z935,Z935⟩,Z1541,Z2265⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3987,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2422⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,⟨(R Z1290 u25 25),(R Z4056 u114 114),(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1851,Z2664⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1420,Z4126,Z1420,Z1420⟩,(R u48 Z2016 48),Z2809⟩⟩,⟨⟨⟨Z163,(R u128 Z3200 128),Z163,Z163⟩,⟨Z974,Z3935,Z974,Z974⟩,Z1570,Z2317⟩,⟨⟨Z469,Z3434,Z469,Z469⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,⟨(R Z1347 u59 59),Z4073,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1900 u69 69),(R Z2696 u114 114)⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,⟨Z1457,(R Z4150 u114 114),Z1457,Z1457⟩,Z2154,Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3292 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z3953,Z997,Z997⟩,Z1595,Z2354⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u71 Z1148 71),Z4021,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,Z4090,Z1381,Z1381⟩,(R u70 Z1940 70),(R u113 Z2745 113)⟩,⟨⟨Z847,Z3876,Z847,Z847⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2201,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2903 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3905,Z911,Z911⟩,Z1528,(R u48 Z2240 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3975,Z1039,Z1039⟩,(R u1 Z1644 1),(R u48 Z2392 48)⟩,⟨⟨Z552,Z3563,Z552,Z552⟩,⟨Z1193,Z4043,Z1193,Z1193⟩,Z1833,Z2652⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1408,Z4112,Z1408,Z1408⟩,(R u71 Z1988 71),Z2787⟩⟩,⟨⟨⟨Z88,(R u128 Z3095 128),Z88,Z88⟩,⟨Z945,Z3921,Z945,Z945⟩,Z1549,Z2276⟩,⟨⟨Z446,Z3385,Z446,Z446⟩,⟨(R u6 Z1076 6),Z3991,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,(R Z2429 u112 112)⟩,⟨⟨Z581,Z3602,Z581,Z581⟩,⟨(R (R Z1317 u89 89) u122 122),Z4060,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1869,Z2678⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1426,Z4130,Z1426,Z1426⟩,(R u48 Z2025 48),Z2813⟩⟩,⟨⟨⟨Z189,(R (R (R Z3232 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z978,Z3941,Z978,Z978⟩,Z1575,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨(R u7 Z1116 7),Z4009,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z625,Z3652,Z625,Z625⟩,⟨Z1356,Z4077,Z1356,Z1356⟩,Z1905,Z2703⟩,⟨⟨(R Z791 u112 112),Z3858,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4154,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3301 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3957,Z1001,Z1001⟩,Z1604,Z2363⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z656,Z3716,Z656,Z656⟩,⟨Z1385,(R Z4095 u114 114),Z1385,Z1385⟩,(R u70 Z1947 70),Z2755⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,Z1508,(R (R Z2217 u105 105) u123 123),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3909,Z921,Z921⟩,Z1533,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3979,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,Z1837,Z2656⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1412,Z4117,Z1412,Z1412⟩,(R u71 Z1997 71),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3927,Z951,Z951⟩,Z1561,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z453,Z3405,Z453,Z453⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1742 u114 114),(R Z2433 u112 112)⟩,⟨⟨Z596,Z3615,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4064,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1878 u5 5),Z2682⟩,⟨⟨Z745,Z3809,Z745,Z745⟩,⟨Z1431,Z4135,Z1431,Z1431⟩,Z2040,Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z3945,Z985,Z985⟩,Z1581,(R u48 Z2331 48)⟩,⟨⟨Z486,Z3456,Z486,Z486⟩,⟨(R u7 Z1127 7),Z4013,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R (R u113 Z2537 113) u114 114)⟩,⟨⟨(R Z631 u69 69),Z3658,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4081,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1915 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R Z2169 u122 122),Z2850⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 (R Z3313 u112 112) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3961,Z1009,Z1009⟩,(R Z1612 u64 64),(R Z2377 u112 112)⟩,⟨⟨Z521,Z3514,Z521,Z521⟩,⟨Z1168,Z4030,Z1168,Z1168⟩,Z1806,Z2626⟩,⟨⟨(R u70 Z668 70),Z3722,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4099,Z1389,Z1389⟩,Z1952,Z2759⟩,⟨⟨Z876,Z3884,Z876,Z876⟩,Z1512,(R (R Z2222 u105 105) u123 123),Z2882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z2890 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1518,(R u48 Z2229 48)⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,(R u48 Z2384 48)⟩,⟨⟨Z533,Z3525,Z533,Z533⟩,⟨Z1178,Z4035,Z1178,Z1178⟩,Z1824,Z2639⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4104,Z1395,Z1395⟩,(R u7 Z1968 7),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u58 (R u57 Z2953 57) 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3914,Z929,Z929⟩,Z1538,Z2259⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3373,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1060 6),Z3984,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u113 (R u65 Z1685 65) 113),Z2419⟩,⟨⟨Z574,Z3581,Z574,Z574⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,Z1848,Z2661⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨Z141,(R (R Z3182 u61 61) u64 64),Z141,Z141⟩,⟨Z961,Z3932,Z961,Z961⟩,Z1566,Z2304⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨(R u70 Z1099 70),(R Z4002 u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1747,(R u48 Z2450 48)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4070 u114 114),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1889,Z2693⟩,⟨⟨(R u48 Z758 48),Z3827,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4147 u114 114),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2063 u112 112),Z2832⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z3950,Z994,Z994⟩,Z1586,(R u48 Z2342 48)⟩,⟨⟨Z500,Z3477,Z500,Z500⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,(R Z2564 u49 49)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,Z1926,Z2736⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3873,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R (R Z2194 u41 41) u59 59),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z2899 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3902,Z905,Z905⟩,Z1523,(R u48 Z2234 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3322,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3972,Z1032,Z1032⟩,(R u128 Z1629 128),(R u48 Z2388 48)⟩,⟨⟨Z549,Z3546,Z549,Z549⟩,⟨Z1187,Z4039,Z1187,Z1187⟩,Z1828,Z2649⟩,⟨⟨(R u7 Z688 7),Z3754,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1404,Z4109,Z1404,Z1404⟩,(R u7 Z1976 7),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3918,Z937,Z937⟩,Z1543,Z2269⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3380,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3988,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,Z2424⟩,⟨⟨Z578,Z3594,Z578,Z578⟩,⟨Z1306,Z4057,Z1306,Z1306⟩,Z1852,Z2665⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R u48 Z2019 48),Z2810⟩⟩,⟨⟨⟨Z164,(R (R Z3209 u122 122) u125 125),Z164,Z164⟩,⟨Z975,Z3936,Z975,Z975⟩,Z1571,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z472,Z3436,Z472,Z472⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1752,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨(R (R Z1348 u25 25) u59 59),Z4074,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1901 u69 69),(R Z2697 u114 114)⟩,⟨⟨(R Z787 u112 112),Z3831,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1462,(R Z4151 u114 114),Z1462,Z1462⟩,Z2156,Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3294 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3954,Z998,Z998⟩,Z1598,Z2360⟩,⟨⟨Z506,Z3498,Z506,Z506⟩,⟨(R u71 Z1150 71),Z4022,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z849,Z3877,Z849,Z849⟩,⟨Z1496,Z4167,Z1496,Z1496⟩,Z2203,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z2905 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3906,Z913,Z913⟩,Z1529,(R u48 Z2241 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3976,Z1041,Z1041⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨Z553,Z3564,Z553,Z553⟩,⟨Z1194,Z4044,Z1194,Z1194⟩,Z1834,Z2653⟩,⟨⟨(R u7 Z697 7),Z3760,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1409,Z4113,Z1409,Z1409⟩,(R u71 Z1991 71),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3096 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3922,Z947,Z947⟩,Z1550,Z2278⟩,⟨⟨Z447,Z3386,Z447,Z447⟩,⟨(R u6 Z1077 6),Z3992,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,(R Z2430 u112 112)⟩,⟨⟨Z584,Z3603,Z584,Z584⟩,⟨(R (R Z1318 u89 89) u122 122),Z4061,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2679⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,⟨Z1427,Z4131,Z1427,Z1427⟩,(R u48 Z2028 48),Z2814⟩⟩,⟨⟨⟨Z190,(R (R (R Z3233 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z979,Z3942,Z979,Z979⟩,Z1576,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨(R u7 Z1118 7),Z4010,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4078,Z1365,Z1365⟩,(R u6 Z1909 6),Z2710⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4155,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2166 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3303 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,(R Z1609 u64 64),Z2365⟩,⟨⟨Z513,Z3508,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R u113 Z2621 113)⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1386,Z4096,Z1386,Z1386⟩,(R u70 Z1949 70),Z2756⟩,⟨⟨Z866,Z3881,Z866,Z866⟩,Z1509,(R (R Z2219 u105 105) u123 123),Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 (R u57 Z2949 57) 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3910,Z924,Z924⟩,Z1534,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3980,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z557,Z3575,Z557,Z557⟩,⟨Z1212,Z4048,Z1212,Z1212⟩,Z1839,Z2657⟩,⟨⟨(R u7 Z706 7),Z3764,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1413,Z4118,Z1413,Z1413⟩,(R u71 Z1999 71),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3928,Z952,Z952⟩,Z1562,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z454,Z3408,Z454,Z454⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1743 u114 114),(R u48 Z2436 48)⟩,⟨⟨Z599,Z3616,Z599,Z599⟩,⟨Z1322,Z4065,Z1322,Z1322⟩,Z1880,Z2683⟩,⟨⟨(R u48 Z746 48),Z3817,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1436,Z4136,Z1436,Z1436⟩,Z2043,Z2820⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3237 u59 59) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z987,Z3946,Z987,Z987⟩,Z1582,(R u48 Z2332 48)⟩,⟨⟨Z487,Z3460,Z487,Z487⟩,⟨(R u7 Z1129 7),Z4014,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R u58 Z2552 58)⟩,⟨⟨(R Z632 u69 69),Z3660,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1373 u123 123),(R Z4083 u114 114),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1920 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2170,Z2853⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 (R Z3314 u112 112) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,Z3962,Z1011,Z1011⟩,(R Z1613 u64 64),(R Z2379 u112 112)⟩,⟨⟨Z522,Z3515,Z522,Z522⟩,⟨Z1170,Z4031,Z1170,Z1170⟩,Z1809,Z2630⟩,⟨⟨(R u70 Z670 70),Z3724,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4100,Z1390,Z1390⟩,Z1958,Z2760⟩,⟨⟨Z882,Z3885,Z882,Z882⟩,Z1513,Z2223,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z2893 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z3899,Z900,Z900⟩,Z1519,(R u48 Z2230 48)⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3969,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 Z1622 128),(R u48 Z2385 48)⟩,⟨⟨Z534,Z3531,Z534,Z534⟩,⟨Z1181,Z4036,Z1181,Z1181⟩,Z1825,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3741,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1399,(R Z4106 u114 114),Z1399,Z1399⟩,(R u7 Z1971 7),Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u58 (R u57 Z2954 57) 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3915,Z931,Z931⟩,Z1539,Z2263⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3985,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2420⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨Z1286,Z4053,Z1286,Z1286⟩,Z1849,Z2662⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1418,Z4123,Z1418,Z1418⟩,Z2005,Z2807⟩⟩,⟨⟨⟨Z161,(R u128 Z3198 128),Z161,Z161⟩,⟨Z972,Z3933,Z972,Z972⟩,Z1567,Z2306⟩,⟨⟨Z466,Z3432,Z466,Z466⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z612,Z3625,Z612,Z612⟩,⟨(R (R Z1345 u25 25) u59 59),Z4071,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1892,(R Z2694 u114 114)⟩,⟨⟨Z760,Z3828,Z760,Z760⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4148 u114 114),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2117,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3263 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3951,Z995,Z995⟩,Z1587,(R u48 Z2343 48)⟩,⟨⟨Z501,Z3483,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4019,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2594⟩,⟨⟨(R u6 Z642 6),Z3675,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u70 Z1935 70),(R u113 Z2738 113)⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,⟨Z1492,Z4164,Z1492,Z1492⟩,(R Z2195 u59 59),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z2900 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3903,Z907,Z907⟩,Z1525,(R u48 Z2235 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3327,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1634,(R u48 Z2389 48)⟩,⟨⟨Z550,Z3547,Z550,Z550⟩,⟨Z1189,(R Z4041 u114 114),Z1189,Z1189⟩,Z1829,Z2650⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1405,Z4110,Z1405,Z1405⟩,(R u7 Z1977 7),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u58 Z3066 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z939,Z3919,Z939,Z939⟩,Z1544,(R Z2274 u112 112)⟩,⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u6 Z1073 6),Z3989,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1715,Z2425⟩,⟨⟨Z579,Z3595,Z579,Z579⟩,⟨Z1307,Z4058,Z1307,Z1307⟩,Z1860,Z2666⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1422,Z4128,Z1422,Z1422⟩,(R u48 Z2022 48),Z2811⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨Z976,Z3937,Z976,Z976⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z474,Z3437,Z474,Z474⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,Z1754,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨Z1353,Z4075,Z1353,Z1353⟩,(R Z1903 u69 69),(R Z2699 u114 114)⟩,⟨⟨(R Z789 u112 112),Z3832,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1468,(R Z4152 u114 114),Z1468,Z1468⟩,Z2158,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3295 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3955,Z999,Z999⟩,Z1599,Z2361⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,Z4092,Z1383,Z1383⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨Z856,Z3878,Z856,Z856⟩,Z1506,Z2205,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2908,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3907,Z916,Z916⟩,Z1530,(R u48 Z2242 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3977,Z1045,Z1045⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨Z1196,Z4045,Z1196,Z1196⟩,Z1835,Z2654⟩,⟨⟨(R u7 Z700 7),Z3761,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1410,Z4114,Z1410,Z1410⟩,(R u71 Z1993 71),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,(R Z3925 u114 114),Z948,Z948⟩,Z1552,Z2280⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨Z1079,Z3993,Z1079,Z1079⟩,Z1724,(R Z2431 u112 112)⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4062,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2680⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,⟨Z1428,(R Z4133 u114 114),Z1428,Z1428⟩,Z2034,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3943,Z980,Z980⟩,Z1578,Z2329⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u7 Z1120 7),Z4011,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4079,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2716⟩,⟨⟨(R u1 Z804 1),Z3860,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4156,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2167 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3305 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,(R Z1610 u64 64),Z2372⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,Z1803,(R u113 Z2623 113)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1387,Z4097,Z1387,Z1387⟩,(R u70 Z1950 70),Z2757⟩,⟨⟨Z872,Z3882,Z872,Z872⟩,Z1510,(R (R Z2220 u105 105) u123 123),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 (R u57 Z2950 57) 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3911,Z925,Z925⟩,Z1535,Z2253⟩,⟨⟨Z368,Z3351,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3981,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u113 (R u65 Z1676 65) 113),Z2399⟩,⟨⟨Z561,Z3577,Z561,Z561⟩,⟨Z1213,Z4049,Z1213,Z1213⟩,Z1841,Z2658⟩,⟨⟨Z709,Z3776,Z709,Z709⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,(R u71 Z2000 71),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 Z3175 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3929,Z954,Z954⟩,Z1563,(R Z2300 u61 61)⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1744 u114 114),(R u48 Z2439 48)⟩,⟨⟨(R Z601 u5 5),Z3617,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4066,Z1328,Z1328⟩,Z1881,Z2690⟩,⟨⟨(R u48 Z749 48),Z3823,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4137,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2049,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3245 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z3947,Z990,Z990⟩,Z1583,(R u48 Z2333 48)⟩,⟨⟨Z490,Z3462,Z490,Z490⟩,⟨(R u7 Z1130 7),Z4015,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,(R u58 Z2559 58)⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,⟨(R (R Z1374 u89 89) u123 123),Z4084,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2729⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3864,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,⟨Z1483,Z4160,Z1483,Z1483⟩,(R (R Z2191 u41 41) u59 59),Z2854⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 (R Z3315 u112 112) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,(R Z3965 u114 114),Z1013,Z1013⟩,(R u128 Z1617 128),(R Z2381 u112 112)⟩,⟨⟨Z525,Z3519,Z525,Z525⟩,⟨Z1172,Z4032,Z1172,Z1172⟩,Z1820,(R u113 Z2632 113)⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,(R u7 Z1962 7),Z2764⟩,⟨⟨(R Z894 u114 114),Z3886,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1514,(R u48 Z2224 48),(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2894 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z3900,Z902,Z902⟩,Z1520,Z2232⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z3970,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 Z1623 128),(R u48 Z2386 48)⟩,⟨⟨Z537,Z3543,Z537,Z537⟩,⟨Z1184,Z4037,Z1184,Z1184⟩,Z1826,Z2647⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,⟨Z1402,Z4107,Z1402,Z1402⟩,(R u7 Z1973 7),Z2778⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u58 (R u57 Z2955 57) 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z933,Z3916,Z933,Z933⟩,Z1540,Z2264⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3986,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2421⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,⟨(R u58 Z1287 58),Z4054,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1850,Z2663⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1419,(R Z4125 u114 114),Z1419,Z1419⟩,Z2011,Z2808⟩⟩,⟨⟨⟨Z162,(R u128 Z3199 128),Z162,Z162⟩,⟨Z973,Z3934,Z973,Z973⟩,Z1569,Z2311⟩,⟨⟨Z468,Z3433,Z468,Z468⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,⟨(R (R Z1346 u25 25) u59 59),Z4072,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1895,(R Z2695 u114 114)⟩,⟨⟨Z771,Z3829,Z771,Z771⟩,⟨Z1456,(R Z4149 u114 114),Z1456,Z1456⟩,(R Z2139 u41 41),Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3291 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3952,Z996,Z996⟩,Z1589,(R u48 Z2345 48)⟩,⟨⟨Z503,Z3486,Z503,Z503⟩,⟨(R u71 Z1146 71),Z4020,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2613⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1380,Z4089,Z1380,Z1380⟩,(R u70 Z1938 70),(R u113 Z2739 113)⟩,⟨⟨Z846,Z3875,Z846,Z846⟩,⟨Z1493,Z4165,Z1493,Z1493⟩,(R (R Z2196 u41 41) u59 59),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z2902 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3904,Z909,Z909⟩,Z1526,(R u48 Z2236 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1640,(R u48 Z2390 48)⟩,⟨⟨Z551,Z3550,Z551,Z551⟩,⟨Z1190,Z4042,Z1190,Z1190⟩,Z1832,Z2651⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,(R u7 Z1978 7),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3077 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z942,Z3920,Z942,Z942⟩,Z1547,(R Z2275 u112 112)⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u6 Z1074 6),Z3990,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1718,Z2427⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨Z1312,Z4059,Z1312,Z1312⟩,Z1866,Z2667⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1423,Z4129,Z1423,Z1423⟩,Z2023,Z2812⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨Z977,Z3938,Z977,Z977⟩,Z1573,(R Z2326 u125 125)⟩,⟨⟨Z477,Z3439,Z477,Z477⟩,⟨(R u7 Z1113 7),Z4008,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1757,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,⟨Z1354,Z4076,Z1354,Z1354⟩,(R Z1904 u69 69),Z2700⟩,⟨⟨(R Z790 u112 112),Z3854,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4153,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3297 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3956,Z1000,Z1000⟩,Z1601,Z2362⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨(R u71 Z1153 71),(R Z4025 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1796,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,Z4093,Z1384,Z1384⟩,(R u70 Z1946 70),Z2754⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,Z1507,Z2214,Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3908,Z919,Z919⟩,Z1531,Z2243⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3978,Z1048,Z1048⟩,(R (R Z1661 u41 41) u49 49),Z2395⟩,⟨⟨Z555,Z3572,Z555,Z555⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1836,Z2655⟩,⟨⟨(R u7 Z703 7),Z3762,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,(R Z4116 u114 114),Z1411,Z1411⟩,(R u71 Z1994 71),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,(R Z3926 u114 114),Z950,Z950⟩,Z1553,Z2285⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u70 Z1086 70),Z3994,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R Z2432 u112 112)⟩,⟨⟨Z593,Z3614,Z593,Z593⟩,⟨(R (R Z1320 u89 89) u122 122),Z4063,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1876 u5 5),Z2681⟩,⟨⟨(R u48 Z743 48),Z3808,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1430,Z4134,Z1430,Z1430⟩,Z2038,Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3235 u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z3944,Z981,Z981⟩,Z1579,(R u48 Z2330 48)⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u7 Z1122 7),Z4012,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4080,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1914 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3861,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4157,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),Z2849⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3308 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,(R Z1611 u64 64),Z2374⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z1804,(R u113 Z2624 113)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,Z1511,(R Z2221 u123 123),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 (R u57 Z2951 57) 58),Z35,Z35⟩,⟨Z926,Z3912,Z926,Z926⟩,Z1536,Z2257⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3982,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z563,Z3578,Z563,Z563⟩,⟨Z1214,Z4050,Z1214,Z1214⟩,Z1846,Z2659⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,(R u71 Z2002 71),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 Z3176 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z3930,Z957,Z957⟩,Z1564,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1745 u114 114),(R u48 Z2446 48)⟩,⟨⟨(R Z602 u5 5),Z3618,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4067,Z1330,Z1330⟩,Z1883,Z2691⟩,⟨⟨(R u48 Z752 48),Z3825,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4138,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R Z2061 u112 112),Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3246 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z3948,Z992,Z992⟩,Z1584,(R u48 Z2340 48)⟩,⟨⟨Z493,Z3467,Z493,Z493⟩,⟨Z1132,Z4016,Z1132,Z1132⟩,Z1775,Z2560⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4085,Z1375,Z1375⟩,(R u6 Z1924 6),(R u113 Z2732 113)⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1484,Z4161,Z1484,Z1484⟩,(R Z2192 u41 41),Z2855⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 (R Z3316 u112 112) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,(R Z3966 u114 114),Z1019,Z1019⟩,Z1618,Z2382⟩,⟨⟨Z526,Z3522,Z526,Z526⟩,⟨Z1174,Z4033,Z1174,Z1174⟩,Z1821,(R u113 Z2633 113)⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1393,Z4102,Z1393,Z1393⟩,(R u7 Z1965 7),Z2765⟩,⟨⟨(R Z895 u114 114),Z3895,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1516,Z2225,(R Z2885 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
