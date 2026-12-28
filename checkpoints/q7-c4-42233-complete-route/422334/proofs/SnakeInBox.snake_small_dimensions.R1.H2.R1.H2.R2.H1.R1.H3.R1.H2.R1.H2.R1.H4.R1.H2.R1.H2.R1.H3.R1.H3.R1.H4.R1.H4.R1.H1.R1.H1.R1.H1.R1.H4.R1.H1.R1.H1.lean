import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 101716705222823) (lf 141300197728417) (lf 9445746397716005126304)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 51132995624981) (lf 1080995317913600174)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 68725718556701) (lf 17249050849))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (lf 10994520702001000833058) (lf 6644392003) (lf 13134568226422340206660)) (node (node (lf 118209782210711) (lf 3408231) (lf 118209782210711) (lf 118209782210711)) (lf 11216124826914795126824) (lf 14027432133) (lf 59930565189677)) (node (node (lf 4228128799) (lf 119858042454056) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 52232641470487) (lf 141303419314385)) (node (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3449251))) (node (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (lf 7315234859) (lf 116561924366530) (lf 61029808365607)) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (lf 3959873587) (lf 7449862223) (lf 139104396091621)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 12953526425) (lf 1549287205854937112) (lf 1900728)) (node (node (lf 10847144907794660253730) (lf 128657491050586) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4228309039) (lf 123710025195735) (lf 3260687))) (node (node (node (lf 10182836931263069331474) (lf 3424597) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 15906349229) (lf 126457663250626) (lf 62129454243941)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 1513271052884099148) (lf 7584211023)) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 14967070923) (lf 1711436585126035516)) (node (node (lf 1035927981531652258) (lf 138554169589866) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738222010401) (lf 53332690018385) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (lf 12819226791) (lf 6241755211) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 125354526933016) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 12544182333624451366932) (lf 62129856946257)) (node (node (lf 55528894275619) (lf 138551351017536) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 123709890977997) (lf 17248821441))) (node (node (node (lf 647199) (lf 3391803) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 111063963566275) (lf 13134568226422339960868)) (node (node (lf 963870386419851410) (lf 3359083) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751766697) (lf 15906480325) (lf 62129722662957)) (node (node (lf 6375596059) (lf 128654135607336) (lf 6375596059) (lf 6375596059)) (lf 12416639157) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 810742502202319010) (lf 131955623329876) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 53332690034775) (lf 3383707))) (node (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 125358554316997) (lf 13208364209916567142438)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 16040730831) (lf 139104396091565)) (node (node (lf 53328528793625) (lf 102266795671606) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399019) (lf 52233044189259) (lf 2072795)) (node (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 123710025162911) (lf 3195157))) (node (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 58829040083011) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241058964) (lf 131955422773452) (lf 7449960495)) (node (node (lf 1008911880453079196) (lf 119859250413626) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026781) (lf 53332555817037) (lf 16980484285)) (node (lf 31339370061861) (lf 11806208974138999439392) (lf 12986944728738600517664) (lf 3178785)))) (node (node (node (node (lf 17717067785) (lf 3391797) (lf 17717067785) (lf 17717067785)) (lf 8560118009301034123400) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 100615582834835) (lf 3162467) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 7315529805) (lf 13355938164155175485482)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 14765695172) (lf 13577312605488510992432)) (node (node (lf 55528894341157) (lf 1835104) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 121510733455517) (lf 3187075))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 48930482233365) (lf 3309933) (lf 48930482233365) (lf 48930482233365)) (lf 1080961229026328744) (lf 5436465227) (lf 68726792429613)) (node (node (lf 10805829787) (lf 102266661453876) (lf 10805829787) (lf 10805829787)) (lf 12416639145) (lf 14899929238) (lf 811091)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 6510338127) (lf 3195149))) (node (node (node (lf 46730922074131) (lf 3244363) (lf 46730922074131) (lf 46730922074131)) (lf 11611234469) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 50029725442067) (lf 3252619) (lf 50029725442067) (lf 50029725442067)) (lf 11363464596172608782372) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115739) (lf 52232909905995) (lf 1794235)) (node (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 1008928926708973726) (lf 3162391))) (node (node (node (lf 117108525703317) (lf 3178841) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 12175256455500821782594) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 11437260579666835947558) (lf 5704933395) (lf 132507192090855)) (node (node (lf 2885984291) (lf 128655343566906) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 68725718605901) (lf 7449862207)) (node (lf 57727112224777) (lf 141300197744829) (lf 141302345490653) (lf 3309861)))) (node (node (node (node (lf 630813) (lf 3522869) (lf 630813) (lf 630813)) (lf 32438613270563) (lf 6644342851) (lf 106993846205060452603936802)) (node (node (lf 118209782161559) (lf 3424613) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 14027432139) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 105564391079976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 125905424130211) (lf 1966192) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 1543675923) (lf 3408193) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 117111747289283) (lf 129757741613220)) (node (node (lf 88520954929301) (lf 3375473) (lf 88520954929301) (lf 88520954929301)) (lf 3691421747) (lf 5302214727) (lf 132507057873069)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 48934106603545) (lf 17248886969)) (node (node (lf 56628003282983) (lf 138552827412566) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 6376087583) (lf 3326221))) (node (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (lf 12685025453) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 1712209) (lf 7584211051)) (node (node (lf 10625756967207516225564) (lf 126456051843126) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 208915598770268)) (node (node (lf 819750800968704162) (lf 128658296356966) (lf 819750800968704162) (lf 819750800968704162)) (lf 864796144030826654) (lf 1843297) (lf 3408153))) (node (node (node (lf 954848893111279762) (lf 3440987) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449600047) (lf 129207314784459) (lf 15638241449)) (node (node (lf 4093911069) (lf 100065759117336) (lf 4093911069) (lf 4093911069)) (lf 11437260579116744491030) (lf 6107586627) (lf 131407411994831)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 35738221977629) (lf 53332555767837) (lf 210014103650366)) (node (lf 89464347826477860678582280) (lf 141300197744817) (lf 141302345474209) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 128105521160359) (lf 106115288670369) (lf 1153045214564843680)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 1679437) (lf 59930565173291)) (node (node (lf 85837127663781805736280084) (lf 117657945423896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465954168998) (lf 46734814781461) (lf 1080995317645164718)) (node (node (lf 29139809902627) (lf 126456722931776) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 105180088500219139439820828) (lf 17249050817))) (node (node (node (lf 1679533) (lf 3506487) (lf 1679533) (lf 1679533)) (lf 10994736874783114616866) (lf 13356277955) (lf 13134568226422340206628)) (node (node (lf 819742003801809042) (lf 3424615) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751783085) (lf 14832771277) (lf 68726792478797)) (node (node (lf 6375612447) (lf 123156577386536) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 12617996333166656897094) (lf 132506789224625)) (node (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3482023))) (node (node (node (lf 3422773267) (lf 3195205) (lf 3422773267) (lf 3422773267)) (lf 3288703013) (lf 125358017388738) (lf 13208364209916567371846)) (node (node (lf 6789122479188201341064) (lf 3506545) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 14027448523) (lf 132507057823949)) (node (node (lf 14966841503) (lf 128654940913716) (lf 14966841503) (lf 14966841503)) (lf 12416524441) (lf 1549291054346977304) (lf 17181769912)) (node (node (lf 10847144912193109418018) (lf 131956025983066) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 4228309023) (lf 123710025195727) (lf 3293455))) (node (node (node (lf 10182981046451145187346) (lf 3490133) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8707709976289488486564) (lf 126458200121538) (lf 57731273498665)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 103366442524836) (lf 132506252353743) (lf 7584210991)) (node (node (lf 123708011454617) (lf 1523770) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 999920078253801626) (lf 1711436585126035516)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 53332689952801) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 10256632915856673923090) (lf 3490145) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040452263) (lf 7315497035) (lf 13355938164705535475754)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 104465886920854) (lf 12544200348022960848916) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 1736788) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 123709890977949) (lf 141303419248833))) (node (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 1613893) (lf 130307766132933)) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 15906611405) (lf 68727060930637)) (node (node (lf 4228112407) (lf 131952670539816) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 12617996332616565440534) (lf 9445818464107209818288)) (node (node (lf 1026915284316102818) (lf 138552693194836) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 6510338139) (lf 3178761))) (node (node (node (lf 84672462880915) (lf 3342663) (lf 84672462880915) (lf 84672462880915)) (lf 7315234853) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 828750302635278472) (lf 3473779) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 13893198023) (lf 139104127590605)) (node (node (lf 53330676293663) (lf 105565330604086) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 52233044189211) (lf 2072763)) (node (node (lf 100617059377319) (lf 128657893703776) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 122610245099727) (lf 3227925))) (node (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 58829979623499) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 5839167571) (lf 7449927759)) (node (node (lf 1008911880453079192) (lf 123157785346106) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723839311931) (lf 68725987057755) (lf 141304224653533)) (node (lf 26940786647049) (lf 106115691421881) (lf 12986944728738600452128) (lf 3277089)))) (node (node (node (node (lf 1245321) (lf 3424565) (lf 1245321) (lf 1245321)) (lf 8560118009301034107016) (lf 1597507) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3195235) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 98967321215016) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 14765695124) (lf 13577312605488510795824)) (node (node (lf 10773132750418941878306) (lf 1867876) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 55531042086981) (lf 129757943210180)) (node (node (lf 84628054252200188107210772) (lf 3342701) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1080969475564880044) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (lf 12416639129) (lf 14430027926) (lf 811059)) (node (node (lf 30239321546787) (lf 126458199326806) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211743) (lf 6510338079) (lf 3244301))) (node (node (node (lf 29139004465171) (lf 3260747) (lf 29139004465171) (lf 29139004465171)) (lf 12684992683) (lf 1468220762757849154) (lf 131407143297191)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 53330676293657) (lf 119858981978166) (lf 53330676293657) (lf 53330676293657)) (lf 11584834534455804051498) (lf 52232909905947) (lf 138554170359994)) (node (node (lf 127005338427555) (lf 128658162139236) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299327662) (lf 1008928926708908190) (lf 3211543))) (node (node (node (lf 117110136316053) (lf 3277145) (lf 117110136316053) (lf 117110136316053)) (lf 7449468971) (lf 12175328513094859710530) (lf 15638257833)) (node (node (lf 4093878299) (lf 3539327) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835947542) (lf 6107619411) (lf 132507192090799)) (node (node (lf 2886000675) (lf 131953878499386) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 68725718605853) (lf 25636487262)) (node (lf 57728186064937) (lf 106115691389105) (lf 123710025212065) (lf 3162407)))) (node (node (node (node (lf 630829) (lf 3359031) (lf 630829) (lf 630829)) (lf 58827831877675) (lf 5033746499) (lf 1876069)) (node (node (lf 100615985488019) (lf 3457381) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446957) (lf 13758980293) (lf 62129722712109)) (node (node (lf 1302559) (lf 1376296) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 1761367) (lf 141303419363505)) (node (node (lf 99517413499043) (lf 2064508) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 125907840311491) (lf 1062977070777794724)) (node (node (lf 84122774184073) (lf 3408241) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 7449731147) (lf 139104127639781)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 12416622761) (lf 53332287348761) (lf 2097384)) (node (node (lf 56628540153895) (lf 123159932829786) (lf 56628540153895) (lf 56628540153895)) (lf 4228341815) (lf 6376054863) (lf 3162383))) (node (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 15906250925) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 106113677910169) (lf 128655075131446) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 208915598770236)) (node (node (lf 1035923583082487970) (lf 131956831289446) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 860289795624386718) (lf 53332690051161) (lf 3424537))) (node (node (node (lf 954862087519248530) (lf 3490139) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879702699) (lf 129206509461699) (lf 16175145129)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 105015777091751) (lf 6107586579) (lf 131407411994799)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 68723839311925) (lf 68725987057741) (lf 210014103650366)) (node (lf 97318121824421) (lf 141300197744801) (lf 1153045214564942032) (lf 3408169))))) (node (node (node (node (node (lf 141841429446674) (lf 3244331) (lf 141841429446674) (lf 141841429446674)) (lf 128104447402121) (lf 141300197695649) (lf 1153045214430625952)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 12819226795) (lf 5436448843) (lf 61030076801099)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 104465954168982) (lf 12544200349672429731908) (lf 1974385)) (node (node (lf 55528088969251) (lf 128655746220096) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 105181121531399715726917660) (lf 17248952545))) (node (node (node (lf 13691617436) (lf 3522871) (lf 13691617436) (lf 13691617436)) (lf 102816082665643) (lf 13624713411) (lf 13134550210374361710628)) (node (node (lf 963857191877664914) (lf 3457383) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751783081) (lf 15906513101) (lf 68727060930661)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 12617996333166656897046) (lf 9445818464107210014928)) (node (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 3514795))) (node (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 125358554259650) (lf 13208364209916567371814)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 14027448519) (lf 132507057823917)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (lf 7084382990303170461848) (lf 1794139) (lf 17181769912)) (node (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 96111964126363120197550110) (lf 123710025195679) (lf 3326223))) (node (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 126458200178887) (lf 62129454243881)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 103366442524820) (lf 132506252353741) (lf 7449960551)) (node (node (lf 864779649745649816) (lf 116560715481146) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026805) (lf 1810525) (lf 17249050861)) (node (lf 26940786663461) (lf 11806208975238779568160) (lf 53332555800657) (lf 3277083)))) (node (node (node (node (lf 13020446866) (lf 3309873) (lf 13020446866) (lf 13020446866)) (lf 8560081976655523119240) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 10256777031044749778962) (lf 3514795) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040583343) (lf 5436448837) (lf 13355938164705535279146)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 12544200349672429617172) (lf 62129856913489)) (node (node (lf 55528357437477) (lf 1753174) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 121510733455565) (lf 1157563658807279808))) (node (node (node (lf 148439304618014) (lf 3522875) (lf 148439304618014) (lf 148439304618014)) (lf 102816082649251) (lf 46734412128323) (lf 130307766132901)) (node (node (lf 18143619768341) (lf 3441003) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 122609976533143) (lf 9445818464106941382832)) (node (node (lf 1026919682362613922) (lf 119861129461846) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 53332690001999) (lf 3227913))) (node (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (lf 7315365933) (lf 47834057990211) (lf 131407277777095)) (node (node (lf 828750302635262088) (lf 3506547) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661834789) (lf 14966972619) (lf 139104127590573)) (node (node (lf 35736342732825) (lf 1490998) (lf 35736342732825) (lf 35736342732825)) (lf 33539064487979) (lf 51133398278219) (lf 1925339)) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 122610245099679) (lf 3277077))) (node (node (node (lf 117110136283283) (lf 3473751) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 6107603027) (lf 7449927727)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 53332555816989) (lf 141304224522429)) (node (lf 57727649128485) (lf 106115691421873) (lf 12986944728738332016672) (lf 3178789)))) (node (node (node (node (lf 1376393) (lf 3473717) (lf 1376393) (lf 1376393)) (lf 1400875) (lf 4765294659) (lf 7181459523)) (node (node (lf 100615985504407) (lf 3375461) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688745) (lf 7315497029) (lf 1941613)) (node (node (lf 14832345237) (lf 100066832859176) (lf 14832345237) (lf 14832345237)) (lf 35737953558569) (lf 14295793812) (lf 13577312605488242360368)) (node (node (lf 10773348923201055662114) (lf 1884262) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (lf 1053944579064430763) (lf 1459212463857246274) (lf 129757943210148)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1080969475564880040) (lf 6376005711) (lf 132507057873125)) (node (node (lf 12819112095) (lf 1474612) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 122060220711062) (lf 679987)) (node (node (lf 56627600613411) (lf 128657222615126) (lf 56627600613411) (lf 56627600613411)) (lf 4362592311) (lf 6376087639) (lf 3260685))) (node (node (node (lf 46731190509587) (lf 3342667) (lf 46731190509587) (lf 46731190509587)) (lf 15906218155) (lf 1468229558850871362) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 11363446580124630417428) (lf 16040845519) (lf 1957999)) (node (node (lf 10625612834976808796184) (lf 123157516910646) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11584834534455804051482) (lf 50033349713947) (lf 2072701)) (node (node (lf 127005875298467) (lf 131956697071716) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299327646) (lf 1008928926440472734) (lf 3227927))) (node (node (node (lf 117110136348821) (lf 3359067) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 120410416455883) (lf 16175145189)) (node (node (lf 6241361947) (lf 92369177608216) (lf 6241361947) (lf 6241361947)) (lf 11437233557518980268054) (lf 5839151171) (lf 132507192058063)) (node (node (lf 3422871587) (lf 138550948364346) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 53332555767885) (lf 25636487230)) (node (lf 89464347826477860678582308) (lf 106115691389089) (lf 123710025113761) (lf 3211559)))) (node (node (node (node (lf 147339658756124) (lf 3408183) (lf 147339658756124) (lf 147339658756124)) (lf 58827831894059) (lf 5570617411) (lf 59930162520133)) (node (node (lf 118208171532435) (lf 3539301) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446953) (lf 14832738507) (lf 68726792478821)) (node (node (lf 2214846491) (lf 116559507521576) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 52232775721043) (lf 141303419347177)) (node (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 9298167940976811344076) (lf 3350935))) (node (node (node (lf 3422724115) (lf 3522881) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 125908377182403) (lf 1892455)) (node (node (lf 101715094462613) (lf 3441009) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 6375989319) (lf 130307900350669)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (lf 12416622745) (lf 53332287332377) (lf 17181769912)) (node (node (lf 56628540137507) (lf 125358956118106) (lf 56628540137507) (lf 56628540137507)) (lf 4228341807) (lf 6376054815) (lf 3211535))) (node (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (lf 12684992677) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 62128917192781) (lf 62129856929839)) (node (node (lf 123708011454623) (lf 131953610063926) (lf 123708011454623) (lf 123708011454623)) (lf 12685107371) (lf 12765570287405265141786) (lf 208915598639164)) (node (node (lf 1035927981128999074) (lf 138553901154406) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1581121) (lf 53332690051153) (lf 3490073))) (node (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 981897982156300482) (lf 1080992019110461608)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 105015777091735) (lf 1744981) (lf 1080995317913796814)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 68725987057693) (lf 210014103650366)) (node (lf 101716168335525) (lf 106115557171361) (lf 1013431976714698912) (lf 3424553))))) (node (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3408225) (lf 47832446984211) (lf 47832446984211)) (lf 16040452267) (lf 5167996997) (lf 61030076801067)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 101167352037526) (lf 12544200349672429731860) (lf 62129856946281)) (node (node (lf 29140078338083) (lf 131954281152576) (lf 29140078338083) (lf 29140078338083)) (lf 106115557187765) (lf 123709890978005) (lf 17248952513))) (node (node (node (lf 385055) (lf 3359035) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 13624729795) (lf 13134568224772871192612)) (node (node (lf 963870386419859607) (lf 3539303) (lf 963870386419859607) (lf 963870386419859607)) (lf 132504104607919) (lf 14832738501) (lf 62129722662989)) (node (node (lf 4228112411) (lf 126455112319016) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 12617969311018801217558) (lf 9445818464107210014896)) (node (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 1826911) (lf 3547567))) (node (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 1026937276964839618) (lf 13208337187768711561254)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 14966989007) (lf 139104396091597)) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 52233044189267) (lf 2072811)) (node (node (lf 100616656707747) (lf 125359358771296) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 123710025162959) (lf 3178773))) (node (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 50032947060803) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 101167217803412) (lf 123159329751244) (lf 7449960527)) (node (node (lf 1008894837821505688) (lf 117660227125306) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026797) (lf 53332555817045) (lf 17249050845)) (node (lf 31338833174565) (lf 11806208975238511067168) (lf 12986944728738600517712) (lf 3490077)))) (node (node (node (node (lf 17716936713) (lf 3375413) (lf 17716936713) (lf 17716936713)) (lf 8560118005452542083208) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 10256777044239291965458) (lf 3539297) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8781505959783715651750) (lf 6241787981) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 121510330671253) (lf 13577312605488510992464)) (node (node (lf 55528894308389) (lf 1785946) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 139103053766869) (lf 3162371))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 3457387) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544936) (lf 1695823) (lf 68726792429645)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 12953526455) (lf 14899929286) (lf 9445818463007429755056)) (node (node (lf 1026919682631049378) (lf 123159664394326) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 6510338135) (lf 3178765))) (node (node (node (lf 29138736029715) (lf 3195211) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 53328528777241) (lf 116560447045686) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 51133398278171) (lf 1925307)) (node (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 1008928926708973774) (lf 3293461))) (node (node (node (lf 99516339658901) (lf 3490135) (lf 99516339658901) (lf 99516339658901)) (lf 3154468903) (lf 58829979607107) (lf 16175145191)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 93694038668630720082395158) (lf 5704933443) (lf 110620845065368920025317422)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 68725718605909) (lf 1153060608667254972)) (node (lf 57728185999397) (lf 106115691421857) (lf 12986944727638820388896) (lf 3227941)))) (node (node (node (node (lf 368669) (lf 3506485) (lf 368669) (lf 368669)) (lf 32438747504683) (lf 5033730115) (lf 7181459491)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605737) (lf 7315628109) (lf 62129722712165)) (node (node (lf 14832607389) (lf 102265856147496) (lf 14832607389) (lf 14832607389)) (lf 35737953558553) (lf 120960574849172) (lf 13577312604388730732592)) (node (node (lf 99517145063587) (lf 1917034) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 1204243) (lf 3375425) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 1459221259950268482) (lf 127558718357668)) (node (node (lf 84628054252200188107210760) (lf 3309935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1080969475564863656) (lf 7449747535) (lf 132507057873101)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 12953526453) (lf 53332287348821) (lf 203416228479026)) (node (node (lf 30239724216359) (lf 131955757547606) (lf 30239724216359) (lf 30239724216359)) (lf 4362592303) (lf 6376087631) (lf 3293453))) (node (node (node (lf 46732801122323) (lf 3178833) (lf 46732801122323) (lf 46732801122323)) (lf 11879686309) (lf 118211393151171) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 10625756950164884652056) (lf 125356540198966) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 68726792364093)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299262110) (lf 1004422578034032798) (lf 3277079))) (node (node (node (lf 810733705035423890) (lf 3391835) (lf 810733705035423890) (lf 810733705035423890)) (lf 7449468967) (lf 129206375243971) (lf 132506789388457)) (node (node (lf 2214830101) (lf 98966247473176) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835849238) (lf 5839151123) (lf 132507192058031)) (node (node (lf 6644129827) (lf 1572928) (lf 6644129827) (lf 6644129827)) (lf 35738221977645) (lf 68725987057749) (lf 25636356158)) (node (lf 89464347790445215167578120) (lf 141300197744825) (lf 141302345490593) (lf 3227943)))) (node (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (lf 58827831861283) (lf 6644359235) (lf 59930162520101)) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (lf 11215908654132681343016) (lf 15906480331) (lf 59930565189709)) (node (node (lf 2214846487) (lf 117659019165736) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 48934106488855) (lf 132507057856721)) (node (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 9298167940976811344028) (lf 3416479))) (node (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 125908377247941) (lf 61029942616135)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 3557187603) (lf 7449731143) (lf 130307900350637)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 12953526441) (lf 1549291054346977364) (lf 2097336)) (node (node (lf 56628540203047) (lf 126458467762266) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 105784551419033653416149022) (lf 3244303))) (node (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (lf 15906218149) (lf 117661570228418) (lf 1908841)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 1513262256791076940) (lf 7584211047)) (node (node (lf 123705863938201) (lf 138550679928886) (lf 123705863938201) (lf 123705863938201)) (lf 12550758555) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 1035927981531660455) (lf 131957099724906) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356260897) (lf 53332690051105) (lf 3162395))) (node (node (node (lf 47830433718291) (lf 3342685) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 6241361941) (lf 1245208) (lf 6241361941) (lf 6241361941)) (lf 101717107859607) (lf 48933972369429) (lf 1080995317913796782)) (node (node (lf 93469629776035) (lf 123158187999296) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311901) (lf 68725718556749) (lf 17249050865)) (node (lf 128104447402149) (lf 141300197728441) (lf 1153045214564941984) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc1784b918cf62c42463c8c70e6d2e0e0dd8b830c852e3e15d82b91291291e0c78a4716652c6e303860913b12bce5798b1b10cd1eee46a87ba948f291c1684b8d884a11fa419c643106618825c5c7371636148a5c4c02d01161f0445a87d6970f0aec1684b858196033402280a89707283c1784b818572282a5bfc69d0eb11c5e14e871696fb1d64548850490c3234c4304b2b8a762caa44cc8d311311f6e46987da96ef0ed45bb4b7b8f0e2a125bcc78714fd2dde15c8b65061e2dc25bac6750e812dce3528a8f16921d625b8c8df16df207c1794825907e20925b6c18f05a921b62918643114a21b25b5cb1f0ee52da61d6830296cf19ac32b4b6586f61d725b1c8ef0e2a22fe46088be96c30694336863696bf0ec43ba4b5d8d2e2d6e304862294230bcc50882f08f7f1efc0164b598cd218ca5abca890bd1222e446888a96ab1a643ac4b5390720f925a6c15310ce2d342f44b518d2a18d25a7c3710eb92d36554888496971b7c3b94b49945223625a3c8e510320b42473c8e7168b23a445c4b4380e603325a0cab50eb92cfe55a8772967b236c4434b3b8666032a59cc6d70c1e190a59bc2b905a12cd6026842b0a292cce0c78a2496631b543b94b2f83ca1c42596c53d1657054c2f44b2980ba0b52593c1bb0c891e7e0dd87370c8a1e7c4634b25876a2ab4591c2f1164323b440fc8d3103d2c7e4768b1d91a6228a411c86f111a208a58dc86911ba231a503ca07161d219e04285248f53217404287a910ce149258acb1505a52c6614e8710962f13ac2824b159552203a589c6d90ee52a8630486970db22a843114b1186761cf2587c4eb0a0d2c360ea865c9617075432c4a578762295a584c8f3107b0f943d3c7a710792c1e3728642960b16bc3b949eb93d62262581c32905c52c06372864495ff0bc40f283e295fb13d43c74afb875e0bca57cc69d0eb52bde304869f0866188257ac66f0efe1cf2579c2c10e6d1e4e46b8792940328040164af1810a0bd2577c2b905e52bb6348868b091611c2575c05905a529ae02e8a6a95d30d941f247af8f5e0072573c4eb0f230174283478f8f221e3a45bc05d05a51bbe01686ef0f86220445b4ae58436087c2ac855701a6035c237846b13f921361d88778888f235442643a5884a126c22343a3874a007c1d14ae38eba23643d488e713e90e7616a82d7061a0d8c208439b873a0e6a570c4a5094218ca56fc6f703a6195a56ec32b06052b1e22e8ac695b7037c2b14ad9894e110256bc00b08b62b5632a8ad38cb21bdc0ec4ad1894e111a567c9991236199c4c94acd8dee1cb2565c9950cc6246a454c7a91152231434485510e6d2b260b180ca94331bdc50c4ac78dea1952562c6950c652b0e2fb80ca95830eec5454abf84ba009255ec3b50ee92aee19e873e95730cf439e4ab78eb22ad652288d895671b7c53d4ab18c661dac2884aaf8b5e2ab61da8776955728dc291486b91a621aa503ca070a452aa64748866954f28143b94833945222521e2c02d078a1f0445a8832954b1f4446a87e8896f12d425b47c5870e0b8a3cec02d0f3a1f12551c37106a92a8654b877290bf217c46e8886953f108c2304a9d8dd61dca54dc3290e812a6636180248ffb234c3fe4a97948a225254aca930eb929e63638a78952727ac4094a9193d62182547c6df0c0e190a546c3c706092a2e2d78776951329144424a87851200d2502ca0511cd2a16337873a95070ca439f4a81902220e225bc4b70ee529fe19b873e902323744084a7d8b8214c253dca450ee9225e46e889694f31b2401247dd911a1f7253bc6e50c95206e40d88e9106d1f7e46a87de94eb050c1ec4a738eee13043ba47bd805a036c3de87e191ae1f82538c523097e1dca537c3990646102a323c8a50c8d29b621f802494d713ac2844a6986520c123ffc36b0eb91e8e3d187fe94cf1cdc40788e911891b36366802494cb19cc531c33f0e7929860bd823294bf1f8446b87d291b7237446d4a5d8f121cea52dca45101d29664fc880e8f3f1e7c4504a578b561dda52ac3230609294e2e6853490c71b5432b48198f4e20621cdc39b00491e963d2886294a31e0c39f4a4f85aa2936431888d102d292e46e885e94930cec3a04a4791362052522c8e911cd290e2b5875c8fef23443fb4a418f0628fe197873c947b0d4c413c7a9104d28ee197873e947319ac39d4a3790d6234c4764a35866e28ce3c3873c909323444244a3186520c1a517c7850e7528b63f28807916a201a515c2bb06e20b42514c8e9113d289e2538024944b181c3114a23872a00923d0c2b911ce23b43d487a1101e20dc40f82d307ca02b41794a2184ce088250fc6370c6a12a43628024943b18dc31a84a90881284e2698a129437182434b868a94331bd401a4a178c121a743444a1591d222a2509c28d0069284604480871419283e41088a591822292506c1bd037e27be4f7800491371e8c44d4a0b810a0bca504c1bb05e1281e4338a058f5221724fdc6390c6619e40d44393800a06444fd439187260e440124a03893e0092500c7bd0f6300743cac7950f6127fe36b86448f1f1e3c00249fd800a27ee00e878f11aa1eba4fcc8e9103527de3dd88d510ad27d61dd877493e71a944f8c37b0eb527be016879311ae1ef24f6c7bd005927ae3d088de93d3026429949e780e614524f2c1070049) (ReplayFast.packedGroup 6 0x13b429b80af149621d428285590aae10cc21880d501a6035c625852310de23c43bb8773077a0d4425d89ed10ee18343c94c4b912e12e46258877058e1e5c62088510f66198c23986a10319312e303860d188102be475877718020ec44978a3b1265022e15d8c2d0116268c48e89a1133a26ac61a8979015e14ec6238900815f267c27980af10ee07e63048747134d02be4cf84f310d223ac2928c0100fa214c4a7408b857630b40458925138e26c44de856709e614dc0578a4b10ea21dc2828b0f0ab2155c20c805d00ae035424381f90a4630de25c87d5886e2104423878f0c2611520fcc86f155223c44428777077a0ec461b411f8faa1efa057c53709e6159c3fd8869110e23ac29285e90eee300403e8145023e0ef41d88957130230dc197840f063e02bc39e83090522197c0d881f88117263c48d8c2d011631244d78c350a7a25ec6238902989314e429b8907186a25fc623c3410e7d31166008aa590ee23aa045cc2d131a022c4c84853865e0c12045c4ed0576159c4298869110e148c29285e70bd212cc08f8c4506220c6c18f808b0ab221e44308c3f0fcd022e08f80d301ae0554552808a988b12cc0c784ed188a182c3068c3f10ba219441f88190ab2155c5c380d301ae121461c4c3f8c1a182c3038b0f00ae30fa622c18f09da0aec3f388910e6e21e43d288190ab2155c58788c9170e034c242805d06da310e0aa879b0fd5214e2b384ed0576292c408887510ee141458788c90ab2155c303860b0c1a1824219805f00ba015c06a8c410a462aa444285e70bd212c40aa847310a61faa620c4b9187f1154002884a987b15d421985049877181c43b4c318c1630c261cc36d13f930de27685670bce17a425b87b50fd6055407780f70ab2141c4308878986b0ec44648a5b0eed30ce3f089ec986318344f74c2f909e11ca464c365119130b661689bb0b6a26ba616c5ab0b5e26b2615c2c105e130a628a84230a65309e1d7836b07c5309648c8667130d308e26e84db1401308603a839705c9307e4ad869d12ad30764a68c0112c5306e143828b02fd30660e9865c982f13442668428982b23ec60088f89827054c2f54b018c1e2c02602cbad180930461d883bb12952eb63bb8c011759303e6008c0d92ba2c4c4ad4c0b8dae1a22604cb1b180f1a743104c0592c22ab44a44c038c1218825fdcbfb13be1a744ea4c0187761dda2e8c02f0ba9173e2e880310b9d2ffe0a080a497fb2ff448a831711e92ff6190831511f12fee34c86a513a52fe64e3856b13792fde4ab88d1125d23a6482808512a5223644688e90eb12fd654785a10a212fce21e800c951f145408a8510948f027c18248e98eb60dc449e856b1275233600388cc91bb2d3c3ac86a5127d235e1b886a511a22a4c3ad48d5804203a245ac17b1169234e47b8333125d23460c78a2a919f255c1998908919b01b4465c2e705ca09740d5488d911a1d62464c2bb0636063c16848c7875e0c541f148c582a60c841f448b584a206a2449c2c1075e0c540dd82f110360f8a446c96b0ad625a20c6c18d144922063318a46906b1984547424f84f6093a00ec8350039001641a8004805b2204016479991021e623e7c8810f9d1ed645a87b48f3722d43cd4853916a214a3cbc8d10f2d1fbe46887ee8fab23443ea47cb91a21f2a3d6c8d10f59186646b8618909f235c427480391ae200a3e4c8d70f911ee646a87b89003235440047f391aa1fca3e8c8d50fa11f9e46987e690ef2374463487591ba21da414c8dd10511f0e47487c2907f23a443a482d907e20b2081c88d020521ee446887a90df22344374737919e1cda448c8cd0e6d1f9e46487368f87231439b47c191961cda30cc8930c311ee6448861882071f9c081402d8f8600b23dac7c1005900763dc801c8f671ecc00e479b8f6a0072002c79b00091e663cc80048f2f1e5c0024b738cc22dca3d0c3130f4120ce303883294ef183c53b4bb78cc22eda5f8c67914c52e5e1968b969667198c5994a21866e1f1211ec23d14412e3624d8b8c97df19e43a0424f849e0aca5f6c153063a0f925f5c02307552fa622e865c97cf239c3ba4be589aa131c3964be38e4e132439748c188461962457c8c1115d2f86168881391a6204a455c8dd11551ae635b86b900491eee3dd802c97bf09541194bdd8afa0e0c3ae427784f209dc1784bdb878616cc3bb4bd980b20e0c1694bd781fe0b4a3dbc01d11021eda5eac5b509e6148a5e9c6990eb52f462b5899e979f04dc2074bcd96262ad45aa47938f2600123cac01d0f2a202a5e5c73510cd210e46b88429793011c083807a978f239c3884bc58ad61d625e1c08512012f06372877293ef13844fb802c968b19e439e489f968a227a5dfc47b08512ef6279899e97771c443ad8a9991b622ea368c6c515311b3e36780230da1211e46a88469773188c314860b08692ede30386df0c892ed60e783029767199c58c4bb185820eec1aa4baf93ea1dd45d6c3b112952eae0ea830a87ab04fc0a1853087a70f5401783d29753237c444857d0eba03e42f44ba78c92228e45188d311da1dd25d2c923139a25ac14e83b107c52e8e22f84c509a61ca25d0c59b0b3200925cfc5ad0bda12cc29143ff87fe0fc41814b9d82860f5a5cdc537162d2e6617382e3022601e25cbc3cd012a0c125cac97106d626125c9c3150582)) (q (ReplayFast.packedGroup 6 0x23d20fcc2bb18ca249c0fc88ed11d61f9c41488751932185c57285590aae034c06b80d508d611b43cb87b30f7e0db41de835283f32c4c3bb8c0112560ec448a866f147e2462045c08b083a1a044e789c7127a1cfc39d81f90e8e272a0fcc65f061a0aec491818f0c122cd440e883911d607e44bf832f12aa30041dd82f3174b169c03e853083f30d1c1d883650eea2e9437281f88d031a0449a4c5f993221dc34fc4fb0f2d1a06340869e954318944f684950f611a7e627899a8d03246c20e808b0d0227144eb85ab0d3e30d44c4818f1542278c542873f13ba0cbc63c46818d02312e2d5898e8d031a0434fc65f0e751a064c9818f154232744758c350ee61b943738777077a0efc0c786090cfe317c40a880f113620fc31186250d3e1a84340842b0a221594625855b01a6280262fcc9f0ee61b5415d82d5009a144c28a873f0b3616645d08443084630a429781410ba6131c62f8a8514f21cac1558982993b264c64e8c9f861a1cfa64ec18f0c120aec59ac8971022189459a82d4993702642984c998c2a325e27c8876992b05542f74c9386ca0b4a648c6370c66097c0d44c8f95c2139a646c29d07c5322e04c8304883b022c39d873f0cea19ac20e89c5139e251c49689e313ba16ac63986df12be1dcc197833311e6262448887a706ca321e14e88c4883b1cec33586750cbe1cfc20e85a70a5e112c64385ab139a27243a386df1396183c32188a511de1dd44fa83b112aa0cbc4bf4c87938626fc36f87471382183c32188a511de1dd44fa83b112a60cbc4be441d883a24d262dc1bb1601107615d873f061a1cec33586750cbe316c47688eb11e6204c58e88290f4e1d1c63689970dca31943078b010c86112c29785330282174c2578c8707620d941698b8706a60d541f1816f04ce0f9401f841d023a27ba644c4fb09f203544f74c878e7e246c6398c8592ee0cbc4a64c8388e6111e22387ae9903144c288804d0c560b4c1b1876e98b71dcc62d8b130dca276a3eac53709d623b4478886110d61f543f34c7f982230aa63ec42b030218da625c77718960ec44be4aff861a0aec1a383330682254c4be8c0518220d9447688f31026207c3d38aff170d31ee4c88537131531be51b87728117022c637899a98f331cc4af4c7795162fb463ac7a711e531ce60083bb062206ec6394c6f98de24d2639cb21185531be616898d131e0aec2798c6e98e30a7418d83e298df313c632873b18db19ac4ca474586821d12635c2d306aa2fb41f280ef00760474634c0db00c61f2c3f14c6787760bca632c60f0dca21dc631c8eb0ee53186269845e98bf303c197898698b7316c36f8c5d8e8e277a62dc74713b13166335865498a719d431a44bf887a10a2045c993068e12fc0454c51877e0ef450044bf985a263425f898e989730043b98b1312a61b944e1832f137e30e6337873c897f12fc4cd893509e60aec61c853b1896314c43b88eb0eee31441d88c4098970aec61a8c4118a223b43f38c4b12ed31461a38c05188e3052620c73f065e0ccc47e4c3985761d1c4e5860910ee23ac3b98b130dca273454289c8897f13cc4c884bf075a31444a3892d0576063c61a8a8b131223b4409886b0fce1494305860d188215b42b48c39188e2442628c935075a13cc15d8c5118a6063c306860b075a13cc1a38c35151623b4620881310d615b42b485251872312c1e988fd18af0ccc39f4c4b8c12311c62544bf89e612fc489894718ae316454588ed11e223cc43587e711161e9c29282c100fa24bc182830d065e234c499808302a617b45cf83e507ce0d9c14987bb0bd2123c08087ae98b30eec1d8892f12660cbc3a3873d12863164476886b0a4a01f41824c598ee62c4c37289450cde250262bc6090e8e250a429c0d713f912fe27982bb097e24b4629889110ee21bc47585250eee300403e83b1122a214c48c4c538c1231363a38928897f0aec27984bf189a2a2c47687e718831834305860709e623b4475886b10ea148c2ac855701ae3102626c2bb09e63134628c87711d61dda626c5690ada063c279860b0c1a31345458c3511da2624623881310d624442928c39863e01fc61c8b86989b18242798a8b186a23b4435852500fa31443048853188e312c4338c4c98971d1c48644bf831e0aec27984fd18a61f0c448887717162214407886f10f623ac464852502560ef43b984bf0f6a1eec3e687eb18ae15642f480d31895315e15d856d0ad21ebc1b682d7170e00e418f806298a7314c4cd4c5580c61e3c3e34c538c12313a628c7471309313e3a38996989b1d1c4ad4c4b8696055418f8b8683f319bc4e4408b81160eb40fc47d59116148c3ea85e698930d9461fc29d1125001621b800510891f5620f84b30a0e141402b848d0fa930de41282f083f307e44b14c33857621da0fccc2d1866268c4cf899d126e26ac3bb84f3057623b40fc87e6986730b44c6898f09d630cc4e3893f0ace14dc15d877711da23ac430886b0fce21d42828b0f0a46107c2ab848700ae30da619cc330a6e248c624893c986713ac6198913127a1ddc2b388ed11d623c4430886b10ea222c2828b0f0a4614942ab85e9086610c407b8039189530ce3bb82bb09d623b4475886110d61f9c43a85231322159c2ab84b9187d022e0458962815f30cc06c408b985a022c49b8913127a24fc49d89390ace) (ReplayFast.packedGroup 6 0x1b7c4d4415582aa34fe3dd87e8824b049402080da9a7b06ec3244a3d824e2d423e7c7cf132121f615d8371169e1d6c24b8a3d0fc603d407f835505a6204c41547e38b061e6c43e47cf8f9e022c69287e3123534ee01382228fc7327c4c5854505760dc46578d3911be23644098827148a0b4c1aa8777007616cc06d87e30f9634bc0314d3985760dc45a785651a6e1ddc47688131a4e0b4a69bcd2d195f0aec1b88bdd11be23644098827195d34d62a282bb06e234d43bb88ed11d6204c40f88db10520bcc5a78355024a15ec5a84d358a8a0aec2d78d2d133a34ce46d8ce29a632f745498bd89a5f16c42d982bb06e234b446f88d91026209c52282d306aa0d4c3ba804f0f7934b62d885b305760dc45a7875b0af628f43d887b713da22c4696877511da23ac409882916a20d52696c2bb06e21ba413986e306a61acc415881311a128f615d8a3c8bdb1ec42f689ec9a5719d451f4bb98d4a2ee201fc7b5007e1f3400080629a53062c16b4d2587620eec6924d27809a144a692cc850e7d11a61de83bf05760dc42d887710f7e27b43cb87b1195a11a435186150d11310e289898a8bdb16c466b84b70af6310c2f64d238d06088a690c74d12b5347e3a689a69a3b12642734d1b929e240464d899c807f1ed44f687cd195a018c01f803b0fce1a1c1ac4d19970e330c68bc18313f9341e27b80410a4933f621e851096a30aec66182d30f3600ec3f280da8f9f022c67e8d0712462d4468b82bb06e234643bb87cf11d9346615d837102520d5441587cf90260b4c468805d138e1f3c4834b519246151468c8d1716a1343e3a689ca96a30aec1b88b511a1e1dd25a8c2bb06e21b8c3768273139a27241a9866f105620b440988e5170e23443ad818116a2271a68cc9230a8a344468bc31b063e25fc62389069a2b0aec46f88d910261f9c413835506a605dc3438223002e062c06d8d1380ae0b5a688c2bb06e234245398d0f91da23ac40988db105232c46618b4f06aa15fc68187df0f5d342615d83710f6a1eec3f28d09169e1d6c2bf85810f5e28f66618241147a203a684c2bb11be236440988271a060d52683c2bb06e215dc5a788d9104e29141aa83530eea1ddc54585a70b66341c29e891b11be15141b88d0906220c6c67c8c471a1b252c685cc9b12f53426139881305762e1c66182d31a06060c27f87e50fce201c34382229a0f15dc5a788d9148a1ddc2d885b30eea0dc415d882706a609cc1aa88df102621842a28d010f6a27b43f280db00be0b5c283817119d1341602f82d69a070aec65882d300ae036a680c4f100ae141a67ec08b19fa264267fc8a50f8129c62dd8a70955716ec5558a9c99fb246c1d8897719f60c7c62388fe99f715dc5a788df10260ec41dd82bb06e20b4c02e8cf9188e31046084cf9988223e266bc5b119ad10b63dd842d13d933de304894299eb251436f894099e7250c36c894497c72f8c273442d8f5e10b43c94cf18c1a182c3c94cef8b5e32da676c9c919d71b944e54ce989de13c43c94ce798b2116c50e4ce58f7627b43df87970f5e312c216423182fa08c2671c81d11d60bcc5d2877699c30f2c01a4cdf810e1e3a65cc365197133763e188950c45336e2e5803499b3117401a442d89de10b42824277823e01041aa411f85e609dc08f808c99af12dc2f34cd5803a211421b4cd3988e2432668ccc70eed333e36f8982945b036c5168222999b260464e86750dbe261a665c9d50db2274a664c341065e23e2663c3b112ed33160d88b0099870db40c58b8699831c3c0f68712997f1f8c3f28807044632ec3cb4cbd8cea1cf265dc4ef0c2a1f9a65cc05d17da2a041694cb789d6149265ac36502960f92659c08511e932c615d836f00be0b4a657c2d301e20d52348c68b09161a42656c7e11006088c1ac803b01b532ae35f8638995319a431a4aa1831e181c59986ed1541329e0aa85ea994b063c314408b8116328e3a4899a98d723cc3d388eb105223b440982bb07620d9463547bd84e61ef2634c03b18d132860fc83548117022c49a4c4d8de21952045c08b1321312636c89f48f9f1cec39f866b0cea0d0419989c9139a25fc624895483f320b4479408b81161f3c0fc4c4b8af215d43d8486585aa140e39885030c491f3e3e78c4b10c9305620c8436949f1cec39f866b0cea0ccc1a089bf13861b7c5d74865931e1ddc1d882bb068e262c2768567149e31e42b384ed05760c7c02e868110ba219441f88190ab20d2c1694a4f831e1cfc1868a4f188230541a08c04949f017452786808f9f312c3e7898e919f13bc278878e8f9f23b44308c4d119e1f3c4c584ed0ace1a0463cc73b0e7e310463c8341121223e43358c73121531e664e8c7312951f3e47987a711d621d441488ed10260aec1d8836506362fb41aa8b8705a60d4c1f180d301ae060c0c582930446202440287cf0f6e018c2b484ed0aae1f9c2108796919f233c476886105761cec39f8c7909da159c6328681193a0d04484866b121532764c0866b130531e64d189790cd60cbc4d28c73129d233e47987a711da2c7440f881305760ec41b2831b17da0f8c5c381ed053a079458082f10e761cfc467866b0cea276a626cc35193e063c476881305760b5439f898b00ba25dc1a088fe8f2313b44c541f9925a24842d5891d0ace13b40fc8c4c8d0314f43c8441d80ba))) (q (q (ReplayFast.packedGroup 6 0x26d26a2c5af0b4e23fc4c68c9b1299341e14c86ad0e21339e32f8740983b352c48748078b6616ac3c3837105760c7c6988999183a34dc46f88d91026209c1698a2b19860d541a9804f0306036c3f28807148a1dd437186d90445307618f82bb1a620dc460e8b4f11be238446c8813115e209c1698a2b1986013c0c185ab08d130763b882bb063e34c42d8857b0bba22366338c5115d60a643568815117e1c4a439c04f030611a2424c5310a2601146b545e58f8e179442488eb11b6351a424cc1d0ee61b843bb83bd077e2c4c3e385e5011621241ee84fd06e20aec44688df11b2238c4098827107e222c6a2898f0a831ed463388731006213c2a080ef02a915062f585e909ba150427987e70aae1084239488d868e2d3c5ee888d0af632e63568c50983b022c5dcc787133121263c3837105760c7c4cc88491ae20c7c46b87730dbe339a59ecb4f167a179a424c3dd06e20aec6b88c011909179604587870f8e0dc42a28c1d177223b447588ef102621ac58e88db105222fc5a78bdd0eb615942bd8d731aee0dc43ad86a50d5a2d3c2bd856517ba151415d8cb91a720d54289804d05ae07bc0f381e90306339c36f86490c8a1c5430884db0bca1ecc42487971a0e114a65cc3710eb61ab45a7856517ba0aec1df83bd0a26308c02682d305ae07bc0f487150dc232e26bbc30d19920eec69c4d738576243c1a08513009a34a416982d70f6e07bc0f3818f116227543598b010e8219ac4ed4bb98eee0ef41df87730f0e0f744cc8b130dc22ee465c88df11b2238c409882711160ef41df84fd06e2319c3dd880310e235cc2be8d7701df005c15d80f701de0b5c6bcc3590306088a6b9c7bb10e213f40aa8d731aef15042f44d738aca15ec289804d1a521ec265cc37119712ee66008cc90f0e26643bb87730dc21b7c6b9886b1026226427e87410cbe319c6bb8843003231b44c9818f177135de3a0865f077a0efc27e83710576319c3ce87c9109631b44c9818f0d4a0b5c31187311ab935ce3b986e10eee0ef41df837111be32e65a78bdd197130763e3837105760c7c60e8d7191da23ac40988db05a62d3c6b7c04d0aca144a60ec7c701161e1c1a38c1d0ee6266436f831f11ae0cbc6734d038cd61d02673c74118da264a65cc75b0f7615ec35687ae994f0c7465c47c79236022c3e38ca7133532d62758522994f0aec3c1877f194e32d44bb83b106ca0c6c14e83e3107620e441b8813105229141698b8719860d543bb877514e603c40c181290b561b8c65fc6d9195a27b265ac2bb1352270c4c38d770b5613b42b383b106ca23ac414887506a62b9462e4ca78a8a339c6b788ed11d623cc41487a7196a35ec4bb4b3b81322cea625c9ed0f6a312c3f58ca6996b204c15d89a9130e0ec41b2831b196a0f8c1698b8706aa0d4c66182930076060c65f8d029adf151415d8d6f19a216cc4bb83b106ca0c6c14e877507c61b8c36c883b1072204c4148cc305a62e1c1aa8353007603c40c18a2c9adf151415d89a9130e243c1d8836506361ddc545877514e6169c4db8c9b12ba338c408882919621ef2673c31f1ade35cc18f8cc715161dd436a86df1ae2204c4bb8365197223245c3899d134a268c0c0866b19cd35c641d8d709adf26a44c383b119711f1e65187c71335354641f888495d70c7c5758cc30f611f1e27e808b0f061dfc6a88d7911da23ac47988130f4e1f1c6b78d7b876231c61b28c709003181c3f347c790520aec4e1898707620d9418d83e507c60b4c5c3835506a6330c0a882930076060c03187c710021e3c64c82229af33544045877f0f060aec6bb8d7907620d9418d829d0eee0f8c2d385ab185a20ec4828531103e326c03e82f312a535e66b7808a9aef270c52b89869aeb0ec43bb4d5181161e0c6a88d7391e61e9c6b8cd6712ed354618f877f0f0635c415d87770eea29cc2d585b312fa270c1b28d671aa21b8c41d87b510261f9457582d3009e036a694c2bb06da34a26b8c3b11adf1e0c4bb4d6d91fa342c5d74d6b8a2614446a980770846158c010874d099611fa6b4c6b50c65357e2b68d5e96db01345b64d67876235961b28bec9ac70c6c6354d618776282a6afc0d30ab135760318003007211542954d5b88e615726acc13d0095329e6118ca69aaf075c32e4d5583a20c0a6a9c107008e01da6a8c2bb06ca2fb41aa8d4f905220e25ebc2bb17ad35364a58d0b11f9352e4ae8c9b136d1ef615d82d306aa0d4c02b81290f792f5e1b78bd69a93125c3d84d2d93da3496401822295d70aec1b78aea99730aec65c4c959846325267dc3730eb609041a94c67877e0ef44f6408b811624d2618c6b103192f461608c6695ff0ec4527435191be236441f85590aae035c1a884bb18621f9a527c36b02a60f92233c4670aad022e64f808a8f9f15dc5e8408b8f9e022c52789231242350c1dd83b1122a28ec48c4a4f93221f3c0458d25195e350c527880f103229144728d2d0eed293e6a18caf19f623444de8a4f120a34bc3bb88eb11b634e2527cd4315fe23645228a4e95ff350c6578d2d15fe1cfa6a3cb4f1a8b15ac4c74cfb85760dc467d8d43133e15dc5a788d9104e29141a987750eee29cc13985b31a11350e2b585ab169e350655a877699f70eec1d88cfb133e253c4bc856b0b562d3c46f88d9102629144688773134628fc3358675134a) (ReplayFast.packedGroup 6 0x2762639c74912a507b651e8c7303da278c640898883db07b46408976995f17fc30284c709d1320618d8cae98bb165464041ed8f02261c1d88365063630d43bb89d511da23cc4098b1d0f4e2e1c1f181ed03ca1cec33589db16023172639ca3d1332266c6398acf0e8e3514476889910261d1c15d8cd316ba264a669c7891476274c4ad8cd3031e0c4416a804d00ba348c4d34b5d831e2d726a2cb13132d31ce6a187891476253463989949a871e2451c4d3f8ee62c4c36f89d89a77215c26f4d398b92171c01a4d37952e2c4a0e1c1c31919344e0c782bb198632c416a87b100ae344c6788d3591361f02698c3bd0d9b1b8c3ba46cb8d961b32697c7470e922702694c10d0c09348e2ca85129a3f183c43b4d15803a216a682c2bb06de3412689c4330d4e3292664c60919731a5c3104caf8762323463a8776838720ec41c8837102620a45228cc3170e0d540e18352991b0d946464c9592f223244d14c6b92fa31a646489bc8a1301742844c4b8cde1d02617c32115fd22363718295111915ee60a8c1d0f5e15ec3558758983b15f41ba875c982b0dcc5b1c6ad0eb52cbe4358861196e02b45874a5f976e1a945978a24947b003c49a488d96c61dd2439c32102a60f9a403c1bb185506d630981b50c891ff6212849b08851fde30a87968f8f00e404647ad9a7e055a386c1771a45179640982d285330efc1de87bb10ae15fc2c08c510d5a0a6426f87128bc3063c6898cf08a831edc404837105761792234c371101e206452288e50ee62d3c3ad86e10afe160465c42198d561c3a007c00f1321070e5398775030604a4139812593da1b64692408b91b62072007c91b0f8e0dc415d808b024a003c6a181c30f0e08642bb8b4f11b2209c52283550eee29cc3ba812909fd086610c8d4312f2267c18d8c6b195e1ddc5458d350b4e346a10cc3710576086418f8d4312f2297c63587768387350c1b884690b6616c40e18577169e2364522877509ff0aec46c882706a609cc1aa88df102600b43da89ed10121f9468a84f119d2036c0c18d048387070c23485af0b4e350c4cf8d1b062232bc69a446986e21ddc47588db169e1d6c2bb87cf13521a6468f4421888218e20e1cd430386297c3bb42198aee005c0fbca93169d070e18f82bb1a620dc447688eb1026236c41480171456330c5a7875b06aa0d4c4d481830af61a643db8b51101234ea007c3b1001e25da00bc31f116d003e1dd8787001e169c2d780170386346c1dd85a70b5616bc60e82bb06e22d3c46f881311b2209c47088af117e21843b885b1077a0efc63387bf0fc207dc210805700be036c1ac84690d5a0a6410c871319d21e5c2f087e708321412234c2bb169e23644138371077e017c2d88c670fc216ac02b80db06b20ef43da87eb11be238c44588e1115e0ec42348c9502ee13fc3f3442185ae07bc0f4818319d2141c2f08715133107de15d83710b5628ac1698cc31962060c02b8468838715dc68d415595260b4a00bc2bb063e34c42d58371002e2d3c46f88e111b2204c457882714560b4c6618872802f0aec18f8d310ee216c42bd85770bba22344d4400f87760dc44038cc9147a003c2b588d9148a1dcc15d88df11c6222c41f882707620ef41df801709da357c3f38557189634bc2108685003630bc63340178ee6204c1d883bd077e0aec4d48b130dc21502007ca3d11c6222c46c8a450ee6209c46f886b10261ff41d883bd07760efc1b882bb182a005c00d818b1a5234dc63480571a5e319c3ce87bf02aa1f8442d87ad0fee17ac06d800f09c20d6436f82990e1a08640e181f698d30ef41dd83bf075a31a269bc3bd07760efc1d6857718d3253c4d489010dc21b7c633879d0f92212c6458063133a13dc6ae4c15947a238c44588d9148a1dcc15d837111be204c634898b1a6e006402f82d70306063c60a8d2f18cd3056430884319d21f9c60a850a9a6f1dcc1d883bd077e312e6978c4b133131a62be8c689a5f1b844cc4c698af615dc62886e1135128f65a785771315201e1dd837105760c7c40388df11b2204c52288d105a61dcc02e894f1352268c19786df1a062692403c2bb063e34c41de8371169e1d6c2bd85770ad626a434c86ad18a21edc37088090ee623b44758813105217965158a3d1af104963e383710eaa0aec04584fd024a1e342f285a70b5616cc2d7880714be34bc6578d3911be2364409882705a631a41aa4d2f86360c446a64a5f85760c7c69885ab1a5d201e1d88c1112fa25ec64d852f11fa212418f85650b222d3c46f881311a228ac4c081810cea287a2f2c4fd06e20aec6638d430eee23b44758d631026236c5a785651a72144c186804d05ae063c3a086751301176e27a8522824b1f1c04585e50b5e16cc2d5878706e20aec4038d451a96176c1888d37195e237c46c8813103e209c16982f306aa00ec0468a5f0249176e2d885b30b560f741b882bb1992176c5a788df11b2204c4138a4506aa0d4c3ba86e30db200b43da88090fca17b406d801701e2088c0c182d68bdb000401d8d290445176e67385b10b660dc415d85650af615f42ed85dd0a2601342f6877511da23bc40988bf05a60b5c6b5c1e90e2917b61b886e313da35ac3ad88df11b2238c4098a45111634a42f64d6b8d5a1ec26a5c5af0b56169c15d89b7183a0c446998d369a8b0eec6a24d478e9a)) (q (ReplayFast.packedGroup 6 0xfc3b883b1077a0eec1df89990b4e0dc415d85d911ae0d4405988df11b2204c5228a2b05a601343fb816d0b6e16d463387bb0f6a1fa443887d703de2bac5ec86ab02b207ac04741ef9ada02de2348466811f1f6c027808f0a7e02da0f5c1f103d62eea0b6c97d192a254a059c3bb07620d441de85a706e20aec2ec8b4f0eb630542b286ab0d32014c076857317ae03fc07d80f5101e205c41387dd06b207bc2dd8c671006088c0b681770f86147429085130a2202cc233806708d22fcc4c044698f12311a233c8fd0f1233e21a8c979192a253a0f7c1ef0a2614c4297804500ee326c6a28c1083df351c4d640538fc616dc628403f86e20aec2ec8c5f190200fc3bb88ed11d623bc40988db105222fc5a7875b182a0d4c1aa86950d561a9434c80f50f361edc3d887af00a61f94404885903de15bc1a884350446233c01387e701b6000c3dc866509be223221ac813030605dc16b85010fcd0d46014802b0bda036a0f7cc8101ea1ebc58e82bb0bb21c1c3f186650dbe06d40f74053902628ac0c1818101ea17643db87b110122164111802b0dc60a54029865f03cf137c38a40538c6a1cec3c48980807f317c0f3803f11b229143b986e105760dc446f881311320ef41df89ed00a6063c33386a50bc2188a029c1e711b229143b986df08ce3204383403f91b229143b986e10dbe2c4c233831f077a0efc64083710e0e1a9446f88990cce063c311860b0e62329440982bb05ae236441f882713da00fc3e4884f06a2224c2498d5a807f2264333818f0c46182c652881305760b5c4f6884319e2014c01f801b0869079e233830d077a32041b882bb169e1d6c60a86ab0d4a1a640f3857315661edc3d786e110121dcc673870711da23ac58e8829036a088c1ac81ef81ae153c3c786110fcd079e1b8875b0d4a1a643558c15169e119c1de83bf03de16045b684690f361edc3f288090dc21dcc47788bf11d620a44768b1d061a320415d8ce70e0e06d4111835901b6015c16b81e703d21924259871483df320418682bb0bb21f8c07f80f519ce1c1c36f877311da23ac4098b1d10520b5c0da835903de34b2383c31f061a1c1c63c41ef83d2079c0f7830d19021b843b988ed11de2c7445f87150966192464f87078e821e2464e4467877a0efc1b882bb0e0e237c46c8813104e20fc5228a2b05a6330c3b98b1303061b844f6880304460d64078803b0f6232b43c985711912119a383c3710eb61a643558b4f0aca30541de82bb0e0e3144370877311da23ac409882905a61504026856f18851c1e1de83bf05762f5c07a8815101e1e8c4138a4506b21dcc370870b0e0e34b40c1817303e9317e1b882bb0bb232fc3bb88ed11d6236c4148b4f0eb633ec1a9835518be0c6c1888ca098bf03d424b87b711621ecc40983710576234451582d30d66060c01d86830f2e317c65d87e2997f0eec1d88ca192ba261c64ac789147532362dc85b706e20aec5a78c150a9615c42b983550f6220b44f688f31a612d461b882bb1a222d446508d3098d70dc415d8827148a0d546988a730252342262ecc511a0a07bc6b54b6f8fc20aec00c848d0a16015c65680db02ee0d620f9c70f03e61c4a5b6c5810afe3142559c5710ae6314253dc8d9107e155a45bc82d11c9224e06b80d300c51f4e01880a4811b023448d455382c617fa0f6c31d116d070e00a80ca836f13ac48e408d857628f40f681b7011a278c4c483b106ca0c6c0e1408d8aa61e043a48c9f011a204441c89770d0f0ec4646408d91261e0415d8ab30b6e16e43438a7b192a13b404683b106ca232464682d3002e20ec41b80571212207c5228c570eea047c4ab408d857626040c786671a260b543e989ed18ce017402b808d1a6231044768b6f129529ee15d8a7b06ca0b4c0268d2294f726045b68d228d0f16e42db8cc30f020aec51c8c5d14f613b44bb83b106ca32345c3883b107220dc0c187e7105229141a98d310eea1a1c6964a7b92f226941d88c8d0dbe29ec41b4c5d85761e0462e873a956725f463583b1191a28e441b8ab3137d224e15d85bd0b7616d44be83b106ca0c6c646883b107220dc4098829148a2e1c1698cc306aa34c43ba818301e232fa2a9c98706360d941d882bb0e92270c2db85b91126203c4088827148a20e41a983550eea0f8c2a98273052e1f0c4f6868702ee3492449c7810e760c6c1b282bb11922e1c16989d5030628e462e89db135213b400b8057121e315c4ae889303760a4c61589ed103a1e4c3088876836f06dc4cd4d458f12058c697c5ff0c06128c26284e898e7144c28a85931153108c221488d93da319c44647f78b0e144a0dbc9990f120aec51d87f711520c4415d87f7036e23b444c881318e6264c669c66716b906de15d878914761fdc45483bb036e169c4fa86d918e6203c4fc82f300fa1d1c29889b498e71d1c66948a992ae31cc3a3866712b61b64304869716ba22a444a41b7857616f42dd85b518e60eec6a288ed103e0bcc6158521010e06dc0d987e71a5e353630a89ee9a8b16d44fa86d91a5d1fde3c48c9f0f1228e42d38a3b05763514476881f0fee35341dd82f3185601f40dd8531136535363c48a3b12991fde40f85bd0b7616d46978c7307760bcc6158521010e06dc0d987bf0fee1f9a6a2c7470f1228ec6a286d91a9727d44a64d4592b627d452e86df0cd6) (q (ReplayFast.packedGroup 6 0x310e2b7875c986f1dfc5424bf389da15bc28343778f0a2a120c5c37703160b42121c37705a2090c1f14bd98aee2d3a5ebc83911b62d925b9c737037630da5b8c813103e1e9c16882f103ca2db25b7c56f0b6a35045b24b6d86f60f8a1d9c2b9061e0ecc04482f296d3062c68b4ae9861e0ebc5744b638db21dd25aec13301512d6e339874096b30dec02e857705a6204c46f8b6496a319ec1a247a989da14e457385b50f512c560aa875a95d71b6450d4ab383b2197252fc3c305e604b43bb438187022d8a040c3c301020bca526c57f0eb127fe52c82d2919f0b9c1f582e89127105c238488d904a0bd2417c79b105e0e122a0c6670a81220e36b860f0f3d03e61f380f907c51236246848f162d03de44183e501f603dc5874883820203f4587487d876a0bc2438c8db0eb2292c43b861d0a09217e3c48a7e90b7025c0b4460d8c1618343c74843841e084c13e82b2905b0d0c39f41f5853a07d2415c6df1775205e14e88c6901713ac29c805d162a219a3f4c0cd019204cc0b447dd90be17a23edc433086227f23ebc7c311b11ee609b81688ec71ac41be8762832306445ad46bf8d7e1af401247a3867a1c7e03982e48e17113c22889ee87430e7c1d080248e0f209439b461989520092284c4eb0a7214222f6c6d50e4d08861378173044117860d286348bbb0dec18d818f0a3916fe1da82b916e227c22a9c6670c121b6431085439766225c45d45418c1234d45ae453f86fe05341f4451d9132204c31184ff8e660b42259c13702c9119e35f86bd05c60b9c21ac11300490e4e0c48392885b1dd40d88b6888330e04358875a8533183415e8876825f1a9430386610dbe10b43ba8773025e106414c864310662dcc4508b1d0926225c46d88bd144a1d6c387810104921ebc25b87ba85331b7c216877508321dcc33086070d4a10d445e88bb1132236c51286210eb21d6c249810104920a62229c329060510d636f842d0ee612f43ba8419025e198430386a50e1e1eec3ce8857109610d4310889b11c21d6424785dd09bd10d625e8415091a114c2d784de885b1b7c33086070d4a23b447588ef11322c7446d88bf144a18845db8a5f0eb21d6c388824902de124c13481010f621edc40587f1053e27c40c942998f620a6220cc6df0cc21a9413a826b176e227c38843bf85a6293428343518272028a14cc4bd052b04bc4f641f385e609d417a41f1839e0cc410741ef809e0afc16941eb8f0e34aa0f4c5130a2a045c53641e79842288a0b6c60f13fd05660b180cc825316dc54e41258de2195a077c53309a22a7a05bc71f0c09023e21f8b58811b16d44d8405789da1562029c04500ed00fe155872a8037006c48d402b82e208fc111401b811a28f401f8999003600ac186831b063e0c4402983710576015c0c786670d4a1d6c46f88d91132204c4138a450c460d546988a73025217844f6405780560c3418d831f0622014c1b882bb0bb2023c46f88d910c2209c522835306aa34c43ba8a7302521b6436f84ff13da1eec2da854b09da21c43f381770c32106402b408f80560c6c188830d063e014c2d38371057617645a7875b182a32342bf85810d321e6c00e87b10f5e1f9442d808f0b7a16ec27589ed0dc60a5469888ed11d623bc3f38829117e0d4c1aa843501b6000c3dc866503cd023e23380b71a19014e1b882bb0bb2023c4758d310eea29cc029818f0cce1a943ad88df11b2226440988270c460b5c1a9835502ee182c094803b13dd014e0298466811f0dc415d88db10522d3c3ad8c15191a0d54355805f81ea1f8a029c469199a1d02015c05306e20aec015808f00a603bc41b880f0d0e017a077cb4f0ade31aa02fc053169e160446b857f06e21d6c34a856f0576005c515818116a204a40968355105620b440f88f305e61dd405b8981199a18d2015c029005616dc688405386e20aec2ec805300be023e46f88d91026209c5228a2b19860d4c1aa8d310eea060c094812480bf323443e40538b6e29cc55a887c803700fc4cc805306e2023c46f881311b2291441388e1117e238c0b6831f07620ef41dd85d908ce07a435586ad0d32056400d85b718ce3144401805f01de034c081401b8bb205b404788df11c222fc46c8827148a07a435686ab10260c7c3b885a703d616ec00d8c5c83d70eec1d88467016e342c60841598b4e15942b781eb02b107a6430831f0ee20ef41df81f3096e0a643dd885710e2006c2da84ed09be123402bc5430a09006e1df83bd0f3a220c3df82bb06e21dc414c8c6710c216fc27587e703d2123400d850b1976185c02b879683d30ef41df87bb1a75006e00d8b6e82db1dc41de83710576176404788df11c2236440988bf104e291400b8cb114560b4c661818300ae05b40f48cc10d561a6462885b70a8107a643083bd077e12dc63387bb085a1e4c4388cbb0a8616d4656416d85760dc440982d300ae330c658856f0afe150465d8d18811f0ec41dd8371169e1d6c2b78699011e05661d889850e9a25f2047c78902da28ec6904053933200fc04783b107760c7c18687710b4e0dc415d846706a2339c02988df11c2236440988bf148a07bc2da816d0fee161c02682d703d22eec38a869909b205643c485fa80a70eec1d885a706e217645a7875b182a1594355869900a615cc0b6815903d71e242a94159876202ce3a68984811f) (ReplayFast.packedGroup 6 0xa2c0ec4e538b26165c0124e518ef62c7c6e74e4f86520b925d4c8ed111216bc582857717b6341437685e717521d743ac89ed091a09343d84743867e1e1c3a14e4d8996109c23e4e4b8ce6195a724c0090149385e09c8e169c8f04340b24e458d32250a721c6690cad39062b787589c7f1b944a147f38fe61fb271ec37d05360f8a71dc09d001938e601a8adf001934562bb85af0a6e13ac47688eb11e2218443588db11162c5c58785230eb21d7425e843301fa11443588d149a3b130c68e42f987760b0417c4e3789d217ea71acb3f0eb138ce51e89309c631d6455a8aac9c5f04bc4a24c238bea058435c872a95ef072c56e45e396be2ad46d344db83ae195a238c87711d61df2081cb3f16fd01562bb8b7f11c222bc50d8a1711b220fc45f88df1132238c34e86091b322bdc311870f0e2210c40b8823f09b6099c61189ed1006213c6748793047a11c406b80551abe0dd42f181029c5b13445434e2b8b8600d2714cda71c4f2ad46ba4e258dca3712377ca45107e1ddc3b9855704f212ec3774e2383ae0cbc1814c078c12301a564c3411591388649882c1125d2bee1878afa9c3f1f5c3ac4e1d92da063c48b4bf797ee245270dc30f0636245270cc9730d4a25b270bc04901d13856499892f11ee24c4709c317075e293a708c661133134964a28d2512811f3e3e789a10ade26ea707c0970a6133fe67f8b388fbb14f40a987dd0d012e2e0e58302942313ac29b8b8b0e6e11442278825142127fe4ff8a0a9c1b04fc5094da3851600d2604c0a10a612e0604a80349107199444145538d2e154a007c2cb001d202e18b8da28dff0ae440546fd8cfe3022350c3131701064635081908b3f1bf401986fe8b3b1674010859e9a771ccc69d4e0b8d4a2eea597c539165d006e165801a8b7f0c3c2df480b8626202a6c3c6091b0d2d6618e8b5883170c6c0c5408f8d86023a583c60f160d30c63318c309abb1b943ba470d8dee3572120c2410e1908c614182309b77132c6dd435180920d42685c0491a1538264d58cef1371381e1dd8c2a9c0b0d8c02682e49c07001c0cf8b98966f0c3c59b4e01809a14326ffc5ab0ad6179a6fec5af162514a62948dfb946e2a2a6fcc099064e0c1a6fbc00700ed37d65cc8d9d000e36026f9c675146937c61b88b149bdf017418982d29bdb0dac40b4deb876a1e845564de98b622a726f3c07306720b9a6f2c3710eb5378e28980450a6137861da8d2c90c706c443148a78c92223615c888d114d377e0e383028543001c03d426b87ca0fa413582a09bbb0ae417a4ddb988e29fc03b4dd9801201da6ebcb410ee937562bb87589ba702946c04dd1848e09341f44dcf8c0e1912661c31d198537362b385e899df14dc6774dcb8d3a182457c86231b930d8c0c082e29b8f05e40d546a98d521eba6e2c3b50c0e198c0dd88a30c89370e476886b196d2f9e36c8be71765370614987ba9b7f15ac55b8dbd8b562ab26ddc42708c136e64768aae9b6f0dec15c82d282571ddc09585249b6b0dfc6d9c5810eb936c619987409b5f19ac39e4dad80fa29a26d5c31700ba0dec15c89ff1b452aa602e82d894e32aa45228a709b53067c1744ac591da23ac43088db0a0a1d642158ac49b4f0dac3ad4da586fa0f8a25ac4b509821c3a6d1c3b51415368614e83e89b3f29143bb4d9d85ce01145cc4149829217a2101c30b04060c126cdc69d0c45345668a84e09b331a946c8862096fb1a645be4d9784ea0f926cac8bb1b27236c5aa4d91913623843ac4881862222026c7c2c119fd363640e8a0a954b13cc5528cbe94c301cc289427b878e0c8c00f8d8d020e04341b084070e9e09ec53082e29b1b0c8c1724d8b86d625226c4c67b06621cf26c3c6970d1136164a48c5b12e1360e3d383e29b030c1c65683049a9f045456c800900f1231e1d782c1118e353c1a94d7785ce0b8c0898d769aff0b8c6bec38d071e00926bcc2e705c618d431b8113095235de13080248d9b09ac3664d738ce629226b8c7590eba1aac1ba87ae95cf14e45734d6d851a0f6c01887009ad712ac08b80248d3f13e434f4d638ac61d44098810501d11ed643a855700ae1ddc25d8127007603c413c87b50f7e27b43f2879719e203641638876815f15742ab812701ea02ba6aec6711ab7073432b4d458f0e0aac204426d8eea29cc090826d13d934ee63c82c30f2d187e00e88b30d6513fe30f84fe9a6b01b403a80ea9a5b0ae418782f08aeb13742ba84bc8af305442bc85e89a57044c03b4d258dae250a403c5db05e20bcc0dd80851215176e4d9880712cd105620a85da9a4312a42214d198b6a1dca68bc2590565344e08480e89a2304342034d0d87320fd408682e4944b04342064295896a0a52293c2e505d20cec0d544bd8b5e179a1c9c43308620e4a0c6c527097a14920c2ca25031a06144fe432b86560f1c5da47438cf61d0a0fbc1f71455342e09c80a49a13028418540598706016416c4d058b762a7267cc4f30b6a1492661c57716b21cd43404cc18772280265fc5b50eed16a627985a90a4907c62bb8b16824719cc0f841218242048c3bb4cbb84fe0aca196c32d01322a32656c28903b5328614581da993f0a741bd8bba991b0f8c3ad827591b620e2134c27504d132260ba816f05a109a613483e298f30b14278887698d700e44fe4c5f810a0bda62ec53910cd))))) (q (q (q (ReplayFast.packedGroup 6 0x265a799c96d130224944e389091e373c6c6ba4f1980623c62787c3a5006600bc5c68ec58ac60fcc2894ab38846117a273c4a109cd06b60d6826288eb19cc55943ed837605b21d2c7510e920e9409d88d4874b3c3c1d2856302860f5c1ed8235065e169c79583ad0856197c22480350046172c2e184d507da3af479887770ce623b447581ab1132236c23a8f2506c60b8c7194ebd93ae27843048ec487db0cbc1d6865f0f0e19ec337872b03560fb41718ebc87e7011c1f94f2d858213ac4414f0f9e5a3c3a798cb1b0eee23b4475889911b632e45fd8ee49e5f2c6c7628ecb025e3b3265cc9d713c232e44f14f2597f61d6a787c65f08561d247928289051a197458d802f074a0eb446a85630b4e367c78789929e5b1d24144828d04fe00bc0198f2b074a08d41d6867b0e56112446a87870f0a1ce40118f270ac60f4c18381ab0b4e175417180990eee28f4476896512c225d44b5893111f6218466148d5888a112400488d49e5712842244f299ac617f2793c02100460e9a792c423088908d63a882349e473c844eb89e113c61ddc34b8ec29e432fec3bb88ed11d6226446d86210eb63b8e4c0837b127d08d611a8f19006a0a145438ee30c5e05fa78fc94b1292256c48a836b053a1b5c34c8bba9e33050c09d85630e9a2e32771c74d1dc53c0614e89809dc73c6411a8b8d005e002c003842b0886008407485631e0206042d383ad0cbe3b8a78ecd5d1e3731d46174f19846a2e34017800b000e0eb4215865f0886008478080e90302158c3a485a70cde3c5c786cbfb1e1a275a78bcd9f1e2b18a44c94f138042110a788c22d02fd3c3e3108bfb1e1b278434b89e29e1724944e889d312ae3574784cb1f18b53c1e3bb87751d961b7c7664f058f161caa6cfcd9f11293c067808f03828604ec2b14f01806a2a1c142817e9dfb28f44b6896f025e25ca1f9c10701d108d6018875100660f6c1eb823507e618bc21f8eed1df93bfe33c8ef09dfb00c401983db07ae2c3633c8c951de12126424852e87e700c43a8803307b60f5c00580070856197c22180210936128407485630e9a1d242d384d5161a0fcc77dced713350fce1f987870e7d3af651e89311c3a3b8a551c2bb154511d65fd8de5122e32944b6423580163af4317823508ea108277cc0c90196043403d4ef78c1e191277ac9c912de260c4a08d6512153bce4d484eb136d3b9e4d3860f13490fbe7308922846b3af43178751006600c400583db07ae108419780231dce170c3a6823502fe0c043a48679002a0fbc1718ef1947a258a777c9a716d62692776c3971dd70c8c1714ee992ce13ac4b24ee78062002c003856301d2008422043ef87520fbc0658e029dcb18843ac8ebf9d7e268a771cee31636226431289929dc723b43bb4ee19132264c76fcb1b1dbb189437e8943031e24a21f9c3f707e61caa76dc9d30dca274276cc1bb16d539ee19d8e7a9daf2c6c5fd89991a7e3b564768ed3913218844c94ed186760b8a767cecd025e3b0676089b09d9b27242d789b29d9726dc2d789cc9d93276c5b589de9d8f021447f4ec593c626e44f089d7139e1a5c3108a971bf92c6e58d89d30c1e2742761ca970c413b062d789c69d7f15dc4e34ebd8016111275dcebb1d7a240429d89a09d7b14dc29c89069d7726bc4ce853d12052df64d7899d136e26d42bb8b7c848b09143f14eb99c8e17f275bc5910a253ad64ee856f137d0ea6010802307513ace0668bef00293ac625084a70c0933fe3078cfe9d5f1a643444ead80ba24ba29ac09d0a693aae0cc8a1c85d7279c0398513094e2e841d081a105d5214e336865681a7034c4294ea98d32327a2a1ccd30d2e150a753c7190c693a962b3868084d7054c1bd89f304d53a8e28a8a8f00ed3a862f885109d3f116c0064e9d86f60f9274dc3cf07a200d274cc3cd07963362670c3cd19c13a5e37b80348fdf1fbc3d94e958da21ca26c1cd8311c93a4e1928bb49d230a745dd4619864a18623d5c1d719b214d2008c7ab00213a3e1b58a4f1072236c5214e8d864a2e2a745ce8b022a394c03c4e8b9d0e01e4744c025087e1442743c021021a3a0a742c3a70042043c08b8e8389d217f26bbcb9900f2007c0d54d4984ae0ac2511c4c508bd1fce72985128c83067c1734247834e35dc31c416f82de09bc11f82468c33073c1834397872e288a136c5130a22044c30c424783821fcc0ca40ff876a190430880fe81f70dec41d88df11da2db41f289f116ca091c13680fb1a9132261f18a8105a131ae19887408967181425985fa8487071c00640ff86f60c3c15c877511da23ac4798813103e236c3d382f105e62d944f8824305a6322407f849718d53a0612982349cff075c1814b6b8dca2dac5804e7d853a21ca73dc19705c5299e464860714cd318632b8c610cb10d3647688eb11561f9c1a6868a845f08bc01a47218e4217fa73cc6e513650e2e1c58389004939de2358a009ceb0f1c1814e738b6a263a738c315058606cc43e4e6f849a20ba736c5f10b3939ae2c8858d004939a6087871e9b3718246cd4e67863a07ba586c4d109aa2c320c5c7930f620af40c54e65834a178431b84a91aed398e1da89869cc325540dd89c8894717fc30184a309d1397e130825f05d5397613a8da69cb715dc5bf4e0d860e1964706865695332a643874e598a62395e02280a29cab) (ReplayFast.packedGroup 6 0x3e860d082e29f3f255c097895c8487080c56e804504853e7609789869f372a5c5ae4f4384060c9418181ff038e00340228f429f33133c5c64c19801a30647948e2b8b8a38aa7cbc961076a25227cac1f906a53e4e2998f91808a00327c7c97b160a25fa710c02500d701ac00643f387e60ba25c7cb8f1c413e364da89cb1eee2a2a7c5c3bb129d3e262e585cd148e3e1e01a8d5500193e0e4ba83bb12bd2d767c083bb1f05233606688cd16ba03227c2c97513ba27844af86e513e93e0e7c1896c9f033e044ab4f83980e25c27c0c95b183e300a76fc96d12e23b7c30486249eff158c2fe81311d893df64b683b113011d5e58d8621183e3dcc37e8757176225c27bdc975076226227bcc6e516bd3dde4b883b113093dd60c7894695a3161c5684f7385561d745bf8b949ee325d44e78989128e35944884f6f9c2a24f201fc751007d3db67b686df0db227627b6c9db0dca277a7b5c5c309ad336e66d852e9ed319d42214f67850a09fc1314e79827e00d26e9c95b0d322572467c6d7193d00fe3a6803e81772c144b3403f8176157c01f458b8b160092074c9ab09d626e201fc03f0c5e02ec253842b01d2002421e87491ba619ac33c83a50aca0eb411c88cf07a60ca41938df505ce0d8c64d804d1adb35b43ae899a9adb237c46c8861148a35b428584eb0eea39e44da4d6d9ada269a7b2cb4f1ebf25145aa8942864f0ba4171832700f1233e467839700f20cd41714d6d9aba269211cc115022e0ba2074c03f0c5e02ec2538d6d0b0e143c2c78dd301d20f4c4678efe81d318bc77f80e904713d0e19282e69e73259c04288fa9ba719d401f4d6d95b202ea1fac3f507ee180a656c2c11105139e19382e6807f1d3401f43f986e20dac49943eb80960032155c96d0ffe260201fc0bb0abe00fa11cc3d3035b1e34541403f807e02ec25388a91eca163c735850f0b0e1594215865f0886002c15583eb035a2c6c4cd89991b32264a0d6c2390ce606b46b68474835b28ec7a183f907e206b21f5c3d707a61e34018873f0e020bec198865d0cf90aae11c865f0cf619bc65684e705561e1c39f8a7f07d606b2273c3ad07ae0f4c09f8a3105fb28f44b8896d12ea1a747af403f8176129c4548f650b2214bc2c78e6b0a1e161c2b283ad0856197c019802f051a0a2413f84e71ece0024005865d05fa00fc7868f5f133500fe3c3803e85fb0f4c0b482fd0cfa1e3479c42fd8cf61cac00a873905fa374a7b3c0bb094e110a7b2c0bb094e11227b1c78314753d863c18c469ebf2c6c3ac88df11b2226452286211db61dd205dc74d01753d766be82e881771d4405d4f5b963e3572074c32303ce0b8a05dc0e9017618bc33a8679074a0cdc17183f114fd3a0e77984eb1d053d663bb88ed11d62c7446d8f491eaa3d5e4f0895f13ba316c4964f558eba15dc4d38bd313513cb67aa8f2d12713d565c7801b12e23ba44a4896f122e220c4b94f2d928a24c44978943126e244c79689409b0b25bc6c289169ea725d400d89469ea3126c21284409e4314c4790852e9e9f25bc36f89729c2f385c2b14f4d9dda0c8c24d82e707e6158a2edc9510bb6247a7a4c9cd1392272c4aa83ed12453d161cb82e881d31d2407485a707a602ec31783ad0cea19e47a28f489e972c1c4cb4f498eee23cc3d3899912ee258c49a8c7112353d1e4b3801b12713d1619482e306c6266c79fc7771e3323ac46d875b1e2f2664787c699132d3a0e34c89b4986b329c488423580d2012a074c23507ae00cc5c6856307e6144c074478b963e2c1a11ac031171a3c0a074c3d3017618bc11a83d700660a245c6856301d200240248307084228c477f8739094217ea084c2bb06ca0d52074c3d700662e342b183f30c5e00346b180e90876042417486751d063bfa17ec0c505fa03321edca3d12e90e9649a801b12c50e764c28d5d130502ee3a88749074a3c6411a8c35073a1e2c1ed8d6d00660a2478780bb0b822acc3c4865d0e7e0cfc33e40bb9e321e2c1ed80330baa144c2d3827f05123c341d6842b0cbe3c5c33e8a9f067e14cc39f8e5701760fc43d1820b126a06043bb88ed11d6226446d862912da37944eb4f178b4e3c3432f86731e823cfc78b4f4194c2144c72b806d1d3e14ca3c5cc950f16169c215832f14760fc47a0865f1df53d0678683ad0cbe19cc3bb88ed11323c540c082e31e7f28f476fce1d12611e2e78c87fd1d890e7661a83a51e320eb4215865f1e821e2c79f83db00660a34144827f1e1e1cac2d385c10bea3d1433d8513009a311c42f873f061a3d1c77088ed0efa3b6c76f889d103238fc5c7839d05a60dc470e4e3f9c7e25027a3c9e112be251c4dc89dd12221b943508b210ef93d16559865c9e870c8c4654f41986a3c6479f83db00660a3413f84e70f0e1caa79fcc351e7b1e1c51d4f3b8a6214bc01a8f21813e115c0064c35874a3c641d6842b0cbe0f5c1e98033051a0a2478785a7186a3c842e08ab30cba2c6c79185131462298403680a49e431e34790867d1e730cc439f4f218f1a169c215865f1506315c3398f2113ae27844c4892d0aa6278a790cf331e4228f43048970986b3c641eb8f0f0b4e00cc1e983ad0856197c79a867b0cde1e145418f3712ea275c4c48947186a24b279bc7771dc223b279ac5a70856197c2ea867b0cde2a7c29980991336367e7998d9f0dfa)) (q (ReplayFast.packedGroup 6 0x3b3c76b4f438f1a19f432f85130e7e0d0c6a98fc51e453b563fe84430042129c215867d0cbe144c530874d1e863d3458d8f0d133626644c68f6b1daa18027b5cecd0b5e04bc4e34c198f1a1cfa568cfd711da23cc44c8b1d0f4e36147ea86fd1fe5100e2228065007e10ac32f8ad1080619bc33987fd08860084250874d1efe3dac78685a70b861714559803518323f2464a8f059e0a18027e4c66f0e9a3c34339865f1cf63014782cfc711da226476f8c031e03006c49f4e7b96fa39fa60cc7f70e9a3dfc2e185c5006a169c7868fc900da217c60c800d0daa306c0c08c0511da23bc44c88bf0c523c044ea4403888a1fdc0328ad10856197c73d867b1ed21e1401084a10bf618142d3874d0e7e0c3406084b3066e32542018f050daa266c77088ed0efa2d7444a889d145220646c283bb17ed39ee22287f700ca2b44215865f0ffa110c33e84a11efe169c73d8f230f123fe619f873e9e471d3458d8f231efa3dec7e08ff7825e266273dc06d10be00347938e7a9feb2cd4475444580ca11127f9c95707763c2a7e4c0230652114c42f8dc71e4e0b8a032c74900c93d164b18f6d175e23b447987a70842276c4938983102e2562210cff31331019633c866b0cea18bc032843f0842143c7a28fc89fdf2d245aa4fd1803625144a0891311ee24bc0dd86df06320eec59189f49f93161c77f4f458cbe3d142c385650f1a2a0c39f830d0e9a118c2af852f0a62112c03e8f6d161a245c4b78961129206ec1da8ba6961b3db45d788ed103e1f4e5e8894c88c7266c7b680bb11d6236c7ef442180ca1084231874d161a1f4a777cd531dde158a7b5c5c11efd1f4e289804d0cf219ac33a865f1dfe1e242348d531d72169c4b18f6d1fae1f4c1b889349d73158c2fd84c31719355600d89348fa72e3c3b988ed102624d400d82d3122e0c444a44463884219e433586750cbe1d342318fd71d52006c1fc89450d0f25044898933187e24ba231c6750cd619e403284210c5e10fc3a683a3007e197c2898d551aa6118c3e9878d0e7e0c3475c85630b4e3dac4ba89e3125a26244a38d3f18ea1a1a7b5ca3d1d53245c4b78973126225844b886df1d513ae66dd85610a5d1f4e53e80a11f91118e33a866b0b3e3bfc23187d29aab01c403383331fa200940068d5502fa3fba3e9c513087e19d46a987d31e52158c7b585c51c8e181439c8305008a3e1a3e9cb8d0ac200c42618eb88843019421f862f0842133619b839705c51086032866b0cea18bc01f8421099a1d34335851314c201d43e98f4d9c2e3bbe2e685cb1cae118429947d38cea10fc7948a610cd619e432f8eef0fa53ca62748031098e3b12777c43f0a2601d4012806d14c219ac33a86790c5e197c79484b30b4e1ce44cd896305c62eb41b182531eda0034477817f117e06c47648dc316d61a644938b191305370e4c2895b13b230fc49444cd807e18bc33a866b00ca108433c865f1b761d345c68031099a130c297851314c201d40b285fd0fa71e3439f830d1eda02ec476881f163a3edc6c2894d18220b0450588fe884329a419482e700e601b43a68a830f1a10847d68fc9014910863a685611b762e3429787d280cb18bc01f84210e9a019433c867507492df639c83330965019625080211ea22b6433c866b0cea18bc30d865f00ca0cdc17182e716fa0d8c42f8dc31dde385e70b85309b87217c1b180151b8601e402385631ddf169c7ac8963172f0eec4a64b7d866e3f4c6fa8453172e3d345be81b10b4e3bbc275898c80cb008432f8f271fd20ba41718065008e0c3439c83290966158c2d38fd7180a23b44798b1d0f4e3d246c2894d1faa23fc57f8c9d18b624626e1c337157610045c28fad01952df62158a6908a62e5c03e81b11e9a217c2d3899b18f626647778b7d1b8634fa464c9d1124e260c46489409fe72c744a68ff1932e0fb448d4fef856a098a63dcc7b13193fb67d789a49fd73ecc4dc4faf9f5e27727f4c2e905c60cf403c4e279c4e1ffa7f3c7ff156a2d7a7f2c6df16bd2e4e0dd8b929fc71d741fc893116ca25827f0c3f91f7224c27efc75d0eb22e5434c89730ffe261a7eecc7516bd3f6e6ba8ccf0ee53f665af89329faf3d5c58f8f849ef327244b58f7912fd3f564b889e1139626144948c2f12193f4e6458df49fa30c0c05e830a998f331c4b14fcf93c226d44e581f1134d3f363bb8f770dca3f027e5c4d108c13f262e08ec5171a132c2974c0f8d321c42300cc0f0c0225c22ffce470bfd1c3e4b88b0112dd123e4b9801b1289091634c8bd316aa1b64388870f0202123c1224fc792e2006c4a14fc58b4e158a024c0490019391672289449f8725d44b5857712c93f064b783b113053eb60a08fac9f7f0ed44b04fad8272158a098c5c50262158a7c7cfad0ee51806589897281773e3c5af80bb12d504c609886009f7b0a8c1314ccf999e261a463c29d118d0d664d98867121509c64da88671219088e1ac835504e2088a7ddc9671f662d3a7dcc37b12c13ede4b3895112f60ebc2ed4fb5939605b44e44a25822628927d9c9af0aee26723f7c7ef03253ec67d8894e9e0318a4388870b9e0224920dfc1bf010e1c2a7d8c3af12f13ebe2bb89c89f5b3eac36f895d180225ca7d5c96f180225620e2c1c502fd3ea64dc89ab128e29ac4884fa792e62d3c4a24fa581ce00327d1c6a51bc9) (ReplayFast.packedGroup 6 0x197c711885f06690a9605c8327001218bc21d803309d219e400a85c10b4e197c335802f1f1223b44798b1d0f4e266c152897708421114194845305c606c41b1870f07623cfa222c65f1b0a30441b587570e7217dc22247578c0a2aec0a28bfd07c910864cd893500363aa2152c4cd048b19e41d240b9864e00bc01985a70846002c004842b0cbe10f412285d50a2614cc2108673054a1e3405c836319710a9639f882d0662028a05cc02f067e2bdc15280b901451086017865f0cfa10840eb8e7f0cba114c19786d5180e331c3bc44219e820cd67868f04848b0c9c019843909d210f427e802f0b4e0024215865f0a8a176428983350e721e2421086731f12266c79188ed11d623bc44c88db117e0912210c5d91e1a13f42d385450cfa108403a8ca511da23ac477889911b622fc3ab89e1125a3dec4c489d717ce278a3abc65f048b3c945ca8dcb048a2752210c65f0b82169c7e48c0700e22ffc1828600866b1d5c30243278b4e10ac32f8e2b1bb60cd476f8e7b064e19cc7b68f89133232e44b189971e6223ac1a488ab1436264a193c65f1cf6002c004842108563af4786844918f60e940108023065206ac1938f1506c61d6c46f889910c23f3c5898c0313a93b7e2e585cd006939ee00586790cd6076c21084531dfd0cd671585a70846109400580090856197c21e83351cf63b7c3398efa9dbf1e346ed867d08ea315c5ff8a691dad39ee19a865f1cf63b763398ece9cf70cd46ed867d08ea0cbc1828f3314c20e926edc4d50e01367e2bb89909a8b0cc45c54cdb92aa15dc4a744218846002c23a842b0cbe3e2447688eb11322c7446d8f5708423c3458d8ee48843197c2108c6c994b3e2473d9002980f3c3447688eb1132236c5ae89d7180e27525aecb5d1806250a603c9d3127e3c2c4c04b7d9e1e1c425aecc03194a24a2568c38b1f7a0092158c749056117d61cb83371a8a06ac17143358b9a336a158c2430e9a1d4419a867b0cde19d42d3800b001210ac32f85f50562112401080231e4e06ac7f48ad0952f3f3451e88ed11323b7a158c03f0486002c212874d066a1d442fa866f0cf619d42d3842b0cbe0ac45688a6108a629a40ed8fad00663cd47bd8d9f1f9a3ddc54b8c0695a3266c77088ed1f990ac658d82b1180a3f5c4768ad11132298476e45f58cde19ec3c385f48e4729fc77845f58b4e197c39f8a3b066e1d3451e897112de245c76c8948866b1d24121874d007e1d4433785c10f0a171433d86750b4e0024215865f0e4617d43ab844900421cfc19a900902ca2df444a833d1fae2d7479b433590be28ec19a47578012144c39f810d1bb603040b247238f0a19d42d387231e56181219acfd7171e0cd2391c7850bb210ac2a284fd0a2618143918f7d0cde3f3447688eb11b620a432f866f0cea2c744c98899163619ec310862504963d345418f570eae3dcc357805e9e9b264c7708f4c9efb28946ed4d13931a28a629c88fe866b2c6c4c98edd112a28a43e18997131613ac48f89b318b62542174c39707e60ba417180df066a01e25f6c9e1130a272c4868943172a3ddc5f643f39a260fca603cf7d180e3dea390c7210bf940265228fcc95e3253c57889009f9b3f343b95007926e063c48e500584fa098a801c7771ffe2c4c7314fbd844a3ef2800c981155a255a7ffc985155a256a121c751048532e658d8f6d0ee623b4475889911b63c9465c4ffd92b626d437f890c9ff71a744cb43ef87de2daa395c2af0e553f1649386e512513e267b687729f03256c1da8984978f2c4c36c8bc69eeb134426a865c9ed708a40bf4f4d9eea24b2731ce6312b93c464c183b512b13c2e1bd8bd29b43277c4c28da112513b2e4ab8981076a3c2a712c9910aee269a5ccc9a5123a25e44d38e25129d11165c28b9888073c4401a42438e92090a158cf7d1e15090e032803f0856197c2228403048619bc33987fd0886008401184a71d96144c3a68f0d1e863d347c0834100ce0ac47b58e1685633c3451e8f05056225d27c0cf0d1aa6158c7b5c5a71e093d361978305060607547c84f438e9a3b5e51e8fc7091e25b448b893112c21b642a14ecb8ffa110c01084a7004619bc339842b0cbe144c530806d0e9a3c347658e170b9a172c00685a7006a074c2298ed7066e18044cd8f1591da23ac44c88db1e2a06041718eef86c61d6a76bc74d1e1a3b5c7774ecb8a261d34786806d14c2371c19b8f3314d2266c1588dc98c0223b4475889911b63c946e48f148563169c76585631d8a358c067802f0562101c1b1875b11be236444c8a45104e3e045ae877517621b644b84f339f5a02926e3cf0d0f1a2a0c6e38eef93ae278c49689891f062f9c4f04dc79dae3b2c6e389c7124625fc2a989ca9daf3c343008f3311da23cc44c87a718063f526e3cecb0b5e26c448f897b0aa626d2121c403088a019401f82430cf6371c7784db99fae28f4770896b12c225246dc89668ba300cc2e84dc79ed219ec5bc84a7004600843fe842b1e4e1e8c289806d1b8e385c2e685cb08c214cc05183291f11371e3a687a30cbe371c5418ed49b8f1d343d1865f0e720b8c6e384531dab2b4405d8f8d180a1b94766424388061114032803f08561ff42218021094e3b541d48f430cfa0cfc32f85130e9a090c7678eef1c2e17342e5803508c20a9429980b98172101a767c99b1332))) (q (q (ReplayFast.packedGroup 6 0x2ccc799c85f12693cc67c589649e5f2c6c6c7c91b132e262c4b1894d09d6363c62d4f2b8dca26d2791c6e5132d3c5637289a683cf079c7d04f0586320bd277dc96f12e625c436b8973122e2c644b04ef792f224cc59488fc9dcb276c4c3895d172624aa770c9d9130a256c5c989289b8726d4505890c945b26cc36b89b684cf0ebc505411d87c60f94133811d145912b624984ac972b2e546e14edf9f7624e276ecb5513b1302e3078c0a9daf04d409f80ca9dab0aac70cc7590eba3864352836b130d0aa615484069da7259423a8c2b129d2bc64d2847515e12206160837111013b3e16088769c4b38944f04e5b9ee63f0c75f8e250d3a369c4bc8e5b12fd3b261fc875a98f3266c2d28c789d7b26e47f5897b0ffe259a748cc79133539ee4d789b912ce293c4bd4e5f81260032711c97f0ffe25aa584cb091ab9373e2758c639866318a6e5cb1f1069372612e82590415371e03887f69b73397c7354db3825e27322c2c01d10fe16126d2c9e313123f944ba4d9f821a043c1724d8591f623f43ff89109adb26a409789aa9ac726dc09789b890cb0ae4303818f0622316c43288a098470aec3e146f3854e1bcc6114b7385822dca206c4eb129d0f261c583c90819219644b881110ca21da03cc00700f135164ca8bc1132d33064b582bb12791e2e4c685af132109264cb86e50ee609243c5447989ca11e265cc38d1f410dce35883730eb532964b787ff130531e64b18c518ffe25da270c85909c122360dd888c8dfb1a743038c5b1142225c46d8c790dfa111c5bf84310b020612618c3b7112513864f684e1029617aa4f5cc3113d6301a54eca9d18a21dda23cc6b700ca11e2603c6b106fa1d6a2c4c5b10b6627b43d8857d06fe1d720dcc1b90dda373a256c4970c4111e635b84790b1212b214bc2971b49285e1c18db2912736d4660444788661abc31042498ee623ac45588db11da22640818d9b0dfa2be450b84930492040425c844711252a8644b88db1b951bae3758aa09807063c6cd4b498dca237c46c8b1d148a10b477b434d91d60d341d14af799c20c12123c023048d2ade7ec8930952f25cc4fa895c94a722bc47748d58b0215fc3d7434991b622ac1a48bd28ee30dac748475781220032233c62d08cd1c8e30886428e430dc415d83528d230534500434986e60dd41a4869118a100fe315803e8e1f0dc457144b58eee1dcc73186df1e210f0e30786d716aa38d470f88df11c2236427784f1163a22fc5228b01096a1dd41e18a0c8beb25dc4f889348b4b266c2c5cd9f1315112615c8934888b06ec62d82b9141e21f221dcab70ee90e8e46d8bd285d316242c54243834e3d72098c0fb13c102e612e83aa80cb197c21580b9094e0ba401f866b0cde19cc22288a90886143c2c785870a5e002c3a88065074a0cdc46540658ea21d341d2878d1576371a01fc2430172129c22487490cf202e4253824308761d4403284230016002431782e9007e10ac297874d074616940988c950bea0e5c7f445f58cf23cb21d1c239048904c632f85650bea00942d281311fd20d8c229832903620b9c0268d6d1eda3dec7e08f771fbe2d2477b413187463cb4098830b06061ce419980a5006204cc25141318262076a2facfd71fbe3db446f88d9163a29144bb8b5f1b09157e48f89b3136a25440dd8ef6899b236c5aa899688eb24740dd894e85fb250c5b2898485633bdc4cb42438172161c2c782e9094e10ac32f82b1048622a4297874d1d9d090e21e8242856302e42c3858f0a1e0ba425385650856197c33a867b1ed222a4005852f0e9a1d4415882fd11960cf41948ed485fb11d454b877105f911d61ed8fe3156a02ea222c66b089110ee33a8448884b24ac4ed895d03763b221f9cb6512ed0cd649589e313aa25cc4a2890f031e0c7c0fb4327881a1ce420342e98abe02e2152c81f0407258c48d8995129a2e4c4bb41ab850e0a0c32e41318506401206fc5dd11bd02e601f82430012002c21284230e9a1d2405c85630ea204c40d582a501be10ac32f88d5006200bc7d6870114a60ba43398203099a3cbc76042e98cfa0e94534847481bf1094004865f0c5e19ac33c843b048a0fcc17480df1f5a3fa453483631e890a963a885631ac617f429784a109d23cac01880330c5e19ac33c83f303b63cb4185830306663cca0d5c131084a002c3a880091ac6108c215865f087a14bc21c81ab1dba19f47628031005e3eb43808475060a29a41978f4283573ca42fe4131884a002c3a885630012108c215865f0cea19ec33782a511aa1124795802f01be3eb401181db14a606ac1858131064e3c9c7f48db8864f19ec158c7870e4504c63c28130854b19bc33d8675084a002c3a885630012358c211842b0cbe14bc21c8721054a3b140178fad03b60c2c76a8a611b710a9633d86750f0e311c2fa8d530a2502e63a882b10b4e090c3a6800b001200fc1938033005e02e415285d5088a10ac32f8449066a19cc6a284cd93363cc47cd8f88866b008c010865f0cfa06ac19a8f271fd23b5a19ac99b1e1a388c19a83371b91111632f862f0cd619e421d8245099a11141948fd2888b3f5c30088ed163a36146088f5908430dac4bb42a581720c9c2d3800b00120a947958f0d0856197c22484210ce611144768f88888b2c6c7694421804619f40d5802108423c9c7f48fc88843) (ReplayFast.packedGroup 6 0x1a542f643818692079c7c38f2d1b623fa47a188fb12de25944b0893112e60c741bd8a6b11be23b407d8b65070234141db857f112529ae02e853910c2204c5358c7d05b13d0e4bb81e71e5a3e1c3a68d2518d6006a796c74d171e3cb44b78ee912c224c44a48971076a0c3c7e44f2d971e3e1c796898312f225ec4a58ccf130a13ac7eb89f49e5b3e1c7968ff71e8626dc7958f6913693d0e0f38f351e8534964a28d251ed2250a7fbc9d913b63db47b44fd9934a26a44d38f151ed31a642f14f439ed23d0c7ec4f879f0e21927a1c9411e86242a7f4c99d12ce25ec49c8f4312053da67b48fe5129e252449788f91e870ec47a14fe59eba0c5c47b4f69971e3da44b28931129236ac47d4f6987f23f647f2892f1ed223e27f2c3af09d63f94133881d1022347c0f689429fcb23dc4868fc99f9203ea7ecc937129e3ec448080851e8921964cd899512c60d243a6898b132215dc432897b1e563f9a432c1e709d615dc63d8ac510c93f5e68f88ea946728cc4d04ee1903e1f9c3078ee09fa7067c50e4fcf86861cf27e4c60f0fcd33066608fbd87f225fc7b4893c9f5b359c63a8a8a9f373ec44a7897912020c5c4d0899d12f2253c4808a4f1037206c13343498692266a7a2c2c1061e3d123a2c7890e890d264c9834913293e36194873c86930d247fb4f4386d60aec7a1426785820c5c1334f8b825e3bca1a4c3491f0f1e140f3873a9eff180c2fd81111efb04cc0b24f6987623d0a7aec30f062623f27acc7850e79017e67d805f06a92d664b789a51392260c4a08b59121536ce160894b149e23e2440c9cf138e36cc4e44349932a22041a44d6d9ada268a790c30d13ba3fb47e08ca51e42236c64d833d171e338c4ac4f57994e0d0c4884ed39da625927a6c7e701f53d1607d8afb903e2bea7a1c31d00ba17962f280fa910322044c84ecd9fda3b32784c4eb1aea3ae661988ea946716947844881932a28cc3a6899b110225dc4b185771e463f9a10bc2170f7d28ce75c8a33067e3bc2519c1e714653cd61a187409e532f4448a4b5985762d6277dc939128e3bec4994f099e12259261ac9891ef630d2790c96f13ba27244c18fc11216329413a8a4e9da726ac7d8891d120225e4769881b185d3c264d5899d12f23bee2d78e269d9b25bc4ee8ecd1c4e260a75cc1e714692b2e565899283cf1d240f34e8b936224e44bd891f0a8626d2742c93f12262ecc4994dcf813e36026d6c3650f41363e4c88963126a331c47f8ca712ed33164b1898d0f16373a59ccf291efd079e0f38994961b0eb46d6442d8abe283c2ed424586220c7c47c41e7885a079c1228f44952f0aec4b1458d8dbe278a2c5c6df13a9118e3c48408869b25d44d589cf122226244a38f7b194d0d267a0899a83cf0d240f3803f0a22197c1a681e70cf210b41a4803f07861d347eb85651cd6069c1238639061a0cdc34a84631eda14c42978a9700fa112c2c58b0d1672227c77d41e79e860cec1a4842d0e9a1b3c03283c30a221cfc2c68e6b03ce1e321a6c34906520d3401f82471cd614421a6c42d06992e56036800c9693076c229434d8e9a197c1a6899a8787161c288434d9e6a264a1a4c99b06921d347a28679085a197c1a68f6d0786217c297844b152e162c34c8b39114a2c7447788bd175e3bea2c5cb9512e10f0e7b68a971316258c4cb858b129a1a6416083c2952f277c495895d1e122a5a1a6c3491e8a19e4216832919363ae470181a71b02027c1a68c9b0652217c7908e851d160b921a6c42d0e9a0ca432f8999132e162c5a48b548693266c3a68f450cf210b432f8349131a265c3078d8e86933db44cc898b12c626344cb84eb0c1e1a641a687751a0a0eb41a48453114233127a5cf6d1332265c34c8991131626345828ab51ba905b65188a6903620eb47ad816c80df0cf4037815f1d653ae61948eb89e8b266c4c9842d1fed2a6654c87589e8710b433e4f419fee264a79ac329025e3cd44ef442d8e9a10b2466c073067a233268acb2105ed21be4378890906725dc2c5878b1c4d1c763828991131626343c5894d1a2a30020dbc1b7123d1bf66708f86885b26544cd842d0e3a01943c287870cea197c37e85110aca20cc7b98f3f91b22914432cf8d0dca02ea419c52f08963dcc46f8b1d1e9510b64ca899b0cbe19d4432842d13261514419878b04913cd655088a111d62c046ae81b1075a114a419c52f0896265c34e86e5160e20cc450842b11b614442b28758885b2654432842d0dfa266a75ccc9b1be91bf633a8e5b11b229144cb8cc71ab910b64cd86751326197c33a867b10ca10b41ee891b132e26444b1869d1baa1bf451e88df129a321444c8c471bea06046cd442d92ca269c4d1891d1e2a28f419b8aa1114223ac62d8b01085a253a081c9971326162c791878b020521964ca867510ca266c4cb897712c63ae44c94881935625e44b289a713463c544404eb99e46220634e85e290cb265451d8f350cea3ae433d865f131a217c297873f171e112c1868f3f110227844d5892d12be21944a34881971e3cfc440891b132e253443289349e7f2c6c4ab896d124a3b6c1dd8b82910325944d3894f1346247449b869d11013cde00480a29e6b3cd475cc58708d2144c42f85111aa63ae279ac67b0cea26544cd8b1b1236265c4c58963132613ac79a82bb1e653cd634e87c3112a)) (q (ReplayFast.packedGroup 6 0xe4c4db86df0ee623ac46d8edf0e9226e21c9c96313161d241ce415b92c60b2c0ad8392873b2aac4cd415b86821e1c51e82ad0cf62f942ea814302b50e4e16587490f0e169c75d88930dfe0e4c4d789b91fd63eec59e8a3d11b21364156867b148a2cc4396439383d63aec15d85a709d60e7448389cf138e017461983710e6e1f0c434881910ba32dc16b850915ce01fc2c08392873b0e744cd46ff8dfe26e44a88fbb156a300237fca11120e273c4aa83710dfd284615d839d12223e0c4af831314210e76275839c91271e1c4ce88931b1228f2519c963002228cc4c585a7131a13ac75c8fda95fb0c7447c4afb861e2cdc169818918a928ce4b18011131628cc2d382cb147a2bf457d89891e1226e257ec749186a273a57dc77f15db19ec7e74a3392c61d345194ab78eaa3fac713897a94671d5479f8ebd15561d545194aab89d60e744c8415b82b6103a53bc6df18c51ed627687b48dd7198c3754a6b8a6e2ea20c2c663030927fe60a8d7090cb1a5c5f347bd800e373a1f6c66507d907c629b81f085d70ce4175426d877a09b213dc38f04f5130626087bc84d70c7413547d9876a3d12228c45115551bf619186fc888b0c6c22247d7822a3a1a2bac5370ae91bce2fb86f28373198c0dc470f89fa3a0a2f6c2bb1be109b6130826c8b7713b4752458f83ae3362249c3dd1fc9123e2c7851087b7143c6a743bd84c235aa1cec2bb0aee1f5c5a742238076088a0fccca711fd04261d88b5f03f204221acc35912b10d265f1872e80231d2400840b397862672008c1e7002202cc2978a5d08961cec3a085310f0a0c3403e834906520cec3a68f6d073a2ebc476881f17a23ca44af895d12b2199478f439d92de25844b98949122e0ed40dd8665174d0d260f380b30e821cec3c28a5d06920cc43a68f53091e0e744b789170cca3aa21cec01b1a4a24ca1a4c011016614c403e81e70e761e143a08a5d0e9a2e3c186839d06863d4c2478fc706921a644b089310b7e25221cec39d12ea27744c489471ef624444af8dad1b490e765c7834912c224c44b9894912e21a642df43499eda0e745d78d250bc623b457d8dd2816717b4059833f066e3bc2059c5ed01660ca41a481e70e9a0ef44ba89891f0a2c842dd43bd83ce0d2400885ed0e9a14c403e80b306760cf4194830d077a17b47908010877b0f6c1de896112e2252448b83b5037634546ae43bd873a0ef44e5849316423de21dec57704ea0ef21cecc1112960e745908bd084eb1ffc13a8afe87b73b4c4d040b38bda1d3405989751356273c4c4894707b63dec7ab40b38bda0044790853100fa15143878c9b066238cc007896512d61f64059470f8e1e0d0c7198a3d1f8625845bb89488e1f2e3c38780b30fb225ac7de89068fb315dc29e83bd11f51c3e4b28979126e253c7988f448bdb079c3a045db9332199448d45bb93ba17b42c2c95f172624b2249c9c90bda25545c98922877b23f448686e51fcd02ce5ac80b312d6330448340b38aee3f8c46f88e111b2238c4728861115e291444587a719ae3f345f685b30c1e1b9455b80b312c2330c47d40b3948a1dd461183bd09de27b44278ce9043e2bb2008c1e70166004419b874087031994491436f89ee2bf21b6c19f1af1020651b8ac0802324d405981e70692004451f878903d626544c5874d010102d615d84eb169e2b1446f8f071a0a21843f38c671a021844309879281033db44cb860f19890046059834903ce15145c783810bb21d140088975135626e44a3895f122214e418980851f062f44387881d06da0dbc5258ae71f52124c2c2401183ce1d143c48b8f0e9a00444ce896712a224e448183bb06e2017418982d3101e27e45f885da8023079c3a28b8f0b7625bc4b28ee9126225244b888fb1a3e14e402e8313010a1f6440e8869016a02040f98ddd031a1eec0dd80108b77079c3a28b8f0b7621944a0895912160dc41dd870e90cb079c3a285bb171e24d427581e70e8a1e241b8886511f2256c30787371032005c5f8891490cb0dc40f38745077623fc387c05d062627fa350c6e51a3e23ac3ba45bb971e269449b894f1e62269c78a890106e21a84189881d103e20444148d1f11da07bc515872109ea1df40b8821d0b7616f44f7438193360d2430d83810e9a2e3c387886512dd1c3e535870f136529ae53b89a51fda29ac4e44a7794ee268449b89a9134e3c545828371156a2f4a53bc4eb1eda29dc47588db1a3e38947b24a77960a27d44aa442d936626dc48f866508590e065c783490c361d341c0896f134a3fb44e489b314d725044ac85af0faa2b02449c9a1126e253c798890115822c843504381971e0e04432c96b12ce3ba44b885af18c91c3e7f5895112723cac3874381869202cc51e878717e102ce4cd81e707022a6c1a488650702224c059896f12ca259c77489490e9a25841da89730dbe1dd447588db1b6a22ac4768b1d1fbe25c42bf869917a6347c307868b06fa0b1416187b70f5e20243c78221089e29da059c34910ca0e044498a6b130625e44bd894b199e13ac16089f511d6347c0594a6b83ce0d24432838111261d347ec8ff714d63bcc74186df0bc529ae7fb8f6d16be178c47686951ba60b042f08ee09127079c3c28ab912c60a964bb8f8d054a17b60d2833b1af10a965fe82a507620dac41d88df11da0f8c6d387750522) (q (ReplayFast.packedGroup 6 0x2c342b0c33f17dd00fe06580910ea200442e685cb065e34543de83a50dfa2ea429687410ac200fc2144d15865e2fba682c941128e38bc49f4a6b80ba0b5a153c035054e0f2c5354ce9963a2c9a66dcf1513492c362ed8f8911da2c745864a33934a28cc4d34cc589561b4a661c94712be0ae44a3895f12222ca61898b28860f02641998307191533060dd89188b0b25d42c2898881971d243a880110b4e1d340658fcc994f0ca45ba4c7d8cf62922633c67b1e6931561988bee8e5f1cbc3928281055d31164c989951e46246c6e2894c986b1d743ad8e250d3a3afa5f6cbed1e221dda611c98b0a7a23fa5f6cbc11ffd2f9e772897297cb0cf43a04be385e62f447df40cb819623aa5e7c97912020c5c4a741f18cf20cec0f84bc38ef623b440f8b23929a2c8c4bb4ba994622a1c5344b0d929a2c342124b4586622d122a1c9e1128e26244f1854312592e9e04f800c9727260c5b58984971727445b589d296b30f3c5c54b3d9eb62c1a59bc9d91b8a24a2598c30f062a244a591c3b5126a2bbe1878aee8c77068c31d4b0f857223da3bdc77b1e221dec5e08f808bb7176c4ca4b0d9fe2265255cc98312323b644c24ab7834618d2555cb4109692a7613083aa860f2a1c1834a77876a25da535c40f0812043c0b34a6396461dd20aac1550eb928ce23a8b6a907b218457344e18f6213822c4c3b517b62ab44f685890f6223940a8837f10791bce29b898112ae275c76086f3121128964e88981124a275c4e98665053a1b5c5dd4a11858a1e5a503c979134626a44d38865123925c64e889d5124a1994765477b9eda1dea449c3d1013629a2448c4eb140d219e4cd88339e8226523eacd6d13491c8e010801f0da51bce27585771699133600f81a7143d105626688ea800b34043ea84150009170e2278722800b0af400243b38cea35a207fc2b9061e03fc2e1414f829e17a2048c751012106fe187881f10d60ecc69682f3037e148a2e1c2b9076a0c3c7a64479802217142e18c950e920cdc3c485a708f200d437989a5136627444ee895913b613ac3528fab11da23ac43588db18ba1d6c485836302c6104413f840a8de71d2437988239ac626c2379c6131ada13ac1ce848c8c273e7c4af4479932a32544c683370f1200442e185c5006a3d64153865f0cf63cbc3798479072e1042152c963126a184c3a480110b4e0a947ed88eb11b626644cd897706d62f4c284471d8cf22922152c7850cea2ae4152899a8c27184c4c1871d0e92277238ec9d10022169c714869d0e9a2762309c9350e9200442d3861312f626e44d88e290d3a351a309c6130e9a2c6a309c0110b4e184c4cd8fdb11d6236c38e87a59f3a260238ec36b0e9a3c92309c98b0022169c2a287850c263e3432f874d132609244cd461389d617564a6848d858231120f8c1a506da040e109820f04fa0782048c05f0022169c04881030e621ccc3a48935091a27244d289b31f5e277429b85d51496236c43881f11baa274421586950c6619d43a68edd13b5175643488eb19de3eac5868776891b017c04885d50207265449a87490c26258c3a4848d03d61d34081899a891b1d246f9848d13721c744d8448d8e92266c4c584eb1322253416088910f861f9c3d288d914d5024604887491d9902464b180910e9200442d3898b1046123441989888c271d347a5899a891b183c687899b0a6e184c308860706d615dc3ae88df11c62184435888b03e22c3c65b85e7007212340024823956e26e2048c09112c51bfe3a4878c8aff24641f6894a8123017c048898a89df24244ab80b590ce208c133409180221d242e88b9d0b4e024405a8a6900fa13bc4dc89cf1ef637ec70444ef94d201f455b84eb18f6149443480cb91b631e205ac5a713362adc27782c11296336c7134091927a251c2bb8efa80bf004405a80cb12c6170c2e285a700be26543a486070c1e262c048857f073916063c48bf08aff1e245f8801a81230b2c048899303d61d3437f405f8e921ccc2e185c50bb2169c2a2805f0baa00d44c189dd04ca3f047138e290eee15fc2c088eb11b620a467d87210f6e202412045d58c1e14263a6899681ff03fc43e40cb932a258c3a480ca89df13ac28440cb802202d44cd82cb0b8a170c2d384ef1316032c2ea8971112626c433c8f4692e31e24531801a912713ac53b89988bab0aec7c585d481970dc416584ef13160aec048889301960aec48189b103d625446008a5b1bdd032e275887711d61d346a240918f121d140b183410cf600545c280cd0196024401a807b054e0f2c5124893931a0aec27585d58f8621dc46c88eb169e285c20c857f153913be15d85d90a8a017c2ea897b1372389c1d883650afe16046ba88ed11d6204c3f388db105213c4277850119f60d4c16b87b302e21e5a2eac4eb0576142643b88eb19a1056e4c081ed1211017e15d897913560d9471383b11c5235d424b88eb11b620a402f40b58022056c4ca860f0e9202d43a68970816b181c28485d50b4e02d44db89b90dbe2cfc7dd40b58a12181c2ea82cb147a262c4c986791336264463d80b48e5b1b7c4cc40b58aee02d22eac2cb132619d42ea8a3c8dff27841b88ffc8bab1e1c19f82ad17ca17540a18bce8a13258c307874913161d3479f89e117b2272a1cec6071325056e0ad8994872723ac6ba415b8022169c1658a3302b6) (ReplayFast.packedGroup 6 0x19e43a4867301de3ef40508fc90e72197c3c087831cd2169c2e9803317161d9c2894b8b813e004c03b8021003e110c159800b0e9606bc10581b10e8e2e2c7b68b931ca23f2c4854e5196d63ddc7284fcb9f8227244a0896f0ef2359663a8d649f931cec39f882d0cf219cc19d8fc386623efe6cd8fbd01df03bc2984fbd9f563eee01881411f5f2a7c2974fab9cae028c28980090b32110a734c67b1bcf1dfc39d4d9b8a2a3a8c02280090d5314c47e585328d4f1a9c35443fb96760fec6454cb7834e00922b6c17918c114760c786670d4a14720a7c56d029d1f3e3e789c5139e159c4d54b89984626422f2c60d0c2a1aca14cc299057a1acc30b887687ff0dec2f242098ce61cf20ffc3330f46315c0398de70e8207fc104830307fe2e240664bb58ce63c1a5c4ced71dc92b6e58c88e7175d212e2b18adb01c600d40e9800c8ff3132c23f469187c60f9414986908feb1e7442584eb196e148c5c4800308a912b63f184ad0a0d1f8e27684eb135912b63e7856713890b365da81cf1c19064644b8d9b0312064446d860916fe2be425682cd070621dc3d9869f0fc516b619b8c20889b01d419e8e69019907060e087f50ff21e4c01684f50b5a11342914f959f2a2eb27d4cc05156a3f8a5ebc37b053a2f5c1f14b7186f60ed45b280fb16e223927d3c9491bca24ba761c6090d2e3b0c58947079296260447e82c10e0d3e7e7ae82f08ee31dc448d466d8cda17827cec8fb146624c2526c6ab14993e6e3398b1096170754585873906050bbe1d7830f05dd31e646f8c788e0f25ec4c28a0b0c121c1a4ffc6690ca9235660a88d513fd07ce0be81d8831b1ecc3d78797031a021c0f94d3b81ee236c52584eb187a1d8c218879b0f661f3469d82f31416021c030425184a208ca34dc29b0d361c427c5c1cf10a506363dd878f010e06327c3c15311fd3e1650f81a300493e0e33584ce9e2b19cc78a4f7992ca3da67cd89aa984b30944c04cd399a626027adc9cb138e24f466989229eb324b4352892a918b27544e38909124a1c2c46289809eaf278430489d69e9b250c4a28bd3128d3d2e0d38caa9e8f0dbc43b4f45991e1ca27a1c19d0c69280e2658b8d0c661c8c5014f418c56019279fc977129a205c48d4f2f80ca1d243674f2d82a20f92794c9931236334c49a4c89931224b44eb8975128e0a740c7836505763222771c31b11e90a9e1bd82a681973b8c065410d82d2043408885129e47199c6cc4db994c201cc19e8db9067a279c03287409e43004c0f8481b9036384a78ccb8f11be239440987a71e323dba748c8db1d213c7e2f6896299730cec65c48c9919225ba78cc37b05a13c5637d8d5a9e1f117c2674f09943a32440d4802308813c1e0e783311c1a2ed277dc7810e7535de6bb88ca98bb259c4b28ee91292317447d4a9d953a25e2779c6950c663c32772cd9f02d13b8638583e29dbf23fc02e89349dbb207c5774ed995be00d25a0cb410ee53b4e4c483b512bd3b3626884d50ca93b063ae86a51dc50a06140827d0cad0a1e14182870cad150e2a189d69d173a2c4db4d6b9ad626a275fc45d0a5d3ae66cd89969d53257c4c483b51a3d3a1e352875a97d700845f54e838c121b645294e33899e2a1c50986569c5f0a343804a538d12294c3ba4e25933a26844bc8aaf129d382622f86589bfb117c6b84dfb8f0629926f8c98d132226646fe89969bdf28cc48346f393461bcc4e34dcf927e0ae44ab4dad857225326b8c6590caa0a2c3804d6d8df600d26b5c6d9134d358e4cb86d91331353e34b8996899f19646d186548997133c26586549a8f195c269865895fb124c57e403f807e00d2696cf2313292c363c28aec80bf2c34771403f86622d62008c03f00be17043a88010944b28944884d258c1e1a2a58fc6651631172e4ee89e3131224b44af89e10b962c7c1f64d1f93ae278c4c4892d10ca278268ac29d122916364ee898912be251c496858d16620ae45ddc1bb14c52e163328c9e961b3e744c14a9d92f6252c47e847989d63172152c7231539077636f8a6280bf00fc0ee875100be0a9449a8df308f2258a2cfc777156a1d6a2afcc4512ed118e04288fc879319ec51743598016324211bc675145d077601f875100be0a9449a8c9503ba11e43a4896d12de25cc097897483bb00fc02f82a5126a0cdc00885c50b4e1d2458680131c0607c42ed898b0e9a3db4715899b03ba08dc1488463075a1df4476886b163a157c2758a29132e253462e835918b623d211bcf6d133234fc47788bf16f907767b6859f0bb607741b18395046e0f24148828f075a3c643be43c99eda26647878bba85470a8c1e44b0d8e8a0d040b18b850cf2005255ec82d0cfa1cea501c25f140618ca206c40d12a1208e41189b294670ae46f74a259216243c097890891bb3c4473183b511b91e963d2898291bb04bc4c046fd9eda1dd2309c69905f9097e31b825f0c65172e7b68abc87df184c4ac42a785720c3c0aa424986862fba065cf0d144a2752048c8dd1f4d00fe3a687510022169c0658545007e1d243a186fd01223bc451a865f133628cc1248fed1c4a15dc1f74249854e09244ec8fab156a2dfa124c249054f3fcc4b64091819600fc0488787188e1d4400885cd0b960cbc15346fd819600fc3a187511be63bc201fc03f0e92219a01fc7510e9a00442d380cb007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc5a6894f12be29c461e876318622a2a074c377009619bc51a8271077a10340db82811dd21d2407484cd023a02ac18c8f6909d615dc13a897a899b26bc27589a0823b03a414085451dd2103439a84cd12f2267471289a306d60c5427b85af11da23ac4798e291c4e3e5440f88290f4e1a74358857d1ce204741aa44cd81d23ba439a84eb09e215dc4bd8ebd1fce389c18a88df0b6216cc40f811e84e30ddc025866f146a09c419e8af5131a31ec4c883bd0b5e2a2c47688eb10d6236c291844b189a253472d8f57091a25d2138c377009619bc51a8c371726312c186827113723ecc481897b04ea259a138cc7b077a1bcc2ce844b189a25342d78a8b11da21ac62e82710c1213322cecf7918f60ef42d78a8b146e32d229ac94b1b16257a140c2810fc62672266c3bd05821cdc3f3882511da08d40d8865b0daa16621decc111f2d0e3e40f88ed0b3108e660f895e846b30ac79c82f682d72fcc4cd40e38ade10ea04ec7750ee6026c2da898c8137254c1da897c8097012c0cf866f143e002c11c8a1d00ea144a025c66f1536012c04d845b0096026c2118b61150a19bc31987191c86076401781b10da21a5431b877f089608d43c28a3518960c3419e82db05be05ac0718751023202744cd411994b22a1204ecf790aee37545e1809d11bd038e63d859d0232033c07189b9135e25ec4a88dbf1359026e33789ff0bc2026a140c7e3177908d6025866f099a023c21e8a8f0049039e28b83bd05c9038e4c785b509e6148c434886b10ea23b42ac80a7155a253c2b7895e814f26242b78978813b207c63f8962809719bc38e809d00963e3404d8a2308be029c0ec8d46814f0a04566409b95a627fa025c09d0cde003438e804b006200bc05382350136076470440a7809600bc018877f013a19bc006871d099a1b4401286330936117c626865903b2224c073875280970274337871d099a28d403480a700961b443198ab3174600cc15740a78cae351c74b406993fe1bd47c1404b8cde003403480210efe027438e86531a060ca419e81d9014e00cc143804b01c2038c23e87530d6a1a4a04ec66f001a2b1c37b809d099e00d47198da305020a1c29a86950d821b4435a86c30ff219bc51780690b1e06c45f28a3518960c344e7807d06a214b41c787531d6e212c2b28bc3191e26244bf896112f22f440458dd4991f0ed417b881d11b61d7c4b589651baa25d23afc99b06d61d7a5e1c9551296257c47c827512910e3e1c78360939f012c29880e30ba514d639487270f0a323a04ec66f158e1c742668a35005e02741578535144e08d46478e948def19bc00686570cb21bdc66c809d144e08d436889ce846b037411a4a278b9214c24e7c66f139e312a29ac09d0ca6076429a814314d1039e04d80e714d2012c7818069144d17865c887190bc12e4e39d8a598f0a26424e7cca9158e067c16f800d139e00d437b82811e89273e04e8d590a61230678f893490f303bc54f80311cad1e562f68fb916291d9e46f8879180215ac27985590aae1d643ae848b01e639ba268caad076a3b74476426b971e09ac2d3853100fa1d9c7f185650a26212402684d10c76190e4aa85ab12a513462688a590c851d9e46f8b9311c909ae3b3804d0a2615947d4407780ee144c28a84a7088600242118c2901460504297407784d6169c2978531008a3a8c03b84231e2509ae3a0833f061a0c245e1826b139e24444af89471312054c1da88c107c909ae6d6881311be203c52283090e820c3419f8bc30e820cfc0f18935200225dc20c8aad13e22d9447c89550d5e15f43ca826a9b5b36b43a0833f12ed36b61848741061a013449a88c11b5a0b4a5e1c837148a2f0c4998aad125d2f0e6d6804d1076204c169897711830dec4cd4767971e1d9c41d863b102624bc4a58c9312911d9e60288ed1026190c7bd8f708c872e3c7b782d306f60dc44b043099f921d9c184463b906e291441d881f180a2e945f143098c760c2479a8fc90e820cc43c0864300260c3452487831cd21444289874911822c8c211845d0886008401180771bc6169c2e9802f056608340d8874b0e8e2e3c80188ed11e6207c3d3848f10fa0bc41dd89609727207c3d384d0964714cc29781411f5523060fe8ab71182110a55bc021004601dc00381ae8c770c247e4863b087e10f455b85131646068c0cc8e2096471d9431a4ab797421dac55b464386121d041988f351f92190c31d80ef0ece144c3b6cfbb1cad18ee1848fc90a222e843b5863a8c870c2479a8a491f861d02247c48f12a913465c784d08b332ebc7cb877489a32e4c5f1848f925e23e44a58d6712910c267e487810f0639a433c87390ce6166417586430132326c4f480ef09a22a3c24787b90ba62cec1ea82050611190e32f87830eda2e8428880ef00fa1d1c58d8b231eda208440f88a511da1dec2d3852f0896190c78887748edb1e0c3b685330a5e01f42d3874717852e4e49e897f12aa0ed45774b8b8aca14423b6c02311521db22cccfc90b321db63b385108b3319cc7e487390cf203bc7de859917162e843b68fa097173f243c187390ce603bc04f80a1171614bc3c0851300ea2e4c1d08fa100492e4e254843900ca1d2c00685d31bbe00cc5ce4b8b88462a7c00680331bbe1d2c1eb45998ce603bc33c8fbd013e2e2c29788a90042166403b85129717) (ReplayFast.packedGroup 6 0x16d42b78e3091d323a44be85bf12a510be3c9842f0f612bd63ba8ab51d912b9637c8be895530dec554488980e2045c289485188ba3b342974175806200cc1eb40438c0e10c42198b1d09da2edc36f88350fce1dcc0ba88eb10ea22ac02b8557008612e43cb880510a211cc34b8bc714362b9411e416b9112221c43088db02d638146214ae38dbe34623eec7dd12ed1a0634088fe95bf16ec49a4ad78b5638d256ac10b00492b4e511851319fa01aa566c2b91651017e1bd805e955f218463d8991095a262a548ce4115222fca54ec3291b0200bc09f8b4894f3367c0b34a6d8ad629ec5e24a678e9a393434946118c22325a117c03503a608bc37d828e94b3074c60d865694ab116c527c52f0b8e148a51ac023045235f41b045238a66148c2974a239ca63a224e7c03512eb172429881330bf925ae31a8633034e29b248bc0750b2e144a459c6d91219224e76684ce90e716ac4d048718b56264242dc9c70b5626f2394ced7150d1c0632b8d470e0112ae25484ab0a211ade37880230d6e1ca424c874f0d2608c40924671839e19c40924521925e24c45c785210f85024e563852f0a62024c04b8ed91d3d148652289f9180214845e8484b85860b143cb846f015d21162308a9f1017002475147f99a5212ca0b2cd9f02c91f8e0bc81d88f6b32fc51b8cf8859b0cc433c82cc84f31dcc13c87768ed319bc339801a8ecf172405147639a322542397c9290662256a37bc97d18d22482277c9b1130213bc4b646f3866e294236bc4430a291b2601983d88d871a945e2420597ca0f946fc820500291b066a789928d3b1b5c58f42b384b60aca2f7c1bb0eea298c476873319d1179615d8a668bc333e42da8c6e8b9b063c59a40e98b5e03a21ffc3b5061e0ae41ff459d8b3a1cfa2d2c33b189516763a0867b0f19162607785148afb145425385128a4f025c0498e388a4714b40a084ce89e324d44bb85d911fe363c3a8898f09da159c2d587dc899b0cdc2298a5503aa011224ac507092310c43da87728187312c19480c2881b0cf4226807304ee0324066878310b50f9619e8b3b191604d477243a19cba309a167cc591caa196214cc5fb0c0604440b240fd8b2a348c695876e8007236c52584ed18861d64282824d01fa12543d7879b003a1f3442288b30006018416782990bca21da001c003007a21c421b42999496141424a8d0105321e3a1cfc5130a2a10fc2d042939e820f0a13bc44d1b72279c53081b7894e1682074c53b01d104b600f85a080db0ddc4c8866f146a012c0368c4b065204b43a8874f129a264c4c781b704eb36f44bb41b791d6236c5bf8996825b312c194833d061a0ddc3378a35025a264413a81b712c509d6036804b0cde28d43a68f72836f0ef446c88e511b629143d38a8b1b6606dc4818ce311f106de1de8755149e39ec671894a825b312c194866f146a0ef419e830d00da0ddc09681b71c4625ac4aa827191b60b0467141b7836e23f448288fb0b56389a0dbc97704ea258a096c755185a301474888ea823b16ac4e2406d8cde2a6c0364119935e26e42b589ac808b232c0228d7680db19bc524806c81d30464557406d8aca030c074806d13350466476881f10d604b2036c565018604642b582770232312c19e866f146a06dc289851104e201b408e800c84e3312c19e830d01d20ddc025866f146a002c56f8c610362264c2888d210886008c25082af0e521b543788751077a166447688eb11e6207c46d87a7046a09c429a8af8836f254c4d6890512fa14ec0db42778aca030c08c856b0cde012c56b85130a2201b403a800d0ffa2b1c76c898f0ea2173470b42719faa1d444e041b7955e16bc476881f10d623fc096cbcb101504762118ad481d3012c3378a3515ea1dfc074839f05ba1da41d0872f0942145a074c77f0ede1b2453c86c700ea145c293800b0885030e61b866f17ca0ddc51a811901861f3c074866f146a25dc1bb87cf009619bc5f2811d11f2242448285ab1b7e389c34e88fb023f1d3c486411d8cde2f945fe83770f9e012c13a8153023a253c32189490a7a17a444388db0eb21d3c11c411d82a604744cf85ab1b7a23c44458c230bd104761da81530a7a04746de898e823b23ac47888f311b6222c3d38db50eb217a42f783e7092237442d585b10b661ebc6e0892081d324444c4895f135627140a9853d0b562d5c6de40c3823219bc51a83770096030c5f2875101d21d3463c899b103e21841de811d023e396c4b6894912c2245c47d8bfd1ce2054c29e88d911ca29143d38bdb14e621cc1f2829705260dfc2c48ce509e230f208fc81f0a3625dc1de8bfd06d61ffc5e1827515c623641608bd1148a209c713812d14e609da020c041023d04764bc8901179e09d44b240e986ee1692061c377132226343378a3501d21d441bb8c2d0e9604744bb894d06ee1f3c025828105962abc1da88ed11d623cc430881f0f4e030c75d8901121224445fe8b171a76141a061c8f1111623ac46d88ed10d621841bb87cf00960a04337833d18f6005429285230bd201f42258145189a030c026898f02d626ac4d18b7f134d0476074875100961d2c1bb87cf0cde28d41408c2d059602ac08c811d1312252c4bd897d153a21ac4768766823b02ac75d81530bd22214522811d155a254208ec15301563aec2f48885148a221c46d888910c2)) (q (ReplayFast.packedGroup 6 0x25944d48f31129e269416081dc838b06640e243e584fe3522199c099066600543de83e51df1056600a8158881b01cc19e8015089a279c20688cd087e1c7c55f82e6881b103455d44e780e6139a56bc56b15ad173615c86070622198c2e64b4d862a0ae457a4b478ab2155c078841713f92bd60c78a4692e70ae40c78cdc881b0cf4530840d0bf22d0a138c9d512e609c470c4a95952a0b42523c0fb06f62f8246ecb651ade0ffa459c00b08b60b3a449c333193627a44598a47112522ce4f4845d1936050c18347ab9c66351c76683010f55224e74f852d175521260a18e32901709243a682008fd30c24249439580221d0414983950ea23bfa38dc75103cd0e5600887411e82144473587490e7e1c6c33a878d072a069c171471b80220a4c2e287850cf9196e03987e88b8b0f2410045219782123c58342018e920804433405f91ba017c2cf44938e761d0419f878c891f169c225852e869b286432d423995fa25da11ac49311f224bc18e894a84230ed4499420184021b540fd86730e762d6c198833f061a35cc5ab8749069a266c3c686f5042208d432c848f18c108d60d882350b4e2cfc3a883bd171e298c11c8fa6846b06c429085650ea208d47f145218a26354c5a6434d840207ec3398d7316ae1fdc1e185871aa63e642b18ecd0b8a17045598892846b0ef446f88e5103e1e9c11a42018ce607ec1088d5b040108465ad83311ae62d5c33980770b82161c424420183f619cc39d8b5b06620cfc3a48d7316ae08444cd878d061a195c32a8201069a00c422f848f9566202a1a6c0351d9a132c22c8ba30ea21a546908b8f1d8a14542b2804d1fc61e5446c8c2b0a4224e2108c7f70786161c6a987fd1c56158a0fdc1fb16ae00420fdc8b30e861d440088c79176a0ef445986730e92004c108829103f60c34517834d1cb623943d38f6f16da25da108c013091e1d4463c8011176a2e3c45986730e920844106830d030228bc1a68e5b11be3c644098ef6891f1d440088c79176a0ef45c788b30ce61d2424741fb8ea2004463c8bb5077a2e3c45986730e9207ec107848f836228bc1a68e5b11be239440f87a7091e3e7c7b741fb916600440fd8e4b0e3630e2459cb470e923c3463c8751133631fc57a8c891166243a57ac97912ca35ac1d88af4916722cc47d85e311f9322602e8977063a230263fc93319e6178c4984b47867e2d6c0084afd93e20dec57e8b4698f335cc00847b98a621ee40624c6988b6195262ec09f1331220e49982b911050a2614481de9107246444189848bdf18f4499891319ea0ed42f74c3d85720bb431e8e1b076a1634531837b08ea06ec6eb856f124130de1da88d911ca29143d38aad14e61dd41f380f90b721b8c3d64bff85722e0e18d8b708a3b0c6c4f9837b0a3a237a0aec03102ba172425147a58f4a26225b9cda513b92d4664489e2967b15bc5eb4b23907235ea56fc6ad06fa20aa54bc37b152e07b253fca7f11fa3b8c47b4a7f94fe0c7c18e891894ff24cc190891292db1cec5a8873e8eff272c3bf89a689e30c244c586791df626445c986791e6a1c7427848738cf23aaa249c4931eba24ca422c6791e6a3c823bfc90d138216ec4a146c7921626fc4e48ea5128117962368e76816f16d4490409f8bca02dc04f86c68bcb17943bf8a7e816f02dc2f2472b860a0c0c5ff800703b51c9e47f8adf131d1b1e4a68c37126917966f3867b123625dc36388ff064219bc4ca87271326181c04f877f0e96258c66385e515062dcc4a646c79bce19bc393867b013e1dfc3a58abb0bc9027e3a4809f0f21134e439899e888b26fc27689a481fb2484276891c813f027c22280b78efe28ea04fc77f088a315c6f3866f187a2a0c6cd80ef013e028426985951a4603f472380b689a7111461e877f0e4e379c33d866f18ae2a0c6cd874b0e7e134c29785a70e8e0c3432f87350e6228f47e6893112da38747fa44d3908a22a401984d3098a008c363872a92c326cc5b589b4888b31744b0877f157611124b0c77f1bce19bc393865f0cf61d2c62e874912c226343a383bd0e7e0c34591844b1706256459e895a970726541de87350e62246c6968b82964714bc2998b230282395c28a4c5d8e921dfc62e896118d229fc49c4c698efe311c6f3866f0e4e2de47df4c5d8efe311c6f3866f0e4e0b2c7df8c3d8e9225844c64c379bce19bc3a58c1f186e19ec15c891b062228244ca4c379bce207433782b90e4e1d1c58d8876888b379c32f867b0cde24d448d8977129a26542228c4e8bcb264c49a8963123625dc2f2899492cf0ef44b389af120624e44bd89511aca2ab2277c9b109de13cc4de496189e6263a3c8c791131d25264a48f9d12c91c1e3838960985733dc49f4c1f8776258a60dc9b30b6a26fa046c08d137908d611a848e8e4f19d46f3428b851609f43934bf19d6222a25f4c4a30042044471b4a6f860a29bc0998a789797236c43a875d0ab20d8c067836090870d4450182e90ac519b619d81a50cda084c12d81a510852f1e0058fd29787159c5dec5e91f0e25da588c6791621283e5078a08976f0cf46814b938f062fc25c6c423059d2d8635a8c5296af19cc79a4b4d8a222e342b143599a8e19646308ab306b12d263c08c5694f729ec3ac4b358eea375c475856f11b6270c74389bc8d9300c43644b29927624cc4978939126e) (ReplayFast.packedGroup 6 0x197c3358c5700fa1cfc674874b061a33dc15c8d29896a23b440f82f505e60ed46608f1099ef19ac4a5891512b2257c679c5f50e9e256a674c73f061a330e4b1801b145b25042f7892e885b26d4516842c996334bc29745f58d3217d264bc0251ca617ec250851098d7254c2b7894e851b0a3473c46038c0604cc2984c2b9e6e11821d0c91f136e0a741d04c098d4a369a5fdc9bf134a2f5c4c14ae195c213a25f9c6990d392f5e2b787fe97773b3c4a649319236091612288f7063224ba333c9310a2210ac3a786670d4a1c1430d8cf3128630ac2a98b8b105e22ec683468f8d1e2d3a473cb1911ce34625cecf3d12992e2e44b88db0c421d642158b8a81bf264c48d897701be24d2001c56f00051ee672f87b8968717246044b299b2e1d72272c02109ca129c2594afd80ca0f0a03bc67b18fa319c03b46478c8e2082180c3010cb92b9e3c28bfa955301ec1b04a0598d609aa318c09f133516f61948c4a8a4f2c8456043878b26144a181c45b08ba149a095c5bd025509ee7fd899284a30e1c13d8323078e2a34181813906c20a0c0be82510f8904e63188139000d18c6024813901d514662dc83b90eed139e1bd8c4288032d5c206416985be069c3188e530a31032631a896b034e067c5f0409586522d5c62b807309ce1e8c00a80c904ba11345a18095004a10040b487811e4d04fe1948303146204fc72449ad865207544d6419b8786394c3a9819b045605fa4d6c303146204fc05249ab8c52060458149498b1e0c2a488c85f0a22245c25984a1098923ee33288e994121ccc59348cf95ce281457142b588961922131c22b04c605fc13e82b4919b1b7c466472b8ba22e74395466186621672135c09f18ce31f43a1867b046a28bc13540438b56159c276866115c623b443080430a0917fe6dc8010898f13a401884c70bfd233618d82b9076a2eea06fc0df13e122de37183b70ee905262d981488007292c0018bf290e701f42d446bf8d7e25aa431c0710d9618cc21f843d10e6009236ec63512d6069c03a85130b3639ac3a946db91be236440f8a4513ea218c17c468f916e1c82346c68d0d1e1b7436d8d4c90e73d0c03340dd81ba0faa262c4e9098a171c29742a38b26394c2f885f305451a461908690898332c4260463b85da18ea199c89306651d8e1658afc895b13f425646bd8eaa396a294c5af0a51032e3aa80ca8d770c6c5eb45f58cca233a2d2c00b10e50bbe1608d6081cb0c7455440e185760bba061c5a501850036070800c81bb0374006407b81ca0032033c0670019011e023800c806f00dc0064009801201ea075c00901d5001e00380ea8147001c05140a5800e0292054c007015107d648d832103e908e64808905188624420eec9210ade2472053c0a712f9058648788fd11ea31c447d40e38e9a1afc35e86bb0d6a1a540ee8ce90fd208e4694899b0cf2038c4cc87451b622ca446686df02c227c446c8a450eea0ed43b1809a82c325f44bd80a70b6a38d2071cc551316038c3c48999165223342fa897b0dbe240c4a883b506f61e843ba40e39a26038c0b089ad12062a4402e893882c30eb414085f5067e0584205836307161d6c46f881310d625245fe83bb0b6a254a071c0e311fe017467b42398d76266c35d874d0fd208e467481dd0d6a1a543e786791e6a1d6446f886113162e2447f898f17e6017467a876795ae24f211ccce90cf21fa435d86b514ba1d041868c550e9a3cd40ee86bd0d2a1d9c31b8181135623a43a78b8f047126ae4a3895f13563b4c66182b91022338a474cc8f01c51d9e2208009084614bc3b385328fd333a433c81dd0d7e1ad44748f351b36315407787e90b2e144c43c8e570b9214ba474cce9049233a40ee874d0d7e1af435d86b50d2a34ac64b8c5511d134ae3a686bb0d6a1a54694c99b133230b44c8898f178a23645228d2396962652474c99b0bea24e44a889b712f60ed43de45f58bea16d4474893a8beb17d425a4d0191b61d6a67cc7731fb63d3a2fac8eb11b617d267bca91131d038e49d8cf501c624da674c1dd0d6a33963a783a499bb1b1c4d24caf86821d0264bc7890b2e05846574c3d8d761a5435a874d03ba176c5b88ed3191e325c7314b718b1a2dc46678983126624644a582b906222eea5b8c99916e224bc48a89590dbe327a5b8cb310f7a17bc4a047bd93e216fc1bd88d900fa167c52285a70eea14c43de4b3d8bb6266466e858d19ca2dc44a9892f122a253c70d8b3c96e333945988c3d19ea1b7c15c8927157e2dc261ecce5166210ec55f8c3d0bdd3396667897d014e10ea66ecc8f1da6325e7888b8512ed323e108892e970b1b7c1da8b85122925be4ac89271306205c4b74c8992fa13b44bc4c7f963225da63cc07101892ff64a68be79d8e14925f0c59715a52eae1d78e8e96e72ff447e89190632252a56dcf3f12c525a60cf817e92cb26ac4cf8965120225e474789a0919b27744ac8983134a3ad460d8e3083bb1d3c35f81dd0b5a077435f86bb0d6a245c3c6873b0c562a3a0eec6bb0e9a1ad434a871d03ba119c3a041dd861a0cdc19483bd0b0a233455f81dd0ade270c490866512d1077623a81dc92d3270c490896912fa1b7c56d4abf9d6a2692466c7590876237c4728ccf103e1e9c5f386df12de25646f689268f7b1b7c60d43e588220f94205458593ba16145908b7283bb))) (q (q (ReplayFast.packedGroup 6 0x98c34a80ab018202640378d148183278c138895c8157252c4c486db1da90266037895f0a6a360c6d3406f8db61d7a020c781122e00fc009873900823a8428a83c30a2214c4729813901322d0c055867d1d7e116c328803500de2e541e7819a81573e846e481cb038e3cea04cc3c30b26393448b8531027201f472987810e72217c0098e59006200bc1ea806f0cfa28942308cb90342002c4b181e10416026438182b3049e1a4a04cc3ef1eda1e9418b838f17a101be729878108b619445ca8a350335010632f878110be00fc21588a90846008c2c984a10952144c57e8b950082169c2e385c90a5a118401a8ba90ce6193432882b700de1d3c11684031e1a0a3c0c083ad132618a444a8a4513321de436c8ffe80df0f4c11787528083245c42f85311efa17f201fc03f15760cf40208a6113ce01cc2fc85f10b263acc454852e808300fc5f2865f15761e0419e84691332010430d8249176e01bc00a80110156258c04c83bd0b0a026c07180c101fe067c0d3862f1cbe009423b84290896045436a86df199a1a4c493895906d6085446341158b0a166447688eb11e62c7446d87a717f6192423a811506d6330429a41159bae310c0ee80a71bda254a07fc99908d200fc55d8781008209245db806f00220054055896301320ef42c28be50cbe026c07180ff067a0b8a07fc363074e069c65582531ea21a4c36a8dd703ba029c55f8c3f18d5026619e809914d237e40ba872881572edc1248be50cbe2aec3c0833d133202ac04c80c0815700443a785cb01373db403381dd014e2afc14e809b0ade3b9c4a78475134e0ed45b586990a92294a04dc9531382303c44f8c5a80cf019c4a5891512b2256c6e98d950d39019e0338f11076a3e047f7857e80cf3db437e843b11da1a6440f8b1d130a2764494831511f5010601f8be515761e04234804100ce19cc449874f1d52019c449803f17ca19cc55d8781008211a44cc80ab01fe026c4bc894f076a1d3c503409b8ea204540ee80a70ade026c432874f13810456352875112ee25343ac88d9148a17641da8b630e9e24a44e0829d062a30da07fc751015617644c0870b124a255c4d189bd062a15bc61b80eb8eb203163a7827a80830104033c03f15761e044334041807e2f9455d833d08d225dc4498673002a01044a6831512350106449867312c61e044cc80410e16275c4ab8c2700ce20ea020c041053a24b448a8c0911be019e40f806680830ef4055851b0bb2010429a836900ce207c41d88ed07ce29cc69881210f59019e5e8807d018101061f1883b107220dc40f88db10522914604895f05822f445d88a5f008227d201fc46913320024033803f0f022d2455e882d0e960ef4062893f1266244c43287471f8d01065398040818b1da44b1403f8012019c23480c50ce63414075803f07de0ae43d2830f076a338c234800900ce031433987a501d600fc1f783b51a0a0c3c4cc80ff0a6201f4577881f11da2d8c3a7813081ff1e941f788db1332169c25a88ed103e04544f980ff13a100fe5a18c9b0b8e00fa07fcb6501fe23741ff85010fa9045658e881f0f4a275c4ee8835089614cc4f4807d07de3b4c57740eb933600240338469018a19cc6828fe101d60fbc5a18c9b0b8e0c1a075c9630576266417683bd0f4a0c3c05f8ce30d4a236c4e888dd0b16004459a89a2818b0e9400480670cfa224c062865f0e9e025e78680de80cf002452e8efb0e823cd46d88067012e0316769874f1a3d025e0048a5d1df61d046d88f3500ce025c56780de817f0ae41da8d3313e1025e3a78f0c80cf0c344cc8963171e0ef47a980671d921a94780406791be236c4098ce317ed00264cc824900121cec6d880eb149e295422e8ae1018a019c2f88e530a62025c08a8e5e80cf1d0452a8a4f08ba144c05f807100ce17245118115806a067452c40c580121d044cc82491b6203ac52a8a4f08ba2b8408a873b1df6297400a8f09143a22d40ce8179056e2d9c12f89751c6608bc3a980bf0bee14b406282a11792044c1b040bf8a6202fc2fe425f943a06747368ad90a62383c319828d045e331208ac5c114fa02fc05e85fd0fee0ba456c825e81d71d041868efb14ba176c66187510bb60ad4274874f022a2dc4788809b1f022e142bf894b1572220c45085471b2500261248015133200243c087890e72030403e809901d5057e12a836081d7129432f866b052613a430d80eb199e327448c894b03760c4415c815e81d70ad407583f9122a33cc4ac43f9856a03ac1da83f90f7913a64998941125e2cc42f744a58cd6004459e80eb07f31d3c08a42b59da616320afc2f51a5220842d388a5056a14ba08ac5cb1c8a374c34c892913b223344c240eb92c63d4c00d83f90d0d03065618530801319ac32f8249002a266439f8c4718ae0c345168a7d0a62289c29985a70b8e2a7c230803500161294004815f018217cc0758515022a18e44fd88b504ba1dbc59e8cc30e9e0d842e5877b1c8a374c1d6869911da0ae449489d9103e282208ac6950d962cf2004cc570cd6197c4cc80c50c0a159408a80eb001216547298cc3044a13a434a8c3d054a2dc41d6836089d319ac32f863901721d3c1b085cb0ef60eb44758b7111b6184a252c4e9094a008c4fd4a2d8e7e02fc51685a7196128b639f830d18ae311c335865f049228b462389990492) (ReplayFast.packedGroup 6 0x30ea07ac027068e19ec08c8a2f01e9046633d8a0481eb009c33d88db16ca1d5408c801d11b62d9441483b1154603d44f884970e420aec67d881106e21d041868a2b09fe1ebc0b88f4684730f743aa83470cde1bc40928c4d0d261d342138a670996008c35b849904fa1c9415787850ce21f3c135845e83db0f7440888db06e20aec27e8bd903da310c3a6881111b60dc43aa86f713762c3411c401d804e1c1446d8b6510520ec455180f513e2125c34a82bb19f620441b88755048228ac16987b7030222c4359867f04f632a400e84fd0a0200443508abe803b236c4f880270e0a0aec41483b119f62d9424b8aa301ea204412087b711621acc51587210d061fc40b8819503c6007443f88db16ca20a41d88aa301ea27c424b82bb001e21dc2ec854f0b050906013830d063609045ba89248483009c186867b0e81009e46d8b6510520ec455180f513e2125c39082bb19f620441b883a900761edc3d987af0fe220243e587df133227cc1ed8b87063a018c5eb850101b6009c120887687b705c40ca8b6501ea0ec44cc8f0b18e200ac41b80270dc6291406d854b10990ea616982d7063605c44cc87b713e60ea21e9c54f10ed0f36011801f0b4504c6287813087531fc40ca43a79cfe2e04182438f84ba10d21c3ced5156a30121c1c08d1212255c23c89b0837306e437683b711450da63578d91088d0cd6411808d183616d409789c4862f04bc3528eb50eb10ba6352875911b2291446f88610ee61ddc13c86e1024e27b442782e9090e10c423942e99e46142c01d8cf0823b220442d82e90b56047409789be860f0eb426642e9938616ac4e642dd956a3902002c8f1111623b44358861173614dc2ba800481bb38ec06e42b780e604c215ac5110a2602f605e80ee85670cdc3c642a39a06012c5bd834484b32dec5bc8d9a80df14bc299814100dd058e2e688a082b30d040b1840f08160ea412c802502260562150c78914790a3e019802f0bad0a361da8f0b156a1dd203fc08300fe27ba09ac783066e0e642048411026a34340b3427f82f207542118f0884e332d44348a4b162d098e34c8bc482f318dc0bc8c9084bf23943d38ada84a71e3451c41478772051c74e424f8b5e12f42f48709165e237c6ea422f9b9a262a113c999131e265c48d8993131a1b044a6893509e618244b9419794de065c1e68a7884470cf4226865a841b09443a9420b95fa1d020f0c98312b23c445a641cb8a5e14cc2e48f36838f19ac45941af86e228ca0d5c66b0c65068602683631c9d066e36c8d86832f0e641f282e282630b9c0d381e905c903fe03180010445032e3a683948183324431b863302f21c645b340ab9282244c4a2866509d1025e15f82bd13dd01060d1820c804300fc0208097004217c42c985970a6214bc02988a90a29008602080970f021e2401f80130a22144c0268d530156108c221802100462adc5f58df71f2214c40778a270b4e33640608673176a3c540e682351e1a083465d824f06c2258c5c7900311da23ac40988db1d92251c64989888183144405584230a2600fc0208443004237dc7c880ef144e336404b8037090634843fe8acf126a1e2453f85310b4e289c53e8513009a1e0406083a50a260134288842b01fd03063c487810b1e0c2c1d683cf14260a145a889630d262b9c2f640ab807e0104289804d0a2210ac04b87810f1214bc29981150b8e1724010801f022600d472b8443001606bc05587410a460cc46828a250f4a03044eb89e3125a3d4c2a9874f13c103063d28131124a032c4ea829d0e9e03044b14131933204bc28e8926815701340098739015619cc5ac81cb0416341451289630522030615d87a506ca0ec418e82d315020f8a055cd53009a29fc33e8d5703561b5437d8e2f06c2150c78688c0812f00fc055852f0a66172404b80991cae0e1a04bc0ab0a5e17242e380350e76197c39f8041192a0cc433e80c10b2a355c36a86fb012e150a08acdd91bee3e4a060c03f0a22144c72386051d621312055c73f061a1cec020803f18e601340608c9506622d0c33e8e4708ba194425180350a5a0c2c1d683cf12c602ac5f88510815715942ca8b5113260cd435280aa81831cfc186873b0cbe010401f804d018210ac21183db115221e469080210046120c75884a10ce62bf46fb8c97096600dc2d383fd0ede0e9407fc3470e9e3c3408a80ff13ae278c76189e0822b24944958ec3125103fe07f893f1b9e26f44e98ccb162a0e0c3b988ed11d6204c64c8b6905a903fe5ae8895113a226c522881911c21d64792810101fe199c4a240ff831e0b5415c8c0c8183013439f830d0e76010401f8d9b07861444547867308ba193422d85931ca616546fb834508fa3e440ae8531006a0a8c4b18753044e1a4c34a8f53015717b449a4041807e010439d873f12222a0c19d85931ca6165433e80991152116c3288515172a0b7c7b5819a813314bc29985c900df395c79b86d68083245c01f8013008214bc29985c70b9217c475080350a26395c1948a9b00de19f40eb8e7f051a1972037c1cb1d1a09fc10581a1032e009421c8ba680831e0443380410e82295422e806f0a22144c22182df172a128452c89ce80df29545248741061a2a6c3c0891710be00fc2b285870be2164c7298531088601f409c851505ba0b7c5ca8e5907aa28d44b183bd0ea6)) (q (ReplayFast.packedGroup 6 0x24cc4738938890b27ec15bc33d056d11fe00a822287db283c1f6447d8ba63eba23cc6df11cd0c960dd8324825b008c0964477972a144a23ac033005e3c3a239c73b06121d043c1834488a326c44bd891f10ca26d219cc33912650ea60698558873710fc1cd4339925e0ea449c416192c60ec46b3816085cf116c25f407380e60ce40d282e6889b1b547c544479826121425884e0886b30143a78bec884f2ab448c43259b7a2c8443e425b864a07c2020c25b00810bfe17f83ea864b19dc1928e64883b32dc776421f958e286426d803480ff087410f807e880b161c20e847f098600c42fd85fd080a391a20ec5871671106e3a68d62850b09ec3ac413b88ba116c20d845d08b60a1409d866b1c6504ee71d813b07d50a1622e828488372e54142c3d5006a2a1c142896881d3260407489c6883321d446d87cf16aa1d643ae85590aae1ab435580f3083612e46414399873226321bcc3791e590f960f185db07c910464b18b8f1fa1103e4d989b70dbe0f6a205c631133110261da80851b561ed449d440392360c5447441e183c227421fec9b907fe24e21fcc60715490fbe739898c87cb1cb41edc1bb0ee623b440f886b163a191432487310e6626340dd8bfd11fe147c7824335904616d419a89c287a719e443343a981d223da1ccc8ff01d225da021c53700850da633a86d112d509c622885b50ade34643bb8bc104f214643ce885506d2224465a8271092221a21b4c6070b6a15bc31f844f06d211cc53d85570d6221ec4718c3086ff24e448f897b13722ffc4a84355926a266c1a4c91b12ee2ffc4a6431f927e255c6e78981124a2e0c4eb41e19282249c0f089dc863b2b946b642e986c204e429942d78ade13b43528a7b0eb22364522883f16260ba42ac42af834e04c431c42ad8586284214fc1cf1d260c9470640a793ba2afc652404f84e6029c4f9804e84e73b043ac426f813a1d442cc424b8c6e108c50e42458d86264a120c3991dd5043664d8b3b026e043211fc3291af108e63c38c388397116c0e541ed8d6a35a4378874d0d26126c7268c4c836f1b3414f41a3834615cc2b887b683471d743ac837f0d5e1eda0acc6330c6a10fc0cc81a317c20092091c89511b2188c3ad818106c63b4208cc34300e61c7c5308db90a2a22240db40ff8cf23992032c0c30f1a3e6a027c9a30ade26f200ececd1091005e03281190f12005c39f833f0035005e032801d002e013c11b8980809f019400e80170f0a20441e4891911a20c7c1888c411295005e032801706ee1e14414881106e20aec1658c950e86311c07a8a2b05a6060402687f7009e234411b89bd02462fdc5d883bb01fe1c82091c611193227445b089d881ff204464a87430f0a311c07a82d3007603c40c1804d0302236c5b48797090615c440287610d2a1a8c015826f04e60bc440f88ed0efa314c3fb8785192a311c0468c7300dd013e4088371057603d41698a2b1052236c48a88f5124e24845d883bb009e1844390823f02e2034c3c785710fda1d84357819481eb0b2c1228915062623d2032c99101ea236c6f2869500ca19d407f81810c6903fe07a806511b60dc43ae85651bca1a5400b801d10220aec16b804d0a2e10fc4bb86750f0e0d24156800e80cb236c1b8875d0aca379424b869517ba290c07a8705002e00744148811057609ec33f80ff130226f43c3861f049633ec16b83bb009a255c28b8065147d03fe46d8de504f619fc1b8875d092e2f7452180f5002e007420c812312fa1edc3cd878710121f3407f818f0e86248207fc4fd105220441b882bb170e0b5c07f8313063e254c6c489208247236c6f2874d04f503d64c8899906e2236c5218bd3004f14244c740179022236c1b880270022046400b80f502462f640ac89cd17a6343a0acc787138e07ac6d78955068237ba091c02711b6186c00b83710eaa048a07ac0170232009c46d83710eaa268407a861b02471d3461a40f591b60dc46f28695002220444d1866b0c6a06045c3830d1b5e1e1c3a68f54802f04640138011002e03d46a189a281eb005c08c80270022204446d8fa3135219bc3a287431202077418f891c802f0464013801111b6005c7d1881102b21e2407a401782321e240138011102205646d782cb002e19bc3398f00802f1e246d7837105761d1448481af14d6005c00989570302048c492415986e20aec186833f06820cbc51582d303ba060402e81ed1211009e0138119803a25da013c8db0eaa0464013881108d20564186833f065e28ac0c081dd132607b63358637143a002c5c641dd86e20aec1698a2b0596234420e900682b3236c01387891b5e264c7d180f598722662013c01d1022236c1b882bb004e03d44cf89bd12fa05643c48469120a06bc00b8953168a24820acc75502331f3c5a740f59316236c1b88c42804f265400e8371057604bc30388771912009c4cf89c301ea1d0c07e40f59022225c0c786630a060b5a013c8db09da26a45a7878709da20a440883710eaa0aec16583470f9e153c1aa8743075a401c0ee8159170e0c7c480401d9052236c15d89f107622d9434a872115460854013801d0c3609ec0f6823901ea2694008860707a6267a07ac8db13e2007430d827b0e9a236c5b289f10d2a20a41d88721042a009c00e861b04f608e455183dd01ea186c40882bb05960d1c37b88c90a9e) (q (ReplayFast.packedGroup 6 0x1414215843707662fb46f983ed068233745e0877e886f3e243a78f8e84eb13f46118275132a311c36f8bb8870b2644032812509da186c27e85770cd60e1434a81ab085614146118caf04e90e162d582790ee61ddc2768577178a29b446c84bb107e156409387bb13da21043f0894d180206bc2858417090e10da0d7c03b01e20362092c5ab09da15dc42e8861107e237c3ac875d049a1564079855709161ddc3b98279024e12ec500406580ca06bc4c78125129a26442d584ed07ba15dc24788ed11d6236c43a87590eba155c2ac848b01e609344c989950f6e181c41887e7091a0ae41c2448f932216ac60089630ee60a2e3a78d2c824b26440d7898f0b5613b403285770c7a1254382812511be2364522883f0aae123c13d894d17b6300456b877704f21bbc25d86850f7e212c3f341258f0e19bc3ac82850d2a1d0c37881250e4a0a2c68e81d902fa1a4a24ac4950b5609143b98279094226642bb875d0eb2093437086c3149a255c49f8bdb17ba2802250c5ab0aee125427688df10c226644c9893505ae1a0448d834116b512562d584fd0aee030c2358245091f1ddc4a6874f183d091647588db048a2662235cd63167e0a120d7c4fd00221d444b1846b035e030c3a68d631a9506be03284fd00221d444b189350ed225344c88bd911be204c0d78caf11fd11ae4c984fd0ea2258c03289910aee23ac46d87590d4a11ac0488743147911ae00880c3133101964c884fd0aee123c24a898f0ea211ac1de88db15161d441de896300221d544a68977131a0b046718315061e246c0328934892b123c13ac2751299123e2bb88eb11b611ac222898e88d713f43ae80110ea23f840618ed4888b15dc2d589771c4e258c2bb88eb01d7236c075442d91d6236c3ae88ed068e0d3c65288010555000e2f481530005102e6ba897e87db1e1c65e419b865e340a084c7050bb613f45c489950b5615bc27686df0ee623fc48d88ed11d623bc4308b1d11b621d445f85050a0e06d45268d0700a22d1a07ec99b013e1e0421680fd07ba0e6c084840b0336165428885130ff21284263419b92c60ec43c089350e8e1d244cb8791033626543078d5d11d62a0c5dd419b8f021d1c4cb896307623e6c48d88651472264a084c39b133604244b1809f1df619e400d410981fa0e6c4b1836505760ec44cd8781013e102c0848efb0e9200842ca865f131e1d1c288873f0a2610ac186804d13260b4c40a880f1136291465f8cc9136904264c98963013e1d1c6b18749131e0fb458d82bb16be042447688eb0fce22ac27685550336269a1f6c7691df50e6e3a5899a81fb266c3a5899b12ee11ac1cd89930f021cfc19f830d12c6217c64a8b8f1df6197c3a4898f0e8e027c335849501fa25346b183bb133226544cb860f19fe123c23840fd89da269c4a78f3101fa11141f689a8892b10b42ca81ec8737266c4b1897708d6217c3a4898f0e8e10b404f839b0e6a13cc4d88efb192a160433584e08737266c4b1897708d6217c25b8b8f13261d244c7809f0e8e358c21685811a8613842da894d07761df447689310e92263c2da8581085a207c4358bfd14522bc42ca849507361442270c939136a26dc4a8891f136603d427044b793363d8c4bb446b90be186c3a487470f02027c2358efb0042325432f873f067e089a235c96313161d244c784ed013e1d1c3c08999126a265c15d8ff90a82246a10dca150f861a2434582c708de11ac10d89fc892b1e0477d85950ede18ac288442d8e92027c2168781169200fc77d865f105a2aec3a38226885b1e0439f8341061a2d2404f803f105a266455d874b0e9228e43a38963077a10b44c780ab079616d4640891a887328543e1855103350f2e4c289871296260c48c82c107d90e5e434886b149623b424a8b16864f146413c89ec83f71d340fd425980de0962180c4b713ed095e19780210286028453c85270a5e095c1e5830119c21be46ed42578142149c29785ad065e1d0451d8e7f161600d45d38c1708723bb41cb802504ae0c9a293ce990b1e114a28fc52717a1058e3038163164d142664d89e90b4e112c6e587728a071d0451c83410f19095648b83291446126c21e824683a706747a1825502fd071639d87410be2171c2e481ed006a0a1c0e98969038a0d120f9c28303e5140619b8741098719ac38d44578d3222b446f8c0b0a921d6213ecc7f1235084e22b8bbe841f1a9414e8c8c834306843ae41ed8a22130c289410d98aa0054086833280d319d40258ca9116a07b43a9806909fe0754428821f1d363422034c04b195222d40d4825d04ae01a41e88aa880d319d4034821f1745040e0d286790676083c109827d0cda345c581810289ff15b431a41ed8cd207b2120c319141108c611886930c9e328210ecd5f1aa2053a103c21d043617920cbc94d11fe26344c8881b12ed04d604f832904821e0c09a8207032d13a640f82ee87330e644c844e187760fb2159cd03056628e226dc07d1a52169c7bf44c38eda03ba116cc01174a2f420e6c8510392073469c80351c7614c208ac8630a25044e01a83cf1aa604540358113045a0d8208ac11500a6252423044b98652069c6bf44b38e9e258a0a1c531146229a429981431c5912a63c28a82894b22f445c8b1d148a148224dcba71b0112665ca8a9d1c91125e7dd80ee80df129c454806e8923) (ReplayFast.packedGroup 6 0x218445789ed0a161e4c20b89991d5e265a0b5c00309fa00440b5875112c619ac5178d5483fb1e2451f416b800613f4008866b145e05aa0e7c66b10a631640fe824a82d713f43a880030b023f844b1874d0022358c0b588eb059a16620b5c75511b6005c7a6412b8a8a04ac499893911ee24bc29c8408825704ac48188fd11f20ed45b7412b8ade017409584e7054e237c41e8950825725ec3d4894a824b263c2b78999024a237c3ac86a51362255c3d48908824b204c4358383024a16d4481891f12a2063c56641258ade1a943ac88d909da0b5c02a891f0f5223d2084c751131e15bc04b85b501d71d3c2354097927226c448f851d12f502462b7827311b229143aa837f063e16d416b84271229019615c83b5061e338a030cbd712ed00ee4a68995123632b44cb40058842258a001c00500ca3cf4002870500ca1d5427e89910aee25dc048898f0b56389c4b18097194e000c29e866111fe0ccc63d4003859616ac2bb80030eee09e428c8061110e17a466b83df0f7e310c3e5803a80c315dc07540038aee23ac478888b000500ee27688df11b2238c430883f1116141c2ac8b2d0af200ec03040f38ee61d3c71f4097926a025c4c8857712ee02444c785ab1c4e258c1bd828b1681025e4c8857712ee02444c785ab1c4e258c27680050e0a18f40798109088a1ddc13c8519075a04945b288d90e9e20fc377827b0aae1a14237846d012e387a093c2bd0f250496079863d00ca26442bb8091131e16ac27680050e0a24fc0928b2d110e221446d8b7f0ddd04962d584ed05da13f447b88d319160c1449c8c7b00fa0e5c67741098b5611143b940f3800a19bc03289910aee02444c785ab09da0bb478380f30daa1dcc5a08ac506f614f44698c4a81e70014337806509fa27fc13f8e428123001403289910aee13f400887510186258c51e8fe7089a07ea02aca45107e1ddc3b982790aae156409384bb078900164c8857700aa1e2c04881091066186c0798005133103ce02a878b021203ca002c98d000a24d2084c4fd00ca01540488109024a0e9463d8751131e04ac1978a8d00fa05ac6b181a18bc226320b5c06501220424672412b932219ac02a878b09fa01942bb809102120e943a8898f048a0a0463d863d05da2664139898d0ee609e446f88d911c629c4435888b0256093c3fa41258eaa04940a4c78d0e750496032832f0e8104263aa8331039e08243c68add0ce6073c6a38ce08123019404881090ce60a7a084c05500ca26443aa84fd0aee31ec08488ed11d6218446d87590eba0d8c727804d0a0e12b43a6870e8213015427e875518f6024403283290f16264408487770ee60eb436a8d6314d2114c1d381d50e9a1d5c4c785cf08f6116426b84d902d637fa084c329135a340c0228a69075a2a2c4c6409180aa1e2c04880f39a462662048c4fd002201944c887550aee23b44758aaf11b6068202ac0650eaa13f4048805501e61c7443340f380220ca43aa801515362a0c33e878d07f6380c6fa81a70c5a18bc106832909362a7454d874f042633842e984530a5e36ec118405580ca024419489910eaa13f42bb8bb511262e240798055131e0494541824502d61e342f384cd075a0fc43bc8e4f13321c240268a9080ab019444984fd17122ed44c885770e9a358c0928285159e238c4cc888b132623fc4cb814900a903ce032889301222ed44c885ab131e1d443a68963024a09ec6b18065132215dc27e8fe712ee0c1c21d409180ca2644079809111be218408488930e4e1d4477841098122236452288df10c203cc032899109fa00444c7899909da16ac0848b4b0d8d04263aa8252812303cc032875501220424129cc570f1a0cb4778409180ca26442bb8125050a1d3c0488962824b1d540cd8252821313f4008898f132204244cc40f380ca26443aa84fd01e604945da8011131e16ac4ca8999126a23fc36f8aa70b75049603287551126266440583170492264a079c0f31126092443340f391be218427e8bb500221c9a032c4fd132203cc4c7875112c600442bb8065018628f43a18fa91fc63f8460888df11b223946eb8c671026209c3d3823509823852032c4fd00ca2644079898f0e9a1d444b180110cd615dc3aa8d63024a3bcc5cb843a824b13f4032899101e6263c3a68d63002219ac3a88963024a15dc2158265147a3d9479a88df11b22184522850d13ea3ab447c4265932209d43c585a709fa0194079898f0e9a358c008866b0eaa280c3a889630e3a2f1c0e382cf08822b6422e84830ac63e9401a82651a9616cc2d8857711d6236c3ac875d183a0934500427589fa01944c880f3131e1d346b180110cd61d444b181250eaa15dc3008b4111da23ac1b1837110c2236c7af87591fbe3bcc19b82e508563802092cc2304922f9451e40f380ca26443aa84fd0aee13b409280f30cd62b141c28503184503ce4c88577024a23ac46d87590b5613b443a855709161d74126855901e6019430d8275070a04944768b1d10c223ac4c885ab09da1514032875509fa15dc2828c23049225344ca89991236176c36f84191a790e1609288ed10c223ac2768065132215dc27e87550cea0e142828c23049232bc5f28354870b15dc46d87590b5613b443a855709161d74126855901e6186c13ac41719a904964c885ab09da151403284fd0aee04941c2877304ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc5db8b73008a1d040e3805d05be0b6c052898f09da15bc067874f12c60ef44a682c119c6236c03040cf8eaa1d4c072853107d6169c42480cf06be15645e5887b11d6238c5aa8ffe81cb0d4471d8cd9014f38cc1438360814b19ac3a68a7d0b82210a022c98d0136013c02d8bb7000a1c745b984eb008a263c3a8874d12c60ef46b18baf129a23b447582c1103e236c3f38be31b86235430b861519bd011604d804f00b62edc689866b09fa1c745e382cf16e6011204dc04f09fa001404d8bb7133200444c7856f12ee029c2da8e2712c60294475874f1f1102962b788db16aa0292053c0030136001401f898c8137013c1948d03000a26644bb84fd0022263c2b7809b11b62d545eb8963014b1d3c4cb409b809e001438e85db0ff6228447589950dbe1dd45af83ad12c6114c0d8809b1602047a04dc04f09fa0ca46fa8181000a176c0fa405b92ee00144cc84fd0022263c2b7804f000a1c74033874f12c62f5c1b58fe711ca1b7c3d3896e808b13f40278bc7000a1c74276856f158a09bc36a8d6316ce0764019874f1566258c1de81ab197e1a544bd83a112a100160018237009e2de402780030f0a2e441bb8a83000a1d3c2af40058006013c1bb87851506001402284e3006a046c02d881f1722080a02dc00306ee13f4008898f0ade1d5446f88ed1c82310c142824d0e9e258c1de80a7055616641ba8a730d5e1bb45004005808a013c00183770f0a2a0c27e8011131e2aec5c880a51a26157c04d805b11be1d3c0028c42814b02942e48602814b00d42e38298808b013c5bc802f0066013c00183770f0a2aec0228a83014a169c2978c2b0a61029621a84fd0022263c2b784ed11d6236c43a82850ab21d3c2168962808b00bc0198003009e1e1455d8b9109fa03941948ba9014a0112072c003009e1e1455d8d1309fa0ddc008898f1722026c001804f06ee1e1427e8011131e2aec02d88ed01ca023480040e589da26544bb82711319016e4c7856f09da218443585070a0a0e0c47f861d0d62014402d87e7129a0b0c3ed409b8ade13b47208a9111be2264430886b0a0a0e0c47f84310866014402d891b030a265202ec5c71d7d013e04d8993126a0494084804f00061e146c4805d0136056c46f88131236063c47f80e5192a25da0adc98f0ade0a145a784b2824b042402780030f0a362402e809b09fa00443a8866f1872258c0fe830d0e9a3f8413d8ec911be204c49a84fd057607740ad410981360424567804f000626644c986a5192a037a084c04f01361d54084405d809e026c3aa800318ae1e1402e8109976a219a02ec003009e315c3c2803f1332325404d81090749013e001804f0f12311c001804f0f12026c3aa805d024a2994433412580ba000c027878907ba026c3aa84fd0bb22b3c49a801b12c61d444c781250ade29744cc867d0e9e09ec4a6846b1ac62a642d385b90b6e10ec26c8ebf17d20f042fd87bb0b46215c24184de80bb013c3a1893100ba263c04d8003039e237c0d484ed0fce11244a641cf8136013c001874300ba263c2768e41188609340e78377126a285c4c9894d05721f9c3e187c10e6e23b444a88a5104a297c48d8acb132a1bac59341cf8006026c0d4c37702570e744ca405d89fa000c1bb8010809f000c027878500ba25b2048c74d131d0176001804f0f0a1d5427e837715da00444c7856f06a9013e49a809b0eaa13f4001899900ba00fc0958751131e013c04888d9068629145ad8335096904ae001809b126a017401f875509fa258c1d28017068623ac5ad8c0500220cd202ec4fd133208d409580110ea2258c5c783bd002e2074475805d05e227d40e7801a80bb255c47c86a500ba1e52095c75509fa263c02781a90255073e36a81b11c9506a646d897702d701944a640e38f0a25b204dc00302d6263c2b78213046208dc01f809b0b02266411a81a901c6358c0ae88d9148a1bf41068c8e81c706a41098231000608dc01f809b0b0208d433c816b131e15bc071874f0c6a258c7f18b8f077a06040fb88db19c624ba0d4c003046208dc10984fd013616044cc8bef0b4a19e401f816b131e295452781cf04961b54329818103520c7471d8a26835308d42b784fd02ba06a4497820911f106a646c8a4511be204c11a8775076a323c15c8ef682bb2d5417e409b8462000c11b803f0426026c6a183451a05026e00182310eaa13f40b5898f042608dc01f84110e9e358c12285a70a62176c2b7899901361e2478b815d15323cdc05184d90bf60f3456c8cc5035218e2122c5db0ade3e2420a84248463000c11b8231042605ac4c7856f0eaa000c39d87410f1204ac1a183548463084c0b5898f0ade000c3aa865f0cd619e41228231145211a41aa4245931e15bc3aa8003123e0dfc3c48c4712a20fbc2074231933200544c7856f0eaa000c49a89950dbe233c2f088ff06aa01f45644213926a000c10982310cea05ac4c78999192a25dc27388d9148a26345718c6c8463084c33c867502d6263c0018c95007e29fc49a89770cea266427388e50f4e238445f88df102619e433a865f04621d3c6b18245053a2df2122c20911e908c64b18a971af623d2109c16b131e24d40018a2f03fa1d041868c551b62006c4b1874f1ac6083647f82098ade13b402e897706f6139c0aa8dd71682237c4708733057e0af41db83b90b6e) (ReplayFast.packedGroup 6 0x18c19380d108de060c3c9404380862652058c0b1197d055627685ab126a1f7447f41518dbe06820a6c04f1335051e32f873d06622b3a01ec6091d06286c311854d08de05c4238823d055a201201cc03d0071049e26e8218824b067c4b482e30f8a3a0208fc45d0699046e3a7825082130c8c670840714f204cc57b40f181e20d8207dc4cb090103c6143823281db0db45ca80e681cb09640f640e38e82366c28a82df0c6d036673e834b190d018e5b28a9300c5033e1bd8e2916821b9c067406386f62a540fb82d90e6a0af42ac8557168203c425d80ce800b001407e401992ee017c3b982cb00f228f44b18a7f131e1d3c6768b6511c6222c3b98777077209e40018d3f01c6000400c8151060217aa000c3270f921f845b288e31116236441f88df10261ddc1dc827906f6033c00082bd01b20b4c168855b00c6061c22340e39bd21b9c4ec40cf96ca236441f8777077209e41bd83270f7e1f8434f8559035e055415f80d880f3017c3aa897706f60b2c001859d0cc20c3406780e30b4e1e2c29785311b3607b4211807d094e15945bb84430c8619e403c849281c7000c02f897706f6033c07188ed11d6204c46d8b650aca144c0268db71299038e4bb8aad1299033e0088901129e134c6f5408d914223ac29040798ea209aa030c8a5163a23bc22b8f8880bf00144bb40458c1e169c2dc85b708ae14bc58e87e70896192c27c84fb1419001602782cb0eaa001403089d1008a07844ac83c907fe276c02686a50fee16fc02f807d0b4e14c460d404580c20014022804f05961d344c7807912c63f0400b88eb197e26cc01087851b121cfc464830d102603ea03cc74f00890186022800500f201843c2873f061a1d3406784b3131e0ec400b82bb11d635d465f808d15ea247a067c0610f0a013c0678c57008a00141658d9b09ca22a43a7852f12c6169c00b8392819f01e4030804f0f0a1cfc16580e3019e0d242b282b4819f013c02280610596038c067898f00f200143aa894d05720ed402d8565063e0fe41bf40cf8f0a1cec57e8dc70d7102c651b8bd480f30f24030c00510650116002804f0eaa09ec4f888d9148a01141e480538b8a3e240108334808b014c002827b13e2237c44c804480a7001413d89f111be2744029892715961772029c005009e0b2c0298785161a362407140538b8a263c13d89f111b229143aa8d631a3201460108822800b0dec0278237000a078c1248c5517de01846b1805300a2276c146895880c319e43f4815880a3001462a8249046e0dec030890f12ba398c028406186f608dc00281e3049231545f780530c1e358c16582350d323c2c14685e311be238446c88e511f2258c40988af148a1e9c73381470ea2302c3bd88b7131e11bc23685510a9227b40938e1e80a71cbc7c0890d00a31e8437e4005809e08dc1bd85d90596018403c801b12c61d444c7874f1ac6014405880cf12520c6c14e8665000a20ac355805311d623bc47988db10ea22fc3d3815d0e2a36845b6857307720edc3cd87b314021f943f585b70962055c4768813163a06d434f855d1cce0362029c5190252346445b8773140226d42d380ed0a26326c0298530819f3c2c2fa88df11b22c745228d19019e247a058c2371331014611b8d630036258c3a8898f06f615947298b651bae2d0411d88df11c2236447283b9076e169c2da85b7163a22fc4578a450f4e01444f68803016226dc4ef80cf8bb61482058c0b1123e24a429786990c1e349422582210c9502c61bd831b053a17d458f83e9136a1aac64d87af029a243203cc23713b6249c04d89630e9e01e204dc017164501e66b189d90d32176c64f4061809e08dc00d89630ea201844ed89271e2225641ff8d6f0d75018602782370036258c1bd82cb0eaa263c030856516ca2aac46d85b506fe01944ae874f00cd018600d896300b62574679891480b7349c1ff40518a3204a43dd404f8006262a022c9931666246a002c29b15bd000e002804f10be000a002c005009e1d5427e8003008a016c01f8051131e00443a88a7d0b8235cc4b1852f1d7e2b3c3a6845b1ac6018404d88df11da3c944fa83630a6a2e9c72787d700f1026e03e804f09fa226440f8eb90302367418683290fa5018613d8acf13021dc44ea4051800a000c02d803f008a018446f88e111ca218445f87a7132625dc002804f000620cc6b98acf0bb223fc4cc891b0d4a0a741908bb30e2e14fc37186e100a210cc26f885710b21eec3d883b91c790146190829d0ade13b4282850b1b3201440588cf107ce0a5416b40618ade001402282850e9e3b5202dc98d000a266402d804500c2026c4c78751198d026e00287550b6a264c43382d7176a246a030c0451326011427e86a50136263c3a881fb008a0014567805b12c61d34030409b85ba32fa030c04f065200146b187750bc623ac550898480b7011402784fd00b6018419e809b00222d6c4a6875112c600140678981124a37b441b8a45083609ba067c97706d6097c60440a592f626c44a8891f06d60c54107409b8136263201cc03905e5026e4c7856f000a16d4235874f070d01866898061131e26344a68a771d8e1ed2030c05b00060114002875112c60ef43a6827b1ac6171422885e316e613ac383405b800a2662022c0051332013c04d805b0cd613f43aa80050e3a2f1c167824b034e)) (q (ReplayFast.packedGroup 6 0x2be208fc74f00ee217c1bb8001200623ac46d811f01a201dc42f8377000201ac206874f19fa19ac23b8ecd038a37f208fc74b13363bbc000807701a2217c1bb8021051e29d43a78ddb023e04f469a8512823f0344035800106c207cc288865d1eea2aca08dc919130e3094683882e81e31c4c1f384d9028a17f206ec5a70b6a033e4c6808f81a201dc1bb800100d61034298852f0042245c1a8866b144604ec064838d02bd01de3a5899b01a21d3c03b85ad066e08e46b18751131e023c053cad71321023e34a827b0cd625aa03bc991018a1d2c4cd800100da1d3c2d59003056623ac13d809680d735cc035833f16b501ae3a580a701a219cc5ab874f0002004c03583770042072c0e681590956010602086d280d70344339873b00021e3403b808f158e1d443868bf5006a10f47c2806b03920664753885280d701ac06e40c58ea2263a053c74b01a22d5c00082350ce61d3c4a6811b06ee358c3a8809d11da207c053815900261c8c51180410362033c15c893911ee084462f40a78002046c3a780d106ee358c3a8809d11d6236c3a5899b04f61d6c1b182850aca23b4435881f131e2d5c11a8673129a144c288804d1aa602bc27985b501e2391c05384230caa031426740f1806200bc6b88701089606c429580cf010a2c3a053c67301e200cc05340f186ee19cc3a780010e020f640e480f10046110a08ec8df103e000411a894d1a82033c15c8c8e82372d5c085c00107322532083c1570c1210e444a40fb809e03f2079c42f13d903ae4bc856712fd033e43e82f508c625ea062c4d5099217f2057c3fd12f5018e279886f0a49014e153897680031d440004019822e0eaa000c39b131e0344029800100320cbc1e38e75151a046c0d8806307da1d3c5f785db015e05f406780c50142366c21f838b06c2001c06fc1070216144a067c32f1cea06c41e3832d018b26643c58f8912c223b447584f3163a2f2c2b58fb4815f006419780d100c600040298a8d1cea1d3c5f7811b078e1d5405781db006600bc062832d0eae119421e8cfd085212745fa40c5818a11f46cd40c59a1639241b08f91071207a2057c28306ba08cc0ed801f05520924099816680c700641768b9d0002014c3aa898f023a22042b580ea803300643aa80530002263c068874f00c6198403d85ab131e09ec04b88eb1a89025e46d8bc480f72c6c13d89c71396272449180698cc6060a031c27b131e018c47588db178a2642031c78b1a8900663a7875500a6000400c878d168a265402ec997131e176c02e85ab1f1223bc45f891b12ee2fcc4cc405d939a25fc4e589c912461a645f98479094a26ba00cc0531322263c2b586751536006447588db07e624d200cc6751536263c2d5856b1b62000400c80f28003014c3aa80d1000219ac783819b00ba16f4031835903aa05e421e80690da201ac00682ff1895018e068866b0e9e023c07d8f07023e087c1738d0900d20754362826d00f603c202ec75502910006029898f01a2031402e800106560cbc1e38e7504722b3c3a78d630e82194402a89cd138e272c7ad88951136225c5228a1511c222ec68c8aeb0eb23c9438889af042a15941b1829105d234442894055978a237c4cc88991e52265a000c74f131e014c062805d0eaa048c471888b11b220fc52288df1026226406880970cde36c45da8a7f09fa0bb41a380df0f161dcc000893d138e248c4bf8907135e272c1bd818f03de13cc65f86e70c121ba4031862700b20c9c0578571082e062a000c83f148a29fc2b5800112f613cc02a40018ad6000447b8b2b127100062b58063019e24944d889d309e60002067c56b031e062449488f5123e033c29d814e82472f143ad893d06f625fa06fc66f023e037c50c86f51a12194c291411f8cde1d041e883cf05f6047c01a40df8cde31a410f865703aa01ec09184430046037a091c0d10a222fd409680df97d603c204bc75500a60174062878d028e2ed406f405d80a61d5419485bd02363062029c98f01a232540298097176a0ddc02e8981018a24944ea81230652339c01089b111ce1d3c6b14123976a2604062893f13e2238445f874f13aa24944c0829d13a6358c5678c0e80bb034464a875506ee2ed43358d031b622a6c3a7805d06b2075c0ea82fb02f210f409185130aca2664089c98d0226265a091cd53024601ac05c863482472f7c1528360817322d405c8360822716d45e6405d81a219ac54d8db11686017452a8a4f0f56044c2c787f30616074c5d34097992a263c02f809718aa08dc2ed81231266250467a894512261d3c14e8e4512861c4425284908247034419481231ca62b4c32080751445048e01184b8812f325402f80530eaa24fc254886680a7034464a8755131e186c3a7827b012e017c58d815d06620f243a08d050cbe048c029415d8e9e03444c78097192a017c0ae84a91269060e5c5808c82bb034464a874f012e017c30d875502b9025e30d8c95176a0ddc0c18185030e025c4bd41879ac6186c13d85b51a3211ac47688eb0aca226446d85110eb610ac1b189ab16b9025e6b1861b04f626dc48f89b51766025c45d8329154106161bb80208307186c5674123948a048a0aecd050cfa2a6a0adcd1911d623bc46d88bf13e23a120abcd37180503463a5814c80032f345b2837b063623645a08a45107e1b9c00085590aae) (q (ReplayFast.packedGroup 6 0x1a2c313810102e21fba012c00b013e266c00c801f0e9e001c13d800d000200240f08f110876159453081ec8033007c00587870031007e3a780070016027c4cd827b000600340008009163625343a88cdb133e269c4d2891d13462b5c3318b2717322684450885f032224da00cc00b000e00340008c4701c9002e3a58007001a266c00187d5000e0084003801901890026003874f01a20c24004800b003b08044c780198e9e358c4cd827b001a2b5c440400b800e0344004874f0612266c13d80010e86319c63e8235005a0312004c3c90041001e3a5899b0006262c003800b087a33f45478515009a006415b8249192219d4004801f0e96007200fc0230956121200ec249056e1594006874f133616841ca8341006d00660038cfd0aca10f428a8a8f0e9e00046ec874b06d2266c3a88d63003234d472c85a7182e174c01a8e53044a0e340d383611ece1a5471a4019800e10f40068a8f0a2a376407187510e9633f4005874f005e0f5400c8531144e04f400e4019805e00c43a88a8f06d21d2c28a874f00020d440998141003200762d0812d095608cc31c82e106c1006672984a30e72091a003c00d000200640038845081a1aa405180310282118429740078032003400080071b3603bc24b80a2800f006400e819d1ed608a43a88007001a000412481df051200cc017836108c2098429786350ba619d4004401d803e00643a8898f0e96266c00680010e9e25340128a23087e15f425586390a22013431981810332159433a8d631332007415c803d0d3224a44e583110b560b5452d8f88807b2b5c71a89cb008a272200ece45003900de0068001129a014c055401f80321d444c7874b1336003400080070e9e007c54780ef092e028c124888900e2005428987f30aca044423e80cd061a0d04364836102f600b434a86350cea019c4cc402d801a00043a7894d003a02fc4bb401d9c7e1d9a00cc007001a1d3c000801900fa397c7c88e3b0a2a144c00e801f0b22166c08b8597131e266c23e803304660d841d683d90b5a1584016873b07ee1d02016c00d00021d3c4a6865f0cea358c3ba88ed103e2c747a48ad71c8a0ae407a82f2803b00647c8857d004a090c00c8f910afa1d444c785130aca145471d8e5f00fa00dc003800d0002007401e865f0cea18bc315874b13360e7c262802d008f017c49a402d801a00044cd874f1ac6009411d894d0f120e2c568873f1a7200d4186852f07ea12bc2258361042a00b472280470d32276449481bb114d011e4ef89db12562234583402d8e7e0c344cd80470002253415c83dd0e9e358c0068e3508761d642dc83c111be238446c802d1026207c58e88bf115e291440682f50092277c58389da80931c440db81bb036607944ec890b0d1a01642f240478e9e358c00689431282183c34588ab011900f63a08473068a29741cf401d8a261594006874f0002253418486790ac2266c1cf805f145e38fc1088e450875006600686a8800f0034003804700921622003c0df0ea204e4003813d0a61003600080d100d600f400e86950032015433581ab0c6a10fc21e88b500ee024c1b0800d1e86279456a8512801b0064035803d003a1a5402a80d10cd618d445a8001035610f403b809306c21d2c39d8751001a023a049c85107aa38ca047c139008e14c41cf85f10a2501de27f835908ea076202ac01d0e9e015200cc01d0e9e006402ac27b0735006600e8695007a034433581ab0c6a10fc1c7825d07160e4400c8512803b1d3c03b874b13361d4400e8d63014e263a00ec09f00d6034402a80150cd601dc01e800116f6023c42882a30a460c0c049801d0ba604dc09e8c790172287a047c0d100aa19ac035803d00022dec54280c1087a263c04f899b002a01dc1ac8475036207cc0ec87e309fe287c38c8c5908be00c436480a9011e31e4082810f06c1023e3c5811d02450156062805516f6000401e8055011e19bc03583450e81023e01e8055013e023c337806b000232bc1aa408f8a8a015404f899b0cde01dc01e806b000225345fc856b127a248c15c818f0622023c657897f076a291a047c54500ee015404f899b17f200f42b5893d00d6248c0c78001129a0ae43b18b7b12fd0156062874f00ee00f40358001129a1d2c4cd8055159e272c4e6893d1246271c7ad82b9020d01de3a8898f000225343a780d106ee358c3a580fd007a01ac03b866b1a86340c1868345001226641ac809d022606c447685650ae215cc409881f0a26013405784f3126a0ae46f08ddd05aa1f9c48c8985010e18545b440778ea21d3c0688377007a01ac000818500ee197c11340778ea2263c000874f06ee358c07e803d00d6297404e8e8b133223b40ad8899126624646698984807b03443a7874b133601dc047803d0189023e34a827b0cd6032201ec5450002253403b806b01a2103442f8b730e960ddc3a78d6313360b2c1a380dd200623b447588ef11e6207c46d88bf0f4e38d42b285710ae6047c04780cf007a19ac6818cfd019231840b481b10c6e10fc369875b047620bc1da82f7010a266447a829d01e100f603b8377133200044a68077068e1d3c03582cb0e96266c068837710be358c06e900311d6236c47788bf1c6a15c42b9811b076a23b444c8acf0a8a159408f88f30f4e22ac2068b7301e22c64385803d1251046e4c289810236) (ReplayFast.packedGroup 6 0x29141338c49197e024400540058062001400e898f052600cc54d891f006e26da002c977006200044b180fd133200b448f8913000a005c0b5400581fa1d54000891f122600cc0028b430cd6293c428858f006a195c37d8752805b00044b180fd12ee026c49a401d8a8a00044b180fd12ee0dac1d88031056e00740168a9b123e26dc481866b053a0c844d983e3007b1b7c7ee401d80620adc2a2800101fa1d545b9803d136e00743a9403d806200044b1894d05820adc5b980fd12ee0dac1d88037123e007467183a3125100de0008963129a245c1608031056e2dcc07e897706d6205c61f88370c7626cc522866b16be1afc6b1403385261d041e1843f0b0e33f43fb8001007e17043a68404805b00fc07e87550002245c5118023098a00b43a9403192ee266401980210002258c07e83b106d600c44c78037123e083c4d8403786d60ec42da8cbf1c5223cc35287a71dc100c6000896301fa00cc4cc836b076200843aa87f7009a1d3413d86cf0bda2bf4105802f15360cf44a68031014900ce4cc8977004203f43aa800112c60ec41b58033123e24947ac859f0bc6106c05b40338002258c07e836b07620c343a0867d159e008418a8321053a25341d280951212240c3528e0b0b3e358c2da8090806300cc01888f5124a0bbc0458c08806723f44c082ef0d4a340440e4031841e37b448484e9107500be4898933127e0ec4107402581fa1d5402f8d04803b00740008963004200fc01289171446008c262802d0d7e3d2c4a6866b01de0b040f684db0e7204c2016c9171446069c5a183291536340c233816504aa0abc115817f0bfa074469c402580020e9200ec0fd06ee1e1402f8019129a2a0c49a40198f0a1cfc517865f079208dc1bb800112c603f417682c10776338c00388db0aca164c7f1840d0132112c652800112c60b043aa87ff0556361448c86070376191c120400d85da00044b1800d16e6103451e400d813e266c000896307760b041768ce3002e00342068913126624f41928090801b027c000896305820eec67188db0c760bb40f685651b0a25dc04f899b0002258c709899080131cfc39d882d0676001c33c806f1b35001e2898511017a07b2000c007131a002448d800d132a00940168787188e23fc000894d037600741888019057200343a7808505ea207c4768d2d1609006600c8990805b001c00c878b00120034000874f1f1223b458e8999005a27241c08f48805b031400c874b13361d3c003800d0f163e2447588db04c6265a004c009005a266c4bb833f14a100b6004800d0eaa25dc2b0874310cd006600e800d01fa017c3c48ff90ea2003407e801d00be297432f8001000e1d3c4a6898f005e26cc49384f300322c6c13d897313a100660068007005e306c07e801d00be2974016874f0002253433a8d63003100be4c7800d01fa007402f80fb14ba197c003874f0002253401784f3136a247c795816318b626c433a8061136d00be00680fd003a017c52e865f0002253415c874f005e2c6c3e088a5132e316c48d402f931e003407e801d00be297432f802d0002253415c80070e9e19d46b1891b07ca1e7c2da860f136900b600e80fd001a11a402f401d803a3ccc012401d803a00945bc8934804b00244bb401d801225dc3a5874f126a288401281a5003900963a78007001a266c3c580031ac600044a6898b081a006648d89950bb60f6a004c0090032319c003802507ba042a004c74f0012186c00680011889009600c80090c360f74006874f00020f242af401993320064004874b025e266a00fc09f02990026004839a803300344ca4009800225341da83dd003223b4475881f11b60024027801f11ba1d3c13d8001129a0ed41ee8007001a25047228237127a0ce4124891316621124504401f87ba00044a683b5003223b4004804f0e9e09ec15b800d002607c400f8d630bb6009200fc0010e9e002413d83dd129a013c15b8007046e0e62004c99307ba00044a683b5003223ac46d89f1003e00244768935004b2c7440f8001129a0ed4006871d0806265200fc00d0e9e358c76d823719da025c0624019801a0004003874f0dfa1dd45f68edb046e1e2a005c9d3056e2432004c8eb11b6000c000894d076a0034003874f0eb21d6c080837d00121d4466d899f134e26747738a530ae211bc55282ad0f65002647588db0eb61d641b1856513e20f7449a865f0e761d04006833b0f46002467e85db08ee36a403a83688013001c006874f000225344d8897112121e140744007801a1d3c000894d000e0024005809f133609ec00c801f13023b6c76583b50cbe10ec517875117f1007e0038009001a2b2c004874f001600340128fc50002253400c802d13060c544ec86e70dd23c4404f800703c2266c00f827b16362e2c40e883911d6338c738829717da0b142d385310a5e01f417b802f113623843ac85650a2614445308878805f188c31081e507ce03e409080f2805b00243a7800b001a00947e28019003e001c04f899b04f6000458d894d0dca06ec33189851f022e2c18a881d11d60bdc5d28ffe804b006400f874f000e002c04f899b04f600240068b1b004a00b44c28069123100b6012800b013e266c00f874f000e09ec006800100122c6c4a683b51b8a2cdc21d877514a6159447688eb0912144402d889911b622ac215875b180e)))) (q (q (ReplayFast.packedGroup 6 0x167201fc025007a17fc4c785ab000a00044b1820503fe00fc04f80438096266a01fc025133226344c58043132500b6002803f0e9a30b43a380050002258c4cd802d00971f3c0018e2712f100fe01e8be5000e19f201ec03d007e027c3a38d62807f00f401f866b17ca1d240258025131e16ac611877311e2222c5e1898a809719ac00087470e761d9436e403f807a027c4cc803f004a00044b1805100962f945ab88930cbe25344fa88eb11de21d445f827d0d821d344c7898b0ace16ac2768057091a357c4c980d70c1a1a9a025c03d00a601543a4898f013e0094000804b12c5015601e8749131e01440128c230002258c5da894d12ee27d42d588f1111608bc5de81530ace2402029c7470079014601e87470002258c01e803f0612027c0128749131e012e2d5804b11722914426897680972b3c360827c80831a2c1038688807f00fc4c6403d807a00140d680410cd600f4000899b000a012c0288ed50aca014c3a686bc80a719ac288874d1e5d0146000896311b2291420d8bae80970004012898f0ad616ac1c34041807a0102024c99b0006001400089631f622592020c005029100fe01f814d013e266428d803f000a012475d800112c601044c780250b5e35cc4c58567177a221c44788750f4e015c47f891b01b225da024c03f000a146c63d809f13320cf40208281131e00942d7800112c601244a683bd175a123405887b511da23ac478841f089601f40438089103e20a4445822f028a012c32c81b11c0e1d1c6b884af12ee0f8402884dd0ad212f2028c2c117620d4c0bb8797042e034a025c6730385012604f8747007e001428d8c7b067a0004020898f1ac6178403e8a3114d218640eb83d7002a3b5a020c749007e030c02080051831010600280250b5e146c0008963061a0cec19e83291d7625341de8bad0582147c47688f111e602cc042808910c2207c435888b0f4e13ac65a88fd133223d407b848d0aea39c440b841f06ce063201fc03f0092010428d874d000a00044b182010e923c346b1899b017623ac4778acf11b622fc13e8da7130d01260208001008e146c0028963009619ac3a4899b0f1a3e340cb40418082263c00080250b5e258c3a3899b0ad6389c4bb404180020104023c095080101060128041008b14ec47f4041931e146c0228041176a0ca42de89ad11962e5420988ff13262b3c6b180250002258c4bb89971332054c279869704fa22f445d88c310d622ac44585a9173e01fc50d4041808a263c01285af0a3600044b1894d09de23fc27980b500822612022c98f09e600942d7804b1ac601144a68be7004a16bc63740458096358c335804514d201f42f0404580020eb40ba80b1089635c2020c4f30c122bca01fc09f007b01b44cd40378cd6318409f8358806b0014184859c8067005c4754031807a35ea016c00508fd0096002899080433b7c1df401991fe00044b183b11cf900360008963058218ea003c015000a00044b1809f1336000c00c8675001a260c4e489a5124e1d041868fc10042253400382c10aca18ec5c18e13128209dc4854021800a00044b1810d1536250477a80171071003600c8675000a00044b1800d153628f2006c00512ee0084491800112c6006404f899b009e0ec433a8741061a253473082c1001a33ac5314021803219d43a0800112c60014010833d1479008600089630032027c4cd804f07620dac33a8741061a001401088f502a62bfc58488391252005c006894d1536244a010c09f1336013c00c86750002258c1d88741061a001451e8329129a0b0400681bb0c763f543728a628033027c4cd80031316265404f8015000a006413b8acb0002258c4cd8021004a20e4475808d1faa1d344c7802d025200c4491897f120e102c4f5836b076214642d386910a5e120c4548bf4806300044b1802b94ae25da012c001198e236c00a800504ee2b2c00089631336009433f874d0286263c050802d005615ac628402b8002258c3038b8b0d5e236c1b98897131e20a4002892312fe388c0dc836b034615942b988090a221ebc215847d0c4a12bc01587bb01aa0d5a016c981138e2494484885b1e3500960008963000a01ec13d8b1b1716260449289091e3a274a010c09f002a001400c8277159600044b1899b129a2dcc16083bd001a338c13d8ecb16362e2a00cc00500170004778400581f600044b1800506ee1e141e4873b0e7e0c3400584a9067a25341de8019003a207c4768bad0b4e079c1f7401d8002258c4a682c1100e2f446598fb6801703f40028377008d0016002800b003a03f40008963004231545c783bd129a092411a802d19c6005c49a4021800a002c00e8001004a2ed45ad8b57129a0ef41868021005b03f40008fe10eaa258c4bd8939120602bc00b87d9015a2d4a00ec0fd0eaa35cc38e8050801703f43aa800500161c746b988668017001407e800112c6002c0128bb516b62d5c4a683bd171e0c3400e874d0b89002e00280fd0002258c62a8249129a0ef45c78235001600764c78cbf11da23ac40f8017141623da005cc55129a092433c80fd0eaa0f0c21f80130e9a358c53181b100820562002c00112c6006c49a800512ee00c448d8999056e00044b180fd06d60ec414e800b15360a4c4c78cbf11e61e9c1f1832111fd002e000896301fa0dac1d8861b129a205c41d8837103e) (ReplayFast.packedGroup 6 0x3fc49a86df002e23ac58240078b5e00140008963129a001c7b08c4713361e1c1dd877711d6005c49a8047081a01cc4334007929a001c48d88ff010a0c64000851f12c5001e0008963058216bc0028743008a23fc4cc8085000e263c3a4899b07761ddc29488ed11d6207c43588db10520be429284f709ea15ec60e87df108e0dbc0de817308aa0d6c01480da800f00044b180810b5100164bb801f129a0064000896306ca0094002883b11be23b45748a571aea177c3ae8ca3131d0016004898d0032003400f894d061e00044b1836510262e1c0c483af103e001c5c782d3007221f4012800b03c6002400285af00662b0447588f30f4e0de4009801109fa2bec27a860b1865004e00f894d00320c3c0008963004a0d9456088f30f4e2ba40a28813103e001c5c78bd100fa0b4c026800b0686031a006c993001a002400e400d803e001c000800d00160024002824912cd003600f894d004a0064187800112c60d941d7800b03c6001c5c785af1582147c47688eb11e602240438b251052005c3d3826906a6266c0b982490e92263c279804510d60032008cac111e61e9c187836504d223b4435851f010e02241d780351d7613ac006c1bf0381002600380050002258c51e80130012003431e8011003e19e42788f350055004e0008009001a18f4008898f003e001c5c780250b563014476812b0f221f9a006c995001625dc00389350002258c012801f00120ef45ab81f9131500264bb801f0026001400a863d001a0c243c68008801b00044b1801f129a005431e800700262cc4055800d06ca3cfc4cc4015932a0064016861b0a36007c0038005147219ac428852308b600bc4c7803113360c242398ab1022a00542878ba10b361dac7a187b8806300044b1801f129a0c3c1b283af000e2e3c0098025002e15ac5d58b29103a20e41538a950d1e26640a588171c7a05c40b7819501c21fb43e887c6805f004c00286fe805b00640038001003e2e3c4a6896306ca0c3c4ca802f05a60134016402f803e25340008963101e29144fc822c805b007c4a6857d0a2a110c22d8c290a5e01f42d384d08043005c671401f805e009427e80210022263c2b3801f000e0014016833302a900b600f802f0042000c4cd801309e200b44cc89950dbe14244c9402d803e0cc401080130059008600f8893176a00bc001899b0e92263c0038935004a159c276800714fe00044b18977057613f46118365004100be01d8031132a001400f8013000e00940008963176a224c53f803d13361e347f08a39005e005c41c88c502c2235c48c403d803e004c4498bb5000e1d243a38d63126a00944c785ab12ee004c012800112c6058463a884c8077004c4cc4031800a262c0188661000e00c431e803b0002266c00980051df900ee00380050002258c62a8a3c8063007c00980070002258c184893512ee2664018891a806b25e44ce890106ca00ca00fc007003e24d2019c3b118ed007e00089630576007c0058013000a00cc41682490f1a1d244c7898d198e0fe44c940338002258c01288ff12ee26346638fac803f002c5da89948033001c49a40138002258c0038005147a001404f899b000600044b18007004a004c49b8979002e0ec441c88eb1ace35d454585a70f16019468d401380262ed40098b570002027c4cd826b0031004e000809f1336001c012800b18ce004c4a68b8f046a006431d80791c2900660038025000a00044b1878b067200cc5d64013800a1982005c0050016001e003809f1336004c0274007800e2f9401e80190cbe004c008898f003e001c4cc80050002258c4ca89970f2200ec1998c7b02da01f40a840198cf200f400980110f22007c58d898f000e00140008963007e21c42ea4013800e0014111801505d60462003c03d000e0cec0098019005b00d4021401998fa001a009c0070026007c01e800112c6007400c809f1336096c13d8e2912ed006600f803d000e00946b18977005a263c020899511fe26644c9898d10ce1b04708853b00310106003833b002619e41b68102805b0cec07f8200803b00143c540199636078c165800112c616bc279886d18ba113c47f8997132608742798019058e0b243cc821b0fe2225445c86230d36064a00cc4f300c61f9c04188ad0081001e01e801f00320074003800500021e2c0288fcc803b00644cd801f007a0094002800112c6358c3c6802d003a1cfc541830d129a0ef41608a63079618ec0dd8e1311e90076016800500321e3401e80011336007c00e832900ba3e3439581e6805b00f44ca4019803e027c6b180250002258c4bb8b5f11e626643d38019123500ae4cd804900062f3a00fc02b003e00f4015802d008700444c78025000a00044b180430b56308c2b380eb12020ec40a9822f15121dda021c0250022263c2d58c23000233e402188f0803b00143c5801c80571d1c025803d00562c445c88866809700b401e80050f1a012c0298035000d014e4bb800112c6266c1b580050f16014c47588db004a290c0484053800233444b1402b8002258c01680250e9a263c015805193360094000896311e61e9c48d88ff185e25da00ec001077a2dcc00e404b800200f4002830d06760ca400383bd0f16007600e8b211809010e4458bbc805b0094002800112c600b415b874d131e16ac3a38042805b00b43a3833d000a)) (q (ReplayFast.packedGroup 4 0x1e1c00987410002258c007876907a5004e0008963126a001400687831336005c475881d000e26341ee830d045a3212006c00112c624d400480050e7e0cfc0074009800e2634002800112c603f464a885f08d225345c7893511fe0eec1898020800f00140008963000e264407e8c950f1211a442f894d0e7e23fc5c7893507760c3400b8d8c800f0014003832f0b5e1764000896300121d247b08c4f1482263c09a84f3126a0aec0068c65132900360008963126a0aec0028749131e13cc04f89990f0637ec6d7891b0a82264a004c00700122ed4004800b008a266c0028007065e08e44cc85d90a3600044b1801b126a00344c98acf0d4a004443488eb151637c41d6874d14d221cc4c74011812e2a84013400d800a0cbc61082390cd600dc20e823f12d6075c21f8d4901ce127c07682e1097e1164084400b800a00044b18c47008e0a82004c0050002258c004800b188e1e1c00d8867056e24d2005c005000e0bb40058b9d10cd002e4cd8005000e07ac4cc80090bb6246c28d8995065e176400089630dbe006c582893511da23ac4778b1d10ea22fc61085c3036a049c683841d004610fc005898f1cd61d3428b8501132e0ac42e8816d0362049424c400b8b5e00044b184f30ad60ea2004c99513360014003832f0002258c3a1899910ce) (q (ReplayFast.packedGroup 3 0x258c003898b0006266c07e809f0e9226644c7879110e2002449a800b132a1b7c51e8c6317260e72005c00112c60024003898b000603f44cd80051bf628f2004c005000e262c00186f31335001e0028009132200345bc83370de626643a0899b0cbe001c4ca88670dbe158448d800b0ee623b447588ef163a22fc0da8127001e263c2b5887511b600044b18c15183a1ecc521869f0ab20d3c30880d2801f001419b80ca8017169c2d584c3131d001e003898d000a003419b87410cbe2de400486f3133626644c8800112c60acc339800b1326246c12b88ff0d4a253418c82c107760044671400d8012001449a800d0f06) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h36 h58 h59 h60 h63 h64 h100 h108 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,Z1629,Z2485⟩,⟨⟨Z480,Z3756,Z480,Z480⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2703⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,Z2124,(R Z2856 u127 127)⟩,⟨⟨Z845,Z4095,Z845,Z845⟩,Z1499,Z2348,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1025 u5 5),(R u1 Z1659 1),(R Z2562 u58 58)⟩,⟨⟨Z519,Z3786,Z519,Z519⟩,(R Z1186 u8 8),(R u70 Z1944 70),Z2760⟩,⟨⟨(R u7 Z694 7),Z4039,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,Z2183,Z2902⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,Z1526,Z2379,Z3333⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1067 6),(R (R Z1741 u66 66) u100 100),Z2607⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2790⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u124 Z1420 124),(R (R Z2247 u36 36) u60 60),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z921 u3 3),Z4135,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u63 Z1552 63),Z2409,Z3386⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3710,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1103 70),(R (R Z1795 u67 67) u100 100),Z2648⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,Z1312,(R (R Z2034 u8 8) u36 36),(R u63 Z2814 63)⟩,⟨⟨Z781,Z4077,Z781,Z781⟩,(R Z1475 u89 89),(R u125 Z2316 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z950 u67 67),Z4160,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1599,Z2440,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z493,Z3760,Z493,Z493⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z4025,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1373 u123 123),(R Z2141 u58 58),Z2862⟩,⟨⟨Z854,Z4100,Z854,Z854⟩,Z1509,Z2357,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3591,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,(R (R Z1687 u105 105) u113 113),(R Z2567 u58 58)⟩,⟨⟨(R Z526 u67 67),Z3801,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1200,(R u70 Z1950 70),Z2766⟩,⟨⟨(R u7 Z701 7),Z4043,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u124 Z1405 124),(R Z2195 u59 59),Z2908⟩,⟨⟨(R Z892 u66 66),Z4119,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,Z2383,Z3341⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3645,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1074 6),(R (R Z1745 u66 66) u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2794⟩,⟨⟨Z746,Z4063,Z746,Z746⟩,Z1430,Z2278,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z928,Z4141,Z928,Z928⟩,Z1562,Z2415,Z3413⟩⟩,⟨⟨⟨Z453,Z3718,Z453,Z453⟩,(R u7 Z1116 7),Z1858,Z2674⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2060 u72 72) u100 100),(R u63 Z2821 63)⟩,⟨⟨(R Z789 u72 72),Z4081,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1484,Z2331,(R u125 Z3193 125)⟩,⟨Z962,(R Z1613 u64 64),(R Z2458 u64 64),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3564,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1002,Z1639,(R u57 Z2502 57)⟩,⟨⟨Z503,Z3765,Z503,Z503⟩,Z1163,(R u6 Z1921 6),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z674 70),Z4030,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z863,(R (R Z4105 u36 36) u100 100),Z863,Z863⟩,Z1516,Z2362,Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),Z1701,Z2586⟩,⟨⟨Z540,Z3816,Z540,Z540⟩,(R Z1212 u72 72),(R u7 Z1962 7),Z2771⟩,⟨⟨(R u71 Z714 71),Z4049,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u124 Z1410 124),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z2926 57)⟩,⟨⟨Z898,Z4125,Z898,Z898⟩,(R u63 Z1538 63),(R u63 Z2390 63),Z3373⟩⟩,⟨⟨⟨Z425,Z3665,Z425,Z425⟩,(R u70 Z1089 70),Z1763,Z2630⟩,⟨⟨Z587,Z3854,Z587,Z587⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2801⟩,⟨⟨Z755,Z4067,Z755,Z755⟩,Z1440,Z2287,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z935,Z4147,Z935,Z935⟩,Z1572,(R Z2431 u127 127),Z3422⟩⟩,⟨⟨⟨Z460,Z3725,Z460,Z460⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z2680⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1344 u59 59),(R u57 Z2074 57),Z2833⟩,⟨⟨(R u1 Z798 1),Z4085,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2337,(R u63 Z3231 63)⟩,⟨Z967,Z1617,Z2464,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3570,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1009,(R u1 Z1650 1),Z2511⟩,⟨⟨Z510,Z3778,Z510,Z510⟩,Z1176,(R u70 Z1935 70),Z2755⟩,⟨⟨Z682,Z4035,Z682,Z682⟩,Z1383,(R (R Z2169 u108 108) u122 122),Z2887⟩,⟨⟨Z875,(R (R Z4109 u36 36) u100 100),Z875,Z875⟩,Z1520,Z2372,Z3325⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3615,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1056 u69 69),Z1724,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,(R u57 Z1220 57),(R u7 Z1971 7),Z2783⟩,⟨⟨(R u71 Z723 71),Z4053,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,Z2227,(R u124 Z3096 124)⟩,⟨⟨Z905,Z4130,Z905,Z905⟩,(R u63 Z1544 63),(R u63 Z2398 63),Z3380⟩⟩,⟨⟨⟨Z433,Z3690,Z433,Z433⟩,(R u70 Z1097 70),Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3873,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z2011,(R u63 Z2808 63)⟩,⟨⟨(R Z763 u8 8),Z4071,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z945 u67 67),Z4153,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1585 u127 127),Z2435,Z3433⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3737,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1130 7),Z1886,(R u124 Z2688 124)⟩,⟨⟨(R u6 Z647 6),Z4017,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1348 u59 59),(R u57 Z2081 57),Z2844⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1493,Z2342,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z976,Z1622,Z2477,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,Z986,Z1630,(R Z2486 u108 108)⟩,⟨⟨Z481,Z3757,Z481,Z481⟩,(R u71 Z1148 71),Z1905,Z2707⟩,⟨⟨Z656,Z4022,Z656,Z656⟩,(R (R Z1370 u89 89) u123 123),Z2126,(R Z2857 u127 127)⟩,⟨⟨Z847,Z4096,Z847,Z847⟩,Z1500,Z2351,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3578,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1027 u5 5),(R u65 Z1670 65),(R Z2563 u58 58)⟩,⟨⟨(R Z521 u67 67),Z3787,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1191,(R u70 Z1946 70),Z2761⟩,⟨⟨(R u7 Z695 7),Z4040,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1402,(R Z2191 u59 59),Z2904⟩,⟨⟨Z884,Z4116,Z884,Z884⟩,Z1529,Z2380,Z3335⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3633,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1069 6),(R (R Z1742 u66 66) u100 100),(R Z2615 u59 59)⟩,⟨⟨Z574,Z3831,Z574,Z574⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z2791⟩,⟨⟨(R u71 Z732 71),Z4058,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u124 Z1421 124),(R (R Z2248 u36 36) u60 60),(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨⟨(R Z924 u3 3),Z4136,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u63 Z1553 63),Z2410,Z3388⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3713,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1105,(R (R Z1796 u67 67) u100 100),Z2651⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,(R (R Z1317 u89 89) u122 122),Z2045,(R u63 Z2815 63)⟩,⟨⟨Z784,(R (R Z4078 u36 36) u100 100),Z784,Z784⟩,Z1481,(R Z2324 u105 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,(R Z1609 u64 64),Z2444,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,Z1636,(R u57 Z2496 57)⟩,⟨⟨(R Z495 u3 3),Z3762,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1155 71),(R u6 Z1915 6),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1374 u89 89) u123 123),(R Z2142 u58 58),Z2863⟩,⟨⟨Z856,(R (R Z4102 u36 36) u100 100),Z856,Z856⟩,Z1510,Z2359,Z3310⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1037,Z1693,Z2579⟩,⟨⟨Z527,Z3803,Z527,Z527⟩,Z1204,(R u70 Z1951 70),Z2767⟩,⟨⟨(R u7 Z703 7),Z4044,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R Z2196 u59 59),Z2909⟩,⟨⟨(R Z894 u66 66),Z4121,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,(R u63 Z2385 63),Z3351⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3651,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1076 6),Z1746,(R Z2620 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3839,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1269,(R u71 Z1997 71),Z2796⟩,⟨⟨Z749,Z4064,Z749,Z749⟩,Z1431,Z2280,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z929,Z4142,Z929,Z929⟩,Z1565,Z2419,Z3415⟩⟩,⟨⟨⟨Z454,Z3719,Z454,Z454⟩,(R u7 Z1118 7),Z1860,(R u124 Z2675 124)⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R u63 Z2823 63)⟩,⟨⟨(R Z790 u72 72),Z4082,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1485,Z2332,Z3198⟩,⟨Z963,Z1614,(R Z2459 u64 64),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3566,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1003,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3767,Z504,Z504⟩,Z1168,(R u6 Z1923 6),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z676 70),Z4032,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R Z866 u2 2),(R (R Z4106 u36 36) u100 100),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,Z2366,Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),Z1710,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z550,Z3817,Z550,Z550⟩,(R Z1213 u72 72),(R u7 Z1965 7),Z2776⟩,⟨⟨(R u71 Z717 71),Z4050,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u124 Z1411 124),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z900,Z4126,Z900,Z900⟩,Z1540,(R u63 Z2392 63),Z3375⟩⟩,⟨⟨⟨Z427,Z3666,Z427,Z427⟩,(R u70 Z1091 70),(R (R Z1768 u3 3) u36 36),Z2639⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2803⟩,⟨⟨Z758,Z4068,Z758,Z758⟩,(R Z1450 u61 61),Z2289,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z937,Z4148,Z937,Z937⟩,(R Z1582 u127 127),(R Z2432 u127 127),Z3424⟩⟩,⟨⟨⟨Z463,Z3729,Z463,Z463⟩,(R u7 Z1126 7),(R Z1875 u5 5),(R u124 Z2682 124)⟩,⟨⟨(R u6 Z641 6),Z3886,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1345 u59 59),(R u57 Z2076 57),Z2836⟩,⟨⟨(R u1 Z804 1),Z4086,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2339,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z969,Z1618,Z2465,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3572,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1013,(R u1 Z1653 1),Z2541⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,Z1178,(R u70 Z1938 70),Z2757⟩,⟨⟨Z686,(R (R Z4036 u36 36) u100 100),Z686,Z686⟩,Z1386,Z2170,Z2894⟩,⟨⟨Z876,(R (R Z4111 u36 36) u100 100),Z876,Z876⟩,Z1522,Z2374,Z3327⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3616,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1725,(R Z2593 u122 122)⟩,⟨⟨Z555,Z3827,Z555,Z555⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2784⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u124 Z1416 124),Z2230,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z907,Z4132,Z907,Z907⟩,(R u63 Z1547 63),(R u63 Z2399 63),Z3382⟩⟩,⟨⟨⟨Z434,Z3696,Z434,Z434⟩,(R u70 Z1099 70),Z1786,(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1306,Z2019,Z2809⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,(R Z1454 u61 61),(R Z2300 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z947 u67 67),Z4154,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1586 u127 127),Z2436,Z3434⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3739,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1139 71),Z1890,(R u124 Z2691 124)⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1353,(R u57 Z2083 57),Z2845⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1494,Z2343,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z978,Z1623,(R Z2482 u108 108),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3521,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z987,Z1632,(R Z2487 u108 108)⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,(R u71 Z1150 71),(R u6 Z1909 6),Z2712⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1371 u89 89) u123 123),(R Z2138 u58 58),Z2859⟩,⟨⟨Z849,Z4097,Z849,Z849⟩,Z1502,Z2353,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3579,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1032,(R u65 Z1673 65),(R Z2565 u58 58)⟩,⟨⟨(R Z522 u67 67),Z3789,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1194,(R u70 Z1947 70),Z2764⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1403,(R Z2193 u59 59),Z2906⟩,⟨⟨Z886,Z4117,Z886,Z886⟩,Z1530,Z2381,Z3337⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1071 6),(R (R Z1743 u66 66) u100 100),(R Z2616 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3833,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1232 57),(R u71 Z1991 71),Z2792⟩,⟨⟨Z739,Z4059,Z739,Z739⟩,Z1422,Z2276,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z925,Z4138,Z925,Z925⟩,Z1555,Z2412,Z3390⟩⟩,⟨⟨⟨Z450,Z3715,Z450,Z450⟩,Z1110,(R (R Z1797 u67 67) u100 100),Z2654⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,(R (R Z1318 u89 89) u122 122),Z2051,(R u63 Z2817 63)⟩,⟨⟨(R Z786 u72 72),Z4079,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1482,Z2329,(R u125 Z3186 125)⟩,⟨Z952,(R Z1610 u64 64),Z2446,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3550,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1000,Z1637,(R u57 Z2497 57)⟩,⟨⟨(R Z496 u3 3),Z3763,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R Z2143 u58 58),Z2865⟩,⟨⟨Z858,(R (R Z4103 u36 36) u100 100),Z858,Z858⟩,Z1512,Z2360,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3596,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1041,Z1698,Z2580⟩,⟨⟨Z528,Z3805,Z528,Z528⟩,Z1207,Z1952,Z2768⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,Z2214,Z2910⟩,⟨⟨(R Z895 u66 66),Z4123,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2387,Z3353⟩⟩,⟨⟨⟨Z421,Z3661,Z421,Z421⟩,(R u6 Z1077 6),Z1757,Z2626⟩,⟨⟨(R Z579 u108 108),Z3840,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1274,(R u71 Z1999 71),Z2797⟩,⟨⟨Z751,(R (R Z4065 u36 36) u100 100),Z751,Z751⟩,Z1433,Z2281,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1566,Z2421,Z3417⟩⟩,⟨⟨⟨Z457,Z3721,Z457,Z457⟩,(R u7 Z1120 7),Z1866,Z2677⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1322,(R u57 Z2070 57),(R u63 Z2824 63)⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1486,Z2333,Z3200⟩,⟨Z964,Z1615,(R Z2460 u64 64),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3568,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1004,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨Z506,Z3775,Z506,Z506⟩,Z1170,(R u6 Z1924 6),Z2753⟩,⟨⟨(R u70 Z677 70),Z4033,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1380,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R Z868 u2 2),(R (R Z4107 u36 36) u100 100),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,Z2367,Z3320⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3613,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1054 u69 69),(R (R Z1715 u2 2) u36 36),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z551,Z3823,Z551,Z551⟩,(R Z1214 u72 72),(R u7 Z1967 7),Z2780⟩,⟨⟨(R u71 Z720 71),(R (R Z4051 u36 36) u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z902,Z4127,Z902,Z902⟩,(R u63 Z1541 63),(R u63 Z2394 63),Z3376⟩⟩,⟨⟨⟨Z428,Z3670,Z428,Z428⟩,(R u70 Z1093 70),(R (R Z1769 u3 3) u36 36),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2806⟩,⟨⟨(R Z760 u8 8),Z4069,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1451 u61 61),Z2294,Z3158⟩,⟨⟨Z939,Z4149,Z939,Z939⟩,(R Z1583 u127 127),(R Z2433 u127 127),Z3425⟩⟩,⟨⟨⟨Z466,Z3733,Z466,Z466⟩,(R u7 Z1127 7),Z1880,(R u124 Z2684 124)⟩,⟨⟨(R u6 Z642 6),Z4015,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1346 u59 59),(R u57 Z2078 57),Z2838⟩,⟨⟨(R u1 Z806 1),Z4088,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2340,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z973,Z1619,Z2470,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3574,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1019,(R u1 Z1655 1),Z2547⟩,⟨⟨Z513,Z3783,Z513,Z513⟩,Z1181,(R u70 Z1940 70),Z2758⟩,⟨⟨(R u7 Z688 7),Z4037,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,Z2171,Z2896⟩,⟨⟨Z878,Z4113,Z878,Z878⟩,Z1523,Z2376,Z3328⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3619,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),Z1727,Z2594⟩,⟨⟨Z556,Z3828,Z556,Z556⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2785⟩,⟨⟨(R u71 Z727 71),Z4055,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1417 124),Z2236,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z913,Z4133,Z913,Z913⟩,(R u63 Z1549 63),(R u63 Z2401 63),Z3384⟩⟩,⟨⟨⟨Z437,Z3707,Z437,Z437⟩,(R u70 Z1100 70),Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,Z1307,Z2025,Z2810⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,(R u125 Z1463 125),(R Z2302 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z948 u67 67),Z4156,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1587,Z2437,Z3437⟩⟩,⟨⟨⟨Z474,Z3746,Z474,Z474⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1354,Z2117,(R Z2853 u127 127)⟩,⟨⟨(R u65 Z830 65),Z4093,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2345,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z979,Z1625,(R Z2483 u108 108),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z490,Z3759,Z490,Z490⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2713⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1372 u89 89) u123 123),(R Z2140 u58 58),Z2860⟩,⟨⟨Z850,Z4098,Z850,Z850⟩,Z1508,Z2356,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3589,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,(R u65 Z1679 65),(R Z2566 u58 58)⟩,⟨⟨(R Z525 u67 67),Z3792,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1198,(R u70 Z1949 70),Z2765⟩,⟨⟨(R u7 Z700 7),Z4042,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1404,(R Z2194 u59 59),Z2907⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,Z1531,Z2382,Z3339⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1073 6),(R Z1744 u66 66),(R Z2618 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2793⟩,⟨⟨Z745,Z4061,Z745,Z745⟩,Z1428,Z2277,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z926,Z4140,Z926,Z926⟩,Z1561,Z2413,Z3412⟩⟩,⟨⟨⟨Z451,Z3716,Z451,Z451⟩,(R u7 Z1113 7),Z1857,Z2660⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2059 u72 72) u100 100),(R u63 Z2820 63)⟩,⟨⟨(R Z787 u72 72),Z4080,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1483,Z2330,(R u125 Z3187 125)⟩,⟨Z953,(R Z1612 u64 64),(R Z2456 u64 64),Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3563,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1001,Z1638,(R u57 Z2499 57)⟩,⟨⟨(R Z500 u3 3),Z3764,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1158,(R u6 Z1920 6),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,Z2161,(R Z2880 u64 64)⟩,⟨⟨Z860,(R (R Z4104 u36 36) u100 100),Z860,Z860⟩,Z1513,Z2361,Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1043,Z1699,Z2583⟩,⟨⟨Z532,Z3806,Z532,Z532⟩,(R Z1210 u72 72),Z1958,Z2770⟩,⟨⟨(R u7 Z706 7),Z4048,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u124 Z1408 124),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2911⟩,⟨⟨(R Z896 u66 66),Z4124,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,(R u63 Z2388 63),Z3372⟩⟩,⟨⟨⟨Z424,Z3663,Z424,Z424⟩,(R u70 Z1086 70),Z1760,Z2627⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1275,(R u71 Z2000 71),Z2800⟩,⟨⟨Z752,Z4066,Z752,Z752⟩,Z1434,Z2283,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z933,Z4145,Z933,Z933⟩,Z1571,(R Z2429 u127 127),Z3418⟩⟩,⟨⟨⟨Z459,Z3722,Z459,Z459⟩,(R u7 Z1122 7),Z1869,(R u124 Z2678 124)⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1343,(R u57 Z2072 57),Z2829⟩,⟨⟨(R u1 Z795 1),Z4084,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2335,(R Z3210 u122 122)⟩,⟨Z966,Z1616,(R Z2461 u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3569,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1006,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,Z1174,(R u6 Z1925 6),Z2754⟩,⟨⟨(R u70 Z679 70),Z4034,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1381,(R (R Z2168 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z873,(R (R Z4108 u36 36) u100 100),Z873,Z873⟩,Z1519,Z2368,Z3321⟩⟩,⟨⟨⟨Z368,Z3614,Z368,Z368⟩,(R Z1055 u69 69),(R (R Z1716 u2 2) u36 36),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z552,Z3824,Z552,Z552⟩,(R Z1215 u72 72),(R u7 Z1968 7),Z2782⟩,⟨⟨(R u71 Z721 71),Z4052,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u124 Z1414 124),Z2224,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z903,Z4128,Z903,Z903⟩,(R u63 Z1543 63),(R u63 Z2396 63),Z3378⟩⟩,⟨⟨⟨Z431,Z3689,Z431,Z431⟩,(R u70 Z1095 70),Z1783,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,(R Z1294 u58 58),Z2005,Z2807⟩,⟨⟨(R Z761 u8 8),Z4070,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1452 u61 61),(R Z2297 u61 61),Z3178⟩,⟨⟨Z942,Z4151,Z942,Z942⟩,(R Z1584 u127 127),(R Z2434 u127 127),Z3427⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3735,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1129 7),Z1884,Z2686⟩,⟨⟨(R u6 Z644 6),Z4016,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1347 u59 59),(R u57 Z2080 57),Z2839⟩,⟨⟨(R u1 Z811 1),(R (R Z4090 u36 36) u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1492,Z2341,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z974,Z1620,Z2471,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1022,(R u1 Z1656 1),Z2548⟩,⟨⟨Z516,Z3784,Z516,Z516⟩,(R Z1184 u8 8),(R u70 Z1941 70),Z2759⟩,⟨⟨(R u7 Z691 7),Z4038,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2179,Z2897⟩,⟨⟨Z880,Z4114,Z880,Z880⟩,Z1525,Z2378,Z3331⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3620,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1736,Z2600⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2786⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u124 Z1419 124),(R (R Z2244 u36 36) u60 60),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z916,Z4134,Z916,Z916⟩,(R u63 Z1550 63),Z2404,Z3385⟩⟩,⟨⟨⟨Z440,Z3708,Z440,Z440⟩,(R u70 Z1102 70),(R (R Z1794 u67 67) u100 100),Z2647⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,Z1309,(R (R Z2033 u8 8) u36 36),(R u63 Z2811 63)⟩,⟨⟨Z778,Z4075,Z778,Z778⟩,(R u125 Z1474 125),(R u125 Z2305 125),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z949 u67 67),Z4158,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1590,Z2439,Z3441⟩⟩,⟨⟨⟨Z478,Z3749,Z478,Z478⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2700⟩,⟨⟨(R u6 Z651 6),(R (R Z4020 u36 36) u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1356,Z2121,(R Z2854 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4094,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1497,Z2346,(R u124 Z3301 124)⟩,⟨Z981,Z1626,(R Z2484 u108 108),Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
