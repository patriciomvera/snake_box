import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762365821102) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 12483436602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 136903762043081)) (node (node (lf 1695879) (lf 16711884985) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 126455917625396) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 6715326495144419672198) (lf 3326221) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 270246767524872212) (lf 128657222615126) (lf 270246767524872212) (lf 270246767524872212)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594008) (lf 16174948559) (lf 1941613))) (node (node (node (lf 303109) (lf 132507057660081) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 3422740499) (lf 8389369917) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 14564335777)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (node (lf 104465954168998) (lf 138553766936676) (lf 104465954168998) (lf 104465954168998)) (lf 129206509461699) (lf 66528037642313)) (node (node (lf 10625612834976808796176) (lf 16912449541) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 855787295844155546) (lf 48933972254741) (lf 132507057873069))) (node (node (node (lf 79790579942186610048679940) (lf 549504032302579762) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 117657945423896) (lf 128104984289445) (lf 128104984289445)) (lf 2398355985748246003744) (lf 14832853197)) (node (node (lf 99516071190675) (lf 17114579134) (lf 99516071190675) (lf 99516071190675)) (node (lf 91880723694654925561987088) (lf 116561118134336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127008023044291) (lf 1876069)) (node (node (lf 87421711769747) (lf 3342673) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953542185) (lf 139654889193596) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 132506789388489)) (node (node (lf 93469629776035) (lf 12886007872) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 4353854988144777773126) (lf 1957999))) (node (node (node (lf 1286277) (lf 8523800679) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 119858042454056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869298094524989600) (lf 69825364451415)) (node (node (lf 47832447000599) (lf 3162371) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 3837319128084159954952) (lf 57731273252903)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 136902151184567) (lf 14966989007) (lf 61030211084331)) (node (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 66526426882133) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 7584211053) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705567) (lf 16711885013)) (node (node (lf 927837191354318982) (lf 8389615723) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 31338296188951) (lf 3260687) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148056213) (lf 139652339056726) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 16174948553) (lf 59930565189709))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 2066251531580122365960) (lf 16644186232) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 16980353213) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 122060556337312)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465886920854) (lf 136354877866086) (lf 104465886920854) (lf 104465886920854)) (lf 1053955576194228418) (lf 108807751488355205487591464)) (node (node (lf 12953329823) (lf 1187975) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 414377900465750036) (lf 139104127639725))) (node (node (node (lf 6198790635083801870468) (lf 2039989) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 128653061865496) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 8523849849) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 126456722931776) (lf 106114751783081) (lf 106114751783081)) (lf 8486466154191170060422) (lf 486445941139456036)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 15906513101) (lf 128108474212521)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 4353854987594686316566) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 7986798647) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 84023517438318590189256710) (lf 3227907) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 117661971955796) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 4353927054535982366758)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 16040714443) (lf 4058770143806306730026)) (node (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 66526426882073) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 132507192107241) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 14362484822) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 14564270233)) (node (node (lf 663569) (lf 8523833435) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 109963377180726) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 14967087313)) (node (node (lf 3246879176145877778452) (lf 3211543) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 4353710855362368127014) (lf 131956025983066) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 12819095707) (lf 15435874309) (lf 12819095707) (lf 12819095707)) (lf 4501275802401721630746) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 319495) (lf 1007735) (lf 319495) (lf 319495)) (node (lf 3837174995301750325256) (lf 17046839422) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751548590) (lf 51133398294605)) (node (node (lf 29139004465171) (lf 8523833455) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813337) (lf 136355146301546) (lf 31339772813337) (lf 31339772813337)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 12953329817) (lf 11275395112) (lf 12953329817) (lf 12953329817)) (lf 33539064504365) (lf 14832804037) (lf 139104396091597))) (node (node (node (lf 368657) (lf 1876181) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 14832804045)) (node (node (lf 7822230218758660702340) (lf 8523817025) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 138551351017536) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 15906709733)) (node (node (lf 120409073901723) (lf 3178881) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023577) (lf 8707854109071898132676) (lf 136904835670185)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 122609976533143) (lf 61030076833839))) (node (node (node (lf 385041) (lf 8121147481) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (lf 111063963566275) (lf 17114587355)) (node (node (lf 118207768879251) (lf 3178761) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 128657088397396) (lf 1482805) (lf 1482805)) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 66526426767385) (lf 131407411994799)))) (node (node (node (node (lf 873787397950718084) (lf 132507192074417) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 15302008932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372703) (lf 1794139)) (node (node (lf 1712273) (lf 8255135803) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 14966988961)) (node (node (lf 88520954929301) (lf 3178785) (lf 88520954929301) (lf 88520954929301)) (node (lf 4353710854812276670486) (lf 126459138850916) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 1007715) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 102264782405656) (lf 97318121824393) (lf 97318121824393)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 4686022498755334094910) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (node (lf 66524816023607) (lf 138554572243056) (lf 66524816023607) (lf 66524816023607)) (lf 6241755205) (lf 136904835915977)) (node (node (lf 3422871587) (lf 12214919222) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1761367) (lf 8855504637150434525356))) (node (node (node (lf 9887797121271134814212) (lf 8523817079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 105564391079976) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305118384) (lf 16980353181)) (node (node (lf 30238247673875) (lf 8389533761) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855234388183685070992) (lf 119860189937736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 3246987285079943315464) (lf 130307497435301)) (node (node (lf 981886983952629915) (lf 57349) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 999917878962077846) (lf 69826438291503))) (node (node (node (lf 1433745) (lf 8120901689) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 116560312827956) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 14967038111)) (node (node (lf 100615985488019) (lf 3178765) (lf 100615985488019) (lf 100615985488019)) (node (lf 270246767524986916) (lf 139652204838996) (lf 270246767524986916) (lf 270246767524986916)) (lf 128106595131529) (lf 127558852591782)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 114912858317001) (lf 130857723322538)) (node (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956091) (lf 119311441764505) (lf 140203773452463))))) (node (node (node (node (node (lf 286739) (lf 9372026984762097385646) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 12885426193) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148511) (lf 119311441666201)) (node (node (lf 1433759) (lf 136904835801273) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 128654940913716) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3162383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622757) (lf 131955757547606) (lf 12416622757) (lf 12416622757)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 9150418326558640242840) (lf 14027432137) (lf 62129722712165))) (node (node (node (lf 565253) (lf 132506789224625) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 16107044881) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309471) (lf 122060556427466)) (node (node (lf 10134659219) (lf 563017030879117372) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 122060556402896)) (node (node (lf 101715094446217) (lf 3211559) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954168982) (lf 139653278580836) (lf 104465954168982) (lf 104465954168982)) (lf 129207314800843) (lf 66528037642281)) (node (node (lf 10805829789) (lf 16912523388) (lf 10805829789) (lf 10805829789)) (lf 103366643761306) (lf 414379549934633028) (lf 130307900350669))) (node (node (node (lf 79791760533807327459983364) (lf 2072825) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 119856968712216) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 16980353243)) (node (node (lf 117108257235091) (lf 140203706269886) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 117660629778496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023109831) (lf 57731139018789)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 15906480331) (lf 132506789388457)) (node (node (lf 1351717) (lf 13422362631) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 4353854988144777773078) (lf 62129856929895))) (node (node (node (lf 1417349) (lf 8523800663) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 136352864600136) (lf 3557187619) (lf 3557187619)) (lf 114912455614661) (lf 4353927054535982596166)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 16040730831) (lf 59930565173291)) (node (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 48934106603545) (lf 140203907735783)))) (node (node (node (node (lf 1597573) (lf 62129856946257) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 14227767313) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 14564368537)) (node (node (lf 139273) (lf 8389615707) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 48932092846103) (lf 3326223) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163456660) (lf 125358956118106) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 62129454243913)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230954) (lf 8855378520966094717072) (lf 59930565189677))) (node (node (node (lf 1613957) (lf 1085498367919390896) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750325284) (lf 16912449553) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833775) (lf 120960977551514)) (node (node (lf 1220629) (lf 139104127525053) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 122060287901856)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 1053962173398221003) (lf 132506789404901)) (node (node (lf 106113677893785) (lf 10200743943) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 414379549934518292) (lf 139104396091621))) (node (node (node (lf 7379382255801213173892) (lf 2072805) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 8523849841) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 128655746220096) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489772093574) (lf 468429893160960036)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 14832738501) (lf 136905372803273)) (node (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 122610110881991) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 7986667575) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 119860995244116) (lf 3691405331) (lf 3691405331)) (lf 128107132035271) (lf 4353927053985891008550)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 14966972615) (lf 4501501009324950503466)) (node (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 66526426865737) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 132507192107217) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 14630469649) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 16711884953)) (node (node (lf 1187977) (lf 8523833403) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 14967087265)) (node (node (lf 3246879172297385738248) (lf 3227927) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4353710855362368126998) (lf 136354072559706) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 113813212455107) (lf 57731273269289)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 4501284809600976371738) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 581639) (lf 974947) (lf 581639) (lf 581639)) (node (lf 3837174995301750308872) (lf 92369177608216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588751548574) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 8523735135) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136309) (lf 138554169589866) (lf 66524279136309) (lf 66524279136309)) (lf 6241755211) (lf 136905372803303)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 121510330671253) (lf 139104396091565))) (node (node (node (lf 630801) (lf 1876149) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 98967321215016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 16980353237)) (node (node (lf 7822230220957683957892) (lf 8523751489) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (lf 48933166964805) (lf 15638241477)) (node (node (lf 120409073868947) (lf 3211649) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 122060287959238) (lf 69826438324303))) (node (node (node (lf 647185) (lf 8121147449) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 14967070879)) (node (node (lf 100615985504407) (lf 3211529) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579237) (lf 131955623329876) (lf 31339638579237) (lf 31339638579237)) (lf 128107132035269) (lf 130857454854342)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 1712209) (lf 130307900137643)) (node (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 14564384981) (lf 140203773485263)))) (node (node (node (node (lf 1089541) (lf 132507191877809) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117047) (lf 122610379350219)) (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 8412670172896167501956) (lf 14832836817)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 128658162139236) (lf 105015777091751) (lf 105015777091751)) (lf 129206375243971) (lf 66527500738633)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 6107586579) (lf 132507057873125))) (node (node (node (lf 1630343) (lf 811091) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 105563317338136) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772715033) (lf 139654083887216) (lf 31339772715033) (lf 31339772715033)) (lf 7315497029) (lf 136904835915945)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 52232775721031) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 8121147495) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 109962437656616) (lf 58827831894059) (lf 58827831894059)) (lf 869299194305118368) (lf 9298154428528259072156)) (node (node (lf 47830433718291) (lf 8121098305) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497320592) (lf 125357748158536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 3837283095438648967176) (lf 15369543845)) (node (node (lf 981886983952621714) (lf 1105925) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 7449862223) (lf 9150666052578913616040)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 122060220711062) (lf 132507192090855))) (node (node (node (lf 1695889) (lf 545000433077911608) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 17114587343)) (node (node (lf 118208171532435) (lf 3195149) (lf 118208171532435) (lf 118208171532435)) (node (lf 270246767524986900) (lf 119861129461846) (lf 270246767524986900) (lf 270246767524986900)) (lf 128107668971721) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 14027448525) (lf 1071986469458493610)) (node (node (lf 56628540137507) (lf 12214255633) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 14564384969) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9372022478413690945710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 12886089792) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 136903762043033)) (node (node (lf 1695903) (lf 136904768684216) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 131953475846196) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 7896026205551422750854) (lf 3211535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 3468267126628559306774) (lf 14362001413) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 9150449853405299277976) (lf 132505178579145) (lf 68727060930667))) (node (node (node (lf 1122437) (lf 1085498367919587536) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 16107315312) (lf 31338833174537) (lf 31338833174537)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 16980484317) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 999920078052524192)) (node (node (lf 101715631349897) (lf 3227943) (lf 101715631349897) (lf 101715631349897)) (node (lf 101167352037526) (lf 128658296356966) (lf 101167352037526) (lf 101167352037526)) (lf 129207314768067) (lf 62129453998121)) (node (node (lf 106113677910169) (lf 17046683653) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 414379549934632980) (lf 130307900350637))) (node (node (node (lf 79791760605864921497911300) (lf 2040037) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 125354526933016) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421873) (lf 14832853149)) (node (node (lf 99516339626131) (lf 140203706269886) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 119859653066816) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 14027432133) (lf 136904835899593)) (node (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 4353827965996922093590) (lf 69826572574827))) (node (node (node (lf 1679493) (lf 8523800631) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 47832447049751) (lf 3195139) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 138551887888456) (lf 3557187603) (lf 3557187603)) (lf 128106595147973) (lf 4353927054535982596134)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 13893198023) (lf 4501501009324950700106)) (node (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 66526426882121) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 7584210993) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 14228267092) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672799) (lf 119311307448473)) (node (node (lf 270353) (lf 8389615675) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 9371950412022486253726)) (node (node (lf 2066179465188917542920) (lf 3227925) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 58829979639883) (lf 62129454243881)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 4501284810151336230938) (lf 5839167571) (lf 68726792478797))) (node (node (node (lf 73735) (lf 1085498367650955440) (lf 73735) (lf 73735)) (node (lf 3837138962656239321096) (lf 16912621692) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 140200551833759) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 139104060407996) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 120960776274080)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558581) (lf 139653412798566) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173263995074) (lf 136904835916005)) (node (node (lf 10805813401) (lf 10201653272) (lf 10805813401) (lf 10805813401)) (lf 35738222026781) (lf 14832836821) (lf 132507057823949))) (node (node (node (lf 7379454313395251101828) (lf 2072789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 136349643374616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 6641530511650192507012) (lf 8523849793) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 131954281152576) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489704943750) (lf 486444291670442020)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 15906480325) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 122610110881943) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 14967070935)) (node (node (lf 87421443301523) (lf 3293443) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 114912455614601) (lf 131407277777063)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 16040714439) (lf 4501501008774590709802)) (node (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 48933972287513) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 132507192107185) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 14630920282) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 136903761928345)) (node (node (lf 1319057) (lf 8255266907) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 14967054545)) (node (node (lf 3246879176145877778440) (lf 3277079) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 4353683833214512447510) (lf 138553095848026) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 1122439) (lf 974931) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 8523735103) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 139653681234026) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 132506789404873)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 14832803989) (lf 9298240007368016167116))) (node (node (node (lf 237573) (lf 1745077) (lf 237573) (lf 237573)) (node (lf 8560118009301034107016) (lf 100066832859176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 14832803997)) (node (node (lf 7822230220957885309060) (lf 8389599345) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (lf 48933166964745) (lf 15638241445)) (node (node (lf 837756402579759250) (lf 3309953) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 122060287959190) (lf 69826438324271))) (node (node (node (lf 9961593105864873607174) (lf 8121032793) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 105565196386356) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 14967038159)) (node (node (lf 118208171548823) (lf 3227913) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 114912455598217) (lf 130857454854310)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 12396576851988690042896) (lf 131407411765419)) (node (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244535) (lf 119311441764553) (lf 140203773485231)))) (node (node (node (node (lf 73733) (lf 132507057856721) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 15436226662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 3422724115) (lf 8389501021) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 14832836769)) (node (node (lf 101715631349911) (lf 3277089) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107859607) (lf 131956697071716) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 1744981) (lf 139104396091627))) (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 109961363914776) (lf 128105521160359) (lf 128105521160359)) (lf 4362592317) (lf 12839492372788972978204)) (node (node (lf 83417800140907063963435012) (lf 17114710238) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 138555109113976) (lf 66524279136297) (lf 66524279136297)) (lf 14027432139) (lf 128108608430249)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 48934106488855) (lf 9298226494919463764140))) (node (node (node (lf 1417361) (lf 8121147479) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 116559507521576) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305052832) (lf 1826911)) (node (node (lf 30238650343447) (lf 1729451534465237056) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497287824) (lf 126457259802696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 3837319124235667931144) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 14027448523) (lf 1925227)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 1777753) (lf 140203907735787))) (node (node (node (lf 1302663) (lf 16712016089) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 17114587295)) (node (node (lf 118209782145171) (lf 3244301) (lf 118209782145171) (lf 118209782145171)) (node (lf 252230719546621972) (lf 125358687682646) (lf 252230719546621972) (lf 252230719546621972)) (lf 128107132035209) (lf 130857387475110)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 7084382990303170461848) (lf 14027448521) (lf 129758144315562)) (node (node (lf 56628540203047) (lf 12215001142) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 16711885015) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 1204357) (lf 1974385) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 13422362641) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 14564368585)) (node (node (lf 1695919) (lf 8523849851) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 1253401) (lf 3244303) (lf 1253401) (lf 1253401)) (node (lf 12685058213) (lf 138552827412566) (lf 12685058213) (lf 12685058213)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 16174948557) (lf 68726792478821))) (node (node (node (lf 1220741) (lf 1085498367919587504) (lf 1220741) (lf 1220741)) (node (lf 57727112224777) (lf 16643981329) (lf 57727112224777) (lf 57727112224777)) (lf 140200551866543) (lf 122060556427418)) (node (node (lf 10403111059) (lf 16980484285) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 122060556402848)) (node (node (lf 119309428072601) (lf 3309863) (lf 119309428072601) (lf 119309428072601)) (node (lf 855785096552431766) (lf 131956831289446) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 66527500509225)) (node (node (lf 10805829785) (lf 17046741118) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 396363501956268052) (lf 139104127639757))) (node (node (node (lf 110512261243017) (lf 2040021) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 126454038577176) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421857) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (lf 8486430125394151096454) (lf 486445941139456068)) (node (node (lf 102814874558611) (lf 3178857) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 14832771277) (lf 136904835899561)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 4353854988144777674774) (lf 69826572574823))) (node (node (node (lf 1417373) (lf 7986798679) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 139651399532616) (lf 3959873587) (lf 3959873587)) (lf 110514274869385) (lf 4353900032388126785574)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 14966972619) (lf 4501501009324950700074)) (node (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 48934106505241) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 4169459615997977296944) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 14362001425) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 16711885001)) (node (node (lf 401425) (lf 8523833451) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 105565330604086) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 14967087321)) (node (node (lf 3246771085906328846344) (lf 3162391) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 31339772698647) (lf 128657491050586) (lf 31339772698647) (lf 31339772698647)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 4501284810151336165402) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 188423) (lf 1085497268139327664) (lf 188423) (lf 188423)) (node (lf 3837174991453258285064) (lf 17046683665) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 46730922074131) (lf 2089087) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3326257) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 131957099724906) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 128108608659657)) (node (node (lf 12953329821) (lf 11274616839) (lf 12953329821) (lf 12953329821)) (lf 68723839311931) (lf 14564368581) (lf 132507057823917))) (node (node (node (lf 237585) (lf 2072757) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 139103053766813)) (node (node (lf 7822122132367603810436) (lf 8523817073) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 486445941139210276)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 15906611405) (lf 132506789159081)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 119311441649815) (lf 61030076833871))) (node (node (node (lf 253969) (lf 8121147497) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 14967070927)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 16040845519) (lf 131407546245323)) (node (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 66526426865689) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 132507192074449) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 9150562459341049888920)) (node (node (lf 1450129) (lf 8255266875) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670170696942895236) (lf 14967054497)) (node (node (lf 3246879176145877762056) (lf 3162395) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4353710855362368028694) (lf 139652607492186) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 5839151171) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 974899) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 100065759117336) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588483047582) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 8523604031) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558553) (lf 136355548954736) (lf 35737953558553) (lf 35737953558553)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 990910679573102740) (lf 9298240007368016167084))) (node (node (node (lf 368645) (lf 1135043460841767092) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 16980353229)) (node (node (lf 1237015) (lf 8389599297) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 117661166649416) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3837319128084159971396) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3342721) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 5302214727) (lf 8855486620552901755048)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 118761685827734) (lf 69826438291535))) (node (node (node (lf 1302673) (lf 8121032761) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 109963242962996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 17114587351)) (node (node (lf 118209782161559) (lf 3293449) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 138552693194836) (lf 31339638464533) (lf 31339638464533)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 12396716465226540220432) (lf 130857723322570)) (node (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 136903762043093) (lf 140203773452495)))) (node (node (node (node (lf 172037) (lf 132507057856689) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 15704342545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 121510733373595)) (node (node (lf 1812127763) (lf 8389500989) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 14832771233)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 136354743648356) (lf 105015642742935) (lf 105015642742935)) (lf 120410416439491) (lf 57731139051561)) (node (node (lf 35736342749209) (lf 16644087928) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637210) (lf 51133264076869) (lf 132507057873101))) (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 4362477601) (lf 14832853205)) (node (node (lf 86321931657363) (lf 17114710206) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136281) (lf 139654620758136) (lf 66524279136281) (lf 66524279136281)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 11476983971) (lf 12885426183) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 47834326425623) (lf 9298240007367613317292))) (node (node (node (lf 1679505) (lf 8121147447) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 117659019165736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194036617376) (lf 52232909938767)) (node (node (lf 47830836387863) (lf 1729450434685173824) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 128656283091016) (lf 3691421747) (lf 3691421747)) (lf 3837319128084159971336) (lf 1892455)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 14027448519) (lf 61030211084387)) (node (node (lf 125906229436579) (lf 16107044871) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 48934106603593) (lf 132507192090831))) (node (node (node (lf 1433735) (lf 16712016057) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 125356405981236) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3260685) (lf 118209782210711) (lf 118209782210711)) (node (lf 270245118056103956) (lf 126458199326806) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 132505178595529) (lf 130857655943338)) (node (node (lf 88858040197222780681601030) (lf 12482723857) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 14564384921) (lf 8855513644349823500462))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa637c7e3143931b602e805f01321ef44174c6b95ce1c7c5914c69868e00fc08b4c6798ca2b7438f8a6498cb1c143838a5a89d3175427485da98c706240ca845c970f193c5c34c618ad215744164c5f883a31763f588c49847106c4604c1786ea30460d88130981718443554c0189721bca5fdc5f90bad2fae33a86a2933320b44c4c7e71765261639a86f492e70b5422c496f905e0ab4412496b840a09424b1c2070649258633a84b70bb1256e3f286f292b3127437e492d83e20c4248ec9950f0e2632487c1f10de9242e1fd831091d71f7445e410b894e1b9a000c0d71312267400080e112e6042c1a5835112de243c4bc410b800203844b98989133a2174085896312b6242c4bc88eb134a106c43d88c1117e19f433d80890fd61fe44cc8709132123ae46488ea9233067408b490b800226244ce810b11ae23ae4d0884d184505ee25386e281d71e7402bc6431159015620d8c3a8003042c4c4899d130a015c475890b069601544b0801f003a00044ac811702f603aa485c34b003e0074468890a91d726244ce834b1815015e4c4899d00ae25cc475897901ae25bc487cc0908362694464884f134103ae07581a1121e253448c48eb931226741a889850216007c00e88eb1217269408b819d0cee2fec42d887b11b61c3c4cc8c0712f923ae4c488d11339015e0858989133a25bc5f58979067e26144b1895b00ae269447589910cee22f446082b90fee107c04448eb90be305c43d410986d2309202bc10b131226744b780dd17d625e419f8985020e258c4ad805700aa258400f801d0036045c0ce88cf119226644d081a107be2474475892d17fe25ac024890b1322304460081f505860422608c6ff0e4e25f42fd85890976141a5ffc36917fd2fae19f8985003e007446889a5022e2fac5fdcbfb13212fae19f885f10f6236c387899917d625f2485c1f9182123be03a88ef121531361da838c931326240858c4c987f26445f1898c931326142fe8988987320fc2d34c3588d6131a4c4c9850216035c42389891301042e61c810a9853054c1d2410b930a042c614899c98631eb40364c2b85660e72614c0d7185226942f78c351301042e4c280d7021625cc6158c31132130ae2ee88470bae260425d8c2a9863177461f836512d621144c6870717c5042e0858c3097c7008c0108be298b71ec44174c598f5a20ba619c7b11865315e20d8c0898ab1f1c629c6af0dc531462538c4f8d5e1b9a626c8471847308c4c04c4b881e0c8a624c20f0de930e62f485e318722672623c689188b1fdc45e4c4389761bca60bc703182d31061078be8987f258c4ad85d50bae0c9419181990ad630f615a80888ccb19943e988b8987719dc4604c39908e2602606c5fb0ba926266068989186f19b42ea4c35919221344d04c338f6601b2618c849181625ba617c7cd0dd530b61738310922f253448b4c2b8bda25f2614c5ef18062602613c3d1073d309616a845e9847008c00f8c1c98431fa460fc581105530762c685a698370d6c1914c198cfe148c3164c1790a6263260ac7e3117d304e26085da98231c446004c0f841e0c92606c023003e2f52605c021003e0b7c17e4b67882a2d9a604c3550645301e2fd8c058b121aaa601c5f30cee1752600c021003a08ba5ffc2d508c12fee33b8bfa97fb17cc2ea4bfb91b62fc44cc4bf98a4a18b25fbc021003e0c025fac63f0c4d2fce16a825297e31f8c45e4bef8cba22e25f6c3e100d92fae0ce85fb0b121aac33b88d113492fa61ab832483cb0da40f2824c97cf1a042ed4be5894a1b8a5f1c6af0d952f862c086a8924b252c4924bdf906e0bf25edc7e30df52f4e25d8bd28ab712ac2e0855b0dc52f2624e85c0821326440f8810901c226145ed8bdf133a2f244be871f108a26325efc6ff0e4e25f45eec4bb0df12f6e010801d046524d64a5893497b3219c2ca865f095617025ebc35517952f562c785a697a717d42eb4bd18e5e1be25e7c7e310592f362fd86770d552f2e1ef8460979312ec39c86f8978f0b841da82f8978b0b7c19782fc978711fc3654bc18d5e1b225dfc895177b163c4204bad8ada2eb25ddc7f90ada02225dcc2730efd2ede35887830ecd2ed6104873b0df12ece3f2808897631f6c3bf4baf8d621e1c3b24bad857202223b6c6b10ed92eae2a1862a975307e43724ba78fd222f25d2c7830d8d2e8e0fd81fd16bf2d7c0024ba1815616925cfc143073d2e7605582fc97370e7c0cc86269733054c3134b9788260e7a5cac47f0e2e1b1a5c9c0e106252e460fc8310971f03842e14b8d8fba22fa5c5c47f1713177c2d14b73800a07445b94b878c9a01b25c2c42707492e0e1ec8b6c97031de43bf82950a8601b25bfc6030bad241615a81c091f72414473c05911ce23ea5bec7c30dc92386470800496f714943be4b7981662dde05d8b75800a2dce02c88e1129a23e25b8c7150d912dbe144839c96db1ea43d3806c96d7148c5b4c6850c452d9e1e5839e96cb12ec2e94b6390ce1b8a5b0c51f08e12d7e03a88e5129e24125aec90500e92d6e173884096b311b43bb4b5781ee175a5aac20f0df12d4e1a28a8e96a32a3c5a7c34f14a92d36577870915e52d2e54885e515292d265a38a8f068a29c25a3c333067229d25a2cb45163e2ca43808b36968b2d1458c870916392d163818715164d2d0e0aa800700d9) (ReplayFast.packedGroup 6 0xccc16f8d2913e2216466c85eb1412233c5128d2b0e6a1d0450e8a191a5b1abc4204d2b8132025c049807b00f2141c417882d09761e744024cd990b2026404b809510f61bfc4678a25105e22ac3d5846114320dd466c4d278c5e349c4f88d298bde32a2693c0950126349607b835f0261348e4278d1c9a4317bc43d4bcb812e025419583391796281268fc0ab0b512f5e04b809517ad347602e805f00b619b432d4d0f9a1e2812650c8671941346e2c68d04995b28745c7c8670b1a328202eca0d14221a3c02e8b8f195a28a450285e11a36343e46888d71462343c5164d1b812a024c1958351026227c2687c85d0132025c43d86ff11b62894686c82d105e1f8c3d58a1d0e062862656ca0d14222e3c51485e110ba0174317805f00b6343c4f88d1b0ce232cc32d887b195a1bfc04c8097012a0f7c230845d06d222ec4fa882d1a19346e03d807714621a343218d19919228b2659c097012a0cac19f8cb29a1f178404a80931a1d2e3e5088a0d0126017404a8b8f026227c42f1862f109232b665689f89a2f26a44fe4d09879610e25c7c05d14222834317809501260cac42489f91a1227c4095837b06f202ac4fa8b8f140934560e782fc9a13212468589f8971f210c4228a2d14320efc0e78300935321ac5c7405d81ae2834508858d0cba3424506862f0cba34544fc8a1100ba342c4f8405d93f20254049805b12ce0174077836701a604ca02ec0d7142202540498077135227f4082886b05be004c05180a702660cac1bd837913ea281403c805d062a0c4c0fc83f307f60fd450e8a31140222fc1d287ed04ed345606b8a11109228a4689c5e11a23163442e85c29a1f341c0954d0d8e462892685c5e319593426514885d0bc2170a683c0ab19e1341623f85a29a070e9c17c4d018f0e1b2267fc58d0b4533f63e086e299f71ac467cc7830d9133de3e088bc99eb0d941924cf388e6169a678c58d0b4933be0bd8a1c99db16344204ceb842a1bf2674c2150df1339e31785a499cb163c2d24ce38a52188a670c5290c59337e3e686e299bb038466dc2e70625336638e89f499af1f343724cd586aa118223ec47d0d8d334e1fa831299a307e43734ccf8d621e2424086c6999b225c5ad4ccb86d227e2664c6b10f061c543634923800a248c472c94f11c923ee47d8074998f038418a4cc585be0c4a661c097012a0d141998cb3140932e605a82fa983b02e460e4c9990b621ea2d6c5dd0b5a210c427884b145227e450c8c99140a0d1465c8a1d1983216c381887a997f0d1417083a905f132e64218a291096286465c86ff0e2a28945e788d114612f3e04c8097179d32e642789f9108628a465f885910ba28c4508884f13f2210c5148099012a32e445286770d5132fe1a2887a9977083c1944cb9868a026404b887b11a2236c42d8a31144a28743f1882a993316b44258a19109e27e44218a290bba026404b807b00f232e44538caf193228c442c887b069227d44678a25105e20ac39b880491f323e402c4c999976106c64c833313f932ee04b809508be2304195887b10ba19dc5084caf8132025c37f8715195d32e62d6884b14322134506884f13f2210c5148097012a32e465d8460997b073c5e14cbb8656177464c8a3110b221ec38d871d141227d42fd861106ba28444f889fd0b1a02e416f82fd0d86169a64cc099012e106c4fe885f10f61bfc3818715193132e604b809508b932de20d8cb5841e3212658c9f1195b1634654c0b90b492e5638d8c928b5b28b451080970b5a28a4423887d108a183c5068c6d172a28622d6ca2d0b5a32564648a308b5b32546568851141a16b404c80950d5228b43388a150c6632c264cca25179e287264ac5dd192a28342f988550c1628444fc89f110ba238e1a5887a91c3238c4704c958b5a026404a86a9144228b42ee8c95142219dc2fd8a311412216464c4c958bba217464a89f10c22282464ccc991432214c65489f89943129c2e04c9590ba329a2d6ca2d0bba18bc2d68a0d192a28a46508a090bf6184450889f110ba32c4653c097012a21ec46b88c906560cfc6534cb3994a27f2658ca21145a222404c80970dfe32b442989f919461e043c28caf905e2892656c6ff012e28646368cab8e2a2892650ca211112026404b8ca10dfe1c8438d8a25143220bc42987811955328651088891942326450c884510a628a4655cca313f132a604b809510f60cac1a283331192329e50289fd1462329620d845e9947025c04a88d7140a228c46483a7076a28c422e8415140132865108099012e1e043c28a25105e1774510887d1452326450c872b10a61d0c50e89f913ea327e42d8c9d869221ea64dc0b905f532663588c978f0e324a64ac5ad141a288404b884310fa21145168a1918da183c5cac7870d6228945ca8a08992711fc3634c91906e02e40e7834705f9323e3c386c69273253449c43ed88da14fc24c43eb87da019c1f54c8d8d5e1ac459487db166131662c38c5899170d74644c20f04a52fb61f18bec990f1f9c10986f4990b0d741904c83835e19643534c81917a230420f8bac92b7130c4ad4c7f8a9e01b432c87bc933306a4350899898fb152c2494c7b898231ec37985db0fce1f9407f808898f7005c26086f30df21f9c10c4c798bfa2bf263bc60f0bfa2b5a63ac54b093131ce3f3882c98e3025404c8a110bfa)) (q (ReplayFast.packedGroup 6 0x83c5778de715ea377437f8845110a2bb43828df78c1e2b526eec35d1896379c57a8a0d13920c8410389831bee21146ee8af30e9a0b544428459023e21241e681ed0c1e012c12a4ddd86ba312c19081f1041e2bbc50689c9041637ac6ee8af89bef0d746258a0d13920c841058deb15f2117c22d82d515e60f446fac8cb15ed37ce4228aec9bbb37745764df18ea218044424def8bba179c56a8ded8ea222126f3c35d0642082c62589c9141a379c57c8deb917e23042b78197011137a62ca8aea9bcf0d746f04de5907617126f1c5891059378646788c915e62bdc16a83d108b1377e0f880d7064d30c61d2839d02ce2e023dbc7af18611ed63da806b0f6d377635788610f8e1b926edc20f0641376617384050719375e6eb886510d62c226ebca9510c62a926eac85d10be2a526e9cb2d10c62bfa219c215065110c621980830861374607085e70b89373e262855f0ada20a26e6c4231759372e15982769b93195c32c806c9b8f01a403583e89b8b106407983229b8721a46e0c6b7108136fe3578c929b7b1adc3724dbb85ce36e61fa83109b6f0b9c6dac869172136ce23f8db1807e13726d7cc9315b936b643486e29953163c6544c3d807230f26d5c7eb1b53109c45f4da790d221026d2c2cb0fd620b26d1c42d1181368617082df1519367e34588c09b3b1c143634d9b832a176a6ccc5951081365e35786b1164933364358ccc9b2b073c3644d939b222ae2481c94d120536461708840922b129c38286e2921311b429440e780ea039c48489491229363e17082f89b1b10941944d8b90ce17026c4c2df1725361e23986c69963016c02e862f109227e44238a0d0132025435585dd0c2632c26c2c58d1715360e3e187649b030cc41894d7f88fe135a6b7c1cf1789016e02e8099012a1aac02d8a290bfa284268cc6af0e0e34fa02dca1100b628c469e8d18994f17d45b2405b80b6190c5168d6f144a017404c80950d5622f42ee85fb0bfe1f8c50489f1143a216c3878ca69afb00540538ce09af7005426081010bb535e63f688bc9aef1abc6bac791192535be69e88d51459358e1ba84569a7b190c02d4d11814e0e7a638c5951a592f3e380886118a9016e02d805d1157026404a86aa80bf082437a405b942a017402d805f0c5e17744558a1118e217cc2fd85ff1452283432d8a0913e2163c5eb8d11143234f46b78bcf1ac61f8c64c8a1c9ac718bc2ee85f3141a17ec50485ff13e201742c78bd71a2228646b78bcf144a21ec46d8d63140935be5188d6f1ae7233c5124d6f90b22f5c04c80970f5635c44174d4f90b221ea69eca291412353c37f87211a7a28926a7c9f114522f5c02e887b10b222f45184d118bba3412455c8ab1452017c02d86091086196a687c3370625280617082fa9157285402e805b00be22ac3308a311ade280432d4cef8e8220ba5e5c6b10d91280645e885d0bba28043088a09179e343c1958cc313f22f2c4fe8d4f140a236c6778a249a1f28245e78d10920f241c03a4a018bba27c45eb8d0f17ae217450088c09adf285445586611462177404c80970c0e194c5048a2d1ade23545128d1118df1bfc6374d1190ba21ea677c7c10fc635846774a0187e6106c20a89fd19ba2802656c4a70b8922ae50a8d1114622244656885d0bba233c46888c9144a281451688ab1ae31bfc43d48ab8132025c04a882f1a7a22ac3e08d6d88ba359e1f988b8995b344451885dd0132025c04a832b1a32194c5068bd713e2184450488cf11a22894502846111560f7c41789f9069227d439b8cac97af0d4419f834b140a27f45eb89f89a23026404b805b00be359c6b686ff1a2228b432d88d50c0e28945048c6f905a1c3c6374d118dfe177404b80930ca62f3c6868a0d1412289430888db0e121c8c4f88a05143a27d464589fd01c234426b3ca150b2a177402e832b198627e46b78bcb13fa353c45e8a0506a2236c4f88a250c22359c5044d6f80b6017c516865b11ae182c5028cb313e135b642e8d6b8bba21ea6b4c7e3118b106c4624d678fc635966508a1c9ac7217c61189fc9a1b026404b86ff1a19357e2ca85c2979f1bfc3878721143a2f3c5124d59802a054c6704d5583861b226a9c097012a106c6a8c36108bd1a3e4468491876a228a02ecd51145a35646a98a1100ba18bc6aa8a2911ae23545028a250c7e1a3c50a888b0922357a651c1bf04ed1246195885d0132025c24889f919461e04417882b0dfe1f7443d8a210bca1e1c504874114311246195885d06d60da44f889f50bd221ec3938491141135863f187dd143a1adc5104d5f9116026404b809508be118445d83a710561e044514d5d9112228a6adc1cf045d35666a9805d00f601dc31f868c9aa7017433b8a311aa228b44648d529aaf00fc11744918132024c37f871d0a12124450c4d55908e01726a9c84714513546329805c9a9f025c04a8ca49a9b1f0c6a5c6b70dc5352616f82f89a8f07e41154d45893a33f26a1c7c1117d350607b8bfa99b3073c5e0405d80ba19dc66c4d3f839e1b2a69ec099012e20b269dc733105934e63c086c69a3b02e417e4cd99a3a336469bc843145134d605c8d338bda11fc2d54d3185be2102697c47f1a5717b42d14d29839e0be2693c47f0d9d348e0e786ce99b318bc5068d1d146201743368a150b1e224469189f90d1e23445028d2713fa) (ReplayFast.packedGroup 6 0x37964338de49b7f1c146df4c7b802231ea2adc8670ab52e8e0188ba29b9f00ec6e74d778e1635da734c34b1a4135ee0088d7a990300ec6404dd190d63742636c09718d930be35b8c2e9c4b0dec7124dcd8076373270bc37b1c2d399e1af8dc499b31c1c66c4cc38656330a5ddc03b177503a601780e88587023c16141a1811a0682160c08f0581074e01081d283ab00840ea4201806208020ffc03103fd080e0188202895b00cc25644af806612ba2bac0910ae9010e00e8042808300740204577812215da022c01d008902f600f80bc975f22245d74e1d850a387261ac03b186931f60158c7c98eb00ac63a44cd80761332262c03b0989132601d84c8899700ec26544c78076131a24bc02b092d013601a804c8b1702642c540cd804e0332068c02701a1033e01380ce81a7009c06942d9812e0b6216bc09705ad0b7604b82dc836702540d94049806a0122025c03500952eb601d8bac820300dc0804103806e040a10ec0390439086601c8218820b00dc08244938056124a06ac02701a90b6e04b82da83df00a40f7421f8072087a10dc039043512660158498892b00ac24a449b8056126a0f6c02903d907a601481e883d700a40f541e78052079a70fc0271c3d242629f890887db00ac1f64e658bfa174a731c06b07e1381e023813098ab148c31149898af214023a3c7471392283420884130112381c62a82d513121cdc416855f0de5398626186fc9cbb06c43564e4b8d521a8c0d886169c0f1d1c2078a93082a2be443289c9141a1044209808907e62bbc62a82d51c0e0cac1bb837508960da457a8a3f14f2232416f8af70b020c4c0708ae90cea1aa435586590bba397443d4e0798aa0b545778747082a2be44e48a0d0822104c04489830b02381c7258af511922bdc1e88c3308c220bc41588ad03621d3c5d6856f0c861a7451f8ad515d6174c2f88ae91cbf129c33085951b15397650689830dfe1c0c6f787b715d9392e1e781af08c1381e16a8377108a1d344428def1092184c307804b04aa094c1498e069c7b148c3bb4e03835611826fbc56f0ac220b26f7c8270ac620ba62ac747082a2be457988cf11962bd44218af69767148c3f78776969b011c28349998a4615c23a3c74713320b545798bb3169a2bd25d9c71511aa39745764b4d93320b5457987470dfe0ddc442884515da1c5c6fb4999969a1d1c4cc8aed108a2bd45d98ad50e422bcc60a8e5e97671d1c37f899915da211457a8b4d1392283462a8af9119e23245d98af298ab2d344e48a0d117e1fdc3fc8c5493332d343a386ff139228344cc8af50e361c5456a8af3182a380c57c4999969a1d1c37f89c9141a0ddc71e888508be2b5438b899915e52d3657787471bde211457a8b4d1c96397e57c88c91cbb212c57b4e4b9392283445f87eb0fd2315662a88c09bdf392c56a874715da1c0c57a83771be237ba725c7470e1e1c147254e5b897617ec27f4e598976176a72bc5fb0ba5395602381329ca707c424e86f89ca3078c12a4e3d86ee37c471e4def9c4a37bc5744e4f8ee618aa726c16308b5392e6f98af49c7b2ba44228e251bdd37ae24786dc9bc3061c1cf4ddd83260e7a3a3cddd152637ac56a874715ea217c71e8de106560dd451f8e498be221ea723c59515d139162c386a89c871e7c3d0806c9c8309ac1ce4903898615c203ac90300e938f66ee8a930e8e2bd442f8deb15aa2be461d8ae90bca38f471fc32b10f538f63a38af51bd62b5457c8c3b15d217946ee8a9310be27245068e3d15ee235457982d508b20f2c6ff8a789c7b0f4422c845b059206a40448e3b8cf6230271cc28904ed38de33d88c29a97129c6a542a5854a0a8c1884e35816a0f1c17d4e338cc238a62ca85c09c2b05cc35247479bd6377454989c9141a260c1bb87471c522bcc16a845908be0e9c1e58a79036228fc02583311c2938c6350882e9c5b209c2a4882c9c53210c57b8e291c5a2ba46f58ad51bba2a4c4228aed117e23042b78a0d139238c457787f918ab19f404447479bba2a4c7168ae910d637ac56a87470e761d345768aef15e6129c7188c5515f138c625386af10d633f445f4e2d86ee38b4579874d1c5f17f44424e2d90862bdc61d8e2991962be2701c8c917672bdc1e8845d0b12378c0d48c73176537ae6ee8a931bd60cac1bb8af506ea38a457982d50e9e28fc7018af9141a260c2c4882f1c5a232457b4e2d87a230cc715c1af08b938a66ee8a931bd60cac1bb8af506ea28fc70188cf15f1380e42f8dfb1c05239647280049c4f09c41ce4e0581560bea6ffc33310f537ae6ee8a931bfe21ac6f58a3f1c0a2bd42f48e13867e21ea702c7510c1e22126fdc5e910f537be6ee8a93147e11641e58a790662117c0ce83a701c21d446f78e131c2937ae71082c91bf6389457a89c9141a37ac7024e258ea2388e30a88849c4306c422f4e1f814a05940694e1d837a07b270dc1bf0739386624e86f29c2f011c30a81309c2b0b7c70482549c2700f408a4e11808e14226f7c9831bde212451f804704aa094c0dd81ed05220a141ce4e0f83e20c52706c86903f61aec3724e0b84e60e72704c1c305f1381e0dd81ec9bff37fc57a8e031c0b378457c4e0398762ba2700c681118d37fe6f88ae89bfb06a40a8819a9bf7011c0d88611026137e60238c169bcf058c1cf4de59bca1b8a6eec35d0642))) (q (q (ReplayFast.packedGroup 6 0x198457e4fbb8b0e1ab27dcc1b106be04ca7dbc46b09253ed6169845c9f67028c0664fb185a620aa7d7c1b108b50b0e33682c29f5b1c545314fab8172044a7d4c84513a53e9e0d88ef186be3bc27d2c1b10d4d3e8e1a18c9a9f43163452e4f9f8aba162a7cec4e508d612527cdc46f0aca13127ccc6a70d5a15842c54f97839e33ea7cac84316713e4e3bc8f9184ae0e2a7c7c6790cea3c227c6c0ab0b4d3e2e01680311ab6274a02dc0950132016c3544f899e3e073c50b4f8783620d7c22d48ab88f6135a02ec8ab012a026402e86ac9f0b06c42ff8d248587320c3218f830586189a66fc6b719bd0b0e0d48155014e30da14dc033005e1712119c233045e0a6c1614f838c863cf633686a687670b841d98f3c9f0312043c98d229eff1ac45d24f7d83521172318c6310b453dee1a48341159d3de64288af29eef02e42d34f758bf62d927b9c1f918593dc635d81f30dc93dbe236853f09293db625384d69ed723d447e4f698b1e168a257c49f095d3d9e1da8f6585c23d8e1a38c9a895f165c2e0446988d212ba7b0c60116c910261a384090396239a7afc5650a513d667ac86229ebb2cc43588b1e9eb7035c189495983e225627acc1930c553d5e10b86fc9eab08441904f5382ca02940664ed78e5e310a65cc3a90719102617083b31971101e204840716b927e63cc89d082fb0b9c76b413f93f20034008800f1299027e0be809f027d3d4635787070d953d3e00789329e9b003c4d84f4b93de035c08a4f4981560bfa7a3c79117813d16169882e9e871f345944f41908e37ca79fc0f7025d07166c781cb038a2dd279ec0bb05fd3cee3028ee48b27164c05985a49e731e643cb8b749e6f2a0c3e28a849e6b11fc26e4f338e6a310a798c6b50d662392797c1bf04e93cb62c68b089e572b4c1fa8aa49e5334545914f2781ee3c8a792cf21042a176c33f8f089e47180c25d85d69e4308542618f089e3f022c04782329e3b212c58f4f19915a189c1d38f189e37189c78cc13507193c5e58e87c516350ec60f88cd683970ec40e58d8e9e2b180428445918b221af44204f1384d21de2788c58d0b853c3e17083b31e1b02ec17d4f0b831a1172784c011001a00e2783c03f09c13c1659b81cf0e4633ea781c1cf1b1d3c064238af69dff0af41194efd8ace242277dc32b05f53be63ed86f29def210c5894ef58b22164c4704ef38e3e2f0a778c0f702593bbe05c8a328b37166c4744eed909a2c52775ca1b13ae23ea774c72715b53b9e2fc8ee581ee1752771c1f703e62d7a770c7ab10493b7e1af8edd81ee0c8a76dc1f919ad3b662c685c0999b1adc6664ed7880a0c4a76ac56d09893b4e1bc80489da3102420388fa9d9f035c1914ecd827a2dd2765c6b11081285650a8011001a003c4944ec98d5e1ac458687ed161d3b1e4218b409d8b163c6c84ec390862c52760c4810b453afe75f834f068a294a75fca59069229d275ecebd067a0d245384ebd94a60ccc52a4ebb875227b275cc89311222aba75bc2650ef53ad6344868b00213ace2b0856b0a0d3ac61398c309d5f03842e34ead9d5a29541a98a369d5b0cfc19e8a329d572a743c38a989d53064c0ab4ea796461c745374ea585660adc0e04ea384261bf2750c2731c861de274fce430eed3a7604385670efe278413a4e9b8e6a1bca74cc88d11122ad274bc03b006e175a74ac56b09993a4e4458889161d335e35b886119ad3a461fc8405151d3a2e7458e8f966a1e1c5914e8d83260552745cb351d0e2c8a647cd97191d3a264c589451d0f1ac43634e7b9cf62cbc3c38b1c99a32c8c5378b2d154a1abc4348cd09d0b22344438abc9d07065c0814e81891a140273fc4850a0139f60cb81048e471c643918b1e809b024c0264e7b8f0a1e4458d4e79953230bc5384e779486038454b4e7581fa0c8a739c88b111a2aba738c2830ef139be03481549cdb00ec01c86fc8b7f16fc18a4e1d8eee27843df49d9837a2762617c1cf178d309e54c8367148927b617089e9868234a24f2c52508e127863bb82890efd277643489d493b30a140f349d585ce0fd419a8b9093a307345e049c98bbe2e3a4e2c861185d00664cd80189383261c4e449bd930627124dcc97b138126d64ba89b89347268c4de49b1933e26d24d6c9a71361262e4cb89ac929f25fc4a7494d92e225324a5c969129525264c98948928b263c4a2493392da24ca497c977125d24a64c58928939b103c613408992ce022201ac0250069257e0148e1c809b00940264049804a0122025c0250095010e04580428083022c020404581160112021c02d008501060168040808b00b4022408992be0222008c0110111003e0078088801b0034044401993c200624e4c9cd003127164e480189383270400c49b9937200624dec9e9003126d64f28018936327b400c49ad93ba00624a7c9c5003125364da8018929726b400c494993b200624a2c9d5003124ce4d88018925f26f400c492993a2006203fc07f003101f603e8018807700ec00c40398072006201ac035003102060408018806f00dc00c405992660162490c933125d00164a2800491ef251447b48ed929223b2474c94b11d1247e4a5891e9227252c489490d9296243247ac94b11e924064a7892891ff253449040599202016247ec8fd00b123b647f8058800b23b400248e991d20012735c6b1177d) (ReplayFast.packedGroup 6 0x40fa79cc47f05be25944ae801b065e073c38f8bc31a2a348c35a86b3017602cc79c50a986f2002c00480070c2a4114853c74b110942764ba8009000e002c476899f1092253428889a71196266c6b7896d06ee426e3a690589adf02e46b748ed8a22269c0058009000e23b44b8884f2135419610c86fc91db25d428889a70016002400388ed20ca426e46489a2a0f71f4c03a5065801600240038933213a0ccc432800b0012001c38e88c920ca268a834c5650df94196467899b10f621344c185ef12d206c483448ed8a22269c46488ec81bb219420680dd0625415e01580250b1217ec28449318e861b72476c97506660b7c82b8511134e21940058009000e268c1e8909b1296233c4cd884d130623b432185ef0016002400388ad10961e744c78997111e1ac4420858d138221ec01580250016002400386ff0e361c0c832894e91db260c0058009000e24a4448858f1096263c47688ad0f3a3b2c4cb48ed930602e42f7907a87930f244768930a14b1c5484e509b86ea426a84ec84b131d426e82b83d1004e009400381b11fa6116c09485ff0826041282bc9750a22269c4328027004a002c004800712ee0b9c20290571346426c4d8884f129a42741998969036242944b683751eb604a2852c0070012002c4d1884b131e42744b489a71362213c4a68333214206c4432871d214a21ec834c02b004e00940058009000e17742f085eb025641a44e050a58016002400389b1134e428e4678018a0d3253c2c490690a014286003800b0012427e42689bca13b002c00480071362268c4d3833f0012001c005884f129a10141738865109621344c789830bde02e4467899b06220bf40f880250052073c4b682d51ae2093a84dc0070012002c82b90999086268a84ac40505ce405a81fc3791fa5261e0058009000e17f4309860f130e40fc4a5505792ee14444ba905712e24254424899ea12b144446489a6a0af269c0058009000e415c849c8c91361415e84989a7080a0b9c432800b0012001c84a85fd0c26415c4c35095a1260b9c84a800b0012001c1bb893321262114617898ea12b0ed444290252129425e42389bca12b269c0058009000e41127e9c027004a3f4a849c027004a0cac198833312d2267c2fcc6131fa514468498511083a107c33d80888a2317e445f446788ce1442849c5f91179424622586a69b3f107c6cf508b82a2422c31645f9a11217e2847c33310be21ea846c6870c45422e3ba83a4a113107c843c67d11813e5e38c8f96a0eb02e47f04fe3883e23022fcc9750bf21fac159841d0ff21fd44cb907521123f8c8435089801600240038889112e268c842892ea10f25d40058009000e370c4a450758016001c00488c120ea26f4423884d210e26c283ac00b0012001c2c7858d20e9421e0058009000e006446a89a2a10b1054841c3d107394206422899e9fc7002c004800705ce3f8c20a892e8bf302242b785f911813f8e0058009000e0b9c16f892f12e22d0e1e5839c8bf302243f9806500c61fdc0058009132e001c4a485690ada15bc4ba896700c210544bb8b4305ce225c6e1896700160024003862d125216542c789c1137a3f8c2ed85f9020141fe44c8840a0fb0ab416c507b80160024003862f0c8641e667289288a6f14d429b8cfea0ef180c2ea507593821a044945073841a0b2415d4f9f83621a9c35486111f3d41c633888c0a0df082c20b8326a0db09c43bc506b8e3a21ea5e5c71d179541a62e886aaa0cf1f6c799506593263ccc25d88130a052f2e0e78bcaa0b300940149058a0c7162428450618cf62e9a82fc8bf11821fac3f4905d8cfa022282dcf3f1381416616a8254a0af2e4c4a550558fd61fa40445053867636da828c6f30df21f9c10c504f90d20c42826c6b30d6a2382825c3a705f541260fc88690dc9411e0058009000e1ccc3a689491a3224ca79fc027004a3cfa822c8cb0031410e1df82faa0830efc694503f92fe40f623f9000a04b1cfc812898ea07721ac69650398d5e1b1a80ac4a70d6e405281bc58d206b178c4d450338e721312818c4a71b5940be20a88c0a05b1c14815c6af16c7129c5b15029832218b2813c791003140960058009000e1d346948932a047164c0e881c901764086240847916e9407e2b3862aa03b03cc094501b9a52263a80cc337202f21ac5c950158f862d8a809c1d1179540463d287a300d9403e03480670f79403643385c4a00b219c802500b8e961422804c4a71ba1401e25484ab16bd0f9e1f283e700d9401625390038e261b9a800c58d0bc63dda7ffc5890a0d3ff623584cc9ff716243564ff9877e0be27fbc16907453fd61cf828707493fce1cf83a3056238e27f8c1cf1fd93fbe38c8e869fdb1b247f5c83d05f13fa60c681b29fcf10941ce4fe58c4e18b40ba854100d92dce0e48b729fc732042e94fe1876a0bea7efc6890fee231a2cbc18f02010a8618982a10629127e2cb849f0b893f76107836504a13f6e1df834306020be405a80ad107a0b8c36486cb0f2e1e6423b8b749fb31d24023850496fb1adc5be4fd7801e004401b4fd59ec63f3a7e9c1b102653f460ba83ee9f9f214457a4fcd89261b72781c3491e053f2e3ed86f497d716045f54fc98be2179c5824fc7839e11fc7a84c698bda31a27e2c1cf1de53f0e2278c589f83035c7884fbf8122022c2708a069f7b)) (q (ReplayFast.packedGroup 6 0x353c4d34d698012002c0038ea91372019433b841b1ad242ec82a88c29a9f002c0038009004a01944dc8f8512960d4c869898f0e3a14446a74d698012002c0038ea91372019433b8d6891db002c0038009004a019475489b91f0a252c2fe88ed06c22124442894d068e411a754c06521a6263c0058009000e3aa44d188d7119a267c4d388470bfa23b44c1884912fe25341df905b12660d046948f3f05c202e4497896906ce25c282dc06506ca3f4e3a688849e7f434c68a898e9d533cfc75489a69e7f30ec83090c88a2301940058009000e177486289691fa626c482d89c11e7e0d7c4bd88d711b623444d1899b134e1444850505b801600240038fd3136217844de90a11346235c87389b89fa743144b485dd00ca002c004800706ce211c44288431306268c82d894f1fa61d2c4bd90cf91b20062862c5dd00ca002c0048007020e440c4c185e30bda17bc4e0894f133e43e44768019218a26e442189a31196433a862c00b0012001c00c843b11a6269c33b8c3b117a43143f990c8a207440c0038009001621344d180650bd2235c46489c1220b433c4dc505b8bba01940058009000e17b42ef905b12d1439e032800b0012001c42389b10bd225a41af90e6a207211c4cf506d8fe241b2880c7ed117d43fe0c78102a1fb204c35450fb8e6e312268ac71f1a2943e639c802b004a12ec300850487770eec0e88300a1ef131c2ed4db38e0e129c6d950f58b12402a85dc0650012020c07f90baa1e703fc19450f1878e02d418050ef8e9e4162855c00b0012001c85550ed8352117a873c60b1fa5437e2ca90e6a08f25fc0058007001240fc4a58849129a211c4c180b921a6263c23f86ff208e006468a896d21be25246bb90989a2b073c68a883d178543ae23b86b30d9543268648064a1d307c412850e78cc2170a872c581104923c6478804092e3019421288bf0642230415b8970a1c7109445f50e1894e403286fc065004a00a47eec73b1fb9264e032885b10b2264c4d3841b1bb543762c685c4a1a7002c0048007109621144d189b121a6436e46a8018a1b3188c2b78776a1af130c34490d58dfa0c7c2ed50d38016002400388451362212c4d1806511ae23244dc89a721a3106c82f50cf80aa269a866c35f01ee312a865c0f70bfe30da864c42b085a0222863c0650016002400388db119e26e44d38c23083625c433e8677117e0adc190832906be040a862c06500c222f446082b90ffe10b42b181b30d55430e15a821aa18317b47d550bf86be06c422b50bd83e20ca285dc21b065142e60d486a4a16f106c45f41b9837206dc17c50b58e3621ea2aac5550aed42a623a8b74a13b213c854505d92e2230a82bc58d2011338e31786a292e319ec82e45118016002400385ef0bc225a44e090570cee4272032c06512e214444bd800b0012001c427884919c6268a858c58f0c661692496c2df065a24b2852c7370de9406e16f8cd3865a334a494c27107490dfe44a884080cb01944b4851112f6002c004800706fe270449489a32036269c33b905711b2266c84ed0551179415e2ff8027004a069c07a812aa03714444bd80070012002c49488cd134524a649489a70a223aa44bd4f5b8bfe1752754c8d112eb210c4cf4967857210da494c06512d2001c005800906fe27042ff8677117a230475482b9108626c44948967023a03d484e86aa92cf17fc4b38027004a04ac2ec81a7175924a64ba885f00ca25a4003800b00120dfc4e085ff05be14444bd832d004e00947ad812e86ff0dfc42189289d5314444bd897500c2002c004800707e60fd446088bf125e19ec33e86711d512e161388b849253002c0048007134614444bd83bf06fe002c004800700ca25a42dc861312520dec499897505be0cb4422901a86ff415c4c1897510d616e403289690a2225ec196800b0012001c4d885e106fe184485289a7216221ea859c3bd1e1942c64bf800b0dfe1c3c390899313361f8c37984c5215b19ec45e50a58016002400389b10a2223444bd50798cd2128c2e0437f8016002400389b10a2225ec1bf898f20c7212c854437f85e2144403289690b7224a41bf90571306002c0048007136217844ba886b12f60cb4360885710f6002c0048007214a1c6c4cd894f005600943a79062a0af14444bd800b0012001c2ce90a11346211c671c8d7136124a60138025000e04bc099818902090196003800b001214444ba90571362338c31782df10be0bc44bd806300c2002c004800711b6234446b899b134e268c03283e920c236ac0448429210d01960058009000e01944568929109a212c3ce8983131e39ac4cb4ce3801600240039057136242b44c180b90bde41e40038009001614444bd9057136242b44c188d713460bc403180610c86236c468899b134e19c403283e91a16270461d83970c4d019633886430016019445688bd0f3a1fa467150af87e20e7a856c00b0012001c82b89b10a2225ec42690a991ae268a84ec56301113aa67548089212f0acc1d25081877e326a82bc847130614444bd80070012002c42189a3077e25d416f832d193523b63a590568a23002c004800711da267c84c8009000e002c476899f0a22425a79cc5fd0ba91446288898f11da4202288c009000e002c476899f1092253428889a712ea42744b48379215225fc79c896d2157426c822503f8c26) (ReplayFast.packedGroup 6 0x1742ee807900ee01ec02d885d1096213c50c813f170e330a5aac73116a92f5e69b8caf1462025c04c88cf144a20bc37f882b1462216404c80951a7a1aa432e805d0bba21342d68a0d0fb62874855866d1422163482e8a0910f618445eb89f0a15728c442c8099012a34f4354805d00ee01ec34685ff0bf627c45048bd71d5132be02e85dd00f201dc03d805b1096213c42e8a19027e32bc661ccc310f5428637e86f3047a1d6a84dc329047a0c8a835c1530745417e03c807700f618cc3388a14a0bb1794650505b8f0236fa82cc7910d8d3c2638b8f08a0ab054c31550478bfa017202dca110cee016a81fc85b20771c3c43d50259c360862811c1330262028c082501f8a0e3ff4284501585aa209a808c3e312d120fe3c187648b7f21ac41f85be9fcb2a3455e8edb15693f5e19290c306453e3e00a80ce9f0f09cc3be43d587a60f5403649058ede0a4c48289869e4b0ae421c808510013c862f38ca09e131e0c649459b8a9e05d403645998b32166a758c16302ad1bee2c4873513fa12ec2fd8e5b1e123c847588f2509320fb42a686fb1e7e390c33c86a50312176279fc7e50cea15c237dc7e70df60aa44144f2597a6329c0cb86751c861f9c7994f219e1227f439a84bb0bf6162472d8eb10a9631d432a8bd3194e01b40cb86751c860b1c6394f0993fa1cd425d85fb0b123ac42838ed712b61be43f38e430cf2176407a80fb0092082401a4eb1802e1bcc2e986f90fce2e0a754c5eb10f53a862c486070d453a7e39b8e97841a1bd223ec79708f9367e6238e6d1b3e390a736c7f9083a22fa721c9fd001e003400889b49b930b544174db99b6e2b444688b409b6f232446b8ad29ad32b4455d8db91545343601180210d9d32ae37a86f3096a085401d4c9fa03e189a4a5c9f1001e0044006894a98ff0b7c81d4c3385be0cb41884c3182e203325f6caff1b6e2ab25c3cd0d1955001e0038fe487cf001c1f34b83800e3e3a5c0c0071fad2dd6003901096e7001c7904b6d800e3c224e8c0071e49269e0038ea0933f001c758407f800e01fa4cdc0071d3d01f6003807c806f001c01b4081800e020201cc0070071265e0038e968077001c01d4993800e39b23dbc0070f6d263e0038dc8930f001c6184983800e390a4bfc00718fd25ee0038c3292ef001c5f64975800e2e1a036c00700d925b60038b8092d3001c5b64965800e2e0a4aed02319e123b62538bce91c71c2c80a455982ce0552288c28504e902260b5845c80cb120423c8b7280c3162439a8502805717142ac85c2804f2f044e8802680530734013c1c716e900960038039006e0b7c17089b51b1a24ba00dc1c905c60bf2005c41b00130d741934007800e00240058065004e00a44d380611362431c468899b1372006c1ae90ee80370024003800b003601844d8884f129a434c4c7802512921c0c2888c9f1265009600d897500ca23b401489a710c6009c00d90d3131e00ac012800b0012001c86388d1133626e42c48735109e140c284894d0972181c4c1858d11c61f9c3ed86f10112265c20c86b1111e0ca4420818f05c2273449748e38012001c005801b0052269c46889b9109e253401380250056431c4cd85890a1218444a5834b21a6263c47688630a22378c16a906b126500a600d897500ca002c0048007218e00a44cd90d11371009e4bf90d3131e002c004800700c226c438d88ed10ba144471f80268053431c014899a804f002c004800700c226c4863899b004e25ec014c8d1134e4184864905e804f002c004800700c226c4869898f0e3623b442e801b0a22213c4a6802711c6252a013c009000e002c00d884f129a01844d890c71336009c01281b1025200a44ae893280530194012802905aa092c18f845e92bb434c4c7800b0012001c03089b10e3623b442e851119390186421801b8016002400389a300c225ec46b899f00361824307898312ee25fa00dd0d3131e0024003800b134601844bd88d7133e01944b4835b129a0d9449981cf06ce252c4b2895d003625b44bf871f1fb525de0058009000e01944d1806112f6235c4cf896906ca24cc1ad894d06ce252c19590d3131e25c605c8d1492db001c004800b134601844bd88d7133e23644cd802b004a43d24b4c0070012002c4d1806112f6235c4cf88d9133621244a6897106860d044b4896d0c26416a4b8c009000e002c4d1806112f6235c4cf8849129a23344d3897112ee0b841df8847130623644cd90d3131e40944c3888480c3001c004800b1346434c4c7806500c2269c46488cb133e266c4238361215640fc4c188491266252c4a68347017234544a780638c1e429a030c0650016002400380630032431c4cf836110920182031d0d100c90186032841b11da16e40318061000e0c8c4b883ef08b63e1c0c4810291db002c0048007138201940058009000e23b400c90c7133e210c4d188d911964412476c51100ca00940058009000e3aa44dc8f85129623b44b6835d213641644d886ff132635a420d89a711923cfc4d14d698012002c0038ea913720194476896d06ba35a4012802905aa092c105909b1362411c4d188c9134e415482e50478012002c0038ea913720194476896d06ba009484d89b11326416437f8f851296144479fc84f11c625326b4c0650832353e07f832291db002c00380091d52088447689b11ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c74f51138bc233c2888c86321bd37664498dd8a21f1fb437e506f86ba41ba797c2af1e5d02662b280988a2306f42884597814e165a886c9e921de15bc46050ef917e27a65b6886710d627a454d842d08563f1487790aca213236456451058a0a157c28450ef885a10ac7e2841b15921fa446c8b269f8b016c007800d002225224f4cb6d10d63f144f487f70ff21f8c7218a9f2112236454749e9909221ac7e28a71108a2a645b690ad13d2431e0cc88bc93d320dc8818c3d083a1bd4547873b077e27a452a4fc596da10b420d842b084a3f1488490ef2206441442490c711b22a12884c05b085610b43fb90f9001a30f443f8b810649431e4229103220a4424863910b91b22c72884c8471e8229745559107868230ba882c8bd0e6615ac37950c7a20a431c41986ff0e661ce45348d7514b544161df883713d143be7828d10a18f431c3794f058fee42b2688c05b001e003400889b896db219c435885d21a234447828845108621245908b2b15122db420d910515a12db602d884310922a244238af7108a2c8419183211bb6085c10a8a6d117e1fdc5b680f321dd441641b842d084a2aec1d48fc513d229b2600cc01220543e602d87f7177630f437c4fc580b6083c39d91089e0b016c688885d10d643444338b29167a212c4278b1f150e3f1457190f9159e3c142168425157244148838a6b0e7a44266248bbb0df1441e75d8b1ea20b21742128ab9159e219c75d90c89e0b217443590d11a22219c59e83211e0a432287fc0a721fd43e602d8e6d0836308c1918321117e065c8824fc590ba2cf44278a87109a2bd44258b1f10663f1487c5105842a1fdc5b650f980b6217459e884d15ea212c58f847f109e2a1c4338b291a2221ac8688a6b2192376c192842d0856400452680ef17021fdc873c6fd218f15ac45e4d1190ba21ac86888670b7243e459e884b109a213c58f8af5150e439c5719105074e441c53590c9218e0d7456783a9157210941cf8329031e3444081510790962c7c4268af515c6213c54388331f89439e42e884f150e212c58f90e7220e0d7c5678f05084a3aec55c4f0590ba212c4278a8710ce2ca458f88bf22021f8c7828b30a20f213c543884d15ea212c58f8c911499439e02d885d10ce2ca453590c90e7a1be437a8bbb085a439a882c32b10ba16e441b847f1a5240048638a4ca207016c0068011001e264a87cc85d10d64344422884710860d6c1b2836716422bdc5448a6d21df324452750e780b6230445f8bbb0de2434e0cb8328a1a32a8c4218aa0a19329ac1078b28a18f0d9c1b18a5f10ba29aa61ec05b187943160078b6ca18728fc4268a4ea177070c23986dca1570b9c18a505f86aa106c1905047880a30b27fec3bf1a930cb46a44de583f230ca6b9c1f90d6e40126b2c4250641358607b83590649354e00a81549a7b180c2844d3b81720cc417d4d3783862f1a68dc2e11b81345e1fd8c328b7f16fc4d44cfb837a07a266dc0f718ad332e055830a998709cc3bc4cb3841e03dc1924cb1840e0c82637c01301a531b61fa8cda970f0dbc30680cb1ca928c620a88be945b005c24c4a2981c2289616f83149443005c2624a1d8836321250cc71519f526163f18984942300540664a0da0163ff42834a098d5e1b92502c1ef038127f63ca88f893eb21943578707175127c612a8253037607b204cc46f098d025e1df82df05f5024e1518b5c80ef129c6f2405d8026055202dc05b141a01dc516805d0bba182430585f30c0e28a44f88a111412232446b885d11aa28c45028a25196621ec04c809718dd016e03b8a2d0126016c51888c900ba184c514417f82fe170a23dc63908f6168a2d6c339062d025605580d70255016e0498077145a01743098a2900b62354512405b812a016c049805d0c2228242ee85ad13ea28743958d1b143127d62d6809300ba184450486131452016c2ee8099012e2e1c41587811b7e27d450c86b70f36288204ac077145a026404a862f20be1aa24fac097013220ac3c084a70dfe21742c68dbf14321d0c4fa8ca10dce326432e81f9069e230c4fe841b14092e1e049805d0c22282402d84a70b5a1bfc3098a2910ba1f046b086e28b5b016c049805d0c2628a442e86111412026404b882d0f821f8c6b08a1d094e1c3c37140938b3a01dc5168097170e16e402e85ad1452185c46a88c9144a28c40498a1d0e6a1f8c6f1409393e201dc51685ad1452232451888d7140a32cc5c3885d0bc635c44f88077145a16b451488c91462235c5028cb311aa28942ce805d170e16e430b885d0b1a178c04c80970126378c41787dd18da32c461189fd01c2171464c849d0e221b8428189f5062a1b6416f8ccb04a932c603b8a2d0b5a28a446a8a25119228c404b859d00ba2e1c2dc861711ae28146f187dd1442222404c882f0f02025482f88bb195f117464ac3a7114516b602e8b870b1a27c42f18077145a026404a8cb10c1e1aa4504865d195e28c44658a25192a359404b8099105a1f6c2d64caf8cba16342f18d170b1a178c6a98a0511b228946b28099012e1f8c69d4c95970e27c42f1860f0e7e1d343998a09143227d46d98a1c97af0cdc16f807a9727037c33585c2970f28445c3904714512e1e03b8a2d00b6325203dc3fb172501e6292862280ef01dc518884314522f5c02e85ad0f3a35ca03bc8431452) (ReplayFast.packedGroup 6 0x183c46688cb14ea2a143a590a71bc60de41bb82cd00923acc09f518f8c1e163433e8a8b119a232c53a8a85214e0d841bc8a71146a178c070900ca1df016c307884910862a24423884523261ce42b584b50dea2214877867d031a304454588cd119629d454283791ff616240248c75201543be4248843151204fc61e82a9117e2a2c4658de315092f26350865d108e212453c858d10862a244228a7f0bbe463c4e48a8121de2f248c9c84910862a2437986fd0e662a144658a8b0cf619f461e88bea1df212443190ef1515463e23f85df0cba16348c78ca11501463e2b7918b027e19cc53e918d8c6633fa8c5c7e70ff245ee5428f0791962a2a608c67d0332063454588cd119629d4542837718491a8602d884910862a244238a79108a29fc8bd8a8b119a232c53a8a85230e29dc783917715021ccc37a8c110e3e294c80a837705aa0824442882d0c261a84025846104aa0a540f64c119092211453f884714f2210c544917b1516233453a88cb150a461c53b917715023c1c39986f3093a11fc2ef88630b1a30428c4c5230a4a1312608c4dd09ae171401e857301ae20b416a8a53007e28d43098379182145de2ef88630b1a1abc2538705194222cc3714f07908a212453f884714f2461c53b85df10862a2444388630f8245dc8c791890ae6206c8c68845109229fc4238a79230e29dc23f87e7027e06a422f837906ee28d4529871f1e0d462602d88631092211453f884714f2461c53b847f0bbe462c43e86131102012c8c981a923121aa28c9ca77231e1f0409f91290fce0ab41298a8118ce46462538c52a31f1f043f2918da30a2a028c5c47f0bbe1a8c8c4c62f19fd461e02d874b0b12183c85386a306f20ddc8c0c0492016141c2358c74a2ef21244228a7f0572461c09f81910832104c5388a7305ce45dc53b8589230145de3e08847109229e42c6884514fe177c23f917715061f6c6968a80a2ef21244218a89108e29e44228a7f175e168c285863322ed461e3e087e50ac62a048c08a77230b129c8c1c70518a5460630790a70897112c355517d8e9645f28bdc847109229e42c688431512230445e89e9057245ec54288d914ea107c20d8415027e29c453987f70fe62234173917f9502370c541517d8c1e13fa8bdc2b91092210c544884514fe23ac3f187e91b2e2a0c09f8889085210b4539917996b629c28bbc62d14f945d653982e714e145ce2a08528a2e32ac40e78a569cf339e452a516f832a10ba8b6c62d0c4605a40aa516b8ba6459c2ea5169814e05528b3c05b118244bc45e51658e0a1c045705163950a29e45408d7714ed458602d800d1701457e07880d30265139e27384ed0aa1457624b8550a2b736fc570515981ea17528abc20b0641455602d8271130d454e2c68c7ea2a31abc676514f977a2c528a6c1972251452e0f88a08a29310ac8a05147883e10a456883a91575451634491438fe622f28a0c7f5117d44fe15c87fea2731a2480dc4b70ba5245602d88431656211459086af10922a244238af7221a44e480d88bd057224545d6913b0fe61fa42b18b3316721e0c3808cd90d8e29b4239847f15ca183c3a884fea27b29b47128ae49c2f0cc480b4915a03622f43e083f31086446c583884915122114590886d083e10b40ca818b08522b448688abb1b420cb448a9017149d24563578e17122a2b9270bce171d7629b280dc84710862bdc88d8b070b1a21145908a2b13422124544886d0cba19ec0cc913b05321074215842715a2434455d832d20360ea407080e501c6293c75d8d8f14da0724712900715ca177c2e05139908e210c57b911b108a2c844248a89221a21b445f88c10cf619f43389129162a44e486882df22761fd47358b32a277016c0078011001a268a89cc05b0cba211c4218af7160e1634595884506420ca41b2888110fe0d9c0248a4f1d063c8400a8ae5226f1334898c5050a0e151424c511ba26230ea886c843221a27a488d9131160d44d62b688bca2672364560511ba21a446c898c05b0bfa19dc2ea88bd0ba644be0ca8baca24319dc45e511b80b644344f48aff10d22a54216842b2236003c008800d1381446e88689e915fe21a454a841b158642b43f488d91605443671d910d2242446a896c04704a944ae0238252a2530adc862512781fe1752891ca8f210228da890c869108e211442488bf118230ec57e8a9515d229ec89182b7218a065c8908322a18b016c86251258f0e1e4458087dd1605448e4248c3b14f6211c5748869152a211457e832122430d941b38a5f1922290288fcc911495447602d868b1d6a003c0068e43007200dc194511ba21a446661d8afea21b22fc43588671536211c5778849150244345b688371182446459387eb1f8a065c191836706c2291c8408ac8a233219c5b6910d10d62a6c460867d1f8a0adc19083612211445e3c88cd89fdf1e0c7f7407b866e01ea647c75d191d36261988d889e8f1c047a350138f16404a66fc86119bd1ff602d816500d91fee3fd80870ff9445638b8d7480530084014406580420192803c033200d3f861708fe09dc700c4771407b90c601ea6d9c5e31b653bae170907493232644775483f8d6220fa5c9c8631725242e432890a9b1321ac6c450818686420283cc86320f13e0638c8f809d3b15bc74e4eaf90d63aba4fcc70713f13c263588f089d3f)) (q (ReplayFast.packedGroup 6 0xb3416a844f233629ec2c69179234204fc2b785671792154427b875880af016c4258a7f0d422a1c42c80570fce1f9409f81a9195e0b4c16a88151036263c52988ad0d521ab438e844f234217748e5cebd10f532be02b87e70fca04fc0d49115195e29dc39a8589105e229c452845d23930664354511580b606a4230845f115225dc0cc8e44995f212c53f86a1150e1c6c4268a790bd6216471f4057909629fc4268a790d422a1c42c80570e6a29dc65787810f3a2a0c3588b94995f1a845438859109a29e402b873514ee17ac4258a7f08fe32bc78387370dfe20ac456844508a6113c35491150d59466e33a8679027d445632e86a1150e17ac43d8ebd0646035c2e68f1114f53c1e02d88a51f62263a657c05b103a161c4bb88ad0c5e190c7b48a7c80af016c4258a7f109a29e43508a8717921e044bd88a5035e015c3ce8a7b150616342f086b1195e16245ca8a76995f1bcc24e86a90cba170202bcbc90f021bcc4258a7f109a29e43508a8712b63ccc2608a7708fe1c6c02b8e8715052f2602d8827104a0b4c2c3898f12ee22b202bc05b0f3a1ddc412853d0a4e25dc02b46a190922114423884314fe29e454486a1150644547838a8511d62a2c65787331df212744668bc914ea29ec2fe91872336221453b837906ee11fc51a8a531b631c7c6d840fb81f601f28d6c195015146a63c085731049466e4248f07150a1a845418caf0fb63ccc53b87331df213044ad86f5222a211c53c85dd0bda175451a80f101ea265c109813e995f212465791a8941b283467ec05b048a0122657c05b10921a8454191151e0e2a144758a8b150221844218a89110e211c4228a7f119a29d42fe91870baa174c67e8a77093a02643c089832336460c0d787c10d561a9c3bf8581104205d46578c63235933f64248a771502211453f87050d422a0c88a8f07150a23ac54588610d5e174c24e809919fa1dda783d1151e0d471e6df8a76a38b10141738318a38721f435151c18b161a8a8dad14b064146c62f18f10a22b21243508a8310862a2488a91b50fea1f848bd51ab91962a128d0c19703320c8a8cac28305ad445642488431512211453f91150f222a143c091b10d422a0c3bc91ab1516233453a91b5054e46f4413918f90fe117a88ac84910862a248d58a8b110e46843508a83108e29e44228a7f119a232c53a8a85222a46d48ca82cd14ee46f46578d75231d46fe3828c92995f21244218caf151146f602d8699035e260c41551bb841632128dcc58d0b1e29ec3408a7ca363066442486a115061ddc3bc8567235b0ac409f4d758e66467a350d1ab0d41301612b87668d4321246028a7b235a1a82602d1b9236246b44248d75150a18042ea85d3096e04fc0c48c04a37321244218a89108a29fc3c386b1108e29e453b847f2372367454051b9908a212453f884714f229dc23f91b1235a2a2c6ba8a8510862a2439988cd179229d453d895b0bfa04fc2ea85d3110a06a407a849d06ee1aac51a8a530ae617b438f84d6a36f082412851b1a35a21245458d75150a211453f91b10f821f9c5408861236e29dc8c1849d094e399453d51b7909235d454291ad1516210c5448845108e461c4668a74a36321246ba8a85235a2a2c4228a7f0eba46c45e48a7b0bfa174c24e91b715021f348c18a770b121a8c3a5805b105a2094163897ea36f21246ba8a8510862a244228a7f0f0e1ac44238a791d3e3ccc5298a77236711fc8d951ad90922a2c8d691b590922f2488a8a7b0cea04fa8d6d1ad1092210c544884514fe1e1c4238a790106465453b918f108a212453f884714f211fc6ba8a8510862a243c386b11d3e294c8d9c71f0d8d46c6424886110ca2a045388733235f085c37a51ad8ade1f048d0865d109235d454288431512211453f87871112445409f82ad05660ae43f38a8110c2233453a88a3074e0e7422c8a7306c229c48d3c4051171468642488431512211c8d08a78a22b21245e4867914f535d63ae8849100e469c783856f23561fec4008d75056e445437c8a77097646a2783c8491e0e446c3508a7a9e0f21244218f071511469e42488431512232c54588bd1092210c54488cb234e2a2a8d5c849223646a65e48a7aa34f21244218a8911b222fc53a8199234b10748d1c67b027d4456422884914fe1ac44218a89108e445453c4d75908a212453f86b110862a244238d7514f146863198bc914fa19b453d4d758dfe1ce46ba8a76a33f066437a86f3233b15ac61e519b9092210c544884714f218bc319862314f94666148839ca32f129c3e68c52a31f36fc540518b80b6149428e814b02a601b4482807ea3031f344fa5033a0661bd2769c213038132562b7867d0ff204fa608c56f0cfa1fac09f4bc990922114423884315121a845e48a77182219742dc8a791da615bc09f82ad0572462c8778a8b0ce21fac3fa8a7d150a39ec749863311b229d48c08c9508b146062c6836106f229c481a8a34a1df016c30788cd119629d4542874b0b12429c1bc837700922832608c05b0c1e19f40c68c11151623344658a75150a3fec3a58589214e0de48c04ed380b621245e48a770c1e1a844218a89108e29e48778a81232a19f4608918f1516127446688cb14ea2a143a58589214e3b4c28351959092210c5449193151619ec45f813f0556107453a88d9150a1d2c6f1519380b6) (ReplayFast.packedGroup 6 0x49463088d6101ee3b7473389611879493e1ee83db00d94936313862302961474036524b86ce0d9402445f78bee174a720c3d71c81492642d885f1535491e9238a3b067228da923c351067e2a3a922ca4906a22b2a7f4c6ad1fd21a8a921c897112a2aba920c28704f1475621591d4a47f19544c14ed58dea3b5437c523d80921402137c26f001d48ee22388bb0d5148e642d8dc0a46f1fe445f5235879e0f3403652338e5e3002918c3d907ae01b2917c40f064148b652f834f158548ae330905ca4531f7c3f0800ca44f489c53187111631489e381871d14c94046590871d14d9016e02d9010920b016c482459b80b6166a003c05b000d0f9e02d83e69707016c5c14b8180b62e025bac05b16e92dce02d8b7293a3016c4e849a780b6269a4cfc05b133d266e02d899a801f016c007400d80b60032008c05b00213ad602d8eb48f6f016c3db4dcd80b637324c7c05b131d261e02d89869307016c4c14c7b80b631ea4bfc05b12fd25ee02d897a9903016c640497780b625da4bac05b12e92eee02d8bba8093016c024404b80b6012a5d6c05b175901b602d806c92db016c4b6496980b625a24b2c05b12c948969118b2110862c7a911c84b108a2cf2910c6a1150e214c58f521f80b60e741cf826b029601b290ec70303a22f0414082f8a4371cd43f2921989721bda90bc05b218a0034008800f00761bda90ac6af0e061b1a325c05b0c96191c0364cad8bca32b2101c85b10be080a680c6b11a01484e14881eca4230d8c76e4f4d80b600447a6520f917e44a4194520d8d4e1aac2a3858aa41721a46a6520980b619dc61d88bd08522eb42e943d580b60f52903c29505260c2a902c05b0e72140c27f86150091480e02d89690ef1480602d806d12ea1464311462980b60f641eb839700da25d428e86289e9f016c0088f4ea25f016c19286f9225e1bd28ffc5690c5a2f9c31191fd82d245a28fdc8d511ae2b326eec1991bb947e615b8218a3ef016c328865500d947d6323862aa3e747cc5a0888b162d47ce4438891162947c659c8887167547be5898891167d47b63be8777056609d28f5c05b001e0034008892ea3d32b2c4688b30a3cf36e459e51e5954e234455c500383f2400a7e9c3771fa5478e2b2846f0a4d47863228626a3bf005c2908276a3bb016c28e806d0c8a051431351db8e761bd25eec73d17b9476607e8328a3af076c75251d58ff2231a8b4c18f22d13cfe2c08f3e9ad706646b551b98e561bd26bfc5eb0e3635fa8d2c14b0745468e33a901aa2ff1f34541512b8e9e44aa8bcc0472045384e19f8a709ad706443134caf85aa37da608c1b10d552db63508a87195e2a2c5b68a8911ae235453a8a851822107c20e9061027d2db66578a8b0d422a1c4258a7f22fe2db48bc88bd0572384c54287e3174e2a0409f885b0e06107c0c5842d14ea29c419c8d6b0d4d384e5b68caf151645e445e82b922fe212c53f86a1150e236c38a8a750836107c538813f10be158c35486a3036217747098a34a2f32db44258a7f195e2a2c3508a87117645e4538885f23461a8454386ff0e06467c54051a3995e2a2c5b68199234a1a845438caf15162db48bc8a71109a29e45a3867714f6178443d5179833210ac8d14c958e9e20ba5b6ccaf151622fc4268a79118246e42b7884b14fe226c3508a87182230ec33e8671192a2a1453d9129027e29f45408b4511b62db42f087f505661abc53a8a83210a2254539917923a738fc19051d19c7e11628bfccaf15161a8454388a923a62a1446d8a7522fe230445f91d10cfa15bc156813ea2ff213453c86a1150e474c542864314fa163c46d8a75195e2a2c20d841f082a10745388a73027e0b9c44c867b117a1fcc3fb917ea3a7016c452884b14fe32bc54586a1150e474c830898f18220fcc8ea88bd17e21f043f587dd1502365c09f885b0e0610a42168a7314e22d1c17383130dc621ec24e85bd0bba174c53d51d58cfa1a4445d813f058e20aa608ccaf1516230460888bea3a7016c4548caf151641844c782d323a2107c20e813ea3a323048cdc69308b932be3508a8700af232446788d115122a1453a884d109629e453f805715021c0c075832b195e06c451a91158bde3262657c05b195e015c54080eb06564454456898f05a6213453c86a1150e11748e885dd0bd6178453b8a7b0b123c1c35582b92335474602b8a8101d60cac4258a7f0d423304543511580b6212c53f86a1150e1c0c357884d14f221643c0897b114a06bc5ca887b14ee17747fd40eb80b632bc07586a1150e015c5408859222a19748e888ad0f3a25ec54181af0f9a359c22d51d180b6263c34991cd85a61182075c88f11222a0c0758a7ca22b32bc8e688ad222a190c4488a7ca39b016c4bd88a5035e1aa44108460a22b016c65786a1150e21644568643131e29f41698461222a116434e869f07e63c1c3e08bad0ba629ec8dac661117132be02d884b14fe1a84543805715021c0c42c88a712ee161c65781b1088e114c2288a3510561f048e691b514e147364268a790d422a1c2f7884b14fe1c0c19f8c98995f016c1e88a73112625dc2c388a71152212c53f86a1150e015c540870310b21aa435685dd195e20ac2b791cd239f0cac64c51cd88be445415c813e995f016c4bb858711521ab435483d114e6229c4258a7f0d422a04357884d14f2))) (q (q (ReplayFast.packedGroup 6 0xc0c06b80f701fe03f45288049015a07c418f831d042e08548628b73135a0444591885115f202e40da84710ad2212c3798b410e56080e46a8b3a836b20d46794111839e08bc115803f057a2b9c0da8af9017204440ce843f08be2b4a0dacca70bea158473f40ad90b22174584830301ee294407e885b165a03fc439887110de27ac0ef8a8b134a2f4459d928d0dfa1bd4799849d098613043958ae722c226b4591803f053206d40e78bdf015a08bc26e820308ee248a5e8c85910ba2c2418180f714a2035c0ef8a8b11aa2d044268af917a232445914bd190b2077c545885b165a21745848c1315ce12ec5e84c13817221cc4388831807e044a181c22110b2216c596885d1612077c43688311c6e0c0c1c28325042e08545c18c1313590c0e42c885b165a21745849267042a10cc20c8417001e130c18185daa4cf2164418885b165a217458489ad0982176c94e885d10b22c2420c84170cea004271bc85910b62cb442e8b091e4e013471b835f064a499c9484e3795a636e446d8b3b0bfe17542eb812b0cea19e426081ad0d3226b44bd8433001e4a6c5fec2ab105520c6110885910b62cb442e8b09002602a44188f27009a17fc86585d50bae04ac0c99283035a085c0ac842123b120c6009822110b2216c596885d1612077c4188bfd23b2064420b92831e7e33e437e4bfd90b2077c42e8b0910b62cb45288873151638dc2ed9279097605345738abd17fa2be405c8eeb1a2a2d044258b229c6f085c0098b82906321b41c28323064a064410b8b8324f1077e42d885910ba38dc5848b2d1062077c94c84c3253e4a5c94a529f8ba24a7294cce3710b2216c42e8b09253220c494f8197254219d48b052a1965a085c19086fd06aa4a34945529f90b2216c71b8b2d10ba2c240ef929910624a76194821717054a6671b883103324a6461e885910ba19d4584529990b238dc41881df19f2216c37e8b2c99f306642b782b91883003400889ac83bf20c442c885b1c6e2cb442e8b09042a077c62091190ba20c0e94d86fc83bf216442d8e37165a0854418885d161221b45378cf903be130c2e88329064a066400782b1060607020efc21519d21bf42b7929b0866065c8b0928d1d4a077c3ad4cf990b238dc42e8b0910b62cb494c8215106220cc25d8ce90dfa1cbc39a856f16462cec94d8433032e45849478ea5166a070c67c529b8ade066415c800ea5331bfc3938ce909762b9a79fc0fd0bb520c6418885910b638dc596885d1612213c79f5297883230f41aa841722c20c9279fcb411b72235420c841716763cfc2619293801e4a0a79fcf3f0bb54a4610a89ac9e7f0c7c94686fc9063216442d8e37165a2174584883114a2446453783532526176c06b80ff01fa174c42785dd16824a4418e8217042a45844d68db911aa2cec2fd8f3f15ce144c01f924f08b6067408a5291a5220c82949d29318124a564278db8a527130c07f9161042e0c84427929186aa36e2947c7f10fde4582946c7e50fce4582945cad311b62cea944c82d104a0a3c16b5287923e23f271bce37210f10b4843528591aa2c0a93ec7e311853016602839ca2330d5c6ed4e3790b6217488c842b1c6e2bfc78292629c6f446471b927ca5071304261800d00754a0610a800f0fee398293ec67724fa176a93fc16d036549f65d69120a4c70044006800f1381446671b885b10ba0ca49319118a4f7235c5955279842e2dcc2ed52778fd244a275ac5130ae215142384e379c6e03f433b8eb5117a1fac3f48b808aab13742aa84e09d6b3ad471b885b24ee2c9a16dc25304a20a2c16d527790b630ec20d88db159149d646a8b2a9fbf0d5c8ab4eb59c6e49ac7ef86fd0986174475a4fdf9c6e03f418f82171fbe2e02939c6f5042e300271bce3710ba216c57f926b24e610ac18f91610ad61bf2939c85d10b62bfc938d26b117d499646b8b06a3ab0a2c16c50e78e7a1bda75ad1d522c138de42e885b15fe49ac45e4dcf8abe13124e8c2d71b9d20c61ac89d11062499475a80f324d649bc5c08e37010208548734e379d6a03cc418835913a249949378b81097e38da937c21708560c8271bd26513a23ad40798e3724d71fdc3fc91609c6f27449328eb501e61bf418f8217106238dc5c04eb593a20d641928323085a30f433d885d13a249941ac8325042e20c410a8039064610b461e84bf1d6a315c5618c0f0fee1bcc9358e9b24db236c581526b90da2e9c429875a9d6b3ad42ed526590b6217457f89d106b23b74216842b1f8a1a2489ac5ff1dc920c64e8835910b621740778325064610b461e883115fe1a2489a85da90632744932885d018203bc054813518ae0d641928323085610b461e926b15862ab41f988371062213c58383af071949ae5b986890bb52746932835910b6216442e8b09165a3b746b080f7042e083c10a92670072030479380a9009a064409489d1086a06ac0ac526790b2216c596885d161203dc2609266a4cb0d6442d885910ba49945848b2d1dba3584211821716e649a607b92678bfe175a932c359084a35941918edd01e62bfc931c217218a1fdc45f526190a62c8a8eec67323b9497e3f082cb105149761ba81b1025937fe3818dfea4b716344318840a4b30aa416c525786ee116422d82cf02de01b283dc72710f522ae3ea907a8a6f14dc455525586be312a929c7371b91) (ReplayFast.packedGroup 6 0xae41588778a61b005c24c83ed00d24c3297dd2fb16814cae430886515354ac69588af8a61b4c34994c19903221892986c01326194c9e216842b001d4c960b28154a6474c6454253219ba62c24596810b15cd4c7e1708c4ca63b2cbc58e8b3914d21e1c691531b96522b8c59888e316094c665408a7b1506238c53b416b825e04c40b580d2a61f02b49878b04a62f2bcc2c68b02a62b2bc435b8aee971f2e3c5845313955a1634555531189ee13942e9530f815a219c594530d82aa18aa985c3ed0c554c266cb86cb26014c1e59a8b41191e2c8a982c84925de4b7c981d30125fb365c97e530196362bf458c8adb25ff129c66f52fd8d96323c54181cf14cd4b7e7458b409ba74b7c6e98b08a5f7221c4478b32a3cf4a8c8f352f98d962c7a7a1cf4316614bde58d87cd16314bd63428ba6a5e72cc46478b1ea5e30b5c41552eb95ca4bac59c52ef96422cac5368d1915114bb65378b23165a445c54552eb960e2ccc4718b2a971f2b9c57c8b8f16594ba659384a715c1374e4308dd29b2f365c58d86b716312e9659c8b33174a2c82973cb4116664b9666b8b2aa5c72cec4668acca5c3221c4448b34993f1b4c64f52df90ce374a64fc017193e4b7428a86210aba125427b86a2a5bb19bc31152db96722cf45998cc916414b665768af115e6332457a52d7960a2bf45818cc916014b561f68622a5a74b4c435886915fd4b4e54a886715354b462538d4ca59f1a14966c623259715a445e52c9815a2a844358b04a58f2134962c6d309314b0e2a28492a5832e8c18852bf80da14744cd52bd832a063c1d252bb856a10da95cc18f014e04128e2c86523894ade595863316194ad6034806b07dd4ace0e78341045d4ac62f0866d1611100e19580ad10f636e42f7836b14a11006200840316b940ee056834b20751f460fb87d10dc94abe33c86751883003c62052ad8a8a152c35652ab85924aa620b845e90bf0b5439b825290b3327c484862a815b02b442f8858a54f1f7c3f09160a54b20ac41282a705061d0c16b52a39b6e492656788cd167d447667f85a30b1e2bea6eac53d08e1367e0ec91b69817162460548599baa216455292491b3e4472950c20902214a7e37986fd0e62086294ec1e10615447688e9291153d4a662e985d5098603d48b0529591aa2a8a949c67711854a4646d8a8ea51b12ec37e52198e621bd2766c1371d99439e25d90e6a23b216442f80ad154a492442d8dd490bb0ad410c485b8cee2fc2056c85d015a216c88e9218a50303bc1c25267885a19f44635219a4321fdc3fc908724c5486645f88bd085610b433d9262a23b216c056885f17bf2f7c344868b223a22fc2159102a23b2f7c34487f9117644725efcc471846230445e8f29085610b43f19281001a2f7a42dd21910b602b46118ac924ce236c5935267918210ac933527981ee17fc2ec8c3b117a10b45d6526791822e9c2168fc4a43302b442d885d0cee2bfa852c35f064d41f63f588bea09717d480d4f3f84162872799c04b04953ca6215842d00213c9e39e8ca69c6f106c9084cf98592092a673ceeb148d329e3fb92189863083c5ee4c138ba20ca25efcd1117a3236c00c487381e60c9a438c7e3214920de260803a887f17bc2f58a3c83bf326c57c41b5a2521be2088c7310df103462618419082e4a4a066c4c10df902b642c885b165a217458481df015a03340888b3b11b62b4c068801301fa06d441a80d500ce05ac0b8843f05b2117420c800d250619d479f443f842e105c8ec40d181a2034c07b8f270bfe06c403481730baa1ab433a858a82230334056887310b2216c596885d1612077c0888b411b7210fc06880d31e4e0d7c0d88f8502e2118416a804c887f387c05581b501aa05c421f483586ba303a21fca8b1fc22af4181c40f073d06d607e8302822321640668af9015a02ac438883519ce216405680ab10e6077c5458837022229bc5e8904b1159044642c80cd15f202b442d8b2d10ba2c240ef820f0e6e04440da89ad17be47641b180d502d605c445686f519f243f2066c0cd087d2f4641b87ab1e5121be107835d0e6e21ba066c85910b62cb442e8b09019a03dc181cf2706be3e14607804c819b217442c8b090be602b442d8b2d03be0c0c5e8820f06ba304c5ef8cb5064a004c0ca8417019a003c0b581730cea1a9a609c015098203342e986f900d205ac0b986750e6e162c3564bdf864a03f44d64bd190b2077c056887314de02ac5458851106e3ca2491c97711590c0e25d8bd3194e03fc07e867522c230c40668217082e2f7437c86fd00ce05ac22e873520f902b642c885b165a217458480ad14de083c181843f109a2d0446a8b3b0be61cdc16a8c8b1f4e2f74025486fa25e32d221fc84d1b710c0e42c885b165a02b4537820f10ba2c2457c8111036a26b407e80a923b2303c0c8835d15a6236c59d87371d3e256c00641b590b22be442d8b2d10ba2c240da8b230e62076c6748c4909863a94425800f1b72106465a41b590b2216c596885d1612083c5ee8ae710e2077c545883508fe0c0c07b81b48607216442d8b2d10e2077c5458835181e0d8c0dacf7714a1044642c885b165a083c42e8b09002e13045ee86fd0df22b9c398873716462cec46d8ad30222176c67c8008822303fc9478f09166902b6439887110de077c42c8a8b10b62cb442e8b090442)) (q (ReplayFast.packedGroup 6 0x28149b48485135a268c9bc874b20894da67b79368a74b19c499452eda5da2cea994d36d1ad63c6c2728a0500f22e649268623128a09ac7b7884d274a1de44d6807f01024ca489d53a5940a139478d8b9900f201fc0408d6b109a44ec926826b0dfe01e403f8d6b010200e401d910f1f8a1abc23987790fba416400c536d9e3613941f693698efa0e6c3155329a6d21d2c39c88029e371b4c78d4c5598aa003278dc4e5140a4ca442693a3140a13949948d6b1e36211c9d286230a464db29d2d3a3140a13949948d6b1e36211c9bc4f1ba746281427293291ad60fcc5b591eb0022003489d888d10aa2db401283b50ce23c6a9d1d32d09c94d3e59f934f16794d9654c833f14894ca61f6932927424d9474e8622a6cb0fb49b253a185721dda272c6d309c94c2e434930aa73f26c44d188c913592d4e5cc8b530c454e76006856720a94e6e4de89c1129e4dec4a4539995124e5e81d8a4ea72b2b9c5458b2d272740ec528538f96662a8c5958edb14d94e362ed85d30c0a165a9bec8c915ee2c1c5958ae526f7163482e4fe595663f9452b533d815a4cf459f53798cde3104008800d2127424c89d53719002440a9b7c5e50bc22b52101c20316822cf44678b389e6f3cdc545536b8a7e11b42495309a2d218925f6ca9517da297a983cab9150e0b841c652e3a5c64cdc96dc8d915a54aee57385df16113a265618abf1592238c5664cb985c232e242ccb4110c22caa27cc087085d139650284f91ad6139442c8153109a2d4c3118e8908221054423866f26d63102744c4f909ca281442c815316a6188c1cb884d02960e6c6b5847325b63a2421b896725760aac03f846b090a122403682970cda1bf40e186ff26124c1a9a3c1f920093a2637f842716d2004474452db884a4dea8bfc8cd1a212d4e484846d0101139627c884d09f22d4c272884725b545c68b88a72a18717cc9be44e589f2211c2724e7da2fe2a02272c4f91ad62d4c9b78439010e0ae415a937105564ddc3369379105613cc2a284e5092a005473e8dd70d320fcc23986ff0eb2430c055938d08c20e9c9a392df271e4e4658f8b3115c62c148cb8b28a71f232455d8aa315120b9c19982faa71b0da41ba92df25e64e2e5518a89160e4e266c48a4ea70f2a941998a8aa18735ac21c82ab0b3a0fcc239925d10aa2db442c8da102aa059c230832b25be4bcc55190c3202e2c1a272c4e50df94dbe9bc8b5309f235ac20b884726de13e47508f6f0c454e165918b0915ce464459653838f9a22e29c0c347185d4dfe0068996a6fb17542e9916101fa12f401d537b908e479a272c4e526814de627c884716a6479a9bbc69510554dc604389090c454d0623584c4a663029c08152f391924bca982cb330f9a2caa5a9c67116a54b2e54288d914e92d4e31192cb121113e61f684f926622d4a96acebf10f52d4e5a983ed265228149a09371260a4b549b99376a0cb1cec832537788e61bfc24b87390ea2212496f92ef0cde232c9bac00d00314dce3378010a60b28145a9937126820fb499484730dfe1d2c3a68733092e0044311867f26094dc69a083ed26524dc29b3d36713614dc696a936f8cde4db6620800d26d744ec9b4c8c91e994d9e4c58945199200629a0c3ed265211cc37f8b6900220034744d13b131625143c38e88a61707e45be4b5389f20fb415c8411084e0aac3158397115a4c2a5a3cb4715420cb45674b47968e2d4a985d34908e61bfc415934089f313e41f6932926164b7473753658c5639be008800d1cde12628c9c2e124b513e69a48c9f07da281404182b9056a0aac315934b09f2464c9b2882b10861bf43aa884f115a484c221824aa6cb020c1f6862b1aa6464a9b1d3631126223c55a5363957a225c59a535f815a4d7c59f5353815a2ca44308b3e9aa722b44278dc702ce354c24c519381060fb4315934b0c460ae423986ff26a619c496d875125be21248c98b2116664d8659c8a6d1f2e2a228c9c8cb263a464a96dc47325b6080e101934f167d4c960529324a6834b7c99b9340a6bf218c582535ba62e4d6c899535d95fa405c522535ba62e16349acc8d915853a6674c8abb112e2cca9abc2e726ab16346e1535385560ae49a4882aa6a32be45738b2d13922c229a7c8cb166d4d3656f85eb15e14d2e24b849b002a39ba9a4c4f30a8a126a9a3c2ab0572493c9a2c5451055327e272846b092d28165028847193d4d0e5a093419672234c568533b96462a2c5378b2d1d1e3362995d32b154a21a459641dd83ba0a5a64fd33b140a213464f8d6b001e109c20891e6a677327c6b5800f056230f499d86d70381080e4648202a6374c6c59b45cb8b96131299dd32d140a211c5028083056a0ac40e0801326760aac42c815502ce058c033884d10aa07bc121846123cd4cfe0d7806ca66b39ec99a8b20a67b02b44328aa0a6774cb464f8909261b19c43114a05993e005c9868a050dae4ccc99d800f02a2066431289090a3a09cc24987790e5e1d04401533b856a4ce613681c0a667109c214800e940b4c3464f801708e61bfc24c83ed092e01ac7c386230332003c61e826d0822109c99987510e964ce44278a04a6734b7c99b8b21166629b47f78b38a66f232c971533596661e0c59c53338332003c213841123ce4cc631592fb872e22b2970d2e125f54c36369930ca65f3a144498abaa65b) (q (ReplayFast.packedGroup 6 0x148c86c543584ca50ce1628296a86309bc0e0542f806e00e4004542d95160d1456952dd8a464b72a09caff1352291aa07c9a91491500e5708a4b153e4ba46e853b58d7207121c8c391160a2bd42f18a4c87234ed457485e9147d09861c8838d053e09829fcc3bf154d4b663ee88c2a50f09240944e4d82ce39325f6caad152a2b0c1fa8beca11b2a446508a9a811305c404441d3a50e074a737ce6f15253f961738aa09aa7440c75189928c9342343248d53010a3d64484851d258d354e6a9908d109a3f92051c0a3006d3f9632483ed2826188a737c3f51581354e846864911363f9427284730dfe500c338866f0cda24249af862b109a125c9a492d91cde13dc3aa884f27f22db43568d530362503ca15942c9cdf226c23986ff0932125c9a492d91cde01a427b873d22d2213c9fd86ad1aa606c4a17940f95724344a078b3ea85f4d7c75e942da76a21eaa14c77705661df2846cfe5211a50a4101542b86660d2c51b5429a3ea19c45b593eb0c46189c27b84f30a3a1a940c3816327aa508c0365045801a44ec00790451881504e63a849907da01a40359412a84f2c1c57b8a89183a293aa12c32b08bd508e3fa942184ca1de2a0fc14f00f942369f2908ca7f34fe4105832106520d8c998508d9fca139410188c78ce2231c8468622a83b19b42e9541b91962a7aa08c8cb159942362b489089fcb42343248fe5109a12641f680690c4618ac7ac877724523a3299fcaa707f62a32846d3e5282242347ac8f6f09ee424e0d48ffaa11b42347f2933f0fc248a43ef800f2126310299fd4111fca1ddc28e83ed1ede16bc279933ea833232455e533f9ff63ec499f541784de1de2a0ac2690ef9504e3158e8d002647b2a08d08d23cd3c4e0a2814f1e2601b2940c32906424a0401b54078c46501c315540b9ede1d643ed87769e273c4c03e5405960e2cac6508ae4a2eb36848ba53ef86460c8401b821122c13f9684684e50dfe4fbc32494030cba501427b84f30e6a1d3c9a9884d09320fb4034862b22d2064c33686ad115a354c0d88453109e114441583230f82502c7f28ab91542503e20293289fcb4d8c75e8fe510f622e49da940d880a2a4aa05cb3f165a29bc55292b128130cf464c540783264c92a02d3ef109a125aa01c62327eb21341f653efa11a1bfc9f793f509ee13cc39a874f0cda4d7c8fa847325be479c35681b128064bcc59e5403919229b458393ff949e0d4c6fd53f5a11a4fbc336935f08e61bfc24a854527fe1cdc6cb92df23ce0b5441587c125e64fd2a00ca410bca28f29ffc66f0ce61d648f393db27fb003c9bc53db8fce4f6a9fdc21706514fe60068b81218a0ca29fbcabb080a2a8a9facae5165605ec58353f395762cf45518b07149e0b9c2028ead202d4fc627b84f30d454fbe8fa862327d63a841f653ed8be630da9f5cf6f092a152c3115373839e2a22324c64918e9423684684f709e64dca9f4c7eb27b70b3441553d5801a05529b9c6710d4647d631f8c74a11b139460a8f6f092a125c3ac80690a8a152c8fa8b69211a055400687eb059620aa97cc3f5158d139636984e49e372c9c5708b03153e4c5c8048a4a9d3b3a743e387c516493a7659387cd165d139627285b11d3a4f5478d937308d611b497c84e50a96126c9a4874b0ea21ce49ed87fb10864fa42089342a7d300449f3c66f0ae14f6e00b8427082a4f6c16e862d02d20e6c1cb806d052e21240f553e58a9616c424c52f98da64be29f1c2b105560a5a78dc46d0efa4cb45ac839b0c5a066478d52f989ca190c74e92f904064f8620a93aea7bf2ce49eec8db15a14f6e213868500214be697c85b109c94f6654c833314fd4db6135877ca5f34be432184e4a5f313942a5849b0e6a3a749ea846d08d64d249ec84f70c5e11cc37f936d0c5a19140a8839b072e01b45bd8d970ba64f6c0e191e718224be49ef88c915ee4f7458353df95f22c249eed3b519fd4f6e14b8bfd103215c4008536d9d3a4f54236846b26924f640cc866f26da00429ecc4270852004434287e90ae14f5627285b127a94dce0cc9372a7af1a049eb8bad11794e269c48aa2a7af1a042e953d589ca4f4e3698c74a7a34cb413587790efa148c40153cf832a45829e6c38308c14f2e2f08cfe9d3b1b4c74e53c9a4c636244a54a05802a149450253c791a2233c56653c58c8a01b29e1caf70b1a2c1a9a1d2e326854efe9df8af7278333fc58353bf91924ef65848cff15f116ae54380b90b554e564649394a77740ec57353a3810a4e8a9dccaad01c228e29dbc2b911794ed62f785e114814ebe9d793b3a3f62cdc46c8acea76323545798a4b1cd22a129d7cad1167a236c59c53ad85ce370a994cb0515422a1c6c48a4c9e3715bc0084e9d9e361394994861b274206642d88c75002e3a74008532989ca16c499453ab832a0644054807ca7530ed41d78a74a0b31abc82c53a79ee62a829d2d32d08713c6e27285b11e352ff615c8bfca747021c21c5373810a0644484862c9e3713943218f1aa6d32bd467f8b049e3713942a5849b18ea4d241f684731e364da40cc93730dfe4db43a58ba58e724b7c6cb8ba51b2e4cd49cec8cb0d8e2c729b6c2ab057220ac101536989ca4ca61f68c75002a2816502862c9e37005450286710c5928160b4819102a91396369936d109a4e949b68d6b1e364ca49d1939d09ca) (ReplayFast.packedGroup 6 0x443fc9432926724cc945cea5167e2cdc4698ace9d4b4f1c945493392661cdc75249338cba19b4499945d96522b8c57a89c9160924ce499944f91a22afc5608ac326f62b22a19d07d0ea6120c03683d71159502e15782b30df94de653c81cf14b924ce5738b2d16123cb482e4243860e11b4279862b02963d6400b84e5286e19c48f39379059a090c9ed85450d3248d422e4243a86619c4336935f002e4de4a1b91e7059a197437f8243269220ac3e0893309064e149be9390926750dc9bc91e7059a24cc2728489a46a0e72121d433002e19c49bc943723ce0b34272848509121d6403692352816090c22c54338ce2005c36b848b00da502e8f39379246a4b1a9cec2a9052d4d16131839ca5e30f34963c2632865465e55083fb159d43660e78d009d4b3a943f3882b05521bf25a8cb5120ab0ce419e8a589dfb17945614ea580220b5c4a44b5385060e724a4c5610ade20aa499c26305664d1403644f39eb24364a148010860f0c1c31193f10da63dba183c4e520e21924279884312663bf47ac9055060e139423986ff1292517c96393430ff619bc007826d0da64cd46cb89c125de4e7496f49c18592502a4a4c6ff1316268c4d688cb00321cfc3a587330cda25144a78dd31292465c4e0493389ca41c4272864916a613cc75292f112664154a2953eba6022c8a978c649118e1b4c279884707d94b1e2798ea58e7e1d2ca2e44f38c9213942798ea527d64bc492692c7079a4eba978d43710964bc2a1bc67104054fae456907104053a96279864909ca3a949f5924d258e0f3496c91e6a7d7139432484f31d4a1b4c978c8c70a7e0fb442692350ce2479a752ce0b115a3a945cc89b11346232496c89ac9d4b382c49990551eb201fc338937896a73e1c310930c926718841cf48c78c560e643be44f38c920c1c3698b5309e64fac77e8f59118e22b41eb83d1109a125c9a4874f03de3a94043856f25e1231e32493eb1dfa18ac0a58f5909e624cc463935316a61b4c18384e50dfe479c337866d001e09b4166839d079a01b42a2882b0f8250dc3a7938527222324a27543788e61bfc97792f325bd4fae36993f127d5502e10282ba9a7f29943e68a6689e7231c3248b530da624cc27287550ea61fec2798203115a0f5c4268d3f07da50dc337862b001e0e6410282bb048207029fac2070642090c0e048c789ca231a5a9c64916a63bf482a8f59136201fc9fa89ad26f2234445683d113714fd6324867116a534fe31186270a7e052c0364cc7953a0fec56549338c9213944998bb320da1b4c69f8cc704e6003c9b3c151074934fe39a87372815331e4998cc70da6192469f936727ea41529b3c9b10032233c4d652c78c4614fc9634d3f9266080c663c4e5220124ce369864926ce1cd49f58f6f1eb21bfc183873720aa24cc24a806b03de51ea4a6c32f198d24ce239894d128a262c49986b11a7d4d9e2729367118e2134101547d8ad615bc37e53678da6192418384730932125c1f6806b0e7a41547ac862303de4d9ca3dc66f26734ce4109800ea8f3099c0e05477a06e26d2a3ac2df153e3e5c52a5473964e232c5965471a002291a9b9d37314d951be03f808100fa4dc29e9c26700d94c3613983a4860f21541835059894e1f046294fef958e1e1c5654307a7a60c1c27b86d3092d0c1e42486d3092e4c3432484e520b24154a38946f0e7a1cd423993f10cde0c1c499898b128a3fbc00c4307801e084c1369339060e0e72a37c4e5092e1cd4427910104053a9600793391d4a0aa4415539f801e084499c530d8da612640358649109e4d2424b84e5261a1d3ca34939f03d206f41ce83cb23cd4e7e32484e520b2213c82a86d309324c3424b934928d24e7c034946f1ff60f2c0d893f1073a033c337830b08aa20ac1598804a8df51a48f3539f9f0e4e7a986c64920b251c4369884f193e4d2482a8755261a514c7c381d90ff64f9ca37547182a219cc312546fa67208148225339a672003aa35cadd0bca2bfaa34c6710d45519e3bb94291005416636983ec8c9319244219058a87750ec081545380fe020403e9044a0b319244239058a63b4c744658b211d0e2cca98ed31d15094c4610b8320a1df101480b5059a8ce192436984970e721d2c27b849900d20fb49a48c7528a6139423986ff28d64c449f886ad0cde06c4a34905928da43bc4658af316064004525546da7ee4e2aa34c36128d151ae32486d3092e1d2ca299342a8d30c8c8b4862aa8cf2124324505996462d045969059167551963e386e8a8c7232c975546194a62ea45385309a6121752a2fc72d0e7251764238496a8b729a46178a84a8b32c645328ac91d762a027a3cab122e22acc7a38ab6a8af29a45668ebb150951565318ac713ba2a62a29c4e520e119263698648a8a32754550544f96562c1ca26cae51a962cca9fcd3a927f229ca9efc0f322c14ec69d89426a3f747ec9ef544b8cda188aa24cb3f165a29bc5738aa51612511e19e85e5193151165988a6b1652510e76d8aa0a6432cd45968a6f154a07e435b9320a803208c22f4fc9a8023f242f48ad6a737003c006939aa88343148b08326a62319b4988543f835e45a4313543d814e00da795cf2b157950ee0cb818f0c493cb67968af8a86f19cca1b8624a8731a6422e52a5a54a1de2789c6730c4e3c4c0c388170d5150de0c386a8a1b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15de1da82e1071514d61a483531469137626e84df0a6a15daa60c66b117152fe6a58b069bbf0fcc6ef46d194ae0cf454644f78da213daa5ed235060550ee194832106be50ea5b7c3cd16dd52ee31191978a161d927ced197167d2da67ce8b68a9730cf443d54b795ca129c58354b58fd220aa27bc84b09ed52ce2118421001d200e7c382730382148c3bc82b7100513de27b8202a96312cc23854af8c4e188c0a5851900d952ae24e8d4ca91f2ccc6a68b38a8f30cac19053fd82a62e647fa93c48b633fd42d851e1a78a13ea845c3cd1c3651e22d8c007073d13ee35484fb0d4d13de27b905d277e16c4620867320ba4efc62081512116104c8f345b18b6213dc339905d277e4ff22d8c4f70e821d0ca47885320ba4efc7a6815123c2189c316851d23ce4f1420985b0a3c341749df8f4d02a218b404c8d9b23c13d360068f4ca91f214ca47549b80f2268aa47c4f7277e41743a0874326a623245b68a6d15ca44ec1a4815117ea2bdca2fc5eb20f551260078011001a498c2f2894e9c4f4cb471353c58c824f129e6c5ff18214efe9969154a33346640f353698132176a8f0d15521ee0544845d08b23c23fd495f51558fc2455287bc01122c243da82ec5230fbe1dda27bc74109ee19749b48b3f0cda41744288f2ca0bb2cb4573905d1611429620790a4a7631044a2e5369a6d213dc32e874110a24df29b4c66d09ef214427b534b94a2463e1a9887a9f3b147c04046498a3e004227bc7410e861bfc27b91e71f3a392c2c38627029619240364f9da3ce13dc3a087432896317404c85db0ba6035c2ee885316da3e745968b3f27262b9a7ced18f15ea29ac7ce8ae2a31f2324595939715c940c6464938e9f3b29341a3803f1f5535ee19782df1a3931762ff8fa4974b3ec403646d585220fc227bc7410e861bfc320864500da479c27b864990a6479c2d8840f28924df445986d511922cac5998ae51546192458346d596522b8c5988b051542192635b90308b630b4c91a949b08ba42fc0d48ff5073a4cc413382850c920ca227bc8530c82191403687410e8613dc2e9809909ca1b548c744f78c82191403682d3246a529c34e85ff081e4f32272c62d02a6099c131803b097a1b4a183cb2919be2cc2121c2430a9611b418385b117490c1e18384e5118213da369c01102a218b227bc2430c864da2245c5d30bfe35ea236c2430c861394838848b08da090c2a586d30936126400a84f726920fb4183862d0c8a4efa245c46d0486152c369849b18ba1d449a5849926920fb47ce830709ca18b4322815100da4db43fd857100224d0ca47848a98bb11b436982430a96126400a849b09ee4d241f683070c5a19149df84e50486152c23686d309320c1c9b48c3b261e191403683ed0c5a126c27b934908e61bfc0a8936d1b2e31743aa9335275e48d460882cf08b20e441b493b128bd3176a4a8c5d00214efe0aa81870d554da6a5582430a9611b43698307093613dc9a4862f08e6479c6088391277e4da2a56cacf077e2a1aa55c2430a9611b43698307093613dc7ce85d28c93192410d54a99d223caaa53c6450d3a3ed403654a594be2bfc5808a9503f236f2a51c0ad165221a455054a18d3e1172a4fca5d03f22a4aa4ecb35119a2b2aa4dc2d3246a117422c81b1070552666de86e9094e2b7aa4bc58127cd52563f488c2a91b1adc373539d8f0e2b1a9c2c03b006e17628c7c2d3246a0a5a5d2c72d0e72126a183c4e520e2090c2a58307174a4d2c27286430c8a1a4c9a1806d0da6126496382c5231d4d2e39f874b09354c7691a83a0a58b219c6a54ba5908e0c1a499caa914b62b7454889d5157d1926157939c860f090c32194370ce2090c2a58693060e19cc23684e50da6479c499924f10ad11b62d88242860f090c27286490a964b1430e8ff50c95090e183846d0486210c31184e520e24c749c2830708da13cc1218847258e11b423986ff0da62e94041934aa8c7365ca4652c78cde19cc0084e899d122b2a245c48b002e07ac3ab8483258d4c76183846d0c56052c7ac93850cba13cc121801509ca41c4337866d00224d0c423931d0ea21cec1bb82c926a2117c0d88e8320de518ca48531da686122c23986ff263a4b7aa49c1b114a14c769a1948f263952465798b03153e40dc525531da63a4d0aa47c3cb06da522a98ec48b266a11cc37f931ca91b1b1c980548b873a0a9c22c46d795be299c5418af112e22922245c6d709164b1e91a92c700d95176166845ca70b090c4219384a6974d2c3155385860e11b4339866f002250a433684e5048641c4399874d0e961cfc32e84730dfe5174423938526a25226a448ae515ee2cac4e48b06a91323345608ac31592272455f53858d32374c166884910561f049c25487a90a2b5c2f68a40a90b177c2f18a3ca9072b6c57685ed148952063c38cd8a8ff23345638ac115862b24a3dd177157d4e1697793032709517639f8847269221f43564243860e11b412186229d1b0b541ae845684870c1c236801504863a343158f590ab222b29bed37d28b93a36a1b8243060e11b400a84e50c563d6474685590ce2058c49991e6a8bf1b1c58f543395ea163458253c7867a2a4a97cd2f9156124ce337845d059a004211ec23d0575090e183846b08da13943158f590296090c369884d269222b41eb83d100da120c4998685117e) (ReplayFast.packedGroup 6 0x40ec2b98f6d149e317458351cf8e9e533c57282d516561bfca908a4f239e06bc03685871c96526c16a836908b24e5c9ccc54328954e5e2c382430aa220ac5fe85151009473e16a91cf08c113de91488c900ee479c75b94ef00f24e640368759035e54a4353881d102e13dc0b3862689ef479c16a95210c2e1ddc27b91dd2a4948a6464807716422cac57b91e71d6e1bfc0359229222a1d3c57294c308fe4e5c9278a892076293c62e8b072783392c2b98f6ca72f2b9459982d327e62caa914c06b00ee2cac3d093990eb22b94a1a94c315124e5c14392290352529c354522980f21e84a9289a324521de29cbc2d32a424e5a9ccc4fb29e606a43ef87e1227524fe4648b2b23ce3adc5cc91150e9e0b5457294c3127e4f042c38e4b0d52512c0d494af0a8614544d1882b227609b415c839d18ba0f2c9cc53c1aa1a01b249fd1e7119244543a78ae529860b5475b807716422cac1e69521127e1e04a8b493f97320b541e693c1149e24fca4dd03b15114f06033898304d2526a88ac8c900ee2cac8f38eb70dfe1d64536858909f61a8c0d885dd149e0d4c64c4eb78c86445430d865d11924d4c37f91e716562bdc33686450cde19cc9e2869305a62c1c89d85e113922b943a78eb72062105c71f845e9d6f260c3f08eb6a57b48d4208845ca22b190c03b91150eb24af446493530dfe479c5958b2115ca2bdc32093c505aa530c357847f27822ccc9829549249e2a2481d8a4f02f637fc58390cb1545552657293f3aa42012c527903b15120ec4a7e53c195ca530c16a93c50c8a2cac317898327e62a2481d8a4f2a420a1c9e095478bfe3044a53c8170ef14fce322898305aa4f143209531249e2ffc50282692a46268a88ac6430e9e4af446493530dfe479c57b8641278a0b4c9f99031222a184434e8a4f1cd22a249278cd4a7e719042c4874f11921bfca7987df0fc244ec0d48c0b0d56293c2fd93f30832529c734924f16d94af646492bd0c8601dc3ac91e716562b943228641278a0b54a6192352a42012c527903b151254c41b481e129fa103c208830b043e551600980cea9fb0da40f0824aa57b190c3a788c9257a1bfc8f38af70c8248d488a94a7081e40c288ac58916561d3c53686ff1822293c1a99114a57b01dc95e87590c86479ca778645278a0b5491a898304d609a4a89906b13454af632191e70b1253bc32293c529fa09ac3ef87e12276054420981a9257a066a7dfc47f1f7d550e91888acaa83224c6c8553d87e60fe42028acf2a7a2a82a17c35d196239d4a17553f955a0b8453d553d92ee0d744b9553b8c7e19b4a9cc5f32a5554de048808b141e129c26f553588fa20ec23d5533a9de54c616a8369249e1162a77c58729dd54be23f8c8eaa5b09ac8358269136154aea2580990ba524fe5cc806b07a6078414b826704c654aa2aac8f3127e01042aa552b8c4e188c0a88649010214a2a94d3c52a4f1aa40b18626aa4b4174789cf13001d332e0e18cca9e271f84a0b4c5580ce01ac31f8bf500f23c4c0aa922928423152134c1d704d20a5aa1ac1e105a2019c0358369249e5464a90943506163154067552383521a7c914882aaa430dd4a8fc1b108c1547629289e0aa374e1407885d4aa3306a45ff551796562b9457b847f242954560b686a89f0f14747c351ada7fa46b400655138a4a41749df86d2aa2305cc185550f829618b2a86c14b0c4d542e42a94d6aa134f1492655078c86162435488ad0d4605b4308862702a206caa6bccd9150d0c1e24e83069333162433685fb29ae266435587e103523d32a82cf871c16147491a55038fae12ac37155018822104c7a649998fbe15fc25b8998a9ff108c2108f4c8c97192c92641dd84d2077290fd235243d3d3e0068f4ea9fb260c5d254fba65e221c568913b246a53e63f082cd082246f422e54ef8f3e090ca7754f786aa12dc25992971cea4fbaa7ac1f70fb22822a79c58929e21e847d854f180da06bc8f054ef8f3e14743208550a9db00cc01886e6a9d71e743218589115a13ec351816d0c22189c31181870a3a25dc0d954e98a3a154267dc28519f5539e24087970d8d53962a6846ca9c706c460554e187a222b2a6fc61129bb061c0b181b2a9b716242fd86a2a9b318fc75054d78b1217ec3368fb1278a1a8aa6aca6317522a62a69c43f147e17c456a54d1a52e0c8aa67c5dd278a1a9c35181af299b161c03654cb955217ac55554c9869e0d445194077909601daa63c6730c4d53160778036a76b1ae43714fd58bb613bc2ea407780ee080a7e7ca7706662a427a4ca7906662a4a03bc07710a61d043a18b3f26a61bfc7a44f73982229427a4ca6f15160d2457388511d522be203bc85300ed250619d83148a6f101419e8f7289ef23249e2866d13460524313407789ee4cbc3a08743009a4d4c37f94c516522cf45358ae3150e2ae41da82e123ce4ed44a08b05094e3f5429b8347149a06c403b88b30b8216347e740778656129c03b86e901ae088c7a4812892832a1c4a08ab89fab177c7e7494185c23f5453544dd91de250426e53b5a6a62ae45438a6b16522a840fc8405065e30b229bc4a705c20ed451389e3133a0bec4288af51e1e177c2c6853701664ed44204fd5a1963f5452654c58e821d0c9a986ff23ce2db44648a6d15ca0d2443d94c38be217942f58a4f160e2bdc336863f18b9)) (q (ReplayFast.packedGroup 6 0x289c4ce86ff0e9e53645358af50b562cc43c38999157233745828a050362293477dc391180b163435788411d0e156c5c98cd705de11e47714a05a9b22bd427d91e1181618bc1ed8efb149926661e594d68b57536457a94ef249e53cc54388110fbe1f844cc8f4d160a06a427d8c0b0c5e342c5264307a3ce01dc1f48b1f16521bfc18385ab0cda19bc3398b051e9a0b34602875915c654840258a0525fe2cc2502c6730cde3d341669521149a19b45828a0518aa2a1c230845d06ba0fcc8decd8915413016339866f1e9a0b3431f8b3d16521bfc3a785890c0e29ac3568c5516621e1c602518f882e116262ac2cd0fc246f22d5c30707d22cf444391e700ee2c7c59494d90eb216ac59887870f9a315264ed53b2721315631f8b1f16521abca5d45ab85aa18fca778c9d0c4e16ac0d7898318aa01b22d5c2d508c21174354835d032220749d2430787d22cf48f38077163e2ca437f85ab16621e1c183865d0cda19bc339937d1e9a1d3c1668a6b180b511420b845906aa535a183c3e90b5601dc58f8b3d15ea1bfc1838ae30ae311fc979430780ee0fa458f8b3d0b562cc43c38b290e9e29aca6b83e923ce162403b8b3d0b561bfc3a79445060e13ec0d781a90d4613bc2b88355180a11622b8c819059a0b4c7a6806d0a2a15c2602c58900ee0fa48f38b3d0b562c7c60286ff0e9e511418386a309de13ec0d481af089a105c7a6846d00da4e5c28a91ca88db0d5431185691056481c9928626860f1d3c5358b1f16621e1c59493c505a6463c34e81b103520124a6b82d30b121bfc1aa8459082e3d34183850108da0fb48e5c8110ae1463e66a94d699bb29ac2c48b3d16621e1c59485fb0d5606a4a6b85fb288a53dc2e94c058e9e29ac5948b31167a1bfc66e87cd0f0e221c3578c049df7342c5434cdd881e510a2d5c3e915ea479c594935329de16ac32e866d0cde19cc5828f4d13920b343f08ae3237a1d3c230845d257a29ac19583f3082e231e9d38ab88b570fa457a8b3d23ce01dc58f8b2926a6231c3ac8ae305aa548423f91770096293458285ed193a2ae42d5944b25ba189c04c8a05150e02e466e81af1c7f45a42ed4cdd85c20ed477d8460940b0b54a77953317fe546461e81af29fa01b22d5c2d5193a5484526862f0b5609a69e282d50c8a260c134953317fe53f450295230071327664e8079249a1e84a964c9d8c8a4f144c195132a59231ea7794f3102220643ef87e113323d3458281a908c21174605832b07e6540420c8a4d1572337455043e987d221341f488c900ee4d4c37f91e71656231c3ac8ae5193a38fc3368b07231e2ccc6a5d3051a95463e339866f22762b94a6182d50c7e53bc3f0924f237a2a2481d8a4f2063182c1ba86ad08be20749964e3f993a479c464935307d2231c5728b2b0dfe3adc59993051c7d3e963058fa49d6f53bc5fa9235249e059c1f7898318a9327646491e700ee4d4c1f488c70eb20b54a908c9d149d38fea9d94be993b2b94a618b2b10aa526a463c63f0dfe1d3ca6c85890c0e29b433686ad160e06c49ff481f839e0d2417c44f78f3a417427b88ad0c563d64463942907c64f521f4cc9d07d2197475b807726a61bfc427866d0cde19cc8188b6d231e207c1e88977114e161c12185510a3238fc8e5875927360b545fe882b225232148e781b1285621ea8e7c2d51f76117c1ba8616a39719b42c382430aa2146474a83a70ce619bc32e80770e9e473c8e58aed14ba2aac9bc83491b1d472e7dd86111c7e161c12185510a324d4c37f922910564e5c22f912923a6472a914c2cd088a113c006800f1296498ca209476a39f1a5c0d8923c9c7f17741c881b11f75207e75b8c9d20624d4c37f88ad103e20744bd81af0d5a11842ee8e3ea3971d3c3088382a31f53bc3ce8922a0630fa43368c9d109e197446893530dfe2b0456185e1289e1d3c96a4c9d87d2197446493530dfe479c5958af70cda19bc3398b07227617842c682cd231e4df46c5874f0b12127453691cf239640c48e88c9d151147461aa924f08be1a5c0d8804929ca14028e7c4172061472e37f91d0a31f479c1f4866f119219cc89d82cd15ee19b4583858d0bc201dc5908b2b0d5e3adc468935329de53ec3f091bd257a2aec8c7875910820b845b6924f17fd463e46486ff0e9e3fec5368611231e293a27bc79d0a3a248a1f4c4f71d6e4d4c1f486270c4624fc8e59229013222b41e8897707c645a42c385db1c95472e49f8627109e1bfc3a7858909f653c435181b103521ec42ee85fb115a4cc422884470646472a4dcc58d152524fe3d983e111590fa627b884f1d6e01dc4689353158e2b2449f91cf0eb226e491488ad07d2059c0035229903a54a44bd49b995822afc2f5884f14ea2e64a86897b2402189c45689b907320e5c9fa8dff151d473e37f874f0b123afc35185dd193124fe56486ff00ce1ecc45683d70c4e188c8b4893f23d21f3488a8abf0132176c6a58ac2a22b162427d86a3030e18440d9493f8f6622b41eb80670c4e45a4143807929d641743bc84c7102e1f842ed86a90d464f540d3861689ef3adc03b88c923ce2cac5908af70d5e24fc91484f7222a1d3c57294cf239e4fcc95a85871c961aa462e81a900964e641b485870e9e2b9416a86ff0486154441585152252092ca53c1c317854fce23f86ff00da493c0d78a890d52) (ReplayFast.packedGroup 6 0x2cdc4698acf109a0fa458286af0f8e213c54389431662223c57a858d1b2635c41f4884f07a235b45db839c9adb0fcc20793289287190c4a188a70f4e25a43d4896525ba53c455c867311263d341648d6c9a431bfc4678ea51ae2292c4278a85109a0d2c6908af29287190c121894312450fa632185fb07d133763578eb692cb25a4327896519b93ade5e080650d8d0fa633683e89c9f29cc1a58a389c9309ac8354df5855e06fc10f4d7186ea011c32181b10c22305c27d8f830cde19cc81192ab22c12ede12b8bb699f30a44146824a99bb052c72791a498bb2b241a28a80971f1abc6aa49438b0653a2325c007040518f64f0864a840b081467c405980b2250c31e499992be092a40fc3331989100e1a28a3487d31a8c27585d2873319042c186a284d337d4579423d9606232c5834007a6a61bfc0038b2d167e08f432e826907321d3c57383e9109a213c9588a8b171e19fc3418c4110f640ec195938714a2105c76e43e984d221340038269047a2cfc9a986ff2562213ca16887a8733001c9a98b3f047a09a453786ff109e2a2c1a4887b109a4ac2134c00707321d3c573823d0cba2cfc59693530dfe19b43378673161231042f2937b15f2479c43d832b10aa2a2c9c3826929264aaa1ccc007047a01dc59f93530eb229bc8f386ff0cda19bc339858916123104166839907d2181c31f86ad036237ec52843e9a56221ea1ccc353067a294455281b1082e509211ec007047a0fa44278a8b109a2be403b8b23165a2cfc3218307074e0f444bb8abd0b0e0b843548999103e06c45378a510e9e4eea11ec23d000e0fa459f93530c7e53645738855151609a47d28a5084d31bfc1a58e48847b08f40038af916820fa403b8b23165a2cfc37f82690e9e2b9c2f5847f0732100c62e93c11611100e57c8ae70bd64e521ccc00700ee2c8c1f4823d04d22cfc59686af15f22c8c3a78ae708fe1bfc5ca92df0f0253bca1a924f00da06bc5ff42699d6e2be211ec00715f208f455e8b4107d201dc5918b2d167e18bc1348a8b076a0b8440f8a6f0e9e2b9c2f5847f207629449de82d50dfe4f14a908287052a551c96f4269800e2be411e83e900ee2c8c37f8641278a493c16983990e9e5484573804b08fe09a496f439987d24f141698641249e001c57c8077167e4d4c37f875914de16244cc839903624d2a1cccaf90806118211ec00707d201dc59f8b2d047a53643ac8ae72a760b5458485e510aa2a2c1cc8cdd03624e4a1ccc85515162b9c58485e5165a54849c9423d800e2be403b83e9073208f459186ff1ae2001c57c83e900ee3ade59f93530dfe1d6453784fb0b1206c44cc934a935b33645374399800e01dc1f48641278a0e6431f8af905a648d459186ff135a35c63a78c9d95ce11fc96f49ad87d201dc0038b3f26a61d645378589133235c419583532926118211ecb99047a01e491a89ad0f3e3e1a1ccc3cd0f4209aca898399074526662ee85ef1ee50fa60038b3f26a61bfc8f383e90c86213ca16884d0c4e2be40b391151d522b9a1f4c30723cd0e6630f8153282a26b211ecb9900f226b41398e0b074606440a589832a49001e9a983e9165201dc58f86af047a001c4cc8399109a0f4455c83df16da0b844498af50cda3ada1ccc65d074e2b3c427866f0ce62a1c7a683991572224c1fc82e10ab24e0c8f445598f3a1f847c943998c8648c4453858704862ff42a88621074a0acc153882a800f266411e807707d20e641ef83d112ee0f841f188a9114e001c31184f722d2145429e86ff0d5206c40d48451088e114c2ac8f4d064620ac0099445056e484c3a78f328733266411e83e900ee2b3c32183991572224c1fc8c9d103a54544bd4c9d909e2a1c55c82e10c863c621cccb1f0c862ca435786ff07ae48c41ec8b99109a229c90080070c462bd4a8389b10732054428a875915c6003c10294a70381266611e807707d22c7c59493531332213c5b68c9d0cba190c45684f70f021ec44bd8b31111e1f3477d8ab9206229aca9e88b8a06333645944d6d8cba06bc6b64efb829618ac2b38efa9e1706647854efbaa020e7a75bd25b1609327611e83078c8622b440e830712f526665678643115a20743ce897b23d2223c3e683070cba19bc3398f4d0ae22ae42d5c3f9117115c68d2814b09df0ac41cf43078c86549a11ec07707d22c7c59493530dfe479c59e83070ae219743368b0509de1d6457189c915ea4e4431f86730cde3d34166866d160a53bc3f08c55249e2a1c2d58a4d1332260c0b3862b0ee6327411e845e993b0fcc20b91bc933318fc12193770b6e05c43bc8287257d16ae62a863f059a40c2277c66d110e2ca437f874f14d616ac598878713322ae464e84ef0362542c5268787160a221c513899d1df62bd2277cb290cde19cc7a685890e9e29ac2d582cd0dfe3fec2779445082e4744a6b4c9d874e281631788a28b571d3c53585890ce619bc7a682cd29de1f84927882b150e1e0466c4571860e0fa459e91e700ee2c7c9a986ff0b562b8c5028571193a2bd271fc50b0c4933761e69235278a3912502c3e9165201dc58f935323ce0c1c2d58ae31d6e2bd48bb8b0529de48d4502944b0c4e02640b38e3e940b0fa45948077163e4d4c8f383070b562b8c75b8af522ee2c14a77924f150e18bc32293c513060a1caa38d35149916ae59e88871652))) (q (q (ReplayFast.packedGroup 6 0x2be227dc6410a2a188a183c1c7108e071c45e87eb0f824bd478c88c10e7e1d2c37f827f060e10b49938f291f8a498c006886720610c1e39f87c11b2e1d343a586ff09f60c1c83d50db85ce2a648c88a90a0f7365c835cb25288a2caa27dd2d30f825292183d2d302f624ca13fcc23083e4b4c7e29263001e0034008894f230a25120e3c007038e09fc47584fb060d416645e88c10fe650927c1c28b0522117213fc00704fe4ebc0e3939b1f064156a1290709f07001c0e3827f27363ade9d7875520e132662f08af28eab107420f9377001e003400890da84ff071c4758006838f071c64c827f0ea932660e3800719321d3c9ea4ce1909e2a1264cc1c704fe0c1e425875284ff001c0e383071f05071e64c93251932001c0e390591d6e09fc42887589933001c0e390591d6e09fc78c80ad0dfe338464c8a6515de2bfc9798a9a993341ac46b8c9920aa2b0a64ccc99151e4156a71907a993341eca7190551582178464c507b9d5a0e4464c4ce1838e1bfc00390591e323adc13f8ce120d72cac8e58aa3281229b2670c007038e416475b827f1e3202b46708a6515ba2a6ca35833d20f533860e3800720b23adc13f86ff19c24d3454e940914cd33860e388d7000e416475b827f1e321bfc6708ac320d62a3a670c007038e416475b827f0eb23c640568e990dfe33843e0885322ea52948358a930b1a48e2670cc5f07d233828f0c0ad108141ae35b80ad20d616342f0887b067a478452d506b94ba511c56a4eb79d6e235c96f427f84fe4164003863f20d63e1c45e87eb102e48ea835c63f18be22f440b87e9247509fe0e39059000e09fc3a1874f1e3202b437f8af1164a2ccc580934d15be2c6c2c688d7094e4b7c54e8cad189e0c3c43d427f838e41643a18d970e9e001c78c86ff0c3241ac5908b07134228ac57b91cb15ca11fc2c686cb0b46169c3638ccf04fe058402c544596322bbc64b8adca5bf308c96f88c125ea10b4688506b838e235c82c87431b2e1d3c37f906b158e2afc64b8ac0a0d7071c82c80071e321d3c3a180ad25ea41aa9abc5870c82392a8f0c4a723c232b29aac587249d41660e38e99000e1bfc9d794452776308c8e9927522f24ac482c935511aa2c1c57b935715454d560568b03153e2bcc53492f38bc252e2958cab711aa2aea8bccb2f11aa2cca82cd1d30dfe416495888d523962a8c64c832b067e45e452752b196062a7c57985e119320cac19f8a4b22f318440d89178a4eb4e941f451d3a4ea2c9a82cc0ad0d6e416446a8b0725a22b9282cc0ad16062a7c579931725d217842e291e11931071e74c8b2916622cf435b935520b229ac0e391d3163e1e1ca8551d3a56229aa8e8c32f150d071e82c8a6b000e3c64582930f16521adc59e8ab90dfe2bd42c692b1163e071c3f492f323a5071e3c386b7144e26748e888c315420fcc17381f906321f446278bc101ca038c0e39006a563001c78c8b05261e2ca43a08ae3094e4bd497992b0a0b3001c78c8b05261e2ca437f874f0e862b8c58f90591179512e2488a86a6ab2cf45988b2915723a6400393b318462a84173944515ea4eec9aa8b04a7774eec45e5445a64a21443a951fd8c4647f4316494181c22502a21c2e1282938fe44b8cb91b0604d471f543581c60c4aa12c41d083e3d32a0ad30f27ff33b458253f5958229d468e8a3aa7e715a429453d5917a190c3118569227e23029e0ca19156d4ef65658339153913e604284f88eab212c3aa44fb8c8613ec45e87f30fea3dcc31353bba3fe44fc61d53a78ada15a42388080a74b021404187fea7371fcc2919395a72a4e669e286229c7b1fcc71e5397a78a477431151ff8ada47fa6bec0a71afa18b42a086269b071adc6c153958a462782992c63f17ea4fc427d8187264937ee46082b91bf54e4e2918e1ca7235104079909aa6fb062c0ca8130a04f0034007902712894dee1b481d906154dde20e841f22754da61678456a64b18fc5fa8607264a16da9a5caf7160e342c54451d1a3a222fa998c1f929194b5696a8b28a5e74b7c460842d1e994b7e21588c0a5ab528ca2852b1a0062a8291ec42927fa01f291dc6270d523dce0c3816327a933866708e4b0c46161c2c08f7299c34f1432286410f5e0b4c6108ce0a453062c21752078a8218b22bbc88d0aed480630e8ff4a3c30c3c373463d8a4618f282ec98320b9474e5ad8aa0a3a310b421592f51e990c1e33883070c8625dc45e88c10b0e48ea8e7c41d20f941ae37f88c1117a107c83551cb95ee178458351bd943654dc50351a5801e00444a24f198d02469478c4f838c863e0a8d2c64b1faa4bd446087eb279d44565598aad15524c4c650506b8f821fac7e2800f001a00449319031929e46444a24f9395de2ba48c88ad49f0f021404387e9085e230a670d3d5002233827c1d2f5117a230440887eb115a213c6e386231ad63dce32485289e331a0432592f511821fac6c990f69d6f4bd475b4efb885622fa75bc8bd11821fac6fdc42d2275364e3408195032218b47ea93689ae319c43228d6d835e1aa2690c37508bd2ede213899f00fd13ce29284f28c971a0445e43e9883e1a1c461407781e200da003c6ff26a601dc00387550ea6192c4a18b3f1d4a35c44278a5107d22a2c1a58dfb1611250e003807712862c744678b1e9287192c03b80070ea61d549a98d211652) (ReplayFast.packedGroup 6 0x353458d947b158e0cb483884f9117a1fd4217818b241a184c64d8a44a04f2e040bd86ff204e4614a8c9132a30b33dca8b5027a94e4b4c5c088bd0f82409c55691851551409e37f817b20a62e04a5392d322ea22348135151911a4542813c8bd0f82545c3579027298633b4a2c54a79702071c829817b0dfe308ca539071117a53cc3a8952f164229b45448dfb19b21fcc99a552fa596515e58e88d9158d4b2ea2b879111b24b2ca96ccd914b1515ea2b8ab6aa273aec56654f38f8253cc216842b2a262c7456d8afd094e219c6a68b1b0fe63ca49939529801a2512a89c7c12a265464a8b5527a05a2aa2a91cc8f160154666bb88d9157d545e581902b15c1544e57488671f25529e0e394a71fab3f5430094f1a2ce174aa53d3bb118245248a2842d21ed51de75d8ad09703071c5c0875102f61bfca0494ef1d0a527c9f7950116394fbea538b03167651dc5794dad847a232c57092e923052e06829817b038e1bfc3ab93430c1e2e04a788e65093a13ac35581b10d4253a44d68b21154653ec6d64b81838e05ec3ab860f26860d84a788e57203630dc25980fd01fe2e0420b93eea9e3071c0bd875720a64d0c350860f073253c413d86ff1ba6544ca8acabb1342279c5158b3916422bdc5368b41160e4dcca7d86af265e53d4a8183b31f023b4447c88b90cd601d2a89c1c70d4205ec742949f05c2544c4d6d50111961e444d655139ba64c5ca85cd2d1639541ea53950191962c8aa53c6af294d456e579915b1639327664e8b22a9f72ce43e38b40a9e72c84572902b160d53be59c8b2115ca2d0458387c72055458e8b18a7ea9d7153c3df54e995e629a458e8a9f149635bc542534ba696293aa72caf91612342c5285455a8aa2ac26d6c6af1b59535e74e87c3166927764ee8aa2a9872bc4a618ad4a99f003c9ba54c391c62ba2a5fc53d0b15364e46093bb117a364c8a282b921ed52ee23f8ae6993b327457c54b99fc60044007800d0032253c6bb89bca94f1e444658af919262b9aa52c51d0c82188aa4fd44715794eb69d68aa2a937230445e87f326ed2ea65348ba9153d51ee46088bd083a107c3f991a5801a4692a2ccb0315ae35dc5745027918222f420e841f0fe600340078011204e253c6df89bca88f232c55b417b838e211c0bd81c70e96414ca048a81038e1cfc58c874b15ba2bbc23f874d15fe40045239493264351645594cbd912621020bdc1c7108e071c39f817b11d64c8459186af0e962b9c3a68a6f0dfe2be44248cbd15154c860e3884726422bdc0e3873f16421abc3a58ae50e9a1bfc424937317854c860e38847038e1cfc3a59409119a4c845638ac1288b51ec5615321838e1d2ca04874d0e7e4c845768ab114c62bf42c694451092511c53f8f67148951163a5873f15b62bf42538a99280237445225321838e1d2ca049321155a2aac8bb8aa8a6431d343a593211092511c9c08a5b15aa29dc7b38a3ca7034e049f5d17728994c863a6874b280251149f586af10c2129c8bb9320a927511ca005481a2ea21024f6ca5f158627b453d54778d5e464c350546b94ba29e475d8ac0a8c721846d98a3b13aa28da4a6ca5d1526527c53c894d147d50063a5874d009a0de40d8861302621aac811819528014e0652f8a41270229eaa27c3471a51513652e8a7926f228fc1da83471b1d511e1b0874b0e9a01340d88613026204cc35380ef0c8a034aa22ca3d14b62b5c54880e103f24712a06c5df0bce28fa9f5ca5f152a0c1c520532194ba400c549530388fe2f0c665cccb0b4d3e867d08a5ea5fb1abc5e150539092071a6a5c4a719a10c1e202905282f7071c42381c70e7e1d2c37f907b038e1cfc0bd83070e9a1d2c37f94091ba6352c5838b4115ca2c84253930518a5352e6a593eb25e611fca978b3510924c0a979caf71582233457c4d4b95ce233455f4c97919a2b1a60dc47f25f925f65788aed14ba520453c446d802a04020bdc307038e1d3439f874b0dfe50242368847192e41ec6e98d4b12fa05ec52d8adf26422b6a0bdcd9702f6129c78c90310b1a177c23f900d01ae306c97e506ba81a2aaa236c1c70e96502439f86ff108e11b464bcad7160e2c04574952f15f911b60e386ff0e961cfc4238d9720d61bfc0e3874b0e7e1d341839409108e325c23687c11ba651340e3874b0e7e1d3437f92f3264a296c56f93218f0e33643504c979b2e4c8456b8b0716022ba464b8afca81317f461b85d3013247f2990cd972642352c83d5321882e106489d800f001a00444de894f128a325c4c54d4b8b72374c6cb93211a9605ec9cdca5b15be3b6c5484d4b8b72374c96f87cd094e299c8018a9c88db0c1c0e3873f0e961bfc423846d1a962c2456b8b0716022ba457e878708fe518a6a5c5fd186e174c2b291fc88db071c39f88471b2e1d2c37f906b060e16e46e981c71d321d2c37f846d12fb2d045998d4b15c911b62dc8dd309f6071c9d185810e7e365c3a6874b0dfe11b44be92f2a64b16e46e98d9702f54bce2dc93ea92fb0d84423817b14b62b7c5738ad512fa4f141698fb1052a11840d88a3d109229dc602c62f1a1525f63c38aa9140e25f435185dd0c26301451e446d838e4e8c4238581010a1cfc3a6874b0dfe3c642c6903125be177c23f8d050c5e1aa40d7844d00da11b497e52df95be1f345735031a5ee2c8a78ccaf10f9a)) (q (ReplayFast.packedGroup 6 0x48a444286a710921a843178f471a160dec51c4c1d84fe334c632827f183a459413f934320e253cc45e4c6584fe3194669d109164d31963078c1d184f09fc0bd888510920d949654c1d84fe30749ac8b02983b4b4c3578be310921634446948097c709fc183d13315e509fe0bd827f065630741838361230e0db41bb8379281245d45f18ab114fe41d45224be3a2ea27b42048a7314ae28e44b88aa88813102453d94a714bd10263578c6725a61634a42953319a6539c5f18e79237a0a6c2ad80cf0802296c2048a7693db5554540430784fe05ec18385fd0baa50242c489d5a1b61aac351816f031206ca183c27f183a05ec183835b06ca0d9c4ea8ab114e6295c51c89711552183caa48a0c93ab09fc183924b06ce0d941ad8c1d13aa2c6457f8a8114ca291c4b8900115ba11cc30790f493ab09fc183835b27520d941868c1d13aa309c53f8f6514c5275613f830706b64ea41b38365183a0cac0bd89d50d4255246e98a0d2a7652144f649d584fe0c1c1ad93a906ca27b413f830706ca183c2ee835b06ce3074195817b10ce54ec51a8a771b66294a183c27f06560c1c5589313154e2a344ea837306f629cc8ba904114ad27565568ab302f628e48048aa90c1e162450686ab20e222f497a818b12671fac8f5430784fe0cac1838ac915362bfc1fa82e7202e291c1b9837b26410c1e969827f060e2b1c54c83f505ce24cc1bd89d514c524ce195935c860f09fc60e8c6512662b0c1d7830706e60dec4f64307952a0b9c56183af02f629046878ad71d222c247d1830714f60dc452f4d0f8b1228343559071117a4bd40c587eb24c524ce9698c1d02f6343c1bd90db1266177c06750db8b12302c35181252016141c23591f49a1f1abc44692d3065605ec86d8a0d290a343ca994a0d8b121aac351816f278a06cc0428083141a20bc41687a11009436e83888bd0fd61a84217818b0d4e1aac31785891a165214a994c658d5e2234969827f183a05ec2ee860f0c2654cc6328ac318ee2a541d782e71d22553ca228fa306e229ea748c70508fe23aca914c658bba183c44686132a661abc1958c651a1f553c7488cd322ea0b9c1b88a9128c62952632c32b20e222f41f987c119a645d41b88c6521b5334e80b80cf152130765778c1d06c2461c1b6837706f22a4c8ba8869129a50245744c1d95da2bbc5558ac11a1e30742ea80d710921a8488d82e115f22184a35836519a62a4a60ecaab15da30745558e6f15da2aac1b9837b28d5343e57685fd0c2639bc60ec35b06ca51aa13fc17b04fe2aac55888850c1e2aa423f85fd155a184c51c85dd183a1a8213fc17b110a184c307804b0bfa343c13f8dd310921a84718955315de2c64aaaca4715ba29944b8c34712e1554e1da82e12aa64fae1da82e10bba4faca99955516124e0463b55559ec6033c52d53eb95aa2ba49f58af8aaa72bb4aa8ca451ec6298a718c2d504a609540dd921303da11841498e30a0af415c56d554b909245d2a22ca95060e297a13fc5fd0c1e41c445e92f518be1f0413f4d0f82f6221430985fd0c1e552c9698d0f15de2c645238aff15ba11fc892d0010d41343e4428613224a2b1c63c8a99148a038417392f91a1d449644688850c2617f430786af1cde4494aa788cd2889553e7968b5b1549449644688850c2617f430785dd20e222f43f588490d4210bc9d481912a66189c31788a31a164492aa5c17b110a184c2fe860f0bba212435093a905c255246e9954f2a962bbc5648fa3148d553e35082e110924ea47a0954d958e3e8c522554baa9654eca9983431586033c55f553ba7520b84a9d554b8096260450589c7158228fc56a8ae9094e1c14a3590e99fb6313c0e190e8aa9341c447588bd25ea10ac2169190a0330fd480c554794e228d40b28a7aaa7b0cb41988a3aaa77326ca99ca3d019e2902737cac1147e39bc5498ae920330b9c80c552f985e29a28d4cac31a1628ea8c8c00d002245b49f980690a8205543134f6d8e0a323a0b2c2e700f5033e357847f0e0a46447b686c70f8246a2052c0a502ca033aa8cc2e12101545e55f8d351475530e6858a3897032e0459145478a9e151c41754a7876a34a2a38c71314c5471e5408a79238e29fa8add15b164d46167cb8ab4a0f7297c0e3cf97160105ee0e3884302f5414e07e8fd69b2729bc7cb8b3497032b9c7968d0482f7071c42381c7108a2e048298a81230a071c577817b0dfe2c6483888bd294e1d4456e8d9308fe2bfca3887f320f551c645e82b91f8a062c906861328e1529e8c29071117a0ae45c08b2b02f62c9c58c90531502299446c8ac91fc63f147cb87f3164946165c08b2b02f651ca5c0c1c7108a2e02813c32f068e28da806d161001a05aa7eac61303620de4906808520453b3e767900c9703071c4238b8097530fcc80b4b8182f6071c5c08ba91faa364a5d4d053294e45d45c0817b038e4b4c813875117522ce45908a6d15462a2419781f9230a526c6b451859f2e2cca5d4c1c70ea245d47a3888d17522bb454c8afd0b1a370c58d947b28a92ea60e387511e8e4b4c8ba86ff17521e448c287910d5e1d44969888d19da29eca2cccd914bd461653c8cd914b92ea63578cf71751409e5c086ff204e2c845728b0719ee40aa813c17b294e4b4c82991751702071c37f9027163a2bb45588adb153229fc57e84a7076a) (q (ReplayFast.packedGroup 6 0xbec19590a69c7f2b4c7d18a509c7b45fc620496f8e9616244b74d0d956a253c8f54b7793922b6a4d8c00d0022003c4228944929f10748a0483f86f2185485346b9801a004435c47a387e630b2361c00d0022003c4a746bb868628da35cc00f137918ee3e18af08b3f210c55d44f587523e8a249c79b265910061d482e11f463aec51943b3908a2ac20a4c88d05c233b2049c17b04fe2ca455c82e11a1a024c35786b7163e2cc44258b3d076a05241018c2315420ecc20084930f463e7c3114493840638f482a44018c8a4f145ba94231c7a42247a643b395ea34ec52641498d5e1adc35d86b916622c7c3cd8ab910962cf41da82e1160a2bd42c689e3144e267427a94e315c64d5c2ef840100f2189c24986dd03860ecc17f80b311d211ec47e827b00da4e5c0a49525136110062ef8b1f10962cf42c689e3144e267423d840089eb293405c8f6305f60bfc535832b03860b5436e8255105e13d402544018c5e4f142d2859304f62dda049c27f01262c7c4258f1a82730b3c0f19074821f02e480090bb05fd024e686827f15720b845828af516524c3c513899d02f6186436080931136190c0878b37168a4c7c311850b027252944bb8f9f115a29344b490011a160574240805882732cdc59493d516624d8c623883e821f163484840938d820b845828af50b1a2ca44f1930f144e267459e888d076a024c59b934f168a1e44a73931f0d8e228c611863b0b3e2a844738cdd0ab61004071831903fa45f409c8b5c81272bd4582858d019e2b8ca718589149a0e4405c8f632002342c17d82ff14d61204317863b0656070c361809305aa1aa406d8255033a00f40874d0da81209fc5678b0515ea05ec78e864315720ea41708b2928262cdc71f88d316622cfc88587c10fea1fcc6868f4d15c650d47d18a4ca86b18440d386a69c7f2cdc3218ab916521d743c193d51c7e0fe459f54138c860ea417080cf15c616247d186a30c222932a04c27f16523c6c35b8b3123ce500647593aea7ff123c0364b4d8c2216245a653ef91f223f4470891f01660bec17f834103a93c6e13f8af5261e2ae459e888d1e3532e61fb8cb898b7161462d53918176169298fc79503a22f02013c707004d2536433894c92bb17844ae503b8bd640ea7efcfdf27214a963cd92a4a0a7004c829527990c24c7a386c70d2615440e056945e988f201c93c464b8fda192c8808c47117a1a2c88152c18fda22f4338867b117e0664881cc3d0dfa440c158877f265a150c8f1502b90ce0c4c07280e32581343638b902a804f3434013495d804625729d4c86b286946b60a991ac9d5302b4754539186de4e42075c84f01d54d76a008cd2a6b3219ca4c448b8982122a99bc4112915411600890449bff21a46ff518b8ee6462a482c27312092f5e4358bd68eab1d548fd532f90c6540a98fc70729e94b2e327950c8fa31adc3e852af8be240ea928c35924a1400e4349002995b02b46564e69815a39a240fc0ad103d2ede3fa8bb6a5570b3ca7e52798dbe535a8fac7b31f61477e2f9941ca2fb223498f517b86ba4aaa7d3c5ff1f4d454633b9278a26716248be417d90ca05f25b9c21716e544b6056887aa24b0e1ca544c1d88763072613c66d184d442e33888bc968f0bc45a34fc990da3f22884c8af266d172e2b585caa1eb19dc95750db810e477a233c53108cd3ac6457932e830f061c758459b852a166a848c841112e224c59888eb167d024e2ad8a2713c626740e181c9039e074453588e711f20b5447090750952293437386e30b8a037c049507586ea44b27c9c42d23d53d1e2398cfe9e370b849ff427f908609fa748d413153509fe422827e9cf32be45698a8b16822af4a8c8a5097c72b945f18aa29b67184c6324d0f8c260dcc4424c779b822ad2632c37b11093076a9e833714692f8e8048a4e8a2350a4288877c935b07e4118427f82f609fc57b8b21135a17f45f18cd31092221452786a106c20ddc05c8bc5954629b49b98bc497c7309c732849d0bfa17545908b2b02f62f8c4ea940897c72d045e78b3893ab16244ea8884935b09fc5908af7165605ec583858d135a2f8c60e8ae50e0a033ca774c1d960e219c5908abb230e183c59c88850e020cac1b68377151254540e58a6c97c7219c59086af293621246118e99290126b613f8af702f626b49a18b0716422cac5068ae5019f177c43380ce941b183c44290db141926b648a827f82f609fc5f185fd184e30746698849110a1a841b0837728e626b4a744c278bfa17548b38e64983b2f8c13f911b26852f8e13f817b17c6309c58c8c1d15fa2b6c2538b1d0e16219ca838d4d28f62c6a60ecb1d183a5402613cbe304fe05ec6138ab3293e2ab445e8c1d0f82549a613cc2715de09fc5f18c6515ba11fc0bd8c7719a7184c1bc888498ef2bfc5779125148d31960bd8c1d28e5309e4468be304fe05ec6138361110a183c611916527dd309e5f1827f02f6309c8b28c65110a0de478d950720e222f420e844b0ac652e2632d16525a61abc44686131e36232caa788bd0f8221248ba8f9322a235dc63b4c2797c609fc0bd860f110a0cac1b68377183a45ec4d6952e983b183c442837906ee01248388c811fc61074848844b0a0a15f400891f497c72f8c563827f22152f8e5f1827f02f63074559949f155a41c445e87c1057240b4554860f184e) (ReplayFast.packedGroup 6 0x2b245618abf205a2b1aaaec94b1e9e469436186b912e204faaadc2d705060a341ce5559852607b2aabd34500d952be9e294ae87e30fc49a255558106021c1599129074a0e74127814b0da9554e5848aa513822a2aaa7c2ab1059552657c8b09154a40dc5285541a06e28eaa9dcad115460fec9c555338d52537431355059a22498c6208e4312962f5c09f54a9858a4af29e8d3d1047a16343ab903512091d5e66983790362184c81182498eae092422f514186f206c48a04b7584d62dd43be53d1965a2c2479692bb19422b9a8b1c9ed1631415e1b28cf5187a0c8a4e0cd8914a1075e025952f193a45fc3fd8dd31b5a1bfc4e0923500da4cdc167864904aa075ca2949c180d61454a549045082209b44e04daf8362184c3534dad9b2e4cd46d68daf163136b611e89051d3a36b482b4e0b86f206c4309812c937326e454a49e5a9de19049e2923513ca104c208904527a24e4c3c087c122b6232ca9949e5a78a392470589e480f32e6403c945304e645fca77921f2a0a261c70585490f820e9c1e586a32a66184c48291631a770b7c69d49059196292a401cb990c464b7492689e5001e2414713829110052796a29852500f2190424d8e1d13ca4e9c2655533965a2c24573902d164532765968c9d22ca2c8aa77cb2b16424594a77552fa54a2a92a77d4ef16552f8e5838be3165554b69cb815127fa4c3403e5397810602149cb54c782a2108c7fa93c5298d508ea118b1ca3572a2c8d58a88aa5301a403387be9e330adc3bf49959e322bba47dc99513b6287c47d5527931a274c50b88fa8f77153c3dd5525807600dc2ed552395122a8c16f8a891546293ca8bc3311a39511607b836728895456165950f8416094aa22d4451db9250e4a18abaa9372cac59086af293513be27783a2aa1b212435089811416271c7a08a3f18ce4de47ed550788424552a81c82f104a0ab416b49f593ea2b6aa35cac928d62a3a4facadd25be296c4fa8a90aa031f3435b8713209153f657b8a4f15122c84536897115c94bf60e792fca9eb2bdc5908ae508fe4bbaa79c787150553a607f9160a71b4e3431654e78596094aa6bd517158d52e6563951714e952a60f6913ca94f2c84572949b8e0a2f0aa4cc5d30baa0264a31548b99b2295a8b9c62d22e6189a6c9cd93164552161b28df0822b00fc08a51578842455aa3dc32d066a294a6c9ca8b1b262cea662c32d198951ce0f186dca8d7296476d8acaa8c7165c316545f852207baa26c39d07e30a541f84bab852a2eaa4b1c0f712c5511661e8324a827504c9b65153910e454aa21c7072091508e563941b91b22c825d5c7bf29d62eaaa09c61f0741363686291611b1a390aa07cff504ed4ed643384a9276948f6343842911812ede214923c970b2edc0a98b84a47b0544986923ca813109c9998429002254a291ec0830d0e4e5c91e53eb884e10a468853978a4a1b4a5dbc7f504e22edc292877ea703221c69853578a46543c82e532595d22bbc5768f1915aa1c1499252f388c20aac22d52a5a8362a8a8bfc26915f145063099022911b22344498b40928307e44a04fc19f820c8a89ec25504a20aa410f5091a81e2a724eec849150125f652289a91531250e56889dd14d91566215907c8127024c0a48af516522ae4339866f0ce23d3459f89430ab225f435786b7163e2cc4425943716ef0b343cd87e1104d25f63388b3f1126510a2acc149012619c4339866f1e9a2ae4594930f0cba2cfc56783f90752224c17088b923ce234c3e68b370ab22cc20a4c093029225f455986af076525f6338866f0ce61974848884312fa2cac5bb9472a177211458c4b779f8a2bfc577865d05e237cc1668a47206e2a6c1b08845082e365c62a845e92fb210c17886af12fa42ec89e884516ee2bf289ec2f11e3a211459088cb163937b61bb8deca1771abc82a5091908619c48488b2d1592233459550918ce21abc82a8845192e2c8282ac84516450526049867102922bbc57f858d1ba62accaa08b2c9d9f1d346324149812619c4337867302922af482a8843155647ac9898aad05e23ac48488aa9094e177c92d917506c2105c767509195760bc478e9446a0ab2af44218cbd954e233455d414990860522204c60f1ff5052617080930ce2374c33786730cba0bc40a4897d08122c1c5a0858d19793c766f9874b1e39102617886730cde19c432e814912fa0b846e9888d081233b439fcb0911962c0a204c88d05e205244be82e11ba637cc204873f0e9a1d2c82a8ced15f941561da82e105e24154584938115ad41564e48a3d1ec6296a204c88d05c2374c78e905500960b846e982f10d8238c49f5888506560d84204505599da211457e4f1d8c1e16247e98f1b8092407a6f9ccd303620de4309883f0e9a01348118133026203bc8b080d3059a105c044497d8d722bdc57c82691be60b34360897d1e36334c0d883790c261d3422f804d082e408a78dc6c1009651343a68e3186ee38c47e9497d859a1d2c3078de31fa61f844be4149a5e605245848e3d9586233458341499ba64d0c71e814915a22d04590889307f2272445c8ae50f824c142c492a49c7b4d0c78d8e3d15a2272475d913c9c7b272471e8f1d119a2afc4b78e250f0254b278ecad315ce3aec7128a6e9e374d0c1708f1b15a213d45274f1b85c20ed44e48e3f119a2afc51d860f0172))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c66c8f4e829301e44228849108619c413f9071085222f45d68425084e40bc61382450c1e0e640a4857d0fe615a435186ab0f6a18b49e2815307364ae41cb94dd2ace0b7414b81c303d6005c24c84ff0dfe4cd46cb86c92845052621292d30852109c8b0800d0292559c0eb424580f2245442288430ce222f43e0827f20e240bc61383ed0fe64cd4122955e87db10a421386c3234a3f148169262848b23648ad4211983a1aea0ebc429084e0fcc09f93c91b190526214842707e604fc9f58d8d1f8a37947a7407990da1a8403c81490cda09fa03cc8451092210c03c866d0bfa39942ea824504220fb480d91870732458420881d687db19b42ea82452a56026432093c5246a13941ce840f0822526487b81b10493157c355421180f219b42fe85d5108a0844aa7874b13a909160a881950b61084603c866d1cca17f42ea884510921a84421952b013218bc32293c50c5a13940a8821129324d0cab692a718ce53d4970933b048a0efca354245a73a4cea108c0790cda399404c862d02a217f4a9593c509ca1914317849d0baa211435088431e7606ccaa792a70d564b846cb858121ee0fb42108c67073a0e9c10882451582543456a4245a73a2b9c11ecb2314de25c4528421190b22cac5a093050dc501e642488430422091403c865d0cde19cc11e860f1e3a45fca9790450ae23c6c43f9337246a190435681b1120908f642286a1108608f420891a524c631047e28e432276454c35c423d908a21243508843047a38c46f994f52aba4554124423da2fe53bc9e8952e80f308444228849108601e43078ded230e0e640eb8413082241142be86a30d5618bc0d8945283af48d42d893fd047a0e740a8814b0ff61ed49f340798422091442288490d42210c0eb804d29ea01e49ae824926ae54243d0823d277e104c4184249929a319c6a58c1b13da299c81386d6847b493490f4079908a084412288491086075ca7a8c67009a374c8bf952f1faa4bb46d689e50492104c03c41d7842209146e9884510921a8442187471c6254bc16f81d7082609249708d97047a3272124c9e51005075e1088843108a212471894ef06ee09142d893fd02a2052c3ab81d7246a01b4167845883af190492681d70c450916207836118960c8412482450cde19cca20424586c2103c82b8245036218441cc83f1a46a116a124c2af05520e9422f81b121fd09161b0840f108a21242d890571c3e334c0d88613292609240994211908a2124421954f042219bc33984cb07e2183c3a58589110a407c4b3824506fa04942049201278909163a589672aca0912265c2110cde553c1f8860f0e961624442924b203d0fc6108865d26a2210ca4443eda2ae2dea108d54f108a212442183ed099608441f88c6729ea27d499d43f184222114aa784cb10860fb4424886d0e9a55b40258b8107e20fccab443f1aada1d344228849108616c40a8814b29ba0fc4a8285812a661aac9e2888105a209541498dee87e30b2caaa88271c5a0fc43de4b81a44a2b945838b2b019e2bda108c8452a9e132c67a82110b02338c870862f28fe2e02870c581010e188c8e185692511361696f8adc99c72114424884310da53f46c2861319c536169128ae5160e361457b4a0d8b1a2e22265c74b1419084642186a1108a0fb4a638cf5274e10849fe85b12a9e132c870905729ba43fc44086ab0d4e0ca42c3861f0422126c2388038a1c333d442288430d420fb4a6393a708420d9c7aa8fd70642035c0f89301165a2be45848f2d257643845735301908a319c421884910da529c9ac93012a0f2334560530198ce4c02a53cd97244a2cac57b9373294d4e9e008913b234a3444007800d1f8a3d3c1df898b0e0e073c1a087871fd933d6a63954f108a1d348ab956d141a2dec2c0950702a6537487f86a919ea19049e2820709360b449d3882caa0f189c31693c505a2318282bc5b121fe0c8a5bdd16120ad0fb6aa788451092210c9ab924d2a0e542413587a126da2dec9df83ed099a44ccab5956d29ea51fcab0556d8e9a36caab5d3572a0a54b41f9953b2ad351fcaa95507908a2124a8394c70022458486284cd0932415c192913306ce55728abc36522ad08f6676823ca49b01ac320924caacf011c1bd816aaa9f210c9a152a7a54e260c3bd5453aa9e46aa78dc60f1bda334c78d45718b061a6491a94a90ae201b29f3c95f00da422c978945327ce4112482d549047a40dc4828a4eaa9f45fc9a592ed120a342c39f42458e9638941229505105a20bc159944da01e51324b3c9672a9e10daab2c74b1c4a0914a8287e11059558e35b8766aa7754ec5a053e78afa12c432493e6aa832b0caa08a8ea8e319cca96483190621ae29cdc5810cde20b4169844d278a1aa2418c94b24c61b0c09f8e431e9e03842f180b9066220c2633cc6728e22b6a4f6d2f70f9a27b260dd39b1b2e306cab14d4b965a2c246a58ae6aac72bf45b18b18929b2a4c53c82df12994d1e57e8adb16322a649a38a628daf1b5c58d549d9c561eda4a6cae9129a2bba9cdd39b15b94d769ae8673228138c63a68e311b66012aa38d47116314c9687f83a493eb27d4980932497032be495d8b80a73b52744518787192d4c0660d9300a6b32b7456b92df26b1331e7558cc707f64e72ab0cad316462a945458a6f077e51ec16f8d28aa6754cc30986a2aabf) (ReplayFast.packedGroup 6 0x376a6fecaa71b5b2adc46c8aba9b530b7423783989ab32ab45559313151a40d451c4c29aa822b025ccc7f10efd09b6109923d0426075c13687331b564bd45b0c7e3242d09b61368213082a41c24f2c017001e13143fc8ea2920b1fe46d4487f8fee12fc379426d8426075c3389071188a210c213933327d644ec008800d219d084e1368673042518860418b808ae3321c00742139ab2075c109873304da2ed42b8800f120915c63f382cd18e638b4273c6992579084e13686730425126e2a5849a84870a0c13b421384da356410981d71092210c336866f04861cec39687391732013486291612aba42948a042438cde2dec1cc85710cde2d8448242139086075c109872d0e7635641368849048621fc33793712672517c99b424383ae084c39d872d109207ac3da87391ab209b4336866f26e21044978824328de1314a058c2884874f146ac81d704da19bc9b882130e5a1ed4121801509ce1bbc2378d5903ae09b43379371082219b442482130e5a1ce439d804d0cba50ec350914113ea53f4465954889cf1044a0584710c42146498e421383ae09b45da8b7b26e2139461487a50732356442489e5002e4ce410983a5073a211430e8621246a1ed4a2f837704a6139c336824493cb075c1368bb516f64dc42728c29073200ec41b84b5073a075c2728c2904da35646698e83109219741e6884527f607b4aa4949113ca232ca7e4d5984da075caa78733176a35646438673001d35660eb826d2a9e1ccc5da8d590fb63be43398dac9be72b441fd8aa29bcb2a544dc85c09b5b2dec5b092169ab3075c136954f1ab2020c0a88199170135663998849176a210c5bd8d59007200342728c289ab31ccc5da8b7b00221f9c27287a5108a51344134bb58ad615bc3794bab96762c8c38b8ae6973341b43f882710efe18845d584ee9703503c1d24b618fe209c43bf8c290a4a00ea482c673258e003401c47a5855a0aa437a44e5855e0acc37a426d83ae09b427287330fca160416e882d104a0a3c9cc46cd95fa2a646c48a4489cb09b436687a503ae1b3439d8739009a553c13686d31086139442286a11092021432093c5246a099c1ce83f3081e450448249f595e6270658e8a4b14d225c457046cdaa9e075c13686d31086139442286a11092005c13f82dd19a6082410a81bb0c464f149f2908b0d9a0fcc482d4fd120a2702265c4cb15e5270658489c115492416465873f153e362452547a58c4615748e146d389863992366c57d13e913960eb826d09ca021c421954f0d9a1cb43da824313da51bc0a993fd0c5a103c2b48bb48d9b075c16e86230c5a19040a98081097e11c437985630b62211424d45b199a6183c2838ded00910bd636682f51081139629187ef272909b60eb826d0e6613942d88017190e003c0a891728b63075c13684e50e662e0401c8b61295e19042d8923505a62414008841318c637f22d8c1d704da1ccc2728b81007252bc2d889050da6242423791330f492416399808304c62dec1ce47a58b62075c136873309ca2e045b0862f1a96210c42486f307321be43f38151108a0e7c35083f308460864ab6953b2aa62334a6b8ac08b63075c136873309ca2e045b0862f007252bc6a5884310924b841d3828d0b36209c3f380110da621140a8846f0b621be41f98423043255b4a9d939d2aa513963ed950907db09ac3d0877884db139400b88430f4a075c424884522e60544007933904da1cec43f81ef05224cdc9a1426d802e45cc0a8800f042609b499c88451092210c3ab8b7b07da0ab41ce89050522334c0f7837704a62214278804a920b005c67185290c4618b432281511209139642187a503ae2e6439687b50e7621245c081eb28de553ca57806b25e20f349b88151297a13926a5c8371cc913965c0946f0e761cb442481eb10861ed4316862708de4f14272826327c60e825ccc7a51086075c3ab8849170200ec5b0846f0c824f14369808316f621143da954f25e248d492b81ea90073c5c59147a583ae1e9440187391732542443e920d0316003c99c829320d92e66a96857090071e9442181d72a12200c5bd84132685200ea96880305264ce23d2c1d70f4a1ce4396873b10864934a8488490b16019c6a58b9901a635646d687f1251e382caae4b9997323924006859b20d936b66ac87f12276344400890ce9ab3264c2928e1c9a975424033884901064e5ca38807d235a062c06a86130d551e9642181d7249a54243d294710826553a3d2cb7b27fa200c01c87a50a4a00443f88e1c9703054c5c08b9899eb1bc44144ce380d2398a64ec47f1d0d306e13383a2976b15948324b81a40e35625bdc399187a2eb437a4039807200ec37c4b618c46189c0a8839908de00ea4fac4b9240927b625f8b6093cb0ddc10682c9049927569b08b20929b00440079524920b1b5499c483194fe0b7c54c423d95f22b9c11e8a8a90074ff4a96906d00221fee007803b03691d5e37c86f3056e200235dc73b041a1be22b8c99f0fe2003a0dac1b51aa51396400906489971f1457843ed8dea084c0df9367242d0e6e326923112ea193c4b4826b28250e6637c91290de5091639d84c5176a091216ec5690aca1bca13fc6f50ada1be2122c4c500721be20ebc079184e19c4838827f084e10a43508849108a24540a492f511d64ccc00891a5001a3f140eb898b2ada)) (q (ReplayFast.packedGroup 6 0x47f4534857d1ae201b416781e320ea292c370c0e1062a1b842e246b987d251c48c843e9a82619c41f48c3b272a25321f4d19128260fa44c5908925990fa6a09946b28c64b2c35c926315fe2a5456186b724ea0fa43e08bf314be3f56388904897e7498c0d4841f0a162ba416a81091a42117453d8a41074e34ea35cd46f0ce24b2c0bd941328d6518c8c8850b0d71055633881548d73226c45e88c10d721f043ff83f30bc2522484491eb218a003c7e28e4305ce3f54a49832b067a2fcaa49d017225a252c38794e30d8552261f992071a222a9c547818b05ce524c43b9247258a5222a49d017225a28ec387948998162afa5f9cbf31e9d518e3388c230d0e3442965c6711182464444d92cb11791ae635c908915812f9e5f385ff28c551be338902f28dd51fe23993caa8df504c8c8946b28de51c697a93b2a8df48f4338902f1a2151ae46b9190a8d31e343c788fca8a71094460498b80220034007898aa75b29641a98a3aa5f72bc42f08b00a59b235c5655191a82619c48c88c3b117a4e544a68bad0ad24f5c8ff8be70c5a17fc2128596a323464459992cd16564bec74c945325ea19c455d850b15ee2c1c2c693af18464eb2a29d19125f62aeca09850b259a19c45958b07239644ec3438aa328a651a48448ad0a8d30ce480c912d149e1c3c0d38c0b15c9514e93a93aea5f74644a09923d22764bd4338902f275d4b363388f1d117a2304965c7e30ea94646a2094130ce2464496593d520c20552965d4410ce22304321910b259a1ffc00892cb12f64bec8b95191a882442c3388f1d17e20034008800f0032236c688902f23214b3633886432599513630886a2a88319c44608d6b8c8635aaa1dc3a91e1e4fbaa11c6b7073a0f2c6988a86a82719c488582b91181503e81f8ae4a7fb548c57b53b7a76e30ea9fdc8d7154d4fb619e93eb8e2244b2690c1a51a41368e37f912c8d0f1a1c6d153e7a62e2adc597889716394bb69768b02a7a311bc26241558022003c006917322da00340aa8528a793405c56153a78f5e20a29cec72b0de54e5e1048870a0ef03d483b5395832a06447038be6929b00344a65327913648923e4c7c9264d4dd60df8218a6cf41d40dd821ea6c32a541998a7aa6bb2a7c1998a84850b0a1413b532783fa2822794c42d264e3ca49ba5359841e4862324c0f30c914376019802f21ba272a96fd2df156949ee104827e9f5b1c8c59b927b16391c8e3918fad14d546968348b37163a1c6c5705069a34a41a4571535795c611fc58f51a58e2a46929a8c1e300d92d3e19c8b4e87570eac4734897912e3b2a99dc72d07314ce609f8be91e9d039e01780e6a6671cec731531b88b2117c91a924f052a05b41f7530196d22b7497cc71b16314bc64d48a4c9e070ea478152ed90d62a7a4acc86b0622256476c52df95523c2455852bb893a3b62852c73d214924268fe8add0e422c9a285c50b121219c4a6c521f9bfe3f12653c20f194d381e703862c9ee71f8c39a86f697eb0d8c023951496d727dc7c489f29213142c42389090c7e19c43038bf5109a2dac311851d275e1a9c90f894f1ee5487e20a921ea54f011c80f527b8e3a29a27a8cb211ea229b279dcf3b1591495e5908c53165528a65838a4f15122a8c1a58a2896932d1c5a48a869c2750ac7098a349213142c423884d286e4ebc31f860717ea3e9431186a30afa2424926c5b710aa3d4a925c1e30499381e2b2846f22e51dae1ba8e0682ab01a428c807d02a9192e3258ab28ed31da43b5523b84ae558a90bc46f1d293ade59986b116411b3654c92f90d9918f602485028a17142c31e87dd221518f631e86710a16211ca52863f109a2dac2c593af24762ede20e87f511852e161978aa08c7b3adc2858847170a18f45db8f4c9d6f19c428588eb109a142c423863f16d63ada628cae5160e314459052018f021dea324c3590645142e28586710c9218fca9c46498ce2142c42386492402485c98d520198be40bc90052178ce218fc3248fa5109a142c42a91d325d623545708a4b255e2a12324c6710c7e188c5fa884d108e19249d75207a4f62b22902c32b2259480645e87e91fc646428fec7090e1e2b82324d1fd0b0e160429488bd0fd619240c888c0a3fb2fd431f94690d52182ca6e4e51859e39428efd2af149d46b61a2912c9c030b440f08254977701340944b698e061c3c56d468185a2095414988288c972a041da8b2a8a17142c32586809073053c8b946818a161a049f68bf523be029c0c784c309822eec01d90cf266638023b4c8390ed1142e28587ed2215142e28586710c7e2da446051a58e422b6a5b4c62305ba2da2834c717163d3a5e59c871516412da6313819116f5142e428867117e218fc33886230c4e211c4f6884d0eb63c744608191001a142a4f6c7f9117927963fc8e96932727b4008450b8c92142c4c989e504121fdc834499396d2262c4c987c1234a2ebc89d4d63834a358a8abcb31163e1e1c59e51538e361c7452d50f7841a486250cc1cf1431438625a84fea19f47f4294917300d245a2852c20d0ded422e23786f2a0af10ac91b5045985e296281ac34114651a1635b90028c7b1a143f9863c9fab003400880349edf3dbc3bf4f3b948e2bfc559901915353c763428c4496c31ccc5b04f178d0e3f8a731c7f11d2d392626283989c3f083c1b28e0ba25e) (ReplayFast.packedGroup 6 0x210c5a095350f221b1c367883b0d6a1acc0e88b790b4d35de2678e1110862eac6bb8b409c232be42f68a51099e142c5918c3922162b4c596873319a535de57c85ed14a2133c2858b23167635dc3c88b2d1a4638445374e3f85e21c6c2f58c6ba85a44b261ccc39077e3b1a61cc4cf0a162be4591843b187255b45378341039e31ac7f58bc29873294471f80b90bda30e2885caf90dbe1abc38281d717862c5c0e7858f14de55b45288fdf817217b42d344ad8e721d1459691171645129625084a516bd119623284ac9e533b9419283230cf219d461e4f198666387e38d8ea8877b23841de88f89bf31cec70f4cf585ba14a24c4cf2f1e3114ae1298251059e07b2258cc4916aa10645d6431f896a121c2814309808e0dd48ff82d510be41d486281a506120a442304309808e03b416a837510be41d41048309034a01b46908461032a05c4094430980d201ac2c281ed091e1edc67a8502840b107c22d40ed8c2203b208cc375008e4d9c12940ed9bf2213c18f80f501e2215418487510e9e1d243088375008e046407687b50962080c102867726923042076c31f01ea03c407683090ea2001c308852b02ae03dc1ba80471e52262416482b504964aac0ec806d006e120c28d94b09313458421c84b707960e8c135827300da00dc24189889e53107489c91609bab1a242e944b18c2214ac18f80f710aa03b41848751000e1d240238017096612c42808483249e01b40f092ab27c6087a295c375018e06ac72a44b1a69211c429e855d0a55046618f80f501e218441ba80470962081425985011baa04625becb3716522df459841198c220dd408c8e55035641c208cc375018e046491d4205806e07641029161096e14042b0901a896306c42584b87a55601b2258c31f06121d4407a874f0c220dd40238e55018e48ec24180a303b208148b0913904050c7e1ba831f01e612c40638119170e15f42c19161082e48ea5c3c61106120c7c42787510e9e080c608841b0cf63f7a258c61106ea12c218fc8550c220dd4023831f0362408a003c155000d0c7e184861106ea011c0d281971caa031c18f84eb18210c7e0ca923b063e028c24185830a010c7e0ca923b032e1d2400b831e8a0b163c2c68afa863f160c2808c750d490c260768611008e0c7c04280f5034a214c5c38309002e44da184c61106ea0c7c0d28e5501da03cc023830922790c7e3088375063e12c60d88e54863f03b43088375008e032c06080c70232367c051831f0a0a12c42599161020a0b24a874d9f802e0764429896b001e3ca425b9130863f028c241924f00da0b3c18f40ed8c220dd4023873d23fe03b48b084b92216141c06085631892310c08240ed8e7a0dd40238d9f0c2203b40ca81a500fa395425a80c70a0e14142a2923ba49e4da403651ff841a0b2412951fd897215e4281431fa322094c22b831f043d464604380830592094c61e8456a2170dd40238e550a0e14140d5854520e3493c94e806ca0b3213c1014f29806e041478ec1d9040e094278bcddb041e44ba765c5630ade1aaa74cc2f10d4139c62c78b169c231cec4218cd3268525362ea80f5129937ee442837115162be41b28aa505be0dec528837715a6210c8408b409ae318cc6854d6b908e075a613c88f0d622fce16f91e092cb1c54896467195861784560450b95f252ec591417ba6ae2bd20aac50b0ce205ec0eb907110862fc44f68f1d117a05546fd946311b23ca20aac17b108a142c338817b03ae2fc40aa8c2704da4b044218dfd12ca4bb454f82e727cd2596285817b04da19c40eb92c110862fc40aa8965184e4d6c6fe8e9911b22b2c5618a8f158e2f9e43582e71d9525960bd88450a1605ec136867103ae4b044218bf102aa37f455182e7184e2c1c4358af70b1a3a6475b88408eab2364553415582f619c428581d71e3a27b4960826d1e2e0552314ca8f14760b9c9e4417b8ce205ec8a186290ce205ec82c88bd11822b3c3fa87dd1e9a35ac3aa8b3c866f0cdc526475591b22cda314c17b0ce2450c338817b0eaa25940bd86710c5250024b2c8eb0ce22edc8448686921f1e8473888268eab19c40bd8629100e1d5446046298ce2442c32188eb282623043148d6b001a1a1c46d8d1122da52943b789228c53259431488ac911315f470846878022533a27dd161218a4ce21f4c90f185905ee1f4817b09f64bd459b44fb87d23c740428671100e13ec61d88bd27764f5c2b4856d28a62f9a27dc17b07d2201c27d8b3d0ce21a1c61193b28d0f142c0bd8af5160a16341f48f1d261e2cc440384fb167a222459486b715421a1c403817b07d213ec59e93b30a162bd4582858d1e3a4c3c598878511122ca43e184152476508a343cb5b157113ee78e867127a90fa60bd94130ce23d341f4939518750fa60bd94131e9a48f455c868715420b9ca208e992592142c57a8b050b1a2cc41f48dc116510fa60bd94131e9a510459e8671117a42243f193b282f719c4a3783e902f647fc45e417ba8de19c41f48f1d02f635c45f984fb250a46426b8c4fb23221ae646b8ac289f751bc33883e91e3a05ec35c84fb17e71fa49cd88c289f719c435c8c2328de0fa478e817b09f6464444d850b11aa474c9589317153e0b9c5f98333067a0cfc5428a691496493ca9092cf059e4f125f9c50b15e617843388c23153e02b48968b450e22))) (q (q (ReplayFast.packedGroup 6 0x2512406c00b1a22067c46b8f4c87ef067c7a6800b11a23442005c19f1e9a0afc8b08011001e431400683f724c626c43618cad1f8a1c3c00583f724c626c4361819f1e9a32b47e2870f04420afc008800f001a20349c285ff129644b4957833f267120361fb9263115e32b47e2880d0d0e26c43618221033e3d3472185ff0d2e252c957813f09f62ffc68481089c8732b47e283f724c626c4361819f1e9a0044007800d006a458460b894b255e04fc42788c9227532b64068687001e0044006803b218a1cdc37c480d833e3d341fb926313621b0c39082bf0022003c0069161218a2034005cc4121ea002c9c28e430bfe252c5edc33f225926c60cf8f4d001e0044006803b006a45842fd85d921ea428c36dc5890e9e141a1fbc19f1e9a0afc008800f001a458486283f71882002c72186db003226c409f8333225a26f60cf8f4d001e0044006803b218a1bfc38486f91f8926c6007800d002200640cf8f4d109e235489d46db87ee31040aa8a150b2a4584862800b1c860044007800d006a0b5436d874f0e6e1b0c7e284a7136204fc1b4824b27660da40d89521060a04a24d8c6db033e3d3437f83f718824584862800b1c860afc84746db85aa0fdc6208155142a16548b090c50016390c0cf8f4d001e0044006803b006a094c127836906ea252c07086db0d8632b45ed8fc48db71624281882f0db255621fbc19f1e9a0afc008800f001a00d486283f70d861b6c7e289b10e1e0b544de920504a526f61fb86c3033e1b6c7e282bf000e4d9a36dc19f1e9a003c008800d0076431437c873721450fde0078011001a00ec01a90c513620b542c4874f049e141c281882f0c0e1b6c1fb49b18022003c0068019101b067c4678f4c8ff70b543a78de287ef153424c419f8022003c00689bd00320fdc0cf8c4087ef212409f88450022003c0068025267e498c0aa8a150b2a0fdc7e28867128a1abc4208155142a0fdc4458914845708ac4068a0887ef0fdc62087fb0e7626c47a743f7801e004400689bd0032067e4659098830b04ec0cf83f70cc6037c0c249b18d420044007800d00764cec4a289bd0032431488789b0a67f17f499f53b988360c9a4dec00f0022003401d8035137a403436149bd908e26f29d9cdd1129526f60078011001a26f49d9873303ae285442289452132163c9dc53b3801e004400689bd108a251423f82bf277628542c78843276644ea9ddc00f0022003401d90c50df2075a9dcc47f057e4ece31985a2a737163c9bfc6331a094d9e72f8a14a6931ccc77c500d8c1e4d9a04bc32d012d0afe4cb8847057d26c67cb898a857f265c2ee800f0022003401a89bd2692498c2f1894b057e212480642bf801e00340088035007617744cb89bd2692498c2ef86c326ce00642f1894b13620cac1bc836706e60dec6888e43027e3d3c15f937f0e8a1ce44a28fc51a8f073c6a353958b420bf29bfc997001e004400689bd2692498c01a803b0bba177c361884522614d9e3a58ffea693177499fc011001e4dfa740c0c9035a04aa5fdc5831d01265e007800d00222fec00c8f4d0bba23544d1899724c6178484f4bfb9e9a17740078011001a2fec4de85e126cd2fee7a685dd001e0044006803b22c22fec2eb933e97f74d247a685dd001e0044006803b006a2fec9b4899728914da62c4850097f717740078011001a2fec4a585e926cf265c9314bfb9f8a11cc008800f001a215409f8bfb28921d043a789451a323d3a5fdc00f0022003401d916117f54d267a6800f0022003401d916126921b0ca2485eb0be226f45fd894aa69317740078011001a00ec01a8ffe936317740078011001a00ec01a86ff26ce3f144d88f4d0e1e1c249a449b193621b0c2ee800f0022003401d80350dfe2114423913093634d9c7e2870513611fee008800d0ff54d9e00690c5001e004401d935b8dfe1be29a4c6871ffe1b0a99fc00f0022003401d80352892162439a8506a67313ec4da520380ce09ac90152f5951223545424d9f82ea196a2a2c5450a961aa2078c603008e0dbc07a80f11b3e00ea6b4cd6915760b9c55152cf81ea03c42b88036a59717440cb8398a557180494ec4bb0e7247e62e98bb50732065c2eb51d9839a1b228ebd1f90df100e65aa84c1041e1cc413f935923b200e421991d729d14a1680f80851d6649d635186ab02de06ca91ec56d0a0d032e05580cb0b4a2be291dc50d0f9e1d928ffc60f1bd944f638e912c9427284c0aa8a2ea2732a940aa8a9687570eb41d5505188d6414289bc2e71cd5449624e911d8cc23b62796cf2d02aa35da88bc47f223937a62628dcf010e37a26bbcd770a0a2ba2795cf2b224a4cfa755ceab1545442e61693b9062d3a3e7478b40a1972c2c58a8787161d39de73b8afa9fd742c42d38f3995ca11fc5904f318b0e540a71fc6b12365384631988a29bd31f949444d778a0a37a261ccad10c662b025bcc7a518e527f633c8f3892a719dc351483b96460bc42678a2f13d6269457c850b10762cfc38d85eb225a4e1c1a58a5116f2169c4a982f7017602cc3658d27209a1e4e3c989fc96f32be4796858f21962c5a4a9c5eb0e3644b471f843b13d626942d385a305ee02cc3658d271e6222744a988dc907720ec267850b16460bc461c910b15a62cb4718873319a608f241dcd77099e142c57c8b23145e27ac4d28b3b1756) (ReplayFast.packedGroup 6 0x453ca69884923cd534e3578a8b05c2479c423862d15f22ef458b514f8832062c0cc88130f82233495186ab0c1e17f4aaf4eb196822c84595885915763ac435791e710922a2417088470c5a453c57b54cf83160664a63c59b21f953063bc85690ef939863f78e60a9771de43bf85430a4d529e0cc803aa9330d746254929884224a23e4c8690f91524e1d1839d032210daa44c429084e00ea345c68b007551f66df8c78a1530e7c5b7816900d9429e16f9516816f429c9a140af8b1e17b485885a308f602dc05790a8a8e309cc1d1494b883e10744a5546f888e49faa35c4b528c7121427f5249a4922cf2a2aca4b0bd22c0a85cc6792171512626091f8a597175c96585d2a8833f245828a4d0bce2b8aa09ca4b0bde2bca9f1c39127c617742e9867727ae17749f183910ba6175c0cb941320b1508e01d821928f9504e39a93e6a8031cbc9f3cbb5073134263f68d09221d4f8e1c884bb27af534c5268af50bda2b8a9b3c54323c64d9a9eac19720454f26209839ca7771fbc3f8803aa773104c01d4241848211829d9c06d1e4b0b3ca9042359e4a4ecc22c82c9046a4ede37a827f10014ece0c593a316f53c96230845b046a3c9437a538594a20cfc5525371953e0cfc5254d9b8332366a8e4c1a92392116a040c7c5166d01fe39b82d5049901f603e808100fe00ea9b3c76f0de54d6e29e8776973f1e7c2c388248acb159410187db0e6e1bd42b2820323ce1f6c39b901513061e8416a8e2d105a1604106803b173e1bca99fd235082611725cfd33f17623cbc91a8413173d4cfe8ee91e28acb159491cc7db0e6e1e743bc8777104a243c29e898f115a48c47978fca8acb2cfc0568b3b1d4a4164426884b0aca2a2c5529387267e07c491c8a250412083406b926314a203845848b831cb1498e0d89262a67f2cfc75290590aca2cec4259387109a2c8c38a8af924722f7499dcb092673178489652638c221daa91ccb230e2a2be47548ae68acb2134107835d106a376c20b8419225e00ec947873d28fa1bf426185650abe1ddc4528e4aa43f083c39b8fcaa40b0de43028884a2c32bd43198b12a2871f9c3f2803aa18b1aa435385890c2d428e5c185daa13f198458a509d880e53045ae4c1992ee116a5d9cc190a4619fc31181690fde2ecc4f0905d12d253aa84cc4b91d35418e44988991612055457d4fff8d621abc52492c1148d3f165208a5f15ae2ba44b88afc9ee72c2c38c8a609e9f2c8438c8a6c9c870a0c16c4e3b802e01ac2a691ec9b1b0d6476e46db8c22011c36d4d5387e6207a688c5e9225903c625980f0994f10ac2168ca700753426797877e995b1a2c344894a988300bc0188a25136d30961ba8c2484c32404472813d04c12fa601d8bd18cf6450a50ac0b9216126f63308d8a936b0db44424945885a00ea200c40113622962200c2f107520be44a2840126f126c61788ac7039e4fd24d1c66113912516aa68aec8d87210435794548c7718ec57943c989f238ea15fc087086d04fe23f8a3c80332a747848a98802319dc9db400d8022003400780250032067c46a8f4c807704fc620800f001a00440128019137a1a5c0cf8f4d057e44b2012c13f1882003c008800d0076252c7e290c50d2e00947a7819f1e9a0afc7b986c3036b1c9c896413f804a3d3c0cf8f4d057e003c008800d115e23244d1884f027e0d241e481b5227a25121e4c19f1e9a233c343894b1f8a003c008800d00761f6c6a941b592963f140078011001a00ec0da872b26e10a0638e90d882bf0bf417c815f05020f224a5c0251e9e067c7a68711057e0044007800d1296268c427813f13170d24896494b89f631040cf88c91e9914de0568536925f103c194480d8c0e3ffa34bc0251e9e067c7a691610022003c862800d069e1a5c68844fb804a3d3c0cf8f4d0e220afc8b08011001e431400684fb1a2244b434bc32b067a4ee44da44fb804a3d3c0cf8f4d057e0d3c8964025801634440cf8f4d004a32b21fbc47300c10096008800f001a009484f40358e3644b2012c3f71882055450a800b1a22067c7a680ad0022003c862800d0b1e00d431989a311b626c4343813f004a212c4a284fb1b1a24bc44c88711a5a3f1227dc3f71882002c4d8813f1a22067c7a688db0d0e0afc8628871243d00d60058d110022003400783f7101a26d411084fb033e3d348b090c517d2167415f803511b61a1c68490f524c633c468580ab12960d8c0b586970251203640683f71882055450a858f033e3d340058d11057e003c008800d00760c3419c898b085e236c61d868724c626a44a59063128a44b437f871b169a1b0a4c5c00b07ee3104008800f001a262c012813f136334440cf8f4d0022003c006909c9317002c688819f1e9a0fdc6208155142a003c008800d1362222c44a898b134526c60cf8f4d00163444656800b1a22067c7a68339057e003c008800d007643144d88fc526b644b24d8c3f71882002c688819f1e9a055450a8011001e00344d8898b93162f440aa879d0fba22fc3bc8777072a149c2a088ac9363163c91c480d87ee31040cf8f4d0016344415f8011001e003432e880d1346236c3438bf1109e3f1409f89b11a130fdc6208011001e0034012800b1a22067c7a68345006a43144da8d8d125e22f41d48fa305f2252c0e1836304a220641254cad91ae44ea4d8c84b1bfe)) (q (ReplayFast.packedGroup 6 0x64548508b90ca54e454c4da99b52422c67a558589821bca6d4c56910024fcc0418da8ab07560c0aa884325c1560e4218e9293db230462289ed2ae710a401d4e939d2655cc5995581874e0e827f3c42528a622fc2b793a50ffe483c1598fe7074a0f640538156aaff29d416f957e843b0ad410e556590d21b7c3b89564aaff370c565557d955628e45548a5712e22ac2abdcd6f14910a1e16982871e1555e604281a90cf24832a08d41115a140d60c5920c869b0d3451d903514690d361a68347068629621a6ca75069a294aabbca3d19262912abac689174d55ce44a8b14aae31fcc3fa803a9af7290c5758a7d152e35ec530556f95e22bbc6e18a92983b3074a9e8a74aad708245ee5569a0c2251483e5567946611fc7ef55659b2e2102ab1c5dd0b493a0e19183211d06004c10d55618d3a4732aaec65712ed555608f83269b8b371401d555392e2290aaa6cb0b0b1e2bb2835d06b15f1552622981a52a831dc44155523aa462bb2a9cca7114aa2a4c51b8971152154d654b95339616298453e8a431ade2baaa91ca791582548c52e4fc59f8a29ea4d8ca7514b22a9c17089b0aa5b02140418804aa573aec5375525a0c241f42ac8944aa473aec555551794ae0b84529550f947629d44b88ac0815302a403e507da0fa543665f88c08c5318a455350c7a18e22fa200ca7f15620b842005509883e1172a82c169073d53d65598aa91b7e2aaaa77c7c1117103e655e82e1151500de07c8036a707490c55a8899161d39c67388af8a64310149c14fbd9f7a2c2a361d1750d864c82a6cc2b70552209aa69c6010e7212ec7b0856f25954706906806902de4702a30c8c125b3107c01d50e98a9e0a4c4c187b70f7921de43c92d910ee532452c8ead10f20cac20d92c314d2235453683df21d21162961c5591c1521de43c887714b2235c961487790f221dc96cca6f11924b0a43bc87910ee0cac96c8a6911aa4b0a96cc1b1299e32fc96c841f007616043f486a928c220ac2cd8460a8c31114a3052d98362533c65f8c0b14b6117c96c88c324fa299c3e0881b14ca1adc6088b630bfe297aa67c2cd2917107422f54618362116ca21c41d2757107c830803aa587213c53652a994ce1e1c53150a98a9e166c8544b5388ae2d4c8eed259064147368e6898e90f3294c1a58a331d7e06c475e832b015a46b453788c9119e29b453491d723ba00ec2c08879081e295c17091cd131e4aa435451cd87c24732954c84d14ba212c53185810cde15bc53091f5131e3f043ce8e6b14cd3f064568445129121e61958ebd1d7e294c1a58a33235a29bc4678a690362475c4648a6d23ba00ec2c08879015a306432b8fbb0d5217fc305865d14be3f0452e51dd8362106460c86570b0e468435451d7859a4aa217bc47f17860bdc2d351ad8362453e20d90e908bd382e61190891c1543a620d8c23211222fc33d82ad00753e460d883bd8c221ab21ddc01b07760ef4180413f827e28fa7acd1d70de53b564e68aa09c230f7c4564e0b8cf600ea703c28b05ad0316062807c89c7138c9614cbf8cf632fa6e6c0d72221358e22d846105560b6265fc67d00752e462b581970075231e39b921f041e33741b2836314a2231c19480d7167e02b437c86f5093a450c07f818f032e2c242f485c50b2a381c58b48c7918e2e4466e835d15a60d9459f832b1516487c107873707e61be437a827f16f6373455e936305c20ea465f82fb038602ac9d58f910381337610787371c152e4610787371721231e1078737118e2e461ab912f2231231e39b820f0df2130458484b515ce1bd48a1801716462a2c4638ad31bf22cfc2f28b3f0e3646b2439c36310e5231e107873705aa0d74295841900fe012c9098d62910f005c76a48118e0a43a23b8c7df0fc200ea3b7d1dd1eb110c60c5818906510afe04282be86db233456240798f36260c3ce87810f821f843b887df0fb6204440a876f0fba00ec0c8818b299e01e4995836d16422cac218888715122cac590818b033206542308cd914da231c1bb8b3c918f0fcc5908b2b15462a241958cd914da0dd452782df103e4e2c18880d903e21c0c4f38a2b02ba2f0466e81c315ee093c02585f50ba910c63578aa3074610c45ff944314d90db63ee87db0f3a260c3d0879b0ede1f843ef803b299e01e4995818b0332064440988150ee21e041f9836d165a2a94463832b1c2210c455e82e7229e2ffc5c88a6ea29f2af4218832b165a2c8c5458cd914de0dd45288d6d23ee3ac67758af89c231f843b887df00760644a6783a2918f1184443436d8fba1f6c3ce89830f361dbc3f087df0076533c03c932b03221dc4708836d110f0e8c218436d8316066440a8781082611841b688c7110e1e048a78eb114fd453e44388130f0223248a78377150e0ed4451862f1ad9453e3e0878128c21c1c8a75461910e1e045298eb1876a3ac28a7c6af19b25182463cab114e6232455c837729150db640a818b08c20cac20983f317fe0db446488c714d538460c58199102a38442098461229e0db44648b28a29f221c3c0864b1d63228c31790fc80f306640c887810832108c758914f26a6211c03c88611c232334564407980f23a145698abd15f22c5c1d78e10a29f06440cc841908463ac4a6c914f165a534c59154d98846106455394d7919a2af2a69c4230322066420c8eb11d0a) (q (ReplayFast.packedGroup 6 0x5600a80d282af00540ab415b802a056a009c01302ad040e0098102820b004c08251ad885a30f28d5ca610c6629728b6cc391589447e25b86030bb1439e46d8af28b5b02b42d650e18406452470550cf8cc60394689508da7122c1a840cb11162a232c58b505382da058ca38504381de292a7ccc0b90bda42c2748c1af1f3137ce6f98b4099434b4c748908d0b8632840708a3c97d345242168be8a08340a4214842717d140a646088bf0fea32fa7fcd2b715dd0406230810108b53a1673189609ceb39d4658807c8edf4f143b7488d911a3a1455d4fdd8baa176c2fd84c6801f003c1378b989eff214457c4f61a61a4a6c5dc4d09890e4382670c1b10c221a924b0c03b0fde30021cdc5fb12c1061e67082e1156e0b7c54f80a7881e420c4e683d1266e116422d8e4d1c860a0c0368c4b1962029c03e8277030e1e9c1cd84f298ff0c841548e0a8d77153c22d845902de0a3c036462993c234220a4d2a1253d040615591d481df184c421884715e603bc57086291606177c080814916222ce4319858f108a341458e4629a23618a20b5c04d20a621240b546298202211c0a48b1115e603bc5708b270d7631fc3148e49160518a659d8629094e177c88e4c7f953e18a4621884715e604040a48b110b1e2c9c4248a8505be2114a8546bb959a1aec59d4c439672222c8f8815516212d4e2ca8c7e81df04046218101164e2d4c54f86a105be03bc4228843108e2c7459c8af30d5e222c5de4d5b83f20cbc3838d5a983b365444f82f896a730747948b530d413ca61bc91ac96a7040430a80ef183a21147128e4916060de44218b39163a2c9c0d88f29293e103c5a9832108be0f3492c4f298b2a222c73cc6af1b2139261bc8da981ee3ca260ece25108a30747ca8a69153e2b3458e86a11afb0cd416f9040983b30747ca836725c6352e6b284251957230445f867d0cf644a2621cb11108e052260ec6a114d22adc422951316392e764248a848d77233459c432d839e3522080cb9d02022c0c1968367108e21144008af3262e2c7457085df08fe210c3098df9009a169c0558fb926850cb654f8c1d159a211458e832d06560dec1b98a69150a0b7c35d432d9f2a184c54f8c1d108a2c745668849110a2a1439d82df065a41045344c1d86f2211c4228af3163a2004570884919a62a1439d8a69009a0cbc5eec5f9015634525cecf9502022c0c0aa8b110b2a222c5ce884525822c744248b2f150a1ac44c94b9d82aa2c44445889b108e2114579863325824cd45ce841b06ce399c9388322973b2b3435083bf1145264e9768d31153d20e6309837919a606c439c873b1cda42240268e0b204520de20a845a900318543abc73911090406955911b1092172c54f8a8505be553c1bc8845163a0404534804d065e073c5ce85f88d77073c7fc8f948c5302b459b8b3b10c2218c4328b2716062a7c31485cb86ce18147728b570d7639d42e546bb8c0a2d5c2618ee503325112314c0ad166e212435d80ad166e2cec0778a850c522bcc4328a9f10c22c9c6fc89c08d7702b44228b368c5302b44238b368b9720dc2e884328a5706645bd40ef81de14ac59d40ef815a2cdc88680ef015a2cdc39c8df904264bb2077c0ad166e1ce45348845108e1a841098b1d15e62c0c97689e9223e1ce41b3832301de03cc9358caa8a5702b459b886110c62c9c9558b02895b1d4459d91ab095a29ba13cc84700f50916443852a829f307451b8a7106862a3a03dc07b2ada053a11fc0f3181d053e0a781552a9d08d63369449186e1b4c8674213a9a6310a0a7c07b03ae040639d8cd280f72124080807b016f47fc718407b8202075c03d8245016e3d848738683228502de0eb807b1bf2040439d82350596053c11a80b7047e0404165815504260b4413c8245038108d6025824503ae01ec080873b04a608d400b927b0ae21a0c17ac1550426220486785d4846b075c2fe866d186e08d46a5424583ae01ec6fc81010e760824106814f83ae053c4ad8837042317f496540b783ae01ec39d8e2e80f721240eb873b02aa084c4219583016e012c03d8365041e3f746448887051607b203dd17504222b0403d8af88423084453a8a8b2a8e29ca108cf2b1bae0844528850b20022c22108d175048a0844560807b95d228fc03d8a92842345d42e582112102292451e8a451482410c358878708fe163417a45cb951e54f431440b79092075c0aa82131086172c3078df9016e3cac122832b119a18a2122c245149d172e0aa82131cf1091655d8b0715a2059455142358da635f20a7c013029e00ec9418bb50469053e341814e846b0b749c6414f802a021441c410182020054009884903ae1cec0aa821310864d0c1bb91ff1bf2221402585fd046a09540a78bb50b961d5a0a7c2cf278a47fc00a873b0d76189c16e814f1c9108d690982348203075c39d884302aa04046d482450de6476c235820d13264b1c9a1837703521aec814845e8d770b3c9cc424582aa075c08088430e76091435d820d0f4a12d4025825306ee4d0a122c1d70e7636a40aa8213258e2004042916c8203075c421873b02aa01f493d82090dea2004156808303ae01f4104873b048a17f45ee8c37009604041b28252848b075c39d807d24f6055412291ff268536a60aa85191b512eae59d8bab1efd561e23f8d229eff2c8c2858f7e8033) (ReplayFast.packedGroup 6 0x37f60ca8102986f06ec0f34757909216743178c7714e61d5c399872d0e761ce455b804d1bfa55f461b8daf8c2636bc0d88379107204c435693a9032e15843464dfd98ee1d5c39c87330c5e17f44218abb0c662abc33686d30d4647042c5853d261130de55388d90b3d1d5e539862f18ee1d5c55685fd2236210ca248abd157618cc557866d186e1b4c06b8e0f154e37f45468f2b10ca33126fecc7701fa03fc2b88dfc9c1f19b42fe943f0d4d32f60d791688eaf3ae465e86130eae2a9c4218abb0c662abc0aa8abd10c64a845398a39009616e42ce8c77151a45d419880e1108a2204abe8e0f04891d5e65e86130b3e28e45398633155e05543ab8abc997b3ae4539859d10862aec3198aaf02aa2af48c28cbc8eaf2f5c3ab518599a6221442283772af93ae65398c770c1e210c55d8633155e459c5568eb9154e334c8ff8a39108a46143ab4eb990863ae455d52a1861a1d5a8b3c4bb28393ae63198aaf02aa4a8263bc84518ed1f463e88bd89a1b342c5394c77908e31da2fbc6771806459c2fb4bd98bce129c2ca88670b8a2f6406f84dc98ef3ae45468d0d18ee542c9c08849108629cc55d957d1c62527aa85cc77280f4a7c55e538186c2210c031950a9d73075c5578c77157a3ae45588aab10920c3455988610b1e1abca405185a2e2429a686c1d718ee2af45558aaf0b1e2ac46868ab310c21abc4218abb10924e045394d0d9a1a1814546836722df36a45464d0d98ee2af455981d715562184557858f15621abc55688430d421d5c9c08aba98ef2aac0eb8aaf0b1e2acc55886af10861a848868bd122362ab469887568e03213c425884d108629cc5588aab15721c04553834518ee004455695470bc244f446d8a57156e16249c64c778e02212c558884315722134555884f197e230445e8c77061a10b4a038bad155a395c8b74c77997e23045398aa7151a10bc8ba8f1903162aa446d8ab7181631da380c84b1562210c55c884d109e343455b91851c1632fcac5958911821c0445e51859a1a2adc5558a731cda00445598aad2b1e3cfc8c28a56ab1f17845398dff151953d60d8835f08bd2f6e6ca8a568e032ac40428a8d156a2eb42b1958f155a2f6c6088a390bd21c025edcab1156a1e0c2ee87011472184430594f48e032ac4559870117b5563e2e985fb0be62aa47848aaa9a1b210c6868ab8ab1b252c460558b997e3114ac4d08923d54e363a78da4a2df2aa4553938d154e29cc1a28011187619dca928bf122de2acc601870f1d522aaaaa3caa9155a17945538a73068a4e0c7c983c911b62adc83e8bf1256e1f8c33e8a57187a44f48dc8ab09f27415c65f8c451f2623029c1caab15522acc98fc70f1d511e565e8879525bb4c7c9c14bd1957622340aa8e728f2b1e5496e8abd17a254f4aa352dda53e2f46ac48bd1157a3ae432192dd115a25dc1f0851d0ede50a48f54bd18eba2f42ac4c75d0f3a56244218ab92b162af45e8d08917a1562e4678ab6a5434a8455e558990862ae43ce9547956e236c553553daa4a1f743ce8b8d265a431c217479590862ae20e6c7170f2a073469355139ac244d41058b82aa17527c55d54d38836530e1ae8458a97f002c42694be80170b542c4874f0ff620bc3ce87ab0f6625ec4bf8d6d035e15bc785845d0572002aa5fcd0d157a511ea658aa9119e2adc4648abb288e44b438d884b1561511e54683330da20cfc53982d514720f7ca9052438cf203d472c4d0d909e54948ba8155155e21344258aab1562343492194469a1b2ad43ee90ad218e3432a23c58f1ab31ac48f04c778b3a549463b865d0cee356263bc155155e163c0568bf1117a2acc3ee938318ed50ee3ab940723ca2af2a03caa70eae2ae49c4938d91b62ada9c4d38915191d5e54688430eae36b46fe93898ab232fc46088bd085a1fa48f54dad86c2382c20d8efb056e0c823abc8471556210c55d86a1108a2a349c4862f0c662abc0eb8df9271a36b45538361275255f43078756a753211c0eb86131b5e20040d8866f009a04cc35694bf280d4e3654688471556210c55d8633155e075c6fc862f0e664e349ccc3670c2622129c6c7330d42211c42280492afa40343078589081212e43518b79031a47aa9c4c84715561a84a61884315762af42dc884726262aac4229389197936b64218daca7132af4a238ab1107e2e2c55453639a161a82990c731096232d298fc15526c549de85b8e6724ee2872976c2e501660bf2971cbe9229254328c2c8db119e2a9c55e8e0b22924612965cabb109e29cc4218ab910962ac446d88cf154e2af48448f97156a2f465e88d0c9b672a9c9508abd02aa2abc4218abb22362ab44248845108e1a849fc8ab1155635c451c8db3065a295a95bcbf10e6e30541e4852aa54310ec94fccbd10864792493c92704014a6e54c8715153d49ee0d486a8a4e317ec8fc4141828202a2935c5a511462bda91dc5e11bfd1006170943a869b0d3420049b1869a26c284ec86321393f9e0aa8fe684571c041154ca18b723282514c0ad145147c64479320a0a3005c82851db85be4ea25efc30d17bd18a63f68628a3ab1c4476d511d8d6e48ea764c863223918860a686208f931c0498f41538e021f220a3c1551d9101f60a3807c8283050403e414d829a01f207ec0fd00f902fe05f807c8187030c03e40c1818201f2069c15300f9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c42b78fa725cd4b9699a92e5261144be111851325be4b2c74c9157202203dc8975309960e4cd42bf8e8f25c20cac74c9157015a2ccc3c08fa7104a2cac98280072196198466b81f11ace0c9a897cb07266a15fc74792e106563a648ab80ad0f024b947d38825225e4c1400381f121960c843308d66a5cb15bca71512fa66a2ccc3c08fa725c9144e99a832b25be4b2c3c0841b1cce0c84289808718a31fa48f24513a25244ec46194cf0d324fa2111d2cb25be0cac1118e670a262d04937912f0075144e96f92cb266a0cac74c804d04463e145838e672286455c75b878118a24c4460483210076035c10a94c5097e2b948ab85e525960cac99a923b0a26525c665d111219531465728b070bca399c8a1901116424a5c2c0882b088a215457b93c31e722f0c1958cca8447013496f92cb1f0a3a648ab9011015a29b4111885515ed088e5958ae518a2088ca4d52cba61229b49658ad0a6134aa49848ac7069e0d049105309a5521e1c56592cb869e0d0496552dfa61249c496f92a8a62753cc53f530994da293c96fc34706a64b2e3509156a4e329243c38a44a477493c22d8459035e47ae169806ca3cb32fc461512fa66a44bc33d927ca25f4cd459087e30f02106c9bb8eab1f4e2b948f287370e6644bc536915715ee17ac84751e58fc620942b08bf0a25f1e0499a87e31f4e2b9459087370e6629b48ab908f0bca2c1c88ac6751775423e19e913c9f4f1cd42bf88249d731f8c5184d139a26063c0094d13a87a063c0ab4bbb8be6295e26185d292c306a4a84493398224fa465f479385a23252367c8f90f26074436746d1a25e0c82161c9330da22aa44b0884b1562167c55c871b109e17ac2ce8a57157a47945dd858f26262abc16185ff1c9e44b25ddceb9151a167c55c8a57157a233c55b91e512661b44554896110962ac423f884f14e617ac2ce85a30b4e18bc05580b91472399c1af81b11f4e475c8f585811c9619742cf8a57157a479455c8fa7155a06c41af88cf156e1b4455489330bd61674689911501ae21bc5dd4eb98b3e2ae452b8abd23ca24cc368859d061a511a52bc9330da22aa44b0884b1562167c55c871b109e29cc2f5908f1d7125862cf8ab915764ac446b88c914ae25828e0c5ff2381295e2cf8a57157124ce2cf8ab91556213455d8933283131de3eb8be4926731dc5598aab10a22ac442a8a73109a2aec3688aa90b3e2ae495888d727122a9c6ff90890bca24cc8908aac9b671f7445f88bd0eee159c4a54c779556213455d923b157a36cc63b523b9556213455d859f11922ae28b8c7db1f96243c797516f8e6e405252bc8d711922a9c6d98abc8da31b448b88ab28da345bc44d86d10e7a1cd452b92cb156d45c63ca916f109a2aac4278a7310961b4437f859f15721b7c0038aaf0b1e45c455e91e5119e2adc3a7858914ae0d2491d8aad0bf644b42f78a392382538c7c88a8d22ea19e4ab28f06a47745bc4278a730b3e2ae43689171157a233c55b874f14ae0d244268aab0dfe4ce28b8c84d1556167c4258ab1109e29cc55c91711d7248ec556516f8da2167c55c8abb2562235c464873512c32a9c55e916f15651b462cf8ab912c22acc9388abd0da22aec95888d7154e45be8448933117e22f433d894a92671fa449946d1a2de2ab49388abd12c22acc2cf8ab91096213475c8ab115561b44950c703267149c68b78aad12c22acc2cf8ab923ca23244678abb156e213c425884d14e62ac455587030bc249c44c58a56a4e316246e4800b914e002a929cf3f1c1545be8b88abd0b3e47948b88abd0b3e2ae4938916ea30b06c4612516fa2de1b444b08ab322e22af42cf8ab915621c0c96f8abb109a2aac89688cf0bde2adc51c85891f22263c4528f44a2df17ec8b88abd0b3e2ae48c2832b22de393c4279252a30b2a342fd89611566167c55c9185238228e49508ab125be2aec4268aab0bde330296fc59f157245c4a0c52a1a2e22af42cf8ab924e3212c929c8c9157547061af8da8a30b501c8b8c5fb1f2719dc8b546d18b3e2ae419c86d1154d32b64a58cad118125864b08d0d897649c24b0c59f15722ab44b0830d1a1a3e4c55e86d11192233c55d8ab7109621342c48ab1155617848b8913d14ad45c62cf8ab9297e229c92946d1861a167c55c8333067e1b4453980ed14713e4e6868db39cda562a686caa70b3e2ae463b8abb11b6479455b8abd2a7a1c0263bc59f27f62ae24b0ca8d12c22aac4268d0d157525865468aad0b3e2ae42f08db31576213c4258ab128761d5c63b896122e2399c55a8d35278125866d98abb1096167c55c8aad0bc22a3463b8e6706be258420b93109d732a3497187009b6734345464d358b122de48a18c009a1b167c55c88c91f262af263bca8d0eae295c2cf8ab914720d4c89e8ab08eaf083c65a835d225d1d561b088848b3f1d542cf8847155631dc39c872d07662adc4658abd25824b7a3aac849108e2aac3aa8a391a6a2ab43ab8d0c9a6b31dc955884515621d5451c884715561d5c55488491a6a29ca3aac59f07662adc669875487670ecc5538843157636cc9c494d69b6731dc1d987331b650ece1d98c770e66211c55588491fa629cc442884522e20de41b08a39214e2a321d9c60f0c260eca707cc15233e2fc21d9ca391552211c555884914e602e43ab8d3307651d5e3ab88471555) (ReplayFast.packedGroup 6 0x3a3c44f88cd1fde211c4248cd322764c4c69d9270998f1b142d4492d913606d48ab92e70b3e39ec3998781104a211c4248589227609b4989912f219624b47cc9270925b226c0da91571cf6212498984011d5646b474788650e66334c7f78cc712594b9e73d889b036a455c39984011d5646b47478865080a212498992e724e2334c7f7892d925a1bd2973c89b036a455c4249313108e44ec2008eab06623baa967c849262546b673d889b036a455c3998781104e1e9470750999b56383e65f88bc836b3f4444d8e7b1c1e06d274dc1a91036161c99f41b5a35a020c74d889b1cf61e0480a8825044616240da912f0e364262965c67d271149f674f803aa35b1e0473d90e51d37226c73d86ff0e6e1cd4111912f1d36426644d88c9225a3a3c2ee85e50be232fc580929924e13a6e44d8e9b083a4b9a74dc89b25ce39ec3f38735225e226c39b82230dfe4a4c580880d8bca44b236bcab50f0e2ac2200c89b08023a3c9d48e9b101a133c42486d69c67218c7194e9b9136100474d4d43908e09b2200ce7b0f02226c84c841b1fde10046a15099982a39ea794c737041e1bda665c5f122591b5e73d88470e66226c1d98e3119a61e1c11186d6901b39ec897880d192f1f9484c480da25e325c73d880d096a332c8068f290091332e44d8e7b096a1cd437987e3261120368978ccb101a0d7c44d8f2922ae3f4646b8fee901b226c7949157101a0c8c192911f235a36da794c3671001332e8978c97009239ec3c0889b0b12332c794915712de183c423800d2016063495684989e5339ec2c487350f023ca2665ce7b0b12325c024889b0e6a1e0466591571e53209444d8e7b1c1f1f8c9734ccb8b12183c4238f28901b226c64b8e7b0e6a1e0440684b9096a332c7f78e0f0092235c8ab896f0c1e16244238b911e53402c711cc750d45383e07985712989332e40684b901ae383c580889b1cf61cd43c0911f21ca16240d481970d5220bc355927d05a6177474793c519952036707889b192e39ec39a878119d2388c0798189032a065c01b80490de61be43f1831d1e521cd48068589101a0184241845b218a20bc91d828d246a3f42794c89b1d373a3c4668fee9c4739ec8a18e9a9c1f39ec6b2c735097633a46b280ff2701359625d85fb0bad325e73d889b0f02325c1ae8fef06ca350e46b9156992f083c90d87351bb6303c0ca803b22860aaca8a90a509da20a25b0cb6925f126364138def1009158658c87871649127e423913a88031ccc82b87e317e23054412842d0ac22d821d9ce7b0f02100439983b321c9100673d889b021649c4423913b03ae432caa6863310924c4c05c90b10b521774a4184731fa61624024900a83e71bfc6e49226815f210417480ae82d71f8c707410b90da39ec309810b1d9e07ca085c10b02d61004563416b8216226c7478367108e075c865913b163239ec41f912f02d6268c580410b86ce184c73d8ecf0215100644d8373919a3a3a0f9d2a91136088c8ab81f3163239ec7558c9703f20de41b9931310621004747904f07e641f2200cac711363aac6638c3282d7211c3098e7b01ee3b3c0b541f39632226c430910d1d1d042e08586ff1c46319a085c89b16324aa4111810b03e207cc3098d650b3e39ec423913b16361e343c78a17131a274c7948849110a2b1c989910d0e960c9489780d701ee2c0420085df093d042e73d8b191b2e184c442910d0e9644bc88d810b1601325e44d91571632365c95482231d5607e464b8e8f0c2621a4424888510621bfc82783f31a86535264bcb1911363aac8ab8d97255239ec97b8c97107e319c82445cf85a647da0dac5cf1602226c3c08e7b21ca0ecc8ab8589225e179480a8223036a4aa2872d14321ca4b3a1d9c5cf1cf61e044248cd3108e4c4c938913b278244bc8ff918700c61624965882f0766113c6ee53c1a27639ec42493131602226c2678e3125960ecc1368d7121954b2e7b392a88b9f39ec44d878125be4b2c26184c1259e06a49e080f5032a173c93886ab0d4e161c9f391571092221442393131e820cac17a80b90cb6367c7f0950507654f9e73d87812596130c96792df11364e2497353c1913639ec9c48e8f13fa4ea64649156a713107c93e52cb91361e0473d92df1cca455c96585daa703450cac280fca5bf19d433c92cea59739ec3c092cb032e19d496752cb9cf61e0496587e521c94b2e73d878125964b3e8a1800d059a209a965ce7b1136065493e92e699670d8c6594e998bae174c07a93e698a3130426192ce8d2f450c4144223a5be088c9548e9922ae0cf475592cb0656399c99a9381083606c48eb8c510d2d4e061118e992613455c973c8c91d1d4b963088ffa96032c043c38afc9d333a6411192a925964b7c99a878126260cbc1a48eab22ae4b943998e67228620948d786f30abe00ea972c22325be4b2c99a92a926260d248ab832f1d56211c89d883f225e01347c281d7219635dc319929715fa2c642ef84a7137a3ca474752978f0e11fc5c48b00a2772bc43c38aeca25f2b7c3c38ada84474b2c96f93351d6e2c84536822315124dcc1a49157107e2b94423871f17862bda111ca6d04463aac19e884922ad088e99a832b25be4b2c11194d101e644ec0d891d6a23f105c20c803a8a274a5c6c642238a26088c99a92df25963a648ab90110f0244bc9728d61223e)) (q (ReplayFast.packedGroup 6 0x204616f8e6a8e2f500c581434d815e10a4213803b197e22f43f48425208218541f9860f0c2617f41a68b0314962a7c6c4884926450d3630786150bfa02bc20a8429084e00ec65f88bd0fd2410446c8e88815f22bc2fe86091e5a183c30985dd205202bc1a68615117e241446093a50cba32fc33d82b31942192e992920e869b02bc8149583115e17f43048f2d0c1e184c2ee81550b3e0d34408889b10921f4438b8ff90c9621142b04717a632219c7cc889b2b060ed438b8adf15aa28f43c28633017249aa38bc8670e2e129c6a689971fa13e6656c87171f313f466a68af08e2f1c5c38590ba99cf339c5774f99961a4b445874f1da04e28d419d8a709d5746bc8f24e7b8c66445a4f6cadf1492402454e434d869a27b43e88b2693db183c570860915e602bc460865d13910d36814860f0c12210c60a834d16662c9456f8af1132f21144d88b1a869b0d3460a86090c2602bc0aa8b0d132e27722b0c5611145265e421835b96562bbc6b88a46869b02bc2fe86092052560c4cb834d06b526c60858dbe869b08842cf86090c26212442286a11b5a26c475d834c86b7210c057860f0c26012c304815506b627b43a695152a1927b64218a6d14ba28cc8d5936286b70d6c1b28a5314da298452e8d711465265e35b8867115e3cb4aa58840815f40a42fe86090c1e2b5c57487d115fe204442280ae92d707e46dd49059b565432408c9150fa348dca8646c58bfa1824574815515f6183c56b85dd0c66211488b8c78815f02bca3e461593da241465f43bf893a314a0ecd573118106d601f87d08217226c3629157102244bc0ec92710c2a06d40858e7b0e9607cc7f78ecf110a1a849548367077e0cb47554373a47a20120ecc1f31fde226c1b98107102244bc73d889b0d8a455c3a581f3036a1e042c4860f223620bc4428cfd250904be345904b20ee00ea078c4b3096e011c2ee80f1025e04c406081a703b225ac4cb4b01808e3c742c48611169a142423580c1298a04ba50fc4b328c526f633a904a923b19e48934811913602bc8ab86c583e63f4224fc6e705461b8a057c84711362044865913b0c6615844de8eab10d2560c48e858f093e49c46978a17036a365c4e98b1b0f1e02ba24fd2cf036a042c44d89bd1d5607cc7f7849f0d8a3ff224fc561036a042c382849f160218146cb8e7b0d96073c76792a8937b287c4de4bd980d2161c2a58fe8943f127c2fe8b00937b127c58084cf1cf626f47678ee506ce03dc5ab804d026215ac0c69444937b2124989889b1022432c93888471f3244ea24fc89b093e432c408c1b51ad5127e44d849f1d56158425381b51b2e204480192a89023165444d849f1d5615842538e7b2ada3744938449f8d42127c3c38a1f13b62f641b28e7b0e9a15842538867099e07cc7f7891d2ada49c40258810893f2f641b2849f0ac2129c2dc81f31fde06d444d810b24e20d0c4238f4103ae35dc05c90cb1fc226f42cf8d4b1d1d2f662b084cf036a39ec403889b2552319c9a3803103ee4a5c938803f27022c6c50b92ff1d1e05545ec90caa70307cc7f7891d0f0e073c50f8fdaa52f06d42dc810b108e06d444d913b03ae35dc94b863321954d1e0da84cf18ce158425388671b2e1b9a24fc5df093d4c2665f902ea5ef030c097468b8d121a2a973c2d50dad32568fb8ea08daf162464a4561836a1582200cfb123ed07ce0da8e7b113610048ab88c91d1e07cc111922725ce0b4c1668cbf0dae44bc97b927125f23aa489d52f9a3ee3e9297bc6d7225e226c2009157036a07cc913822319951b5e44d840122ae23247478e7b25ce0b3465f82d3036a07cc91386d726261624a71927125ee1a8c8fb92f8a5ef181c97c52e7913610048ab81b503e6489c36b931311923a3c73d878118424b9c65f800d03524bdc355882f0eb2302c303927125f339a489d52f7913610048ab87811cf606d44648e8f03e64b9c610800d083e489c1118589225e203461d8b00a5cf4fa43f585890eb2209a0f9c89b0802455c4648e8f02aa432c73d878103e610749f48c5f0b12197433b8699225e2c048bd8c250bca165475589a924e107ce3c08e7b113610048ab88c91d1e0b5461081b5001a06a420f8d2108be49c419581f30b1244bc2f88b61225907ce44d8e7b05aa10048ab878111923a3c610800d0352107c22f832b197e06d40f986ab235b177489646d7913610048ab88c91d1e39ec3c086d725520b548d6841d083e308400651ad85aa0424a9881a90b0e4fa4a5a800c8daf226c200915711923a3c73d86d725863aaa36bc89b0802455c0da8221244e23247478d971cf61e048d692e705ce1b5c20a8c3b16320c341109347209216243e093e923c94b9e0da8b1903f20884913889b044602b46cb92e716020c5437385bd22594b9e0fc904f07e641243e09292a35b226c200915711923a3c8d681b50f0e2c940fc8221244e226c11180ad1b2e0c546da9049189e44b41f987c10b7a4a4c58051ad836a1e1c592889b0802455c110822311923a3c17386d7082a30ec5808855254244ea496c5e91981227682488b51b691006423889d036a39ec44d913b03ae432c200883f021644bc23f883f06f2163cab6804d1a3e17e2200d271259e0ecc89d889b113e39ec1788d3b1d560d84031912f1c6225c495441b59cf6226c2008eab036a455c399892d0fc6) (ReplayFast.packedGroup 6 0x200e07789c08e8b210c3a28b2f0ea32ccc46589b08e8b1d4439693350e761d144018b211d6e29b457291b31e01200e00c87510e5a1cec37f8803132e1f1453490d91739265e3a8872d0e7629bc4018b3b1f2e212479b4993988e2cb23a8c7511d3a264c00c8c468ea33a7400c8b3a8e8b1ce43a28751266a265c58e8a69164e33645ce49978e723a744cb89b180322cd24cbc7391d3a1f0c4c9c0191659258e5958b390f862cca48ad4fb16552416436820291eb03242db48eb8fb61de2435c6c110da3a9c3818565165920e641c84ef0c4e18ac2b3803a907305445cd471781ee2474773906f0d8b19d401d468788360d7c0d894f508b60a348ee46858e4e0d4c896464ba75e226c31dc0192685182625385e71d5d135e2538abe860f203456142498bde44b20e3ccbf03b106064b195128033211400c40418cee174c124920c803321240c081c7008200643f187f90fee1f4465f855b007500660e388470d4244341838cbf0fea1fac6cb9583115e446c796818110820b8416f859f09ae264c00c8a92860f22bc88d88471e5a443448a8181038e1f0402088c105720c1c2ad803b0fe6560c6cb810b22b62364aaf902f184652022adc08520690c1e0e382b90fd223ac01d95831b2e10b42149480830306040e3855b197e1fd43fc958305661fac45d8155108e210c3508915266a1824451830722da18cc46c8b108303071c2ad8cbf0fea1fe46cb95830fd6446c0c08041115e37b442386a11b5a4434796884128ea0b7c54e4609874e0ed41ce859e8ab7071c2ad80411bda055442388431182422464082b9007615f476586a3182206bc024865b0a9614022add11b038e010445788c10572211c4248f2d0ab61854820842508522454ac1803b0afa1fa493a80ef11b22b24abf8a8e8ab7071c46082b907e60104304863b0fc61fdc01d818b085a1a9c3178843266a1a842cf82e1223621242ad93f90c95156e3508843109221b48688b071666156c71289d48c97560c451463b8c12560c42388431092071c46082b90082055448a810b27f2228c317916d0d4e1a8c46c818b0afa162434346098d42167c457911b108e3cb4424815525c64b0496989151ce64fe43618e25029e0b84457911b1e5a060442082fb1cde02e47ff45f785724f3a1adc6770fd61fa440b803b0d560a6e0c58c3a838f2124213818102aa22bc0e3829b09ea211c42186a12236245488688bf117a3cb47398cbf083a18242fb86af161a2bfc1ad8e250d8517de0aa8e73115e17da304c1551ce622bc79681811a5a2b745778ff917162bfa2fbcf2d10810a6e213829b22e9109e45f88bd084e32fa14dc4d70536167a0e3c6150b3e071c14dc2e10d41071e0e3829a89eb42b48638efb00750a6e960818102aa211c88d88bf117a32fc82b8a9515262a5c54e89e91cd5071e0e392c103020554423911b117e22f48cf873b14ba299c52f8a6110d639aa0e3d2c1030222fc14d86a1223622f46ba81c687670cbc350429b84420c342dc829b28f63c74197883914e90a6e35088bf108622f48cf86ff0e660a6a0e3c1c716050a6e0c092c10c2a167c99a8d95185e3ada0c0c4f5117e13d48148b1b03020554585829b10da36b488d8f41244a23043e88a9915fa18cc1d9865d197e2c648e782ad163a40dc38688a3148a298c1d395208ac306a401d44f58302212453f804107e6105420e841b083e45d465f8a99007613d4765856d0362174c5228e1715f913d60c0834d883a383a0c0c181069a10ac65f88bd03020d34215842d00762b1c3f48b1d1086506a1a6c181118232fc2ac834c89af10946a59453117e30ec1b3867d197e19ec159864a83030d340c0890521321fa4a044181869a210c5908a9910920554585829b14fe010488d8f4103020f2457e886b1ae2291476786c30e6630542958bf0869b21b4a2b92248537560c44c90410f2906060aa8b0b2a9a16542fb8afc815f11fc52d4041909201040578181085610b465f8c45007506061a680af0c1e18242fe85dd108a210c35084d709ea0a6c19881808ab7385c52744f58bfa1b1458344d7915e3cb40aa886d15262a4454b8a9926fe434214dc8af0bfa1824796860f0c2617740aa8a43147e291409f85a30c66210c5274181a2ea2ea2020c34d0b3e22bc2fe86091e5a184c0208ae914822bfc831818125a62a544248a7b06623bac5838e79109631e20c0c5fd0c1202bc1a6859f00822ba43098a4108362b0c4248a7b2a7e13d2020c843015e0104215842d007632fc971841b069a17f4304860f2b06167c4228ba702aa3a2497583af03023fe42b04181830223645704181830240b44d8863a83032c6c4718b1c808321142fe88af0c123cb4307861300822b6c58c8a9920122912020c5fd015e0fcc304860f0c26177426b87171086201c4578f2d02aa328432e88eb13da010451e8a911b121a82020d2d30536328435784a70e0a171424f91bd0ab639dc0c0890709ba23d40208a931cf62a8a020c4a70d0a37440204717908622bc796815515ba2bbc7fc8d0489af02bc1f9861309ae291c54d8d8913b9135e1a6859f02aa17742fe86090c26183c4578f2d25a61c5c8b284d705ce328432e86af132e41fc56c499799ee40b226bc6af15262a4423f84a709ae40b44058c92869b0d3405784250c2a22bc2fe86091e5a183c309884317c5))) (q (q (ReplayFast.packedGroup 6 0x5a45cb91708e5b01cc038806f00a6013c02886ff0e5a549c85d8a271f7e213c7c489f69f7f0144029806f00e201cc027872d2a4e42ec5138a2b1f7e1cd446a8a229f7f42fc4fb885514160144029806f00e201cc027872d2a4e42ec51386ff140e17ac7df50bf80a2014c037807100e6013c39695272176289c37f8f8986923e2285dc6ff0d421ccc39c8843108e288c5038a2b14161e44ac34441811e02341fa8440a16f1f04407507f945e41de4648a2aa0c73b9c51750558dfa4a3c192472d8e56288c3968a2720a3212c825c8d5145540d64288a0aa053022c04884dea01b2d0498292569fff06a434f95409ff30daca8f4fef8ce619bc01d4fe184e210441ce4fd184d60e8a6dbc52509e64db49e2423d859e01b2091c23d0246211c8ff88430c1e4d0c6db81229f7b17ec8b346858be21a127ccd2e70b363e563038ffa9e6f182c2ff94329e3b04a4096861100993c060d8951f1df716046f7882d1bee531a777c2f1069221e41998a8f230a50aa767c2d529e900364a7800c976f19dc5db8ece9dcf1fb41a6400d869a42243f9800c9d9f4514763d08900753abe0ba85630d513a3e87b91e49d13533c65f4953a24217cc40989529cef39dc4f14e8798be1fa487e81a900192d7e4f1899d16bd39ee58988d7158939de46b89be9443209441386f50de616042c487a514420862738c8c3129630842c082d3089a47dc354434d869a22fa70bd2cd166137ee96590e49ba31d0c80a4db78e9a37ea295cbb50a5536b651f8dad068e29726d6c3b505c20bec5e382f1185e3bbc9bc4d93919635d600c8a2e9a9742243b8894f1c1d14ee1a48333069627cc4fd927713dd14e629d85391145349e16681b12a3e117c2cd8bfc985301ac033865a8197032c0918b41165a2cfc9a991f715f230a46db81b107962af41738d270d5e4982693ca6f03f2048c59f8711062a1b9c89680d70b7a17745848d27025930a68fb8af901962cb46148b0919ee349e0b980c100da152c2a08d2729622b9a693c123167e440c5374c2982462cfc53787112671032e5378123167e0d24545834f15a6032c9278541185218bc1e583a723e62d0442991ed1d1e228a065ca6f02462cfc19e8aa506922a2c1a98a51069e2b4c317885515f239c469380cb0bd6178457392511611349e53781231a4e2cfa614c123167e29bc2cd854f00da05cc6148d2786560d2467b8a8a9853153c036816f02462d045968b3f14de1c446db82030caa2be46148821059a44b42ee85e10d5643d45844cf78616214c0f44c298b36048c59f8b41165a29bc3888c291b6e11741f98af919ee343e1248a5099ef29bc596951f06d60d7c5458aa5188f0b7c6da4c2982462cfc537832b069e11845694be39bf2075a5ecc36321fd2eae7c186dc975317bc5284b9da63e2b9a5cdd10315cd035606a8015298a0c8a5c5c8451096080a4fac12314de0d2459f49ed954a0cf453749e982a22e5a4eac0f70652085c4ea803a93bb4c449ef832293ab17fc48e49c1a23e42fa3f0c29102e201b2132c7e10ef2099495f473f95861cfc61449b59f7a291454c903715f926c68f9826d1119265e30789b49313410c5798b111ae22c0a41dd001149d1c962c1848f0a11050607d8140847b211c4248a8b15ce211441d4123908e29bc3928b3b1312265c35088451646073c3998885024621244218b41047a0d9c6698aa51ffa2b4a4cbc84915162cb40918a6f108a2c8c2858d189313048c3098849108a08f2392d0550e4a3b1a3e2cad31d762a2a392ca6f10922a2c0e7879102462b9c39288471a4e2be2256c1a9267d048e35082f102461d2c42184ad1681048e3078123136a334c3aa87c5151522f639c860f0242162441f88450b62012469a84b50a124f9484947c594a22a945378847108a2be46b78b2289fb334c1bc81b108be116c95a828d00da05d40b886ad0bf213f4026473f8cc22b12361c39d0846108401d41258c1e1424283846b0e7d048e09080192a9d04863a5858902460484035854d2a05048609188470f8a183c3a588850b12048420486a3024a069c0d68eb3201a00ec235896f0f6e1262090c123108e183c3a588850f8a0d9c68785891086006442293e520a211ac0eb900d23e6367c09081250bae1aac36180871d964a22091c8470f8a183c3a588850b12210c899900b024a1ab4355856b108a22f40918b79251200ec3ed86730cb6019c807950282471d2c2c4860f110a1f1480581250d5a22f442291330d5615ac0908123108e0d9c68788430032075c8f991e31b3e196c03381692a0607bc80786c3096619e4054803b12ce4c344c494308d874cac6bb868d1bba1b0a45ec06b0a9e540a3e2c5890e96183c024900d0a1211ac5ec873f908a211c24c40df88e63a1a06dc0df01b62d7a11ac23500321cfc3e292db046a006459a8847109222f48ff88451b2522f64228baa8f8b08d400c8ec68ea3329c88c4745917e467c45e473f846a1f0459d884316721cfc85b864a8e7f08d459d88490f82210c59c8a8520862a7c198864b208628c42cf88471dd62bca265c0e121bd08d63a88f950ea203bc74e88af0e8a211c26588491e6e4424459823506c221144428df90c1e27d211ac8af113603bc39f908104da52442fe82348e7f22bc88490430c66342c39f92ab0bfa2114442837710051d463e288430ea1) (ReplayFast.packedGroup 6 0x283c2f988c9145e235c50186771902174a1adc5811bee1a8a048c08f140e0144029806f00e201cc027811713e63b1c3a195270a76282c04889910dfe138c7a58a2b11ae23245018a2f05aa20345078677176e17cc1ad8e712526403c4a9881d21d2112c6088f329e97023c503805100a601bc0388073009e045c4f98ec70e863c9ea938f058a762134505453b8bd614ea763c091011e21b451190510ea5024608b89f30e6e288c4678a2f1e0a024273ac581007526163288fba8683069c356408f822e27cc0478a1b170628bc7938091130a288a048c8db140639b4763408f811e01cc038806f00a6013c0488051170628bc6ba8a2311b641443848a032a4e0d343e08e75129e0d0273aca2f069a1f04844808f00e601c40378053009e0244028803b0fe60d061a088fa9aeb2e0c517808b13f6138c08b89f3038e27fc2208c7f8e9e16246d28cbf0ff64b9c16a87e9007606a44b0859b0d51071e84c8dab0fd2071a5aac2d516a92f6602383750362498c8118197032a4be41678d209707045c4f988d11192233c5018a2b1446002e00592e691d71ec44bb4441940623ac4fb83a908812d561ba912a935b01f4036485f86ea3eba09cc32117b20ca2045c08b1406234446d8a2f2a4a288a046c84d1455022e04684e3225a01bc038805100e6013c029811713e635d409c808b264226443a4835d135a39d45118a2b05aa31649738c7f2635022e046808b141e35d408b89f306ba281c0258b831436083c5aa885f093a288c4d69028827302340458a0f1aea045c4f98139140e2e0c50d8b550e62127425890291d9e26b45114b838e1e129c814413983620d74308874924c6011c72a813901e61c94036817102e6464401d857d1d663382046c08b141e35d42f090348117045c4f9835d1f0628ac63f8b83022e27cc271808b011a0c8c9088f4a9707045c4f9835d1f0628ac5c18c7f883631fa7c1c84b1ae939d66ba811713e626b43878a23140e1eac9734d75822e27cc1ae8f891f0639d45118b83141e17a44f781b11ae92e0e08b89f324220c8c1908cb113de03fc1058b830bde430c5054e758bba045c4f9835d1d9e27bc2f785f10bd2282c5038a0f0e9e162450f8e749f073e2408b89f30836447c51788cf144616044648a2b1f0619d42b78a0f0ff617945034f838bba30443518f8313dd3e26028805300de01c4039804f2a4e138c08b89f3225a33044d6871b1436288c503820f196a486c88f453b89c600d20c0c3570301138e195811713e614ec4fd8333067e0ce44fb89ef140606c427182d5230a3fe492783df14562dac63fc8c9145d2dae2c394cf083e32fc01d86a90a9e52d2271ca2311aa138a29dc32b0a7627bc1a5835113ee280c5b58a23022e27cc7c48a2f08363efc63f94d29f7f0f7c8254f89919e288a5b5d2c316d53c7e3a18c5896d72dac51749ad822e27cc38a8709142e4c8450d453b865626b44fb8345140606c408b89f31aea288c16a91852a3e14ec88f8a2f0b02232451589770f6247347e086a8935b23ac50181b1135a288c6bac8cf229e28ba4d6c8eb1406045c4f98bff25860f7c83f41179aea289c4d6834913ee045c5b5c84f20ed26b608b8d75144e41dc7df8d751e3e289a08bc9ad14563e245118a2f00de01c40288073009e014c08b89911aea289c3888221109e54944258ebd16d526b66ba8a2711ae280c7c48a23145e01bc038805100e6013c029811713221c44047808b258627ec19e89ac9f1335d4513904b109e01bc038805100e6013c0298117132235d45138711044227dc1a4905116d535d66ba8f891b26288a634c0b918d13e26037807100a201cc0278053022e264411088d3140621143508849108e549c50587071f12281c41f89ef068e2daa7c4c06f00e20144039804f00a6045c7e389909f0717bc3298a0a86831e0c40741e79f06079a0ddc84b1455045e028807300a601c4027806f037623ec1a089f7022e289c7c48a2b0502285c4288a0b00a201cc0298071009e01bc0dd88fb0502285c1a488d51446418c8818a06a0c71cac2c488c911ae28bc50187e325962de46004f89868227dc08b8a2706923c7e028807300a601c4027806f1096549c0e7871d1e3d045e08b8d75908628aa08bc34113ee234c50182211b26288c399811706560d1c442861313dd045e6c98a230e66022c0468cd3117a211c4f78a07141602e42f6811691a723346ba434191a60d02475c8d709c5234e27188c911aa235c5178a2314061cb63f1834c89c7213c515422d8ca212342db41bb91a606ec515822d1406235c1a0c849144d08b64248a271192418a0ddc8d3145606ec51188cb20c6192a114c4bf007507ae7268d12837706ec4fb872d00e601c40378053009e014411481eb2a4d08a63ed879b0dba214477c8b5909c620920f5c1eb03e2073c047808b045208b41a08349068e1c7c5018a2713de20fc50341eb8e5a3f2a0ddc22100e601c40378053009e01444ec8f892a4e07ac0f781bb052642dc4758a22a16f234c515872d011e02443c88719216e1bd27c4c22113b23e2451190bf8f3623aa7c4c8d3145623544228a2691a73e2451190bf1406236c4698d75144d42fe7c48a231086289c4679062a177210c5134fbf909e27da7c4c72d04422e5e3ed879d0ef21ddc4138825121e0a9c2ae853d05ae00ec4bb806d115a)) (q (ReplayFast.packedGroup 6 0x279c4df800b255e270a262c8c9080d09861a9833d04c1110642989d2880f213c4f3426584ca277a13ac0ad006200cc13a438d90a626ca132c0ad04c90a1e4e289da84c326ac6c689b6848b00bc0198867048a273c2ca828713c6098438189d310ce084c15ac5b90569098612289cf0b2a219c017803304c2278c143c5c90cc20064091426190ce16e41c68867006200cc6278260848b09144f188670b720a1c1c6c9c7056b178486e4287848a278c4338031006621444e982758e06313a132c03100661c24a32426190a2274a122c6df1ad508662dc85df21b9084e42889c684231cd45bc42059526178454a41b79ce6226458a4093a6de2b5c2f58ae8811f09cc135814d0286146c0364071810602143619492800f1e74421884f150e4c9c03881b7011e22b432b879d1086213c543932700e206dc04780070eee1dc43be88ad131e0b4c1438fff08c211749738c0b08320e0a003c07110862ca43ce884f150e4c9c0db808f1b664d4c45686af109a2bd40038ef723c647bc2c7809300da05a44208d9105be3b5455c40938f3a210c4278a87264e01c40db808f115a0b4c7ff8589105611743b883f30332366c20c8c0b2651001e3ce8843109e2a1c9938071036e023c456884d12ea193c82e8265000e186c169803b18c627a4274809280e31e7410288ad0c861e743ed8777040a22b42a0884300e245bc535877915c64c9c4278a87109a2bd48f186fd12e206fc1578a4d0432399c7a685210aba53147d892551e5d081603887db0f3a1ddc8b7804d108629ac3bc8ae3264e213c543884d15ea0f444bb83e107c63cbc28d85170a7a20ac37e82cd089e114c4b884c504ea00ec5268c6f01ea04a20dbc84315c61e740db88ad0c86210c3ce8ae3036e22b44278a87109a2bd477b858f0409001e42180071e8a25d2102c62f15c62ca43828af508fe1abc2d193d70d96073c32b8659276629aa0dbc843109a2bd423f8b29109e2a1c0f281b705aa346453541e58b0e25da0dbc04f10860f4455c897704223bdc44c884d15ea1e744278a8705c214bc1d38b290e0a11fc357875d133a278c0f2882b167e4d4c3e08c770dc61b9436584a1036e07447668261080e0e32047c9770f3a210c2c2884b163e01c4594808f14d61d3c6e440718fb601c2047c84303ca023c59f41e58f3a36ca047c1cf011e210c42683d115720b841d381e5160a0be41028b848423193427b420592ee161442183d115720b841d3884d15ea1e747b182ff149a02ac30195491de107964218ab911261b7c1708af50b72505205bc74f2029023e4218c8d0d5e1ac45948b3100e31cd43ce9015172d01be03891ff00dd022e8f18e1c80df01c442488451c6201bc0458071108e1a84421884502461cec669808f1a861d1c08b80b6811f01c439d8cd3009601bc6fc808b06ee211c42486a1108621140919333011e51b408bc8cb1311023e7f7808e816f2c1c79c883a8123427c583408f848a0824a52808f0fde00ec0d4876f059e11849098254811f1bcc9c993d11c39022e422884900e21cec1098e310116130c999803b035219e42fe920c811b094c12a82092425022e39d86f30fde0842038c73b00e201bc4218ef9268501c6421806f108e37e442486a102461cec038814f0116375c9a18fcb03e202346a1953b011e345c51d8ac3158245b4685408f952a28dc5498d71152d02366eb859f1e5636848468e6f208e448a045c4c10986022c037954e81174ccc01d873b1f960824039c0fb13f901c6037956d2a9d01be39d87ed0e89014e4248a7c80a31a2c94c40458c723b0200ec04f003a3dac022404f809e289c08b89f31092014451588d31b26280c5118845016d014685d804f80a2014c037807100e6013c048952701161c54511871b1aea281a045c08f03ca288c46788db145e280c04584151955022e22082b5140e079451188db1406235451588cf145e023c08b89f313fe022c04689ef06ea06c4271845b040a15f461e44e39f2219649d9408d811a282c27182488117079451188cf1426226404589fb05ce11040468a0b0b1e2354515805100a601bc0388073009e0244a9380690cae22b44b48d5911f511060468a0b056a281c0f28a2311b6280c46a8a2b011627ec1d3897707be160c32b89f71f2234ec4f7408d83ca023215ac1e514462354515805100a601bc0388073009e024479341e580a2014c037807100e6013c048952703ca280c46b8a2b1aea11020f2c1e5145e023c29d82b5275514ee08b89f303ca28bc63f8a0700a2014c037807100e6013c60a9185187626447e4953683cb07944ff808f03e2022c4fd84e3015a411a0f2c05100a601bc0388073009e0244a9381e5145e23245c18a2b08833c1450341e5811e022c75c84151bea230445f83a50ade064c89441bb88ba20b40d48e74812302448288a22812340d4507811713e6024416a8743011e28bc0dd8a1b041a1f8c9658e75105906ee08b89f3012228bc63f8a070bd6138c81f40919406235c0dd408f92a6282c7388a2f011e281c29d8a1720a2288c048808b13f6138c0e389ff0882045c4f982d51096079451589f71dd627bc0d88375230a5484a678efb25b139c60478a0712a6282c29d8a17141f23240dd495390a2254a046ca2311aa02324a9c08f140e0144029806f00e201cc02795270e36138c4268a2b101a) (ReplayFast.packedGroup 6 0x7a651681e889bf0b14230440780da031c67b40cb909e032a118c15506d60f2c5b384150462393422c81a505a6055c00980c119ed0a9e1538e4284630f2c41b40cb86d603b411880cb10aa214c26f810523962354182cc9916050416436912d0e4629a489e8b1c8197213c436820306d6144c427855d0b06148420384f71f2215042a7861103624ab4355806b0196209427f8ecb17221a3409681050fb63a5400b91ec820b0c14920952d096a1bc40e080c0819714841b58513109e15742c18f910ca206c430886ab0c5e01ac271823101da1cd42c280ab025a035c0cb8105019605f4161452186d613dc427855d0b0606c430886ab1f22153c328862f01da0f2c22d8413007615bc41287410a4202ac2c2c58522262bdc4648af88b0b2c244648b068abb184492788550a2606c4076836b120a16247fd84070cb6214c06385208a2721b428994e320b11486185812d19f64ae41d1451386d621b43378673007613dc427943689ef18440d885891a4e3fea118c231067a138e4278aa306d6138a26fc1b109bd138e0d888c911aa2a9454f84df9d12538a220c461051e358a203c61103623fec6088d2708b60c5465f93a303321a321b8c1b106d61a9c2718f910cea160c01d924f25e50c5e33b86a6862b16246088d27056b19d433c803a846303b443b421383624b92019c5890ff6450c0d48f99005f3c2c355402d805e278c01689e711aa277c01689e7006626fc01789e30426275c464872d13d5086633b8bbb00a3317c01d402d909a00b2019c43b005a00bc4268316805b00bc4f1805113d614844e3802f13c608c44d7805113d6233c46489df13ce002c4e1884b13a600bc4f185eb005a00cc10c4275897617ec2834231846200bc4f1871d13a601444f5884b1192279a132ce6704c3450c939423180a227ac4e3802f13c608c44e585e1225a23241a489e7109e26ca118c02f13c6084c4eb8231067a0d4c1a4834f136e26ac4d989bf01ee144c6b080870986085485142318426275c02889eb138e00bc4f188cf220644b44ef89c30bba17bc46884bb0e6a26ac4df81b10b12396ca71924328923feca008c7480a3271c01789e300a226bc13089b7067a08c413a89cb04260ad44eb426184ea272c10989d704c20ad44e1426184ea272c02889af04ca26cc1308315138d098601789e304c20d3c20d89be862b00bc88189e284cb01444d78275139600bc4f180ad0426275c1a48bdf188108c688189c280a309d44e589c7005e278c10989d7005a00cc33b8f75138617ac02886ff0e623cd44e94051938e09d44e582651366084c4eb86771eea270c01789e300a226ac1a5823080a317fc4f28050846300bc4f185eb0461099613a89cb0426275c13282b58cee3dd2143c73d0976180c74c4265938e0a1c0aa89cf0b1e00bc4f189c30bd609942d1428782aa273c319840684eb271c01789e3015a0ad2132c47f0881086638d8f3480634b0c343402f8426275c10c89c30e7200c44e5802d005e09944df91ff132e183c4238cd3135e26cc3aa89c71356409c05c85e30225099600c884313d623344f34219908e00c44e589c7003227ac4318218846300b40178faa8063212413289bf046226bc10989d72556270c42289d30e3e00c2118c265046226ac10989d72556270c016802f109237e44d98847029e43044e342658426275c132873b06ee38ba132c9af0426275c95589c3108a274c38f8231135621244d983471f1508c610989d72556270c42289d30b96181442489b7136609144d7832f0461091639d8c6484631c7c7c54031936600c401692b284271b7c109823110c244344f54231842609144e5823104ca274c3828707138626bca428e250c0237b46f883710d42053c6204265908a084a118c21329da1abc7d4421393c602b412289cb042627ac13a82871356137c13289db0d6e13dc2ae8585135e0dd44db8245139600c40178c41062a26cc173823113751616056871129d915761af841b1db913de12289cb09ee26bc19e8349136e336c4d944f7848a272c13289db0d6e02b471b89b7066626cc076885316d253b226fc9bf050e26ac4f18275048a272c10989eb006200bc8a881c7136e26ec1fa85ac850f09144e589e3042627ac61d89e3042627ac13a824513960fcc14389b7085a10ac3458ba700750c5e73b89e6850f278c10989eb04ea0a1c0568031005e0c5a262d1cf0d150e36344949484cb1f741324287867e0d444db92c3137d09d610989eb048a272c4ef88db137e30ec3848245139600cc20d894b136e451490589da84cb45144a588be84630f2c81793370d15084e13284c5136e084c4d5833f04ea26bc388823084eb0cfc13a89d3006200cc118870f13860a1c457879b10964b9c6dc4231815a00c401780330dce20f418a4213898a26dc0568031005e084c11887110e0626bc4e9838d062e0fcc1fd9185137d0e364db8333071908c60568031005a00cc4e28c4f0dd2276c4e987c10f3620ac41282bd0e8626bc19e8230842715cc2c489c30e1e02b4018802d0066137c62785eb0426274a262c4f7048a272c262853b8cea44d227bc245139613142ff891d09ee00ea290c8d1137d13de46788d113be26fc88f82cd29e9138e33c9434898b13144d789ab06a61c4489689ab0bde271c464884d13cd13164d584c51366233c46488d113be)))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c53693730e3e1a244228b21108e09145f18a6d109209b42cf8a8928ee283c1228361108e075c422887d09fa19b448e8bb30ba6447c5b9832089fb211c0eb8a0f0e6609141b0884517c60134424826d29fa06c46d78e6709fa04c4320928f2726447a507c845108e09145f1884919a653f2378d1711df246243bf4245848a184c5074245941e289c378824514d91bc65138aa3108a211c5728b210e3e1a840e78a2f15a21bc431d87331f9607c419782df0032242c5a04a2f9546283c350832f06f208840268ae5108e2bdc4228bdd1641289e4238af70032075c029858f108a2c8459586af16822a8c43289b11a621a82507c845108e2bdc79c8a4f15ca17b45138a0f108e2bdc515c0b91455289e5078aa3149e211c57b8845164235bc5368a27145b01bc03d4a27908a2b944238af7149e02e400c85ed1e72289a515c019108e2bdc0eb8a2797aa014a509cb2b122a284a511cfbd03ad286e4348d2c942f0abc9ba4a138d5e4122507c84915112406480895291c3059c68940b3816602ec4704927928a2302002c005124d249620f8d20901735fc4058b948af32afc4688ae682c704ac0b180a8890b12e42bf8506840f011c1b1857900da44142428251040e531497b425184a20a2c1294579891a15e4284486d96262b144689525162d1fb63a78b0086db1cd43f182112511018e00c8053941e21140298f7314462c42029c36d0b3e283c5308845161621b477b8b1500a62b14424910714f9014e02987ed1622018c5138b0c80c70db42cf886d0fda3bdc58a83b5141e29844228b0b039e211c5758b110d5e288454b836100c62f0c56c47ed8fda3b0a441c4051b691fb6465812286db048c4928b1506da284c1d38a0f14c22114585884914fa073c4928b15079a1fb45888f730f223fb41958347065e290c54b922f081e4964a7a47ed94260f3c91a83a7109229f450d8a0f14c221145858a171106113c3f68b9f134e1ccc51082cd043648bc54b4a21839e0b7c19782f88fdb283c031804d15b229844228b0b0ee21fb44238a4312e22baa441c79f0b0e283c5308845161629f40e7882b105e1dc40d48d5108be0de444189851af5285e91a879f0826104422287710959284e4248a7d124a2c545078a61108a2c2c5158a2d152e285c509878119b22c34399884719a654ca509c925162a212453e8a2d142e286c5108fe1142528864928b15109229f45168a171456286c3b887db082606a4586845d057a28ba509ca0f109228ac4928b1514fa28b450b84ad057a28bc5868733108e284c5104a2f909229f45078a61145a2a5c1978a2b144621146a38b0a895b20ac2c08587095a00ea516c925162a048c1b681eb86c2312c20781eb060528ae49290809437014c4928845161e2c545078a611616286c5888a2321b1289e5078a61108a2c2c45e88470e662b645758cd32aa5288e5078a61108a2c2c38f870715b222f45864a1b908a2c2c5078f9714c1285e56288451616283c5308d7d152d284e50788450e664814a9a4a0f90da3bdc423801902462c5457588cb16221d34ab68849148629f405c8a1315f617f47e98885158a0d945074a138032048c58a8a1315b247fc1b64a13908e2bac00c8123162a211458588cb162255b45218849207a29f2507c097152d282e4328c32940f27648cc411581ae0452492c86d1ded18a66bc9101082a50942b3856b0c5107fe483892503fd280e19d8db493ff475c01d49cf8f6222b20fac1f5139d087e0428083098e005c10f49fb833246724fbc7c1106d27ce07e8fd693df33ec3bf48878412221a4a2c42b128927ae06b817c93d3256c8a191af0075155e0648176846b155c6c14081846a02024f3c9e700750f561ea84ee93cf108c5c049e596622a0c1998a9c8103020459849e390c2452c19249df81a618aa4edc78f0f1a23e24ebcebd14d6474455049d3883e4fe48a349cf91d2241a4e5c3790362548422048e191c223e206dca69119629b2027c04f16bd00b6016804f01b51b3e02786ce836b00b402781b48757013c1d549c7809e00b484e43bb809e00b41dd44a5805a013c25249c3805a013c810415f809e057a0e9c04f03a526fe02794689377013c81540e7809e039a4dbc02d009e4fba02cc04f00b11376027802d09b926ce016804f1d9926be016904c915700b402788aa8b3300b42cc4029805a013c0144065805a013c032495d809e00b44ae4027809e00b401349ab805a013c7ed4997809e401a4c8c02d1de90716027802d038925d6027802d1da10016016800491cb00b447248e9805a23a2470c02d11c1254e016804f16b9241e016804f120d01d6027802d00e923be016804f11dd23f602788fc91cf013c47348f9809e23e247dc04f1dc5234e0278ba2907f1dc44cd483d912246d241dd56d107e048241bc71316c51fb60d386130262221440b81970d551dbe8a98ee914c51c8e68086f196421a2657b8eb71e721b2a31ec82b17fa0b5a30dc6110c79153e2a78b288b5b0c946fe83208b0b1f748a48be923c915765648dbf1581153e55c8acf28a229aa290cfe51571144e3a784fe86e31cf474240cb86d6032c18a884f10da0dc427bc15504050c560d88603062a3fea1b8c86d0196213c0d8860310aa03b41b5837118520c541018d63179a160c92741b7836e2f42271c1a501ea04b2028d57500a1) (ReplayFast.packedGroup 6 0x48c00e806f1136232c08680db0b3a075c031858f22c618cc46681250b3a0dec51e8abf14b60d1c0e78d1d03ae0d9a1bdc47f06f63464519436785c20b7c1b3859e86f711fc2ce81d700c6163c695436790b254e2086c8031509036e06d806f003a0064091859d0fb61ccc7e586f3110a127448785dd0c2617f40778bb11e5e09b40318ec91f8903be16e93d081b701bc00c81231196226c077837906c204345428a4b163a2a7c6b780da821b03bc1b0806f003a16743ed87331f962e7c3798a17021a478c5d8410d8fb61ccc1b08fcb142e1de44c181af0f4209b49e2810d11023cf2077c06f0032048c466801d0b3a442455f8ac714b203bc1b3950e81df1ccc3ed86f3173e3f2c1be8613121e01b40d68a170ef22ec49b3846f278a3cf46f4406f80de006409188cd003a16740eb80630b1e18cc077837b06ee2afc56385ed1a0903be42480190246233400e889b01de38c43a68abf158e2b2444291770bfa38f2077c59d03ae018c319858f0032048c465801d01de292c5708d2f1639026e04d83128bdb28ec2f68abe8d1301ac798464b807619d493a463b8ef24654415460f82661a9c3558c2902e653322d8c1a701e604c224dc61319a606c41bc8131093616c49be819708be208c60845b186f206c44ff91408937184c0d88379026217e404285812282304435685670ad6126c0b9847118de531210ec03b0b0219d49e641c1836203dc166951f08be517c0b8821d056207041e2c01500ed0d9633a86d2860318ec04881cf034202e41a385a900360c0497690f1078a270a0d0c1cf0c76167451e813f0e3e348c2d48bc321d61e643cb86b501650496522948301723faa08bca7f14ee34bc51a410d8fb61bc200ec8450c1e0064091859d021a20ec3a5888500ca04841b2801d022e233439f4117945a075a00ec59d021a0194511801d00c501963a58589107647fc8c38125009219d433c80651e29043600c810d2212048a086c89b003204342cf812323fe1a8446580db1ece410a086c0190246167444d826d021a068408b86a0881347fc30787550e461ce442c41a184da183c41d8589109204940d086a30d5649d461494dd02de062c85741a18c1e20ec3a588850342212413680190d1a37740c68ce31b3e10220d0c589010a49d46fb8cfd1d6504963a585890766461c2d8856b1e3504362ce826d00c6183c325883b0b121d2c8d1801d1bda461c024867920160196092803b0a9a25ba00ec0190d12183c3a5888506561a8441d859d109218cc2c784cf0246048411088cd151e25e45638a3b05be02e469d83c5078e16a49fa80dd09020194473801d01b2246c0d0810c8d13183c3a58885290a0d84090464b91360064091864b23fe1a22325c60f253a006409191090d421674136889b0032048c400864b10b30d8420781eb06460c841e78d13261a24a410d48018d421674136889b0032048c391864baa5e232c325472386c2103c0f5832306420f341e78d13074a0abc6514689919a5042325c0ef14962c746b78a688c77008c00f85a88c0b36d452c41d99b5655d434581d88c03226c32545e3919a048a2e0ca3106c2514c9178c4b0ade453227eca3f148a1abcabb41cd9086014a048d56714b5014e00c81cd00a6024442484fd107622f49558df92a7513f60298091039a0ece8ff88bc81230734029874b108e2bdc4228b211076183c52788490d4202e40488fd30eaa2f12048c053039a1a84424860f0e96221441d8a4f0b12211c57b801910b226c45a08ad102420d945518df31a764e2c1d48abb198a035c1cd85d513fa197401d89671172455498240538032014c0e68601167221145909343255637b44248859165624545368f4f26e62a240488aa306c2392452783470456495c0f8849d0642399433a911e812307e41d9822a80a7073442388451642006402981d70e72183c9a188491bda334c3aa937327f9014e0e6863b23fe18ec00c8b4100a62c1c59c884715ee21145908a6d1e9e13f452785e301222cac48a8a1315460d846e689e28123211c0e6801915ee13f45278845160e4f0c2f18b410122218c2e0849d009218ec39c860f0eaa44c400b8f5889fb073431d8b0706f213f44008b39108a3d3c00c8b4110c62c845958915141113f60f881cd0c760de4423801914da2d040488b0710c626c44008b2b122a07e45518d67064109160a6839e839b212454482450e460d9c4228b21144e01349b981cd09fa181407b8edd16ae3b94192937d233913f634484fd108e2bdc572801916822c1c04888630bbe272476c8b2b093a4d220e6c84516422b94536871f048a1c8c4238af7003213f4029858f1e72268459c8a0f0b962c1c2ef8f810d9643ac0e686b50166169a507c7230032211c57284fd00a6184c122836715ee2d0459589a3141d289e122872306ce006427e805315ca211c57b8b411bf22cac4d18613141f36a4583472395ca211400c88491512211c57b84fd00a6163c79c8fdf149d1a26572884715ee1c8c58385df00322d0427e80910d1229b4029858f048a37e4a0247238d1229b400c824515ca21145908b4110922a2439185cb0c0a2d5c42c8b2b260a127438292568e470914422884715ee3ce45728a4f1bf217b45154689908a2c84110868910924dca344c84516422b9438f8b33108e1c8a27ec24515ca211c4228b211092)) (q (ReplayFast.packedGroup 6 0x3c1c45e86ac93132c5c0318b13109611264648b14883f0b54530844d0892018c589810914fa1aac35485dd2ac22c5420f891b91922c5a20fc3f300c62c4c4628415152e36844da8db5227a07c458691b9161504260318b13122a232458b899512362c440318b13122a232458b92c3152e107c3e087eb0fba1fa4587894b00761adc0d481091faa298220fc91b1622018c589891511922c5c9618a97110a274c4da891b1622018c589891511922c5c4e9841f13624b0c54b81f914c20b544c4882b0f02246c5888063162624544648b1725862a5c0fc8a6110a62c2c3578c7f15b2105455782e707e62214056831301ae203457d8c0319262baa4e9c91b1622018c589891511922c5c44291e525260b3457d898913a6278e6888a4293a70dac0d894ce936b018c58980ad07e610546168aae936316042c3803b249e317c20e82cd287126564b78b0c93170b541b484588f2f1e5c47349898dfe246c5888063162620b47168de3249e2b647fc87270096126c530496f9cda42241a689298fee00ea48dc0631626235448ac84f162922f62ee913c9143160c7c8488590fe0cac0318b1311aa232473d8b11162e4b0c54b833f067a290c53081b1230a0b545ff8b6b249d21fe43f8a7c840f18343a782068e2f182c38b4881856a44d243fc06316260d2c5218333152e0d245308345158a06c40318b13119245ec7058b1690c70b54a8f483b80c62c4c46b84f190962c52276d2510195109e97184271fce23043fc8cbe885317cc33b94f118050e06229845506150b6e9219142829f2c2c0aa8b228223214c397852b107643e40ca8e590852107c0c582b90fc60fcc4318019070221fc0a781f102220b6c27884ed0d5521fe5818b0511b62b0a0a7c14f14962a7c6c48a84829f4b240a7910b25222a82431c72f107643e40c581950a56055402388510e5e50d43088725025605cc425865a9077214c90c872f0de643dc9198195083e212c4228b49032212d441d80ab085245d45b689d305f520ee10480a89007450c8dc4801882e11723aac1db0e6246da3a6c7db10511d2e138803a8e7f0b5422c8bff202a062c8a1473b8e1e4b12378c84715261b4e00e81cc8d8b1edc7d846139132512a307cbf10fc63054794856b128917b645192a302aa4582282d26f10fe00ea27ed4c92759126e2c085872a62493c5ff818b035e30f45c343fb8bd61eac01a8b0a862f17fc0d8831686fb06c41ac83cb081e116a086c10d03990dee166881523c90dde20e841f007611142cd94b486cf4b9c8c2861686cb440c56e42a185be0a82180c5890c0e4fa465f8c950d560b4c0d48c210075081e1038bf500750bd61ba8e0284f30d542c38581223e48ea0d0ce9d0f8222bc4218f4305ea55740d8884d034204948e6899503ae34fc195827885eb0bd4456830112ed0bd674e88431e8622bc4bd83e3109a049442789951a7e39f41a482f486033a740d881a11f750bd674e88431e861f0445781b10342075c13cd1031b09075e2c48f071ff5068674e87c10342263c34d91f48343177474e88431e861f040eb87b10b0e2f24708882b0dfe39f416a81a083af22bc3088d850bba3a744218f4312ee248c3d58b61109e39f409281a1931634fa092c2d52a41045e3a182d5293a4052086c84700dd02461fd8a0a80f72ba472f8ad480df00640919507003b0064091801d119a01bc422810b01222afc5638acb00f638fc52c407b8032048c466801d0122211403791091136167403d88492ada45b4a5c409180de211400c8123119600742ce8091021a01ec4248e3113122a12086c10d0c260244422859d0d42075c0d081170b1a26e47d0812518f1045e0868613003a2124422809103ae045c35041d78d422124309806f108a007444d859d003226c409186331142018c136859f05c2075c7e288632aa20dec6c841d78b3a16347d08c79289e29020d0c6a100de2114085889b0b3a00644d881d700c609b40d041178b3a045c7e241d78d4201bc422810b1136167400c89b10c321c8c0d0c4910b3d045e1808d0b1489043603788450216006409188cb003a226c2ce8849021a045c03181a11b2e319c8e381c106ed068608b80630c66024400c8123003a232c4228849021a1ccc3508cd30eaa141418089b4822f226c00c8123003a232c4228849021a0244037810b0b3a26c40eb826d0e66167c3508cd30eaa0ed40d086f30fca3d6400b810b073206a433991730d4e187c08b41a18b3a422ca4383b5093a03bc08b865d1db2379457e8a5f024b35bc5204117940a188a048c84500de006409188cb003a16742fe88490122075c13c866d06ca04342e9873309820bd444240918d42018c319858f003a21242fe806f108a042c00c81231196226c2ce811706ce04343998cd30eaa0494a9c80911ade0682092c58f0b3a04921bdc6b11492299c4b88ade86ef163c2ce81251b2a324c52d436786ee1cec4424117909217f46cb811706ee38c44428ae1163a1bfc649411780c621242ce8c67021a07048b1858f0b3a13f405c8feb2906336404840db950602e4524406f908a2124037801902462334465801d1136167408680db18ce045c35081c1157e2b1c52c92fd1591070630981d7009a0de42fc81b10262183c0cb849b03821b1208bc59d0032048c00e88cb00de043406d81d700c618cc2c781170032) (ReplayFast.packedGroup 6 0xb062c485fb24e9045e08b8a9705822c4208bc11714fa042456280631626235c48a411780c62c4c0848ac5061a2c44180811711ae234458a8b17038e0db42f085ef0bd62bec5218ad9187600449148c0a86db045c5f88b0d00c62c4c6ff89fc86032bac0848ac500c62c4c46b8eec855b01d447884dc828f16241b6411782122b140318b13028e0ab457d8109158a018c5898301152e0ce408b8ad90bca44b438d883b1615045e0318b13197e045c2c48211161a4e34530871102122b141808a9706720ab457d912d11ae178443f8b148603045c160c10900c621b2156c109158a018c5898677028d0aae36188e1074908d64268d7682a71c6c406414791a22c5a08bcb1100c62c4c08488db158904260318b1305562c444c4814705562c4408b8063162619dc65f8afb0ff22c34384810913c6045c0a38cbf0ff22c343fa8b0f0d6e0aac588806316261c2415688bb0f8206c4a7a845f152e0dd48248a608213045c0a38cbf055a22ec0848a7d00c62c4c195834b1416117a0a3c301162e045c7f195710892045c1808b170556111c0318b131622235458a8fe32ae22c3c4258b0b028e042453e8c23152e2c343e0843b0f06018c5898709015a054c6299049046a1e0c38487c91992360c2338531127624e4490893d0582203c2688574889340bc96e4447860225bc58b444386be2772180c8bd0557045c155841f06022c5220fc813102a1ec44bd89770cb206bc22e86a9057206642b7803a8603045c155881500c62c4c4648b170fd61fa465f803b1d0e166c4b042ab822e018c58982ab15b24b9c5308443162a0c04388841e8603110c58a80631626042453e82ab15b24b9c53083490b1223248968b170bba0c044998aeb0bde290a221c10914fa0aac56c92e714c2162422188ad1f220e9c1e88a43109a2abc7b28aea8887018c589810914fa0aac56c92e714c20d242c481170ca6263c57583e105a620bc37f912d0bde17845218afb0362538c442845c8557042453e806316261124585871b05562c5448d8b0d0d5e110c53081cf088e194c5e18aea888f042453e84491616110c53081cf05562c5450788ad074e0f446c78aae8887246c58680631626042453e8443230a4abc521444388920aac58a891b161a208c45683d112460b5408b82b91426111c278844316d626d60cc84389047042453e80631626194c4da8aeb2076290a223c44905562c545078b0b088e208c4564a1388920aac58a8a0f1616045c88f856f104622b422384f0941f042453e806316260ccc1a4834b152e29845218ecf036226d488f8fc109e1246e08b810914fa018c589914312360ccc1a4834b152e298452184191d9d246e08b9143035211241558b1500c62c4c585871b1046248c8d68fba9047018c589871b0ca63aa457544f19c8a248a155c06316262c2c38d891b022e1f8c1558b0c8893045c0318b1309e21c3c58687e31096112458b44f1904613c24ffc2d51e3d221615c82b481b305f406e80d911a5208e08b806316260aac20fcb0d0fc6246a155c885022e018c589912d1192179458b8afb0cee1fa4ac641178556107c58889ff141e045c5308823162a018c5898a23144e2c343888a1315b228ae2c487411049289e20f8b11141e208c58a806316261cac87290c71235288e155841f162227fc5078823162a018c58987b7035e11741bd891a941f208c58a82ab1616283c5118a1315b1288e20f8b110ff629844ff8823162a221420f8b110556018c589913d11922c5c94991e515f60b342f48a0b08b9283e20f8b1100c62c4c38d871d15b21fec53049ff90462c5420f8b110556018c58989ff0b122b64509871b141e2c2a509c88500c62c4c89688c90bca2c5c9498afa941f208c58a841f162227fc2c48ad90556018c589870f0e4e2c3453088c91d1e2c5a4ffc3a710462c54442841f16220aac0318b1313fe1e042cd8a0f16161edc0d786ad0bba23248968b170dfe0dec4164a0f883e2c444118b15110a0aac0318b13141e29848c282d50ff6290c4168ad90be2368a507c823162a22140318b13021229f438e8ff0941706c452149ff883e2c444118b150556018c589882b059a479448d4823904627f64258b0a90470aac20f8b1113a627f44ff88230d32208422e49ff93fa107c58882ab00c62c4c78388ad12f606bc22d845d0d5a0cac16a85dd227a29824fec41f1622018c589810914fa25dc32b85870f62209441586ff05aa114c53086ad069246b24e9c9d312ee195c2c387b10d52114c41549d3935a208c4bd88211c55208e2c38bc91246208ca5049ad9e0e22b46b6897a9313233c58b408f84e209ac047803b0a2e436c4d648eb8a924d6a43fc84d15d508f64bb8c1908b206bc11e42ab80c62c4c0848a7d055621fc199834906962c5454b8a611486106c88f8b1711d626224dac659131e195c1f093b291d70b542c0882b07f723ac09242ab80c62c4c1a68b1708920aac0318b1307f6107c588882b105a3c1c4bd86ff035e46b4356441f869a107c58b49b1915a1aa40d7896887f70d3458b841f1622213457580631626162456c83fb0bd6368c5e4499588224ee2155c34d162e0aac0318b13117a208c4108bc9089126264678b1085570aac45e834d162d22f6588841f80c6233c58942ab883e0aac65f8b1705aa298422680631626262458588c9162a))) (q (q (ReplayFast.packedGroup 6 0x12a050cd5f0b2a028442040ef81de1bca142c7071b29081e0568c70803b1f74103801d117d081e6a581c72a7900760e387dd1a96161427c8207003200746a592071651081e0aa8d79033232fc61e82b1221e2e6423794ba803b00646a587dd2242161496482070dbe0a14a44953d060e162400e8aa1160a2b3c55c854f20320d84526433791ae2b1a00ecd4b050a5224a9e801d27f62aea00ec7dd1a960a14a44953d22420cdc3ee82070b0a352c1f98285291254f4183912100390de62f48a4e803b00642c486df25920de4173838d158e007430883a316a218121d1c74f254d0e3617385890dbe0ce446b896b202e29b41b08a4e86f30de455143618e9e011c308901e860f448418343378d722c1a09bc13711f10c1e00c815500c601949648361066e2da41c68307157d0e365b49265101a235c572436180320d845518aa106f3235c547436180320194964815500c60d8419c8aa7158e2b0c1738c7086c300640aa806300ca4b2419bc521160a31c458f432f8032491c5508337159d0aae00c8aa125e22c12142c7dd215909a600c826884db00645828a8716a62c7a134cae315ea36fc58f42078fba2e342498e0e83e71c4473441cda8a632fc0418087084a0554871920f05660aaa0dbc6dd10a6281a032c0651d260554970406580ca47cc0db95712112006403291f3036e1f74031888b167a4f7462141c1a46a0e7a047c779011e1dda0dbc065038206dc45f91f2836f006403281b727c247ca0e0c065036e42648f9406582aa223403281510382034c13981cd0efe261c661918b0a462654a598436839b00640aa888d00ca05440e641c182aa22340328151038200640aa8203295e1dc41f641cd8ee2080a0e0c01902aa2234032814b0c3a13cc4c1820280cb01940aa888d03820e8c13593c51071070600c8155111a07048f392350a3a2ee432089de838300640aa888d0382148c3ba83a5132a479a0e0c62d02aa22340e08f61278a277a0e0c26b07460a543be40658a4a18ac0aa888d0a4a01945fc8155111a0704a8e93c483834f149638db704d60a5415c83a080cb052c0a8883f003213da029c019167a0c345278ad106a2183c59580530b12421c032938d0fd213ea086d293071a03563f5803a80df011c3a7836302aa16243088cbf0b621aac351850902de152c103865a80cb13d45514053960e17a4a07401d80322b3c51d92471259006642481f3108a211c4218053003a043400c873319a6019453c806f01aa167a032c065099e04344228e30824741ec57e40738892111a00ccd6b00e6073444d85fd021a1b4c03284cf108e006457988451fa607040914019839a226c00c880704d9048e369806f0b3e073453c810d15e621147e980d59b5a2bb2039c8430da601cc031801902461b4c06a86610b2a374c03284cf021a129c72f85dd0b92035c423940d03620de40988845009a38c41344065908e01943698ad480cb00644228847021a0194421826d80a600748bf425f8f02324a120c15500c508be09d838e81ab211c574408b8f8236f2039c84715dd01be35081cd003a01cc06a86f105be022c969806f2b06211c1368d77262a21020dec1bd05090406120810083d7240412f408b9086014c00e81eb108a01cc4238aef14ba2bb438381f31086014c0ec8123003a07ac039806f01aa1bc4423808a83e7210c029801d108e00648bf41eb908e14c20cfc8691a61022e5788aef1db62972039c8470da6073400c80730bc62b02039c07307661d1c4248a7914ba01bc5788af31f2e3d02039c84915aa1d1c52e806f15e229e44228aed0d621c7c6ca81f3039901be42281cd003a211c039874700dd01ce0e6801d108e2bb41b08aef00e61fbc3f8808b1092067c0e6801d108e297406a826d045e2bcc38c87910de229e49bc832f11b23fb456083a7279104862c586a88117211c0e6801d06c22bbc03987f10fde067c5768a5d01aa09b41178af30e321e4437882a7109229e49bc832f11b23fb456083a7132a3df2039c0d5108e09b40e6801d06c22bbc1178843081209cc1358271142e048437a808b11d601cc3bb94eb10fa470c356818d284501ce28b851b033e01cc0f54409839a00744238aed14ba0354136836115de08bc57987190de2210c3bc877f2a52150c9b391e312da1efc39c86fd051e2b540f886a1065e23640e78ac11396355c51f422f8fb61ccc5cf86f3045e1bd21b0c1cd108e01bc0e6801d10860064091884704d22bb452e80d50dbe1bc4424806514f2070456a8a3f007e356a117ca1723c61dfa0f5d0330999048683286f281ab211c13680630a62210c42486a100a6007452e8f4126f21a2c0908ac106c2103c2e0922f1896048c0f8821501ae08bc5748409009a2b540f583cf01aa17e4a069110845f014c00e85cb255628fc56a8347007e1c7c11741218d162124298884300a600747a093790d4223643918a3f00a6007452e88d915e610ec4c0812115aa1c7c4d5472380a60074579873327311a2e086853104da21643914575810a020c4f345319086014c00e8747021913462cf8ab8898b048c59f409d9c4e1df43bc94930ad21b0a04dc09d0135119e17288e8889339b434544479cda3114a30436d841e398488f8cb4822f45144a78cac80a313147f1805082130d54190406380c62c4c0848ac511b6045a180d203131d) (ReplayFast.packedGroup 6 0x145a5a9c7bf10812d3e395816a969318b4313854119e92b1601d857109ca2d22341cac518f61a0c4f444b19dd6124a183c20f276d01fe16a830700fd002639887330eb612c410789e901fe00225a6c743131a209c15c8c2a853f214c45d41eb853e07aa5a5c8e30a2d2d2606983a4968f0b7c26881cd0b812d1642984f296631bfc3958b30967f397c2984b3d90a213da121c40f073a48bc99b84591c36090a59bc84f102903060ab801301812cc676d84489653020c0de8070963f46042e04b1782a20e7a4c8c99110812c561a3849296270b84588c84f09e52c3e2ca851682b3064c0ac475989e61d6430290fb0bf908be4478761045e22aa586c84d09ed2c2e2548ed8960b179489e4b01928a1fdc86b4afb8b96167c3c184368f0b172c3c2859e8f9f1adc3e78be495eb1c3c4064aeb9c26461445d4ae38bfe010256cc8bb083a0b2443348b1a2f6382a433c32b1c42384a401c7e911890cd65a785c1066a17f2368c37508c205c40964435987a200a179c1a11171055639a86d081cf0854368406f948600ea012ca75117a3afc1a58a3b10ce22f475f8a75069628ec0aa832b01ce2afc308802500de1a2a11fc1ad0c8a1a92073c8bd02aa549453a823f15921a2c073870f015a21341798ac0872f190c01d85810d5206b44bd88ad0c4e0c8c1cb843485e71a2c569884b158e1abc8168bc311620bcc42040e78b1a16545608241109a1a2a001c6e7093e07fc00180e689af127493486db09ae2b0a433c915158506d643381b48e7f1cdc39f468daa4a4ada213c58f1fd5023e661808e829343dc0a44425884a109a32dc06716e9186630c868c8c57186432d40138c32004a0abc61902ad056e30c815a8a5b186429645278c32149a0acc61902b1018e31580628c47188c03146278c4e018a567d41f00c5034e06980628a3f147c03146478c8e018a327c64f00c5187e30f8062828b0514031414b8296018a0a8c15100c5146628c80628c9b193403146838d06018a339c67300c519be33780628cdb19b403146458c8a018a321c64300c5190632080628c7f18fc03145238a46018a33fc67f00c5145628a80628a4b1494031451d8a3a018a562c01709823d620dac713036907165fb81c481e30dbc078473f86d21cfa306c60d17b12ae63a9900c899337a426442658e6a099254bc0691d2128a61af8dc4938f05d4a8249c39126271a434ca290a9d02ce49e8cd0803f007c059461b868a3bba038d3c900e100b630d84fe80030004016455b8332156a3f6c86118ed0d661ac87ec82934d640a4430990d247c20e9c73d0611008e01189c2804300840e948898c22222250fc4172375044654b81108887447c2214427838e109a242c73509091d4639e87508eaf1cf43ab486590ca411a2fac5f5143d2abe1aa94d095431f947d346bb8b361aea397c72f1a112a5e39e8ca6952b14fc71d4a87912a447253ec36920e10c7e397831e94d7181c5fd4a618c163a02258c7310961293603594a88df7359437d4a438bf6468a518c7e3237115e62bc8530840b08142e0486b90d61312517d29b0b81216642c877c945b504c2cf4a2792f643a22b2c01d0ac9288e97a84f2942f4d8428b46718ce2178a509d2070891283e62e844894173a5c2a74a079c9e13424fed1cb0a9d279e95884d093cb474c22449e3a77a172a4efd1790b95275e7e7853093974f6421b49ab9e9213da4ced4cb09a126269c384c492db4d342e5496ba85a13124b0d2450b95253e808854e927b3a9c262493b9696170243bc8770bf924a60c5946e90f321e42fe4235890e3f620aac23f18ba29d41a58a3b015a22f48fd8ea525c605548a88acb1fce4b7438082351a3508fe75f88bd047e24e475284f520ae24a211fc32b117a3afc53a834b047e28ea49cd14321f518963128062925b1e046c3462d8c5a018a012c74f17ea011c2d88589169a00942b6856b104a3b8434086a30f3a25fa48dc74f17ea55a248ad135056a082c478406f8e9e2fd403749019512153c1a28ad089d3176c2af84e9098d23c607b8363064917b659c88cf0a9d01de03b8b7e803300642f648e180323d0a1b3c01906cd184e00c861291b300644f248bd80322d2245dc01913ad223600c8fac8c530064314452180321482027c019009d221600c8f3690ff006470b487d80324a2a436c0191eb903c600c80f090b30064870485780324922424c0192189159600c8564908f00648d2484580325102421c01927c520fe00c93d6907700645be417b803205ea41cc01926ad208e00c9068902b00648ab47f9803253fa3fac01925a91f7600c94148f930064a1247bf8032528a3c8c0191f391dfe00c94ac8efb00649d747758032392a3adc01926791d6600c8b4684070064101475380324d4a39cc019269d1cce00c935e8e470064983439180320e4238cc01925011bf600c92c88de3006498746d380324b5a35cc01925451a8600c90c88d1700648f3461d803247a230bc0192141181600c8f7a870b00641c245fd803229aa2fcc0191339178e00c8ace8b970064598438380320e0a2e0c0191541167e00c8b368b0b006442b454f80322cf2298c01915c5145e00c8b0489f7006430b44f780322bd2279c019150d124e00c8a4c88930064594444780321d4a21bc019163d102600c875a876700643ac438d80322d12183c24f06ea)) (q (ReplayFast.packedGroup 6 0x1aa208ac78129c2024440a811503a92bee28b8531108a397a08ac1cd022a4c843a182d5143e263208ad2350b0e538442984f30a9e124c08a89b7137e0ad435185dd0be6285427b49bf859a0adc41549b7a46a161c207922f065211447dd85cd0d51045691a8587039a131424985170b2a198408a82cd27b631642248741012d045642984f3092617f41a392350b0e53840e6854f136e1aa40ce81a908a2114c08a8103189526de91a840f0576113c6258e83032e13a639590e48577161c62c882b12921cac4024277a46a161c1e6840f08aa09dc15d81bf0b5a0ca42288103032e1aa222ac2cd056620aa15dc3cd04ee0ad40df86a908a248ba0eac0910f02538440a840f0926172c181839d03aa0b4c16682771c36090c1948455031e43fc01d82b517c10756207845d035e06a4009840f08b20d742fe832b08ba06a40d7819d022a0754415858700da098c1d082bb02ae07c418e8699104e1cac3a084490a621adc80284e90a2d0756043912905660ca41d08157287904562fe840f095a00ec3f285630ade37bc10d86a30e820ca42ee81150a61025e79085308123025c4298090826b190432291eb136d02ee2b486228123024409a81d5012e212c2a787850b821e0427982df037202ec3208645246a01b416989b70e561d0c22485fd03f22dd482749b79bde20bc4ca94a093230544339862687eb160433786a881771e0409a8091012e0754425854f0f0a06e42e084f30482172c3ad8b5f09ee227c05d41b989e6170445d83310e860b542498def132a461205dc2df1096153c3c6878f048213144478d3b05f6124c0d880bb1a62163444285170cda1a9a05dc6bd07e9025e04881d5026a1e0440a864329c102462e581d504821314447875b16be13dc2e087810bc626fc27988bd05be024440a843710da190c3c4878b115a0e9c85982df0bf223e45c68990812317044df88bd03aa09042e584c50eb62d7c27b86c1244613cc16f85e3111e17e43c7878d0efe024404b8591037202ec4db475f90a620520eac1d50ebe488c57d475f826a07542a78b5f0b96212c43681c70b82213c279875b112a13dc35cc58f1a6116fe14182c729250bfe1e888ad131e0b4c5e4882f1bde3a6c34f829fa76200ea0eac5c10b961e04085878503aa13143af85fd0d722cc414f81af0352439422481f919ae2714389849d0a621624417802d05a64ffa0a6c14d03350a7e35c87850b9617045af8135021607543ad875f0f020bfc14f45459a16145a14fc5cb0b8213142fe8b31089215140fc92352762335c4e287130a620a7c51588050ade3b2ca7185dd0bf6124c28b86610b7d15162c385cb089217f4262882f104a0b34a96803b0ade15b42a2802d2a0214c24edc58919dd22ae27b883f0b490f1e1e38f0c8feb1e1408585cb0bf21e043e088e10e564394413882502f20b4c2c388ab00da05744ed46b983aa1ae23afc75f0a2e1e14085874303aa226c09a87f51d3e256c01d868b16c31d0c16a81a918b24cfa3fac78502161d0c0ea81350f021ae416a92e718b2263491a93b116d606bc9a8475f8f0a042c0ea875b098a2d7c27b85cb112a1d7c5a286610c66233468588b90bc6124c3b1c3f323090bfe42984f305be13dc319878d0f1e163c44a87810b22210435f801f113e0bfa3afc1d50eb62d7c27b810b0b1e172c44a85c10ebe214c1c9cd3109e507563c281c7026b2d7c27b85cb0f024b7429081d503f61fd440a854f026a09045b0858f170504d62e587f50a9e1e343c7852109a24b745af84f70b8217e4262875b080a0e4c3ad84c50fea153c29084d125ba17042e5813510821d8c5d342ff8e561b0427b85a908e61b7491081c305fd2e9e202889f07152e8e2ee9159107d2e1e3a18ba29407493c2c393cc826b2d7c27b85c1098a1d6c3fa854f102a07ec0ea85210f022e1c09a446d9406124a09ac58d0a2e19b409a862d0c4e1904322806d08de0b4c2ed85d318c617fc34d846d27e63ec209ac5c109a2101409a8b44970f13dc2688405170d2e8e59885fc972b0cc42494b878b1a145c33686c10a9e214c91092b5026a18b42378b858ba6176c2ff80d71b02124a237c46f1ebd04d6268813522f926ce33686230c4e059c8b48c0d0bb611bc04c84c30a511fd60ea81fb0a42134496e8b5f09ee17042e587810fea21b44d98b37177a090432184c5115a0e9c1c58dd90ec204d445c865d0c4d2cde3ad80510df926ce1f9840520fa13123fac89b24450fd635f801e8727163c2c888410d7e1d8c4d9839283ab07540fdcafb0f0a488a0eac9bf117a13cc26885e316be13dc2e58b37102a153c34581d5169e1efa0eac78f0d820ea42e083f50bf230cc0f88a3108921fd40fd8a01017607547fe4b3789a2178c4df84f3075222f42e0852125ba2d7c27b85cb11362cdc120875b244a1e243c58b87170a2e360e48d48970f0bec2794b8589e6164400f4b378a424b745af84f70b96163c59b8b8388921efc6e04b37966e2d7c27b858f0a424b74346875b108213442f189bf09e60ea42e083f50a424b742e5876307152cde4df84f3109617f426885e3075217041968436937f214c59b491f81c231b20eac1d5123e26fa5bfd00908912df684a84d096eb0fcc22e845903620e0a5b5c1250e860b546e8804b131a0adc1274b618e5637ea5afc85116bb213440a4b579b32) (q (ReplayFast.packedGroup 6 0x2ec08788ad0a9e055c35482790b0213cc88f845b06560d7c24981151dd613420abc0bb0f02043c45688150d82153c05a8091035206c4249811509a213a40ab841b082e11344c68743106e48820abc6c1244206c424981af115a153c2ce83b502ae1a8c2b481b506cd055e0d88493035e06742c485870a6201b463482d3298617f2087c0bb0b3a02d404885cb0f0218bc0878643131e19642c782d303aa15140d481b10d3a1a7c24989ad22861fd422c832b06ba0d542fe84f3017222ac3a08437039e0bf417084d1139a420c009815704c6086ca1e892e8feb06a48a195250ea61f0426283f3175a225445c86610ba6145a2a2c10f131e0b4c321858f012218bc05d80b508ba3354230911f09e60d7c2c084930d5602e4ab141d5905e37bc34f81d4821f18bc05d859d016a02443c088150a9e043c3fa872b21ca447c0d48e8d08b60d7c1aa849309e615140d4872b1aca03fc63d843318fa079c36e410f902a02ec05a80910f02043c298881b258624644fb882f131a1a7c40049f78b3a0b54169804d14563e14249883f13ee2d1248cc6c10b3a1d0c0268f85092620fc48c82d3145648844fbca150a9d24663a185fd0a6201347c28493007e167441f8b4501720d1c41b84d1081e246422e48378a9e0ed42b4481b8b96112435b85170bbe206c41b87430bfa27dc4628fb1098a397c515c6410c8a01b240dc5870b021a7c88f845d05a6206c03688c50c8a397c26248378892145c2e586b7105e209416a87c1106e17f2087c8150b3a02d404887810b121d0451594e3105e0b34087851707222d7c961880496bf1e0497385890c5e15b44dbcf4700590dce283856d203d043e3a08589105e0b3497394e3009228ac96185fb06e502ee05a80910f02043c05d955d102a26dc2c487410bf620bc22986aa936f05d40da83a7009a3e1424989b7079a0f6c268856909e526de2ce8175036a01347c2883f092655742a7806d0c82214c3c6ca1509e506d689a835d0e864b9c4ff804b1ca201b205dc091021e167405a878101761e340da8d6513d210640d480ff00721aa4604843318f6161c0f38fcc836b1e3408780b501221e0496189b7036a44d41ae82d516634b9c0259515131926de20b84451319200e6a7803a836b02ec08780911dbe04540da478d81761b0408783a701221d0c3a085fd009a3e14249811509a23d9491045699eca17f20dac4d1092617f41d38f65168902ee048810f016a1e0440a84372a4a0f441ef897709e24b7426884f30b0e06a40d8892908a2114c35189d3105e17ec8a183b3009611243a98cb11cf2484c2c7824b017644a2087c59d016a1e0408785810f1a06d43ba86a9102a538c494845312ee316c4e993f10ad215423c6c781016a043c042878d0122200c262851702ea1fd422488e1166226dcaae8814966316046f7882505aa0b4c2b6806d0c82152c330802d1453272429849b78e861d042fe8975906e14c23fac5810f021f9478388250e5620523c6c5cb10da1adc35884490e564394912410f821e13dc42a84f70f1a1fae329875e8f1b13dc3c687810fd6248c3af47eb909a4ad23c7c1a922851e3605a9235079a194497c81148ebf214440a410f81224b0c08784f307be1d7a0dac6a90eea114c677410f898a145c05a8091021e134491a81b50926301408a41b58b0e110c0d88c0b08921aa429889a30c81043e1788517074e024488f80b50f020e1c17081b5102a043c24981b106be53d48eb82d300760fbc0798e4d0335043e0878f630d331d0c2fe41b58b3a0e9c4bb85870cae1aa435181b106ce124c7b185fc816b02442e58781016a20544369525098a223c426884f09ee13cc0da85170e6616341d883d11b2213421d8c8ad131e1a4c3488f0705a615bc0ead11f08b906d615a8417059a06d48cd88ac836b213c279884d09ee105c16694f5092602e41d383d112ee13442c389bf28f22802084c0d71abd02d642588070122172c05a872b0e861d0422485fd009a14c434c8083082e0b34a7a84930212090408681b50a2d042604880b50e821cac2248743009a1a6420b82cd29ea0424428883e821302d437f872b089213142e583b10122153c05a87410e5611243a185fd009a1a643c6866d082e0b34a7a8493021213cc1a381d50c5e214465484f683ab13cc249811503aa13423c6c4c50fea14c42e586b7106e145a34cc5310cba02443c08cbf056a131428b89c909ee1a6401d85810cde15bc7d88e5f23ee177472e88448d3319cc72f85dd108a0d7c2d840b58a9e02442e58781136e112458b911f016a1f043e68827098a0b348f240b581221e0458b911f0b96153c4db84490f1a1e3c032865d0bf228a401d82cd29ea20bc41384930b1209e434886990fd614c4279811522f6475c22e84c50ea613442fe832b074e1c4c3e788b912ea02d45004b178b0215bc4124a2988920214041867d0ce619e4a9684c50a2e28ac2988e5f145221124dbd0e50a56020c0c98197181210cc279885123422e0473384f7065612c426842bb8b0235b20eaceeb167904560488781081e538440a811503aa2c5c181839d02960aec03682d304c612b401d856f01750aee20781d5073a2c5c2c38455007619bc13bc5150c4507560e6840f246a161c13b83a502a2075487f866d136e188c4df8515007507562c383230652113c22889bf0576) (ReplayFast.packedGroup 6 0x131208fc0d30c4d02f646084f50fd2251205dd1b50a2d01ae0358449017a02d40488781102a549445684c50176021c42684f7023e19bc2b78675031e058208fc581010e0214a9284c50d521a8c93f811f024e14ec308839702c3145c4d1853081772054427806b0f0202d440a80bd115a05840489525100a063c42680ba831f16244158825051a1d3c16b40bb80d6024440a952502c2201401d84c511c21e0405e85cb086e22b422480b50bc614c4382818f0176068c2c38dc7104a108c123823b0641068e14683a7246201b40f1824f034605c424982370472407205dc781016a01ac40a80bd115a10dc22485310e0a0244a928161100a131447085cb074e1adc2f1882b0b0e48c40f18493110202ea0b0c06b01222054a9284c511c21e0405e88ad086e112405a85cb16ba04740c7884f0596082c3c0811d0a62058427b8083115a0e9c2f184f3037a093c91883d90ff2161c84d81d5064219741b189c91fd2173428b424f8d6e078c24988f10175078e27984d105c23e8c27b41bd8a620e9c41788270b0e0ae491884d105c2033c28b921107fd063e21b85e30bfa0ecc344923107ce134475d84f2823b16245fe818f0dae20ac15b811c831f16245fe82cb055204762c4884f06520c841c2811d0779058638387050bfa14c416586d680d71e0404880b502c22054395806b049e0c7442981e30a9e063c04181bd010a17f4279860503861b0c5e384d0863b01ac04880b502c220541d6831c849f450c87d91af00761604703882880d7058440a872b016a02443c086dd10a20f9408a839b00d6093a1f2c161016a02441f292670d150f960b080b5075b1f8c345418f82c2205405a809110a60fac0e6818e87371cac8a1939d235e30047db431da1f646e44298c36849f1cac8a190fb273a46bc6009341097e27420b0c1611619085e01d91431ead058605e8781115a02d404881610b1e163428b866d0c4e44d4a6e86a90b0e48c44d94161817a1e0445680910dbe02d40b083d705220f9414684d1109613cc21b816d0bfa1a8436b8737049a093c1b1804a82db3aec2f141618f0202f405a88ad01ee02441d3889b0bc605842c3806d24620f9c0b3816d02e2134427982e1042e0c742fe860507350c76279831d1bb617dc87d431d85c2113210bc4f305c2178c2c485311136085c18e8325075a11361b183ff9f46124a1d6c32b09e617f41cdcd2924490c7627986df0d42083c18d8f1d0517212c2498971086d085e1948323042e083c1c2803b009a04ac34a819a82c31e0405e809102c220ac41791430dda10c4354819921a505863c080b5017a22b407b809102c20b2c01d828b0332065c65d428b8d5206240c58cba82c31e0405a80bd115a03dc04895250b9617f4a8182d70e561cd440c808317fa085c21b85310f121e2c0ea816118263d5a0b0c89b0bf2145c2ef8619109e13cc3ac8d051a2a058402c41d58d521a8c93f81272aa903de04385810fca20ac412828d0e6e0b5a05ec0b501221e0431780bd0b020e6c3298643131e195c32c84f70b1e03dc3f283ab154220ac21b817b0a620b44146828b0bfa0754131cb890a2d075627b8087056a240c261852d019a14ec2ed84931f1e0c744b8830b09e503de04880bd073611242e583ad04c6131432180b50bc6263c32984f70ea623841ff86610a2e03dc29886430ca613dc2c7889b0c5e489429d81d487ff1adc2c7827b1136223c2a9837f0776213c91284f305ca0b8c45c83fd07fe013c0f5850f0ed90eee44785aa875b172c13184c511c21d4c1cd898f111e02f405a85e30f0219744a48283051a22e41f983f9073a13421d5c087010a1f943959233273a4d6441484bf05ae0a2c36e885118f90e6e131818e871f342c24940f7810a0e6c07b82c0830b44d441f40bd8fd602f4348865d0c5e02d42f185cb0f0213dc0c2866d0cee0ad433c88950b1e13140c7898f058e20ac3e0914308921d4c35b837f10960e3c21b418f816a1a2a0c2c0912a4a172c04880b50bc602f432e83ad112a0eac27b85170b1a1a443178781098a1ccc30c8179033206144c7884b086e21b41bf818f09a20fe417082ef05da13cc32488b907221f043ea87d3104a013c39a84af0a6104de09b85e2875702f4348862f016a178c1d583ad8482190c09b84c48757172c22486b70de213dc28b858d0cba02d42f18781112a098c262861911c2020ca96882b104a268c29887410e9e205421b82d706fe0e3e0c785ab09a1098ea928090817b024405e8927098908be03580670c5502f605e884b030b153c05a8157919a178a09bc8cd0a9d02f63f584f702ae145c2c6862f016a178c04885cb0bf2205421b886d2a4a190c4c787890f16131439988950cc20dfc0c784d107f20b8417782ed11721d843ea87d3017a0e3c1178136817b16341d683ab11fa008c4a9890d0b52061405e418f8b961e2c3c480b50bc602442fc87f907ae213c7fa839d09e6099c13182e505c600ec310818f08c60c8c00f832b198e0eea0abc7eb016a02443c08157102a54940da898f089a2474a96869b0bf6209441582d10765113689a84f70c86163c21b862f0582086e29881d5907e34120dac4f70c86163c3178d6502f644d441f85a282af212c04880b5124e1a2a08ac72b13d102d605a84f7109a02d43af84f6821f1f0405dcb630a2d02d605a80910f02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20744f880cf007a112470c84d8888b197434a89c9105a1cdc22442d785aa547c2cd83e5230a06c415e853107f61e047dd86a70d5a1ef491a8199103a352c21c82d708921abc6ce42b18b3606c4305898525f21ab403687bd246a066440980c91a9610e42db82b11edd0f9e19588bb046a027c07188bd05aa0af4239817b0362547c30583e5130a166c47a806c872f3a6462885d486331cdc4ad8b7a857b011c3a789f10526095211ac08d1c262e5427941ab8cea295a08bc17b0d8d03960d885ff03560ada071c319117a22ec08b80e30bfe03920d5c7a9046903960d8820307ca08d2071c1170eb6262404f8319108e0804298808d0b3e272c3c088bb117a0cac28b820303560f940d88235131e17743058885135605ec363886d0d661ad43d3805b047a11841f982bd01c61f2c45c880f0cba15cc4d840e3a0f2013c78891110cba3e7c311404f81ca038c02740b18bf201d402780b111f1045e100809f117a0e5c42688bd022e1bf4120809f0632080404684f305be272c3c089ab1cd6172c31482690891045e120809f0402023427982df139622f41f389ab00e61efc2248e6b022e172a1f3c84d072f153c00687b48667023427982df0a2e1bf46cc4319865622f445d809f0632011c0d8861107ca0adc5db82f529d60c7218cc8bb008e080404f88bd0656184415b873905eb06c44b4805b05ea229464182c9056a0c7215bc1b106321ed20d5c88f112622442e584d112d2016c0d5864f056d0cc649a84690b910c661f287b90a92093a15bc14b28e205dc05f852500c508d64c7824f152e152403640a3808e39543b58755014612d411a425398a23a62100c1710119027e046809f02e30ccc5b641678c06011c20e8445026600ec12981712321027e3c0808d117622f427983310926111c3d587af0f6e01942a78125074e166c0b388a3013e197497c89ab0c66189a04fc781088e1eac2a783e713120cac45e88bb072e13cc04682df06621d6c3db87ad0f36019416a849303560adc46c8125074e228c612899509a205742fc822111720c2442889ab0aee1f5412c825d1bb218cc31c88f9122e23fc04f82010631111e1f38b8a888b03d420ec6030ed50f9e42588bd072e1f2445d832b07ce0b543d6931a87cf22f41cb87c9011a13cc198849311760cac1f343eb808e1d2469e43e78362117c35d82c9007632fca1a86a9077b15242c543978f02023445d88bd072e0ef41208b6d06660cc4249884b00ca153c33d81b107ca4be44d5863307ce230c20a849109a10f9e33d87f30ac61eec35443e5859e0a54a9043c5808e1d242be86111caa3acc70a43bd97160e5e04688bb117a0cac16a8743072e13cc1988f0109250e5e45d88bd05aa0cac7808e12856f0fcc2028457246a1342046c8bd11760cac2e08e13011a0adc54f82d50e860e5c552892501aa1eac3d6931b083a3c0401d40d585aa40546f780d4875b148c3bb43978b820e5c425808c856f023442582b6873728ac1c2c523047719bc31141e58bfe5122046c5c103ca4d7411d88bd07362a8c2e081e526ba02344e58e1311760cac0d8896f2a42116c1678415131e45d41c28a8c873717040f2935d11360ada0f2c08d0b82384c45d88bd0656218a080c51d0c4502362e08a711c2622ec45e808d02022a7c39b8a9b0c3606c40f2898906920e5a1bbc8c90b810d264bb83e307a225ecaae858727462ff4a5384f083cb384c45e81b115b232fc4a5858106ee1aa2080c08d0202201c2238349117902362e089cb011a07949ae9295117a0f448ba8a8d2aba0e161cd8a9b0d5e0eb41c28a16875b170405688410b7221344dc439b9132224c89c43858b82384c45e83170477233c4c441e5811a2a6c2e08e13117a22ec1c281e504750e1645d88bd05aa17045388e131546186c0d88efb129623244c4408d8b82384c45e81b10b8222ec45e808d0592219c16bc083010e2dea046c08d007a04044eb85c113961c6c70988bb117a0cac1c28aeb05aa3bec01d92cb0332262416b839b0d523e942b989ab08fe13821cdc5c1239a0e5e4648aa285af170419585dd0bd624ec16b84e30b6a2a4a1c2c8bd0b824d741a4c5c1119e25bc552408d8b8222ec45e832b011a0b54222935d119e1f44552431d82624f5435342d78bba24ec15a86a6856f4a542e0425398de0f12080c5c10202384a08ccb550e9e0b5415b81190fca074a123c74f05aa021c2bf86970231040645d88bd0b82094c19582470202160c11e929526b9094e7098247020222ec45e861106560b5c129898885af384c45e8ad9197e3042129c6110362117c16792a5049f263c35641018c220cac45d8047117a06c40998c17032a408c12782530a020b5c33a82b5187a0b24956810084a722ec45e832b0b0615f401d82c9187a0406129824b0fc2040216bc611008e3384283850102e616cc3a4801518e9093e45d80470c220cac45e81b1182e065481184b70ba200ec61e82c904a613ac35542479c2622ec45e8aeb29c61b6c4fd8b5484770b546e487b112f625dc17a42398296018a0fdc2f1069221e20f1cd310b8107564c98b3a80d701ac0fd41bd8cc20eea0d1c6350b4505863218622826f18bc6728642824f4c4440140bd928a30ea048c5fb0a6101ae04880b500d602f409384c50ab232fa093c84b026d02f604880b500d6212c2a78157017a) (ReplayFast.packedGroup 6 0x272428b424b8156280211aca6f227a2c8a100c5230c4506e6207821506420ca41af8102824301ac2e58531086e38fc27b40d58b02269c5dc827320a60f3c2b38ff70d5102de00b89a7177201a429340a98c8228ac92782d30f423ffc230408d849609343a7804a80f3052c1d689a701a5005605b80150402145c0548079046a22ec45e832b25ce218c298808d0c5e28ac31f82911356177c67f8473126205ea046c201117a02a419588bb046a218c0d880b7048246141a480d5246a4e8c03c92e70a62262400a86fd0a2e201c083808d044204848b790151ba2112437f89cb094e313c357902d093e0c3c3f688e1075a12540dc85dd0bbe1a9c27b86730b6e505c06141b9855a19ac2e34121917a02a419588bb046a218c0d880b7048246141a480d5246a4e8c03283f31312005437e87c1057222e401d865d0322189a06ac641256a0fd44ca40b78402005445e80a9016e153c00388d901aa225419940d58a9e001c911886c816f080405b84d101aa02a41008079046a22ec45e832b10c646140dc8395132a530443640d58402023427982df002a1bf44458b56816f080400a8517117a22ec11a8079011a13cc16f80a90dfa222c05b89890cc2165420288b90f821fec8b790151ba214c422486ff1396129c35786e7061e172205bc2d5003a249406a874310da2d5a00ac8bd0152014405b88bb117a02a416a808d040213cc16f8079046a0cac4c4875b0242001c032854f02ea11244319185074e0fcc00a89cb043e20ac2c38581246a10741d6866d098e2e1220ec5310e0a1abc27984d107e616e416f8107027a13cc26887ed0bf21c8c2bb813b04ae12943bd87d90a4e241c231891311a603a48e2413d827a313210fc5ff230a218c16a87710fbe17dc33c841309c617649e692b50fc2087c40b824c802b17fc8c281b102ea0b543a18dd110a22ddc78087710bee0ad427185d90da2005426343ad8a4a1dda090c32b117a22ec11a8079015204840bac73705aa461480a8f01228617dc33c8f5a8243262446c888f040202a445e80b5016e02342798235089204842688175076a06c42ff83090cba2814353431d869246120bac201015222f42a788d908921adc05a8531109a212c912812f82f63672090c8bb117a02a416a8079046a06c48c285ff132a104476584ac816f22ec45e80a900f202dc11a40a9840208d445d88bd065602a40908175098a04bc18bc241008e06c43088e55062e0c7481181730c5619f42c18c10862f18440d88e55075a0c5a097c20102ea13140548235117622f419581b10c1a04bc164948a875b05cc0a44175840204842a788cb0b3d05666fa89988293180c023915f0839048645e88bb046a01e4054810f87ce55747c8858312ed02a6100859f00f208d445d88bd0242043c3ad817507ce25dc1e883ad109a02a40a4884b152a125a054c75b1312080445e88bb046a01e41f383d109a2224c1d684e90bfe145c33081b12aba25dc42689ab011a10141958149109605ec05486a929de23aa054c5ff0bba163c0d883e72aba25dc42683d107c61a540ac85510ace146c30c8199032e117c2758f8d015113ae6379287110d13a611a8079117a06c445d83e72aba25dc42683d107c20f8c19586a7049e14f42bd8149285247b401d8c6f032e04b20a4c8d9109a212c0a489aa875b22f445d823500f20f9c1e883e112ee557444d820110962134912882302f6003c035886d0d8d003e1d6851d23da018c3118193001d1386135936d132a187c98e42f38a4626520bac201021e1d6c4c48121011a01e411a88bb117a0cac0ba897707a21344202955d09a2224c2cf84490f8e14c438584e10a7a15ec1798517094e3534a3385ca85e706c426888930bfe483432e82b50592117c9d082f289c306c45f786a882eb22f445d823500f20f9c09041498402023427982df1cd6272a087c2010242167c03c88bd040214c411a88bb10960f9c4b789cb1046557422486af062e043c1a64121840214c42cf88bd040613a446c84e109d2236411a88bd040206c410185310b3e22ec19584d10292116c22f92b5059e0b2403691e5197e05d427581208293080427488d9046a22f410185310b3e1f240a484eb8cf61fdc2b18449279a2d2a0a4c201040622f427482350a1e080c100854f117a1f2433d84f309d2236411a82410a62167c04682df1176157c2758fa5062e26ac28b86fd1cd6238c21b8149089113ae03584eb0481143e3e4867b0a9e01ac0d882410d5213ae317861289d322f4100854f001a080a270c41512de30ec5a58448894b383437286e303fa129226cc5ff023112463198b3c83b7076c104824c83cb197433085170bfe0794a8d44698ce6188a1cdc5230cb60e6a226d06d19861ddc29185250a3a265401d8447a46a09121d6c7ef0759111639b8dee848f2324545417182e21dda051c1b10c22028a0e9c1d3010a091a1f3d521115a0b3c4c742d78eee0fb40b8c51d00d9046615a894c816f046405b416791d6093a071c6431159027e1e2816680f302340b883e7117a22ec11a80e307f6153c195809f05aa0af44e581b1230a547c1f2859b056226ac16b85dd110a01e41f789950b46033e31983f480f308d419588bd1176027c4e580e307ce0b5415e83fb230a547c1f282b113560b5c2ff85170bba166c0d88531201e01e422286a90ae6)) (q (ReplayFast.packedGroup 6 0x1e4c92f898f056a536a348c5fb0f3a4efc52181188cbf21f4245884f0f3a063442687db0a76419c3bc884b058645c439b865f16461f14537465f802a23445608ac70933387c55f40f1909a2be443e8b231c3e330457385dd0bde16243a78a510db6011c25980f10a12126463a85788c3b213c321866d02c2189c2bc846f0cbe174a2bccdc7139d122e0c6887d109a212c4278015091626945698af916462a9459a8a8b05be15e459687031e322b9c6ff921d199e42cc2c485fb148617bc4738a5111e604640218d5b14de1d3c02386db059614242598c5b093115e6245887d10962c8c4278a8b154a213457c818d1e3206cc573448b90fa213c00a884b0eb62134245861d16da23445608ac7151e2b2478c87cd0e0646042bc8a5918a644b424e85ef0db628ea33ec6430cda058431394db0132186c32fc5db0bfe165a245c87d109e212c0c6884d16da23445608ac7151e3c642bc81b38e6a3432009c87d0c8619b431886270916052c06980130b0e1a8c35485ff03650636425818d109e0054426865f15f22c8c584886b2671197e0c6884f002a21344688ac70ce2197c43e879d0fb644b437f871b104a16242bc463b8f3a190c2ac95428a771f6c3ce906d07da263c45692310b0e2e7c39b863a831b212c3ad884d031a365c29d92dd0cbe3cb45528b5b1579197e42688d1158e19c4564884f0e06194e00a912c8a770634426884f002a14ec57c8b2316124a84596453b909e2db40c6853b0eb62134468861d158e2a3c56491810ca6193c52c418d90fa14ec3ad884d0cbe3cac96e818d16463cb45848aa5166a2f9c55e418d8e6a162442688d1253e2b0c547884f002a29d461690950ca607c451d86430dea184432486ad031a450a32fc53b10fa1cd42c4875b109a213c5b68c9716f200ec318865316463cb45528b350d620b7c44a91e08ca7234430e889115822b1c547858f0d6234c2327c87d0e9e1624321863112ce1924337803b0596316c41692311855192635186a929be189a31cc5dd0722069c35586ad11523772318c643132114ee426884f002a024c2bc853b002a1d6c46890b5158d18a69088421110118162f183430c0a124c48a85fc8c3f0d1448a8ebe8c3719b42e945c98bf61bfc1c684bb23f116ce2d987a90b91184e39e8f168b4f13dc28b858d0722169a301c66f0075176625d90a5056a3dd22e8c01f05f9173e3588b70813b09ac04e45cd907e171a2e4c64302c216cc3368627040214941eb826b02a200ec069839d0572505a2e3cf77092516d6357902d094e202a2d9c98f0cda0584313851d029601b22d6c673007516ae4498794860f163c240863082e325a40b840398e624d6401c82b9060d058633681608b4f2e4c249459daa8a02947f9457f921244b22bdc76f225915de3668cc11e75119e17184668277226409d8cb88ad33aec2fe45598a3a018c03cc07902a21dc22a4c5952455100e573815316450d16012835108050afe1a2802484cf22643ca401380da48c41338013073a19b415f85290c4515165298a8115064754538453b806a2c8a251c4a30cbe38a2296cae70e362c8a038c7031645004e1338c1b00e2004a28fc15b02ed08ee28f823a855f0abc71c451b947a0d4455f450f95a60d3c5374335866a2d442f1450191c240b422444eb8362182c4c2422d8c0e0f2c91a8f53045913a620781b129ea182c7dc898505a61ff4a5e44a58426173ca7a41838f0e1ac426286c9050244b40e18a6f0bca17a416a8ae714a21d3c83a417f830605fa24bc2150b590e56a928b3481b7036c2d34349977e13da199c5c1115e1d6c8d384d0861f06d40cf830905071974a6d427389ee098e6df853083c701ac71f41b58eba01ac32984f704e611244258437036a1cdc39a85fd037b38fc29841b590960a0c13984490c86194c27b858f0c5e06f434885890a6205ec0da8262837b212c14181e309a209cc224898f0f66194c321882f104a0b4c3e085e3037a0b1c15a81b4837b22bc28b873303790a0e42581e30a4222bc3ad86430ca613dc2c7888f0eba21b442041e384e6190c32984f70b1e223c457875d1096213c43684f305061d6c0f142ad8dfe1cdc6ca85fc8507263c3d9884b0cae48c42248653050604842fe86a105a21cdc222882f0ff21a440da8139073d0a4629d87f913a90a0e39a8589154220bc14186c284e7263c3d982730b121e4c2fe884b086e1d74035884f052109ce329875d00d6212c13440bb889202ec13942979b7e4c9a139c84b033f14c421b87050eba01ac35b86c7109a05ea05dc449033e124c21d889b100e1d74035800b0b1217f405d82730f5625ec20f8437035e35b40eb8f950cba17742fd84f70a2e16346c584ab11be25445c9927900e90a4666c84f284e7002c2fe8e11109613cc66c8436817711240cf800b009216243e68861115e1d740358643131e557478382d30f6654b4417884b0dfe10dc05d869d04e620141598b8f052d09ce21b875d00d615b406f850081771624447845d07e62ff401d8ecb0bf602ea0cfc88f0d6e09cc298819f042509ce35b888f052225dc09285fd109a13dc0d8819f115a09cc3d588210b0210dc4e08b1e833f213427b81b10c8647342c7835f06d617040cf84f284e71aa413986ac8523213427b81b10f62195c7dd8e1129c217fc27984d12326145a139c65d0bfe) (ReplayFast.packedGroup 6 0x4c43e85cb036a03c42ee81390ea6238408e816d09a2085c32e86610d46145c2c4818482db0094262813911c211243a980f1109a004c43e889b244a05b42108531107e067c8c1416d90fa004c01284c50272047407885dd0b9606d442684f70a2e0e442ef85310b121a8c3568639035a18644bd80870ade063c456411d91c2172c0da884d09ee06fc08e84d0827303c401284c510fa172c0da884d0026226c09c84d104fe359441f884f196613cc2fe816d244909fe2ee84f70a2e0e442ef85310b121cd435681a7035a450c4bd8824827301ac27b889b1096213c912886d09e603dc28b85df0a62162439a8c9716f218e401d40f1804a13142e5887d036a01ac42684f70bc603c426881390ea6112447081bf042e1974330851729b60a5c29842178776172a0dfc5cb08921adc470888f00d6213c27981bf232e05820dfc2e108921adc44787dc8273009407884d110fa172c42684f70026226c09c858f037e085c9128d650a6205b423f85fd1966171a10bc025109a13dc2c78733264e0b8444b41bf804a2c4209cc02509a2131443e85cb036a213c2bc802510fa212c21b884f09e6004c1a2816d0bf903c601284c510fa172c0da806b109a13dc009889b1096489443680f10ea61124470811d027210848df8530833f12749344139909e13cc44d92250b96223c0da806b0a2e19848168531027222b491891111172035c1f98323065207c466b8cd90dfe17f411b8c5a8273145c33085cb111e229c88888b901ae0fcc194839d037e0aba08ec44911364894425830f031a122c3188531115a161c1c5902d0a2e19b4314927f0d5103c6012887d109e13cc425886d1136489426285cb036a01ac42684f7002603dc09c80f10bfa22b491886890dfe365207bc6df1aca14c4148849312e2324c2fe86a10dfe067c13f87f881e3229c3d9884b01ee213c279886d11364894035884d0a2e04e42fe8e33093a365437f8ce90de6372c3f286c2804b004c426884f109600945918ad315f22a2c07885e10bde04745848a51157a2454a9540f181e200944258b2310d6213c63540259096213c009884d0506085c2f585ef07ae04744688ac715922a9c53a80250ce228ec357870305c2245452c81cf09af4e54365411d90fa03c43ce811d013b263c454809c823b1e749df85dd109a04721ecc771031d0f5e43e80f11096213c009853b243e2e5c39a82c314ee2b6c55f8f0314b5085e425884f07ae21f400980f1109e487c5cb8ebf1b450476456923107b2161c7f486ad0d46069c15a8771031e024a078c84b042e213457c8ad3002621f459184d7165a143c2ee85e10bd62c24573811d157a213c4b580f11515143e10b8b2309ae2cb4427896b1981135e10b884d15f2004c43e88c7127a143c234912c82bb1e044bd86c702ba008a234c5e10bd62c246b28ae6842f212c009887d100e213410b846911a225e45608acb158e2b245538703109e29d40128ea9199e404c787912d19be239c2f788f3125628ec02184d714b2073c1194469842e004c43e884d109e23445608ac7159200942348cc10bba17ac08e8abe884317ec08ec91d0b12290c01d84210a321ab408e897b114e379a28cc98f11524d1224cc58f0c6a4e4223cc62f131e04dc2d1827b08f2007a03dc09300f62bba245c643031a550a234c67119810f5e4688ac715920094660438b87661a22187c643031a22b491885870c621924337811d0075085e43e8013042e0c3c96e884d109e23445608acb158e29d4553858f0d620b848f04217861e213c3218579071619b40b091350c4e11bca6e85db07ea03fc10b438b861e213c3218579109a0d1475f88d114b22b1c338913c868b190c39b820f21f61be48a1846f08d10c3e427828301e62344563830f1aca1262187c84f01e621343388139227a296209cd0fb0272108c8a141398e6e43ec1078e9f22861be41948873027210c45c88ff5131e2122079c32b068a3afc60780f312710a0e42688d11581067e39b820f21e627a207bc84f109a190c318914321f6063445683d7246203dca2f85870d124e7c10b863d0dde327c38c85190aa10636318864312f6229c0a584ef0c06189a009c87d0eb6063426287910026212c2e0884f09e60b7c42684f7086e059422486af033e13442d58ec50b82213c27982df0cfa1f720cfc4370d5e213c27982df0c7622445de4165909e13cc3ce85e30fb614ec3bc84d10b56095c1d4838a8027212c0c685cb0b8213142f1887d00261124470828309a20594187851682cb134444781b50b820594199819f092619742c4944c8507063422484c5111e21f40da87910eb6122c28b819f050622e2245c18d0b82131421b91810bfa223c3c8875b033e22e4330864e8027063443684c50b96223c42684f70eb621f400985210916145c5de861c891714844478cec8027063443684c50b96223c2e08791109a13dc2f1875b10fa213c279801505be122c28b8bbd0025122e42784f305be10dc43685cb111e01ac156890b03e21bd43e0914311721984318418d90fa21340c6848b109e005432f884b0d2a2b4c5968a8b16461a4455e80f19d7603c4537469196461c0c57c912d1c3e17bc573869114a11a5643e818d0cbe122c42780150f3a21344688ac1158e2a3c5648a750e060b7c78c8abf0b1244b42f78a3b0d223cac6da8a590e9e))) (q (q (ReplayFast.packedGroup 6 0x1a8c29e846e837f17740088093037e0e4210bc84d060a2bcc51685eb050e2b82012c84b004905965cd8a6e81470dd405140bd90ca394c719402580220094427821702ca2a2c05e80e9225902f605e802482cb00940b280bc830f00441e8840f014e420c456835d054e061a0b2c8cf0022085c4278a8502ca44b20b6c16d0e9509fe008864302c219b410086270a3a14947cf82678b2e3f72128c8910b6616aa05ec217017908de39e8d0c842f172442341898022190c0b0866d040214747ba858b12ee26c2074c9f5069603a45284165869607ec52580e9836245ec4404025909a0044012838d109e03a457c8b3b16122c8c5968a8b02ca44b44fa834b143e2944733803b0b6a2b9c087857d114a3e420b2c189151503a60b28025119e0044074884f163a2c0c5428b27198207ec1a58a1f1496399c01d82011c66444497480d724c50806321838483ab0e343294165804a00440b28b0916462cb40ea902d15ce213c5458cc113ea0d2c1008a50831337fc5524165804a21340c4884f119e3a746cb838d00222c7498b8b03150a2c9c0b281fb0696292c5b18ae1040318440dfc2b7021d062601280e9871a02f64278652804b004442780bd004a2cec5848a8b031203a419589f50696083c3098cb514a2106488f81b1277641542b5855f1f361aa44f0898e83132cec59187151516213457c8b350d621e0c896832b13ea0d2c1078a510d8e142c2e781890c5e2572012c0bd109e21340088025037e0804467832b015a2bcc5818a850cc207ec1078cb508324aec82a4201817a06fc427884d119e004458e8a85040207ec1a5955d131e3c9452541bf909a02f40df88cf00222bcc70f81050eae2b820c3ce2b12d105960b28b2e804b02f44278025030e085c0df41878c86004404e818703f62db210bc0bd004a190c427884d119e08061958af3262e2a1459781fb06961ac41078a4b0312211c17b8ae08313004439e88a1008e043c12887b8804b06fc05e884d119e00920c3c35d041e20d465a8a1f20aa447c5c88200804b190c98b8165165e02749dd8025225905960088165030e0d7408240bd909e005405e80e9167502f642680bd0c861964008955d0c5e213c00a8189145e44b20c4c18912d20054467801115e62c0c5428d0b14960f9c0824189831206fe4678b1c831306144678a85184e2cba04ec09d002106162c78e46817b02f44278015119e03a64b28b22817b03a44278015109a004459d8b1d153e4c5c54282df02ca2cbc896888d06e205b405e9263032e50d20b6c01107a2104c456839f028625a204ec673013a189c491814512d105964478d5881d3213c00a81be817b2cec54f8ab7160643bc525401190960042048c53f0a4d004e472891112a603a415040118026213c5b6884d002213dc21b816d084a5494971816509a24b741c6886d05c21f7400992e300d60594a9284f5274a213427b867722a202f42b18c93012249d20b6c0130482213400884f70b1e10dc4278b6d0b820b7c0b692c1208211243df82671a5905b600982410022172c44a886d109e2db42e082df109a13dc2c78b53002221b4035884f0026090442684f7086e2db43e88615079205b433b912110b617dc72c8531108e324a0b6c4d10b962254436858f0dfa3642008c013109e2db442682bf002254940b2838d225a06240b64011802217740098f93030a004410b884f0bba2db415f884d01260e440b68589046e0e8ca9185e117d908de8308012842f1774009884d038e48240b6c67102da17849364011830a213c0098b6d057e004400e821680230614427801316da0afc11b867718764484008827f079210bc89f818b225a301c980427f802608dc0c2884f16da0afc0ec8216846f0614427801316da0afc11b81c70aee44b437f92272602011c30885891b4a0dcc1d191e5010a10ba11bc2bf042f0e34896418580261f4430a84f9030a177410b86772242004442d85f7085e39642ad4217830a213c0098615042e1784960870116da0afc4268671040a2bf41d48a01065a168452f868d0da5085e009884d1582085c42d90e6842f213456080130c2a024c873868d028d06fe423912c830b004c0df92c10c2a213c5b682bf030a1a340a3857a830b2db415f8185158e25945664185830a09048ba88db0b1e4b746ac8b2e837f21345768ac1002618544278b6d057e439c89e868d14b9067e8d98530831f3c2429841898bba004c4268c3b22a202f4008842d107e15f43254185958e236c58e4179a26e2a3a0b6caf311b62b020b2c4f50fa21fdc4a241398386363a08ec1f12371040639a84bb0ded03c6358878b23b102763268100804b1bfc624888c8027213443e8013004a178c26284f701e2212c427843709e6047404e84d105c20ea409c8ebb0bfa24541ff4139909e13cc26882e10b56112435787dc813b21f401284c501e204743a9884b0f3a213427b8013277e027445692310b0e059428b81390bbe18e41ec853082cb22b4918858708420ad489a838b0d5249fc49484310312426c1918237105d027643e80f10f3a027209cc5170f3a4efc31d811d0892213c279884d0bc622b41d392310b0e2cfc0c787c10ee205e409c8611068104e627b84931f46145c33088910bf20b9417188b907fa265c719411d909e13cc2f1853b09a20fe4170816481e3213401284c50bc6) (ReplayFast.packedGroup 6 0xf440b6845b0fde0fcc4ac40818072009428b84c50a62177c2c6801106ea06c42e085f90b3e134420281a30102548422d83e705924e8c1de88a5239210e2040c01112ee476c29789af0d9d00ae01285c1109e0054008896f098a13cc21b803901ca058403585cb10da0204426801b911e145c24980e105be13dc1c880b90b1a405c3b3817f080a00ac00d82fb04fa07aa0b0c493109e170400a801112de131401c851706e202140b68b7c81cb009428b849300e7213427b817b200100e60728161031e0944072801100e61d6c1b68038831f039400882d5166e05d43a987371862063a128c0e5015a10dc419801102c201cc3ad836d1862213403588470a62324c27b416180221d4c091c0550f7d0396427884b01c90416980912c81cb0394091884d0209048e00881b107f60dd42ff91cd1f76248a082c0e50022002c091817502c20d14082417580a20042082c1050989058612880e50022002c09182d502ea0d741718287056e190c0b086270132176c50f82e522d20aec01d42b782ea004409180e50016094405d883f060e2bb457782b719810c1e00882d506ba02ec005813e85cb00441e88242827f4c046cb883f225a30fc172813f1632291453f92af15b504fe4038221027e29dc5408bc319ae070c0f8808c827f20fc183901309320d2c4738a3d027e1552172c2e5150505d609180e50022002c12881750177004405d85ca84a30394008800b02460c8c128434595162b9c52892af16590c8e008879d05aa0d7450f82870ee2307c01d42878352106422f42518022001c0bad301107e194a09bc58f17e5048e42680e502ea004416a87370016063c00a8123107e04dc576803515a904de008807304a204dc59141678e6e059c616425181ca0044005812305aa1cdc0c7801500e604dc0ddce1f15cd05d600883fb06ea05d209bc1230022039416a87370016063c00a92391d3e256c15a803b03522e8c26c81bf03762a645228a7f017208f41618405026e13c420f83e8847b00441e88237932a11720b3d0a703e2059a0dfc0110352190c31384f1028a25ea0ddc8910b1e06ec0df8a7717e62a420dfc0151c3d06ee35880db95be11fc06d41238022039416a87370016048c0c7c35d1966012c6444123802a048c2e04167838601fa091c01100e6131407292390b9606d439b82d51d3e256c15a803b03521aa42788587083e229c99f86f5037613440f887a281cb213c4258123031e06fc0088237036203942ff83e72af225dc1f093bb02cd06fe0128123109a13dc0c7823709e6062441c858f0b99063e0088123004a213427b8105098a094421b84f30892063c1ae8a1f014e134473c858f0c860274100803a831f009421b84490d5e04142628123109a13dc12884f30b821ae413f4123804a2c3409180250b9610dc2cf81bf1862063a0dfc123004a041426285cb111e020421b859f031e17ec14384bb1eea17642eb865d056a19d42cb85f7212e0cca091c0250b9610dc2cf884d09ee048c78485310bf608f2091c025109a13dc2248105098a172c447886d086e13cc2cf85c105be2f3c24e8f090a622ef43368e56820b0044279824110960d0402a8429086e172c2e0881109ed0096427884b004a00445b681bf03f6048c02a8687109a0e440824123804a2db40df81fb002225bc0918b1d153e29a459382df03f2075489e884d0609075661d83f3209d048e008802512de0d040df8b6d048222bc191884d03aa3cb410282df25f62254ab785e102450c8e0128341002225bc61d867722420754640913f0bba37520dfc011004a494c012884d06460d040ea85dd1f2606fa1a0c01106530d348449570864700944b78010824f447c093430f89c2148c32d42f7a23e277217ac011081e420a172c34b14910ade51f834b14f1085e0558a7c80ef18bc31340259096085c0128011109a2be42f785e114a22c248e08217004a213457c85e1161200442f78a510bd62b9c2768a8b03622cec59187150bba043c15b8a43023201dcaae898f114a0b14996845c80ef00445218119010606c417b8a6f11421a9c4bb89230cda1e044b484411b2a1abc59684bb1e464eec751811b0a3e01da15bc217004a17744268af90bde29442f58ae7021e29bc2f08b09002213b45458b231676286459a410f80220dd4023810f05ea0ada10bc84b042d0a8657985eb15c1085e10b80250022213415091c105c90c062ee8391107e247403742e5919e28b211ec2e300220d7414b86a30cae08f480d911e85c7004450f82b4852f00441ae857d0b060a5a157c53510f10a5e88f823c842f085c01282af052e0b8c46782e485ef05b433a8ecb06021a9a172c84d153e2c9c5348af30bd62b84521816d0a6e0b0a171c297004a233c008884d0bba2bcc51685eb06ea2b8402382f5021d0a5e10b8297119e2c7454f8b2f164e46045344297909a009446785dd00222bcc51685eb056e043c5704217804a085c14b82af119e177400881ab109a2bcc51685eb0362046457087f109764a34751940b10ba0aa43bc805b08b90abe42682a1804a233c182424f82da1fbc2be9203049d0a5e10b8025109a213c4678015111a2c7454f8b2f14d22bcc54286b1039e0b7c26b416d802226547209083131e05b2148c011109a17740498391008e043c1ba82f4842f009446782168507190c0b0866d0c36)) (q (ReplayFast.packedGroup 6 0x6c40148a6314aa21e452e835f239a084c70f8a5a8053004408b81b1001600a453f8a9915da07ec1af91cd0426440c56d40298022045c0d8800b0e3a00a41e893b101e207ec09f912d152617742f582050232290c548413f86be090a078c01114e20d7c07540298022045c0d8800b00522bc45418a9d03f60d7c8e682131c3e2b7a014c71d0022045c0d8800b02fe0cac00a81fb23ae473453c8a73027e084c2c78a7708fe068c735847f0022084c0d882ed05de399c01d85810d52159c358801101e2333c365815d0052248c231915c82ff00440d8913d0bba04fc0bf8a9306be475c8e682130d4e0ad4049417f807217ac2f0917505c22aa4a9f816186be0c5209fc011036229c453c835f0bd647341098a76822f22440058011055e045c5318a6714aa297451986b10b1e17bc8f09517139a0bd46608a65027e1bfc3b782ff09ca325c4bd8143007504fe00582491465045e00582af022e2c6c57881611491045e08b800b055e04fc51f8a35148a28e41708038827f002c1578049027e29fc576858f0bde02e403d8e690ede1bec57e8e33093a33cc030413f80160abc024871d021e44f42ee83910bde1bec9bc8aef0d62337c365849d08e64da208bc01107a2002c157813f147e291451b871d05ea44b421f83010b12045a09fc00b055e04fc54c8a9302c31c74124413f8016004420789cd05ea04fc53f8aed02c2162473486ff244e2de417f86fb1c7243fc219416195da002c3b78e68827f0bd400883d100160abc0878589227a0c0408bd3b108aa06bc4bd410f80160abc41f913c820b2254332401b8036167a015c02b0b95036e2a28a8a80f7489c43d4039839e1c7435884d7225900ae22486b70691006e7cb85ca8017004401c800b0e6625bc378400b9096006c01c80110056002c03d884f002a036c28b8b09109a25bc08b40db80f6006c008800b005600e400a80db020a043c0e3884d12de45d409f81178126045a09fc4370b9639ac27b410f802a100c26241058022002c0038d4b0aca043c1a240db80f6006c01580390482053c06d813f15162134796810480f7006c015817f2a4a0c8c6cb8161109e00e403d8b088007198c0014161909a063a08bd30110f5041659a86b1154a0b7c26292dd23c101ee00d811725ba165407c88408057006c01c8011115e00ac03d800b021e21144278015020a213427d813f02c206140c68afd19822bfa0b0c01105aa1cdc74f82ff02c222941ad418d8cc22114650413f80220f440c680e2820b01ec00d8011001622bc087884f002a00e4422802b020a2bf401a8ad6820b04143308595027e4b7400d8011001600e4457807b021e21148ba884121221ac44be4105803622bc03d810f0022002c01582d50072213c321884d002a13ec08287371d3e0d6c01d81718ce606fa087c10f00210416049810482c300441e8823d132a378401d413f80f6004400d884f002a48e4015803900160a4408240db80221e7432180e3127e02741f1877102e101ee015801100360b5401c835d109a045c0b092dd02fe365c00593010126063c0c2807b01b62c6457f8add0cc209440ff81a1027d094612d801081b721340158161003605fc01c80110016063c03d818501264c046cb835d115e094481881a10f9a361412d80da84a321340158161003605fc01c80110016063c03d818501264c046cb811725ba0d741288afd155a2b5c73c8a7b04b70f7c9814251909a00ac0b0801b02fe00e4008800b031e045c96e835d0cc2213c0ffc07b05aa04fc3b188b8831f004416a835d050e002c01c8643143e00ec2c0866f0ee905fe437801082c30c8c00d411780220d741e8840f12e500ae008801b0072145c00385cb10da223c42684f70b1a00ac2e0884f0725043e0d8831d024901ce81b84928057006c008835d00563374224402b8022006c00386df0175006e425801a803f124c42289a880370094008801b003e494c262401f909a009401c8517086e167c01584490f8e007c035902d0a62172c447801100360d7418686af071a088414b80a709a201cc3218f911a9a1d9c255825d04b6169c0ff883a80e72c4c1a4401f8072009428b859f005611243e3801100360d7421b838d014e16ac50481f1190a0fcc88f88b90cc2080200dc025086e00ac1c680390a2e01cc03585cb0036131442680250b82213c27982df002a090444a859f08921f0c35785f9002213dc6a687670d8e12ac2548257090238344dd9013003e0bec1c4908509a1006e42680250072145c03984370b3e00ac22485cb0f8640b429886af021e172c0358039109e17042798015003501ce0128073109a00e40128437005602042e0884f002a043c42784f305be145c249839101c2437c100816d21de1342040c0250892145c2cf853111da01ce1a084c4805700440158757004a00ac4238073022e0044298820f06ba25bc26280390a2e213427b85df190a399c88f9055224a0802039c0250072124c42784f300e6145a015c02b0102043e308810e810300944238081022f01ac436884d01cb045c21b4081908e004401583750362009421b884d02f602043218201013a00ec164846108be016c9964081804a00e428b8011109a13dc42784f30b820b7c4b784c51122496c01c80250a2e00444b784c50cc214c442684f70bbe0dd40d8884f09e6170416f80150102) (q (ReplayFast.packedGroup 6 0x1704007858d0a2e062413f400f804a08040b684d105c20d0426285ab001617f42cf8a1b0892003c3c08d950d661ad417081cf1f02072c2e8400f8c8602749dd8201007605b400889232842003a057c2010c86027401d8011223e02bc1af94f505520c82057c201004a05b426882e1001617f40e780af09ed00a600d8007004a0d0426284f70b1e224401484d102da02ec4c788a504d6530205dc01107a2009421b84f30016061c45685c112d21ea416f8a1b035e358c22483830176184412740bb82da1fbc00883d1115a25a40d7800b0f52358c2048617176a157c4d84029800e009400d8341098a224427b858f086e13cc00585fd111a167c1708029131e229413d80e30bba02ec2e08a1b089203dc06d80f10a2d036e17083871122073c33080db0d6a1acc7c085d081ef17744c780112aba002c1c8883f07062d9434984df056902ee4c780112aba009400585fd039e02f418080bb058a463a071c8a5131e0b84005802506821314448858f0bfa073c2cf8d1d092602f42e08a1b0892038c28b85ff01e306ac26c80eb8fe25082071c3871122163c00585fd0cc2036c35a8f8108f1036e6ca8809066502f600888a52aba002c0d8835f08c2116c15394c1223d00a6003802509e60b841c3801b0682131444884f70b1e004421b800b0bfa073c014805b0f4e25a43d481af1ac602f42ee8a9719061ab42be80bb0b820e0c50d80e308923c8c25d9243056a046ca0581771732056c29340bb817613da05ec011003600a44b481af00b6002c00387a91ac607bc01284f305c20e1c1a084c5112213dc2c784370bfa036c2e083831436112405e85ff152e320c79184bb24860ad408d940b1da605dc0ad943c817b0094262800b0a2e038c20480bc81c700440058f910c2215f4641861901060b6478540db85c213dc0e780bb86be02be68e84928053001c01284f305c210dc00585fd039e03c200dc007004a10dc279800b003617f2003c011001600a46a5879d000e038c075810101ee298c5298a5d017618bcaae898f01b639a41698a331ffe11749968439021e3c2c52f94e3015e4f2a05dc0bb002103de00880290202352c00380eb0f3a03dc53f8aed026e55744c78e6905a629147ff845d265a043c99c8afc826f004408080bb800e46b405d41018022001c00586ff172e489a075c00b03f603ac54540f78052004400380e30f3a352c0058b6d01ee55744c782d31ffe118422e932d01b64e8c21c838309b23c2ca7180932279036e008898f05a655743ce8fff08ba036c1d884190d361dc44d640f781c60b0c17081cf0f3a03c668188ac81c700443ce94e102da263c3ef920281b700441d886ab0b02447a05dc79d002222b449185871f761a8c0d48c5508a6252401d40399ffe1172014c029086e21b42e5806b09ee13cc00585fd002202ec26281b500720d1c2498213033d02ee00585fd002225bc14284488073172c035800b0bfa004405d81b5007213441e894e1083e25ec0d793b101b63654156871f0de61bd429884b9132a409206dc01107a225ec0d793b1083e01ac20789cd05ea03dc4e98193037238e201cc1cf05c23bcc68e85310426124a014c00b005200e40b880f101b621e489640db805200e4120800b01b6053c5b68b3503f62f2c080878101c503c637f92271a6a1dba06dc02901d605c401c86430022036c58d810101c603c44bd8a99035e47541fa8b1900760b3422e8da316f504060b8800b0022229c89686ff244e450c5e440f18c860044071841f12f606bc1fa911f08ba274c16685ac81d7002c008832b03f603aa06dd13d0073190c00885dd05060e4410980928053002c008802916da07ec078803914de29740ba896f01b6297a078c00b00522db40fd801115da2c8c0ba896f15fa036e2f0807a8073002c0148b6d03f6004406d8039166a05d44b792fb00f500e616f800b03f6004444a86b100722be40ba896f1e5a369c57740db80162db40fd80f101b60e5454e40f180222be49618a9281b71c74008912d0bde178406d817f038e2a948e08b0881b728dca928a508053002c448802901b6298c5338a5314ba1ac409b40db80520c3400a80110016036c53f8b1b15da03c455883d1027e06c49d8810f15fa178403d81010af504fe00883d1061a00540058383148a4cdc2f7807b022e16043f289ad0cba19d457e80e12361045e4ca803b0352116a078c00b080a475458c80f102021dbc7548ada8203184408040f1801601245228e690dfe1dbc2c48d8904ea2bf206dc029061a005400880f10362036c1c383d127622db4087811725f644f208bc2df039e1c74008843b11361ac401c89811b2a1e240af410f802206c42ff84d9056a160476589ac81b7004401480f103620c3400a889101b62ad4202913d0bba25b4a7181d70cba53ba06dc30d22ea004407881b1002a002c06d81cf00722aac8ea8aef227a1774080804d012b05f404a82fc820300440d882130b121cd40eb898f083e3d1206dc30d002a22bc53c8a7301b610148478c2d0bd617840f88a7714f60b6c08040f1861a0054457801100160e0c08b80f107a24cdc0878589227a17741c88a43056a00ec4d68b652a59045e578957b150503c618691750016012400a88af01e200e48358a3f23aa405c0878aef15d2162439a827481e329e451a85ef211d00a60058011022e) (ReplayFast.packedGroup 6 0x5dc24e85f30136001c38180ad0f9e2b942c492e70a261e0423992148137001c2dc80ad0e06282435789a111de24dc0b58ae5255e12845278717024a13ac8c28aa3074e48d41f988d31576026c50041898be6186a0bbc00b000e199c45c83f3081a3214551416b899e4b9c2328d388233001c24e803316561abc381809d296e181c2c492e7125a144a061c0e3247e4b9a059c6070ff6424c3b84095800e00cc04e9227012a030c08c82030d1623245968a6f0d5e33042ee816b161205dc095804d15ce4abc5288f85154a02cc26a8d5a82ef1f043b89049123a2a920b5c5e50bd22b9c528858929c6084c8fb87a11f621f043b890490332129455241538ee2209441385810311046612380948187025412388c9166a0a045374095800e00cc913809d15122cac5368b410d5e080c345809502a62aec0618cc1019a2b9408c8aa325de134c80140cd81c647dc32887a105a603347ff933f0ee1030e0038b2b0d5e29b45838cc101862a8c16f889c82a7001c536853719822a8c2ee80c3160e24743b881190257038c91f80cc8233001c0268ae51f0a477a066c5890802038a061c0070bca17a45728a4f017b538c10984a523ee447c3d082d312910256003868b04064dcc019809d000e2ccc5a08b2b14da489c8ea8aa3012a17cc55c849d1a820124527868515ca4da42398f50812b001c0058b3316822cac8ea8aa3260a02b45838ab9198252dc2f485bb149e22e41f984a48067001c0198b211192235c05e8b228067001c019809d2582080c34587db012a1fec2b288c903a62b940a98b06812b001c01992c104061a2c04e802f012a23245458a6f15ce30bc55e8b051612445489e85f1019a294204ac033258202740038a6d04061a2c5a0802f15ca013404a911501862aec3428a4f019b13ac08c40c3800e17cc89e85f1149e06c42758d251546445426c80830be61f6c432817d03e2035c06680a70256298429380c3130609bc3bd4095800e2b945828b06806700cc04a818d02ee1cdc0b5418d812a235c0198b6d013a05dc0e3818d208a2a9a0c6c1c7259600bc3b7912d031a086452f8c2f155906362f28a5b185e2aa204ac007006602540c6896f0ef9063600380ad013a071c9cb860f047216e411b9559031a35a40d5c1f110e106360e391750e6e31fc0f781f100fd02560038b3300662db404e8a6d129e02547cb8b38812b001c53681c7157651dc00387e3005e2b944068b07222a4ddc949402f8c0e00ba019c007013a080c345809511922a2c0c682d503561c6c5738607006506ae0c68737166a06ac573912d0bba17942f88b0914a206c461283970cf20c620d5c1a30307060c584418d966a29bc49e90d8823348d40dc4095800e1a2c10180ad013a2d0475b809510de2a8c08c871b10ea2b940d181a102362c1c31f84cb149d046600382030d1621bc04e8119225a063457285f1149e04940d88c2507ca0ac20c6c007013a068c08d8379160d046600382d50e6e405497384450fce2b9489685dd0bca17c45838119149d02560038b4115121a2c101809d26e6253c04a86c8805f1cd42c4818d035647dc14a828f105a450c0d4802e812b001c536878103562b94026912d0d0a17742f28a4f160e06c427591151f0a046455182cd257a0b7c04a8aba8473001c2148b06846f001c39b87e3104e05fc41282cb15ca16048f2871b101a00ec0ca8c03160d082e15a85d2840b094c053420181de08e20ffcefd157d074e2f981d283df001c55188690ec60c420ebc6a31f4a1a9c2608587035e12547d985b683a71cdca2487db1df2398c02f9283056a03ec2ea41cb8e6e1e0408587db202906fe122803a83471cdc303858928d655ac0d185d8837306c49d884d8836b53e415a41ab8e6a06342c48f4523ed068e5e980fb228506867ca878f0ff5067e2c0818f835e01920c6c7350c0e084c8498049228612146f18189859a00ea0c3cacf033505fe2c48735104905de4b7860082eb43642e541719d5e1ffa08dc7570236074a008c0110096083c49c841910e505b63a7814e82bf0b8416f84d1219a17020aec2d50ff60d74143808d041644a415a901a82b7046c973414f881e4b9c3fd82d506ba321435d828706b644a209fc2e1168d04de005884082370b541ba82bc821f16044a5410196da20c417081cd156103de0868bfd007501e60a5898300f103c60d891d71101038e2fd858929b61ab462a82b4819f18bc06740db8016496a05ec96f158d02ee3f1801d0e6a18442c48211105a209465f828f12fe1a8a057c8c90ac9029e33685d4813b001c2c240818cda3dd2032c3cf046d016e3ed87350b12378c5cf890f059a01b451581af1ada0fd42d6402982a200964c88ff51455004616a87371915002e0328007909e212c00380ad0052124c02d8025000e002c00887530d0e1efa02dc01112de001c3ad80ad0052124c39991c1002100a600380ad161a001c05684f3001617f46488436804b213c00380ad09e6004459b800b0bfa54943a98733109a359427b804d0a623e1414540079096001a00dc0012221003e3938e68800f213c42680110016001c01285fd09e6006c007832b002a0d1c24981b10052016c22040298022399c8e080bd014e009421b800b115a248c1f088a10812020407393bb01de47b2007c01b000e009421b84f709e6002c4468029015e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a01ec03309e6134428b8437013a1abc1ef8cd90bfa0b54059803d0a621e84253902d0dce22cc0f881030b821824003c4932a42001c8c243df806610dc13f84f309a21e041e8803d806610dc35784f30a2e4cbc17085f9013a0b540598531094e40b437387c1116a22cc0f8882b0ae6040c2e0817d0c1226ec06b849308ee182c60b803d09b5040e16a835d223e53d4046832708b20a1c081921287b3103c1ce419f8fb60b5439b916f105a067c4c143cd99b217f20c4c63f031100e68fb82d3079a00e204bc0330a2e165404e81d325ce025c24943d78c0e3a842c48f952126084c74a81af0ee201245358ba483af02742f9863f0cda020430d81d7014d02562f9863f0cda02543538627197a17521e8cc2f0bf90f2686c85fc877f50bc2e04333a932287ca7442b188fa1b2436388fd039211dc2cc8467026d001e00382b08017002c19943bd80162d5a09ec00b027908be003822e8777002c20e421f800e087a18bc007062d0ec6003862a872f001c4804395800e17b2050c00b0141081e005820684db002c1364053800e014a00cc00b00310e4e0058da68717002c29c4223800e088a1c4c00b1b210e1e003885886f3001c42b4373800e288a1b8c00718710db600384268693001c79c4345800e4f0a1a0c007291d0cb6003931a8647001c75b4321800e284a18ec00729350c660038942860f001c5054301800e205217fc00726950bf600389fc85f7001c4f342f5800e2792179c00b0fb90b9600389de85c7001c36a42db800e1df216cc0072609080e00382028597001ca0242c9800e4e3a162c00726690af600393f68577001c9c542b7800e509a157c007129d0aa6003868a8533001c6b442978016370a14ac007201d0a4600585908517001c4d04285800e2cca141c00b11710a060038aa284ff001c2a7427d800e2b4213ac007151109be0038a4e84d7001c57b425d800e2ce212dc0071655094e0038b4084a3001c572424f800e2c1a11ec00707dd08ce00387bc8457001c590421980161d9a0e0c00b0ec9043e00588a28203001c536409b800e2aea04ac09b00f2265433f809480871e643cb4033800e010c590803311aa2c72019c00700862c8419b800b0086043c00e80331b2e040412080ad0382366457e41c180a2043a0dcd2e7247e02ca0c4c07901360bcc03141838c7e17cc0c4866d0d4e1a8c7d28ea1035e160461a84c7142216da04dc09b00f20702087c00700862c844648b228137191c3cf8558812b148c3164043800e010c8fd8043013a00cc04a8b6d01361c0c056810f0372060c33b85f31806174c06b849d189e314c0f887c111aa28744618d53153d060e0dc810f012a010c04e803316da026c66088d5160651542f281b103062b820dcc007021e025402181b90cee40bc4f388d528b506e60878043006602545b6809b0d5e1c0c66088d514d251540e78687153e0b7c60e410f800e0254021809d00662db404d8703015a043c0dc8677176e17cc2e98963077d06e60038703160e20345728cc10bd2293c0d8818391621832087c00716da2ce45369373021d046600382e105be2aec0e68aa2821f001c0568f9716664b8c55181f90455010e04e8033012a2db404d801d0086043c085811908521abc3818cc10bba235c56181ff0bd216243a786c714760e8c23988888233007446b887f05022962087c043012a02740198b6d0136043c2148007160e33042ee85e50bd22b9452785890e9e011c9c68373105a32fc1688c94821f001c5368ad116da3aec55d81cd1546311c21e832c808702540198b6d008601440878c7f013633042ee884503620dd48c294cf129632fc2c08c10821f0074085809b00a251640e380ad04821654357870317b6002c73c4043800e02540198b6d0136010c63f8ae519824abc2ee8119149e2c1c0d891850cee043c3554043800e025400e8b330876201c04e803316da026c38188af015a29b49b98cc10bba23744aa895711ee24840218b070cee174c24e933124ae2a8c3e088c48087001c21d88070bca17a45728043149e08cc109827b23ed026e00389e5000e284ca21809b18fe461456e93011996291a04dc007003a2c94595828114c902560038905000e1a2c04d8a8b047a060c04a809d1982177410c8b0901862b9c9578a510e2e04948c281d3154a45d41d383f30371026e464809a84970d7488f8cf908b1091641584ad0b0e09c4244423d813600cc4648b2c847317cc4c18655035e0f3c0da86a6830702740c185f30066026c4648b2d0e062a2c6cb8095015a08e457392af14a21c5c092918503a62a941d383f3157a207c06b824b24b908e604e85f3046e11cc745420b8be6287c10542378b121fec6a28512830700cc04d88c9165a1c0c59a8183151508662f485e514a2056c57341d3824a13ac91a416b800e027430385890ff64b9c0ad85130b6e15b48078a110999026e003809504061a2c04d8007013a05ac0618ae500662cac54480070be64abc5278717024a461455183a707e60b7c0dcc81f01ae381492e418d813a030c16a835d0e2e05dc04680990386257c9008bc082ef17cc2e982b518aa45ea0b5c00700662cac5838cc10233001c2f485e5149e056c572409b800e2ccc0198b41260a1a2c1018b2b0e062a2404a809d1572127408c8189013617cc14c820a813702b43818a0903e2) (ReplayFast.packedGroup 6 0x21b4279813f0482010c019827f09e610dc003801d10da0c042248cd90bfa00f43bf85e30b96090404e807d0a621f3c2148517094e1b1c50086c9093e0e2c23b81d1039204ec058407d803a0c0413f80758e9e16243038da5197e1a8c317810e808713440ec83bc807b00cc003801d09e621b409f8241026e01445874007800e00cc26284f3086e09fc04e880700fa1b7c154808f044221bc02185c109a20b7c0cf80df03a6172c01e85170926038480b90df116a103420585e7175e1ca42868075128d010e019886f0b82046c0218516811f17f4017871f0a6101f600386ff006613142798437013a112435787050e0e14c42fe82a90ff64b9c0ad849300fa170416f808f09a206e4059952d012e0ef48fb8b6f137a265204bc2d50b12181c06e86a306b61862047c4f305be4b9c3c087fb0f8209fc1da84050506405c32e85171d42030c3178d5d0b9501f697387810ff60b5401984f304fe02741ae801f050e13443b883b50b9601f43178d5c80fb00cc04e801f09a21fec1ae82d5050e1dc42e58607019a0d6c033d1290205007e303814e800f001c15440139cea192a003c033098a13cc21b809d0406001c00980390a2e025c268807d0b82023c017804d003e06c4275812b246a019c1698a4d08ba4cfc4ca91430b0212b44168781130621b4156401f8a2e1654330801e825747dc0d884eb246a01b453092b90aad023e16f84d1086e09fc0e5819f03a6172c4368493202e1b2445a840d03a2072410c81eb0a1a2eba03ec033098a080c0038013012e134401c84f3086e0274437840f0bfa00bc298812b092600fc09e87db130e023c4cf82710b5e05644c1879f0ee652f403e8143045211c20acc1cf1dfe091209ec43702ea09fa047c7db07da47dc04789830f3e06bca5e86a70d5a050c2c08618811f103c122808f297a0e7c22989848257103c0d884eb06be0fc204bc0330072145c279843704fe025c2e083d1023700cc27990950926027408d816a812f00cc13f84f3086e21bc1e84039806613cc21b827f013a025c26880df0bfa05d42f99115132a08e401c906d056a04aa06fc09d222a26542f9886f03a6037c09585d523ee165c7fa40df8e6e0b5415a818318e5025e01984f3086e09fc1e88043806609fc04e85f30e6e21bc0d185c102fa219406b81f10baa01fc15a92df190e5562009c03309e610dc13f80970b960f2401984c5012e23842e5806b086e1124101800709e6027400985170cc2165406f84d10086074c2e084931e4214c4303816c81bf00cc28b8595086e1124357838909e5004e01984c5012e23842e5806b086e11243578203000e13cc13f85f9013a17cc00984d103a6124c06f85c105be04f48fb865504f605642988e350561056616a858925ce1d3c5138b6f07e62654827867503e2112c126413d813a17cc5f58995013a17cc0e980dd009600cc06f82d50b9610dc13f812b056a060c356813d02b22dbc119854d249a13ba0acc09d246a11442a68159249a0e920c1c58709cd04f62f981d302560ad43568455137e0e7416a8451011a070c680412b97d61a9c35181af0352161c01d92352aad037e105840f066612f4a1740dd83a617cc16a87fb0e9e536c1ad82b5132a0acc1ce822d0749010e35786c9050608640e881c9081a2a1c0f54013813a17cc01984370d5e004c06f8236802700cc13f84f319be127466b81f105c216e421b85f90a621f3c25080d90b8210140218e0d061204f4333801281b302742f982d50e2e0d7402585d3011a0ad433a84171eaa092c0f640cda9b616243fd874f0cba0ad42fa830905720efa04bc033086e11242628203000e09fc279809d012e17f40668c2f09a203742e0840f025603648548038825709fc2fe8c2f09a201342748afa81bb1abc510889f1b29036630385891f2a424c1098ea1035e012430c856b130639fc1eb40cd8be603642688239019a0ecc0a981a90cf2104c01c86a681b317cc2fe8437089209fc1da8a2119b217043c0891d0ee2054c09583b2812f00cc22484c50406001c13f82d501b2145c33080dd012e260c0d783cf08c20d74136837681bb001c01985170b2a10dc35784f30712134206cc20305aa02742f980d90472021c4ca82450ee23a6c01c90b8810f021c3ef84ac81b300cc04e8203018614c416a8449098a001c279843704fe17e426883b503061704021849309d60dd4a9091850312087c9d1859b0775010e43281fd0d5e1fb417080dd01b2254c23b86c71c6a010a0c4c03309a209fc27985c102fa035c1da809d018617cc16a8449086e06c427583751f4a4614368821f0cea260c1dd4183806602742f9843708921abc0bb891d093a1dc4373809583e20632003c03309e610dc13f80070b9602541e4803d806600f428b809d0c7e13cc13f82d50e6e21bc0d085c102d613444c8914321ca38b441682330b020a244ca9073007505ae16f873705aa10141888313202e07c406b849300fe182c27595210fc2497204ac033000e01ac279843708920f34003803311c200f404e863f012902ce01e809d0c7e3e5475092e702d606bc337848d00da26545b740958066112428b886d00d610dc3638b6308e605ac298403d813a075c0c14007813a18fc01984f3086e09fc04a8189070a145c268803d0892016c1e887db0066027416a873710de45bc48785c1212a)) (q (ReplayFast.packedGroup 6 0x16413f84d1000e00f4395813d01de19143db90e506f103be01e914300b21314003872b023a17048d7803b000e1cac4ad80ee823b0474432413da2861344262872b1dae145c93985c1212a047e249806580ca0aa202cc007007a016409a82a881f304e4395914301f2047c3228a2b0f6e04f40a5803a823f03e48a1811f028504ee10694e6823f025c39580ef8cde03ba07cd143026a1cac2c480f914564e9c16382d12ab6325c21a40f98b12047c024831f01f1047e93e921b0cde08ec104811e827304d404b872b10a204e433981510276264431686451f364dac3db86dd05c63be4594413b834e054433980850e561624308872f047e1a943db864114563fd4211813b0e9a14a431641398e56450c09c813d0076050c3228a2b0f6e052e16388268287450c395803b012e080439587b70f4a209a09ec135012e1cac2c0866f01de191451587b7274e0eac09dc28d0b7d03be077862282731624308872f01f3325c07c4135826a00a62098028826b1cac8a18135035e04e209ac72b228604d409cc7b7104a209c2c391ea826b19141e783f5053d04ae4ff92350249025e395866d12b6025c34180f902a226445a486450fb61e6c16b40f98e5610d456240978e5621444ad866d01023a7c01d8151132218b43228a2b26d61edca394059855201641298a8b157a0ed407c8007012e294442881de812f0164003803d04a62a2c55e872b10a2019457c8ae7220629bc0089185154a0fcc61681f11a6e01fa02cc057007a016415440918bfe081202cc00700b22324127809704a204ac137868502020044048412b9192001c02c803904d6025c12880d30237440c080410d86be06c41fa82f681a7026c17080070e56004409283a703de07c409c807e812f1cac2c48c9716f200ec0d486730d52191451587b71e89024614082bd1b1101962c494e3042619cc3228a2b22861b1202cc007007e2324003805905020204128872b10a209ac4ad866d2206040416a8e9f007613640d4826f1a760e9c22e8d9b032213045a440598e56256c336886f022a447c34181a901fe10cc0c3403f8e5645c485f403d807a0aa2012c79b00f20e6c9df87f9004a00ea01ec0390122112426284f300b2001c01e85cb11c2019435b85fd007e145c4ba84f70bfa00fc28b858d007a172c35b85890e82033c249804900ee17040698503093a025a069c48f090e48d4a5e83d902964f4c0694097881e033c1c885c50dd6035c85e407785be250201fc03d0b9613dc04b80770a6220fc2498713017200fc0898edb19ae035c2e081f1125d024602c8039000e02441548af9165a00f40328a6f0e224cec57c80971739024602b8091055103362c4836081230244464825a8123001c02c803d019a04344648090821b00e402c8007007a019406680cf0722232406ed3eb0201033ea7181b1042619bc3398a2b149a00ea01ec79b0736265401e8771132219041878a2a819b0164003809700ee232413792af04a101964ff874300ca48d432287b7026901de33681b1279a17fc35385870b0228ac91a89951f69016601c800700b22cb45458abd05522be42628253263e2b9c3a083b5012e2c242f0912d14021c4405c8a6f178e294416a81c320e9016601c800700b209fc2fc84f3089213dc26882e10552033429880dd0a2e16342ef84a720f20f1c03b85cb016a238435b89c504320a7412c89c308f6239a03bc4f70a2e16342798007019a14c42ef8449094e171406b89c90cba41e417088b7116601dc24984fb1a1618bc353819d035231a434c807480ef13dc29885df0b1a17e406785c11b6a26ec2fe84750e8646142d18075032201da067c1b1094e177c13f835f01be17f478e871301561ba467881f1019e447c19340df8e860b54143807481bb09fc27984d1076a0b8427b8449000e03742e5810d01be19b40d885ff1dca1a9c2e08a2b1b6a21945c382d30bfa07c41ba924a81bb13dc336800709e61344066827f076a0b8408680df000e1e6c22485ff1dca03742e0410d8cda09fc1da82e1080a170489a80df9936124a06ecdb50bfa1d0c80a8375043d03361708449012e03742e586b705e5016601c80cd00b2024c464825b207e094202cc0cd00720aa400388c9051609d412d826b01360bf406e82d9050a1adc787912d0e22040497387810f6e08640e0864504b2084c17f853300b103763a085890f3601d44ed81a90ce60b4c51586a8819b0aa40038097016700e446480b2812f19b4a6d80970c8a1eda04cc66d070a188c04c85250bb603fc78980fc8167096c13580b1a63e094204bc66d29b6276c1698a2a8123096c128824f05b21cec142408f8e221c3c52d407d84a22bd4127406585aa27fc91a8b4d0f6e06bc1fa806480eb1e6c0a9401782a215d400b8b4880871cac3ed90bf0f3611343bb89d905ba1b745ac8090807b01e498687790eee0b5c1d682710a460f3c0df403990a2001e04e803309e610dc0038039038e1344009896f0bc615a4009860f08521bf2009c6f10f7e17cc8a8891d021a106c2158012807300cc13f84c502ae001c3ad87530e66359401984c5086e0274008808f0071001e019843709e6001c01e85e30086071c2688569038e13442f1860f0b8206ac6dd4043806609fc01e877f000e007418084f3086e02742248cd90bfa010c38280750a61010e0198007003a) (ReplayFast.packedGroup 6 0x177c8ed837f10ca12bc14186bf05460012048c00701462324069827481130aa401c800f000e0094395801710de019404481a9083202cc27d8091017e271c1d890a90b0e152c35581b7032e10ca05fc1a91f7621240c994bc812302cc01c8007004a019443782c3017e094c0488a8a817f0044464825102021a1413740b3800e0094007803900ca022420c886f00921cac2c4831f0166010c310843301ce43fc1818fc3297902ce003802510de01940078039002e02cc04bc253012e2a2a059c2c3017e02cc13f40bf80920e44464824f1c6612741fb8391056d02ce27984931dd613da044c72b228649cc8d7939d09f600ec25f856b1b9e1a8c355882502de1eda032c86f03620d7c8eb8065010a110a032c72b228600ec37a939d0b02085425f8825298a1edc05f8f1c807b00f4464827505be0a0202bc253057a00f6464824f04de405c140400f801e0aa2008c4f3026a1342007c007004a005c428803d0102019400784f7092620fc3c6827e801f001c00b802510a200f40328081001e094c5458af915ce29447758e69157a1c9c5b08a6e801f015c003803d01022144395895b002226545b080b3119209441358101001e09ba041c0ff08660532008c007007a020442888c904a209ac04d806504de440c0808011057a059c140406581061cac4ad84d8807b1cac4ad9143007604541cc8b7b0ae23b5cac286f516f20b3474f94d90b0e01343db832d01120e0c2ff8c5102c500961548065089213140128017000e00f428b8661007213dc514810d84fe13dc319851709e60e3c3a085890892131410994e3036204ac09c8413032604f42e5806b11c254b435b88250b36043209ec4130e821e6c98681e70dba123c24384468273538c10987410a2e1314330844900ea18642e5806b11c22c5c35b87b70b3605a414183f3021b0e8412b8218807b019422484c509e609fc0128017000e00f401c84f7021a124c41f8a14825b42c413f410d807a14c40af90cd025617042fe8db50e263b6c1f985cb01661e6c9df821c80cb019415440cd8e82162430880cd0db6011c1b1856d0e4a1a0403681ad0789037616f813680cb009400b800700ca2cb454580dd161204345b08a6f0e22214408ed33915f104365848b2d021a2bd4573410d84a6214457c863329ca094c4288af90c661d042c48b0929c604ac30c856b28fe00b206ec065165a001c00b8025007a0472059c679035217fc07a93cd0d4e066c2c38169076101960598025002e2324003803d10a20bf412d80dd13fe4b9c09582d5246a1edc0d7846108ba0d741f982ba807b02043a0803d00ca04340248315016248d42278546821b00f42fd88510e8216242838725096e0ec401d82cd031d02c6a7181b127620ad2032c03d0bf621444ff82d50ff60ec40d78ecb031d0096154806509a213cc22484c5004a005c00380b10a62043428b89a3167904360d482e10892131433c8851026a17fc9e680f502721a9c2c382d50da20ec2058c1a909a209fc27982e1089202140038851010213dc28b86331a16124c10994e3019a08bc0cb81990bfa220c2e0835f1e3a116c0b9823c80cb0aa40128017000e01945968a8b023a094c59680850b1221440408af9161218cc2f08d0b225a29443888611074629ba032c06500ad02060d4858900b10196012800710a2232412d826b0162214446481a90b12016417e824f04d6096c032862f010233c4685879b015609bc973861129c604040cb93ed025a0d7c14040658352162402c824f0e8209ac1098ffb0d52019413781990f3640041b384730092140c36e92170a21016633c85fb0d55009601284d10552001c00b84f3021a14c41708449098a00e427b89a30a2e04d409c874300b104e62fe804d11063e142e0413589ee12c413f411f80d6043a086c2e10e822144154805980ea00aa012c02500b2096c128803901f1016601280071192047a012c0070e822144012805904ea020403a82a88103026c170808104a501661238025000e21443a080590c5e005c4648b2d16122be468585e10552294489694e30e2218646578a6e804b001c02c862f021a2a2c55e82a904a60ed44288af9140202e4528810f29c61e0401282b4821b001c02c862f002e232413a82a910a209ac2c7825b0e82162403a810d10ea1c442d185a5020211cc05c83eb04dd0436142825b1cd2337c137849d02c21b6c164405980b2001c086811f965a0476573931f1efd043602c80b281f34c7c13540598552016400388510e8201d4109806501df015c545406580ca094c04bcabd01233ac4528406580ca0b84464808184b6093c13582850d6e036a032c8c90135016600382a9007b17ec2c48ffb0d4606bc15a87b7004b0b344ed4017800e00f4395805909e613140328097026a04e407c85170bc6124c3398bd70b82009400b406580b213cc003803d00ca18bc1bc827f09a20ed401f80b5021d0196077867300b2134426284f304fe019424980810072047427b408184fe13cc26883b505c202042f98c9b09ed020648e80a713d61702032c059000e00f427980ef00ca131415480070e5602440d388510ce6134408687750b82161c43281f12372204c3138623028a06449b58bab00d90196268808110a2145c27b80650c5e342c08f406590a213dc040867304fe0194249811daa32178c0d4884881df))) (q (q (ReplayFast.packedGroup 6 0x140421b8517094e1c1404e8005002a397c627863f03e20e14081401f813a13cc00284930686178c1a385fd05aa145c00a81b90ff6181c3a7801f0b96281c170802506b618fc2ca837e804b0014195801505aa0a1c03340118552001c0098517089213143a98005002a0cac403801110f2009401c8531009a00f427b858d0bbe1c4c2538ed920f219ac45986e903ee089426e403d8362475c30584eb0b6204cc01d80c90b023b2c3db8ba48073001400a832b004a004c279827f042618bc01c84d1076a047c3a094e3234201d201cc02510a2004c0038753021a033a012c1b10022001c0098517098a1d4c00280150656027421b860b004a14c402683b30a0216c409981530192260a012c4a529c602f41f9865d11c20a0a009c0ef000a0d2c0fd82bf00222944002834b03f60afc012801185aa001400a9185024a06c488f8efb0b021d0c04e860b1d961ab42cd882a8013399c3b840078ea6001400a800909e6131430284f3000a005419580f109260d1c2fe82d5050e001c3a189ff00262144025883f09ee545472880b9056a00ec036812d0b0228ac6b6400789e60014195801501e2124c1a385fd0892027421b80070a621c1400885cb19be335c24e81f101b100460028015065603c42798493068e17f404e80070a62112421b87050021002600480ee800f17cc2c480c325ce001c0ae85130a9a0a4c1194009800a0cac004801501e20d2c0748025919209ba009c5890bf64b9c003815d0db2144a008c2d5050e1dc40bb849d012a313a004c61f0029001e25984b7223e50ba002c007000a002400887e30e5628c49ce80130dfa4d64755841b085a0c6c0a385050991004e00380110e5600143f18009015a256c01280388023002405680050f7e073401e8013002100f63df91510de100260028007169e002201cc1c7252600445bd8195180500260048005003a172c5b6813f0482112435b83bd000a002401281c7007a0042004c009000a1f8c003872b0e89003e3f181470b12044410891e48013003c002800916da0904003803904fa093c08c825b15ea09442c4885105fa09ac9f58101271a32fc027826f00a63e8c21e82ba809f21443a085890c22011c60586a30e4a06b41d84039801e00240028b6d048200e402788d706e246a4560404f801e00240278005038e18442c480770072003c002800900b20e8c33d8f8680ef00e40078009000e0164066804e80b3235c190867127d62962027c8d706422b0c57a8abe801f0014004800703b2013c00787e314624a4c0f88b010531003e0028b6d0012013c13e81d901360ea408c86770482001c12d803d04d6280498f80b904a20be4137874129b6302c0e1822f035a003a027c00503b200245b68025007a013a02bc58905820a6c02c404f91ae2b045538eeb147500f62148004804b001433b85ff22d5003e3db8deb00d900260028b6d001e002401285170b8225bc1208595089200f42498b7f00ee14c463f85fc807b112400e85cb008614c46b9803f0bf90096004800f000a2db4012824f050200f4396825a807b2bd41288c7f0086040403b826e804b00143968009001e00145b6801d048200e4012803d0722013c57f8aef1536291c53282df017203847348d1d044e044a027c185009e1adc06e8a93146e07cc52a404f95e229240f98a66807b00f4a218aef14ca0d940d885890c22084c499859b06f6117201ec043012600f2021c1b10b12184410994e31266166c33d8cbf12965172012c0390012003c0028b6d048231fc0e3803f004a339c9c1403fa886461201ec08f225900968ba80250b2a2b5c9578a40804b2114896870f15ae2a443708a3c802f18cc087400fa5860012004c051000b0aa400287330ea6001c3ad81150cf21cac056800910a201940d4841918f6020c00840058552005c0078039007a094c5458af90c66539401e8017001e00e457c84c51612001400380250e5604ac537803f0cba538c5cd403f94de094c26285e10c6638a4881849d15ce16244db403d811200e40078017007e00f413f84f3092613dc6b88516807b00f446488b7049e09ac1379037050100fe0028089002e003c01c8185004a1b7c003812b008600fc27984f70a2e170405a85cb05be198402b85df222241e425781370d7e013c152840b0505015e13f82df0a2e1984319853129c604dc35e86bf00ae0a0c18981050faa013a02bc6bf0d7a145c330827f07e622d4206840b00ae154c286861903261da408782572b01015e0278331120d00fe003872b1192093c17e826b020200fc8818250807f1624109862f012238ca002c0890072003c01f8005055100fe008809722ea232402b4005800e009401f8089002e003c01c872b000a01fc12984c516122be453785e10c66440c573858929c619747148091893a26da03fd175030a01fc048827f09e614c42fe84d109ee145c2e085cb076a10142ef91db078e0a4423d81c481232324128811b04d501fe109862f00fe09fc27984d1016a1a3a03fd17511920a2c13a809b049e0bf41358101057a0a04142859301b61af435f8865219e04140fa4005800e00940449175002e003c01c872b014604948c283a707e600145458aa5157a30b40f88e0900fd001600382d50e560dd40ed918507e6028c110803f22ea061436f80910bf213cc29884d109ee145c2e081e50b96) (ReplayFast.packedGroup 6 0x17e017803900be004404980af0af5027657c850b231a2c2202fc039003a00bc008809f013a00144c187db0e6e3a7c4ad805f2b0a00ec0628140813f004401c801d005e02743ed916e813b23240b28af8805f00bc300803912de080c017c00500721cd42c4802f013a00743f18147001e08442ec817f105a1d4405d8cbf23ca0a3c64a842f031625fc424409d805e0aa204cc005041e0d5c0aa402f807225bc0028039002200bc06588430366232455e8b0914a22a9404c804f1645026600282e7211e29bc80b83690ff60b541f990ed2285025e39a914321ca378c14a82cd05a601b401d854d23f901fe0d48673109101f600287fb0f1e2ffa017c0390eae3594132802f0722013c464823480ef001439a835501ce3be464b8261096a00dc557403980fe01f401c824f00ee09bc2f48096807301fc03e826f00ee00e412885f1012f097412d8709225900e603f807704ba00e404b88db04f9025e12e825b0e1202b45db86770bf6096c2e9849d068101f601c807700fe096c16d807b012a01f203fc00510a601fa04ac1b115c501fe03b860100fe01dc00880390123090446a8b1d15e62b84150939a80ff00e403d88d500ee0e340088a2d225901ee00280cb01da00c203bc03900ee096c03f809102020254137807b0132040402b8851012d01ee03b809504de0244080807f007201ec04cc68504a101ee13780ad00ae093c2f4807a812b013c03b825b012201fc01c8319045600448a882fd1981024603b807f04b600e404a804f04de08ac381809900ae024204cc22b0e0609bc688824e812b0014429807704b600e40238251002203e2023c00506de16243a786110db6011c9c6850908d6380465f8c951c4501fe03b825b0072025403f409787224faa03fc1010e2201fc1378d1100a2093a04ac00504b601fc137885318fe2da4048cccb04a101fe002803f10aa014408082fd27d501de027807700fe023e19b8703064101fe01c8077002201fc044c08300ae20fc89640578cee015a041c391225901fe008803900ee44b446b8ac7158219c470f9151157e19dc7c38677003a09042c494db181608bc4bf81a701ed01de01c8077244e31fc9804077802200e400e8241015a01dc5598b19164a2bbc9619137153501de0088039225a01441c88043012501d61dc810e80e300140d8836b0bfe04c202ec0850cde01743124065800a0d5403481af0c8a48ec1fa911e807300e4027c853000900e6032822b04b61c0c0278011007101964648b23165a1c0c0278b0900220472027c011009e0aa4032825b045609ac033c00519824c7c2f78251019609ba032c2a9009e00444648b2d15f22c8c02cc00519824c7c2f78ae701962942029c0050cda06c41b585ff01521a9a027c0050022013c12d822b04d61c0c154820306aa03c4124826e802b001400b83550029013e1548005002201041aa8203119203c46878af880830e349139301143e0204037403d800a09e41aa828700671e04aa0810a802f00142fd891d29ee186a00ac0a90131004e0388b2c80232154002400785e2001600282db002225bc008800702461bc2003c0070892004412084f3002a145c2ca8013039a170416f8017052e172a009c0110482001c009800509e609fc26883b5002e1e14248810e802f001c008800d04fd00561208005000e13cc13f8025176e13443c283b50852005c27b4013800e1124002809d086e0e3400280070b3e0044279801309a207342e086af0482009428b859501b9004e357824105c20ef433b8bb70be6174ca5585ca800f001c4b78011800a080a003c005000e09d412d825d0e12004400981fb0065004e00280070022097412d870900260054019c03310a200e617e912c8027001c008824f000a097412d870904ea0d7401c81b104de0d2c6884011800a080c003825d04b62edc172801305020044386810080230014003825d04b61c240098015040644b4019801104de17bc428826a802300140d885ff00220102009c00500aa080a008c8510021001e003800506e62354525834b0066080c120801305f6009458188511ae22bca009c34b1dd63de2003c00511aa080c17a8373000e004c0fd8a690d0e2a7c0fc800506e61c4446a8b03040602b4512912d0b7a52340068b2e8027001410188d5000e06c41ba8039002a00cc009857f06ea214418b4039800a080c1c3841b039a32948bd845b059e479465f8038800f001417a88d5040645440128015153e45d40038a6903f20752003c0050406454400a803311aa0dd44288007062e15fa01cc1710479009620a8c3a803f26441c2803a80230dd40d88010802721441824007800a001c1ba81b1054200463a4809f0291001e4288a2c800b00140038011072e004c2f187590fc623342624013800a004400a80f3000d00460038005002a21bc43c80110a6a2c542794011800a0054003886f065601940d8809d23ae00bc30584eb009a04cc2d880c9228600ec036858105a63ec4356859b2a3d001e0028015000e090400e8b6d00220afc50785e3027e172c1a186b70926454437883bc8023001c00292c30029001e00280150656004c279801109260d1c1a185fd0bc60b5400380df13fe1d0c59887b7065a06bc88f8efb08c1001e00984f3000a004424983430bc60d1c2fe80070a2e11242628753086e1abc00f8531108a)) (q (ReplayFast.packedGroup 6 0xfc013800f00f600c4059407b807e009c007803100f62354042407b801e00fc0088027006202d403d81050ede00741118877067a2a6464e8a9c807f013c007808b007e027404888d526e10246013800f007e022c9b2809d0022031400e896f18fe042c0778dbf01fa28f201fc04f000a00fc07680110116009c12088470122026c115826b05020d241738095049e081c12d8ee7058a0c8c3634091800a03b401f80110122009a01fc03f004d022e0028853000a009c65b92c3071a417c0f88f3f083602b417a838723ca022c17240dd81ba2b02082ca5b067a2a4205ad3c714b9021654f833d14d10186525835314d1009e10182a900c2003c05a808500c2009c007832b02064e14464809c8207001416a873701da21548c28863249e161c7168547228606643ba40fd867e2a42042c061001e021405ac9ed119202ce080833d050102160028027001e0cac39b804f05aa02140d9804b093604ec12a882d105e0ad43ed9143052a289c93d409d85020cfc137408580c2003c19580c280c30aa400288530022009c007832b013e21bc0308253019a2be413280df08d20272030c027001e21bc05988c901f100de0028077012e021420c8aaf247600dc24184b500c102ce0088027001e0cac04f886f04ca037c049804d1192093c88880d70165027e00281270fca130c33a8ceb016a027c07e8eb5247503e6080835304dd009e01382a881ef09f419c828081e348b42f0867101bb0d3c52e40c9948a0d44563408d948e0d44564402d84fa0d3c0804027800a003c195802704b600b41378353067e0404140885304561c0c064808c81a31dc44c1882a811b0014429825b04a60944008826b05aa0a1c13c822b01a20a1466b81f1011a070c18e40d18ee2416c41540c9800a009c12d800f005a09bc1a9810110a608ac38182d5065602b497387fb0f021f04050c6af01b901062e18a091bbe0a0a016c005004e026c12d800f065602b40168281067a0b9c080885304561abc42a80c3068a04da016c02704b6003c195802d04a2094c8e080df0a92093a016c00504a6032c0768855036213b410980df04d6093c17e83450c5e444406b8ba11e39009e00780c901b2003c06480d1000a03c40208855004e214c04988c90139009e00280f1008221540d880c9001e0cac0568c0b009e084c32e862f11922cb455e8a6f16122c8c57c86af0bc22c2c01680f70a5e043c1dc80a1004d03de00281b10762031c0848f1c805b0014007832b01ee178410981b118161974308804f04f202b43c0822301e64ab42a08ed9093a00b440c877681ef084c0d88c0b23ae0a1ca8f803b0b362522079c00510aa493c91d83b1223e031ca608cfb061503c6064800f01e20362051c00510aa0b3416980d31456028c9aa877481e3003c064832b01be034202ec00501be019416682d301a628ac036884900fe114c01d85150c4a01740528cf681bf001413c81b123ae034c35486411456493c1698ff881a719bc2d640c9800a03240698853008223245968abd154a2c2459182e7040d0326069800f01be0322077ca47067e2a6a074c005249e54c45ff93a30572158206fc00501a60104007832b019621548c2886307ba493c32085870eea19cc21c8bfd130623245968abd154a2c247968ccd1669034e002885305aa003c19580ad007a034c4648b2d16461abc381801115f236fc57387fb0f82037637281f11aaa0232069c00510a60b5401e80ed10aa23245968b2315ce36fc57c405f800a0194a98805f0cde447a020c00f0082034c06cc8c913d9034e020800f2382034646480cc819f00148e08049002217ec04094f726d2033c117854b249e0ec40f49510819f00142fd808129ee4704024936929b62fac15a911f1eaa48ec24189f2819b29bc1a98a508083003c1958041018603264649384818b2a4c19f8a3e818700142ff81b1230a218c06181990872493c2c38d271f75030e0028a0310c50106002885305aa003c1958011007a0a1c0208a1f00de23245968b230a1640e2017c005143e00bc15a91c100220194057862f0c82085c69940af80ca09dc02fc00514fa02943134039800a02a41c240358c5a188c0b4899a805f0014a748aae801f00bc02f80af049e003c16d803504a2179412e8721225900d6002807b04de17a442983072259003e02f802f015e093c01c809b001e09445a78034801f02b44b7827d001e051c05d809904de247c14040af8072017c05780bd92de0b6a057c05f10b600e202fc005015e00bc02f8853049e094401ac5e5006902ce0028855036209ac09480ab06d902be0278005005e017c1548039049e094c04d80af05020af406582e7202e09ba057c22b00220bf43ab913d0201017e01782030072013c0d9825100be00d601a822a80bf00142f5885504d500be02780bd0c0202bc05e802f00be1dbc01c87e311ae02cc89640b98fc62c0494940b3a24207fa02fc0bd005e017c46b80b280bf004405e80af0482017c01c80ad0172183c43f80bf91ae2b1c0bc8ac0817b02bc4b78038817300bc4ce912c80eb18dc03a40b5800a0d541928c090bb610645b940b3957e1c6c56340af805e00444648b2303762be2051c00506d63fe40d882cd05a60fd422d803b032a19cc0948775018e533204fc0d121a9017e01c809f00be0074154405f8072017c04fd2c10405) (q (ReplayFast.packedGroup 6 0x145c33089c9004214c401e8287018e1fec1c88771161600ac17782ed11d201140878075076e23f200ac00309ee005401040278006086c27b40218006163c21b86af002f148409b4015801a000c16a805709ee10dc01e8287143e01bc13140058006112421b84c50022001400f85cb0026170400a91810bf90056001801f11c2172c04284370892015c16a809b024a041499b81af132a034c00a8517205a14c43a792e718c21674311864100410056001800d089210dc521853102f63db2009c01f010a025412140058006004427b8449086e1abc26284d1002a170429080050bfa004c28b858d0725004e0018449086e1c1c0098003080a014c236400580060054290801109ee112421b86af05e6000c002806b002a004422484370d5e005c0978530802f19b43fd94db0c8203a2002c003002a148400884f7089210dc35782f300ae0014061866d004e00e4313852504cd0056007800309a2004427b8449086e1abc2628753012a037c00a85cb00d6238401785fd0e0e005c28b83910b1a0104335866919ae4ed447d82ef05e5005e001843709ee005c0de402f8006025406f843705aa00bc28b902d014214c437f92e70062017c2a1806120de43fc0314061812a0b5414380df01a602bc01d4031a5ce1fec04a82d5050e037c07a80650c821aec2cd8021175a026c7c793e50d3a13fa017c003012a037c24984f7086e005c0178530802b025406f80f500ca00144c1801500fe034416a805c805b3b6c2e040139db6172a007c0030bf1003613f8003801a004c0168003038e0aa402780130006003c042800d055e08ac38d807d04a1004e0278013001a000c44681c700c2004e018801305b625bc00740318406004e0278003038e0aa40068013119214b2009c003001e021403e400f809e0034007808f001a4c04913838d18fe003c46480130019003e006822b0e06096a006c04f001e0034137801104d617bc0018031039a0222018c0310551007e00f808b00f100c6101800d0106019c007826f002209ac2f7822b00620034008826b0646000c042822b00fa03dc12f82508113027489640838406000c006800f04de004413585ef0456021c018406780220224041800d04b60044135822b001e019a044c00d072a094a033c09d00cd021e054808500ae021a041c003010a020c207810480f301e47e8801e8063040407c913c801b003404480bd0062022605b88c91646080c154800d001e004406080c5011229ba062c003010a003c39b80f700ae0b5414a859d266e045c01087e51c5902de10188c9001a003c2b280cd0022030489640b581aa02da041c00f00060c0c1ec8095014a33ec0464059812a027a006c003001a016405a80830c021054077834d118215bc15987fe81070044007800d000601640e68ead03b2020a05ac8d5001e000c00e8601070e0bd45348025153e51549f640618022018400788c901690186464800f00c102d65378b230113033489e406197522be202cc011001a003c4648af914a20334124400d80220164006860100220164006800f000607341978088801b000c007808500ae031420a80a501de02d40468061001a372c45f4059855200440078003010a1d1c4648203020a2c8c596840f270a0162043c09b05aa045c0d78983010d02a6208827101dd00b60278306801f00b400782da800b02a4002410787020012082c98b000903f624d800481ef1cfc00240f584f20012078c37d000903be5a1800481db417c00240dd880e001206ccff90009032e0ee8004819348ec00240c786b20012062cb67000903064218004804329f40024007800e008205fce01000902d69bd80048167493c00240ad98ae001204dcbff000902561aa800481270f740024091818e0012046c30b0009022e1e98004810b0f2c002407b87b60012030c1e10009015e1b48004807f0dac002402d805a00c60e38002803f28ac00f402d801e0aa200fc00500f2018c00f851d07a9009e3368622801f00144298003001e009c101800506d60f2c1208b67082a2d0c67d82a70616115c06381a50181009e00280030796009c20a885e804f080c007c0050006009c007802d06fa02ca016c0050006003c118802706fa0362013c00f004e01343b7912d000a000c42a83cb012606c403893b101ea0872013c00500060df4065400f800a000c1b583cb10c5000e0028853000600c401382da8007000c018800f04fa0d441374027804e007400780310006032419784fd02160044016851b11ae183c2ae402d800a009c0188003002200b400e810b001e03244b086b1065e13f4120832b0ea20234381805711ae2b0401f8ac2805b20fc02b8390800700144298031001e000c0168601001e00c4001802d16a2009c120832b003a088c00880dd22a248b407880610ede235c43f8ac70d6200fa030c00f0062000c0088b51004e4544078922d0482037400e8223005a0cac0a392271b2e235c563803f8c66043c1d380050d92070c683830a800700c416d800f000600c407b8027048202b400e89e3002202fc9fd400380620b6c002818110aa00fc0498027048206141868221020e02b400e860f1b2e4c040308251049e096c25382cb0946000c2e240618062042c19088d7158e2b046df8abe807f009c018891b05b500c6013803f001e00c475680f9258623540304031809e) (ReplayFast.packedGroup 6 0x3000225bc004400180020b6a001c00105b6013c00180010892002c2e5838d001a001400385fc800b0014001930b0b81001e0048057000e021499b9308800f000c00680090482001c28b85950de2112400585cb0d6e005a006c0010006002400386f1071a002c07681f11075001e00080050006001c2fe838d0892002c2e587c30d6e003482485c0801b01540044007800e00440008003071a10dc00585cb02f6009a003c0050002000c0068221071a10dc224800b0b961f0c35b87850012090400785c1004a134421484f704321b243638e0d04b2120403a8006801f02b450f80ff00dd002e19480098002080a002c0010006167a000c04f001a000c00880010bc6001400082a8800b00740e3806b00090006001800100121cb42624009801a000c005801109ee002431980150006002400985170cc2002c007801109ee163c1558003003221b42c480010012004c28b800f002213dc01f8213045e349c06d897f0a422a8404281168033000c00480130a2e198400785c1002213dc03980010fb61cd45cf803f29c614ac064400b801a000c0098517001e004427b80090002177406085df007e06c42988ffb0e6a538c05d822f0cba131400c897f21ca05fc0cc87c108b6021400540198006004400080c1007e004c28b84f70bbe14c42c485dd03623fec69380bb29c61cd4081800f00121f6c0108b9f136a0322009c003001a004427b80090c66000400981b3002b05ec7b4401380060034007801109ee0024319858f0002177406081b300a205ec68f81b1000206cc01f813309c6013410e91850822030a007c00d0006004427b80090c66004c298817b001e145c2ef8f68801f003c00080b90551004e00780010132051c154400f8006004c00785308027003404a80010e6a099407380370eae0122007c0030026172c0078437002213dc0008e3f10de17f2009c00d0006004427b80090c66163c000921f00ee01340bd8f690b52177406080ab1f71003e006800300220004180807702f614c427b80090c66003c5068516801f0164000400984820aa40018241098a0044004800f0a2e004c2498015009600642fe801b003e048200dc0030b820cec5be40198022000439b805705aa03f405f882d145601fc8a14015801a000c0098493001e145c00485c104821314000805b002a17f4024833b012e00a4268852121dd0056000805b0026003c008807d0ff64b9c03d914312fe01fa009c00d0006003c21b8011000200fc08185fd002614c4026871f0146036404980b30b0e19043ba86730066034443680e4802700fc2c494e30426349c069400f800600040d98531002617f421b8009002205ec27b801b0006004c2fe80110002003c06081b30a6219b43ed80350a46149428e80b3002a189c51582d30f4203ac065882b00761a6c07d80a6802b000c24985970bb612746d84013800206cc007804b0cda1cdc02b82d501fa02fc417882d1456450c0d490fc801f19b401f81b10bfe4f343538587145602cc169951e801300340018011000202540098065013e03d406f886f092e01742fe8049050e034401b81208003013c000400589a20ebc00c4001800600041208009000a112400e85cb0d6e01ac21b801104d2003c0238391002a170401582eb05d2000c00684f70c66178c00c83c10786008c7b4402b80060bcc27b4027991e003200ac0030002004400e806b089209a40028437001e1d3c2c48da52ad1003e001824109ee178c22485cb00d617f4383800f09a207342e0833503f2000c00684f70bc6112400c83c1078610f482782eb05d2008c647400f801a18cc1d7810e8013003400180050bc600040ec84d1075e007403580110031001602780030892000400e806b000a1bc428b92c30b820044134804318fe124c2fe80e103f20cec0e380030b8242ac268400580a2000602782a9000610dc2628449000a000400485fd0e0e004400780270b96005401640278006145c33084f7139214c400a85c100e600860548589010a00fc7c894e3022e08bc2b78567016a266c03480dc802b021404a840f01e20f64181845908b633ec0528106801f000c002801109ee10dc00080090bfa13140078531002a006e0f185ca802b000c00684f70b1e18cc21b8027010a06d4054803f279a160408b400f8006112421b85fd0e0e02140588049001e172c0168095019d003e2fd80810b12021405481b501c600ec355822f096e06bc036854b26d100260018085098a1d4c2248087020a01ac47083f3132a00440048a43107a145a004c00304e500060018005089210dc35784c509a2004427b800f0bfa005428b8661139214c401080010012148417940018006131428b8661089210dc38384f70b1e1d4c24983911616006c6c584ab24f2437c7b880008037000c2248517098a19843a9843716161abc3eb87d905e60bb400d40098b123e4400494e28043000c0068449086e1c1c27b87530b9601ac01582ef05da27e464780750045002600480950042260c35d859b0122447c046856713dd008604a80f30a821dda00ac003001e17f4002801109a211242628753002a170420281f9185a0cac19d91c50926035c18a804d00e10056001800d086e13dc2c78633012a033c8e08026801f000c007800d000a004427b858f0c6613442248437098a1d4c02b82d5002a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  intro h64 h112 h122 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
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
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z3988,Z921,Z921⟩,Z1545,Z2257⟩,⟨⟨(R u71 Z310 71),(R u122 Z3094 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4057,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2420⟩,⟨⟨Z521,Z3380,Z521,Z521⟩,⟨(R (R Z1295 u58 58) u154 154),Z4127,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1847,Z2648⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1424,(R u112 Z2045 112),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2901,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1571,Z2317⟩,⟨⟨(R u1 Z382 1),(R u64 Z3174 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,(R u112 Z2479 112)⟩,⟨⟨Z561,Z3498,Z561,Z561⟩,⟨(R (R Z1370 u89 89) u123 123),Z4151,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1890,Z2664⟩,⟨⟨(R Z763 u48 48),Z3935,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1478 u125 125),Z2132,Z2783⟩⟩,⟨⟨⟨Z162,(R (R (R u57 Z2929 57) u58 58) u185 185),Z162,Z162⟩,⟨Z990,Z4022,Z990,Z990⟩,(R Z1608 u160 160),(R u112 Z2357 112)⟩,⟨⟨Z450,(R (R (R Z3260 u123 123) u125 125) u128 128),Z450,Z450⟩,⟨Z1184,Z4091,Z1184,Z1184⟩,Z1786,Z2541⟩,⟨⟨Z607,Z3696,Z607,Z607⟩,⟨Z1386,Z4167,Z1386,Z1386⟩,(R u70 Z1940 70),Z2685⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3954,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,(R Z2191 u171 171),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3010 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4039,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1639 u128 128),Z2394⟩,⟨⟨Z484,Z3317,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1825 u164 164),Z2604⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1408,(R u71 Z1993 71),Z2704⟩,⟨⟨Z882,Z3972,Z882,Z882⟩,Z1522,Z2226,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z2861 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z3992,Z928,Z928⟩,Z1550,(R u112 Z2261 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3110 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2425⟩,⟨⟨Z533,Z3386,Z533,Z533⟩,⟨(R u122 Z1315 122),Z4131,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1851,Z2652⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R u112 Z2054 112),Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z972 u148 148),Z4010,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1576,(R Z2326 u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3203 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨(R (R Z1374 u89 89) u123 123),Z4155,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1901 u69 69),Z2672⟩,⟨⟨(R u112 Z775 112),Z3942,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,(R (R Z2142 u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨Z188,(R u122 (R u121 Z2976 121) 122),Z188,Z188⟩,⟨Z996,Z4027,Z996,Z996⟩,Z1618,Z2361⟩,⟨⟨Z460,(R u64 Z3265 64),Z460,Z460⟩,⟨Z1194,Z4096,Z1194,Z1194⟩,Z1796,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,Z1390,(R u70 Z1947 70),Z2689⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,Z1505,(R Z2196 u171 171),Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3014 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨Z496,Z3321,Z496,Z496⟩,⟨(R u57 Z1231 57),Z4113,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,(R Z2619 u179 179)⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R u71 Z2000 71),(R Z2723 u181 181)⟩,⟨⟨Z894,Z3976,Z894,Z894⟩,Z1528,Z2233,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3996,Z935,Z935⟩,Z1562,(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4065,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,(R u112 Z2463 112)⟩,⟨⟨(R Z550 u140 140),Z3424,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1344 u155 155),Z4136,(R Z1344 u155 155),(R Z1344 u155 155)⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨(R u71 Z726 71),Z3927,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u157 157),(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2919 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u148 148),Z4014,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1582,Z2334⟩,⟨⟨Z427,(R u64 Z3213 64),Z427,Z427⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,⟨Z1378,Z4159,Z1378,Z1378⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨(R u112 Z784 112),Z3946,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1486,(R u122 Z2160 122),Z2793⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2980 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4031,Z1001,Z1001⟩,Z1625,(R u112 Z2366 112)⟩,⟨⟨Z471,(R u64 Z3271 64),Z471,Z471⟩,⟨Z1202,Z4100,Z1202,Z1202⟩,Z1800,(R u122 Z2578 122)⟩,⟨⟨Z622,Z3887,Z622,Z622⟩,Z1394,Z1952,Z2693⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,Z1511,Z2214,Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3058 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4048,Z1045,Z1045⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2411 112)⟩,⟨⟨Z504,Z3351,Z504,Z504⟩,⟨Z1269,Z4118,Z1269,Z1269⟩,Z1834,Z2639⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2005,Z2730⟩,⟨⟨Z898,Z3980,Z898,Z898⟩,Z1533,Z2243,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2892,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4002,Z945,Z945⟩,Z1566,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4070,Z1110,Z1110⟩,Z1744,(R u112 Z2470 112)⟩,⟨⟨Z554,Z3469,Z554,Z554⟩,⟨(R Z1348 u155 155),Z4147,(R Z1348 u155 155),(R Z1348 u155 155)⟩,Z1883,Z2660⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2923 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z4018,Z983,Z983⟩,Z1586,Z2346⟩,⟨⟨Z437,(R Z3237 u191 191),Z437,Z437⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z592,Z3661,Z592,Z592⟩,⟨Z1382,Z4163,Z1382,Z1382⟩,(R u6 Z1923 6),Z2681⟩,⟨⟨(R u1 Z806 1),Z3950,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2170,Z2802⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3000 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4035,Z1013,Z1013⟩,(R Z1635 u128 128),(R u112 Z2371 112)⟩,⟨⟨Z477,(R u64 Z3279 64),Z477,Z477⟩,⟨Z1212,Z4104,Z1212,Z1212⟩,(R Z1821 u164 164),Z2586⟩,⟨⟨(R Z630 u69 69),Z3895,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,(R u7 Z1976 7),Z2697⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1517,(R Z2221 u123 123),Z2824⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3071 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4052,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,(R u112 Z2415 112)⟩,⟨⟨Z512,Z3372,Z512,Z512⟩,⟨(R (R Z1291 u58 58) u154 154),Z4122,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1841,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1420,Z2038,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z907,Z3984,Z907,Z907⟩,Z1538,Z2253,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2857,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3989,Z924,Z924⟩,Z1546,Z2258⟩,⟨⟨(R u71 Z311 71),Z3098,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4058,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2421⟩,⟨⟨Z522,Z3382,Z522,Z522⟩,⟨(R u122 Z1310 122),Z4128,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1848,Z2649⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1425,(R u112 Z2048 112),Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z4007,Z953,Z953⟩,Z1572,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),(R (R Z3183 u58 58) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z567,Z3500,Z567,Z567⟩,⟨(R (R Z1371 u89 89) u123 123),Z4152,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1892,Z2665⟩,⟨⟨(R u112 Z769 112),Z3936,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2138 u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨Z163,(R u122 (R u121 Z2973 121) 122),Z163,Z163⟩,⟨Z992,Z4023,Z992,Z992⟩,Z1614,(R u112 Z2358 112)⟩,⟨⟨Z451,(R (R Z3261 u125 125) u128 128),Z451,Z451⟩,⟨Z1187,Z4092,Z1187,Z1187⟩,Z1789,Z2557⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,Z1387,(R u70 Z1941 70),Z2686⟩,⟨⟨Z845,Z3955,Z845,Z845⟩,Z1497,(R Z2193 u171 171),Z2807⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3011 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,Z1640,Z2395⟩,⟨⟨Z490,Z3318,Z490,Z490⟩,⟨(R u57 Z1225 57),Z4110,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1826,(R Z2615 u179 179)⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u71 Z1994 71),Z2707⟩,⟨⟨Z884,Z3973,Z884,Z884⟩,Z1523,Z2227,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3993,Z929,Z929⟩,Z1552,(R u112 Z2262 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3111 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2427⟩,⟨⟨Z537,Z3390,Z537,Z537⟩,⟨(R Z1316 u89 89),Z4133,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1852,Z2653⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u157 157),Z2060,Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2909 u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u148 148),Z4011,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1578,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3204,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,(R Z1902 u69 69),Z2674⟩,⟨⟨Z777,Z3943,Z777,Z777⟩,Z1483,(R (R Z2143 u58 58) u170 170),Z2790⟩⟩,⟨⟨⟨Z189,(R u122 (R u121 Z2977 121) 122),Z189,Z189⟩,⟨Z998,Z4028,Z998,Z998⟩,Z1619,Z2362⟩,⟨⟨Z463,(R u64 Z3266 64),Z463,Z463⟩,⟨Z1196,Z4097,Z1196,Z1196⟩,Z1797,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,Z1391,(R u70 Z1949 70),Z2690⟩,⟨⟨Z856,Z3959,Z856,Z856⟩,Z1508,Z2201,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3015 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z500,Z3324,Z500,Z500⟩,⟨(R u57 Z1232 57),Z4114,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1831,(R Z2620 u179 179)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z2002 71),(R Z2724 u181 181)⟩,⟨⟨Z895,Z3977,Z895,Z895⟩,Z1529,Z2237,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3997,Z937,Z937⟩,Z1563,(R u112 Z2268 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3118 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1741,(R u112 Z2465 112)⟩,⟨⟨(R Z551 u140 140),Z3425,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R Z1345 u155 155),Z4137,(R Z1345 u155 155),(R Z1345 u155 155)⟩,Z1879,Z2657⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u157 157),(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2920 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u148 148),Z4015,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1583,Z2335⟩,⟨⟨Z431,(R u64 Z3219 64),Z431,Z431⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨Z579,Z3613,Z579,Z579⟩,⟨Z1379,Z4160,Z1379,Z1379⟩,(R u6 Z1914 6),Z2678⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,Z1487,Z2161,Z2794⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4032,Z1002,Z1002⟩,Z1627,(R u112 Z2367 112)⟩,⟨⟨Z472,(R u64 Z3273 64),Z472,Z472⟩,⟨Z1204,Z4101,Z1204,Z1204⟩,Z1801,(R u122 Z2581 122)⟩,⟨⟨Z625,Z3888,Z625,Z625⟩,Z1395,Z1958,Z2694⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1512,(R (R Z2217 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3059 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,Z1693,(R u112 Z2412 112)⟩,⟨⟨Z506,Z3352,Z506,Z506⟩,⟨Z1271,Z4119,Z1271,Z1271⟩,Z1837,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2011,Z2736⟩,⟨⟨Z902,Z3981,Z902,Z902⟩,Z1534,(R u112 Z2250 112),Z2846⟩⟩⟩,⟨⟨⟨⟨Z35,Z2895,Z35,Z35⟩,⟨Z947,Z4003,Z947,Z947⟩,Z1567,Z2304⟩,⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4071,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1745,(R u112 Z2472 112)⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,⟨Z1353,Z4148,Z1353,Z1353⟩,Z1884,Z2661⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1468,(R u57 Z2083 57),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z4019,Z984,Z984⟩,Z1587,Z2348⟩,⟨⟨Z440,Z3257,Z440,Z440⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,⟨Z1383,Z4164,Z1383,Z1383⟩,(R u6 Z1924 6),Z2682⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2175,Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3001 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z4036,Z1019,Z1019⟩,(R Z1636 u128 128),Z2380⟩,⟨⟨Z478,(R u64 Z3282 64),Z478,Z478⟩,⟨Z1213,Z4106,Z1213,Z1213⟩,(R Z1822 u164 164),(R u122 Z2587 122)⟩,⟨⟨(R Z632 u69 69),Z3896,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,(R u7 Z1978 7),Z2699⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,Z1518,(R (R Z2222 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3076 u58 58) u188 188),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,Z1704,(R u112 Z2416 112)⟩,⟨⟨Z513,Z3373,Z513,Z513⟩,⟨(R (R Z1292 u58 58) u154 154),Z4123,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1842,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R u112 Z2039 112),(R Z2750 u125 125)⟩,⟨⟨Z913,Z3985,Z913,Z913⟩,Z1541,(R u112 Z2254 112),Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3990,Z925,Z925⟩,Z1547,Z2259⟩,⟨⟨(R u71 Z312 71),(R (R Z3103 u123 123) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4059,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2422⟩,⟨⟨Z526,Z3384,Z526,Z526⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,Z1849,Z2650⟩,⟨⟨(R Z709 u143 143),Z3919,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1427,Z2049,Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2906 u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z959,Z4008,Z959,Z959⟩,Z1573,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z399 65),(R u122 Z3201 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R u112 Z2483 112)⟩,⟨⟨Z570,Z3501,Z570,Z570⟩,⟨(R (R Z1372 u89 89) u123 123),Z4153,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1895,Z2666⟩,⟨⟨Z771,Z3937,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2140 u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨Z164,(R u122 (R u121 Z2974 121) 122),Z164,Z164⟩,⟨Z994,Z4025,Z994,Z994⟩,Z1615,(R u112 Z2359 112)⟩,⟨⟨Z453,(R (R Z3262 u123 123) u128 128),Z453,Z453⟩,⟨Z1191,Z4093,Z1191,Z1191⟩,Z1794,Z2560⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1388,(R u70 Z1944 70),Z2687⟩,⟨⟨Z847,Z3956,Z847,Z847⟩,Z1499,(R Z2194 u171 171),Z2808⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3012 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z493,Z3319,Z493,Z493⟩,⟨(R u57 Z1226 57),Z4111,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1828,(R Z2616 u179 179)⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R u71 Z1997 71),(R Z2721 u181 181)⟩,⟨⟨Z886,Z3974,Z886,Z886⟩,Z1525,Z2231,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z2868 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3994,Z931,Z931⟩,Z1553,Z2264⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3112 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,Z2434⟩,⟨⟨(R Z548 u140 140),Z3415,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,Z1866,Z2654⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u157 157),(R u57 Z2067 57),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2910 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z974 u148 148),Z4012,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1579,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,(R (R Z3208 u125 125) u128 128),Z424,Z424⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,⟨Z1376,Z4157,Z1376,Z1376⟩,(R Z1903 u69 69),Z2675⟩,⟨⟨(R u112 Z778 112),Z3944,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1484,(R u122 Z2155 122),Z2791⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2978 121) 122),Z190,Z190⟩,⟨Z999,Z4029,Z999,Z999⟩,Z1621,Z2363⟩,⟨⟨Z468,(R u64 Z3268 64),Z468,Z468⟩,⟨Z1198,Z4098,Z1198,Z1198⟩,Z1798,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1392,(R u70 Z1950 70),Z2691⟩,⟨⟨Z858,Z3960,Z858,Z858⟩,Z1509,Z2203,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,(R u65 Z1673 65),(R u112 Z2409 112)⟩,⟨⟨Z501,Z3325,Z501,Z501⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1832,Z2627⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u71 Z2003 71),(R Z2726 u181 181)⟩,⟨⟨Z896,Z3978,Z896,Z896⟩,Z1530,Z2238,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3998,Z939,Z939⟩,Z1564,Z2269⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,(R u112 Z2466 112)⟩,⟨⟨(R Z552 u140 140),Z3427,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1346 u155 155),Z4138,(R Z1346 u155 155),(R Z1346 u155 155)⟩,Z1880,Z2658⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2921 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z4016,Z978,Z978⟩,Z1584,Z2336⟩,⟨⟨Z433,(R u64 Z3220 64),Z433,Z433⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨Z1380,Z4161,Z1380,Z1380⟩,(R u6 Z1918 6),Z2679⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1488,(R u122 Z2162 122),Z2800⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 (R u121 Z2982 121) 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1003,Z4033,Z1003,Z1003⟩,Z1630,(R u112 Z2368 112)⟩,⟨⟨Z473,(R u64 Z3275 64),Z473,Z473⟩,⟨Z1207,Z4102,Z1207,Z1207⟩,Z1808,(R u122 Z2582 122)⟩,⟨⟨(R Z627 u69 69),Z3891,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1402,(R u7 Z1965 7),Z2695⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1513,(R (R Z2219 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3069 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4050,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,(R u112 Z2413 112)⟩,⟨⟨Z507,Z3353,Z507,Z507⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,Z1838,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R Z2033 u48 48),Z2742⟩,⟨⟨Z903,Z3982,Z903,Z903⟩,Z1535,Z2251,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z4004,Z949,Z949⟩,Z1569,Z2306⟩,⟨⟨(R u1 Z376 1),(R u64 Z3172 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z559,Z3472,Z559,Z559⟩,⟨Z1356,Z4149,Z1356,Z1356⟩,Z1886,Z2662⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),Z2117,Z2781⟩⟩,⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z986,Z4020,Z986,Z986⟩,(R u64 Z1591 64),(R Z2353 u48 48)⟩,⟨⟨Z442,(R (R (R Z3258 u123 123) u125 125) u128 128),Z442,Z442⟩,⟨Z1163,Z4089,Z1163,Z1163⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,⟨Z1384,Z4165,Z1384,Z1384⟩,(R u70 Z1935 70),Z2683⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2179,Z2804⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3002 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4037,Z1022,Z1022⟩,(R Z1637 u128 128),Z2382⟩,⟨⟨Z480,(R u64 (R Z3288 u48 48) 64),Z480,Z480⟩,⟨Z1214,Z4107,Z1214,Z1214⟩,(R Z1823 u164 164),(R Z2590 u113 113)⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1406,(R u71 Z1988 71),Z2700⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1519,Z2223,Z2834⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u122 Z3092 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,(R u112 Z2418 112)⟩,⟨⟨Z516,Z3375,Z516,Z516⟩,⟨(R (R Z1293 u58 58) u154 154),Z4125,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1844,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1422,(R u112 Z2042 112),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z916,Z3986,Z916,Z916⟩,Z1543,(R u112 Z2255 112),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3991,Z926,Z926⟩,Z1549,(R u112 Z2260 112)⟩,⟨⟨(R u71 Z313 71),(R u57 Z3106 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,Z2424⟩,⟨⟨Z527,Z3385,Z527,Z527⟩,⟨(R u122 Z1313 122),Z4130,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1850,Z2651⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R u112 Z2051 112),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2907 u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z967,Z4009,Z967,Z967⟩,Z1575,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),(R u122 Z3202 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z572,Z3505,Z572,Z572⟩,⟨(R Z1373 u123 123),Z4154,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1900 u69 69),Z2667⟩,⟨⟨(R u112 Z772 112),Z3938,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,(R (R Z2141 u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨Z187,(R u122 (R u121 Z2975 121) 122),Z187,Z187⟩,⟨Z995,Z4026,Z995,Z995⟩,Z1616,Z2360⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨Z1193,Z4095,Z1193,Z1193⟩,Z1795,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z612,Z3793,Z612,Z612⟩,Z1389,(R u70 Z1946 70),Z2688⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1500,(R Z2195 u171 171),Z2811⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3013 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z495,Z3320,Z495,Z495⟩,⟨(R u57 Z1229 57),Z4112,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1829,(R Z2618 u179 179)⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,(R u71 Z1999 71),(R Z2722 u181 181)⟩,⟨⟨Z892,Z3975,Z892,Z892⟩,Z1526,Z2232,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2882 u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3995,Z933,Z933⟩,Z1561,(R u112 Z2266 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4064,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,(R u112 Z2462 112)⟩,⟨⟨(R Z549 u140 140),Z3422,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1330,Z4135,Z1330,Z1330⟩,Z1869,Z2655⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u157 157),(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2911 u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u148 148),Z4013,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1581,Z2329⟩,⟨⟨Z425,Z3211,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z577,Z3551,Z577,Z577⟩,⟨Z1377,Z4158,Z1377,Z1377⟩,Z1905,Z2676⟩,⟨⟨(R u112 Z781 112),Z3945,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1485,(R u122 Z2157 122),Z2792⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,Z1624,Z2365⟩,⟨⟨Z469,(R u64 Z3269 64),Z469,Z469⟩,⟨Z1200,Z4099,Z1200,Z1200⟩,Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1393,(R u70 Z1951 70),Z2692⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,Z1510,Z2205,Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3057 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,(R u65 Z1679 65),(R u112 Z2410 112)⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨(R u57 Z1235 57),Z4117,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1833,Z2630⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R u71 Z2004 71),Z2729⟩,⟨⟨Z897,Z3979,Z897,Z897⟩,Z1532,Z2239,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4001,Z942,Z942⟩,Z1565,Z2273⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,Z1743,(R u112 Z2468 112)⟩,⟨⟨(R Z553 u140 140),Z3441,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1347 u155 155),Z4139,(R Z1347 u155 155),(R Z1347 u155 155)⟩,Z1881,Z2659⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u57 Z2078 57),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2922 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4017,Z982,Z982⟩,Z1585,Z2339⟩,⟨⟨Z434,(R u64 Z3221 64),Z434,Z434⟩,⟨(R u71 Z1155 71),Z4086,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨Z1381,Z4162,Z1381,Z1381⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2165 u105 105),Z2801⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 Z2998 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,Z1634,(R u112 Z2369 112)⟩,⟨⟨Z474,(R u64 Z3277 64),Z474,Z474⟩,⟨Z1210,Z4103,Z1210,Z1210⟩,(R Z1820 u164 164),Z2583⟩,⟨⟨(R Z628 u69 69),Z3892,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,(R u7 Z1971 7),Z2696⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1516,(R (R Z2220 u105 105) u123 123),Z2823⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3070 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4051,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,(R u112 Z2414 112)⟩,⟨⟨Z510,Z3357,Z510,Z510⟩,⟨Z1283,Z4121,Z1283,Z1283⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1419,(R Z2035 u48 48),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z905,Z3983,Z905,Z905⟩,Z1537,Z2252,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z4005,Z950,Z950⟩,Z1570,Z2311⟩,⟨⟨(R u1 Z379 1),(R u64 Z3173 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4073,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,(R u112 Z2476 112)⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,⟨Z1365,Z4150,Z1365,Z1365⟩,Z1889,Z2663⟩,⟨⟨Z745,Z3934,Z745,Z745⟩,(R (R Z1477 u89 89) u125 125),Z2128,Z2782⟩⟩,⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z988,Z4021,Z988,Z988⟩,(R u64 Z1607 64),(R u112 Z2356 112)⟩,⟨⟨Z448,(R (R (R Z3259 u123 123) u125 125) u128 128),Z448,Z448⟩,⟨Z1181,Z4090,Z1181,Z1181⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1385,Z4166,Z1385,Z1385⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨(R u65 Z830 65),Z3953,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2185,Z2805⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3003 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4038,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1638 u128 128),Z2393⟩,⟨⟨Z481,(R u64 (R Z3290 u48 48) 64),Z481,Z481⟩,⟨(R u57 Z1220 57),Z4108,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1824 u164 164),Z2594⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,(R u71 Z1991 71),Z2701⟩,⟨⟨Z880,Z3971,Z880,Z880⟩,Z1520,Z2225,Z2835⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u122 Z3093 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4056,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,Z2419⟩,⟨⟨Z519,Z3376,Z519,Z519⟩,⟨(R (R Z1294 u58 58) u154 154),Z4126,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1846,Z2647⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,Z2043,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z919,Z3987,Z919,Z919⟩,Z1544,(R u112 Z2256 112),Z2855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
