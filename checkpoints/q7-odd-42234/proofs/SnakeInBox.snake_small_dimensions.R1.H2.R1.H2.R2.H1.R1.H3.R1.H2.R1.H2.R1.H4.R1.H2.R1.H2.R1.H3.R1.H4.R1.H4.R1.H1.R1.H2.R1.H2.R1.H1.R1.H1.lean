import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1080715 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 106390194929471084095537184)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297257) (lf 1540282755513507910) (lf 140203773485287)) (node (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401632412) (lf 9224371956382669815962) (lf 9372081034554964132026))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 1026932878448541828) (lf 15772459235)) (node (node (lf 46731190542357) (lf 3178833) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 120409073901723) (lf 12214255621) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399003) (lf 48934106603593) (lf 17248886993)) (node (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117047) (lf 139103322218701) (lf 1720445434923302974))) (node (node (node (lf 79791760605864921497911300) (lf 3277083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 84023517546408279781031942) (lf 3375457) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091735) (lf 7449731147) (lf 16980484331)) (node (node (lf 1302559) (lf 15301640197) (lf 1302559) (lf 1302559)) (lf 9224227824150620029098) (lf 53332287234073) (lf 137454121795762)) (node (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 52232909938767) (lf 70927023808577))) (node (node (node (lf 1302663) (lf 3260715) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 16912449620) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 31338296188951) (lf 3482023) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136297) (lf 12396644407632502292496) (lf 69826438324327)) (node (node (lf 35736342732825) (lf 12214919222) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 1794139) (lf 136904835801273)) (node (node (lf 89464347826477860678565896) (lf 109963242962996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389089) (lf 122610245099679) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 123710025212113)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 139653010145376) (lf 12282388643) (lf 12282388643)) (lf 120410416455883) (lf 15638257865)) (node (node (lf 50031738740763) (lf 57349) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 15235080355) (lf 12215001142) (lf 15235080355) (lf 15235080355)) (lf 35738356244511) (lf 68725987057755) (lf 141304224653501))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 109964048269376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 15504007363)) (node (node (lf 99516071190675) (lf 3391829) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 14027432133) (lf 1630363545428901930)) (node (node (lf 1286173) (lf 12885426181) (lf 1286173) (lf 1286173)) (lf 1414164371881812010) (lf 66526963769431) (lf 1153052362330144976)) (node (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 1135030266232520860) (lf 141304358756543))) (node (node (node (lf 7379454313395251101828) (lf 3162407) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 8486466154191170060422) (lf 1044961022799544484)) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 16040730831) (lf 130307900350669)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 9224227823600260169882) (lf 136904298930391) (lf 991285)) (node (node (lf 127005338427555) (lf 11274977320) (lf 127005338427555) (lf 127005338427555)) (lf 70922862583841) (lf 69825364418639) (lf 70926889394241))) (node (node (node (lf 1695903) (lf 3260721) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 125358687682646) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 84628054252196339615170568) (lf 3424633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023605) (lf 15101206733) (lf 69826438324271)) (node (node (lf 88521357631641) (lf 688135) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 1558297154224209946) (lf 136904768684216)) (node (node (lf 128104447402149) (lf 123157382692916) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 140202699579551) (lf 17249018081)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 123709890961617)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 138553766936676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314768067) (lf 15638241481)) (node (node (lf 87421711769747) (lf 1187845) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 122609976533143) (lf 16040960209)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 68725987057749) (lf 1153060609606910140))) (node (node (node (lf 188423) (lf 3375385) (lf 188423) (lf 188423)) (node (lf 12684992683) (lf 123158187999296) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768159698950) (lf 8634112179769926238370)) (node (node (lf 810733704834072708) (lf 3424599) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638441930775) (lf 15906480325) (lf 8781713157805590528170)) (node (node (lf 14832345243) (lf 688133) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 66526426882073) (lf 1153052362061512880)) (node (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 53332690034775) (lf 1153061709118423230))) (node (node (node (lf 9887797121271134814212) (lf 3375401) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91277957943850287122169894) (lf 139651399532616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48933166964805) (lf 1612349146718330950)) (node (node (lf 118209782210711) (lf 3457383) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 14966972615) (lf 16980484325)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 136903762043033) (lf 827477)) (node (node (lf 8486285992611741450374) (lf 126455112319016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96718788228421268288241712) (lf 140202833862875) (lf 141304359002337))) (node (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 11879702697) (lf 138552827412566) (lf 11879702697) (lf 11879702697)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 101715631349911) (lf 3539321) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023593) (lf 14430134467) (lf 17114718443)) (node (node (lf 8264866511433774596240) (lf 15033491552) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 122610379350171) (lf 16980599003)) (node (node (lf 101716705222821) (lf 136351522422836) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545776) (lf 1843297) (lf 9482770506747171569856)))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3424585) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 139653412798566) (lf 101716973740197) (lf 101716973740197)) (lf 5436448843) (lf 128108474212521)) (node (node (lf 120407060603027) (lf 11274616837) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433594024) (lf 999917878962077846) (lf 17248936145)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 139103322218715) (lf 2089087))) (node (node (node (lf 1368199) (lf 3490073) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973103861782) (lf 5436465227) (lf 1941613)) (node (node (lf 12684861589) (lf 14630469637) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 66526426865737) (lf 2056371)) (node (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548574) (lf 69825498701911) (lf 70927023841401))) (node (node (node (lf 1679517) (lf 3506473) (lf 1679517) (lf 1679517)) (node (lf 16040468655) (lf 15301640276) (lf 16040468655) (lf 16040468655)) (lf 99135754491495030974873608) (lf 1612349146650951718)) (node (node (lf 7896026205551489900678) (lf 3457387) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558569) (lf 1712209) (lf 16980484269)) (node (node (lf 8191210140627843104918) (lf 1187975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 1117015867454570696) (lf 8121032793)) (node (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421881) (lf 140202833862863) (lf 141304358969537))) (node (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 981902380672499858) (lf 16040911055)) (node (node (lf 2886000675) (lf 15704580202) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 8191345281055680184474) (lf 17114816699)) (node (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 70925010313249) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 106390194929471083827036192)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 7969822190145161560200) (lf 3473791) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 1540282755513507862) (lf 131407411994799)) (node (node (lf 15235063971) (lf 17046757502) (lf 15235063971) (lf 15235063971)) (lf 9298023808193998979228) (lf 1810525) (lf 2072701))) (node (node (node (lf 303109) (lf 3391763) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 1026932878649892996) (lf 15369789635)) (node (node (lf 46732801155093) (lf 3244369) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (lf 33539064422427) (lf 66526426882133) (lf 17248886961)) (node (node (lf 8412490009117514285188) (lf 100065759117336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 139103322218653) (lf 14093889002892771967038))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 87421443301523) (lf 3408225) (lf 87421443301523) (lf 87421443301523)) (lf 101717107859607) (lf 7449862223) (lf 15906726093)) (node (node (lf 2080595991) (lf 15301910628) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029082) (lf 66526963769369) (lf 1024121)) (node (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260913) (lf 69825364451415) (lf 70927023611969))) (node (node (node (lf 1433735) (lf 3457325) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 17046683732) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 1071984270166999238)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (lf 66524279136281) (lf 14027448521) (lf 61030076833871)) (node (node (lf 53330676293661) (lf 12483354682) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 1558297154291458122) (lf 140754200363224)) (node (node (lf 97318121824421) (lf 12080283700) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 140202699612367) (lf 17249050849)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 136351656640566) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 141302345490653)) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 50031738707987) (lf 1105925) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 122610110881943) (lf 9372022478413690945710)) (node (node (lf 12013887651) (lf 688145) (lf 12013887651) (lf 12013887651)) (lf 69823350956091) (lf 53332555816989) (lf 141304224522429))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 12885590080) (lf 97318390292645) (lf 97318390292645)) (lf 56630687899719) (lf 15504007331)) (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 14832771277) (lf 129207851638955)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 53332287348761) (lf 1153052362330144944)) (node (node (lf 25841275035683) (lf 10201235480) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866551) (lf 1135028616763637916) (lf 140203773386943))) (node (node (node (lf 237573) (lf 3211559) (lf 237573) (lf 237573)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 100615985488019) (lf 3375461) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 13893198023) (lf 130307900350637)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 123709622509721) (lf 1024101)) (node (node (lf 127005875298467) (lf 119858042454056) (lf 127005875298467) (lf 127005875298467)) (lf 35738221944865) (lf 69825364418591) (lf 70926620958785))) (node (node (node (lf 1695919) (lf 3375413) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 126458199326806) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 1071983720075411622)) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638497305) (lf 15101206729) (lf 69826438291535)) (node (node (lf 123705863954589) (lf 1106004) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 122610379350227) (lf 1153058409375531192)) (node (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171361) (lf 8265145767599913156766) (lf 17249018049)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 123709890961569)) (node (node (lf 12013756563) (lf 3227975) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 102815008792731) (lf 1187973) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 999917878962176198) (lf 17248936169)) (node (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 53332555767837) (lf 1153060609606779068))) (node (node (node (lf 319495) (lf 3408153) (lf 319495) (lf 319495)) (node (lf 15906218155) (lf 125357211287616) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 1876069)) (node (node (lf 810733705035423876) (lf 3473751) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339772698647) (lf 15906611405) (lf 9224444023324234301610)) (node (node (lf 10805813397) (lf 1089620) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 53332287332425) (lf 1153051262549885104)) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 53332690034767) (lf 1153061708313116862))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 11879702699) (lf 14362001492) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 1612349146718330918)) (node (node (lf 6715326495144419672198) (lf 3506535) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 16040714439) (lf 15906676941)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 136904298930377) (lf 827445)) (node (node (lf 8486322024707362447494) (lf 128654135607336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96718788228421268288241696) (lf 123710025195679) (lf 141304359002305))) (node (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 12953460911) (lf 139652339056726) (lf 12953460911) (lf 12953460911)) (lf 128107668906181) (lf 66527500755017)) (node (node (lf 119307817394325) (lf 3187075) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023577) (lf 14430134419) (lf 16040943823)) (node (node (lf 8265006124671624773776) (lf 15301640199) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 122610245066907) (lf 16980598971)) (node (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 53332689952801) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 918844288368394372) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996995749) (lf 136355146301546) (lf 103915996995749) (lf 103915996995749)) (lf 6241755211) (lf 16712016073)) (node (node (lf 120409073885339) (lf 11275378728) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433495704) (lf 999917328870719638) (lf 17248919785)) (node (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 123709890977949) (lf 69826438225983))) (node (node (node (lf 1630343) (lf 3522841) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 128108474425509)) (node (node (lf 47832446984211) (lf 3391835) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501730326) (lf 5436465223) (lf 59930565189677)) (node (node (lf 14832345237) (lf 14630821978) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 48933972287513) (lf 1859795)) (node (node (lf 88858040197222780681601030) (lf 138548666662936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 53332690001951) (lf 70927023841377))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (node (lf 11745452199) (lf 15435874388) (lf 11745452199) (lf 11745452199)) (lf 99135754527523827993837576) (lf 131407277777095)) (node (node (lf 7896026205551422750854) (lf 3178861) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 1008925627905540248) (lf 13872528070709319761976)) (node (node (lf 89462576903014139050622984) (lf 100067638165556) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691421873) (lf 140202833862815) (lf 17249067201))) (node (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 12953460905) (lf 138553095848026) (lf 12953460905) (lf 12953460905)) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 7969714099905612644488) (lf 3359103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 6241820693) (lf 16040911023)) (node (node (lf 1306066984232058915) (lf 16643981319) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100905971885) (lf 9224371956933029675162) (lf 16846250203)) (node (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 70925010214945) (lf 3227907))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 106390194929469984315408416)) (node (node (lf 1234000593027235859) (lf 3178813) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 1540279456911376406) (lf 140203773485231)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 53332555817045) (lf 14020102025498287898684))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 15369789603)) (node (node (lf 83417800140907063963435012) (lf 3342673) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571364) (lf 14832738507) (lf 1630363545496281162)) (node (node (lf 837756402579759250) (lf 12482723845) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 48934106603545) (lf 15638077617)) (node (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 1135030266232520908) (lf 1720444884026638398))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 1062977070778040516)) (node (node (lf 100615582834835) (lf 3440993) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 14027448519) (lf 15906726061)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 9224227824150619963546) (lf 66526426767385) (lf 991333)) (node (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (lf 70922862583869) (lf 69825364451407) (lf 70926889590881))) (node (node (node (lf 1695879) (lf 3522863) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 1071984270166999206)) (node (node (lf 48932092846103) (lf 3375481) (lf 48932092846103) (lf 48932092846103)) (lf 35737953542185) (lf 15101206735) (lf 61030076833839)) (node (node (lf 53330676293657) (lf 12886007872) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 12765570287955624935450) (lf 140754200363192)) (node (node (lf 101716168335525) (lf 117659824472116) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 140202699612319) (lf 17249050817)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 138550679928886) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 123710025179345)) (node (node (lf 10403111059) (lf 3506497) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 119311441649815) (lf 16040960233)) (node (node (lf 15235113123) (lf 1187924) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 68725718605909) (lf 139104127525053))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 117660629778496) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 15906513101) (lf 9224444023324234498250)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 66526426882121) (lf 1071986469257216176)) (node (node (lf 30239321546787) (lf 117657945423896) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 1135030266232406172) (lf 1153061709118554334))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 118208171532435) (lf 3359079) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 14966972619) (lf 139104127639757)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 136903762043081) (lf 1024085)) (node (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (lf 70922862567457) (lf 123710025195735) (lf 141304359002361))) (node (node (node (lf 927837191354318982) (lf 3391797) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11215908654132681342992) (lf 128657222615126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 128106595147913) (lf 1908841)) (node (node (lf 84628054252200188107194376) (lf 3473785) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279119913) (lf 8265082710607389065360) (lf 69826438291503)) (node (node (lf 123708011454617) (lf 14362402902) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 122610379350219) (lf 17114833147)) (node (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 106115288670369) (lf 9371954918371161129118) (lf 141303956119745)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 12482936890) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 14161240211) (lf 3375433) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608667668) (lf 136354877866086) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 120407194837147) (lf 10200743941) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 999917878962176150) (lf 16040927441)) (node (node (lf 125905424130211) (lf 15302008932) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 105181121531399715324264476) (lf 1139548160517701820))) (node (node (node (lf 1122439) (lf 3424537) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 126456722931776) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 8707854109071898132676) (lf 9224435015574619766954)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 66526963769429) (lf 2056419)) (node (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 69825498701915) (lf 1148555359906676926))) (node (node (node (lf 1679493) (lf 3424553) (lf 1679493) (lf 1679493)) (node (lf 11879702695) (lf 14630469716) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 1612345848116068390)) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813337) (lf 16040845519) (lf 15906676909)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 136904298930329) (lf 696373)) (node (node (lf 8486322024707295297670) (lf 136350717116456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96718788228421268288176160) (lf 140202833862871) (lf 17249067257))) (node (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 106114751766697) (lf 123159932829786) (lf 106114751766697) (lf 106114751766697)) (lf 119310502109321) (lf 66527500754985)) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 14698569923) (lf 16040943791)) (node (node (lf 8265006124671624741008) (lf 15301927012) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472885) (lf 122610245001371) (lf 17114816747)) (node (node (lf 101716705222793) (lf 139650057355316) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 70925010329633) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 3490121) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447589) (lf 138554169589866) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 16712016041)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405299277976) (lf 1777753) (lf 15906709713)) (node (node (lf 125906229469349) (lf 16912621692) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 139103053766861) (lf 1720445434923434078))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 125909316706469)) (node (node (lf 47832447049751) (lf 3440987) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835849238) (lf 6376005711) (lf 13429788191944442740780)) (node (node (lf 14832607389) (lf 15033171973) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 66526426865689) (lf 1859763)) (node (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588483047582) (lf 69825498701903) (lf 70927023841345))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226795) (lf 15704342612) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877768) (lf 131407277777063)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 35736342749209) (lf 11275395112) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 1117015867454570648) (lf 141303956185273)) (node (node (lf 89464347826474012186542088) (lf 102266661453876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744829) (lf 122610245099727) (lf 17249050873))) (node (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 7084346957107568115856) (lf 139652607492186) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443753096) (lf 66527500509225)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 12544200349672429617172) (lf 17114718415)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 9224371956933029609626) (lf 16846250171)) (node (node (lf 8560118009301034107016) (lf 12214501430) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 106390194929471084095537232) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994520702001000833058) (lf 126456051843126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 123710025212121)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 138553498501216) (lf 12550856883) (lf 12550856883)) (lf 12175328513094859710530) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 12617996333166656798742) (lf 140203773452495)) (node (node (lf 12013854883) (lf 12080783412) (lf 12013854883) (lf 12013854883)) (lf 35738356244535) (lf 53332555817037) (lf 141304224653533))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3375445) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 15906480331) (lf 1630363545496281130)) (node (node (lf 981871590655615122) (lf 12483338298) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 53332287348809) (lf 17248690353)) (node (node (lf 8412526040113757855876) (lf 105563317338136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 1008927827197264028) (lf 141304358887615))) (node (node (node (lf 7379382255801213173892) (lf 3391779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 8486430125394151096454) (lf 1062977070778040484)) (node (node (lf 100615985504407) (lf 3490145) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 14966989007) (lf 139104127639781)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 9224218816401005428890) (lf 123709622509769) (lf 991317)) (node (node (lf 100617059360931) (lf 109962437656616) (lf 100617059360931) (lf 100617059360931)) (lf 35738356162593) (lf 69825364451359) (lf 70926889590849))) (node (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 1044962122311188646)) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542169) (lf 14027432137) (lf 69826438324303)) (node (node (lf 87046201075363972919820304) (lf 13422878792) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665325) (lf 1558297154291458074) (lf 140754200232120)) (node (node (lf 92919941079177) (lf 119858847760436) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 140202699579599) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 139650191573046) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 141302345490641)) (node (node (lf 12013723795) (lf 3522881) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 16712016101)) (node (node (lf 10404368998033204142098) (lf 139269) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 122609976631447) (lf 17248936173)) (node (node (lf 8338730055520019054755) (lf 14630920282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 53332555767885) (lf 1153060609606910172))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 702645114753925252) (lf 3408215) (lf 702645114753925252) (lf 702645114753925252)) (lf 1499191) (lf 14832738501) (lf 9224444023324234498218)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 48934106505241) (lf 1153052362329948336)) (node (node (lf 56627600613411) (lf 119856968712216) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 1826911) (lf 1153061709118554302))) (node (node (node (lf 630789) (lf 3260711) (lf 630789) (lf 630789)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 1892455)) (node (node (lf 118209782145171) (lf 3424615) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 16040714443) (lf 139104127639725)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 119311441666201) (lf 1024053)) (node (node (lf 6715398561535624495238) (lf 125355600674856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 70922862469153) (lf 123710025195727) (lf 17249067261))) (node (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 119307280507029) (lf 3506553) (lf 119307280507029) (lf 119307280507029)) (lf 35737953443865) (lf 14698602707) (lf 16040943847)) (node (node (lf 7084274890716363292816) (lf 14630838362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 138003676373211) (lf 16980599019)) (node (node (lf 128104447402121) (lf 128654940913716) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 9371954918370892693662) (lf 17248821441)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 9445746397716005191888)) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 138553901154406) (lf 103916265447603) (lf 103916265447603)) (lf 1679437) (lf 136904835899561)) (node (node (lf 102814874558611) (lf 10201636888) (lf 102814874558611) (lf 102814874558611)) (lf 7084382990303170461848) (lf 972895731106496662) (lf 16040927409)) (node (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 123709890977997) (lf 1153060608667254972))) (node (node (node (lf 1237127) (lf 3473689) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 128655746220096) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 130307766132963)) (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861798) (lf 1695823) (lf 9224444022773874507946)) (node (node (lf 14832378013) (lf 14362386518) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 53332287332377) (lf 2056403)) (node (node (lf 56628540137507) (lf 128653061865496) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 53332690034719) (lf 2105473))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 15033172052) (lf 12819243183) (lf 12819243183)) (lf 99135164195684672269221896) (lf 13208364209916567142438)) (node (node (lf 7896026202252887867526) (lf 3391851) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136309) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 136903761928345) (lf 2039929)) (node (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 96718788228421268019740704) (lf 123710025162911) (lf 141304358969569))) (node (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 11879686313) (lf 125358956118106) (lf 11879686313) (lf 11879686313)) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 14698569875) (lf 17114718439)) (node (node (lf 8265006124671490523280) (lf 15436144742) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472877) (lf 9224371956933029675210) (lf 17114816731)) (node (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 70925010313297) (lf 3195139)))) (node (node (node (node (lf 73733) (lf 3244303) (lf 73733) (lf 73733)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026930679425286276) (lf 15504023779)) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 15638012073)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 53332287348821) (lf 15906709681)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 139103053766813) (lf 1720445434923434046))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 13422461000) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 84022336846697872777953286) (lf 3178845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091751) (lf 7449747535) (lf 15906726117)) (node (node (lf 8117414157133615939732) (lf 15033475168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 66526963769417) (lf 1728691)) (node (node (lf 100616656707747) (lf 98967321215016) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 69825498701855) (lf 70927023808609))) (node (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 16643981396) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485861384) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 31339772715033) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 53330676293663) (lf 12080701492) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 1117015867454455960) (lf 141303956054201)) (node (node (lf 89464347826477860678582280) (lf 105565196386356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389105) (lf 140202699612375) (lf 141304224751841))) (node (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (lf 1663051) (lf 15638257893)) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 1761367) (lf 17114718383)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 9224362949183415074970) (lf 16846119099)) (node (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 106389051217826615441096736) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p1080715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c2c48e83cb03c22144429880d100623ec4368679124a043414384bb107e0b2c16784b70ff20bfc1c283ab103a24a44aa805f049e0a541e6879e8cf32c2c48e802300420a541a683550ea624a44a8894105fe1f842e0c68f0ec90f2e0d489210cf20914585891d0096243c00089090796017c40e87f9107e04342e0882f0dc50f2e25b84bb0796249225dc28710b20b3a1e5c4b710d224a41e583c70dc623f425d48699222242c17f82cd073e0e74036485f8da21e4242cc91112160ea41d3806c909f1d2448e482f901a21f41944431835202d42188b108fff0bfc3b34679870a0f1c16682ff12511706133815b06960f2c1aa892912a20bfc3f083f88977099c0ad887d06520d2c1e5892905fe1fac1fc4431926a06f40d480e301c2050c05a82b5036a06c44a288591082253446f892d126a2514026804b121e009400f80050002242425d805f1036207440f87f50ff21ff4433883f11260434218845b112a203443e8329079609b225dc26702b6008c01084bb112a225c406880310fa21b42e08329052a249448e8b0912521fac1af830907f11706133815b06960f2c49487eb07f21656184885c864b1a043b1432388b6081e404889c83b31b1c3b78790837b06a405a824b03b206f40da8921040e19d443442098faa2552103c9210286081c19180e1016a008c010801f03c2214c401886d052a24745858844837b07640a1824b040e0c8c19281a901c6038405a804d0096243c0118021000600044848945163a24840de88491096213442787f50ff21ff43ff88bf107e217c40f882f021e082402f80c1090617042ca866d0cf22534585891d052a21ac40688ad160119e633686791282187c33286670dbe1bdc2128955163f14043d285f9916223ac4804595809e012c0118021003e0784428885310ae20344018807117221b44768563052a2474585894d0eb617e43a387430b292c764a281a901c603840ad80b51222242c027890f004a008c010801f121202e449a88590cda2c4c4a688df125a19ec4a0861f0cca199c36f86f70df610944aa85f50df201b447d880d10d6225414a8457123a2c5402f881b0fea22842708165163724a458cc309162f1fac3b245f58f3e1e943db85f50ec6152449e4b1589b2136c49e85490fd2175c30d4b138cda19e433e8941125a187c21d866690b324d44a2890f004a008c00f80051212078442c8809113a2c4c49684bb08b6017c218881f11c6224a589c8df108907660d480b503b22c46490884110d12c3e496842b08b52c36370879e9607170421785008dc7099c0ad8023004221ac4728295123a2c2c4a6875b0f6e0f3c3a1892912a20bdc3714b018a021094333861f15ff1d4c4a04869929a2186585885d8a8e24722d9c4250ca1151e3aa893083b3012c0a180010496081c1918547021e07640d480e301c202d405c81b50b6621164a688418e8e24c22d9c935128a081c1918325009a243c48488df125a16cc02f881b0fea219c584826c8b67013448780230042000c25d8897100621b414a891d0b662c24104885d0fea219c13644bb804a007c25d45b38906099c0ad804b121e009400f8b0912522c0c43487ff108a059c26d85b308be225444c880d100a22e447d88c5108217e42b14841861217f43d0858912aa25443ec86e386ea0fe22a3c1d9049606a407180e1016a01344878003121220f441f88410fea1fe43ff881d1056212c430805f04122bfc48e854712421b8c466880d11ca2c2c4a68b010eb52c2e13f82fd0595151e43381d90352038c07080b5004a007c05c81b5126a25142a3892d16162534580875b11da201c44d84ba96172c0c584c165127a1524583c687160b1fa43b1454790ce10ec46f894d16021d6c472880d11f62c0c2a386df0d1219a2581c04d121e09b2580c867009a243c1e7826c95ff06a407180e1016a00940118021003e0a54435886d101a200c46688970dc602e40da8935128a1d244a688df125a12ee22d84bb08bd237e21d868b0a9a199c39d85168a8f05941e7893d156e151c4aa85d50a311b8e0018001121203040de842f0dc61942103c04d0096000c000810d040e210446f886095fb12bc02e4afb8fae15543b34aeb894a2baa57cc6490c8e12c436a805c95ef192432384b108352bc62698af095eb0704346866695e7099437c806c95e309940364aef8faa1eb2576c23300b92bae253878e95d3082c1a24ae7875e0eb40364ae58f9e1ec2571c6250e812b863e78adf8dfa1eb256ec0bd017606da56dc2b715b3194c56bc87715ab238446841b7836e06e43fbc7f7000d2b4e3e787ae95a3048c2bd4acf81720ae2566c1b5056d2b2e40688a69593167402e4ac78f9e1e422a7c54f0a2d2b163e7878e9587207440ac0510ff22052560c62d09221ad23f9c00700a21fcc4798812957f239447e8870957b1b6402e4abb8dae0172367c6cf0d9a017255cc28106be0d0a554c73d15512ade1c9879e8fef017c3fb88f510392ad640e805e956723f44724ab188060ffc3564aad89e213cc00d4aa9838a199a16bc2d715522ab40ce89f9155f0bc44e04aad95520b8416e819d13892aae5558a670a7e2902555c5290a5a2912554c2d1054a0b5e16b89f905d2276a16bc2d705ba277a553caa71552294c2948a56955314d42918a66954f297c537851f15092a963a2874714b1) (q (ReplayFast.packedGroup 6 0x1fe441f810f0b6a1f8c49e4003816a0384001816701722cb4494892102b6008c00f884f127a21741c283a112aa16e4420894d05fe2d244a887bb0f4223ec40688510fd61d2c3b289410cda1a5c59e4b4985fe1f843b28861123a2d1e3a9868f12812cae0ee8af38d3a2462430c2ff0fc21d9400e837504fe2c2c15283f902fa07a411a868f03452176494892110ba253417f889305920b3448e828915e621820f5c1eb168d2bce48587e107ee1d9412a81eb0d0e074242ec92912422d343a4891d0fca2d22427c9291242056c427882915e62172417c82f0f412bce3f3891112160e741cf806d003a0dd413f82f707f20a94165823502fa078c0d181d10da2139433f8af30e51213e4908b2b109e2d363a189509697203447d87a0909f24a449087e7109e2d261ba82f707e52d1e0ed891896870dac1a14b3f850e0b22596c165127a059c05c892101ba02d45968841129a2cfc5a18828968b0bf43b34b4390ba2d06485801d04fe2c2c17e82610eca24c43a889410d021a5c0e8801502fa0a94154837d015d2cfe3ef8828967b077448c4b3b8fd224f2218c773122200742184b3988b6246421581c5128917662ec8b378eda2b82596c1670172248405a884116572534592c89310b92c863478762962f1dcc1a1489384fe0bf4164422b900e215a0b3c15b020a02d40b3838510822534449892916422554115892507262c5c490422b84562172590c7d910ba0c241f9837510512c6e3b98ab896131b7402e48f78d1a0fbe188876484570c24140835f15720fbc19f82a50efa08ac129817f0435224e49a815b016a242c0b2893d1126255459584689127050c025800112120e2c1c7810d018220fc47a882a8beb23e447b4167926a000c07080b5108225340b389450bea0adc4908b0912522174488890b003a2c2c42581cd03960e7c556806d0886146c26a89310ea22504421c61f0d02198a2fac8431232008c00f887110ea203440288511202076c0ee8267161219b4494889312aa17d458d86df123a1d4c3a787eb0e56250436889509127210c48c8b2510b921a62a487ed0ec5210e346889290532544376c74d1261059e420894d126a000c070814301ba02d402580011212193c45f8921018220a4415882d0fea1fe43fe8843107e207c086810f02ce1bb449e816512522cd442e46ed8a922cc442e4167863e24d43278aa912aa2444485804b121e0c04590892902ce16d437684b710d2070c036839f162f212c42e46ed921e242402f86ed0f4a240440288cf162e194a590c3010782059449e8549037e1da457fc91d0d2e2bfa45fc023003e0adc438880d10a222fc48c8b2103b92aa65548b2c81c70bfc3ec83a105920b3439f81cd01c52cd617f890b003a09fc585884b04c22cce0e8801502fa0a941548373015d2cc617e8b2f8fd21d9a596c15b121611a449e816512520bfc3ec83a105920b341fb828904aa0742234c5490fae175430d85150a3213c4262876308d2111a0dfc5490602242c00e827f16160b240e181bf07762ab42eb851495530c040ad890b155224f40b289290fb20e8416683f703d61d92595c5490fae2ca63438762962f19b458b4b278d021da258dc023003e21c4406885103ba2c243368b1a964b008c00f81dd161219b449487d916470c243b24b218cda19dc496854d0ec61fa449e8b1d82ca2c0e3f5892895db1dc42bd4aa98a921f5c2ea861b0a2a146426284f10ec61a84223487d8f7e21362da87a0909709fc17b82c88f4f07744288355901a21c415b427584f60fe2071c9111216038c0dec5e70bd201b2071c9111216146c221866100da0e943d94003816a06f457680b90006248448c81a9070a0b341808b1d1299000e05a814301c2038c0de8aed01720d54336892109fe24640d4815b01ba008c010884b129a0c0458582cd0596247439c873d050e1d9449287b704ea0a54001886b128a203433288fb0dbe1e9c3cf8954909706f457680b9124224640d480b516390d5649084ff123206a40ad80dd00460084590894d06022c2c16582cd123a1ce41438385124a09d414a886d1006225c1aa800312890f2e248858086ab0f2c012801f0d1a2aa4212843508b624b213ac911003a0d2c1aa834d12a224a43f087670eca1e443c983f90d4212cc13a805d0b46156a001c04b121e008c01080030002242414a886b101a21f44568329049606ec425884d0ff21ff441f881f021e2c0c02f4b21924224640d48b1d8e922c0448e4b158bbe1ec2589c5e916231bfc0364b0586ee0172580c27f05f20b2a576c935037a2464420894d117f1a74449c89312520c4458b48a191f222a244ec30d0ed1224e0b2893d0a921da43b1830d0fbe2474430c74f12a121662a48b04905f2394371c8fd11f519e62ef851a8b2b23b43ad41bd835202d40de80b9162110c63c983470f22168c2598aec8797242c00e828b0512006a0dec1bd0352050c05a8935079625342188861124112ee17f8764886306a41e5894d0cda038c0ad80b51222242c027890f004a007c48482b5036a06c44a288df125a19ec4a0861f0cce199421284430dbe1bdc37d895500da17d447d880d112a115c58a805f10361fd445084e102ca24a43f583cd8b2a1d921e5c675162625120dec1bd0352038c0708143016a012c48780230042007c0008909086202e44908841129a) (ReplayFast.packedGroup 6 0x19b40d481c50d422514496842b0ca91fe616880dd112a210448e82eb12321fe43b24841912a09fc5858893073a1d943fc883f9622242c00e864f16651fe63368025003e23dc3508b0f12891ba63db86e90f421fa42dc893c8dd307ac3f488fb101a23043db893d0b7218042c88930886310ac28041eb8fba2542025c0dd0046008400f80ed106220d441b880d100a201c47d888b10ae226c37487f9123a043c1a5804b12aa10c449482ff07420fc41668267035207ac3b2404b803e00840768837100e215c44d8831101a23ec41a880511161ba43fc891d009624a417f8b470ec920f61cb8b3e8ff30094011801f16160bf40d487650cda2bfc0ee8b39125910c6082834b086224941a9834d12a21fd448e4431850e0eac427404b803e00840768831101a23ec41a880511161ba408280dd00961ef43e18951127a10c449287f5123a0d3408747f59682224a218c28708620d2c1b587a7821e2472025c04b07ad1ba63db86e912521fb43ec893d12aa1c1e2dc87a08dd31edc08283d307ae012c4aa87cd12a22d441a983ab1249012e025890f000224243d0879f0b92170c1248b2c8a8f1474298852b0a5e253449e892d090f1fa442e40e18e0e1eb2026c43b0cc50016420804b02860004484804d055e030441587f9107e043400180b5129a00141c2832111262474070810f05a20bac17389191252093e3f58166837f1b8c460410f8046008400f80ed052a093c41940e58f5e2c4c3d84005929a012c0a180011212013415780c110561fe441f810f021a20b43fe881f113e24d400180b5004a008407080e505a206fc15a89290ece152449e89310b0a13f445388a9101a200c45c88fb118600144aa83a1009f224c1594005809e243c00289090b6a158c2ff84b900be121c37487a4897f098403642b585a20bbc158c1671231082640288c4837f03943f587b7063e24a417382ef123a2464104802500421e640df893d126216d42c287a109fa2b2c47d40e5804a008400f80ed106620d440188051152222c4628547123a224c0728b450a9224f4498858509f903963db80e507421fb43f08955127a25442da85890c0103963db892907a60d4c4a887cd0fbe255449e85b50c02161449840e1809a253428e8547123a24c429b8b311279013649a800302862484070892901ca0ac415a87a7009a21121aec4bf0f39013649480230042007c02680ed106e201c42b83cd0cda2caa026c9290046008428e8889123a21a4429880310da0a543a78321009a012c000810d107a1fd4442835c90d31474011801f163624b42a0893d10d21d9c336831116792c6e3b18aff8046007c33686a11679222618487668f4f0e1408287eb129a1d0c3a48951123a1f4c58d895507262492127c8f910d9039612780e5108a130c1e642e38b9a1452159c75512390396127800301ca0d5416882df05c624644a681678d3a1d92072c24f0a3a03940b38023003e1d9c3b183110cda1e9c48c424f8006050c010801f0f6e2bfc159888901da20c440688fb169a24f45a7804b121e000448487a10f3e16f42da824f16592d363f387ed16992bfe001888915fd2d3e4aa87d30fb22d364a88743129923be4778839919220e257fc35505c61fac4a643558042007c076835510612226498853d0a6e24f43f6894c81c324d407084b7896e22240b3c1671299222628e89310a7624b442ec69b0ec520a6480880510ea0ada32cc6e10cb1207643888fd1111202640288e88dcf23cc41e44c38d0e1a744a281b5123112de25b894d10521f7c49e8537126112de2a1893d0fc62d32122c6a11139059e29e893081c3248416d80030042007c0768831101a21c40708385056e0e1441a8805111620c440688fb0286059c4a882450f6e1f1c3e4894d127a152457f4245870a2444485804b121e000448483d307ae0d4c1228925021a20fc3fc881d00be12dc57389550f42130c3cf4167907220244778835100a222c4198803115220c440688fb020a009401081670dce255442e894d15fe152449e89310f8613f41e985830b0a0d2c4a4c9390ee21e4a373c833100622a401280210eda21044a68aff0a9224f449884fd0b06161449c84ef0bbe15ea0dec5830af5038641a8805111620c440688fb10e2050c08280b50dce03844a88b53169e20d4402888b1066200c43689111216008c0108b51052a24744a483d3070e24943bc82810f5e1ec41a4825f037925263e387c9129225325a9cb4f0e861f544a64b5186960d6c1a9891d124a0a04427c77906850386070884f169f25545a4c38f056d03863db87cf12aa0e3c3cf83d704920382373c143016a0ad45a489510dce1edc3e387bd0f9225344aa8949927a17542a487b10e6e1452373c835100a222c418880d11f60414025890f000224241e983d706960d6c1a98245123a24940868281107e0d0c3fc87790efa20744aa894900be1b9c3cf4b49907220244778835100a222c418880d11f6012c48780011212059c427895510ba253457f8549127a1f0c1eb87a10f3e091426185b5165b017c087881d11ea20fa57fc7670ec62cb448c830d15fd2cb60da8b118d0e251242ec7c107ae1e7c3ad82670dbe19b43a289410da21caa427c91112161db43d787b10bd2179c58841678f6e0f5c12280e10f9e2552070c7b70096243c00089090f421e7c261805f103a))) (q (ReplayFast.packedGroup 6 0x82610488e8925b1d444ca49298172140a492c1830e810bae3e182ea92430c04165491d861a1d9248cc1cb0ccd24463b885990f25243e24a8580909b0e2c426490b8eda2b1a484c76d158923de3b6878e911f241c1e9880b9016223a478c6e10ca1230e2dc879c917f1de43d748b98dc2194a458c0b9070e0ae2456c68711531f743b2483190e223f4418489f8f9a1e3a04fc161013e039a44dcac300bd225e05c82ba912b027407448858dc20e3c3cf481390260142437c201040a159c2b18869820e042c24284810fe5153e39b80c90a9d21861ff84a30841012e274804a90af023c069485386f22c12427c4ad09521912422c6fb0392199241bc837107f168436d878e906f2c243c787910b462c121e6c4430799045608a8578905b12bc20d482189e2110440f86630a361bec37c80d100d9207e00c84410cc6199c37d81ce901b29fc2a48a68900b12bc21048038df61cc2400c0370076146c4b647f58dda1b6c36e87f48ffb187c32447f98dda1b6436b87f58c2601743d3c3790f251bb63c7879106ee184a337c66f149219ec4e8466f8cde19c44e3465b8eda1dc455085b514f1184e2cf8ac88bf70dd415345f78872198a2f9c6890cc9151e09b84b31579130e275847a896f0964394445791c2226a1e6c6f90cc50f262d88600878b08ec02e4391861e1d9a1aec30f0ec90c8e191865086ab06a416543218de22bba175c5b905c70e3c3d042cd8b721c1c15ac5f90a010ace47588b0856323f44564295833a1a4c32341eb8db207a61bd879083b70df41bd8aba821f10ac3284025897a0d72000c00110890076140835f0549000e02f88011041000600182d1004a0ac405a80010172248400182d1096e009441f89290ff220343b388fb01ba0074585827f0eca059c087893d0dda25441ba8861054a184c0be87970c82213a087c893074225541cf838504fe24442f887070f7625441ba8861054e04cc0b84023919a23f444a4003800202e449080b5096e008c06e893105661fd4001402396762484011875f163a2c0c00f802101da20d4402888b1062203447d81db11260b2448e8287021e0d3449241db8f6e0e141e9870712aa1f341d5895106a62492011cb1d0045038e42881dc80472c0c00f802101da20dc4038857106a201444587b71242008c48e8321021d008e011801f11262c2c13f82fd070a06a43b483d30cda0d2c0ee82a503d22462060c1230b01013e27782e2800302d4000802505a21d94027891d05d62bca027c2d10eca0ad449480dd0d3a1a1c48c8b3505be2482012c9310fba000e3a68950800324d425b8003016a0094010801f03d600042a4893d1262038c1c281db1252059402780ed018225520edc1db1152200c1c88b251241076e012802109fa160c2c8858512a224e43b8879306ea0aca027c385071e013c49040e38a9a24b44988549127a0d544aa81db1252009401082cd052a13f44548803072224840718aa887230f344298023003e19b42618b2a86ab152449e89310a9a24b40ed8929004a008400f8355059a0a542fd84fd1152200c44b845f0cda0f321aac549127a24c42a6892d03b624a40128021003e0b3414a84fd114e22a4406880311f6225c3d085af0be616d422b8939084a13bc28d4295804600842c185910b0a254449c87710f260d2c1ba8365123a249414a886f0656201444042cd804a008400f80ed1066200c45484fd0b0616442c2895112721dc43c9834b06ea1e9a0edc0250042007c0b2888501da1f0c419883712aa200c40388a9113613f42c285f71272115c27785df10d100060f580010a8e24a2000c1eb126a12dc05a80250042007c4988355070a00044aa865b127a059407680c19066200c45484fd0b2216144a889390eda2c52000c0b5096e24d40f58355028a0e14487800112120e441c5838f124a2484060828705922d1418082cf105a247448c81a90ffa076c40f880d00be23ec166889f128a21ac1e483c5021d227e14382cf121600740e58aad0a2e197c3b1465b9222242c2ea85150a321cdc3b187b10f5a2bc432d814908d10d5649887670ec61d543a8891d12820bf41868681124224644a281b5117e0d52442c0250042007c0b280ed106620d440188051152222c27e83d30b0616442c2834b12922542436c3fd088d21ae375879c83d707ac5814869884a146a0f5c4b712622cec0128021003e05940768833100622a427e859103d5216e17e876890ab2d2c41848418da6017241ec8f103ba1ba6405885a8a8f222448e8b4707990f0e4758854859b16bc2e282cd0a29076e0118021003e214443581db07860a521adc15704c20eea190c35b03d50b3627789388007000c422404b8da61cca002c6d71579000e00180050a8e02e449080b500960e14449891d0dd224a417f883d059a24943f583210eca043c17587f91232203446688408dd30e1408282e7021e0d2c190835b124a25441438b168097001405c89210006151c0a180b500960b4437489550faa20fc49483a10ff2224c166880d123a233417587651082246241fc2d1004a007c17382ef123a246458581c50eca251433686a1125a210421583238646234a374c0b50286000c00280b91242151c02582d101ba1ba415a89290ff22034466883f0563247417582b0907f02d413f8b0b11260e743b28841107d213e11e81a29083) (q (ReplayFast.packedGroup 6 0x11461ba8b10852f2d640718977006e00e4029895f161625843ea80e512ba06d459d89670cee1db43d786df0ca623444708877052e1c34485837506d625944b1844f85b20e961c382b6852f1db43ea87af01c6014c4af8b3b01ca24b457087b10baa2d3c0318765061220040cac96b0da22d7a072c69d1239038e570892d0eda1f540728ae10faa2cec496876d01c61bfc12b87ad0baa2d8434e80e304ae1bfc3ea876d125a1eb42ea8ae116762d842d783b10746090c57383850f1a014c5ac819516ba1f543b6892d16762b845ac80530f1a0e1457380e304861bfc12b83a307621eb42d785d516c206545ad87d50eda24b459d8ae116b2014c3c6838515ce038c12186ff04ae0e8c1d887ad0b5e17545b08195169a038c1d187d5052e0b4416c82df0ece15444d34297836a038c12b86ff0faa1db449687ad0baa2b8459d8b6116a21cbc33685af07620e8c033838500a60adc438887711fa238446588c110a2234432a8751167a28ac49986b9000a04f4212866d16761e4c2c1813b13c628fc52b82970c6a064415682ab0ec20c3c39f88570a2d0a5e228844f08a617fc2fe83cf03bd0656336868f16a2250c53b8a33140a25044b98993151628744e7872f000a0b640da86c103b604a415b8a8d0f2621cc43b858311f2238443f88bb11a2159c43785630ca6042419484c109020d3c44d40e3925a2b84573838500a62d643ea8b3b0eda01b42f483a5076605240a98b0308d21b7c5a7829709e2111c28c8551121a0654071866d0d1e28cc5028a8b136621b44e740e396b21f54029819503a61cfc39d876d15c224b403685e906422cec3b282d1062e200436886d9128628145458a471366273c10e8aad036a00fc33b818f10e2064447e80e2832b1cec34e8765061a247c4f58aad0da20654323490d8faa014c486869d0eca0c343a889e2921b2b84496806d0bd22d640a987d516760a5c27884470a32154458186df07660e941c2866f0ea228ac52d89fd13562724436c2ef036a2b6a400c90b0e660dec13e42978faa17a458186df02a61db41d983a5125a2b84573838516b22cec58a85150a361544212886d088e10243a08b6512160a6c14b8b630eca19b434e8801146626cc4e782ef121920065ae8b4d16ce1d4451589fd05de20025b3c9a3134e0b644004b658dbe1b44386876505a20c34486866f169a2d6c4008b5d8ea2296a5adc75113f92d363a889c8921b28145458a47139e19dc400c1b5100e19423c6cae1125a1db43ea84ff0bbe13bc3d88b030642200437f806d029e054c2bd85810a3616743c6405396b22b843ea8b3b125a1db427f829300a6177c27787b11606200457386ff00da0ecc0a98b1480a70a4c3ea8b3b0eda1d4c5a68011002624344ba868f0da21d943b1878f1216152409e882d00a60db42d38b63095606840f88732969b2b84496876d0faa0394570892d15ce2d325accae1125a1db43ea86f7163a2ca434387af0bd2142433484bf807212fa5abc6ff075a1eba570c76d0bce2b825a6c7d51676014c5ad890a9677153442e4053969a1bfc37e86f1125a1db43ea84ff1676014c2ef84ef0b3a1ec4400806d029e054c2c0851b0f1b101424a405396761e3409e87d50eda24b45a686fd0dfe1bdc5ac805b00a608ec5ae801316ae25d44168b6296bb01b42f487b10292054c23485a696b32cec09e8b4d0dfe1bf4149892d06fe2d642f48b5c96c71a3c3264b598faa1db449686fd0dfe1ec41ec83a50eca01b43478b5896bf1d444ba4b3b925a1e0c3ab89090da22cea5adc6d116a92d3e3888b4e969b24b43b687d50f5a1ebc2ea85e70bd22d345ad87650ec615442a68b5f06020ed412b8b618e561cc436b84ec96bf0a4c18b83b116bb01b43aa896a96b71a3c5aa4b5992ea2d5e3a8896a96ab1d545a9c75314b12d4638e8b4f89da12ac3c74b4d8eda0e8c1bb837907b601b4486800500ba1e3c255872e968f25f40364b15962a146a205c57b0afa102c24a481b91e6206a59fc3ff09292cee59f8b41168e1d4c59d4b478eda1e4c48481db0ea22cf20edc94303b627aa5a0ca910ea2298259fc7cf0faa2a7a59ec76d12121e4c4f1893303b52cee54889430f9e1db44848793000a0df44f5875514b12ce63e68b02931b24b44c6499d8faa1d8a4c6c98d133923ae3778662915723ac4554999850e1d024c6c74d131924b64c68999125920d6475883496672ccc4814b358fd6222244cc8eb113121ee448887a96672b5432846ab8d560d22598c09302492cb630f8b2b84fe1d02592c08d06852c763e786f716052c6e2808651162f2b544594b15888e005c00c840916270a443a04b1186d60ed2587c9450f392c16310877d0e812c0e3b687ac93331b4403e807b0fba1a3c399493d927a266257fc61f033a1a143244af387161e7a56ec0b905b624a41c78acb926a0ae227cc015003213e22e0c2fd0b812b2615c8add056d2ace33f864491f723ec559875a958f19f43ad4ac5837e1802104c1650f961804104875a918f23244634ac3802e048c4874abd82ca24a430082b111812aee1408342919b0c0c080487190e2233415b8653070a1b7c3d7480791a2201c43b82b6955315343b4499582ca18024aac1b50ca52526480887591d621d24a2c901119f23ac467493d8e8e263249cc3930f4924d645a88c910f123a600a80170c61) (ReplayFast.packedGroup 6 0x187c33f8646975f02e44dd48018ee21e4c3c788010af52eb636787909757133459f4ba98f2208ec0d048219042241a5d3c5510ecd2e86368864a8b1f163c5d041ab8356017a5d2c0c90a292e8e0d981af0fed2e8626e85fc973f1924322823d03412e76427827c973703241644b99836a22e25cbc68f09752e5644088bd172721bc1944b91827a169a5c7cb8f14ae14845224b8f8a3e149c51f4b8d8bf21e725c5c80b120d2e262158b1a970f1a3c3234b8586261daa5c1c3930571134e269844497031b4432242298cfe198a0c9c193069e09ac100822896ff0c0c3b347f382161fca5bec68b0ec52dbe3b7898f8d821e3a35dca7f14d216c453b406d931e004c007801100d908a635d822896cb0c0c3b24b4393ce16c44f242e996860bc417489be9687271417689de967b2cf45328a750b86299a532c5b50b72299259eca8914e616c453e465b8cb62a12106c20d0d652b0e26384d108f5260e4ba84090a2d26063a188b48a0f02e4283497d839219aa4bcc81b0d59249e03584cd0d6e249c10c49778d12198a4bac03b006e145a4b8c15501b125be268844a92cf21444b3496d87160e4c4fc48518f422594428496b82a204924b3ca1105c627da4b2c3930f41258e03385ee92c318bc4afc2830e81257603280610bdd256e389871b0d5925660aa80d492af24d415d495392a6255c29f85451361255e52285431351254e54289b90a82293203bc2a7055a0a0c0d1404780ee011a4a5c94b13820b6c4cf494b85de0b644d14947819e0b2249fc059024924ee01d80390cd5248e0bf8922926f0aa4153823b034524be345876892571a543b449278d5a08cc35b4923845e068248dc38705b206d415b881d07a1245e3f28b6e903f18a440f48378fce20da2a3c6290a8d23e63bf8ac28ff31dc43fc48f58f76230a00dc937003523ce499895a91c724ac4ac48e1924623e2464c95311e922ee49f88f2916b253c471489192ae2382443c94b1191220e49788ba90ff247c45a4865922e2242431c947110d21264a18882908b246c43f406f924e2192036c93b10c501263b98844806b244c4244027804e00d2023c0270091011601380448083009c023402f80de00bc0204013802601b2008c01100d9003e007806c803725b400d495b92d6006a4acc965003523e64b0801a91eb260400d48f392e2006a471c97d003523864c1801a919325e400d48bb92ce006a45ac95f003522464ad801a910f25dc00d488392ea006a43fc95d003521964b1801a90c725bc00d484992b2006a031c06300350186030801a807700ec00d40398072006a01ac03500350196032801a806f00dc00d4051910e0142003c8e3000d20464718810904f23d4413484791e621220bdc8f902f5021647c8084907723e445d482391f221fa128c89104a1208644888829033224441d4817919222d2114c8e10451094643282508453218c114417b908e05ea042c8230109014640c80508ff7205c02840078ff6001a40fc0131041151e009881e836f00cc0db407980f2151a31ac03b0c692b0e27b8ac28ff31f943fc42e78c422d920edc6d103b5027e173809e910b1f044424b258ee61e4a57bc31516492bd618a8af6908b0a045a1426d8c56211205fc07304d900c601880be837700cc0dd44e18c562bd203ac07509c1137e03a84de8083007c02040a580420292554c695155120b63f08b3c81c70c2400e407d80fa038a190c77506412016016882c89db00b4402444b8076112a222c03b0889112601d8448888f00ec223441f805a107a024c035009109f603e84ec815f00a405740b1805202c203dc07b04f905be03c816e82eb01e40ba4045806a01120bbc07902ed011e01a804682e301e40b84af180762bc2069c03701a5035601b80d481b300dc06c40d7806e035a0e9c03903a5073e01c81ce81b700dc06d441b805a106a059c0290165069e01581a682e701e40b941d5807207520e8c03903a12b063bd8ac0884300b4210441d805a1072211c02d0845068e01581a2834b00ac0d241a180560682588c02916212cfe2518b3e90c300b44304b7b8d2e1da25bcc6210d92191a5bbc16505ce0f4a5bac13d0b5a016c1c14b7394b21d1452f4b718d821e425b7c77306ca151c1fc4b6d8e5613243994b3d8ee62cf25b5c51b14a52da61fe866691b3238446c48d791f2235a5b3c4190c992d9636486ad094619125b0c1510685151e3c885470f25206e36186c500b9017e40d805e96bf08cc10d4b5d895e192a5adc74314c116fe2df87a096b3170c2804b518e7e0d0a5a7c58914a92d3613381fc921b24343014b3d86ca1e42592c6a1162b155c3b54b11811204b40584187830e06141a04af78086155c0804ae7817226aa570c015051e0234556833f0efa086a56dc6e10f392b2e3508768955b0a3c592492d89de1d0248cc6970ec9243626c847a91fb106432248418daa2102468c7950e361e4a465c77b0d5d21c60e282c690db0e4c1954857956e1e7c428c38b13f120062bb823f025e2bac02e43b981722b2c38643b78772019c1db478d8c562462386c0b90a5e141231ac445098a134c39645d586860cfc3be825f043511a62d085a300b9114e02c805b06fd11460ab83ba852f0aa41528139015d065657b802d0c91038e25684ec80a7014c071803700720184031895f16160a5c22881951215)))) (q (q (ReplayFast.packedGroup 6 0x31d6201842098e7048c2bf4c718ea6261a637c1030202021c06d447d870a1e82225c47b089611f2606c775181931b64fb8a2717322882635c2cb00aa0b22634c13b100a005c0574c678efa085c35a4c5f85520a9409c8c5e98cb0a041528c6386ce0da402e4c618506189415482a50c8e192409c84b118bf08fc02e4c5d861a0c3c0224c5b8ab6011423b4c59896604f402e4c5798a61dcc2d18469000a31561b6879098a71dcc3c9878f06de0012367c76f0d9e0df43c9498993120044007801311c13146311862511c1313e3f2827b0e6531366258a3b0f822a8a625c7b90f8e28f24c2c6650cc610d40e5803a92b302444ac4593930a0044009800f10c9058e0b185930c01312639f82c70596054c06a4c4788e6201257ec2a901160a5a004c00915f92fe60048bf897df00245f74b0980122c22365c0090d9520de0048836878b00241e24801801220025e7c009179d1bb600486ec978300245e04bb380122eca031c00900c52576004895c92f300244bc40618012018201bc009006d019600480648073002401c4975801225d201dc009007524ee004893a930700244c1484180122102234c00908d10de600483789037002440d429780120a5a002c00900091fd600487f490a7002442947f980121fe2309c0090c252be60048af880bb002402e46cf80121b3a622c5c30f39310e2518492866708c41994c41825e04925c9c82310762e4a61bc7e30f1d245e117821887e31ce415341278ea2212201ac035061203ce61688b480f304c40934035801200d43f2837500c200e401b806300f209ec13c83f10f2e1e443b98739188223cc15383f3027602bc0798889186d0fc600480050da2068c03b82a502761ce43c9407980121f941ba891707e20fe46208079000a1ce409982a69883242c3c8873905960efa61fc6270cd530f615382ab061a068a61dc5b90bf923de3e888f6987305bc30c4c378e8e22d261ac41908ed30ce05c80e69863154c5be4c2f8602059a614c69d0ed52e863be86270e062e82606c7010f5d2f660a680d495cb111c28d494f90fe22d24a1c0d1059d24ce10c86ae923f02d41aa49138b86140a3edc15f11351f663b68ae48f6b16c428143a18fb21d920edc7b50e261ec2027c0c90a96013a02ac26103a100b63ed83a10f5d00ae3108bd8805324d4282400d86d60aaa005c525125100266068c29129e0034004800b123e0154014802b0556244c01689330e9a1d44464894303b62d8a616c74711e530ae3ee8b2898531d1c4994c2792020baa612c1b111350f4611283d0984709941de438d85a60e3405e82b898431d9c3b18697062d307e37d825b0cc9217e3f3885e983b096c10d4c1b8b6a1e842b38385020a0d0a60cc2a907b20aaa60bc87b05752ed63aa88f290ff1d2443f45bf8e6e1eb21c4c38917690e561ca85be86670ccc10c4c158ba21ec25d0c2150d5d0156006800b0012015445a873d005a00ac3a1874511922e844a14c138df21992608c5490fda2222607c6631133199c37d81ce88bf00fc209888b1132117a603c551062a1d9a5ffc52515b92ee62e18adc90bb154c42e40558012002c0068c07119224cc39e8bff001a01540158633177221aa606c75512650e6e1cd87d90f61301e603874b1285302e0a78580980f1cf4016802b180d30263a688c8980f1a3c3244c058eaa21fa601c879102e24a2600c14b02e52ffe3a8894297fb1f0c2dc89668d971b2c364805c962f141458b865497f710ac33b803f0caa008e011845c878f06d405c842b0cee00fc38688b3116e08ac40c887b03be03ac1e382bc97f30dec1be805c95fb1e443c7837b06fa2bf21e2c7910f1e191c09e83c488970ff42254bf7868608c41a44b5f95760d1c12e8b5e97eb067432349919322004400788ba91d7189c4754bf385fa0b1a00ec3070039034e0a680d2849b0ae412682ba972f1fac5cb4bf18c82190c25a4bef8022004c01b47ff8fda1ffa5dec8cf021d2eb63f6855317792c2636d8b0885db0bb431086c7005600b432548378ede2eb21bcc7710fe90bb63b781d906f220da026c61f00990b9617682e514712fb6343876897a70bbc5e94beb835e194a20ec3ff094610721e9c38b07a52d763108b5d0c42192c32387130d222ac420d4bdb8ede2f6a599c557125521ae323864b0d2a106a375c6eb08522ccc435492f8aae24ba466c0c90aa223325f4c38b0f412f7e5ef857697cf1afc3224be58c962f8e49186b496ef13dc2c5c28b0e8115a62c58568869b0e2c1a68b7697c318bc3a04569820e159a24dc567093615a20a8c151012d2f7e0a8857e893f180c24f860097bb06d454a404d8d0601325edc6c70f292f66363864a97af13bc5d24bd5829617ba5e9c38b17a30d4c1e9c16507a5261e4c3800f0026004443f4b4f8b222d3a2e4c0111089008600888b4803f231c30040018042007c00080e88b7b13bc2a88ba4856b172415a886a804b16f401240a1814203b25e7c7710f261e4436e8612979b06d44ed4bcb8d1201325e4c5b90a052f1e31086468f4f187c421844103291bb63d386cf0dd92f162ab8bbc978728f41c38a0e9783072c2218bb2804b00942fe46ed8ee21bb25dfc54d16f92ef634a87628f4f1dc42cf87a6974f0c4c5d34bbb8aae2df25dcc6d112852ede2a6847c976b0d340af83d29767004c00780389763) (q (ReplayFast.packedGroup 6 0x352628f85251361351e5338a530a6e26b2681c77f1a8a12246814d458efe15f419887948cbf190c312828d0efe006420d84a3095215f426b833b0892197c0c74d438842107c254846509ad35062378d3f8952106a0dbc1b7056d25e602e848d12f1337e140877f0d5e1b0c40d86b398c6337a358c6b30e6a1ac2640c77b09ea3202568c4f715a134f639d861f0a2e1454268898c9a7706cc372865283c300440f046d78dae1e4a006c281001934e6397872904a608b4349807a9897312c51c87bd154134de02e83710e3514a62d885290a0134d639e82a8873f187c0e0839e9a6713cc066851a8fe7041c3f94d058c3e3412698c0c5063934be01c82ce95a71db437f8ad29a5b0ecc06582ce9a5714f429c89a892870ecc4a14d299746199a1cfc6850ccd09ae068839f059d089e12b872e83c3003c009889082c3089c13581e0814305840504d27819e13cc28d439d873e12fc13f82f7073a2d3c1654d258e621ca411c807a9a4721043964d21892233a2221c4410886003c01d4d1f8026003c008801a9a3b1f2c65f4d1b827602ba68cc62b0c5200da68bc297015e015c0d148ef85ea00fc3ad88ef01d120f617a803f107a1d6a68ac4c5088927660cb82a881ff011c2ac80fe8e472a644ec89f515fe2a4a10cc76f0d661ab40c682188a5b1b84296471b815a0a9a1b9c7230e3609021b8c37306e20172689c57b0aee046c246805c9a2316d42958adc9a1f0c0c18080449a1b0be413f8c5e961f1b8458788b89a171e4c3c786d78dae2fe2684c3d31716323a269c66509a6199a683c7090f5d0d8e2d784d10f3a19ac3708a6a86c30d8c1b0805c9a0b1a0c2fb4d038f2a34061b78cff86da017262bc7cf18a50f463f18c56844f089c1e841ad85b206b45a44c59950a161453c493d927a316262ec93d18b9317e49e8c5e98cb24f46324c5b927a316a62bc93d18ad314e49e8c5298c324f46304009927a00225fcc93d17f12fbe49e8bee961324f458446cb927a1b2a41bc93d106d0bb649e82ec878b24f41e24801927a20025e7c93d179d1bb649e86ec978324f45e04979927a25e2008c93d0021003e49e800e802724f40094841927a2102234c93d08d10de649e8378903724f440d481f927a207a002c93d00091fd649e87f490a724f442947f9927a1fe2309c93d0c252be649e8af8808b24f40224041927a0102578c93d15e1017649e805c80f30d1c1a0814f00f133f649e8b5d001e004c008803b0cd133ee2d8843085e70bcc298875a99f3188c31288b4847b24f45fc8791047a0aaa010c93d0026008267bc77b0d592d1e49e85e30bca2d1a67ac93d033a2fd432484b118bd33ce3f48b3a98c724f46314cf1827a0e02571c76f05cd211639e873b0e6a2b8c31188448b9324f400985c899df24f45fc86d111f92ff649e82cb0cce2ff43324b6182ae2d82676c38f072628ec0718a2499d710a426d845c99d31ad4356825f043120ae06b815880df24f4008800f002601ba413c6ad19d21aca018c031014a209c4154ce98c5e097410c46cf927a1b3c3c74ce782760a9a626cc4d153d339649e86d111fa0f12671c1b50cee1952614c3110fd630a2670c73d0e7605540a84cc9829a332266fc11b068d337637089ee99b70ecc1d8898684df09bc3974cd9927a1cac394827909d211a4429879699af054c04b401f82ca007a66ac5490a25334e3708c9299a312442224ccf894a1252666c5810aee04c40924ccb80ae16b2664c08d0249331e49e87b117fa1eb25a7c93d001e2fba53acb4f14ae163453a4cc590c216042bb8131095e16b20e1c1c3058d20c61808349030a0742073c3b10e0a1eba051c2d30a3e02e40518165159e20c40734cc3927a0044009800f1191323623c847b095210825fec15315e12ece02181fa9747098c5aec93d17650f1e29783c6928f0f045fe47a78d021e9a104c543041116a614589468b4b169402c85a8878f0b641e346738d7e2d72019c033174514b6339852c97f714bc5fd4bd38f862f4a1e9c7c307a52f463e48bd08f4f01343d3420985e608221a6c7c30699163e299858e924f135449349838e76260a4bec62b12f92d5e3bc8b5698cf18bc6334c3f8e0230fa199c4cb1919062e0c58332922f05fc48b40d3811a034a660c93d0022003c0098862997f24f4008800f0026238a2fbc5f719792f660468bd8997b24f40078013002224ea25fc93d097d2ece0088bb2997729845518bc914e132e61818b32964b0d945924cb787260ada65ac771125932ce00a8197052d32c62da8600923f20d41e180eb123e0772657c1cf0ccd2da65b4841a995b100420d4cab851a1d0261dc1bf187532a60be8666994f17e43834ca584fe032417d82ca994709fc14b8c7f002a31aa650c68f1631327e18582a8860b067418282a4993b19fc3324167862a059a64dc17f034532661b587948cf313bc33c4c9785e21d6a2f9c6f70be52fce13f8bf2992b13bc4cc4bc98a3e2f22649c2d90ce206d43298c9191aa21ec5a44c8f8f8616d41714c8d880a111a645c4f30e81309e1598c268a0f16e42958acf126a141a644c5c30861321e05a8892990b13d43a04c8389ee048c3bf857a990312442bb4c7f8552021c14b498d8812111a49ec98d127931f6091834681ef03dc059452d8a5a2e2244fc735113d31ee1ae855a98f30b8c63bc1651589) (ReplayFast.packedGroup 6 0x1ac6ca866b124a0e1433686911ac724546d38d629b5302ac04b4da78e8624523f8c5cd08e21fc26d2c27f18fe0b2a681cda305220eec0358b3f003a18742bb87711a0524565508a9b149a29bc54a8b0d08562514478400180022452148cd6d0d1e0a4218eca11142e27dc5098a1f13860f1c4d24291863a35b431c87ab1b46178c2e88471167e1ddc3d4878f003a36943a0857f0126369c14883b119861d0c5a34da78c722cac11383b49b4b13d427b80f29b4701a459f8d6a9a071ce418e8d6d077601ac59f85791aba340c00b868f0c86312c1558d7b1ab5340e1dd806b167e15e46ae87390c86049409782ab1a050c7600e8777063a368c27a84f70c3a01841da4da38af615dc0a78b3f00d60ed218ec7771ada190c31c801d0766368439f84f509ee00e401380371b3e0b2c2bc8d5d024a0164097812b083621ac15584730d3203ec18e4da18e8215ec2bb80931b3d2fee0da8bfa9b3f2cfc1ff80649b3b09fc1544cdd99ba27b26cdc9490f492ef65de89009b33330c3a180209b2f1774009800f12e936562328d92834f069c5f44d9387fa11126c6ca9d0dc22a5a6b9c74b109111c623884a904f935b61f08861168235146b687a90efe00743f18d8d09ea35ca6c8c6e117113636430841f08e6363427784f712b936363bf857f024636064ba895c9adb1dfc3c7493f8a66299a1f1c03718d50f864308d6b1afe00746c08d6d16820f8c1df83bb07c224fc6c4857709aa36326c7c27f0bf536363f28d8507b61e5a1f1c8611ad6362c49f83e30af10f866bf88610afe15e439f84f509de13dc20f803712ba00e423983e10595362e2f185771b1313d427b8064927f004c007893f084136163f2872e988331043ca4d8180ce35b4430801d0c3a15fc5a0857707c63604239825704ca01ac6bf8d791b09361e3a88747151d361639787e30bde145c664812f0f290f8e3d4878e87c30f8c1f04d5d8112357230ec4f509ee018a1f0c3e10c39360e28b85ee9b03107c2118017127d35fe23884a908452a363a28a8c9afb095c132837107ba12a43974d7b80b2016c1c04d7988ca0ff420f4d778a1211126a4c27d0e5d069e5c58bd2803b007400c8d49034e18943218d77002204840ab8579167e12346ad4d77851a09846bac213031d35961d683af0021069e6a4801d00321084430841f00b635940ab8011042612fc146877f168232646ba81a7031d35d63bf873b1ae71e54198857e9acb35145a04a8d939e2a2c5468a05161a25145cc4d49803a35943488d489ae3099412e86ae9a9300746b28471003210844308d6b00b2005409285791a9235b42bf84ef0bde30dc5a04d6f8fde1cba0d3c69f034d35b63b88b409a93005409285790022095c13287a90e5d2d066a48b409acb006420f841b0c4a190c02c84a31aca35ae0ab814f0af315e439b857c9acb004425f8d6504ba1ce40c74d65802a004425f812504ba15fc39f818e9abb04b4092421d80ae08726a1caab149a29bc2938a849a071a3c625cd650e9e1d0c4f8401d8032340c00e84891ab525e62778512803b340c347801c85130dc417b82a4803b01a400e806b1a860efc14483bb1a06190c3128019002a0e1433686910cfe1fe420d805900b604946ae857d0b5e17742e784d5154e25e432f821d18961e840c7890103520acc6ac8b0f149610c45364d5d80d2005402c812500b601ac1dd87f9077e0a2431287370ef615e410e85af0b9e063c0d48d5d15462a7454b8c4b161d35766ae8c4b15421f145444d5d8ef635746ac8b0f15361d1c52e4d5d8e862a826a1cd03003a01a400c80151a86049402c8d5b8d22106a681c019083e1a6c00e80191a05350e3bb85e30af9340e430806b00d2350c1dd87f9152131361f183df0e5d312e6258d5d153d312e3dc87bf150d24966258c4c905f2a343708a8a803b006400e869b0d1e107a00ec28d0efe00641c2866d124a189434886430d2619fc20d84a318ce356c00e85af0bba173c5538d0319321fe43ca878f065e1edc0c781a90cbe20bc6ac8d69161e2a6a6b4c2e90eb5340e32f8d59125a2a7c5278a710a5a2a72496c7430e9a297a32fcaa10caf1d1c531401d924a356c00c86910836128c63380590cfe1a4c3218625051a1dfc0358015070a19b4681892d0afa197c19d83310dbe063c00e81d3072e195a6b3ca9f1ac71d1c53046578352359c6b18ad50cae35626b3caa10e862a8a6adc6910bc61bf4496865e924b0a343bf806b003219b42108861083e016402d84a918ce1a2434f89250e76350c6b385cf09aa15cc6b481a702fe32641a3835f1ab535a626a828d00d600546b48795003a1d4a6b4c5af051a0cbc0c781a903a60e5c03d872f0f6e35845528a9b161e2a526b3cd03152335245484d639206358c6b2ca9f0e9227ca6b1cc4b0f3d350e2f186fd1a8524963bf857f0aee0cc42f1892495232a7c3a28a909ac32a846afc7451525249614680150f2a1d4c492801c8ea735243a94d5d8f762a126adc07b0fe31fc43974d59952a1d1c52d4d578e9227d200ec06b00d20a9415580af003a0bec1de4d55836a2c3a6a9c30d05491d4e548875313e535465518a710b722a1a535ca810b7229aa6a7c62b0e81195e45c8657149610ac5364d4d8dc22c6a496c625051a1dfc4964d4b94de16e45424d498e961d3452c4d479a8e35244d5852b14ad))) (q (q (ReplayFast.packedGroup 6 0x28841c58a3686772a442768908809f003c092401d809e1a3c027801d095e089e34d8422834b0a040d2404f8f52013c3bf84f511ea0cb41138643003a0cec309836d0c12100c3fc890b18da0ef2304c25d04ae090219dc2270c86013c3bf87a909ea23d419683fd07fe007425789810b36017430484f50efe160419d833104821c9438b4981844e0074257804f0c8616b409d87ab0cd523d620183ff09ea1dfc35a8d7115620cec2c081571301089e3d4840307fe013c3bf801d1522184c11382110d69089e548804f003a12bc211869f0d1235fc3d4840307fa0ffc27a877f065a1fe447a84f50efe19b41138999077931365528c1998ea297a113c385074e089c3db8a8d151e2a8454d89d5152a282c6698a38951b2a346af471786e609041138717124f135c00948f5875a0ebc00985e30dfa135a3faca6d0b722a0a3f8c3bd065b055c19641a5851a06923e3c7c7150e2a7c3e58a3a8f8f1f1c51c87c915091f1e3e287c714611eae1408d7c8f530074305cd6d09d90f860a98b4e858b184c1b68bce809f00741628639009e1dec6b88d790ef600641f0892702ae004a1f3c8f5142d0f8627a877b002e12441f0404f858a1a3c02743bf8fc21fd21ddca6305131d544fa404f8f520b146bc84150032013c0ab801d0ade190c2578c190fe20a2430985990bde01ac1dd821f0fea214c1f3824085130e1433683bf0512312a304c5cf0c1618241138012877f055c1db87ab077e17bc13282570c1235ba3f8c2c51af2013c0ab801d0c8617742e6801308e2097412b87f10c2609043c582268fe3312c00e82c51af212bc02785cd0b5a04f409d81570bba004c12b826508e21ea432182ad189a1fc26b1c59b00b91ea66bc804f02ae17443d485e3002611c41134c198cfe0b12492c283050a25d2148ca5d1b2e298a027cd7909ea0ffc00e8017052216043b887770e720b1420a83fd0c8612bc33686930cfe1a3c6ca859b009e0edc3358c1906e202bc18382a4809f365400c805509ea19ac1c28289009e146c1608da485130a244928d629b2f2c3452d4d958b5a312c6c5c13b027a0aaa3d5c0690f55361617c8d9c9af30b1400e8d6d8d2220126adc7490e8e278a144c27f0511148e29e8523135931d63aa89f08fa71ddc3e987f4967f0bec6ce498189aa004a113c265044d209e4138a870f8628ea413c7bd0f7628c23d5c06b077d0f861488580865b01a40a78b3f0b010b1600e84af10c235e46bf84ed18ea108c00b84f508e60a445a087710b020cb40ab861309ea0b1400983bb09aa09e46c242c582ae1664035826504ae17bc6c283b7196a0b1428b432f97f22c4a196c1570f521eac2f1822700250a46098814f02490076148877b065a35b431c801d17b60db41b7832f00ba128c35a401d9ada1a444138157065a0a443bd8d6d0c7235c400e8da71302135400983e0904f0cb41488d6d1ab6209a6becc6305553516424874b119126063bd8cf70d621cec19d857e904f1dec2bb85790e760cec35a43e18d1e003c4c0432d85221dec1f086391ae200744138157124e004c1964c7389de365a413c2910ef60f8431c801d19020cb6348832c873b053c03084f70af50cb66d3841b00b633a2106c265041a209a148c01d1ada190c6d182910efe35f41ce878f0f2a0db41b7832d06ca01742518419082e30b46a28039006e16bc3d483bd05961d746394981930223221cecd6d0d1e0e721eec94516190e7600e8d6d0c860a446be877f1b460e741ee8d5d1b3e03cc27a84170afe0cec198811b00ba09e41204c958efe2b446cf8576873b0e746d18c95077935f63bf806b04ba095c30e8b3f185a15fc03183310236105c6ca4d5d801e13346164c958c720e741ee85af18da1a44639c63913e6369c61688b50cfe2fea636c2870efe3212616c77f09ee31ca5fdc8910036221c441852d10c527ce3bf8c9487bb1dfc5688d9f0aee13d4079439d9b460eb41ce85e3168e004c0078c2c873b0eb43bf8da315a2367c6c58d9885230a441ce87710f1e0f743ca43239536293454a89d514de26e4370842b007e0c8a1cecd6d0d1e0e723dcca9d141a2a5c5cc89d68cd719ac530875513e519ae3a7874d13c50e8e28d85130aa2034a1cecc4b003a35b414883a3073a19ac33f85af0746368c1ce83bf00d62cfc00e861d04ca0a446b68643070a19b434886931afa31b41838c4d09b211c42e68d6317f61ee454e8aa314e22a5c2968a4e97f7293454a89d5141629bc5fd89b88f731ee432b4c6d854a0ab439c8d5d0afd19ae6d183bf00d62cfc30e86430c7236842bc87391aba3064625458b943e31b44e1439d9ada1a3c6b686430522162c625827f073a0bdc15284d5098e0f6c1ee872e8b170a446d18d6d0c860074335873f09ea13dc2c58c05980a23ca681cd0314c5369e25183ff083519ae6b686431b460a4400e86391b421ce4625858b85120bdc2518d9d1aba15e21d1c2911ada00741d18da30c7219ac2c54d5b89460ffc6ad4d8986e20aaa335c4f509ee3624479868f0e8e00822c5c7771b4636842f18013001e330c3a688f28523368c6b68639003a0a441db83bb00d6187459f866b0ee21e542bf812f0b1604926cac24100b919ae6b6868f0cd5340e528852114e519ae1488d031b460eec12b826500d635b43f8866a96b71d1c5ad466b8c72368c1dd826504c2) (ReplayFast.packedGroup 6 0x2a8454a8a4d14721c5c29986eb120a231c2c781630fb6180218cc67f10c21fe4349808d082a03cc00e80fb0ade15c430980b11a0609bc2cc85af0cda0c6438b89010e8e20244e48a3f14ae28ac29f8c968633040c32b426f86da2ba2058c10301f621842cc859f0c2603cc04685710ade12bc00e80b10f6e2fbc429827907ea11cc5ea410381f621842cc8613011a178c2f287cf08e2004c37f826e816315ac55380170b5e104433684150d2619fc3fc8559180202c462688e51a7225f44c740b1808e0db45fb8abb050e02c418c8d5b02060c8a079c08d0806006407d856d0ade12bc560894f066a03cc6748057046213b42d6456b9b0e2dca276c95b0f2103ce108861310c1023607d85710ade15ac00e808d0c16312c27686131aea353c14780f29a9f0a341078348954b1fa45524d038bba178400943358b9e174c00940fb81f6340c3b88d7c8483209c5518a890f9228f20d2c335034a0902681cbdf01f531063a58a3297bf1a3c5a041c78f3a1b840e3494f8ef6024a07dc0fb07fe13d400b894f10c21dc42bf8bdf188133fe51f853f14ad313637182b10e2e29445398a991a0610c244bc9fd112e26aa38bc7170f392fbe5f78aa114721f0c5424bef97de1f043df8a3097df2a243e58a3c94db10ac2908b1a929f03ec3bf83ff09ea15fc08d8861129e3264626494f882e33fc3ca475384aa0902355cc63068115f6505838f147114e629c8a4489af231430044c785ba0b844e24473898e135439741c7946e0b8c50440fb81f602343bf8d7d038d107e3ea8b56867b27d44f68b0f13dd0cde35a833d0e81071e07d868f038d03ee2be801d011a135c20f847301f6182c19b44738efe319c2ba8572866f0cdc239873d0efe15d4355457d811a1dfc305879518950cde19b84a31a02312a19bc77f0afe0cdc35a4573851a366220fc4d70c16107c62544d789ae182c62644d78c72135c046877f01f632aa26bc0fb011a182c64a8bab08e730b44a7444982420d2220fc0fb011a1dfc689836d0f290d8e1468d4e81f703ec20f868f01f7182c07d8c4c838f182c3a940fb811a03ec23984ef0ab2182c1e88c4a829b28d41c78a0681f719fc3058c4b011a0f4427b80f309de2a9c046877f0f2a0d943c787b70c1613dc348841b00b202c42548da70c861cfc39d801d082219b463389090d261c4c02381c70b5e15cc60083490426061422480fb016a05345f7836311ca35a46ac8a4d14de2a846c88a9a86c716bc37182b10a0629b41b18a7288932a9c6cf41c7808e13bc55384f70162112439f873b0efe15f426b8121038e05cc06d80fb1b3f356c191c3231541366610b83489aff0a043a04d758c721d02305c60b1afe02343bf8c991681071e00881c71ae9365e09085d30af135fe3478d7e9b2b27f43a68a0c9b072a8c3a68a629aeb35d40084d7f811a1dfc64c886097f72fec45a4d7d8fba1e3a22cc03f08b135e60a680d49adf2404467858a92c701ac4b14d6d839a0b1a6b3c41d18d51ee63dc8aa2971f09fc17e8d9d0e82060c49b408d811a290420fc69b083d2906347808c927f2e3c520893f14a5358615582a5061e02ba60ac7770fae30524becc9712f92a465428a4d1542350c5378b310e0e17e421849258e7e24924c7c747145523ee227898f10ed113e0da844e811b23ec6b6808c92fb1d1c4e448fb811a19fc4be8d61011a21843b8878f0f2a1a443db88fb15421dc431c866d1b4e1fe469884ef0afe2f7c5488cb491f725f46b0808d10c21dc43c78d670d221edc33686930ff2195c3a38a15147e272452b8a2b07160bc429f88fb05212f765168a3517ba28a26b3c8610ee230da6b0c08d10c21dc43c786910c72369c4ad47b98f72251466947a99502286c3d48a309a7334c45504bdd8b7214b238bc7a10e2e1b845ee44478a2a1344223453189ee14c25e1cbc3144d34c65118915071628e25eeca1f071628d20a6c15502992cc66a58aa0829b05342bc4aa58ba62a942bc46a39a72232a1f3c6a315e628941f38a1a954b051c30c42f984fe0be41524a91825e2cc24bec90910c114c639f82cf16ba25f401c45238a4629bc52f85251371148e2918a530a6226aa4c7cad519c525f639f81c7059d1f163e28cc290c324b46b3425f84be27f234fccbd12fa24ea20ec087006d097e1c38a2a81271ab412f86b4811b024c54884ed083a023434f841e883b1dec39d898f10c2256a046c093083a1194239877b152213b4484898f0e261f8c046496b94220e3c4fb408d89da1dec210886100b2016c2bb857f17be08644b5808d00d6360a410c82106512a3628b808712e9230e16782c71a6200da351ca3d145a230c518441d883a1a8c377862719ed0cee5388a970862293a049c01d0cda0cec04987370e7e13bc2768421083e218402c86890d3e2a443fc878f0f2a1edc3f18453151a15e46b08d7903522f746ac8aa513aa06d45054bdd8e7e0b3c16382fb12b12a366648d7d1ac235e454689d517ba282a546cd6f151935f616781a91ac235e65528a9b150a2a5453785b9161d35c65368a830e2e1c1a63ac39313f9024e54884ed18ea107c210877110c215fc02c896b0d1223a404987409adf1d146364c758ee231d26afca85137214dc52f4cd3944a2a5c54e8a0d0dc22ada63ac8610aed31b650e838b14652606512838b14751ea63708af28e2f)) (q (ReplayFast.packedGroup 6 0x40a2bac2810d660172263c2ef07a512d614786ea893f0ea41d3802086c30a04631836080e301c403983d688fb003c2e443c397f21e521bcc23700f50d863bd83430682046c108805c845f08bc64d4007800e15aa19ec7e30f2d051e0a3812b825605ba197c9cf12aa2812113c0b501d5088e06784330075087e69589ab0a8a28fa0ddcd0d1af60be2003c0070ee22182003c0070cbd05860b081ba800f218400387b706f212745f741bb833e184c5ed416184761b1c310819717f212346744125833e184c3ca407580d2174c205400d91b2240a003c861003a1b440068125000e1884325819f032e184c6748bdb091a2fe2003c12510c21274368800d0ff21a44349866d000e1d1c52d816100ea06ec3708a5c837719b434986910ff2087c157849d0da21e0c00e86330aea1d6c168847d0a72067c309878f0f2a1c845fc849717e211fc0dd89d305e228da0ddc227120223fc46788d70ca61a9435482230406081435e88db108e06ec1788bdd1461089e38b8af30f5216e4516421f9386284419e8c9682c30d840b086e113a6282451b8227098e113c55f875a82c3215c48088cf0646194a003c12510c21274368800d0ff21a44349801d0cda25344bd8997152a288c4ea8a4d14722a6c5428d3107161b845868901120a241c1e18875119e231c405844f043e22e45f58a0b084e06a413f807508fa12d4652832f05a216bc4dc807f007e0f4c0b2800702c20d4424f87fa80eb01d46a1457591da239456a86e315e61c5c51885af0b7212d451643618b1625141b045598eaa297a24ec6d10b3230da22ec58102621b2a03ac51d09de01d422e849d1a7a188c31280cf1b0114e613f864b0552188c3128d66896b13bc03a85b30a7111ae28d846b0a2912762e6845d8a3a13bc4bc8bd70a2a0ccc4a985770b02166c664407589de2caa001c003114a116c22e849d00e911f613f84ef1656188c312863b1ace34d219ec8e50dc623b456a8a13143e288437088f1021e1e742128a170b5e13bc29c8b2a803b18fc00e4331973206d41c98806863715f455042e9949e28fc2c88a4485cb178c56f400d81f6218400686210c961d4c16286210d261c4c49188ca858b0b143c740c186da184a00dc3a9074e0042006c65f10ce18ec31286230e7a1cec43083d10ff22fbc34886930cda006c67c812301820034024841d01520e142af8d3d1229030654d8a3913aa2a544f882e5124e282c06085af161e06a4461838507520e9c48a85dd001d03060918ad10182184c48a838517ed006e433863b0e7a21841e887f917de1a44349866d05d232641b5800d054a11cc168875b11ca1b8c00d85af0ae211f4024401b8c4a188c39d8bef0036019409180a90092160418d83850666349c3fa42e990ce18ec31286230e7a21841e887f917de1a4434980fb0cda0ba42d78331108a1e3c3ca872106de0db402e84b50aea21fc19e8749075215623a4c349183a230a19ec74913da26fc5e6833c908b184c2b8836d17ee2d84304800f18090cc6034806b00ca17746ae81231a86184c5fb8d69070a22d2174c2e90c4a188c39e873b17de253c00d8ad10f2a15ec1108845110e218c01c88e30662249c1678c508037263439d859d11f210f400d494f80d201ac032812315a21604309833317ee11cc1c283bd1ad2349c45a486790ce218455080fb0c961d4c6ab486790c203ec325875307a21fe45f786910d2619b44338a95153627545268a3913e21b841728927141627cc6a58a6f177a1e72493c1b519222e6245ac8e50feb1b8c5a58a6b161a1fd2433c86101f6192c3a98d5a8fb70a3c63e47539932067c30944238502048c2118ad0891713d42bd85770236122c02e46eb82462b445fb83430b02163c09e86ab894a16b232bc3071a6d008600780208c171bd410a88ca8b1f165c6b1456f8666146a2b6c013169e2b92247c48f0de633da2acc3a7001d03064f986230c4a030429ccd27087902fe02f8867017d13b602d8cca88e733fc29a853888e327345418b991405006e311862517f6006c2dc88ba887b088428d44238b021294631837395760d1c12e821a865f33e43a0864b09ea065c45a40c18666030401d420f89de1604091820f041600ec21e81028443188c3128036843f2a544788a9a820713d400981210b0103ee07d801d095e040c3448422820719fc00ec1030ad60074081c0fb095e040a046c08d03a100764308771003a1f3c00481259ab6306200ec0fb10c216641108a41082a11c4321801907fe184c00b859f09ea00743b88581024a019c3fc821f0ce62b041188790843f2fbc32186390cda087c1978b2b1ab634e2197c4af16260cbc1b9800888e303ec1108a4107fe21842cf84f5003a1dc42c08cc907fa146a1fac96d17850d865108a27143e284444289f6866b318c1408d6084431a3c3bf8643003a03ec25786911b4e106c27a83fd0b0204c4090805d10c20db45e787210e2608841b94323939206d44fe43198f560a0411786aa84b71bc45584227949614fc54142218416249a0b1c03b006e146200ec0fb095e0074081c68f044d03ce1b0834481632d544f1875113d5023612d8752803b03ec4308599020600743fc8bee803b15ac0798103003a03ec2b7857110c2184c04680b11a0609bc12182210b3216bc2c1866d082a19fc3fc8319129a25ec4cb8a8514be) (ReplayFast.packedGroup 6 0x7f613d804103f21d3452d888f14a507e60ce830d03ab31840fe81f904e207521cac555061e1daa095c619025615e21a8c77b0c421afc32286471b4e2f8a158c3150ed5063e49382db134101be3f485530ec501565a0806f144a2a5c5308a8714e228ec28f818f04822a8c6a8898117d20b344808a4f10ea0acc280842d085e01541588a0c80ab01bc543818f152e29c45518a3b048228946a88be912020acc65d80b514c2147c4c082cd149e19ac5a0804f05fa09fc65c889316160d4465983d700aa0cb439a8cf48563266c4bf895117fe2b244dd82d11665063e335806f16821ddc57787d50dfe1bf4158818f198501be03781bd8e9a296a037c66b037a01bc49f8b41009e1d3c4248a1b142e289c2dc83950bf2201a424c06f037a1d3440ec241127e295c5298a2b14c628fc1c582cc8e9f1dec31086bf0c8a191c6d3819f032e33a20e9c99d0faa31ea0dec74d00de013c0de81d30faa2d921a6cda70127024c48b86b483a7074c50a41bd809e28540518a53147e10ac47487d5062a1d92037c04f168201bc335874d03790cb6424857a837b06f42ab88b0837b09045318a5314ae2854515838b0e0e241446385b91a8e028c4d5898f05fa09fc1a8816507ae33d4300873503790c8652b8a531456298c4f189ab07160d345c58706843b0c3c59940a384be27f451589ab05b62072037c7771682013c577899d0faa1bfc37e85570f620e140e98a151436285c508806f134a0ecc0c789f7014627720e9c7770faa1ec457786fd009e074c13d874f19b5074e3bb87d50f620e14027876505a21d3440e418f8eee1f543d8804f0eca2bbc37e86ff064203940e9832d0e761cfc27b84f500c2065c57c821d031d0cb60a7832d0af6160425284950c461d0414c8648903b295c5298a2b13fa26ac5e8881d04c52afe27785490a2a33543bb87d7198d22c6187876887ef1fb42aa8b8484f70bf43b2426385b622c20fdc27b03f607f40be81d504c60984398861507ed249e16982d5134d21262c084ed094a33c467385ac8adf28ac12f8abf13f915b63bb84ef0a9a15b40a781530ade16022cac84914290f5e09682a7055235ec2ca43958482249a1a8c27f09ee13d46248961052d04b6044812d015d092618a8768804b05944b6888b118a24041e983d7004a18141ca8857069e0d4412484dd113521265308a6304be27244d58a2b109220745e94abf85b62f424c7ca6114c6272452989ab131e28aa4a9c95314392aae3a88a0495072c4407c48a58cee273a027c04f0d1e22924f0c0cf18d5276651f875513c118de3b88bcf0fea2fe229cc697003a1dc417e827f0c6e13dc27a83e304fe065c65989d90a7202b45844a6b8eaa277a452c8a50161292e5318a570f8628aa452c04f114a29063b887dd03d6184c68546378d2e0bf431b8b2a93d70e1464349d3915613f24dbc4ef0af615dc19983a292bf18944af46378c7618dc29c402380461942487c2fd121d1c8600787209323235416f80b9182d263e2dc81a692fb252415e46b38e1a02e416f86b3116d25e62aa8b7e8a5f148429789aa820305b42aa810118de054c1f9496182fa00e2166c42b0599254e3a88a14929f0bf44b0827f171e1d04635862d0839249e6b886e107cd243e2de8ca291d328ac50a8a3f13fa23ec4e448db98ea285246cccdd13e9232e52586e114a120be4178a92918729743708a62916b289452789d7147621fc50648a597be013a447ca2b147e27f443f89c88feb1b6c2ce878e8fa72a0c0b289b68b9306746c24595847604bc02e445d8eaa276a0ccc6130f16066417c42c5990213b42488c8108ba1722158c7f50f61076e2b58007058a0ac42b58691000e076c2f185d1168e1bfc43086d10f9e242448586130b3a08dc6a441db8562288c2b58691149a1a4c4ea8a95000e1ddc43087cf0fa60f8459b8a3914de076c21585948e931d2454a487f885623ea0edc87f03b60ecc010487f8762076a2cac8fb14150ac62b5800705620b1643087770da20b1225ac777075e0184247c4f709690b163e782c48677188424742b18ad6001c15886d11212242c309837b1ab50ac6003804f0ad61a44349866d0ba2177c55585e50bc616bc3bb8743152e275c5278cc314e210ac37f82b1005a283467182e115aa1652158caab13ae28ec178875b11ca0ac419d404f8ad61a4400e80070eee2184368849d0f9e2114484890b166e184c2ce859f046e08ec13e864b0e5e1cec31186ff03b6013c24a8c0a90cf12942c0484986460adc4fe48478f9e1ddc62b86130db23152422c7cf0de22c0a3a4c44f14151c86008801310910f862ef83e10e411c5e276842288d728ec5438a0d14e21d244dd43e18eee13bc38b846b05ca076c37f83e088632a2c2188a68900f287c50b843114250ed6034806b0dfa0ed43d9404f809e004c48747218eee13bc2ef871705ca076c37f87210ad91fee1d887ae8feb1bfc1d98cc28e43177c3bb8153029e1c842c047a9939e28cc2278a048e930594619472188d615ba38bc7770bbe1eb2389c3af1aca004c00788f28a87223c586453d8a8614f452b46c3826604d415345b38d8616ca355c58102761aaa375c25d06851ace43d82bc8d53004c4c8465f91d20a3c3a0463f985a23ca2e4c77b003218b469045b3891a319a2c5c28f0dd6335c007457d8ef618b4248848f0c16))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec15a81fd008207e407e42b58fd2154c275876b18ba112a0eac5531255066605d8a41168102ee058849d0cd5029e05380bb0ff2218205dc0a70ab2288c44789f114de28e4550800716622a5452f8aa717de0ad41c58a9117d2240443a82b30a0210b405d827f084a2a145e480b5120a231c3a68a9f0ad61b440cc81250c4a075417d8c6a83ab2a9c54289b90aba01140b2890c824b1b443b886470d9e04920ccc6370ee206640ce87890f2902ee1c58a5f152a265c4a68a0b0e922ffc05d89d513720b44021856b02c306740ea401d8d8e0584568801d0c95223e053855913e2223c54f81eb8eee1f3c0f586130daf1b5c484488f814e24b2428c62117cd029e42880a690ff27ac3d048518e962d9a0a5c14b142920763a68a708e971fe46508b40814f156405389ed14b62904228c74d152d029e2ac80a713ba2854520814b8e9a2892053c14b014d0f5618686a10ec90ec64d98a05037724a449a8262829701540a581bb12c61144120866b0762224c05a874d14e22a1c5518981194e32ea1d8c2410b5e0ec41ea8af50e9a2a8c51d8a0d13ae21444a4844e87ab0fd4120874d14e22a1c55182cd149d0ec66a3874d14e22a8c51d8a0d15ba26ea0a5c14b0377290419680b0829701542f285e30eee19ac0a5875103761f5407281d30d1e28cc53489cf140a21fc52341bb8eee01542f185e502961f5407285af10be351c3a68a711476275c50689bb1806113a0a5cb5f169e2d7458540fd916a29c2053c55913c60ec45208a4b14ae01543a58a590d1e06ec310874f0d7e0cec322864717ea17bc20c8415032e067c4c781550296018402e830f0aae029c07e41bb8d1e29845258a57111e0bf43b4881d1666263c1ea819d08ea06ec5b1488f94c228ac53185af14962fa44808875014627f422789c915ea20723a5c74b14c10ec61d88a4114c10ec602a85e50bc623bc3bb8a530faa2d4c07283b10146217c44745598f0615625c2c75114392dfe0f087bd197d209e138882696e71cc403e872a96cf1fe433548ef801e004c4774b5f87622d4e3ea86ff0f5d2bd62ab80430d422b0c2f7815502962bd2510c00f0026004444148ef802223ca3c1c7550f0629845a9832d8fba1a3c196876282cf1f740b3485f8d36155c4ce47838f060a4c33548278d3a1caa1e0ca2b0f92295a012c3c10049149e3bf852687cf209c1f3442f8d7e10ba05fc015017d20fe2f08c728a8b1514477483d8cfa20f23ddc69119c91b3e3488cee89171dfc24546a38efe123a145c28b1a59039e3ba80e68b171dbc36741b78fc607ac2348d0a817b1f9c42f883f10a502ee15c80bd017606da293c1230b150f9e3cc83e6859b149c16643378efa0cda0d3c7bb034d10be31086a2856b10bc15a49e18b32288205fc28b13c101ce03980be86e70a041b948ef8cfa23ba41ec545107908f602d823c96ab0a045af41618ef60582081c77f02050c6602d8318873b055c1ce453189ea14c25a6c77d1a251fbe3f78cd8928f0c7c4a345758efe15d2172c77705c910f639d843c84b71dd412d426f8ee609ba5a5cd5d19052c4e2938cfa962307345e043f5863e0fd20c7c3c1031d2afe2e68abe8feb1dc43fa449d8ee212723edc77f0fb50efe3b883be8ae71df42b94ae985ee363a573c4d11aed25663b98c9885db1f9c176450f8a1e256249ec3ff188508fe11f893c8b771b1c5e3415f8b76057c30046e58dca06e43294ae58b722b6a56fc3850fb10cee35f833a869b18843638645069a191a568c7710c421b1c0b086468f131e245b38bf89593294c51589ab04c627f2111c54d0a2a088c289490f8aa21da202ac0550fba013c3b1890f065b1f743b88bcf0da20cb43c786230c2608ec11b8b631a821cca487c90f00a928863b8859d0b3e184c0028791046e09f63998b6d04f9243e52080b091d316e45ff484993d2277c3e189f48b2b003c5da432d8ee21fd436883c4811f2b9c5294055809e015442c832d011e0c2433542c594ae1eec531418183021d8a047c32d10921d7c3db866b18ba0bf402a8b41009e1f5404782c5144a28ec5518cd312922b22162c32d10921f54335830d061e0bf42ca408f89de1dec162808e909301545a0804f0ec61534196866b061a0bf43a781810482212454b87b9949e1ee433b89d69093013c335832d05fa01543b18181061a0c3c2cac2d1037a15b62b6874d14ad15b63a6859483031ddc3d687b105ca1bfc2b6408f89de14543bd86210d7e1d04323808f0302058a196c04f0eca1fac424866b00aa2d0402787650f6e1da42a88aa900821474277874f1442289454b8a8714762a8c4dd8a4f1b1a0594579890110ea2b2413f83d7065a1cd467a890f11d2275a564ca9703f22b06506844f13ad28860278b4100aa2aa433588490eca1d3c3db87690aa201044a8c74d07a9249e5108a27143e07e44fb89c3071e19dc6b78b0c91d3064433b82ef007e247a1eaca1514b6295c51589ab14c62974461835307162bcc0b28543120e0bbc40589c907aa06745a64849809e1f543b244a7894e1912403ca5b14a6298c4d589fd11b628fc4e4832308561aca18ec19718c101560278055163219aa02acb41009e015418e866b147629c454b87e900de09ec1ca8a4f008228344dd81f9078e275a158c55505610c7602a8b410cd6013c3f4806f04f60e5402081f9063a) (q (ReplayFast.packedGroup 6 0x188c07e8717007610f2174c88305d216bc38b43dd952e28ec4eb8a4f1b1a2a74506867712aa0e3c1ee433781fa167c19b8b40917731dc3d04891938231e44cf42e9948a0ba44fd89a90a8231e2228c0fd10ca167c2a8830f17be1da2217ca491196271c64989fa842f13bc3bf82810e82114417e80bf1946060c2178623171e08bc096821690cb167c33548638c46189447947878cee2e622cfc7dd0182314c122c59f0009070e0e180fd0d3a09142a6889d01610e8e27783a30b011d763a88a7e848b070c34e82451681182e1468be0848b1f744f041c78fba30ba0e1c0fd065a070c2a682450cd505360e3814d0f4116f627785130a2a16f421b87868a83150451f8537135115062998541135516ce27785130a2a0ccc2d943378efe13bc31089530d7e369c30583370b0215fc68188048d571d7452b41c3865a03f40e1869d08ee01040fc89208b5306a40e94477862a243a0e1c77f09de0a1c18089f30386188c312842f0246033c2d48097075211dc5a585dd0d5520fe187890e90531d544f4481d8d2e07e23facb01097e224a38bc77f01fa13bc38b89b68fe30c0448c478781a61bd62c08ccf0af519661c28b0c844f089c28d418993060624167447988f2100c646463f8bba1784008883e83870a1c1d381c28c5f0f74478460385a60ae20dfc603037e2b6a059c1230efe13bc22880cf074e025c1a181390165182651a89c51aaa28da2dec4ef0a26145420285b381a6160225ac4ef0a260ccc2bb4477851e033c1d383a916ba0b2a228c2870b7a03241818b9b0bba006c635442f806e00e416544238aa213bc2de80c913e617744c6851687c729c43a68a5283a720a43cf40fd81fa074c3fc8b4081fb074c65080fd03a50e76189855a86cf06746a941d383a6294c4938a4110390d863bf892c85d71f54072421785460d1a105c2810efe18bc10b820b19be1bcc0088121068e16cc631421584821e72109c3a90196224a0e9c9271482074c5a040c38152030c04b420b8dea085466f41d38eae029c49382810efe082c109868f121a107c3ea81d305ca0bac1b086230c4a0e740078366873b179425a43678c4a188c604436185021dfc3a0852709ea0cec23b805d092a065c0088d8b023617942bc433b8da623f2175c7d50d1e267444789530de2350421742138eae029c493820b05021dfc4f5833b0d1e0d841758d4708a2084c39d86230c4a108c09183e317ee1b540cf84ed06ce0e743048b4a884718943118c511122219446488bb11c616e4479859115790f8e140877f0846048c4b88373053e025a109c2810efe149c1f18019032e2be402c8d8b06d2046c2ba8abb04260ef403484951ad50f8e29383e308ed149e02b819f15f111de631877f00ba046c1b9445185d6249c19d868f0eae029c105877f063a114402d83e30e76188c3b4855b0a4e1064273819d18b625bc211803a87c71b4c32283e308ed11461408c6318ca0a9c0cf812d06e50f8e36983e285d7249c19d83610d1e1d5c053830f0b3a0c74369845114b6295c5158a6314ba27f41758901119e11dc326819d043a0c8c51f842b0cb111de2518417095e18fa228c757014e249c10584510e9a2a8a228c757014e249c347830f06760d8410589eb05021da410e851d08ee11443aec74d150d11462dc875d08a216e43c38a37138a1d4c5144787871e0b343a68a4e8ebb282450389c113f61d4e3708677171111de347819d03f203d464f43e38c8a128c20b84af185a30221b0c68f0eae029c140877f05fa0c743b483610e76188c1f1855b0a4e06740cf863d008a31ac5ec822106e6108c631896f09ce11da293cc65091b1b4c20c8b6287c71a3c17e831d06c2188c39d828107c606744c78c6a87c71674369868f05fa0c7459f8b63015212bc4ae8c9486c30bf4140877f0c6e26645bb8c6b09ea00da19dc9eb0eae029c493820b05021dfc31083e30d1e0cec4a986bf0c16191c0cb819f091a0d84631805d11ea0ef45b0806109ee02ac293448d8832123420b84af185a238c45d88e11122220c431838f05991676187859c8c6f1a5c1868cf48b3b0a046318c65054e067c056805c8a730c3c58a43e38c420bf45bb888f0d1e1afc18e8bf507c5082e140877f0c6e0dac3fa8b670a722e2c3c3859d0b3e184c3a98d6118ca13dc09187db0eba012410587f10c992e2e1b5877f12b22c2436d86dd023615d40248b5504260ef40ab8069081514e65b3836b05021dfc17e8539063a0a943a98b0902362d525b3c77f0c421b1c3a9864b01f6191a599c75513c92bd649f8cb91a8d27ae196824093c3278462942c7850e0b1a4c7c0c50441254e3478850925b17941d787b0924f248405847f58f9a2f3c3fa8d0092430cb4335490d8efe107c3ea82e50e2623bc2f287b0916b0a1c49040c18efe1e3c06087908493155c3508248892312440814713875a1c4a418c287059220c4167488f8c5a32122acc69b0aae1da2216c77f00ce04842bd8581094a2dd427685ad068e04ec29383bf092a006410d43bf8922085c03042b58aa61a543b541bd816202ec07ec3bf0cd502ee05d89dd01fa28420ccc2d9169103f602a85d1144e254c2168a250f7a173c3f4868f01fa09ec1ca8a130e9e010449340fd8d360ad205dc0bb033210b407e81bd152d10b63ef863683fb1a5c5fa40fd80aa173c3f4868f072a) (ReplayFast.packedGroup 6 0x15e420584a3094d015622280390ccd006e00d80b30fae2174059801b0ba201543eb8c15075e0eb405d890d05ca1d4439040bb8166006c2e88055182a1f5c05d82e502d902ee00d80b30ba2015460a83af07560eb43bb839b0fae1eb455f81810082207412784cf099204ac05d85970b36163c27b833483030c3c57d40bb8b02048c19c80bb0e8105b61d783ad130e1d5438941018d420c545d940f18fd21a74158401b8166006c2e6854900aa1dfc07887ed174e1ffc67985b281e302cc00d85cd00aa1dfc2e684ef0a92145466a87e919e61d8c3b384b506661a3c34e858f0b02083c08085b301e2186c272871d0e4a26340d2874082031dfc2e684ef19aa33cc19985810fd215244f98423131a051c272861a803702cc00d8553090d002e51689f90016269a05dc6230c4a019200dc0b300361e0c05d874b0379006e05987e90efe006c0fd828101c60d7c18482a702da0e5c6508101008204b41a3822f0d3a0602080c3f702021a74023416d86be2ae41f9816d025907ee05983d10cd5070e27285cf0e6209e41f2858f0c3104d63378135148d06263f482790b1e18641f6876483031fa418881fb1851006e05983d100362d0209ac8a5151503f6638872081ab1d34515407580f608b411b83408097163c245402389d2184403a401b81661fa4347801b0046173c2e980d501fa093c0c481351846095c12e804b0e561b542ba41358efe04d408d812d10820c6402e84e9096e012a09ac28115760d246318253009503f607e80b281ef00645cf40d581660f4400d87e90d1e0ac4020881d0cd5008e00d868f01660f443f4802301aa01ac27283bd0d4604d407e80f70b2e166c2c78335030104d6272868f0fd20ac407b859b0b1e210413b8b6c81ef1dfc30c814702de15ec09a8b5081ab02cc01180d500360f4407b80fd0486093c0e185970b36163c47c833483871fa464182710386065c0cf848b00c509c6631836909d230e2127ccbf1a3e288466089890b260f1c23e424381fa062634787e903030c5c3b240fd8d1e1fa42aa876281ef02cc06a868f0efe1fa4158804101ee09c402580fd0b36046c20540fd84e21a3c420805d104e066c5d181f681ef330c3a688ee81ab1fa44a986bf1b4e15f4402841b09d2185c2aa812a80471a3c05983d10fd201a403387630046093c385859b0c222104394402392a60ba419b8da7100a35aa00dc68f01660f443bf87e912f21fc413d87630eca0d4428e801b0b5e173c2e9860700460e9c07e818901aa2ab407b40fd8a1e14c206ac2870efe26640c48623024603f461640238486078200dc0b30fd21fc44bc868f07a2060400d806b09ca3494267812b0b2e166c2c788410e6608d45b18af90806106a00dc0b307a2060434787e90ec614743f8827b06a225e42f880d5070a0e9c00d8013001e221c0f08cc1144211f433b8d1f0856008c5bf862e81ab1dfc351818901aa14c2121c013001e004468f8a21198211f43a98886804729c454b899b12fe293c54e8d8d1986275c4dd842b048619dc01f88f100462c6c46984bd0b96081c001413382660fe2080c7ed0626040207ec49517ee03f219ac19f066908862c78b4c8313062414389990c460884697433785d20484351857300c10ba603380690921093e090877f1b2e15ec03a8da70e76129a0c0c12100ce1dfc14383a910620d245fb86a30686031c2c7848b1af201841df818500ea2fcc07ec059070503063bf87df0b3224440608b2506de34042568aeb0c32185c6cb855502dd02ce07e80b30bbe1f541f08180816702cc3fc8b4101661fe4650866a842f23bc0c1c755130d03de3bf828f0246003c04b8183027203da01bc03b006e146a0c6c311049d03ce3bf806900ce0484030810304361294079414d8a9a2b2a059c0b300aa16bc07e8927148206340a68b410d1e085c41f82e9150228d454c89d1136a287c0d38a9685d3090417482d10ada2a8c111894912cd0ba6022868f04822aa44a887b8844728945608a3a842f1dec277868f0c421afc3a787410c8e153414c892a829b06344938a4101fa1a7444e814d061a15340208161168106364938a4101fa02cc02a85e10bba06345a0827f05fa1a3c18e87690a1631aa0c6c69d113a142c3fa414d8d3a11da059c14d0d3603f42a6877f09de167c3b480b310ca0a043a0818d1681070e140877f1ac2046c0c1418d861e0a042a6877f09de18844af86230b7a36042ee85e10246003c0c18c63053a12320c4c6251955060e3758346816703f40a6854d0d361da42cf81c30efe13bc14389f305fa343c0c180b308f2197c21b84330076006c0c6834103122dd42888577198a12542508bb681670a1c2a684ef0c4618944ba80b30445060e14380fd0a9a1dfc277860b111e088c6c080b3816618fa0a6c59f1b06167c19b845101fa070c432821709de1dfc140874104820f7417481830b5e05344808905119e231c6208471085d060e07e84ef0efe197c10b82810e82167c4db85b309da0e8c3188183031a0a5c2ba875f0ec212cc206c4ab08131ccc394825900f50e8e2068409074510be2178a4685d30f743118625087a16bc0a68901120a233c46382e9146a27e451489c50cee1822174c2e908e311c42c88a5b14ba27243c389fc88e32a044e6867708e116462a08591112218040b287d3136a1e1c4d1443d8c4a))) (q (ReplayFast.packedGroup 6 0x9043b986d10011076e31086cb0c96067c0cb8ce9094a0172027c61f0e8100de3bb80370ba20ccc02740e1833e191a027c861006e12742b540378eee076c3db8037009e006c60687010c4e1eb412e822c809f013c01b81db0f6e1ddc070823704a9038601b81db0f6e21142f185e50dda0cd201bc1db0f6e1ddc07084ef0bbe1eb43d88265062a0b9401b40e183b61edc3bb81eb0036038414681870bca0882146c7b71a0e1c24146423783b6178c2f2823686731bfc3fd43378a3a2df449f433580423474354426f8e9a0a1a0edc77704de076c199c2210035082e009820a8633362c6b0402994a628544fe808f00522b22114c61f0451076e43081db04de2cda174c53d135614d44d841db90c209bc42281eb04de076c2778037062a0ba4430431589de1ddc0a9814f04e619e201bc00f006d0ba613787d883d707ac43042dd8fb22cdc1d988ee85b702a469a42c1833a1e2417c41eb858207ac42380a6848709fc0638242859309c44d541db84de1ddc0ed801b0e122bba0edc1db10c1095e30f8c9c83b709bc58e81da809f013c430424585ba2aba0edc6ff03b60912027c2c104de0b6c02786ff048b1f3c16485bf04ae1cac122880085b709bc1d682c98dfe1f3c3d942c184de2c72158c4f5080a3332137c5e30bca09bc158818700350afe340861f02550ac613785e50bc62d1c14bc74711dd097600d86270e0a17942f185df0eee098412e80d7187e1adc3458cd084df178c3bb86ff04de006c5a987d5051b1a1c1308257165219a45b98467100507ae0f58d5a84df09bc0f5886084df177c146826f1ab6029a137c861075a09bc62b428d8bca178c2b5867f0c3e035c5698860850f2854051c0a314c109be309857104dd09ce2c084cb080a1bd2138c16505b630ca131c72d04a7094c48b42558de21eb2127cb9d0e59090e17d82c8844f109422a82268473011c07c4237968e1f14354422f861633d2116c5e30bca32f2110c6f715dd03863bb85e301c108462158210830f1a1c0c3421199c606d44c8420f850a1d02105c445025507ee0ca8b9f0342016c20d41c5838a0c045fe887083871f7c3b141a59b2a2b243a68a3b14e2098c4dd41899a2e24da005c00b1455051e0a381890faa0d820c4c14700361a1c3ea841f05ca061e37b8cfc82e70c3c497416d8d8605ca0a3c01b01fa187c2cf8b40824721d43014121873a1d9208dc22f068d03f6011877f00361a1c2cf80b3041e0064146826d00221784090815716c20d240c28667088a19ac631833b1681038e11681a4818314044ff40b389a21354331407584b2095433240558c1a183c3b14023803601d406080230e7618a431586270c3e1a1c3f480551632038c059806300c203f2071c77f00ca1be40e1848e80ab1fa434387650182189c30f862b0c521cec02a80b31a8901563f4868701821dfc034806b00ca1be4272848f1a4a0ef415f82c11169008e03a801b00461a1c3f486f909ca02ec39887290472163c30c86170af215540c481468097225c529402380ea1dfc00d86870fd2012c071801500320a34136801102421bd427787650ec6154c2aa802300aa1114333878d030a0d1c1a483d902920c5c30c859718c5040e308876281c7006c34380f300ea03040fd404b8fd21a1c3bf86ef11d6040c110804b09de038a081c2110d8a1aba071c7630aa6111203ac77f0036167c03a873b0c56189c0b68123190602cc2c084ed00d612240c340b38efe048c08d8c8280eb006c34380750efe083c00a8019051a09b405980690df20f3460985f70cc607040e5817d030a345402383bd01b6038c3f5873107ca0f7c1ed876b068e2a0c2ad40b38416006c343820f051a00642cf80750efe035c1cc8121020613bc4328237088a2d043bf833b0166065c2d6813b0f5508de14686870cce05f40c2834706d22be45a0422d845a2982105c20f0b3e082c335422d950e147c538420f80361a1c079859f03f71dfc6bf866a830f16b410d813d0fb5046e43388f882071dfc6bf842c81e713d427b803881af04ac25f8af10cc90036352800d0f3d01d63bf801b0d0e167c351807509de07ec1e6836301e6040a03ac59f0d46006c343877f02da035c034806b0df2304c2fb8663087e1314032828d038206140c38349023601d43f5873107d21d9203ac68700ea18d44208b40834b35445438a7114762834613850082db18a4315861f1a89035e2cf86a300361a1c3bf80d70fd603cc146826d002204841a184bb0eca0c4c1f5882a81e71fac2cf86a300361a1c0d2803909ea08b427680f30256004c21a82730df62dca06bc59f0d46006c343877f02060064146826d02da0044377812117ee0d0c1a4817f030a199c22280d700b204f420540d787062fcc107830f01ae05dc0ac420f8ab20a5a081c59f0d46006c343877f034a00e427a822d041e101408185810df6046c33285ad04aa12cc255872c807300e401d8666845b1dfc2bb857b024204ac202803a834b1a8c3bf8337034a1bbc40d8cbd1276046c30e83ca841f167c276801b0d0e1dfc333866300721bec5d184f5043604846bf8b75068900de0098011006d07ee314862b006d06f60c78180834b1a8c19b8ba10026004401d8d290d3d06061c781d282db1dfc33281c9030a112467e412b8cce2e8c33140558d1a111427080548177133c26586628167) (q (ReplayFast.packedGroup 6 0x26ec4eb89810d65025e1f18d95012e2204480838312ce1e6c06182b710da21e440b85050172269c1a989ba818726945098a170d66270a04bc875056600944d28a130e1a285a012c3f5056d000630f868700720a1431b8001004a09ec3b1808b0186154c2318b81012d030e68a844500ea073c60940978d0e187c01c82850c6e009413d808b084a1d9416887630a3a0d7400085271632156c19d805d08c610e423389530ffa0a7403a800f039e349408885f30dbe025c0ab80b502a62b846c18d9507ce240443a8b830295025e120873709ee0dcc061407580ea200a045c61f113208a2012c0010c3e1a1c01c82850c6e149c58c87dd0fd200943a0808b0122025c420805d0c8a106425480cb072e1be437d8445195d032e142885b05fa156c15380cd04260e0204bc7e90fba1a1c30f8039004a0a143a084f706a200043ea8b3d0122022c3db86371632016404b82290cce0e7403886df0df61c3c0e7864505fa084c4498af508360a9c1c2821d0696360c3d18905120e231c405860101761d345158165135502ee4dd89d71476131c51240978fd21f74343861f00720094142874109ee169400087d5012a024404587b70c6e2c6421280bb012e198406681751a8e04fc1b480cb05520bf406140cd861e05cc0b682388197169430f81751a8e04fc14e8b270ab617dc0e680c3850e030c5518a3d1512283c53982211379030e3a680e2817710943f487dd0d0e187c01c8025050a1d0427b835100021f5459e80950122022c3db863700d2019c222821d1a8e02ec0e7885b05fa224c23182a7070a09741a586b91b061e8448088ff056617d4280878514e102ee3f4821d1a8e1f741a885a50faa2cf43db861f0d0e2c643328b0b0e1e2ec43228463049e2fb414e813f02b6365430088c511820acc371800b05c6360a012c7e90faa1f74000861f0d0e00e414286370a4e2c6439b802500d2019c05d811102ae030c05a81530196073c33286670dbe1bbc3878445043619140a88463050e093c5f682d11b2a360c1f3890110ea0acc5c18bc9142d02ee012806700d21cdc3ea87dd0002187c3438039050a18dc293884100ba191420c84a3088a23ac33381cf0426047c3c040258002187c3438039050a18dc2938b1900e2025c012884100ba191420c8d930c6a01ac03d40978cca304c37d800e80e308a437c82be804b1a1c30f80390156016439b87d50fba000414286370cc2009417e830f039e03640358c1f012e045c08c84930f021afc35840258cc202ac02c87370faa1f7430f82850c6e1a1c2938b19164e0a9c631812f19e2025c012821d0bee03641308d6c804b187c2228ae700d602ec2bc807b0f021afc31a40018d0e187c01c8285079a13cc107811d019a04ac00780d7174610ec03a8c1f01a21ae436888410d7e1b4c055834310b22dcc3db87d500021d7c28682a7025e025a000c68710b202ac21d8ba3162206a441f828516322fb4168814f016a034c28881510f0204542c18d951b06000406a8a3a80030e3c15e887310f221d42fa8839111601c40a5815912fe293c4dd8a870a820004012415986a61e120a8c369067d053e27980970a2a04642f640d18e5a1cac3f48b9c819b13cc343861f079a0a1431b85271632019c066807b01a205440ab804d173a348a08ec6870c3e00e42798b190cca199c36f86f70df6110c0668b0b02a2055c4208645023a10440a74157850a04446d441518bae152428a411d8c3e1a1c322843b079a20fc14286370a4e2c645ce84090fba04740a88bec823b0334142875f0a12106c02c817702b204741eb414f819a187c279820f107e0a141c283b702ae053c3b980fd0a2a025c28e854904820d4435580991b061e7c48089051156231c27e8a2b14aa26ac0b28cb081a3033433081cf074e34ca063c61f0d0e191437d86f917ea149c1fe8415082e004c333804700ba073c42d82fd04fe1b0c06383a3103e03441d3c1571125031e06383a6873b299c1ce8a0305fa22b43554169818e05a41d3c0ad01f10e8e20a855a823f09fc065811f1126025c6b580ab095e01721cec2290dee2a24343861f0736273458c8a310cce06a437d86df055e0e3c16c81cf032e0c745d8830f0da226c412080b912fa1e7a1cdc0e50e1e2fd21ccc61f0d0e0ff432286d10d55093e3b187e910b6280c3b4830f1362299c4ce8a89061228c41c782d10f6e1b7c3cf890110ea2b3a0a8c9250c3e2ec41e68197054200e40a8812b001e10ec37d8075049d054627980cd02a214521cbc6650e5a01d40e7412385c60e3c09189008707215c4b5879e86df02e429587b484fb1cd43ee825904fa1e5c3b2823503e20fa403d4363884e10a43fb436198b2297a1afca5914ee161453f435194ea29ec543858514c10d262368046868b1dcc3ef87910f1e0db423441c98c4e1a340e241158af21cdc39a8115023232f40e48038868702ec24a4341915e23fc28189650e0e2fa405a8a0b070a212c51c433580ba2c2447e433394c229c453d858507910c56529852914a90b962f580370bdd001e01b800683c7078c333425d8c3e1a0c3224259851a1914035825904ba1ca2146c64516da1ccc12ec46f173909563ee8008846f0dd43f08790845b1f7c3c8878f0b422fe2110c5f109fe29f459e8589157907ae51e85f109fe051c531842114fa2cf42c28abd0f6e) (ReplayFast.packedGroup 6 0x2884071c69b0985036e009800f0022008406d88590d1e049a06dc0130a3a003c008802112ea13bc0b186a90bda14cc3ea8b3b1441008614b802081b309045438351018d019e13f8cf480ab011c02a82fd00cd035e187827f119a2e6c0a4816c81ab0dd436887e50f21034e2578d8b0b4d01a622580691586185c30d813702dd03461808b7a819b08fc09e862d0c96191c25783ff01f601742d582310ede1ad2065c2450a7e1d6a05dc6510ca610a42138033156a042c24d8814815f2a8c2da8a7a80ab015417e804680ab01541868047915a011a03ec6630e3211ea03ac62907fa303a02ac583001600043438b190176030c02a8047107e29044568c2b0fba025c5b7835f05a214742a68d0b0e6a0f3403a879706960dec20484d900fa161453e89af145e28644e58a4307a619ec22f407d945627f44d58a63142a342452a4075815e1ae4002807d025201d469286df0ea228ac498898b12d2292c4fe89c914c6285452a8a5d11de2adc2c38141120600340e9819309063092061c583006e1f541a8876d0dad02ee00580010175019e02a8047185614740008a410d0e20fc0058b190186019c05dc75d14ad019e03381650196292c4fe8a6301762952065c0cb0f861d4454940cb81961d4453b40cb82ca1d4450280bb1525031e4dd8a3b141a29845518a7b02ca14dc05dc5b5158a323a02ac00100aa2d0404bc2810fba1dcc629836b0f2200146c581310235015600580010d0e2c6402a81731a8e011c5208b3d00ce025c5338a31140606ec50d409780ce2cf46a380bb0182025c061ca330ea228aa060ca690ea2294a05dca17142a27dc5138a1114321f0c2c28abc812f06ec4fe81650376283c50087c3128e1614562406793561d444d940558002015418788ad1681015600580010ab630ac5a0400b80021a1c58c87e9072a216413d891d0ec61d9428e855305a2002c00c8629181e109402a804707a229040578029012e02ec0338a51141e0ee44de4067981e10942e18b59056624043d286df0cca06a40e7806709b201d205dc75114d1019e45988b708ae21ec15b8a05138227ec4d1867b0826116202ac7e90d0e1bdc33281cf04c201d402a87b2808f00045a0400b8d0e1fa43b18553123a216458c80670016011c3158ca8808f1a1c00087e904f6247458c88590ec6154c0238067888a3454035806680171a1c3f4891d04f600040058047981e1cd40db8b4080171a1c3f48765123a0e540008b19002a0a0c31586630cce1be45d181a90016011c5a040af97860fd44b5409794ee1d4452a404780460aac1bd8bf909d21022011c29f015e04ec3cb400b8dee1b7c34387e90eca0b443b1851d04f621641ca800116321c445a083d1000a168c0b586190b5e002c51e8a0f14e626f40dd8a268017002c51589fd14a62b744d5400b970a0fd43d2890110ea009455540018d0e187c0008019032e2ec402382290e1e1d8c00585530329002e02382290dee1a1c000831d05fa187c00c819717621c3c04b87630a3a1b4435f86df0da60d0c57c830f05a20a0c6c586490c6e2c641ce8241004602ec04c812d0182002c2d7857914c9002e10a8901106a0acc005874d13fa0b2452940c1848228346768d5110aa11aa05dc2ab0f560d2c1438383120e202c3a680ba812f2cec0ca4047884a025c3f48046812f187c3438001032e192400c876308c60652033c6f91a49011e000819717621b4c3688687063a0c3c17e861f15f20a0c136801916321edc3ea870f04ae06143d3861f0c9210440ca8d0500461aac6a3804701fa1eac0898351167a02640a883850f42240448288ab106a0acc46384fd0182002c16480d2808f0a1c0a581a510ea24043a68d5112cd008e6a38aa31512283c53989bd03d609ba000c61f0d0e000400b80970fd2008c42d82fd04fe0714033884304ae261422083fd087e07342ad80470c8a082c0b4884080cf025c3f480010e1e031a011c00101ae110400080d707fa2bfc04b861f0d0e19143878257039e019c0d488410ffa1f743ea842501aa1fa43198b190526193c0668bed05a20c3c14e82a112c605d40688023019609bc50680c314e1034649f85a51b0604fc08280d081af187c34382290736022a066c0970fd21a1c00080d50ab61d7c49f87d50fba1edc00b861f16322bfc322808b008e2104369870f015a167412b81cf00ce258c06d80cd01f21ce40ad82b106a22cf41cc860111821b8c4b38d8281ab105421a8aff0115034e4d68a67132a28b204bc61f00021a1c48e827b0116101c3b283fd0ffa0a643a0864510821b4414e8953087e101421a84250ec614742a3835d0a4e156c04b86650dee1bec388820b01ae360c06980d481af166c55240d594f61d3452a40d38dbe15843c081130baa0e141f185c3163d025e0008687123a09ec045843506ba1d8c2a3855b0c3e1d941fe87fd0c8a2104368829d05421094168851d0c662c64149864f0352073c330826100ea015430886150f6604fc082809701fa360c068c3e301a228044e58a2f148626bc1c786b281a3170c28088af116e0acc41d887b1202159c06880d313fa163450640d3871e0b8c15e87bd175d034651d858d1455025e04b80cb94a21c8c5078a73137a2f0c3594097812e034406589f90f7a2832068ca710f7a28b2065c0c30f7a269c5148a11138a0fd435940c3949e)))) (q (q (ReplayFast.packedGroup 6 0x27f4515844f13920c340a682491591016604f805900b6055405886cd00f21dbc086814b0125043604f805900b60554058810d0292027c02c805b02aa02c434d86cd0ede08b452b806d145601e450a8a590036295452d89c90ce205644fe8323089e21dc43a8ad51202194c64786df14c61ab43e68aea82b30bf442d85571945055634a8334813f2d043648621013e106434a8644813f2d0404f868f16f1027e5a0868f013d054e40b8b1314ad054608789451889027e5a0866b032e052452d86210d9207f44e48a3f0cee298400d8a550c8a213c251841700c2054c1738093013e1b7c52981510de2298a0a9ca5b0c4207f44e48a3f0cee006c52a87750efa298c50a815302a2294c41f89ab02aa152452b85b5034e328451541558ed21d8c42d82d106121edc4b689fd0646074a0a8c42b0b86054458d41538efa1b7c13186b082a31474458852e829305240a7cb41000219aa0a4c62700b60164366876f029e1a045718645066a191c07c86df0e061c042518417095e0d343db87e114c6319c35a81490f2a28ac030818b1246278c04f81c909a627f40d482d30301053e3b780b10292052e3ee8aea82931b340368a2b00f228543b7822d0c4e016c02c8ce901261ad43568015050635840ff86df0e020d2c5318a4b071620843cf41478e521cac272893d04a61ac207bcc130cce134c6c980f6826f006400a89610cba191a01dc27f06062e6c652835b007504863408121064904be27984f100c10436350830d1151027e1478c8a811f051c2d287dd005f051c2d28079011e20a404781470b06169403c812f026e052434e81c703ae027c22e81470b4a01e45358b33028e169403c818f1a8e160c3aa89a113ce23a405c836f02ca27d445788b70566267441d8819118a156c07585ff089a043401789ef1022228c2b184990906137a086c7730d821bc43c8872909ce340204fc14702ce1692047c1470b06169403c812f026e052434e81c703ae0c7c4f18a2b14aa27f40b3808e81372404647408f94a60b4c52b898b12d2351c4d5808f1252059445788b705661d8c41d881910f623142ad827101d6027c1c6824d0bfe113404d802f101e1b9c02f810d097215920a4c69d038e301c02987630a3a05245158a5714aa27f44d58a4b14c631dc64741498d3a1d8c28e8053180e071c4148a6b08ba05243aa884882930eec1718905118e18040b28755134104de0a385a5026e295c52a85b50b62298c0298a52826f16bc0a385a50ee604dc58187b104ca0ebc59b800e826f051c2d280790512051c2d28079026e16d441441378eaa279a097c1470b4a0c441b2882d0fc212cc2d3813704e904ae098805c81df0c7413f8d9d025631ac0778c7e8257187c3fe86470962317a059c6c302e1013628e8523025e04b405984f309e2018439d812b0d06065c1cf804d0c8e0114388847a825713cc27880610e761a24646866703820112059c12d0a4604bc28e85170a2605540958d190d1202ca0a0c2e91abd04ae28e812f0a4604b4289851702aa005c043812b0d12049c0598c8d0cd201140f681e71a6904ae30f8683016702cc095413f8e7e2bf2097c523087604b610f89b914be14ec5264065952629fc2da8a7680c707cc0f1406180c20194031800e8253155458341278df61be400740d781ae26cc2928a68823f0bf418480d6823b1f1c3b68bee82371cd45e5843b0d121b7c2d4866682331b4414a411782fa073a08acb9915ae00d201cc30b00861a640ce822f063a05843fe8285082a00e2089c5e90223179c00741038b8629b2080c5c31a9903ee323864503ca12bc5b440f98c421b1c3b7878f0c8a12bc1e240e38a92070a06dc7df0e2a040a06bca6914660ec450e40798fba01e2064c28106d61dcc1a3837300ae016c11985a712b101e6064814700f103261b587730f221e4c259807105020054064883700ba2d54044823c8193015c09d8c3c80f30dac3b987910f2612cc038828100f208cc02e8319027605fc61e407185020dac3b987910f26076458486dd0262362c0cb837280db1dbc11b403b907e154406b8ca5019207bc1a48518800700fc001403585c206d465b40278d8e18845f240218d0a187c333400f801e0082009c4690f2d004648985c31719003e08980fb1312347c0088013001e00ec01380f91442038c1728035197e040423e82d90d52036c47980710aae164c05c88e903c200dc0c3806d198216142d8836f036a2af445b87c910f6232456f82bc80e30044009800f11e600ec01380f91442038c354869b006a32fc07d898901b6323423d807109b2006c4ce806d03c216143e18c3b191d040607c8a210d360044009800f0076009c5ae81131a3e04442c9855715ee0404393847a822703e4510869b0022004c007803b004e038c5a78b5d11be153400d8519133a17b2088c0110026003c479803b004e03e451080e30d5200d465f80fb131223a40f082eb030503e60098011001e23cc09380110026003c479844d007601c401a80f9130e1a3c01380fb03f204443a68cc282231a3c3ee86d101fa106c254805b081103f6322864d0e6a1d9414e8790806b004c008800f01f2261c01a8cc301fa1a3c6b940fd81f22c644c340fb969e2d74585821681f30044009859481c7154c07140db804214740088013001e00ec01388f301b6347c28f85210d52) (q (ReplayFast.packedGroup 6 0xe451f8551135600fc52d86770a3a009c52e8931131623c445c8429084e06a402c8901120a241c41a88c71016019c5158a4b05de059407580ed0c0202d40408583161600cc62989e307122852033c043172e12ec17f80b1017e09fc574837504d6346c3cb80b30e3e0fe202cc0271186298c52e87a515b60e145258bf3172e02c2025c02d0a92295c2a889ab003e272452d8039147e19dc28e801b004e29744fe82df00962e64671895514c61b7c029866b14c22d041a88ca114560f040b28059111a21e42b78acd142a0e1445f40599072231c30086050b5e16fc113404b803e27240168551135627f416f8a5b064600e451f803f0a92295c33b851d12d2234c46a82070dd221ec67581df03ba2b3415d8247044a0e140a28073070e2d2450a8a63083e1de401dc1130f6100b601c8a3f003e272400d8a5514b6294c215802d13fa084467189ab11a615540a9402d804e297400d8a550a3a294c00f89c914b600e451f8677085604045318931131625a4021876d0076295c2ad85b116262d9458d88af11661a3c36f883b15aa29640588097005a19540618a15145606bc2b18567032621a2021c66b0b822d0201dc76d0bb20ce400785db05b900e628e801f0036295452d802714ba154c2ab854d0d36295c0228a530b6200bc13d84bb016219ac368803914c61db44848b5f05ba242c3dd813d0c46169c4b784e7186900e652b89ab1456059433580b10da21e643e181bf0642136450a84090ee63152017c9ab02aa272200fc01f16820164058401f805e034428e87f10f6e0c0434b801b14aa296c0138a5d0fba1f543f587e90cd60d445318a2b14ae172403385b510c62b6c0548905003e26aa017c18d007600e433587dd15ee2cec36889fd0d2e006c52a8a2b005e154c27582b50e6607d4034402f9356294c3ee8a571a8e16c468881bb14c6285401789088077296c01c8a3f007619ac4fe89e313560b540218a530d2e006c52a802714ba24c44c589690fba21640c680531842295c5258a2b14c6230c28e85b502ca06f41c78123037e06e42a180b709b613741ab83591135010e51f866b09fe10ac29786d10fba06346108029068a156a01dc03902ce19aa01cc697061a05840ce8b7b0076010401c80f5055900ee1868b7b033a1a5c0b089fd00360534021847514a60334326873d18be0d9c36d834b14c2010c4d5819d061a1a5c52a8b7b123a075423a87b714ae0d44326836f0d7222bc2fa8784807306741868697008200e45fc86db03fa0b6c4314039907e294c51f801b14aa296c0138a5d14c203c41758a57058a298c58985f915c9009e01d866b1682188401386bf03f9009e01d866b1682000401d866b00962d04013829b01cd009e00d8a55139200ec335802700960dc45158c63142a2d043108a6100de00e43a0877514c61a3c42c883f14ae05644d54039807200ec0138b41195a254a037c039147e272452d8677003600ec335802700960dc45158c63142a2d043108a53085623ec6ca82fd00de1dd459584f918d60244030840112a501be529801b14aa296c01c8a3f007619ac013804b06e228ac6318a151682298453187bd0716054416686df14ae1afc4a9868f0fd2051c0734039804e00ec3358b410c42012c1b88c63142a00e44e486951456298410e89ab00de295c0518aa90eca00043ea801b14c62cf40d340a3807619ac0258b41053a039a037c03b00de2d0201cc30d03fa06746868039029a0754051404b809600ec5a0813f021a01be34a806e827f012c01d866b0aaa0c3c597410d809600ec5a086210cd6009c35f829512a6002c34787e901ce106c3b2827b04b6100442c8299160a201a025c03b16821884530866b004e295c086819f033a065c02e89c90d7e254c0008149003604fc52a89ab0096106c0a5825b1942285453181591455012e01d866b004e2d04086819f00ba18840cb86bf12a6052409f89ab0002006c52a8a5b033a272452b8a61082a018405582a705a20bf418483231456012c59d812f0faa2c145318a1502b316d40d34155864627f416f804b93fa26ac529804b126a0dba0a5c03b1682100458241498e720a041428ce907fe018209fc30f0e35043601d8b4101cf188435f8b86819b1a5c0b08b7b0c9211d4020403b804e1dbc3ee803b01622fe45b8409f94ae1a2c5df8337177609ec5918a53135627f451585b1037500ee3b786210d8e07643c7813d00ba08ec066886a804f027c01d80b101ce1f743b786cd0f1e2bac257802681cf1a5c3ee80f88077027c01d89c900b31f74072403b807627f404f86cd0ede08b452b806d145601e450a8059147e052400d8a5514b6113c33b88fb10ee21d42158ad51202294c4aa8c8f0dbe298c59c87cd02262bac10687ae8077027c366876f045a01b403c80590292006c52a8a5b00b609fc08687410296272401d87cd01ce2bac3788218807728fc33b827f05fa295c5158a1514c6292c1c5884d059a2404529803b1356150409f803f02ca0bbc0c8891e8297071c04f410d813e1dbc0a4873b0c42052a02cc09f0ede052402c873b0c4202c4086814b838e253a086c09f0d9a1dbc02c8621016208b452b806d145601e450a8a590292006c52a8a5b13fa097c086887310ee21d44118ad51202323c531889f0f9a12941ea879113920d2c338895506521b7c0ff86b0821b) (ReplayFast.packedGroup 6 0xe3c00887c10eae15ac16b80290cda007c52d8d5b03a61e7c1918901033a1a6440482a50eb60c2c10f402980221d5c2b58b5b0da200a2017c76d0fa200ba016c0ad00dd00a602a8a2b003e296c00887570ad62d6c6ad803700522fd432289c90cea01f4531805114ae00f450a836b12b2160c30984af14aa01742da813b02620824153804913560e1417d887d129200b201ec01116b6007c52d8a2b1ab61d5c2b58bf5139200a403e80510102298c17886750c8e065c322831f071600f4568834d01260cec20a8493099e01ac499403d9456004453187c1003e1d5c2b58b5b1ab600f414883c31202106440484730eb5020653187c105e219d43ab876f0ee629744618a1507162bcc08a862f120227f421288090eb60504553854f08e501463f1846908121e5c2748bf8806f015400887570ad62d6c6ad803700a2298c03ec90b12121f3c5fc84af095619340ce840880e711a447b406f85f60a9a033c0d30f290146008873516b6356c0db801f14b600443ab856b0c4229743708a2b0f821894431873b0e6a2d6c6ad87430e8a24c44c58969007a25641e18795142a125c1a5838b15e6240447f887510460ca41958205040204140068a5515da15fc2668bab0c9a0674151829d005a338405f82e4801b041c3f98051090a237435e800c807b295c00f8a5b14ba1b8451580110f822d6c6ad87430e8a24c44c589690b06184c52a85b50f3a23fc411883b11ae158c2b38481020a032450a838b0ad221bc19486a7069e014446e86bc806f00443ab856b0c422974431873b0e6a0154515801f14b62d6c6ad805b00ae067c1bd81e907860a9415587b705a202640548089010e26ac01b8a631186019c3ac867513921f8c17c827714ae27f40b2838f110a074c48081a9106a07dc01e80ec806f00dc3e885a680cf019c0db8a5680cf160c2f882090b4e16bc2dc827316d5015600f8a5b00221d5c2b58b5b1ab6015406a805914ae1cd43b6876f0ee21dcc0148bf50c8a191c5318a5d14aa28544e481970f7e16d433a8115161e27f40d482f715d20b2c04c80b5083a105c20a8657147e15144d5405986ea02f43f387350f2e00a4234405580222d6c3ab86d10ad5012e038876f0d8e162c0ec8009027a076a017c7910f261b7423440298dba038200fc0110eae15ac30f8b5b1ab619fc36881190a4e007c3f184690f2e0dd45fc884f0811007e0088a57003e28ac3e58d5b16b61d5c2b5861f02322724178867f0da2191c0cb81910c8a00a40178a3f08e62b1c47286e3009608a433386df0dee049c0d48a63107a1e7c4d583850485012e0088d5b16b61d5c2b581191392295c3e58a3f05e211cc56388e50dc623b422b867d04fe1044368842507fa116c0308805007e24244ac89ab14c6285417d80a9018a213407f8cb514a900be0088d5b005209fc52b801f14561f2c3ab856b0c3e19fc5ad86d10c8e065c32285270232049420a83350d9e295403080ab12160a9c53182fb0b6a01344d5804502ca012c01782b3118a2404300884d0b06256450a404b84fe02ac15382fb12ee199c09382c302ae04bc39b855d00fa1e42017c4250876012a014c01114ae007c51587cb0eae15ac6ad861f0cfe2d6c3688647032e04644e486450a4e27f40458075084a00a420483970f9e1b7c531838f0f3e24041598809005e28fc092843b0629012e2948a52805f1f2c33e80ca8053118469f401f94ae00443ab856b1ab6187c33f8b5b0da2191c0cb81191392191429387e50ff203541ba80710e721db43cb8a63095e169c3df8657027626ac57482f513fa022c03a88db084a106c08d850714a5004652f8011029e297c00886870fba30ac456801f031a2c6425d80b10c3e1b443228647004a0a3412c827907d2045c0d087970cce006425784630835009630f86870da2191c3ee84bb163206343f7885918621bec08b80f6803f297c008801f185614744568687004a002c42c81290162187c3688647004e071c0f28029084a0082013c61f0d0e1b44323864502521f746188859001622b418b80f7039607ec0d083fd047608d4114879701b61cca012c01114be22b461587dd0d0e0094058861f0da20a3412c8647046a07c403d402594be004400f8a1518561f7434380e506ba290402a8a5500a6027c2ad401f98561f7434383d118a601e43b9808f0162187c368828d105a1e4412c83788023297c00f801b14aa296c0138a5d004a1edc3ee87d50fd61fa43358b4114c6230c5158a5706a21a3c2da8adb1202241443a88c7005a216c17e827f0a3a0c743008c6b02ca02d44d58011107e294a016c9c913fa0c8c0cc4025803e296c013802d007227f419180250cd629845a0868f0ed62674168830914c6230c515838f0f7a074a012c02d0072009459a802d005d00e65a2802e804b00b4012802f964202c2012ca2b003e27244fe82d914b60c8c0128a53005a006c52a802700f2285412f83a510ea240401c876d072206dc0178a568073298c46185c30f490096016801f1392296c0138a5d0ece1d8c168866d0d1e2d04058805305fa01e41848a6313fa0c8c50a8b9915ae0092016c01f0036295452d802714ba00b42a8854914ae012c021805314c616d401c8ad512062b6c02c8a4b172e0bfc05880bf04fe328c0be8188807300b42a48a5700362954025804300a6298c2da801f1392))) (q (q (ReplayFast.packedGroup 6 0x1b44322866d000e1a4453c8361149a003448487cf121601c41a58bf9144612ac0118749141621cc1c380131046042c19540238a662cac19c812f00f629bc39785b10dbe2e22006c0110e8e28e45508bef0019007e06a80110e8e28e40db8a850c42012c42887b70f9e19fc003869112b62a8454a8a7906c2293423f801d0b6a14cc2b188bd10760acc47f8c8917d229bc511812f13310026007819f033a00443a386430c7a008c54a80090dde007a004c0110e8e1b4406a819f0c8601f455080090f6e18f40ce89d51472065c0db8a9b0052282c18d802b0c261e541e1829b082e018427b804e80570b640088747150a25ec4a6899714f20d842da8c8f120223fc43a883b035a2d2415c85630ace06c40a18083090a120c3fb402980221d1c5508411150a1d541578b2d01e610040978a7906c201845378b31154e01fc04a80c9144621341a08901120a228441d82b3118e13f42b4891302be180406f8030804700443a386d101aa003c0cf864300fa2a8400487b70c7a06744ea8a39036e2a140cb81910c9e007413f8023001a184c65a8959014d0036008874715361b84542897b129a265c3a8874d14f20d842da8adb11fe208c41d85630ace12042428483020a0324511838b10de042c084832900660d3c0bd800c804718f43218197033e0674368801f0de6008c568893d0125008e13f836b12b2127c2ea84af0255007e06a86d115c62ac435683c3100a184c49e806b09c601ec396401d8c9e2a8451c8a0b063606d416c8b4903a621d437089011536323c53c8b670039003e06a81b70da200443a38bb1001e104412a8009152a1edc3e78aa10046282c18d801f0f2a160c3398a9b0dc22c3448088ab119e00a4323873d19f20aac04c80a9028213f2014c66d0d2625544ea401f81aa00443a386d1001e00243e7825500460c6c55087b717622a541a5836b17f21e2c5118497082e128c014801f05060a1403040298e8e25ec4a689970ea21d3432385bb0e762a6c3708b0d11fe208c1958329020a0814100857f001a29e2011c0110e8e1b44007825500121f3c55087b717622a5406a8a39036e09fc0148a4d1b4e008c00f86770c8e2754312862319f20be42e4836b083a02a4511855f071634f4548402984fe1b4412a80090f9e2a843db8bb1152a10440db86910f12105432385bb05820a94155879500ce189454d82fb013210742c18613028213f404688a7059e1b8c32c402384fe00443a386d1001e095400487cf15421edc5d88a9501aa28e40db8a851b4e007c32385bb0c4633e454d88050dc21e544ac834b14460e2c57989151202241c06788cf1016194c1aa82d105f60f4c4dc401f80221d1c368800f04aa00243e78aa10f6e2ec454a80d5147206dc542897b129a265c003863912b629e41b08067153616d41a5836b15b6288c47f838b1725003e3688bb101aa06dc008874716c61934015864b150a2a5433680070d261a4454d862519f229e41b089d5149a003c5508bef0b6a1b840a88b0f14de06a40da8a0b194a033c2af8d3c801f01fc4ea8a9501aa28e40db8a8512f625344cb86d112121f3c485807103d20d2c5fc8a230956004c505833903a201ec145872f0dfa003a009c387089e23ec439887710ea208c56a8b9506521b942db820506c5004600887571ab62d6c2b580130e7a1ce400f8a630da21f3c48580090536192a00fc0111ab6004c13f89fd0502285439c873d003e296c3ab856b16b61b440db811901aa00f452b89c91456001c01a8a5510ea026a009c01f00221d5c2b58b5b1ab600a4336800714aa004c52b802314c616d43df802f06d60dd450a8a2b17d2240440486930d2227242398c96805f004c52b80110046298c3df801f0eae00a40038a550b6a19b452d856b16b6356c36886930d22272451f802f0ede1dcc0408a5d142a28ac08a852d161e1f944fe8a5303521e5c17b8ae9194a02fc68d402f8022004c01487570ad61a442398a3f0d26272452b802314c61efc00f800714aa2d6c6ad80d511a228ac2c182f1158e239c472883b0dc6213460d8a14804700a400887570ad62d6c6ad876d00461f3c3c88793161219046c5402380222d6c0098a570052007c52d87570ad6356c1a5836b06ea0dec1be8bf9142a28ac58487cb00461b7c515876d0d2624243e789c909561cbc133807b12360ce44fe40238022004c52b8b5b1ab60dd451587cb0eda00a4336801f14b61d5c2b58023147e11cc34987cf13920bc456388ed15aa194c08781a90646294c19c894302220b72011c0110eae15ac3488028802700443ab856b16b6356c009802f06f60df458480728027007c00887570052001c52a866d14b615ac5ad8d5b1262262c4b48a630092004c1a5836b06ea2854515838b0f821e7c48088ff119e208c329865106560ca40858109049605e41b18691147d004e00887570ad62d6c36880370022356c0148b5b0eae15ac0098a2b00aa0a9417d89ab0556298c3e0801f14b60124336806f00e21e443cb8023142a1cd439b8017010e2bcc3258c47100a240423288090a2e0bcc529406f80221f8c5ad40558022356c5ad87570ad619040cf84690679004e3f382f7054a19040cf8012806f00446ad8b5b003e296c0248a63005219b43ab856b13fa00dc17680bd14ba1dcc50a8115060a2722024c8c30ede06da01bc9fd1456) (ReplayFast.packedGroup 6 0x26008874d150e001c3358747153e000400d8a7b0d1e2e5c42d827b197228ec28e854d0f6e1f544dd8a711aa2360c0b28333118a230415986e310fe244a003c0110e9a19ac3a38a9f00022a5c00d868f149e001c3db87e90fd61f5454383511b0614cc057800904fe003431b819d05f21724310809902722a744208adb16c6240420889d2801b0bf418e827f10b628ec54b89d70cee03bc0c88c6b016a003453885511376059401f82ef123e135a006c42b059a2c5c1c2898103520b1a004cd8300221d3451d866b0e8e2a7c6ca80c7071e20fc1668a70800f00443a68a4f0cd61d1c54f8001152e006c34780431b2a0d744dd8041103a275c01f867704220b7c538885919420364003887704462b345ab8779070a00ea003c1b504562b540ef895504ce1b7c5b985e715de1de41da400380221d1c3aa86d1000627c43ee868f000e003c00687350c8e1d8c3b281670aaa0a3412c83130011003e3ee8bc4800f00443a3875513e20cb434787dd0da226840038b3b001e004c0e389db003a106400b82b509d600640fa8732802f00443aa89a113ca14943a389f113d2005c5a1876d07de0a2456e89de803b1f7434786d116c619140cd87350ec606343c787910aa6023c09e837e80271b4400887470eaa27c43ee89a1000e003c59d868f008a00640098b630c8a1cd43128ba880331a3c3ee8bad09d6154c0344013800e106400887550e8e27c43ee8b3b13ca1494196868f0da227a45a180170e6a004c32340178f1e2e443c840138d1e1b443ee876308de1ccc3b282d1137e003c4f68b3b13ca18f411a87bb08121db43b984bb13ea27744ed8393125224d4566400f8d1e187c5d8825d165230c42378463051a1ca43338063046a04dc0d0400780221d543a389f1065a279c34787dd0da227640068735000e191c3228765001e004c257880501f6006401381a100ae169a009c00d001e1f7434787650ec61b4439a86450c8e1dcc3cb845304fa106c01383fd03ca0082007c7dd0d1e1d943b186d10e6a191425d802507de0484146854707d220143cb400d8d1e1f74368878f0f2200344298377095e12ac5b18645189e18940d0400d8da21f743c8878f0d1e00341e8836d1a02023c206400d8da21f743c7813d0d1e114c1bf83c50476188c4028b62800f1d544f6853b0e8e27c43ee868f01f21b4439a876d0ee6191c3b1876511b227d44ee800713be00344df81c703e2276c146885917722792006c7470eaa27c434787dd0ec61b4432381d70cee040c4f280e3051a0964004c23500f5001e3b282d1097606344ed89bf072606d4566867715b1000e36880110e8e001c39a87370e721db43b787710ee6046400489d515422a6c53c8a23001a19b433f8691152a2934370810314de004c00183750f2e003c32d801d0abe007c68d8015002d007e57485fb14160b4419840179a36005c04384471519007633687390e6e1cd418382a507e2067c0cb86430152195c03084a5081e10943288ad512061e941c283931736282a007c3750b4211a40cf8d890c960a941838c68800700443a3876f15361db45508a950dc21dc453c8a4d020629bc3b98a230e6e28e41c5800f0be2007458687a50b5e000c2a58ba50a26282c21288fa8007171c2e285af071600443a386e1149a040c537897b129a265c4dc812d05de00fc0018d3b11e22fac011842506c620cc00f851a8007234c46a82070052000c10181b304d20942014c8d50dd2234c41c803f05de1094213851b016a03a4075809d079e00cc0ef40238b8e16bc3708d3b11e22fac21283630a36042c04e80b5010900761c580110e8e2a543708a4d020629bc4bd894d132e240447f883510ea233c411883b0e9222e447881a9084a109c2148ca5137204b4177803f003a16bc2e3851b0066007e05a8894803b0bbc01f80a11a76007401980bb02160d3c1008326803b057408480ed09f6159a007c0110e8e28e43b78a9b0eda2a84370877114f2040c537877314461cd432d811d150a0d84007401380221d1c39a80090ede2a6c3b68aa10dc21dc453c810314de1dcc511811913aa1edc3f187e50cb62a141b08a39001f2fa45878533003a24140d48ca5118e26544dc400d80221d1c00387730e6a0024511877114f21dbc54d876d154204644ea897b129a265c3688647032200343db87e30fca196c542836114722fa41c588ff104620ec2b1856710de15a4240848509060424194834f0fe6204c0d5817a801b1b4400387350c8e065c0c886450a4e00443a387730012288c3b78a9b0eda2a8408c89d50e7200341ba80590f2e196c54284af0cae01744dc813b15d20fc450582d10726003c54a86e11b362b32007ca0b011601d421288050a0e10ec537400d80221d1c3b98a230ede2a6c3b68aa113aa1dc439c8a3900a20034204838b0cb604745428361152a1364254802b0f422fe402e8a0b120a00b4463804d0bf9002608c86d119421f7434787630a4e0144146825900f5001e36880070fba1a3c12a80fc800f1b4400887470012001c54a861f1565001e0088747001e065c0ce89d50012007c54d80d51472067c0c881b70da2193c003863b19f201f45508bef001a1b84309879512b20a7451180a715e602fc48088750e91001e32780110e8e003c0cb819d13aa002400f8a9b01aa28e40db8a8512f625344cb819f0322)) (q (ReplayFast.packedGroup 4 0x29dc06e836f01ae047c15983a1001a011c4808a93105e24e2002c0110ea202c45a08747151e2904001835f14fe01e43ee8a470a66001c072800900a6154454980651366002c58c830906ea00143c887970e720fc4152813b1a36169c00a805b034500161ba80050db21c7c0998076801b1b04036400b946631b43e188ba801300443a88747151e2d043ee80b101ca273c003800314fe291c2998a4106be01e450e8a77132625cc4a087550182156c35d80dd061e0d74023866d151610c45c4842b115e22cc450883b15aa159c2b185690caa042408584c10366017c019882507f6029427e400780221d440018a7f148e2d040588747151e1f7401c87dd16522a2c5028079143a290453b80e511120e444e78a330f5226cc43a8211120229a464780531525000e0088751168202c43a38a8f00f228745208a770fba17c400581b715161db43b780e5152620bc42e8a47026a040c534880d00720cbc56a8c1110ee1ea2000c0110e9a1d1c0018a9f0cd60004347800700121fa467982b509d6154c1ca830918ba01a2004c0110e9a19ac3a38a9f0d1e2c640048d9500221d3454380070cd61d1c54f8001003629ec54b8a3b001a1f5442f82eb167626ec4a589d714e206d405c895706dd0036008874d0012001c3358747153e000400d821d01b1) (ReplayFast.packedGroup 1 0x110ea21d1c0008a8f168202c452087dd000629fc002869b1676030435d80070a7226ca003c51f0ea21d1c54787dd04f6281403c8a1d1482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1080715 : (runProg 6 (evenMask 217) (s1080715,get4 s1080715 0) p1080715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h106 h120 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1080715 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1013,Z4068,Z1013,Z1013⟩,(R u65 Z1675 65),Z2458⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u121 Z1249 121),Z4141,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1860,Z2675⟩,⟨⟨Z578,Z3883,Z578,Z578⟩,Z1410,(R (R Z2191 u41 41) u59 59),Z2843⟩,⟨⟨(R u65 Z826 65),Z3976,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1531,Z2328,Z3155⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R Z1744 u106 106),(R u121 Z2519 121)⟩,⟨⟨Z434,Z3689,Z434,Z434⟩,⟨Z1309,Z4166,Z1309,Z1309⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,Z1431,Z2225,(R u120 Z2902 120)⟩,⟨⟨Z892,Z4016,Z892,Z892⟩,Z1567,Z2369,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3446,Z164,Z164⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,Z1786,Z2580⟩,⟨⟨Z500,Z3758,Z500,Z500⟩,Z1354,(R u7 Z1974 7),(R u120 Z2781 120)⟩,⟨⟨Z686,Z3925,Z686,Z686⟩,Z1476,Z2241,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z928,Z4033,Z928,Z928⟩,Z1587,Z2393,Z3271⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3522,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1153 71),(R Z4121 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2639⟩,⟨⟨Z533,Z3830,Z533,Z533⟩,Z1384,(R Z2035 u56 56),Z2817⟩,⟨⟨Z751,Z3950,Z751,Z751⟩,Z1509,Z2276,Z3098⟩,⟨⟨Z977,Z4051,Z977,Z977⟩,Z1619,Z2421,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),Z2463⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1257 121),Z4146,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1880,(R u120 Z2679 120)⟩,⟨⟨Z596,Z3895,Z596,Z596⟩,Z1414,Z2201,Z2850⟩,⟨⟨(R u65 Z834 65),Z3986,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1537,Z2332,Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1079,Z4090,Z1079,Z1079⟩,Z1752,(R u121 Z2528 121)⟩,⟨⟨Z450,Z3708,Z450,Z450⟩,(R Z1319 u122 122),(R u70 Z1944 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z633,Z3913,Z633,Z633⟩,(R (R Z1450 u25 25) u61 61),Z2229,(R u120 Z2906 120)⟩,⟨⟨Z898,Z4020,Z898,Z898⟩,Z1572,(R Z2378 u106 106),Z3247⟩⟩,⟨⟨⟨Z190,Z3498,Z190,Z190⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1796,(R Z2591 u122 122)⟩,⟨⟨Z510,Z3763,Z510,Z510⟩,(R Z1371 u123 123),(R u71 Z1994 71),Z2785⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1480,Z2255,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z937,(R Z4037 u106 106),Z937,Z937⟩,Z1597,Z2399,Z3280⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3548,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1168,Z4125,Z1168,Z1168⟩,Z1831,(R Z2645 u123 123)⟩,⟨⟨Z551,Z3860,Z551,Z551⟩,Z1388,(R u120 Z2051 120),Z2821⟩,⟨⟨Z766,(R Z3957 u106 106),Z766,Z766⟩,Z1513,(R (R Z2302 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z981,Z4055,Z981,Z981⟩,Z1624,Z2427,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,Z1693,Z2472⟩,⟨⟨(R u65 Z409 65),Z3620,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1263,Z4151,Z1263,Z1263⟩,Z1895,(R u120 Z2685 120)⟩,⟨⟨Z607,Z3900,Z607,Z607⟩,Z1419,Z2214,(R u120 Z2888 120)⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1543,Z2341,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3432,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1091 70),Z4094,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1772,Z2537⟩,⟨⟨(R Z472 u106 106),Z3719,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1328,(R u70 Z1950 70),Z2749⟩,⟨⟨(R u70 Z668 70),(R Z3917 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2233,(R u120 Z2910 120)⟩,⟨⟨Z903,Z4024,Z903,Z903⟩,Z1578,Z2383,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3508,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1132,Z4112,Z1132,Z1132⟩,Z1801,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z519,Z3789,Z519,Z519⟩,Z1375,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2259,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z947,Z4042,Z947,Z947⟩,Z1609,Z2411,Z3293⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u120 Z1196 120),Z4130,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1837,Z2651⟩,⟨⟨Z559,Z3864,Z559,Z559⟩,Z1393,(R u121 Z2104 121),(R u120 Z2834 120)⟩,⟨⟨Z787,Z3964,Z787,Z787⟩,Z1518,Z2306,(R u121 Z3137 121)⟩,⟨⟨Z988,Z4060,Z988,Z988⟩,Z1635,Z2435,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,Z2485⟩,⟨⟨Z421,Z3654,Z421,Z421⟩,⟨Z1297,Z4157,Z1297,Z1297⟩,(R u6 Z1909 6),Z2689⟩,⟨⟨Z613,Z3905,Z613,Z613⟩,Z1423,(R Z2221 u123 123),(R u120 Z2893 120)⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,Z1563,Z2358,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3437,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2570⟩,⟨⟨Z484,Z3733,Z484,Z484⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1962 7),Z2753⟩,⟨⟨(R u70 Z676 70),Z3921,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2237,(R u121 Z2941 121)⟩,⟨⟨Z916,Z4029,Z916,Z916⟩,Z1583,Z2388,Z3265⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3514,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1146 71),(R Z4116 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1822,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z525,Z3806,Z525,Z525⟩,Z1380,Z2011,(R u120 Z2794 120)⟩,⟨⟨Z735,Z3942,Z735,Z735⟩,Z1493,(R Z2270 u106 106),(R u58 Z3066 58)⟩,⟨⟨Z958,Z4047,Z958,Z958⟩,Z1614,Z2416,Z3297⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u120 Z1204 120),Z4137,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1849,Z2662⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,Z1403,(R Z2112 u106 106),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z804 1),Z3970,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,Z2324,(R u121 Z3144 121)⟩,⟨⟨Z1001,Z4064,Z1001,Z1001⟩,Z1639,Z2451,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z4069,Z1019,Z1019⟩,(R u65 Z1676 65),Z2460⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1866,Z2676⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,Z1411,(R (R Z2193 u41 41) u59 59),Z2845⟩,⟨⟨(R u65 Z828 65),Z3978,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1533,Z2329,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3403,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u106 106),(R u121 Z2522 121)⟩,⟨⟨Z437,Z3691,Z437,Z437⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨Z625,Z3910,Z625,Z625⟩,Z1436,Z2226,(R u120 Z2903 120)⟩,⟨⟨Z894,Z4017,Z894,Z894⟩,Z1569,Z2371,(R Z3235 u61 61)⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,Z1789,Z2583⟩,⟨⟨Z501,Z3759,Z501,Z501⟩,Z1356,(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z697 7),Z3926,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1477,Z2242,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z929,Z4034,Z929,Z929⟩,Z1589,Z2394,Z3274⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3531,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1155 71),(R Z4122 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,(R Z2641 u123 123)⟩,⟨⟨Z534,Z3854,Z534,Z534⟩,Z1385,(R u120 Z2043 120),Z2818⟩,⟨⟨Z755,Z3952,Z755,Z755⟩,Z1510,(R (R Z2297 u41 41) u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z978,(R Z4052 u106 106),Z978,Z978⟩,Z1620,Z2422,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z4074,Z1032,Z1032⟩,(R u65 Z1684 65),Z2464⟩,⟨⟨(R u65 Z403 65),Z3616,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1258 121),Z4147,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1883,Z2681⟩,⟨⟨Z599,Z3896,Z599,Z599⟩,Z1415,Z2203,Z2858⟩,⟨⟨(R u65 Z835 65),(R Z3993 u106 106),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1538,Z2333,Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1084,(R Z4091 u106 106),Z1084,Z1084⟩,Z1754,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3710,Z453,Z453⟩,(R Z1320 u122 122),(R u70 Z1946 70),Z2745⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),Z2230,(R u120 Z2907 120)⟩,⟨⟨Z899,(R Z4021 u106 106),Z899,Z899⟩,Z1573,(R Z2380 u106 106),Z3257⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3500,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1798,(R Z2592 u122 122)⟩,⟨⟨Z512,Z3775,Z512,Z512⟩,(R Z1372 u123 123),(R u71 Z1997 71),Z2786⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2256,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z939,Z4039,Z939,Z939⟩,Z1601,Z2401,Z3283⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3563,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1174,Z4126,Z1174,Z1174⟩,Z1833,(R Z2646 u123 123)⟩,⟨⟨Z552,Z3861,Z552,Z552⟩,Z1389,(R u120 Z2054 120),Z2823⟩,⟨⟨Z769,(R Z3958 u106 106),Z769,Z769⟩,Z1514,Z2303,(R Z3104 u122 122)⟩,⟨⟨Z984,Z4056,Z984,Z984⟩,Z1625,Z2430,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,Z1707,Z2474⟩,⟨⟨(R u65 Z411 65),Z3645,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1269,Z4152,Z1269,Z1269⟩,(R Z1900 u69 69),(R u120 Z2686 120)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,Z1420,(R Z2217 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z858,Z4001,Z858,Z858⟩,Z1547,Z2342,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3433,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1093 70),Z4095,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,Z2541⟩,⟨⟨(R Z473 u106 106),Z3721,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1330,(R u70 Z1951 70),Z2750⟩,⟨⟨(R u70 Z670 70),(R Z3918 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2234,(R u120 Z2911 120)⟩,⟨⟨Z905,Z4025,Z905,Z905⟩,Z1579,Z2384,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1139 71),(R Z4113 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z521,Z3791,Z521,Z521⟩,Z1376,(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2266,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z949,Z4043,Z949,Z949⟩,Z1610,Z2412,Z3294⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u120 Z1198 120),Z4131,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1839,Z2655⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,Z1394,(R u121 Z2106 121),(R u120 Z2835 120)⟩,⟨⟨Z789,Z3965,Z789,Z789⟩,Z1519,Z2315,(R u121 Z3138 121)⟩,⟨⟨Z990,Z4061,Z990,Z990⟩,Z1636,Z2444,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1741 u106 106),Z2486⟩,⟨⟨Z424,Z3656,Z424,Z424⟩,⟨Z1300,Z4159,Z1300,Z1300⟩,(R u6 Z1914 6),(R u120 Z2690 120)⟩,⟨⟨Z616,Z3906,Z616,Z616⟩,Z1426,(R Z2222 u123 123),(R u120 Z2896 120)⟩,⟨⟨Z884,Z4011,Z884,Z884⟩,Z1564,Z2359,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3439,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2571⟩,⟨⟨Z490,Z3735,Z490,Z490⟩,(R (R Z1346 u25 25) u59 59),(R u7 Z1965 7),Z2760⟩,⟨⟨(R u70 Z677 70),Z3922,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2238,(R u121 Z2942 121)⟩,⟨⟨Z919,Z4030,Z919,Z919⟩,Z1584,Z2389,Z3267⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1148 71),(R Z4117 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1823,Z2626⟩,⟨⟨Z526,Z3810,Z526,Z526⟩,Z1381,Z2016,Z2796⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1494,(R Z2271 u106 106),(R Z3077 u59 59)⟩,⟨⟨Z972,Z4048,Z972,Z972⟩,Z1615,Z2418,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u120 Z1207 120),Z4138,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1850,Z2663⟩,⟨⟨Z575,Z3880,Z575,Z575⟩,Z1404,(R u58 Z2136 58),(R u120 Z2839 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3973,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1525,Z2325,(R u121 Z3148 121)⟩,⟨⟨Z1002,Z4065,Z1002,Z1002⟩,(R u1 Z1647 1),Z2455,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1022,Z4070,Z1022,Z1022⟩,(R u65 Z1679 65),Z2461⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3598,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u121 Z1252 121),Z4144,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1869,Z2677⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,Z1412,(R (R Z2194 u41 41) u59 59),Z2847⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2330,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨Z442,Z3696,Z442,Z442⟩,(R Z1317 u122 122),(R u70 Z1940 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3911,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,Z2227,(R u120 Z2904 120)⟩,⟨⟨Z895,Z4018,Z895,Z895⟩,Z1570,(R Z2376 u106 106),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,(R Z2588 u122 122)⟩,⟨⟨Z503,Z3760,Z503,Z503⟩,Z1360,(R u71 Z1991 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1478,Z2243,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z933,Z4035,Z933,Z933⟩,Z1591,Z2396,Z3276⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3543,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,(R Z2642 u123 123)⟩,⟨⟨Z537,Z3858,Z537,Z537⟩,Z1386,(R u120 Z2045 120),Z2819⟩,⟨⟨Z758,Z3954,Z758,Z758⟩,Z1511,(R Z2298 u41 41),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z979,Z4053,Z979,Z979⟩,Z1621,Z2424,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,(R u65 Z1685 65),Z2466⟩,⟨⟨(R u65 Z405 65),Z3618,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1260 121),Z4148,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1886,Z2682⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,Z2205,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z837 65),(R Z3994 u106 106),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1540,Z2335,Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1086 70),Z4092,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,(R Z1321 u122 122),(R u70 Z1947 70),Z2747⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2231,(R u120 Z2908 120)⟩,⟨⟨Z900,Z4022,Z900,Z900⟩,Z1575,(R Z2381 u106 106),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z513,Z3784,Z513,Z513⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2787⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2257,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z942,Z4040,Z942,Z942⟩,Z1603,Z2409,Z3291⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3564,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1187 u56 56),Z4127,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1835,Z2647⟩,⟨⟨Z553,Z3862,Z553,Z553⟩,Z1390,Z2059,Z2824⟩,⟨⟨Z784,Z3960,Z784,Z784⟩,Z1516,Z2304,(R u121 Z3132 121)⟩,⟨⟨Z985,Z4057,Z985,Z985⟩,Z1630,Z2432,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,(R Z4079 u106 106),Z1045,Z1045⟩,Z1722,Z2479⟩,⟨⟨(R u65 Z412 65),Z3652,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1290 u25 25),Z4155,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨Z610,Z3903,Z610,Z610⟩,Z1421,(R Z2219 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z875,Z4002,Z875,Z875⟩,Z1550,Z2355,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z4096,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,(R Z2564 u49 49)⟩,⟨⟨Z474,Z3722,Z474,Z474⟩,Z1339,Z1952,Z2751⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2235,(R u121 Z2939 121)⟩,⟨⟨Z907,Z4026,Z907,Z907⟩,Z1581,Z2385,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3510,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1142 71),(R Z4114 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z522,Z3792,Z522,Z522⟩,Z1378,(R u71 Z2004 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2268,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z950,Z4045,Z950,Z950⟩,Z1611,Z2414,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1200,Z4132,Z1200,Z1200⟩,Z1840,Z2656⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,Z1395,(R u121 Z2107 121),(R u120 Z2836 120)⟩,⟨⟨Z790,Z3966,Z790,Z790⟩,Z1520,Z2317,(R u121 Z3142 121)⟩,⟨⟨Z994,Z4062,Z994,Z994⟩,Z1637,Z2445,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,Z2487⟩,⟨⟨Z425,Z3658,Z425,Z425⟩,⟨Z1306,Z4160,Z1306,Z1306⟩,(R u6 Z1918 6),(R u120 Z2691 120)⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,Z1427,Z2223,(R u120 Z2897 120)⟩,⟨⟨Z886,Z4012,Z886,Z886⟩,Z1565,Z2363,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2577⟩,⟨⟨Z493,Z3737,Z493,Z493⟩,(R Z1347 u59 59),(R u7 Z1967 7),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z679 70),Z3923,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2239,(R u121 Z2943 121)⟩,⟨⟨Z924,Z4031,Z924,Z924⟩,Z1585,Z2390,Z3268⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1150 71),(R Z4118 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1824,Z2627⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,Z1382,Z2022,Z2797⟩,⟨⟨Z745,Z3946,Z745,Z745⟩,Z1505,(R Z2272 u106 106),Z3096⟩,⟨⟨Z975,Z4049,Z975,Z975⟩,Z1617,Z2419,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1210,Z4139,Z1210,Z1210⟩,Z1851,Z2667⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,Z1405,(R Z2139 u41 41),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2326,(R u121 Z3149 121)⟩,⟨⟨Z1003,(R Z4066 u106 106),Z1003,Z1003⟩,(R u65 Z1670 65),Z2456,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3335,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1025 u5 5),Z4071,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),Z2462⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1255 121),Z4145,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1875 u5 5),(R u120 Z2678 120)⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,Z1413,(R Z2195 u59 59),Z2849⟩,⟨⟨(R u65 Z832 65),Z3984,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1535,Z2331,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,(R u121 Z2525 121)⟩,⟨⟨Z448,Z3707,Z448,Z448⟩,(R Z1318 u122 122),(R u70 Z1941 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z628 u69 69),Z3912,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1449 u25 25),Z2228,(R u120 Z2905 120)⟩,⟨⟨Z897,Z4019,Z897,Z897⟩,Z1571,(R Z2377 u106 106),Z3246⟩⟩,⟨⟨⟨Z189,Z3479,Z189,Z189⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1795,(R Z2589 u122 122)⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,(R Z1370 u123 123),(R u71 Z1993 71),Z2784⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1479,Z2254,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z935,Z4036,Z935,Z935⟩,Z1595,Z2398,Z3277⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,Z1830,(R Z2644 u123 123)⟩,⟨⟨Z550,Z3859,Z550,Z550⟩,Z1387,(R u120 Z2049 120),Z2820⟩,⟨⟨Z763,Z3956,Z763,Z763⟩,Z1512,(R (R Z2299 u41 41) u61 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z980,Z4054,Z980,Z980⟩,Z1622,Z2425,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,Z4076,Z1035,Z1035⟩,Z1687,Z2469⟩,⟨⟨(R u65 Z408 65),Z3619,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1261 121),Z4150,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,(R u120 Z2684 120)⟩,⟨⟨(R Z602 u5 5),Z3899,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,Z2209,(R u120 Z2887 120)⟩,⟨⟨Z840,Z3998,Z840,Z840⟩,Z1541,Z2340,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨(R Z469 u106 106),Z3718,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1322,(R u70 Z1949 70),Z2748⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2232,(R u120 Z2909 120)⟩,⟨⟨Z902,Z4023,Z902,Z902⟩,Z1576,Z2382,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3503,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2594⟩,⟨⟨Z516,Z3787,Z516,Z516⟩,(R Z1374 u123 123),(R u71 Z2000 71),Z2788⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2258,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z945,Z4041,Z945,Z945⟩,Z1607,Z2410,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u120 Z1193 120),Z4129,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1836,Z2650⟩,⟨⟨Z557,Z3863,Z557,Z557⟩,Z1392,(R u121 Z2102 121),(R u120 Z2833 120)⟩,⟨⟨Z786,Z3962,Z786,Z786⟩,Z1517,Z2305,(R u121 Z3136 121)⟩,⟨⟨Z987,Z4058,Z987,Z987⟩,Z1634,Z2433,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,Z1725,Z2482⟩,⟨⟨Z417,Z3653,Z417,Z417⟩,⟨Z1296,Z4156,Z1296,Z1296⟩,Z1905,Z2688⟩,⟨⟨Z612,Z3904,Z612,Z612⟩,Z1422,(R Z2220 u123 123),(R u120 Z2892 120)⟩,⟨⟨Z880,Z4009,Z880,Z880⟩,Z1561,Z2357,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3436,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1097 70),Z4097,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2568⟩,⟨⟨Z480,Z3724,Z480,Z480⟩,(R (R Z1344 u25 25) u59 59),Z1958,Z2752⟩,⟨⟨(R u70 Z674 70),Z3920,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2236,(R u121 Z2940 121)⟩,⟨⟨Z913,Z4027,Z913,Z913⟩,Z1582,Z2386,Z3264⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),(R Z4115 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1821,(R Z2619 u59 59)⟩,⟨⟨Z524,Z3803,Z524,Z524⟩,Z1379,Z2005,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2269,Z3052⟩,⟨⟨Z951,Z4046,Z951,Z951⟩,Z1612,Z2415,Z3296⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u120 Z1202 120),Z4133,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1848,Z2657⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,Z1402,(R u121 Z2109 121),(R u120 Z2837 120)⟩,⟨⟨Z791,Z3968,Z791,Z791⟩,Z1522,Z2323,(R u121 Z3143 121)⟩,⟨⟨Z1000,Z4063,Z1000,Z1000⟩,Z1638,Z2449,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3385,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u106 106),(R u121 Z2516 121)⟩,⟨⟨Z433,Z3663,Z433,Z433⟩,⟨Z1307,Z4165,Z1307,Z1307⟩,(R u6 Z1920 6),(R u120 Z2692 120)⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,Z1428,Z2224,(R u120 Z2898 120)⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,Z1566,Z2365,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨(R u70 Z1103 70),(R Z4102 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2579⟩,⟨⟨Z495,Z3742,Z495,Z495⟩,Z1353,(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨Z682,Z3924,Z682,Z682⟩,Z1475,Z2240,(R u121 Z2944 121)⟩,⟨⟨Z926,Z4032,Z926,Z926⟩,Z1586,Z2392,Z3270⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1152 71),(R Z4120 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1825,Z2630⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,Z1383,(R Z2034 u56 56),Z2806⟩,⟨⟨Z749,Z3948,Z749,Z749⟩,Z1508,(R Z2275 u106 106),Z3097⟩,⟨⟨Z976,Z4050,Z976,Z976⟩,Z1618,Z2420,Z3302⟩⟩,⟨⟨⟨Z368,Z3591,Z368,Z368⟩,⟨(R u121 Z1246 121),Z4140,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,Z1408,Z2170,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2327,(R u121 Z3150 121)⟩,⟨⟨Z1004,Z4067,Z1004,Z1004⟩,(R u65 Z1673 65),Z2457,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1080715 ok1080715)
