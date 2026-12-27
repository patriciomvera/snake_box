import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (lf 1053955576194228418) (lf 9150666052579048063144)) (node (node (lf 401425) (lf 15033475168) (lf 401425) (lf 401425)) (lf 33538930286613) (lf 120960776315028) (lf 131407411994799)) (node (node (lf 32437673615379) (lf 15033171985) (lf 32437673615379) (lf 32437673615379)) (lf 33539064504349) (lf 120960977551514) (lf 2089199)) (node (node (lf 8264866511433774596240) (lf 117659958689846) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1613893) (lf 15101321425) (lf 3522845))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 7315234853) (lf 131956697071716) (lf 7315234853) (lf 7315234853)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 12214919222) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813353) (lf 48934106603593) (lf 16175177961)) (node (node (lf 1286173) (lf 10200973336) (lf 1286173) (lf 1286173)) (lf 35738356244527) (lf 121510733455517) (lf 16980582641)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 47833655337027) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 87421443301523) (lf 15435874311) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 66526426767385) (lf 2040023)) (node (node (lf 14832607389) (lf 100066832859176) (lf 14832607389) (lf 14832607389)) (lf 140200686117039) (lf 53332690034719) (lf 3162371)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3309887))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 62126769446959) (lf 114912858317001) (lf 62129856897103)) (node (node (lf 101715094462613) (lf 426001) (lf 101715094462613) (lf 101715094462613)) (lf 1414163272302936090) (lf 9150593986187843141784) (lf 2039993)) (node (node (lf 12819095703) (lf 13422362676) (lf 12819095703) (lf 12819095703)) (lf 11806208975238779568160) (lf 122610245099727) (lf 3260685)) (node (node (lf 101716168319113) (lf 123159530176596) (lf 101716168319113) (lf 101716168319113)) (lf 1663051) (lf 128108608659625) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 136354072559706) (lf 129205167055019) (lf 129205167055019)) (lf 7315497035) (lf 1925227)) (node (node (lf 1450129) (lf 15704563818) (lf 1450129) (lf 1450129)) (lf 34638441930775) (lf 1761367) (lf 9372026984762366017710)) (node (node (lf 120407194837147) (lf 15435874321) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 53332555817037) (lf 17114587327)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 125907840311491) (lf 8302034753247350751392) (lf 3178789))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 1695823) (lf 62129722712165)) (node (node (lf 954846693886673028) (lf 13422362631) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737953558553) (lf 66526963769431) (lf 1024121)) (node (node (lf 4093911069) (lf 109961363914776) (lf 4093911069) (lf 4093911069)) (lf 35738356211743) (lf 139103322218709) (lf 16980517057)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3391797))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (lf 7449600047) (lf 16040714443) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 16107044871) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184567) (lf 119311441764505) (lf 2089143)) (node (node (lf 2214846487) (lf 116559507521576) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 69825498701903) (lf 3227907)) (node (node (lf 8486322024707362447494) (lf 117661166649416) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 119310502125765) (lf 66528037642341) (lf 3440961))) (node (node (node (lf 1433745) (lf 12214255621) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 119307280490633) (lf 12482723857) (lf 119307280490633) (lf 119307280490633)) (lf 103916399583387) (lf 52232909840411) (lf 2072701)) (node (node (lf 1318945) (lf 15033172020) (lf 1318945) (lf 1318945)) (lf 12953575609) (lf 8265145767599913156766) (lf 3211535)) (node (node (lf 8560118009301034123400) (lf 131955623329876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 58829979607107) (lf 136904835915977) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 126458870415456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7315628109) (lf 1630363545496281162)) (node (node (lf 1234000593027235859) (lf 16912523388) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11437260579666835849238) (lf 12617996333166656798742) (lf 62129454063665)) (node (node (lf 102815008776339) (lf 16107315312) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 68725987057749) (lf 17114833145)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 125908377215173) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 7449747535) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 14362001415) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 66526426882073) (lf 1024101)) (node (node (lf 10537361557) (lf 125354526933016) (lf 10537361557) (lf 10537361557)) (lf 69823216705591) (lf 9298167940976811344076) (lf 16711950529)) (node (node (lf 56628003266595) (lf 116561118134336) (lf 56628003266595) (lf 56628003266595)) (lf 56630687948871) (lf 16040911047) (lf 3424567))) (node (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 31338296188951) (lf 16912449543) (lf 31338296188951) (lf 31338296188951)) (lf 1116998273120780456) (lf 123709622493337) (lf 1144050660230742198)) (node (node (lf 4228112407) (lf 128654135607336) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751548574) (lf 52232909938719) (lf 3514795)) (node (node (lf 57727112241161) (lf 126457259802696) (lf 57727112241161) (lf 57727112241161)) (lf 128106595131529) (lf 66527500738601) (lf 3547567))) (node (node (node (lf 1695879) (lf 13422362629) (lf 1695879) (lf 1695879)) (lf 106114751783085) (lf 8855446076609772716176) (lf 69826438291535)) (node (node (lf 7969822190145161576596) (lf 13422362641) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 122610379350219) (lf 139104060407996)) (node (node (lf 35736342732825) (lf 16107044916) (lf 35736342732825) (lf 35736342732825)) (lf 7121298999747529801888) (lf 53332555735073) (lf 3326223)) (node (node (lf 58827831877675) (lf 119861129461846) (lf 58827831877675) (lf 58827831877675)) (lf 129206509478091) (lf 132506789388457) (lf 3539287)))) (node (node (node (node (lf 172037) (lf 3506535) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 84672462880915) (lf 11275395112) (lf 84672462880915) (lf 84672462880915)) (lf 12819292327) (lf 122610110881943) (lf 13577312605488242360368)) (node (node (lf 837756402579759250) (lf 16912621692) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472861) (lf 139103322218715) (lf 17114800369)) (node (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8412670170696942895236) (lf 127558718357668) (lf 3457321))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488486564) (lf 139653681234026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 47830836371475) (lf 15033171975) (lf 47830836371475) (lf 47830836371475)) (lf 31339638497305) (lf 66526426865689) (lf 827445)) (node (node (lf 12684894365) (lf 136349643374616) (lf 12684894365) (lf 12684894365)) (lf 96114251527134608588390430) (lf 9298167940976408625308) (lf 1144052860462039232)) (node (node (lf 88859811084653856798556166) (lf 125357211287616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007486189767) (lf 66527500755045) (lf 3391803))) (node (node (node (lf 1679533) (lf 3539327) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 53331750395977) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 10200743953) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638710399019) (lf 136904298930377) (lf 8120901689)) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 123710025195727) (lf 3227913)) (node (node (lf 92919941079177) (lf 138551887888456) (lf 92919941079177) (lf 92919941079177)) (lf 8560226109437932765320) (lf 66527500509225) (lf 3424585))) (node (node (node (lf 927837191354318982) (lf 14362001413) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 121510599237781) (lf 132507192058063)) (node (node (lf 1269787) (lf 14362001425) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 122060556427466) (lf 210015244632126)) (node (node (lf 87045020344130017658339344) (lf 102266795671606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13356277955) (lf 12986944728738332016672) (lf 3424537)) (node (node (lf 10994736874783114616866) (lf 128657222615126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206509461699) (lf 136905372803273) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 123159932829786) (lf 129205167038635) (lf 129205167038635)) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 663569) (lf 15301910628) (lf 663569) (lf 663569)) (lf 4094074917) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 15033573472) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860085) (lf 122060489179290) (lf 2089183)) (node (node (lf 8265006124671624773776) (lf 119858981978166) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111478853827) (lf 15101305049) (lf 3408159))) (node (node (node (lf 1613957) (lf 3539307) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 136354743648356) (lf 7315365933) (lf 7315365933)) (lf 15906480325) (lf 129758144315562)) (node (node (lf 117108525670547) (lf 12483354682) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813337) (lf 66526426882133) (lf 16175145169)) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (lf 35738356244511) (lf 139103053766861) (lf 16980582625)) (node (node (lf 774711505958748292) (lf 126456320278586) (lf 774711505958748292) (lf 774711505958748292)) (lf 56629748359235) (lf 1612349146718330950) (lf 3211569))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 100615582834835) (lf 15436144742) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 123709622509781) (lf 2039991)) (node (node (lf 8117414157133615939732) (lf 102265856147496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309487) (lf 53332690001999) (lf 3187075)) (node (node (lf 100617059360931) (lf 138551351017536) (lf 100617059360931) (lf 100617059360931)) (lf 57729796874311) (lf 66527500755017) (lf 3350935))) (node (node (node (lf 385055) (lf 11275378728) (lf 385055) (lf 385055)) (lf 62125695672361) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 1187892) (lf 88520954912905) (lf 88520954912905)) (lf 1414164371814563866) (lf 1794139) (lf 16712016089)) (node (node (lf 14966579351) (lf 14227767348) (lf 14966579351) (lf 14966579351)) (lf 11806208975238511067168) (lf 122610245099679) (lf 3293453)) (node (node (lf 6789194545579406164104) (lf 125358553464916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 50032947060803) (lf 136905372803303) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 138553095848026) (lf 129205167022243) (lf 129205167022243)) (lf 6241787981) (lf 61030211084363)) (node (node (lf 1712273) (lf 16107217008) (lf 1712273) (lf 1712273)) (lf 1396149973103861798) (lf 1540282755513507910) (lf 9372026984762365821102)) (node (node (lf 102814874558611) (lf 15436226662) (lf 102814874558611) (lf 102814874558611)) (lf 95509714816837451367415836) (lf 68725987057755) (lf 17114718399)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (lf 125908377182403) (lf 1876069) (lf 3227941))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 131956831289446) (lf 15906218155) (lf 15906218155)) (lf 5436465227) (lf 68727060930667)) (node (node (lf 954848892909928580) (lf 13422878792) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524816023607) (lf 53332287348761) (lf 991333)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 123709890928797) (lf 16980385985)) (node (node (lf 56627600613411) (lf 138550948364346) (lf 56627600613411) (lf 56627600613411)) (lf 47834057990211) (lf 1612349146650951718) (lf 3424565))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (lf 11879702699) (lf 14966972615) (lf 139104396091621)) (node (node (lf 7896026205551489900678) (lf 16107233392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288604825) (lf 119311441666201) (lf 1892567)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 69825498701855) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 119860189937736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128106595147973) (lf 62129454227529) (lf 3473729))) (node (node (node (lf 1695889) (lf 12214902838) (lf 1695889) (lf 1695889)) (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 61030076833839)) (node (node (lf 119309428007061) (lf 12483436602) (lf 119309428007061) (lf 119309428007061)) (lf 105015911211163) (lf 1558297154291458122) (lf 16980484317)) (node (node (lf 35736342749209) (lf 15301640244) (lf 35736342749209) (lf 35736342749209)) (lf 12953575585) (lf 9371954918371161129118) (lf 3244303)) (node (node (lf 8560118009301034107016) (lf 136353669906516) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12175256455500821782594) (lf 128108608430249) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 128657893703776) (lf 1417261) (lf 1417261)) (lf 14027432139) (lf 1630363545496281130)) (node (node (lf 10134659219) (lf 17046683653) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 13577312605488510992464)) (node (node (lf 120407194820755) (lf 16643981329) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021037) (lf 105181121517887267174711324) (lf 17114833137)) (node (node (lf 93469629776035) (lf 139650191573046) (lf 93469629776035) (lf 93469629776035)) (lf 125908377247941) (lf 130307497435301) (lf 3309863))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 131957099724906) (lf 12684992677) (lf 12684992677)) (lf 5302214727) (lf 68726792478797)) (node (node (lf 30238650343447) (lf 14362402902) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542185) (lf 53332287332425) (lf 1024085)) (node (node (lf 12684861595) (lf 126454038577176) (lf 12684861595) (lf 12684861595)) (lf 69823216705583) (lf 8265136760400524181660) (lf 16175079617)) (node (node (lf 56628540137507) (lf 117660629778496) (lf 56628540137507) (lf 56628540137507)) (lf 113812943986883) (lf 1071984270166769830) (lf 3473719))) (node (node (node (lf 1679505) (lf 3441023) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 1712209) (lf 139104127590605)) (node (node (lf 48930482233367) (lf 16912539772) (lf 48930482233367) (lf 48930482233367)) (lf 1116998273120780440) (lf 136903762026697) (lf 2039929)) (node (node (lf 86441664369572614550798358) (lf 131952670539816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371810785588751483038) (lf 69825364451359) (lf 3547567)) (node (node (lf 89464347826477860678582308) (lf 128656283091016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128107668971721) (lf 66528037642313) (lf 3457347))) (node (node (node (lf 1433759) (lf 13422862408) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 1744981) (lf 132507192090855)) (node (node (lf 7969822186296669536392) (lf 13422960712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643761306) (lf 122610379350171) (lf 2089087)) (node (node (lf 53328528777241) (lf 16643981364) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 12986944728738600517712) (lf 3424531)) (node (node (lf 58827831894059) (lf 123159664394326) (lf 58827831894059) (lf 58827831894059)) (lf 120410282221763) (lf 136904835899593) (lf 3359067)))) (node (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (node (lf 4094042157) (lf 139653010145376) (lf 4094042157) (lf 4094042157)) (lf 14027432133) (lf 130307900137643)) (node (node (lf 1220629) (lf 425991) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 981871590655615122) (lf 17046683665) (lf 981871590655615122) (lf 981871590655615122)) (lf 864795044787617948) (lf 123709890977949) (lf 17114800353)) (node (node (lf 95119098552483) (lf 117660227125306) (lf 95119098552483) (lf 95119098552483)) (lf 8412670172895966150788) (lf 129757741613220) (lf 3522857))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (lf 100949364644900102929465414) (lf 139104396091627)) (node (node (lf 47832446984211) (lf 15033491552) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 66526963769417) (lf 696373)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (lf 106115691405495) (lf 1826911) (lf 1144052859925168320)) (node (node (lf 96218610196643) (lf 126456722931776) (lf 96218610196643) (lf 96218610196643)) (lf 118211393151171) (lf 57731273498665) (lf 3440955))) (node (node (node (lf 918828892453732484) (lf 1187845) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 84628054252200188107194376) (lf 10201735192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638576050203) (lf 123709622395033) (lf 1693419987324829752)) (node (node (lf 10671579287) (lf 12214255668) (lf 10671579287) (lf 10671579287)) (lf 35738356228129) (lf 123710025195679) (lf 3178765)) (node (node (lf 128104447402149) (lf 139651399532616) (lf 128104447402149) (lf 128104447402149)) (lf 8560262138234951729288) (lf 132506789404901) (lf 3457353))) (node (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 119311307415701) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 14362484822) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026797) (lf 999920078253801626) (lf 210015244501054)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 13624713411) (lf 12986944727638820388896) (lf 3490073)) (node (node (lf 102816082665643) (lf 131955757547606) (lf 102816082665643) (lf 102816082665643)) (lf 129207314800843) (lf 132506789159081) (lf 3539291))))) (node (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 102816082649251) (lf 126458467762266) (lf 102816082649251) (lf 102816082649251)) (lf 5436448843) (lf 9150666052579047833768)) (node (node (lf 1187977) (lf 15435874309) (lf 1187977) (lf 1187977)) (lf 11363464596172608667668) (lf 120960574849172) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 15301640209) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977645) (lf 1810525) (lf 2089151)) (node (node (lf 8265006124671624741008) (lf 123157516910646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125907571876035) (lf 15101272273) (lf 3211553))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 15906611405) (lf 130857655943338)) (node (node (lf 117108525703317) (lf 12885426183) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 48934106603545) (lf 16175145137)) (node (node (lf 4093878299) (lf 102264782405656) (lf 4093878299) (lf 4093878299)) (lf 69823350956091) (lf 139103053766813) (lf 16980582593)) (node (node (lf 1026915284114751620) (lf 128655343566906) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 47834058006599) (lf 1612349146718330918) (lf 3309873))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 118207768879251) (lf 15704342535) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 119311441764553) (lf 2089191)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 69825498701911) (lf 3195139)) (node (node (lf 127005338427555) (lf 139650862661696) (lf 127005338427555) (lf 127005338427555)) (lf 99135754527527676485877828) (lf 66527500754985) (lf 3375425))) (node (node (node (lf 9961593105864873607174) (lf 425989) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 132505178579145) (lf 69826572574799)) (node (node (lf 119307817394325) (lf 12214255633) (lf 119307817394325) (lf 119307817394325)) (lf 105016045559979) (lf 52233044189259) (lf 16712016089)) (node (node (lf 14966841503) (lf 14362001460) (lf 14966841503) (lf 14966841503)) (lf 11806208974138999439392) (lf 140202699612367) (lf 3326221)) (node (node (lf 8560118009301034123428) (lf 126458065109076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 58829979623499) (lf 132506789404873) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 837765199746654370) (lf 139652607492186) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315529805) (lf 59930564976683)) (node (node (lf 1204243) (lf 16643981317) (lf 1204243) (lf 1204243)) (lf 1396149973103861782) (lf 1540282755513507862) (lf 9372026984762097385646)) (node (node (lf 120407060603027) (lf 15704662122) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 53332555816989) (lf 17114587327)) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 130307766132933) (lf 3162407))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 5436465223) (lf 62129722712141)) (node (node (lf 1237015) (lf 14227767303) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 66526426882121) (lf 991317)) (node (node (lf 85837127663781805736280084) (lf 117657945423896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956079) (lf 139103053717709) (lf 16712081633)) (node (node (lf 56628003282983) (lf 139650460008506) (lf 56628003282983) (lf 56628003282983)) (lf 56630151012419) (lf 16040927463) (lf 3359031))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 16040714439) (lf 132507057823949)) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184537) (lf 123709622493385) (lf 1892535)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 7084410014100092207262) (lf 52232909938767) (lf 3449251)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 128107132035269) (lf 62129454227497) (lf 3506497))) (node (node (node (lf 1302663) (lf 12483338298) (lf 1302663) (lf 1302663)) (lf 91882494649641645356941328) (lf 8855446076609906966672) (lf 69826438324303)) (node (node (lf 6789122479188201341064) (lf 12885426193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637226) (lf 1558297154291458074) (lf 16980484285)) (node (node (lf 53328528793625) (lf 15435874356) (lf 53328528793625) (lf 53328528793625)) (lf 12953559225) (lf 9371954918370892693662) (lf 3260687)) (node (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 113813212455107) (lf 136905372803301) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288703019) (lf 131956428636256) (lf 3288703019) (lf 3288703019)) (lf 13758980293) (lf 13355938164705535279146)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 105015777091751) (lf 122610110881991) (lf 13577312605488510992432)) (node (node (lf 120409073901723) (lf 16644186232) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 123709890978005) (lf 17114833121)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 129757943210180) (lf 3375401))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 136355146301546) (lf 15906218149) (lf 15906218149)) (lf 7449731147) (lf 110016824868412175078228012)) (node (node (lf 47830836387863) (lf 14630469639) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 66526963769429) (lf 1024053)) (node (node (lf 14832345243) (lf 128653061865496) (lf 14832345243) (lf 14832345243)) (lf 69823216705567) (lf 9298167940976811344028) (lf 1144052860462170336)) (node (node (lf 56628540203047) (lf 119859653066816) (lf 56628540203047) (lf 56628540203047)) (lf 118210990497987) (lf 1908841) (lf 3506487))) (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 84628054252200188107210772) (lf 17046683655) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1116994424628641944) (lf 119311307448473) (lf 8121032793)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 9371810785588483047582) (lf 69825364418639) (lf 3383707)) (node (node (lf 89464347826477860678582280) (lf 131954818023496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8560262142083443769540) (lf 66528037642281) (lf 3375433))) (node (node (node (lf 1695903) (lf 14227767301) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 12544200349672429617172) (lf 132507192090831)) (node (node (lf 7969822190145161576584) (lf 14227767313) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466155389082) (lf 121510733373595) (lf 69826438225983)) (node (node (lf 53330676293661) (lf 16912449588) (lf 53330676293661) (lf 53330676293661)) (lf 5033746499) (lf 12986944728738600517664) (lf 3162391)) (node (node (lf 58827831861283) (lf 125358687682646) (lf 58827831861283) (lf 58827831861283)) (lf 129207314784459) (lf 136904835899561) (lf 3391835)))) (node (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 14832771277) (lf 130857723322570)) (node (node (lf 29138736029715) (lf 1105972) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 1777753) (lf 16175194345)) (node (node (lf 981886983952629915) (lf 17046839422) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 121510733455565) (lf 17114800321)) (node (node (lf 125905424130211) (lf 119859250413626) (lf 125905424130211) (lf 125905424130211)) (lf 8412670172896167501956) (lf 1062977070777794724) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 138554572243056) (lf 3288719403) (lf 3288719403)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 47832447049751) (lf 15301640199) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 53332287234073) (lf 2089209)) (node (node (lf 12684861589) (lf 139648178307096) (lf 12684861589) (lf 12684861589)) (lf 106115691405487) (lf 53332690034775) (lf 1144050660901912768)) (node (node (lf 100616656707747) (lf 128655746220096) (lf 100616656707747) (lf 100616656707747)) (lf 7896134315035445444742) (lf 66528037642343) (lf 3522875))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 62125695688749) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 88520954929301) (lf 11274616849) (lf 88520954929301) (lf 88520954929301)) (lf 1414164371881812010) (lf 136903761928345) (lf 2040041)) (node (node (lf 12819095707) (lf 12482723892) (lf 12819095707) (lf 12819095707)) (lf 35738222010417) (lf 123710025162959) (lf 3195149)) (node (node (lf 97318121808009) (lf 117661971955796) (lf 97318121808009) (lf 97318121808009)) (lf 8560262142083443769480) (lf 136904835916005) (lf 3490121))) (node (node (node (lf 139273) (lf 14630821978) (lf 139273) (lf 139273)) (lf 8855301943827497320592) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 50029859676187) (lf 14630469649) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026781) (lf 122060556427418) (lf 1720444884026638398)) (node (node (lf 123705863954585) (lf 109963377180726) (lf 123705863954585) (lf 123705863954585)) (lf 13624729795) (lf 15101321437) (lf 3522841)) (node (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 129207314768067) (lf 136904835670185) (lf 3178845))))) (node (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 131956025983066) (lf 129204361715875) (lf 129204361715875)) (lf 6241755211) (lf 9150666052578913616040)) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 10404224882845128286226) (lf 15302008932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 53332555817045) (lf 17114718399)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 117111747289283) (lf 15101272225) (lf 3277089))) (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 702645114753925252) (lf 12886007872) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953558569) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 6241361947) (lf 105563317338136) (lf 6241361947) (lf 6241361947)) (lf 35738356211759) (lf 123709890928845) (lf 16980517089)) (node (node (lf 1026915284316102788) (lf 131953878499386) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56630151028807) (lf 1612345848116068390) (lf 3375413))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 7449468967) (lf 14966972619) (lf 139104127639757)) (node (node (lf 118208171548823) (lf 15704580202) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719529) (lf 136903762043093) (lf 2089175)) (node (node (lf 2214846491) (lf 109962437656616) (lf 2214846491) (lf 2214846491)) (lf 140200551866551) (lf 53332690001951) (lf 3219847)) (node (node (lf 127005875298467) (lf 116561655005256) (lf 127005875298467) (lf 127005875298467)) (lf 99135754527527676485877768) (lf 57731273269289) (lf 3408193))) (node (node (node (lf 1302673) (lf 1089588) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 101715094446217) (lf 12215001142) (lf 101715094446217) (lf 101715094446217)) (lf 105016045559963) (lf 51133398212635) (lf 16712016057)) (node (node (lf 8191210140627843104918) (lf 14630469684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575613) (lf 140202699612319) (lf 3162383)) (node (node (lf 8560118005452542083208) (lf 128657088397396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 58829979639883) (lf 132506789404841) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 125359358771296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315497029) (lf 61030076604459)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 1540279456911376406) (lf 1974385)) (node (node (lf 120409073885339) (lf 16107044881) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 53332555767885) (lf 140203773386943)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 130307766132901) (lf 3211559))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 6376005711) (lf 62129722712109)) (node (node (lf 17044108140563) (lf 14228185172) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136297) (lf 48934106505241) (lf 991285)) (node (node (lf 10805813403) (lf 123155503644696) (lf 10805813403) (lf 10805813403)) (lf 69823350956063) (lf 139103053717661) (lf 16712081601)) (node (node (lf 56628540153895) (lf 109964048269376) (lf 56628540153895) (lf 56628540153895)) (lf 56630687883331) (lf 15638257831) (lf 3408183))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 16040845519) (lf 132507057823917)) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 136904298930389) (lf 1761463)) (node (node (lf 4228112411) (lf 126455112319016) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751548590) (lf 69825364451415) (lf 3482023)) (node (node (lf 26940786663433) (lf 125357748158536) (lf 26940786663433) (lf 26940786663433)) (lf 128107668906181) (lf 66527500738633) (lf 3522881))) (node (node (node (lf 1433735) (lf 12885991488) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 8855446076609906933904) (lf 69826438324271)) (node (node (lf 7969714099905612644488) (lf 12886089792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466222637210) (lf 1558297154224209946) (lf 16980353213)) (node (node (lf 53330676293663) (lf 15704342580) (lf 53330676293663) (lf 53330676293663)) (lf 12953559217) (lf 1843297) (lf 3293455)) (node (node (lf 32438747504683) (lf 139652204838996) (lf 32438747504683) (lf 32438747504683)) (lf 120410416455883) (lf 132506789388489) (lf 3490135)))) (node (node (node (node (lf 73733) (lf 3457383) (lf 73733) (lf 73733)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (lf 14832738507) (lf 1630363545428901930)) (node (node (lf 10403111059) (lf 1187847) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 14967054551) (lf 13577312605488510795824)) (node (node (lf 120409073868947) (lf 16912449553) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472877) (lf 123709890977997) (lf 17114833089)) (node (node (lf 55528894308389) (lf 109963645616186) (lf 55528894308389) (lf 55528894308389)) (lf 8412634141899923931268) (lf 129757943210148) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 138554169589866) (lf 15906349229) (lf 15906349229)) (lf 6375989319) (lf 110016824881924623227781164)) (node (node (lf 47832447000599) (lf 14630838362) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023605) (lf 53332287332377) (lf 827477)) (node (node (lf 10805813397) (lf 131951596797976) (lf 10805813397) (lf 10805813397)) (lf 69823216672799) (lf 9298167940976811278492) (lf 1144052860462170304)) (node (node (lf 88858040197222780681601030) (lf 123158187999296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127007083520195) (lf 62129454243941) (lf 3522871))) (node (node (node (lf 1679517) (lf 3506559) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 62128917192783) (lf 9298240007368015970476)) (node (node (lf 84628054252196339615170568) (lf 17046757502) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1531963) (lf 136903762026649) (lf 8121032761)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 9371806279240076607646) (lf 123710025195735) (lf 3178761)) (node (node (lf 89464347826477860678565896) (lf 136352864600136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7969930299079227113608) (lf 62129453998121) (lf 3408201))) (node (node (node (lf 1695919) (lf 14228168788) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 7969822190145161560200) (lf 14228267092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 122610245001371) (lf 210015244632158)) (node (node (lf 53330676293657) (lf 17046683700) (lf 53330676293657) (lf 53330676293657)) (lf 1450199766641705027) (lf 12986944728738600452128) (lf 3277079)) (node (node (lf 10994520702001000833058) (lf 126458199326806) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410416439491) (lf 128108474212521) (lf 3440987)))) (node (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 4094009381) (lf 128658162139236) (lf 4094009381) (lf 4094009381)) (lf 15906513101) (lf 130857723322538)) (node (node (lf 29139004497941) (lf 12214255623) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558581) (lf 53332287348821) (lf 132507192074417)) (node (node (lf 981886983818403986) (lf 92369177608216) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356244535) (lf 139103053766869) (lf 17114734785)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 1892455) (lf 3326251))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 139654083887216) (lf 3288719399) (lf 3288719399)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953443865) (lf 66526963769369) (lf 2040039)) (node (node (lf 14832345237) (lf 11274715176) (lf 14832345237) (lf 14832345237)) (lf 106115691405471) (lf 69825498701915) (lf 1135043461647171776)) (node (node (lf 127004935774371) (lf 131954281152576) (lf 127004935774371) (lf 127004935774371)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3277117))) (node (node (node (lf 385041) (lf 10200743941) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 84122774184073) (lf 11275477032) (lf 84122774184073) (lf 84122774184073)) (lf 1414164371881811994) (lf 9150593986187843240088) (lf 2040025)) (node (node (lf 14966579355) (lf 12885426228) (lf 14966579355) (lf 14966579355)) (lf 11806208975238779568176) (lf 123710025162911) (lf 3244301)) (node (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443753096) (lf 128108608659657) (lf 3162443))) (node (node (node (lf 270353) (lf 15033171973) (lf 270353) (lf 270353)) (lf 8855301943827363070096) (lf 120960776315076) (lf 131407411994831)) (node (node (lf 50031738724379) (lf 14630920282) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 106113677893785) (lf 116560447045686) (lf 106113677893785) (lf 106113677893785)) (lf 111063963566275) (lf 15101321433) (lf 3195163)) (node (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 981897982156300482) (lf 9150666052579048063176) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190430e83ff00260dec53b4b4780d201ac2c18b4b122a1c4435f868c968317bc56245838e422d82064c58301912c8619286f8907b197c1d487e795d21bda3bbc0b705522cac1958b2d05191dae2f085948eb70a34541828a8a6f1dac03243c38bb616521adc0ad01d9032624e88ff010e021402780530a0a240c2998537164203245a080ed0992135426b829d11f623cc48a853d06b624743ad86db107a20fc4038b6686b7135c48a84c911f614f426a88f3019e1274282835b078624442e98ac916990f0e282849d0a7a0f0c56981510dee092432c889700f62d1c2da86db107620e4425884f0fea1f9c27584ed091610cc04780650eda20a4394877711de2bb405f43c390a6213441f884f0fd620f4401848b0db60f0c2b94b419206127428288db1696245426984c711e623ec390853d1222117c2b98807107e1fac59588e78d86239a218c5d90db5032605680c9123a2d041adc53f093a225c03d8505019e132426a84d711f623cc48a848d0fd21f9c3f7884b109e20343fa88031072215c2768b4d0aea15cc56986f71222048c0a384310cb209245a380650b6a1db436d882906b61e1c0bc4b418192247429f80ad093a141446d8b6911f612343f3884f10062d2c48a857502ee2d025b4c4c716c12b2e5678574819312742828b69098a132426388f311b62454064875b0e261c5c36d891111de20f422f817715952cbe0bb857515932b2436d40c981922cba3adc5d30eb52da647d853d0e2e23bc47d80ad093a12343f3884f1006127438985730aea24440bb845f11b613544794b67969a1d6a5b2c80d10152c7e0088117163d2d8e5b0871116a52d865a5891496bf05dc595857516bb2b944014b5b8d262d664268b57909e20aa5aac68d0c392d4e48c8b518d6a238a5a7c65b0b452d3622f84bb0ae52d2e35788e28193021c042829d05560b0c47388db0192132407a4b4982ee236a475c2ef11d52d1e04580890dd61a9a5a2c6590ded1d3640a874d10a61bda59fcb3f11ed2d0e2ee868c96831c944774b3f8d76238a59ec1af0b492cee2598b3988be15ca59bc32b15822bb259ac8530f6320fc3d84b3390a62cc641f8814965f1c5c4774b2d8fde20343da4ac9959220f2595c0b709192ca61338694964f197437b4b258a3e13e2591c2f70de12c86029804f08f214ca58fc4010a052c761928aa88f9f21641b087538ea61f3a58dc3a9163319a42d14b178a8a1bda58ac6b112312c4e22f86929623117c34d4b0f8cd21692586c6ab12292c2e05b8b09863e0a32583c6b711ed1d164248744960b05d43b4c76900c92c0e56f83c494d3213c5344af58cd22bd2580c1770af12bfe17c83608eb71c4c48847438eb601323a0c7430e812bf60f881f509da13ac07f810507d20f9453647df908e1f7a57dc37b082a0e6a552c31915492be650084c713dd29d62928a7495ef11f41ef47db90661f6a57ac32b0df11d563aa87e709152bce2ca86eb08fd2bc6313869695df1514576c32b0df52bae1d4854515a62ba6549848a95cf20fc3f54ae5909e1f9a571c5bd0ee30ea42d14431885e10c23a5c0650e961dc2181c30305bd2b8622f857895bf204442787d495bb19c437b4adb8eaa213437d4a8f8c9a016a3cdc7530f351e5e41f879690d321a45474ac587221652434cac5016e1b0c4344ad98cbe168a56bc3a909152b561a382ee95a7151437d4ad18dee2b3e54d8802959b094c03c4acb8af62b263a68806958f1ea43e34ac5958a21e2218c4310ded2b163608a8e8f53212c3d4477b901a1dea561c6690b552b06429874d0f620a2a55fc38d08fd1eb63d6884f0f892af63a6883c957720f441f87c895731bec21c86f8956f0cac145477f90921dfa55ac31105dd2ace33286f69563205c2d247998726016a3a7c74f0f312abe2ab84fc955b195402d4aab95361e9a554c53f0df52a3e547888c954f0ff42814aa5862e016a551c38b08fd2a861c8852908fd2a7e32f86db0df22a7641c8a9b909e213254cc5a3151a20e254bc83d107e20ba54ac3a70b451e4641b87908fbb0e441ef47518ea21f72549c7eb107e214a548c6690df115362a683b109152a3e3578864951b213c4084a8b8b32165c211864f00b52a261058624950f18a4309481d909e2072542c4190456016a3cac1d31022213c3ca4a83817a02ec5304a818f66205e419881694ff0bbc0b284fc94fb045c27e4a7b816e0a3253cc1af051529de2cd85950bea068a53ac52300b529ce30f8625046e106402d47698ed21d7602687478e8e1d72538c65b0b491d063a0800094df0ff43114a6d800201343a088470eb529ae42787ac94d320442d14a678c92191c02d4a6587f6298e2b284f887ef0cc437c43b387660fdc1bf4a61836606d452fc00100ca1d14424876894af1da40324a4f86f61872524ca49137e25ec5268a5e9493293c4c68a2b05561b6c2da8a490b861ab42ca89d50722295a527ca5f0556293a52fc6db0b6a29242de85d30d5a16544f2839113a129764b685bd12e1296e15b897a94b30b044a04a5793ca16f44f44a55893a291c23f839114a7294c4f984bb1391294e25484ad13992946526897b149f0adc4ad4a4d854a0aac4af4a4b9492288c51685b7147529265248a1d0b7a2882524c5b90b9228aa523ca471492277425489e0949312d425189f2948f27ac4fe849f142d) (q (ReplayFast.packedGroup 6 0x212410648a782c6032a44cc1770aed0d461a8889891470c94198897a86a31bec4488350914322444c68b271315227632d861091332654576897891230cc437d488b889e1a34444c0730ad9221e038806d0ad921ee34e86a10c3921b6436887b09761304497487b939a12fc494486d942e24e425e89d6810b21ec4364045810a0112441c0a5090121ee43d89f3096224ba43ec483027e11fa43dc4a9097e24b2439c0890a161fca436ca1713fa12ac49c486392d225942548972909f015c08c483f831e20fa425c31f054e0d7a424c61d04561892423c177057e0d9241fc227034520de18f82a7035e0a2c3d6c7ad06bd20ce2de8a9e802b222c00a482990f620fa406c877106d200643788328ff321ac41447f5912220323f9c88110011fbe44787f88fc722543fa47d391121fca3e8c8730fdd1f0e43387e28f7b221c3e947b991061f42125c8630f85069643687bc811321f43dc402d86762ad200ec01d0059008601081a480f3092c0444045803a0112020c01d0081010e00e8042807701f401d403980fa00e201ec07d007900ee012803a8073009401c403d804a00f2006c00d00f1002e00580788013002403c40159196005241fc8b3002920de45780149067229c00a482991420052406c8d30029200645d80148ff3233c00a47f591ae00523f9c8c700291fbe45580148fc7227400a47d3918600523e8c8bf00291f0e44c80148f7b228c00a47b9916e0052037c06f002901b60368014806700cc00a403180620052016c02d002901c60388014805f00bc00a404d8f8601323cfc7c30f3d019640080648ec320a43b0474990521d22000c83700011e2e41b878a8eb320dc3ac479d90921e723c6c8470f191dd64238774812320fc048478390961fd23c0c84b0f711df642787f2825b1f4409647738fa21ef23b7c7d10ef910ee406843a8edb20343fc4765901a1fba1bbc83306ed10ee3f1843a86ef1f4c1bb41538f06054a096c781025902463b9809080cb1dbc03247618eda0192026c76500991d7e3af804c8e931d8402640018e920002530c027150529560148a6088e300cc5b7446f8da62952136c65b15c509ae1678b8284d302041354225810209b20bcc07f02f1066604082688037006c0cc40bf804e02fa0dcc029037106de01481b68077005c01d4039802e00e201ec0170079069611381a481130224112408b811611ba1e0c03307810ef601983bc877f00cc1df439980460e62022c02d008911b6045847088d3022c234446b811611b213fc08b08d5029e00f80a68153007c05440ab803e02aa13dc08904f50616044827e810f021c0c24041805a0102021c02d0085032e01780ca839300c40e440cd805e03321cac023072909f6044827c834f00840d34183810e060a0e5c03103950e6e011839a872f008c1cb439d80460e720d1c02103450556043815491cf10544734afb80462bea112c22504f92e760bb82b506c12e6e1fd84f897332d6437c4b9787f619fc30e4821906620825cac03f01ed1eae41f87aa903f212c40f4b938c86187420a85948c7f057c177463d8c7a18fc02d4b918c4e1a525c7c20305d91d9e3b38064971b114c2bc4b8b8a961bea3b1c04d10021d8a3a2c74500011d1e134804d0e8e1e8a5c4c241047e0a2a5c3c20905d906960c781a4970b2d6434a4b83807e137407a4b8195262caa5bfc1b30b49060633486f682ab0554097818096af1a4c408cb5710212056429865f0b6e20525bec3f906fd2dee1c7859494e70bd4176813314e52de603287670ead2a3e3278a8e902b20fc40a85a48b9b17345944b7786620b7a5bac3f70df20d46192897a869f0d44039834e96b72d6c1fb4b73816e12bc2474b71909a1be25b7c3bd087e11343534b6d84a2083a5a4c52f0a5a016a58ac05700b20c6a586c45f0cb616fc3158692960f0a9c18f828a95ef06742cb4acd80622b3256cc01f0046120a47bc6bb0d72278a477c6bd11d71b1c4fe4767908e1d9a473c37b08011a6e133869a8fbb134c3ee47e5907e1f92027c8e3009e2d4c28f88db8d7623da3bcc83f0ef1213642688548f6f1f443db484d902e168a064c2cb06e1013e0278907160e013c48380c91619202e24585a30fd7205c3f647cb80a21f2a064c0c90dcf1b0447d40c995b22c54294890311fe1c4448e853f0e4a23bc39089110dde03240458087010a141440588e710a62144426883f1096213c3f587f50f8a13b407c88eb167223cc5a4839f0926122c05684ab11b603d407786e715ed2d260458087010a0f5c1ee847d0bfa237c13383630dce03dc5a44b39894e2ce2473caef11cd202e29f880a95b32c54294890311fe1c4448e853f0e4a23bc39089110dde013c06485050d8223ec56c8b6d11e6129c22f857310172014405884b101a1fd442b84ed15a603e44754b6d853a022c043808507ae0f7423e85fd01ee237c15f88da95b3241c1cf86bf121616dc32f874d15b12c560278b15120d2dae55e86da968f130436d404f809e2d4a3eec5f30fb923ae18e832511d5013e0278b60906319745ad8b268fbb022c04287dc8fb32154029c69900a320cc418404f8d7a247447f86c111f6153c35f890b168e014448687211222013c02986eb0dba1c8c5938595120614cc4298381072220fc47987d916d316fc5b3c4a710bb0ea422f83c480a3014442e806b00a6) (ReplayFast.packedGroup 6 0x9943b4400380062ab2634c00318d11e6600187988063000c01848b7800622da31ec0030c79231e00188c680df000c03748878006221a457c003115d01b6001806c805f000c0174071800601c2019c00300652d260018b48954b000c5524a75800629d2542c00315092a2e0018a8a94ef000c53b405b8006016a533c00314cd32b621183969957196c5b74ca98a9e1bda653c4d5014d329620a83fe8a6704cc08c4479827e14cc23e847907ad328e113820c99431ab44064c9f8a8a127c3bb4c9d8a8a15ca64dc2c70535035605b80d498ff1a0463f4c998a9e2c9a644c0b50aa21232447c54f0919219e2a786fa803f14f424640078d621fd2002c4f9089e1872001c003111e1b0c00f4003800e00140018c84848b091411f835e803f007c4334c6d894a2caa56cc26710c3117c34c401f803e2184003800500061aec4068ad909ae31b256cc003000e001435d8ad9101930be264848297d7082417a4aff985e00e23c5c78b00352256104834905e9220610782f286530a7c19480bd051921de55d836090df15541d2848a90d70a7c18f8afe8f87197437c401f800e0014001801f18d902262a18bea803f000c00280071912000c0038005003e21dc414401f8f8621bc64c888110d6001c002800309561aec406801f011214f43bb889499331c8c003800500063222011c66d0ecd007e011801f192f147c24247bf8a7e1bec276831d01f20bba3a4c7490f7d1f0e3e18007000a000c64acc850fdd1f0e0018005000e1f0c39287f48f87001c00280030d6a1f0a649c7b7051d324605e848c991f0ea45b94c8d8d561fba5e6c3231799322e1b1812906bd2c8e3138b228ccb19942a486f69907320c3f747e78aaa1f9a644c6b50fe9321e29e8b38990b1abc3e14c838d521fd2640c6ad0fdd31fe104861e98fb05940af82f098db1abc3f7487798da1aec43b4c7b84ce212a63cc3a9169d31de07b80f302ae060a63acad716ba2cea21fc3db087e0f7a639c7110fe92256388889498e31aec3e14c6f888e1402636c4c715b131ae261848098d31914321805a98cf123c3f5c7eb0b4d2b7e56f83c698cb0ebc1d88a5e98c7043c280446788ce0f72630c3790781317e177822905e907de121818b03ed317613385d50d31316e1468c5706521d9a1a3c34705d93166481800b00121fca62bc28d048a0a3a3ccc481090605043cc4c558bee314e01f83da8b1f163c2c8842698a30e346144c4f898212bc4fe4c4d87260f0a625c093014d1f9e33283a50fcd31263b787f0988f14542404c458106020434c4bd38cce1be2556c6531559065e5e981971209310e294848098830aec15989c0987f133428a8be6987b0afc0bb836298770cc44194c398356169261bc37b186b10541cb4c3397fa1212618c5df158930be3ac875e983b30741e24c2d88ba103c34943a18742122a615c3911853131423f4c2789921202612c51f0901308e28f8be6984310542804add8b2e166c2f98394909b19c41d3884d15b9307e1c884829187020c4614c1d95ca1f5260dc6bf0d8626223bec77d100530661928ae385f22b8a60bc3250df510fe21f846a982b134c5f34c1397fa13f23c3c78709f1304631c8594981f166c606c83f0c45302e2ed864b0b2d2ffe2868bfe98130c94603c2f9173930162538c0388be2ce409585789803190451a445b88b618b43494bff81fe13b23c3c15f0a011d860bc87610f0d102e2bc840b0ae92ff60988095014d2fee0988484951f1e043e340258056009454788a897f319043784bf78c82166a5fac039078d0cd6333833497e713545f345d18b6a17442ec896b158a2582234c41308d1238e4718009001a002c3e14bf180161fba5f4cbe9131d2fbe3348a2c97db1e1452b817917d711542bc4be98a8a1b3c4fe40198032005c43480d68b3b0e442ce4be7872211fa5f2c08f09192f8e2aa8ae915b92f864b8865f12d92f7e4b7865d12e12f762a2848c97b7285432e8a1297b32b0437c4bd7832208325eac9c5063e264a5e9c07d0102075a5e8c65f13752f3e100861e979b0be40b783608063003400480309797184c2048616979319142cd4bc78bb6165a3ffc04d0ffe144a5e2c44711cd2f0e5df82de978319741fb4bbf8ee621625dec65f07ed2eee22f84bd0ae520c6314845f10612ee622f865d0d252ede48488c10ed12ed60d681ab14bd2ece264847e88b3142422c8572976316642ca823503452ebe133835e975b099c4234bab835e2c3a5d4ca3308be274a5d3cb650ae52e963dd87f715fa0b725d1cba313c212844e64ba3893e129c4e34ba195261bda5cfcad3173a2e0e3a9885896df0ea44054ae384ce0acc1af4ab586620a32558c8510ded2a7e1c5837e866b097c34c4333866a0ccc3b44a6d820a29b2547c45f078d23fe47f800d0012002c044483784ce20da3bfc77d103a2bf430941078efe041a541c1790e921e1a539c1af1561235e4b3853d12c91dfe3bf8a5691a7234c16082b7127d234e4a282bb12bd0abe46982af0576256a469c93f054a2502467c8cf11a6280c2a789f291a714fc2a289f0919f286c500853d1419232e220844b07b9231e1058a729187117422b8768917f22fc4a082c5124522fe15882af123d22ee50d850b141922de547805b0726166a459c25104aa064a31ec20b0c7a187a457c63d0c3922ae03b84470c4a))) (q (ReplayFast.packedGroup 6 0x352652a828a9a8f1aec4064d45922a1ac43dc48af80b60fd44574d4384a60d5204bc15b012e03326a0c6b512ed34fe0d6866b0b4934d60058d349a7b31bc4738500975f14f4254848a95ff133469d47c182ea05dc57f433980ca1f0419c4b4b96960d8a027c4bb009e2c42536c0ff14d90b061608bae9a77177c658463f82be0bd431f8229041d029e241887d014d34e62bf857d08fd34de3558a269a6b002400687e29a670034004800b105134c617e88c29a5f1d5c01e4d27897e17546938c3c9a5b109402d41e783d2079c116827c9a57016c1c9847e84f708b413d4d2989a233842404d2795761b6a5f6c55b17d9085e33b82750d4d006e0c48243042e006a692cad10aed008e33780229a4719a448346a18d4a1a8411c478989fa13e408783f500b5006e0dc878900352e3e1898b8e9a4308a41084d1f833a166268ec6690e9a2c3a68dc2dd1a3307b430f4c3d84ce30f268bc6b512c9081e103800a837b071c0de8604861f0c3c186805a9a2b1bc4689c3151a230c4c02d4d0f87ca1da266ec22319b93436428878116ed046e08d805b02ba0c4c0ff82ec9a171aac4b54cbd8d621ad44b54037806e32f2661c0371985000e01b800298d300dc6344799806e1e6245bc037116d18f601b863c918f00dc46348af806e22ba005c0370015002601b8008801b00dc0064b49806e2d22552c037154929d601b8a74950b00dc5424a8b806e2a2a020c0370081010e01b804280b700dc02d4a67806e299a684c0370a42147402d4d078a7a2b5a09dc13b0901341616184b10db5340e3af80fb0a6d2fc601b800d17e1340601b8b490cad33ee51f832b137d33d6195828c96e3197c2df8b7099cf00dc533861e8c7f059431f4ce1806e149c295805a99ab1adc4f64cd38dfa2ccc2d2420d8c461874128820c8eb70c7c155875a998b093c1064c798d7e25b4360896518f225842fe872512ea1ac44b58cb1197f1acc4b14cb1806e0e445f385950b3221f4212823500b531e638e89770e5e25c41d4865f0b7e168c38e89770e5e25c432f881710aa31e2651c8190eca129c2a28ad698f31cc458b896898cb151441e4c4d835e171c2d34c03888a0df41ff4bed806e0fd402d851b021213f2459c19d11652c0e0ad8b0297af05945dbc15d09f92ed6334896e96c725ac358897496c30ac44ad4b578e2625c23c4c78d0f112d4e4b084ad12c905860b0809888d310f423440c1818201b25a8c32512bd2d2e0b788c2967f105c2004b2f893e14f42b94b09853e2c22582c6b91341250614f82b312812c0e04b8118959b2794556c6bb12d92a5e4b88cb112d9247621e841308d524660b4826a810f060c0438137007e03ca48ac0370016003400487f484ab00fc0f4403184aa00dc01849118552338247dc4bf11f51a261518a7a8d0f00dc098805a8a6b1a1c03b86888a6314c402b8534921b00ac632490b80522ed2136c4ad04d9241e2e18cd487db0fb4662476180fe1d82481c885176d23ee1618b2e8113129c044464d8c9a3132455c44f115523ce2df8c7891bf130c62148db849a2f5a42dc44519cd1f760c78ca280d700dc0058009001a1ef2034c037159900c6005803080cf068c2cd403780d601a403388e319a6241c01b88f3169624543ee88da8dcf0e44242458386620a2a01bc03716a5097e19581af196d00de2c18b6304be2ab439e86bf12222d8c48e890b0cbe16fc01b8aad04be1cf4481845f0702216c373889787520f1453487d490b72ab448184a70dcd103e0b78b0484db174c13683a91605097e5b08b511231013e54b86da806f2d8401b88fb009e2cfa01bc03712161afc5b04037806e334c4838aad120616543138cf519f62444486807b88be16fc32d8b5718f100de5a58915197e23ec66989070bba242c2da85ed122217d446f80370d7a247201bc3a9155a240c22f84a7112e01ec42d85450cbe29a4401882b0faa300c2bc86990d260f1c1e2825f04ce098c2078037039e1d742d48bed102e052c42a86fc99ff20fc30f4cfd8a8a2c9a67dccd3120e19045a94cf9894e2b5a67bc00f014d33d666989070c962d4a65fc04f1696245459fccbf167d33ce35d88e29773175c5dc4cf18e0613e2649c38b0909087e1958cb68437087c10d81d28e93324c40d430b8e920c2a5bccb7900712466392891899df0874111836499db1044206857a97bb127c5ee4ceb854e16ec0d785a51733206c3db8ab68b9b19745cc85cc8dc71b8c23f4ce98a7e2bb2673c37d077d33960e581e2955b33945a9475584c22ab221cc3a90eaa1f52217c42f08721a4a672c72316c1338e1fe84f899c30cac53d4cdf8022029a66ec21d06bd336e62e82670ae20d9266cc11705e5335e242809509f933562568b6e99a701a4033806b0d72238a668c5bf1625333e08b8500999b1ad44714ccb8d5e238a049c0f701ea024c0664cc987ba31841ef4cc780ca1e4c0db4cc58c860e2430e844d06fd30d65278c34951f25e44d68bab1349212e18f884b151e0b725e9c20b0c4509061208bd299870bbc17a81410452016a3b6c76d10ad330612b835700ea1a2a65fc4c708fd32f6212814100b5041e27784eb029e049c0834cbb8ee6208a65cc51518d531be63784fc996f0a7c1454cb5827a029a659c96112e225942df83a9101632c632d896e995f24fc4b6895b12e2257c41b895c955b) (q (ReplayFast.packedGroup 6 0x20326d7cdb313dd2f7e5ef89769b2310541bd8394869f268c32f89a6869b36a418e834d069e0d4c03b88e71b5e14ec6da86f10a020bdc07c82110d9e1b742b6857f184a364437d88510f0236dc35682df133136de16f89a89b6b0d341a786c3161936ce4ed84a1140136c61d48b70995728e44ed8a3f140232ac5184daf9b520d341a9807711ce13e242fca43146a275c4fe8a2d15220ea45998b188033006442f434d8e120d326d6c7f50d6620326d5c9b3135e26ec47989be990332044064da980ea239c2f14da785f20b7a6d2cda513da1aec4ba4da58d6a32fa1a6c6c909fa13e40ae88e700ee0d32457c8af1a7a0b9c37886dd1a99368e6a78bf09b43239c1bd8070915f22bc5eb8d850de234f4108813306ce309408c83cf00222c541cb4d9b9b3613ea24ac49514812ed65da896c9b3f264c15289769b3708442404d53896627ca66ac1af14e122be66a88ae94b7296c4c7829f1381296e5268a5a909f0034004884f073522be4f18cbd15f613e4384834f0d86342a299c5330de1094e0998b028423025445741c7838e2f5c005821104a635c46a942538b22094a6a9c2111a7a0b9c3788d848423071c1088bd70016093c12b861f1b36239c69e8d5302661bc43728b0c892b1ad44b943bd892a0ef26cdc00f090222bc69e4d998d622912108c1c7002608446cc85911b36094c005811502ca13ec47383f504160e5430f85df0bde1a32129c2531b3b08140c94d9b86920d2c0054d9999aa0842685c8f71a1535a64a68a1d143e261c5488b33175508460e382110b2235a44738d71001605946b88bb70015365e15786da9b2b1bec37c8d7f0cbe3602657c2f7195e1abc6bec6bb13d535d635d89989ae3095c127861e9ad3354c6b881651ad135c627d81091ad3002c034824f03250846009839b15f6178c02b82109aa708442f1c16502ba13ea108c00f023214020e3c5e3038e08441e78075001e31bc24088af82620462108c0750bc601dc382835706a6071c45785910726363c36682110ac2111c2ac844f0c3a2c3414cc5ed1a4108465cd807500ee0d5c366800f18de046436186cf00aa084414c4d2198ea301e35a8b1b92da25944b4897712e22584651829494a7294c4eb89fd094e285a586cd71148f1ad46a948af80ea178c009800f072e015c08c8c6e90230f3c240426d88be09b21e8c8f310222c3214ac96d12ca25bc47989608393064c36481c8838f178c03b8075002616d458d8591038e0fbc1fd8add072a0f3c1e885df0bee17bc14a8d9506a50a5636382950e2a355214bc94f134626ec571896c852b003c18e8a471aaa1bc438b834d1a42064c0d48297052a02ac60389e913d622bc6c940ab81e603d409b80aa980f0b244578d9314c71aec4b948af9082211440b87530a2229c44de896f12a22b8c4d245119422268c4dd896d180e24ca164c6bb12e1071e58d85910bc601dc03a8013001e298c1ab8353038e22bc56e82c900ae016408c84ff0a7615842ac844f0c3a08440c981a9052e1c9402b85f30bea01142f6800f0b6a31d46be80ab1ad203cc24e85109ad3356c288c5110d66279c68e89e48a23144450048af8bc62c6c03a807714c60d5c1a98591115e35d4227861d1ad20e3c6cacd551b1f2a943784d6980260e540de8d689aeb01d4009800f09fe046402b8133025e0e541e783cd0b121bc439a41c78b2201dc0098b970bbe071c1ca8d698326016410848af80ea178c03b8a6316361644009800f063a16d42f785db072a015c02c811909fe14ec2b08559089e291c4578d9104221bec0c9885303522b9c6c78d1d13a62b5c4fc4d599b1e347451a86ad13cd2c6e2f1807700ea004c007839b15f6015c08c8b1b06a6356439289e29ab3178c03b807515f6003c009839b00ae046458d83531aaa32f61b386f09637159427f45e380ee356463782eb0bc616442f885db1ae9178e6ac80131ad217e41cb841514c613e42b0853b17a631bc17386f10bc617e418e85b51b2a1bec4298b31197a27644ff8a37163628ba6caccbd1489353e3548d4e9b0b32f46c24bef97de28d26c9c8d30db5364652186ad13dd34de69b8a428533064c14c86d09b1f28b46c6c6ad13c9362e5218d898d5e25da63ac9d918ea28f26c3c9f5143a23cc4e74d598dba35626c2ca250d7225d26c1ca4513fe151450c4d639ac627d26c0ca110a8a27da6bfca3f13f6151450a4c75948a27fc51b8a19145e328c47945119436276c4f78a310a2231d26beca3f145634745194d7b94560ea44ea4cd595f633526bcca271aef1ae44bb4cd58a020b9c37889e393c633545124d7583260a640e44d598e0a01d46b485911ab231bc1c8839305d60b9c087819300b616bc0de8d43047209dc3024d598e0a35642ac8d651aa935ce35a86bb13d935666ac8d559aaa1aa435989ea9ae3290435789749adf27f42a28a169adb28ec6b5c6af12e135a663782e70de235326b3c5af0325357e2ac8d5f1acb1bc4188873c9ac715145074d5f93c6357a6b0ca210d5628ea6afcd4f148135764fe86ab13e9278e35886b313c5356e6ad8d5d125612ac4f04d5d893e12944974d5b93e6277425b892c9ab335641f78d149ab313fc17386f09aaf1ab44b14d5594821ab44f64d538d5225ca685cd0b12e535366a68d518d5e342a6a7c6ab1449353651186b11481352e087813d05e5) (ReplayFast.packedGroup 6 0x1abc4b8895d12be24fc4ad8267058331ec42587c503da2a6c30f865916e9094e41c884515361d4c5ba8943134e26544bc832b0581081e6e087d7161a1bc46f6887b0be2081c1c98005154a0efc39e82531bea26a44eb8a2d148628ec4e089fd064a36c26fac6f1154a1cf400283bf04a636246f986af12be0c943f14df38d5e2572662cc1717a21bda43dc6f11bda0bdc2c885b50c0a1ca434e887b0c3e36440f68229116e04cc09e84fd184a14ec6f989a9148627041928cc5182d37ce24e853b1b2620e454d86af1be325dc6f7c95d182e257a6f6c39106a53206590895e989f320462784b1139137ae4cb8325135d32e665c82111a7937a635a896c9bbf18ac34a48a19142377c4d24de7947a28bc4ff89d9184236c261acb6b10a520064d48c3510012f565ea89ac9bcb26a442f83251381378e4d18325137537866b78a429b7336e437b4ddf964e269a002c3fb0009375e1388238995f267c2a2899a97a32f444df47f9977e0fda129c5570986094a103cd91072a1fe430e862304a2015c007820700ea1a32129c4fd04a6126a524c3fb0ab213e23ebcdc1161a1c5c37887130e2a375c3648dd90d8e1b1407c82f7070216d46578a530fae29246eec841102e376e3578294995f0e442fb8cae9bb313f4280856511cd375e3818dd6983b307467c4dd7961a1bc427e84f90266105402d82290e02339a3ebca531352275c50b8a2d13fa28ec4e0898f08be0ea418f83c50fae1e046db4dd594221dc44e6485d92c225a442e896c9ba7010c16981e29ba327dc59589329b9f1abc4b4421d8d3208743494dcd8212016a54cc3a91531372e40b8c4c81db0b440764dc992fa2b5c4c44dc793ca27744f08cf9138d37166ba895c9b8706d405d890c9b7b15fc64644ff930e1aac4c742078232081c22784fe84a31874128862292470a9415e89229b7336e432f898d1122269a6dcc9a3112226226d6c1bb0325368e039868c9a8b044c0364d278d6a25a2666c995065625e2662cbbf05b92f3e0848113179e016a650c4f9190614025e7cbcf00d9323669e8c251907057c1084c81925a12b449444b7942e24e425b89ea949b293452d895a986b0cc44c74c2193560cc44c84bd7986e0e5c21084f8976f0c7c4dc4b9b9736197c32e8a28973728ac3348a32800f1b740034b4387163552440c34311012b7628181350a712aee4c382a512d52996101862294c711440064a4f93f2151450948af80de0d52455cc8d0f71221e4ff897513221a2449d48119ae2080c30f862307f61a32400ca43146a25545168a3b1b7a263a3f1c97712e225b44b08db112c91c3e278861d089e1a32003c0070e1b128c1a9470b801632845f8469f93de178e35d89768a37146c02d41a580ea0692251c51f16190a5614a897086af28dc4ec89ff145e23cc51e435386060d3653189ea86071abc6ab42e5999a2452125c2c31a4d071e28f8d84834b01dc1ab4007838e0d340d280070b2235c4172824b07162f5c1a98da900e21b74181435386a635c453e878909fa01c410182e70c3e08e434f85ad0d190d4e386878904061c2c30f42e597f20c4c18a82e500b60bae20a862284970d340038d71034a071c17581651b52092c2f983851901092e1758165034a0d340038d710496071c6c88353089e0034251830285d70d340038d710b2206940e38ce314fa13e45db880d00e20fd456e86ad17e1092e38681a5069a071c6718a7d1b59001e0d288af04962f5c0d285e31b8636a41a681c705d60e0c00387b885d730dc28082eb0c451c261898d848e0f1ad44b845e397ae06941a681c719c629f427e806f0f7201c417386f10d622452125c1a5069a071c57d85e3199e13e412583530e1e113c006839900e232042fc85e90d190d4e31082eb0a01092e12b8a4f00dd06961a681c70e1235c4125838b17ae0e4c0d283530e12092c1c581c717ae0d346b881a51156002466687f48607002464141a59ae20c7427e84f9102203e408c83fb034a01540998cc50de2187c3fa86590e0e1f8c47183030f02214437c44a38bda2d0a125c34d0e1235c40e3824b02ca22ac00687f90be6128a1a9cd8f06a5128e0b28db884970d343848d71038e0c742da8ce30ff20f3c1e585f7071e17cc2f78bb710222034017824b0fde005424d88291b5a128c5fc8d8f05ee20046c98abb058120465cd80088ff3364461083948e130d340e387f917ae370c40886f11b8a0d9c1a9c70906a520466e181c7069a1fe45eb8dc5110e0024637844f0422204461a48879b86071c1a687f917ae29941ab83531a8a0e0c3678071110e1cc46d14d45986e140408c8055041929966e181c7069a2f5c532800d0012351261acc350c39371627c84fd186e08444084dc39ae20d326e0cd511b7f288c427c6b912e51fe657d85e30ff2213c45584f8909f2bec42785009843016410647f984ae18721a6c34d0ff222be37882e706260c54610805a8ff3071c457834d063a16d46d2838b1a7a366c08b870d190617b42ee85f50d861fe43f187d3002a092c3de8dbd99aa36ee5998a909b7300340048c809b5300242238cce9b3729f46d084f8869b0d3465e834d1b5222bc3828da507222c346dc835700ee239c6cd86c10e6215b26cdc5dd1b361b0426782989b73177439886cf053136d66a08a44951f268c54789429b671ad448a4c7198e2)))) (q (q (ReplayFast.packedGroup 6 0x17bc6c8839506f2140c09a811500b62cec18986a30d3a21743504b3b8bd23552531c949035e25fa47bc7b911c517a647b86bd0bd123de0d381c70bd2069c28a88f70a3e342400385f30716081c45586c11a4123de2f481a70bda071a455ca6509eb13d462f485d83f6298a2f4c4a3034d0e762ee85e907391c3e35d89688d6f17b42fc839c89e313c43608bb68afb1c1c51e40538b6a17d42f9870d00a615f46e386bb196625b22bec70d0afa1fb457387db102e201c42e8dd50d762ce44e3405393f627744f989c9129626cc59d845f04ce014c404457d945635ec40544f189e21af45db44f1834e13c428f857d0bd723dc4b186b712d515f60d384f10a32222428f8c7f176e14ec2da85dd0be61c3c2f58b9b0dee214c5738b1b0d76371a278cd8518fe2edc0d384f1084217742f9857d1116187464a88ab072932560d384f3000e0e2c6848c5f040d31fe0d38bb70bda10842fc81c707392ede5db83528afb15f40d34bb7834e147c5db838b1a992ede0d384f30842001c661820693c707fc17a41a78dba069a455c9e30bba0e1414c47d9889e1a2a368cdab137914ce18787d900b5069e0d3837b002222ac36885010f0e14ca4d0cbb713412d0e4f589fd075212844054a8d8de20e1c68848ab834e0dec280810f0da22a3445583871a1522ae0d3837b0a02043c45586d0951b0e24455cd110de1217e37d8607164e33ea3ecc1fb1bad1b4636881a68e13263c19589c08da32d0c6a64607937a2bb44c546038f0e0014128800c8bf725c435d89e88bd736bc65545e78d72289a2f2c7d90ded0e6e6518770872f25dc4b68d1d12dd069e36e81a683bf1f5454685a6838717b46c241a783be081c0e181a683bf1bc458641c3839210540e141c98a020ba431141c39a262c320d3c39b034e0e5c0ef81870386081c00385b5039214ec5e285010f0e179c2f281cd0bf61bc439482e90d3a1a940dd800b0852158469b8d51119a244c51a89c1145a217c196832f0656331c68e41bb837609622f2c5e7040e07245e28501021e069c0e186030bca1bc22f3c1c31b09072610381df0386001c0e4439b838636143788207000e069c0e181df072e0e6c5e28501021e179c2ff45af97361bda1cdc39b0b5d179e6c285e58626016c1c68d0a839316bc0ff870905d9070e0d382070b6a16440ef81c30be217bc0e48b0d0de20c4c18a88b70b5e364428082e9032606a429d8d590d3d0726103870309f216bc47381ff00ee07220e1c20703be16440d38397161a359437883130b5e15642ab855b03861b422d7c4f909fa1054087805a8733262c19589bc872f081c0ef800719e23764087841500b607fc17683131619077e1038d9b178a333c64a41a7834e081c00381df0b5a1bc45c7861d062a105402d41df9b0a069c103800703be16b446341df834e081c63f86c50bb62e5c5868bf91aca0c4c18a878900b6156c1c98da91a8e238a0d3c2070b5e077c2f285e7186e0e5c69e8ccf00b2069c64a83990de20ba46b343998b5e35320efc5af040e001c1cc8d3d022a045c36288ab0c0e17ac5eb81df1aca1cd25c2cb270cba2e120efc1bf0ab2002c6ce820503be16b412c46079a7a043c303838d00b60e6e0ff82ed06260c3439b43998b5e081c1cd839915f601642f58ccf0f0e13e40d386c51156357c6cecd9d038a002a2d7c2070b5e34f41c9810f00b62c34638c3130de116be2ef82070b22364466785010b5e2c3437882e9032631c2632c9d31466319450947b98d721ee267dccfb131937de4dd832b131137d610582f49ad3261c4dc832b1ad1070e00581c31b3b36740054ded931e2704195885e9bcf2f4c0388ceb8c3a0944346488980ee2222512ca2f144a28f44ab89c31322197c6754ac1935628bc51e895712ea264461081af0cbe0fdc1508ac09b971ad44b8896d127e24844ad81af0cbe0ab41988ac107ed36f66da8de71a2e1ad46de8961094e25a26decd170d6a25844b8896d18ca25a26d8c93f167a256a6a9c4a71079081e36e82069a1b328469e88e718f701d41084ba3927e257c129895a96ab09440028b54960b2c144ae4b07943a1ae44b646b18d62268244bc9ab0d6a2572386cba31392354c4ee42078e1a081a425c51f069a1fe628f83028faf1d4c57142c184a6372c3d94253835e2c1a103cdc10fae2c3416085db040e1cf46c7839306a5081e6e082c10bc2176c3eb8207161a1bc46f682f70b6a1cac4258d3d1b7a1b3407c84f91b16239c03a8211184a127412989a9146a28ec4c788a305be19743fc42539b2e1abc5ef825290f72e0c59042c18fae081c6e08b0d0de237b417b85b518f626a451a8a2d148619a41608a17112e0e4c69e8aa501f221ec4e04897948628d4516866913ae26a41c085b51b2227ac25988970be21ca44aa89c11bca2c844298b31175632e6367898e912f28b433489d713520bdc2da8a3b08be225c4fe850109f203e429d86cf164e34344c742c194861cac6f282c111ce364403a8cb898f71f5c1038dc1161a1bc417b8303072634f455280f91b121abc4ae895f176a21ee1928bc31641212e58a83948583155c27c42079b821f5c58682070bb61784425895514760b046c7839306990b0652189a90de20bdc4e082670d9a0b044c7484b840e37042f085db0fae2c34425873d1b1e0e4c181484b8de20bdc3958d8b0d9a) (q (ReplayFast.packedGroup 6 0x28ec4d48a3503160d643958a17048607342fb89d708be0c5c429885110aa2cc440f8051034e2c3c22d8699043a0e8c1d3823f03321e843c687df036e0fac0fa8616862f1cac2d786cf1bc1090e0ed8b0d031625cc3958a35145a244c44682071736001c2da860512aa1aec4f5851f184630a4242849d09aa35bc4fe8bfd127216bc68e880b09fa31bc42981ab035a15b45738145086d062e0ed8a35030a26a41038a3b145a04041438b9b0b6a27041928b2110a6214442a885916621e040288753034e2c3c4b98913119a22342da8da705f22b8c16e89550486062c0f885f7036e275c3c8845b074e340a180ca750de1076e080820717360614586800706020de418b8851103e0c0c28f848519420f84357896f0c22189c18085f7040e2c341bc872b030a04042da83030a3e001c23f86af16361bc41b381db0a760e5c0d4849919350c5e00385190b5e0c7429d81db00061bac18b46b79466284c5d4869283b7001c35b86f106321c240ed859a8e13326c58184fc8d6f29d40d0859a86f30c042fb8207161a001c35b885306f11ade59883030d5e147c14a847f09861cf2236cb311bb50de61038b9b030a1abc640895c8603081c5cd8185161a001c2da86050602189c001852506f2214440f8303090a32841f086af0c2225ba1bcc5af0a760c5e1818485026213f2180c30110a62af41818c23093a135436d82bb8d5e0aec49f43018d6e16bc29d87f90de20c6418b830319ae11b2080c2071736061458685b506f228b451d89a9100228d44c78331039a17dc1fb89d710a6214442a87b116621e0402881a70b4a2dfc22d83a3074e06d44d48913119a22344b9839513821cac50b845f0d3208740cc87a10f461d9c3a0875d02020c046db43959b4e2c240a6808f14a90de65868207030a0de42fb8b9b000e16d43fc83950e560c0c357847f12ba25c44b6895b1636127419884c910661b761588920872b29341ca8853157a1b6c1818517893a11fa1cacb7507290de630282af06061abc611895d12e225b44ad849d18750616586818500060c54292810f040e190432a86270b6a1c242fb837905e60bbc1278345110231bc00543799736145c51d89d7146a1b743958a1708be1a4c416882b103e2a6c30986f903da0de236ec73d155e37b228bcb9b0d5e1b744b788510a2e140236ec6dd0b5d1c26586818500060c5408782070c822e6c32a86270b6a18143848a2d146a0bcc17781ed063a184c548870b90422152384c709005a146e28d873c8e130c0c35783b312da24fc4ad853b035e0e5a36ec53b09f9081e58687270c96061439485ef0be2001c2da82070d6e28b44d489c112e628d450b8de5064a1aec33486f913d6216428f847f09921d4c60489388d6f234c18186af0a3e11fc4ae895f176a127461a8b20840f192c103859a886f1234058890c8187030c017442f885e10dc4178b3116311a9632f8a988d471d645fa46a18766342461945e992c20a944be458f92c60a944bf41c7893a12840e389ea858b027448542bb85760b1449040078b1a001a29ac6fb0dee33ec32f8df68a332e6c37c451787c2207c308435790a62cc41ab86b5052911363848a428767342427e418580a62c340c2859b040e113412c8a7517f20c5402d83f5199e379a12cc233102222ac5fc42078be21a7467f41859b16081c5cd8b0d00a616d42cd8517145a06142fb819d0342275c53a8d650de20c5402d858f0fde29f469c853b0aae2d0a0c2c517146a28b458680530b36081c29a85b50c0a20fc0c28d6514ea08cc0cf8cd90e7a0ecc3f7418592aa20fc4b985190de21cac18a8313030a2704620805b034614e4231818d131e109c1f78259068a0d0c0054517961a014c2cd82070a2e06740d08a751aca1bc418a805b0b1e321453e8d390605163e27883f30b02163a28bcb0d00a6166c10386050a2e067c53a8d650a3730fc18143b3907e068c1198cd9076613d419f833d0019081e6c58b0d0e4e1ca42f785f10b6a146c5168a3512aa275c4e089730cd2310429c898f0d9e35bc10389fc8a7306bc5cc8baa8a3717c40298b0d0b3620fc393851b033e063453a86f10d461a74352831500b6109c1f7825905ce13f40b2856d092e11fc181453395362b6c6c08a91149d096617a8259022a002a28dc5f1161a014c28bc59b034608cc3fc86f089eb068c119883f05d911361fe837f0c3a113467544f189fa13e408783f300b5050608b8a7d18be0bbc2818d09073a050420b853888db34242428ca708fd0ece1d9807088a300245f843cd9ae22e1a1cec5170a350de618e82f0840f1d343b841c78a2a11fa0d3ca2d163228d2029c00700a6069c210839d0bba071a08cc00d022a140a029c1a71096069c2518d54800f17a42f58379079a1c440d383cd0a3217a40038207070a13c41bc852506f6140c36084210d6e1c94008811900ea14141c08ceb16361a7c5cd80530d7627842a289dc879b17a46d243cb91462f521cac9a5135a268c4ca8af512f103b602280ec800f17a427881a70842001c1bc85f30e3636443888adc86f317a41a940078dba1a842c885e909e2069c2108007167629d429285190e7a14cc1bc83cb079a22ac29a84f5070a2c7c38543799b220e542368a6506f214d42818451022a003227ac4f508a11c2e385811513c601b2350c5ed0b2217a427881a70842) (ReplayFast.packedGroup 6 0x147c23f4acd8da6313a1dec44b077929d61bd8ca4806f08dc01b45118eba1d0c52b85110e81254632085969283151c0b785748a23198c0d8c1b10b490f560da85a484df15140c040219b4a1c8c3608da50a2200840c285eb033719042ca8b030b2d00865e48b831b4a14443928b87030a17ac3208597033600842fd883f0c3e1964361829683371c946e2819b0dca1aec5f0419b8e4a1b0c3728b7510a62edc57a4021804219042ca8597071e068453a888080430b3c26e86c3007e1c941ea85230a4a29d437786eb04de066c221802107be2bec31145118d821b0c28847f9864a2c845df8da687ab137427c891d07a914466e28b871706369439287230d3e2e6c28883cb16ea214c42c87b10ea62b342fd89410fbe1c344a889b3130225941298b0910d61fe44a54951893e1c3a4a0cb8717063694392869f17362dd442c875310a60f2c28885fb0fbe250435d89649283369439287230a222e0c5c3869f079617ec2f5894117362dd4428881f0f02214c3d884fd09f203e404b83e105be0bdc378862700062274097895104d631923efc7b11362258c4bf87df10962c2443589c70ff302b448c45118d8237145c38da50e4a1c8c5e485fb17061b944a087f91b2a214442c8753164614423fcc3250ff12c8e40f87810d7625bc27e84f901f20f8416f8b2311392f265c1869e976f2b9c35d8bab92d224844ad80b717b926266e8898892831b0c4a04ba38d7627924a0cda514ea1bac3928b87170606142f58b990d3e17ec5cd82979b8a0f2c5ba885310b21ec43a982970fbe1aec5d147df9362258c4a087de973306842cb4b878e4236925c1c7111b492d0e59a8ab496772cec2e385bf12a52cee4ea85c1128d2c3e35a8a449097197c2df884a96171ad44904b039b2229a612887dd0c451b964f089dd136227bc4b1892b064a30245c18ad2888b0aa458543d595f60f541be84450781070e1cf845307a906160c281c314d2147c372848109fa11fc098805314ce3432534c18503861c445344adf93ea1ae44b24a69830a070c39181c3030a17ac36087250bda17d42f985b50bf62b3434f865f15be266c4a18997133e26541d4845f04ce29a4415869895bf1c3456e8adf15eb259435d89dc95bf20f41d4854516e20c944db4add938e1aec4b04adb970630222e6c6290b99070e0c286bd03851eb63d68cb68387061436081851b0a17cc00381c31b4a28cc3618dbc872b0c7c1ca41fd947a197c5224021804207f403c8ce4953301d46d14a819736196c51c4a338a2a133c23f48ab95be168a425cb310ee227720e1c1c3030920de5da89769023279c33489ee858326ac4ec895713860b044c8420d854225ca0c2c185092a06140808811041a1c5450b8a3b146620dc2fb89d708be073438b89c1145a28d432d89a9122622342da8a99115627f452987710752204c40c8b310f021d445b2882f078e1a4c22d821d0f82189c2bd850509fa1bc407c82f71b6d20de0c289551022040438b89c1041a26a451a8a3b0b6a1b24516898f0c062a0466a420d9466001c0c289a9102228ec516810115b61c5c4e0897305f208344aa883714990836320859b1096067453a820d07ea220256dc18509292abe3dd8da695332704527c31f149b1b244c74a33830a36fa514c81d105526f632a819f0b351fe635d895e88df11242004185902235443fc846f030a18124a8ca29137a262c1298950830b13f400381850605269600186f10b361806119831a88df04043fc8b0d1022180438a8d51115611bc38b85b50bee1b244d249e3942605dc49a49a5949a24266ee86da8ff31fe458648ab8d8e0402451c51f0fad213e16189208c032c34408884f0c021904003859b107e188c1fa87f911032fe427e82330266016a427cd51000e213c1814185830a11fa42ec3f50c39213e4258d090766121427c83f50d0d212e0d08bc8909309dc1b848338b4e20643b28ad68c07180c51642c187520b020a0c34b028201b2408c10110031c4c5864417882e140a3efca63051625fa3ebc4fd042212121bcc3fb06f1180e129898e80fb242403e88f086930d24463806e818b0ff4301402f818a00ba3e7c6ab109d1e4665084848f1b214c3d889108e131f3c548451b890211fc5fe8d3c897312fc25c89e08887247423584430c390af64b484bf124109364ae82bd1249072e12681910395126626a847e83c708cc11781e2886f0294623439793760adc4b6426f8c9201e41378ce70c46112434643799092076a1b3c2a50519093e12782ee862f07b430b4243801a316203ec08300fa23e41d483c682fb05f4108419b8336080411c418b87ea2f4a0b0c14102c20022080c18b020236fa103c6710762168a0edcd090f11071e2328426836f00ac01485a6834f0fd4213418b820235420c2c48509aa2ff2080cd8b161a001c1038185020219042cd818b145a28ec4d4865f034e17dc0ce81a113ae083453a83f517f2363c02d873d138204cc59084fd10a614ec2ab8ae713fa071c56b41a78c8225540d38973107e1aec31189eb07ea147c6c741a7935228ec4e08b21064a21643eb89728317001c58681010c82166c0c2818b033a06841068a7517f20fd402d813d14ea1214181418b800e2c3408086410b36081c302851b0c8220fc31183f50ff2363a080c185040e2c342da84e31736040414381db145a))) (q (q (ReplayFast.packedGroup 6 0x285c22f8913119a294c4fe807b075223cc317862d11562064598875116ca20bc1e2838f15b20e041308017192e15e40448bfd0a8e033c5bc40e581ca147c3f94273833e165a072c6bd10021b1c072826d8e2e1fca072c6bd0e7e1af438186c501ca061465387d307021abc6e7896112ca25bc4b8826d12d909c648486af14b906ee001805b0de208cc2cb40e58e06039427e84f9021e045407581bb05ce1bc40018d5083770bb468983ef199503ae1748a850de10396363870309f201dc47380730fae1c0c27c807711ce1af4351871706821c7c27e86c5082e043c62a87f5090a11fc59f8bfd0c0a03ac072827304e213c41e888b303751fd635187171a9d1a8e3e886bd0e7e01dc045870309f2239c03984fd0d8a1af464b87d7026202546a886a3000601bc2cd8595033a18123f9c6bd16191f4e242847f194213840528b3e8fa31af440047bd890a02944d243d18fa600543f988290fa21ef41e887f4994f354451a8a3b144618a403dc9d713fa28d450b8a3b00f628b2556c113155932962e989ce9937172c511430d8b1a014a138c30d04e20dc2351c0030de21a8c38740c982f60322318ca35144618c45204c6182ea0d8248fc13b01251a0e63083da8acb0acc48f43798aca1a0c1bc413b830604dc09d4c9599421202626c6b512bd0b061608a2e8e930ea40d782ad016e1d24626446b883a11aa646c7b10df932164e1832b132127d64b5893193ea261c344893099031ae45104417822e105c53e4c7f936e261465b8968963f197463241ff83fe0bca20bc417163d058612781608d17095c3454c678cba18a4632c6110e161be262fc6bf052d2f6e4e489cd13aa33f44e94b1797b6286a539c32b17b109562fe82cf04a9255e2e08b288f5b28c451f89c5132625dc4ac830904ce06bc3d6425f945e291451e899104be255c0fe87b30b8229ca14bc297162d31664b286b513fd315653e820503f613c40374c3b840631a43114b3f9632165420c805a967716fc53b4b198b3208d42ca4b178d820082406ccf31019093e12782f284bf28bc4ba89c312ae097c4c84af59a821c84522441b83522f621eec6b512b50f6e1ee83db083611aa578c9b9130e094c4a64acf93621bf44b1494f967628ac4a785d713a12ab62818b3f09f929de6dd8b1890c30a7c153893e8e1f1bc42138d128dfb0a7c14646b38af22b3c0c046578cae37dc32b818107311a8e1f98d1287130e242ca4021976e0082342ca1d1442289c4a685c11ad1195e5cd86fc8ae3015c02a86568763166c02985968043008457a438f8b7e2182010c3b100422ab212cc50506be0d8c17b857115e21bc2010c5eb0da6008434282591b490c063ed86a30a6d096632c87210e220c0451f8b9b0c820962180c7110e4219642c5865b0cbe2a045fa825984b2187430f8d910406082c53b42598c821c442f989510b2a0e3c12c8d1306011a161d8870f17061a143598853162e25da5eec6b514792eae22f87550d311ace57383b10bd61acc3478b830d0a25a44bb849f0a8a2f7467c848b015a25841cf85f3187617045d5893e98771a3c5988c3b0d8636c261dcae712d2151467c89610be6127c245839f17ba02b45d5cc3b0d862eaa61dc2cf007e13741358c5507ba021c1c7807508d52fc61d785a2922b06a444ac07303cd212e69780d88d670ec434289710e421aca342c6bb076327944b186850762214c425865f17e227ba425c9e1162e212a1d8c9e50d0a0ec432f884b970627ba1d8c7b10bd62794342868f12c626c44f08b8313de212c4e385f3112a17044a483b1093a356c16786c3007e25fc14f8ab719ea06a405681e704d6232e03980868763151457387b111ea21d424583b1075e1b0c2b3897e912b2e0c4d889ef16621ec44f2896311ea21d4361897f040e168c1d785668f971a543e583648d0b2e1c4f4417382e615d22b3c32b053e2baa1a5c2610d290d2601580270052319a104c91502330d2c08c41418412045c44a4119822a37d4039856702820ff408c42098d0a08241a483fd0c49231e14f87b115ce0ca465b828d1b86122a3bbc6fb0dee0c7432c88c68dcb0a9c55b42978e463692010c0210dca25ca010cbb70dca25b4372895d0d861b944b286e5004230ec5c38c59079614ec4bb896912be2f844b8895b023e127c3bb89611242232c14b4c598e221aca627cb2b165a1112359c6b312e90b0616089fe9877258c372c6e51af92fd6513864114711b9637287231ae52f4e2df877097472cb434446e597461b945dbc7251b492036004800d10191b966ba8bb717a61aec37248cb89ba00fc2fe88cb0ada058c0ac826a8fbf0024006800b0fa11b9629d89b113d22fc44f78325198a1b9442988590ea61b0c3ef4bf18d6a27b638889ec901b002c4064be38cb6279a5e9c6bb0d6a1c844f6441f883e11aa5e4c8c30af12efe32c8d18976f00846be42998bba0a623e0c6f31b29046e007811a80ff147c3e0401780fe005a31fc1650c7d2cbe2e08cd495031a3c5404aeb851a02f405d8d48853317cc14c485f8de6217a0b0c11702c11eb614f87ac823f129c575411b8236047a1d8c3b117c514e615985388f83323457d4017802e1f02027c5d3009d18fe039863e964711f46864b098a0e2cba21bc4d1086d0d2634283489503167c5404425884a3402581c4a71a0d0f2e16b83ca95f7) (ReplayFast.packedGroup 6 0x15bc69982e5002e23fc29e8b0315ce201c2b9887318e51f3e29e8b5e89b3238c3908db288cf136423342e588a21b0469987cf0fbe129c121872305c91f3e006800b00121144406825d11ed17e62a78b3688cf17e4233479f8e2a353a2f2c54f0cbe17923cac4cd15411e4e54e826e8f1f01541018ce688a3332c22845678ace27fa3c6c4d1154509ee13d83708f0b23f400b891a8e97151429e8993002e260a3a2cba710ad1b7632f86d58b7e0e6a32bc30d146518562678c468b03291429f8a0a8acf24ec4e18567132115b645d8a448acf29146c185668ad31e3457745678f1a2bb2283c50715950f2e5ea83cb1999156e4c1832b1369156652281fd0ded150e576832b191a214a177cd1305dd13fe5ba8ccd0df1136e4b489b7130a0cac37e444b816e12ac00f43eb95ce323a1d5c7d515ca2c0a1d3c64b1681099618282b506ca099451f8721161d0e961d183a714bd0d4e3928a4482e714340b9434d96522d645ba416382c60ac219bc3b7070a0f6217ec05b00062dea158c569002e15b2149c17f17290a3651d8a2d14e228d2080c017020109762f981f789a632c20dcc39110f905e615381af0f2a2cf2010c56f0e7a15bc24480210a3e30546bc414583721e3c3c9874500ca150c1d5848a82571ad44b340fb81be126a03fc0fb1b820a344c7834d002e290c51d853b146a2c9c4298ae714821cac50b835908e6147c03f849d056207dc2da849d002e290c51d853b146a2c9c42b8b6510aa0144428881f10a61ec450b865d1226223427189d70b7e117c51685730af204ac17e86970d9622244fe84e10fb2033c0a2835302f2097411e87850eba101c30a4145828a0cdc05e856d0526112c0d485b286a7275c466853b002e27f427080cf0ec210a41d2856d08760f843c342b1893a11cc00b8a43164e215c5b2885500a2214c573865d1226223427182b108be275c0fbc4c509aa07dc4fe407f8a3e005c57d8c2500fe34f46b2813100050ac61f58572851b35ac07d828d0e562c32146c2b10605052e0a5814905190ac65868dc10a760d4c357896f12b60ac459385d30daa2974429896115ce34ec26284d512ca2cac49042b192b611cc29d84e305622e6c2d7885310aa215c55e805116ca136c4b08c23093a135436e86da89b731144b7886509b625a2158c4730a76005c271896f10ca23844ad896917be2c9c429885510ae2af40288b6509b60ac44b086db093a34ea26dc4bb08be2d341f5c6930af204ac17e42b1854a0ac42f4892109aa34ea1a9c0171b110bf6316862f0ffd07de595893881f714ec00b8353020203ec0fb8a351486263c51d8a2d0cae214c5738b31165e255417e85bf13ae20a42ab8559187e27f44f58c6d1272136c01f858119910bf600b853b1486195c4298b310f6228d451689c1089a263c489888d14ee20a42ab89fd040e0ebc2b3897283ef03ec1a9853b002e07dc51f865710a62cc400b86ad0d5e27a417e873c83ef03ec1a981f70b7a174c4e88829187e36320fbc53b1052155c35686af03ee2e6c32b885310aa1ec45988051188a0bf443a89b112fe27944ee832b05562fc41038aea85fb155c61f829483ef005c5188a0113de2a044838c3f13b503ee1a9853b002e138c5258d51111a23344898a351486263c51d844d1382288c516865b0c52195c53b8cd3170a2c7c4288855036a099421983750f02207c0288a870d2610141f587e10f3e1d2c02681f701f60bf45bb4353961a13fc1a980170a3e1cf42bf8d3900fe0e4c69e830d021e06ea27fcd0b09fe353400b807f0afe1cf227fcd61105235342ad85590aae145429d80171a7215fc5e28d3d188e333c69b84ff1146172442f8853157a35743e78a231372273c15584ad0db5228e1c1838d1a261a1c378822b046a0bb46ce88ae9053005c39e48018f02369a3fac64f0d4d1fce567897e897312e449584b5125d0f5633183d48fdf2fc453047d7931a0a944b847d399162d2a3a8c227041d1cfe182835e8e3f099431786948e07043c001448f8056009c24788b084c718bc13186948d47174c2ea89468b9f172451d8a210b9e27522e4c5c91936275a2e4c5c91949151e54581a100b513c62a38c9089470aac52c441788b62eaa00bc0171706105a24cca110b86273224ac6b91371105e00b834d002e0c0a044c08913a2174c51543d189aa314a0cbc8e1032e23721bfcdcd0765044e089896a86f3296c528897285d317dc68f418592462d844904017802e1af40c283911b7e005c0c283911aa1061638180170d7a128c0c242098bbe2c620c2c49907a103560bb82a901a905060b688c282330edc1bf4113930e268449840178d7a082408c86c50e06061400b814105d2044c28f84948227338c27c84fd07ea0424089805b18d209cc3f742e98d7a08246df41418d8a1c0c08c8185002e1af410482e9092904661048703002e1af40ed814106f20d0408c8450878b1f7430f42098d52082435e83c516190826381801703b605041bc834104110f4661984fc878b1b143818185002e147c27e8ce309f20ba41fa810914ce1c045e743418a3e192463842e98a3e228c6718bd7072622044a842e7827a06ea072c6af12c102262de85c313a901ee2e18770802f1af400b87151619005e07286bd092a039438186c50d7a147c38984fd0e2e270436389d7145a28ec2df8a350cb6)) (q (ReplayFast.packedGroup 6 0x5dc32d827d0f9620b441a881f0ea6184c16c8c3c810f0b1435d86ad010e25ca283c65d16b51396363873c894b2eec4eb41418aea05042b9449f8e16184a22eca650f1e112453a43c58e8a305a043c6c1010d0b264b288d70a8a005c4bb42ad816e0ab45958b2d1569021e16286bb12ca021c49084a51b4a0b2434787250e461c444af896912ee05dc64f854512b61b3414b8be112ce141c37b40879b4a0b1435d83c5127e1c8c4b4871112ee1afc16286bb12ca0a5c4b3854f05921a3c5f0896d059e36942b7849f002a20f40568add0e4a021a1e2c2c50d760f14227c6c312b50f1616286bb12ca369416286bb0e2225dc35f81cd05920b1435d896d0b820b1435d829712ce25b414382c90d1e2f842a7874d1b610e162eb85dc86ab1db4275430382ca0ac2164c2c50592369416286ad0d761c844b942c5860602ca12ac62f03e2184a0bcc26702f105b629f8b26816727ac35f80b281eb33f45ac8bb8816727ac5db80b281af0ae406c80d702da0b12059c9eb170e27a4059894913ca03d44f389b106aa25fc597881b16621edc417825513de27a44d8826713ca17042a889e71bbe27b21aac6c313d50b9622782b084ab25244bf8a630dc9066e172817709ca15e2059c6c31b4a1c840cd89631b4a25fc14b89df0e4a26c439182551b4a1c8c05986c11ab502ce6d2819b0e4a26c44b1897f052e277c0598255859e1b04043871106aa02b42a189ee8167369439289e112fe258c4d8829f13d20a5c4ef89e501ea279c43a88f5115a24ac0bb871106aa1a7c59b854306561acc0da80b30e12115c22e82548337066c4e34255860a0c1c3b4419b9b4a0a5c4ef89e501ea1b044ee86bd13de204439085e30b7e27a207acda50e221c844f789e901ea197c35f89e481eb03d432085ea81eb317c12a85b503361c8c31285eb12a21654341838514ea03d403b84490789095639189e10e4227a412a845703361c944d8871113de189443a88f50bd617cc4a88595070a03d44cc83251642214c36086bf0d861ec459889dd13ca25fc3f987ef0b4903d63418c5f1a260ffc5fc844901ea33fa12ac5eb12c61afc12a46838c4629a441f8d1301ea2fe212ac19b0e46278439289b10e4227a438889ef0c4a0a5c4f289df06aa1bdc429885510ae2164598805116ca1d4c2d286990352096c133894904aa24ac60488991332141433bcd1317f1066e39186250cee066c2f545dd95b22d64590419b8bba066c4a886411a2616543788d9101ea303233bc721138e27a438889ef052e27944ef865f0b7e178c36089dc8c4b1afc14b89e513be369431289c70d7a1b044f789dd0e421c8c4f4870d001919d65ac86f68c4b369402c80570bd617cc17e45e38ee22ccc65442e78b1618242f186750b2a0e4c35a8a450c4a147c61282e717f119d633a85950b2e0e4c1c581a1033a016c03680a3090214bc58746758b1618242f146258b2a165c534883f0bf329d4224861e8bc71ad45fa8a448a6319d433b800889b32fb43c3446b80ea136220cc61f0892188a1edc61f0c4a10641ff43c186862faa1cdcad9138902ae5aa8415037630da010c5fd0e46178c4f786c10d86134c39087250dc21afc010803f123e01d4235868308fd008635f89770e4a27143908a3f0d86264c3608a010e46286c49e80210155099618e82ee8157286c0bb8a01016e12ac14f88d511262834467844b16be1fc4573850d0f6e1d4c4038c57065209945e4408789ba00fc2fe80ab04d60044043807507820f6a1aac7230e22278429f89ee81eb1b0462f85310dde1c444448505119e03d46ad869f07361aec4d889e113be0d54495439b9ab624844b4896712be0d560bb839b0ae903d662f85310e22233c39088890a0a03d44b1897112d2259c4af896512ee127c1aa8ce91952256c3668be086ab214c42b8ae716ca123459c8575015a24644b040f58d7e1b0c62f85310e221c8444485050d7603d20aec2f305da05741aa446b88d6332207ac2cf119e26c44ef89e912fe27744f789e5053e228c2fc85430bfa00fc26e81a9015a03d446581e69157197c65448a3938e277c4f089dd0e1a321c5ae8ad685cb117c172488998be1c942984873899e1f7c2408aa310bb028c036482986220bb2406cce314fa01b22acc559145d200610582f28fff0e4417447e1959a27f449c84af13ad1f7e6708d2a82af055c2c444b9927a197449a44b7897212da19fc33f05d91a0634080088fb30cfc0044071948627f400a8a0880df197451d406d80da01c403780088cf7290c49c8a09131e26a44fe854f1702224233cc67b0cf20022266c4cd17cd1f562688c428f7f219c549888e8f73153c57488668f2334243c842498dee092437d4789895215d22bdc5f7158915465f189e889b301dc1aa4423884611fa25ec47f0902108c34344518a3e317a1cdc80510061e0c54d87be85cb05dc25e857a84fb196c4ab42438c82303a118c23104f9054e323885c80d7299c378400988a2238c00482430e4636ca019c1af17b10076081816b0646154405a880102a50056447854f174100362a7883c8017147c1a08788801300543ef800b0012003447187b911c615bc26c800b001a0024019801d0be60f6c2698d46802b1b04699800b0012003426c80150d7e01ac2df82e51a6a197c1cd42e58016002400684d9002a1afc035845f0d82) (ReplayFast.packedGroup 6 0x147c57d8c25192a299c066831b00a608bc4a881eb007e30da383c0170e4a1cbc4d589a70d62097436087310739159615985648dcb15fc62146838a3e325c57d8d3909a2304a33ec51f1b1e1cf2333c7231355191623980868c87199c19686f88bcf25cc4c78543138116062628cb08afb310c29480a51546000c3ef8273014114460db85108873129c21c411385ae044a29ac6f30a6912ae25586828ab3005c5aa452b89762b8206ac4ab01a90f562db83d4821719f430e406d821601b2088c11100d90286050806c822f045c0364095812a01b2046c08d00d912be38a8a1685f72d6458942e78c822c340fec007010d04d62c08558800f1b040fe81f70c8a31a43208639026a001c26b80a50d7a34a439d8c790d6a29141738a2e826b07f40fb85f50146191463486410c720bec398852b099e136424084bd0d861c6c09e88010e1612bc09a42fb8d8607f40fb80a30c8218e4372849d0e0e15f417d8c590bce259c303c6b51415179e29e85e715ce201c321860713b1190e29e845f190e15e428586428e0f1b9424e81fd03ee028c31c871d0e0e28545018a11139a27cc0068a1a8e0f18e432080a303fa07dc38e870b0dca12743838a07141a28144e586dd13e11c1e35a897112ee25b44b0800d12c91b960fe81f70146190431c86e518f21c7435a870a895f345c383853510a62b9c2f38b0b095e1ad44b0470b947a29145178a0b13b224ec4ff84af001907de2fa81f68e0f153c095434f8dee33141a746e58c72190435e873a83fb1b0c0fe4675800e24da0fec08704ba18e436a87310d7a028c3208627129e1b9451e8a45145e282c0fe89d90cea2862372c94f1a821ad44b8896717c225844b486758a7e19d458946d58c821af431c86d50d661ad434f46d584be1eb436a8bd11376257c4a2897b054200ca36ac3dd10c21ad42cf896c8d673214522469f81c2256a321ca19138605dc49d4607939a272c494897d135e142c25587ce8c03029426b80ee8bcf26246e4848d15ae02dc49444d98a5621ca21bc54f13020cac4d943ed8cbe2cf2051c641161a1afc32086390afa028c043430f9842221a173c65f061e2862051c6451a12005c320863905ce1cd460a86c10146291450c8a2f03fa0c3e4ff86d513b1028e6f486450146342460a801705ce189c1ce830f1a810e764d68997133e1b744cd430f8cbe3054187885500a21ad46938cd112c10c3e37b83f70d821b0c06f42e78c82003c5864161873a1362086c10d00d902a60ce8dac801f19141ce80a9001e21cc62f40a98152191432186870c2a317a054c645073a31a427e853b0aae1b0c35f8297086e1854322839d0146005c32086390152305426786570d7e1cc409a83cb0fc636e41e588530d6a1ec4443413585ce25da051c64518d2043c09f8c5f1a1204d421b861510e6028c65a8800827f19045864135826a31a408786451a121404637861b05ea0bcc6a581650f32125c158413598d2043c09a8801002e190431c86450766317c321830f0e6d04d6634810f154e1914320880d026a01b401b813f02c104d640683fb0a0604d408b805b07da01b226ec4d5196102ae244856f0a7a1b946bf4007810e1afc4b8869f0c02281c0558007190102ae4b886070c02281c2f380170e76135c3008a070a42005c34f84dd0d7e024c28f8a67015518064b8860112e21b0c4c68607137e13744ea86bf14561acc58186c113f51ace573885319d21acc51f4495892a28fa303c60712e11486052852109011a7e3838a3d0e4a135c3838a3d15f6281c4b886c3131a1c2c4a982a10d7e1c8c3888a15147e14fc34f470d85ee01aa385c97109ae11fc43e8c810bea2c6469685948dcb005c50346b38e222f7226ec70709b917ee12e808689bb25c451e84dd0bf61ae451085f307222bca34fca3f1456263467d8535166a29e2342c0a5090d181e3928bdc8c0328542f3c72317b9146e26b80930a3e3094052806a892b1c442be42fb9a4e2862135c1750af103864af832b12ed037e4c2874b1301029e0498d84802300442818da1014d004600880751559024e0498086819b04f430040938126033459186df1849024e04980cd8dbe2bea049c51f0e4a024c4af8d3d021e1a7c24a40938a3e024c4b780cd09ae11fc61280a50d3e1ae450f40cd8e46024c509801714721c9439080cd13c6127426384d313f22ea42a2857910062a6c361860681271c8404989711902147c06f84d708fe3094052869e81bf1b7c066c51f0a35024e36f85e70e46147c3928721002e11fc6128d3d021e045c08a8bfd03061a7c35f80cd01261b0c06f86c104d630dc27c853b0b5e214c59886b91b0d037e35c86848127309428f847f1a7a2ff406f80e10e460454392810f03061b0c3608092819b1c844b582fb127e1b040668b1a8bcf147c00b89770dbe11fc69e810f0d3e179a066c26b0d86033234fc39300063452341c57916ba2caa107c2f3049e083a312c65f14e5167e2cf895f127e25dc5f08565865600ca15cc2b9124e159449042b98c4a0ae415a89448c4b257c15f893e8bd714fc0c045dd87ce343a2e6c3a9106515463a48964855b24fc4b2895b12ba0ab44904099813201b2089c1130d7225944af84451241113e4bb892112be259c4ae896512b6153c62742fb8d561ae44b985cd0656113a16cc32106460bec69842c584ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe40e48d1280fb23843cb88f100ba017c0248061008e012c26389030c8e245c390890f00fa129c44388f880fb1e5c478805d00be012403080470096131c4818647122e1c8448785c1113223e41d5807c9133017402f804900c2011c02584c71206191c48b8721121e221e39288ed0d9e23942b287ee8f2f191c48b87ef032e17ec48244d98a7e16ba0cbc05d00be012403080470096131c4818647122e1c84487865f0b8231144178797039a162c47084d9032d1fce39189008fdf1c4448d474b8d6a245a323c6b511c1171631c856d8ce6187a263c6bf098d1366159872511d9131e180891286a71abc48943018d5e2382150c241033107de05186471589008608785c4801716542cb8393033a068426c805a800f1e8c35f808715ea1d2c51f800b14360a8451886c11402008451385f5000e07dc2cb859513b606740d0838107160e4c2df805b16ce21743ed84811012221c5a4856c80431b04518808715ea1d2c51f800b054207342c585b71b32008439289db0602221c57d8c3709f2140464a888b021e2a243f98116860328041d48a3f1436117c25389c511aa246c50688cf06a62c0c405816f02ee1fb433186610601002e35f808709ae25dc361800a86a7286c50688cf16062d743f7400b946224f44c9849d143611cc26384d315f2276c44c88030f8a0d4c4e281770d6a21ac52289ad0e421d2c3f7853b0016233a2b6ca1b141a15b464343538d6a0d4a44cc3a915ca2dca44bc8cd111a297a444c2a316862242443c017110e22245224893822e0bca444c0171a81221e28f808690eb176c080487382e602c428848618daa0ec241ec787056213e2323c5df020107261fa86470a46072241acca907ee20ce4b286cf12b5205605084829023004c3d6480d8a3e1bc239dc73b002e0a841ce87250d861f3e6e58ac08ed308cc09e805a8e770ec400b86df0e76147c61280cd0de11b560ce81a100b604341d945f9821a217469e8c96886f1bdc21b86f88ab724dc4df898d088a27ea21bc4370ab5098e2e0885310aa2cc40288d3f04c61da21cdc9510c8220fc2ca85f90c450a8615085fb1af10a8657a87a30d86264c4bb895905421b0450d89db1402129c51f874b0bae117c3e786bf146206bc1d486b9144e1b541cd859b07620e044678c1c873725644e282670bae065441f81d30c3e1e5c32c882f07352006240847f014a1fce5338a8c8fdf286c5708a3e8f9f1c946da47cb879a1a323d9c6b515811eb630f862308920ffa358c6b10d310d0e1768345068600223a5c74b0f471c8c6da474b8c8a36d450d89ef147e125404986bf14621d2c4ac80210d82276c50088cf0f3b16fc3ce474b9462024c50d8a3f092a17043608a01119e1d2c4ed879d8752129c405474b9aee09745134749816a02c452f474589a634ea24ac6bf092919d635a893e892b125433a874b0e921c443a244958cea12523b6c0ad01f202623a6cadb163919d635f8b9a827719d45038a1513f625c44c68ba3089503be26b813b014203ba3a5ca8114611d2635a8a968e8b28bc51e865b146d1cde4c28a1b162e0fda2e2c5c5049e13f428084470011171608a8a7e8b4f1abc4af44bf902a22aa258c6cf14a1119e256883c80cf0164329806685cf12c44ba893f052225cc233896d0b8a256c0438d51097e25dc1738b3d102e210438a82bd1b250b9e4ba865905ce1c4c54b42e785ce1c4c30f883f17ee25441c88604897f169c4b384b112ea119c14889731242256c4af8861127e1d1425f873717c1169e258897508ce0a444b9895b12be218449f8017020225dc3a28be1176a196431d8d5119fe2542258c291148d119e1488b0d08ce0a444b9892112b61b2c4b284b1016e169c4bb869f0f7d169e2d3871512d1169e4b280b7096224fc00f87651086169a39bc72712d112fe4af893f097e1ab4674896310a62af46c986ab12d616ee2ea85d10c9625c22d3c71312e217546c94467852225cc490895b12be218449f8967002e25dc39b84b10ad225a423387b7108a1aac356843112d6258c61f896088cf256c490801712ee24444af42918d7e021c49f895b12da06bc020892112be21843a5896b0b761d2435e86c112ee1a7c4b280b70ad20a444b487b3102e169c2d2839f08ce2f823a4c95b127e25b43a489208e9725b4490825d0e9325843a486c112c91d1649086f30d3e256c019896d0df2214c3d88a7b0e6f1b2c4b2459f8de6167a38cc7231b09167e4af896d12b621842cf455192b625844908551127d1c2e59486b196b232a233cc79d0f4519c61978b8a80a7014c51940698cf201a42d9440f8ae615d4206840e8ccf19c454a45538aa60cbc37d439d8d7e0e720c6c18d034515562aa8ab2873b021c361839c87d7107c562439d93460e744a1897907d6269c4ae8667135a159435889948acb197c2b2466792ba1c4438543eb92ba1c84385439d8d862c144d1825d132e1b044cd839d0e321cbc39689ad0796047c4cf439d960a1b044cd825d132e268c3618979134e0e744cf871b0e62199c4d689250cbe13fc1f58852873b2c1412e86bd0912269c1ce89a28e0f2d7458146b18e4a225a1cec56f0739199e383899d1346199c37480870e5a26ac4d3871b135a1ac432f825d0d82265c4cd871d8b7e178a383c9a3052e1c1c11788968e171ad44d5422f89ae148416780930a36) (q (ReplayFast.packedGroup 6 0x1d52115c047004a1d6a0efc0470729076e0238025067106de012804714d9008e012804700450696023830a820f0094023810683170094023877e82c7011c0128c5a82bf011c4864159808e0094199412f804a1d82089c025118503be0238025174900060128000819700943a040c5804a011c52b40c1804a011c29b40a7808e00943b34065804a011c0324097808e1d8a026c04700990256023875e8127011c3ae4053808e1d0a024c047121500ce012804715f900860238a60801f011c52a40058d7e0a5c35e86c3000a057c30a8a33099e003c69e8b23022a008425e8237046a08ac17680a715461cc404a8d430325008635f8297000a28cc0af800f1a7a133c30a8053004204c455187df04e60252007c00f00431c64002400f800a1cb435f815f14920a5c51986150e461af400386c3001e195c1c9800b076220fc3b4861f0d1a0f3456086b50e62167a002c0970d821afc14b800509a6024c024825d02f61af400386c3018200cc3908021073a0f2c11787c110a61ec408940338d7e00ca060c0970d821afc14b800509a6024c024825d0d7a001c36180c1018a00841e587c10b3e0e7436186bf10a61ec458386b915e1008635f8297004206da062cb630d6a2892060c6bf052e001412e87211b09025e35f8297000a1c9400840938a3a2afa024c6bf012600ce14b8005002309746c240058d821afc35e81df000a024c02480110c9e31d436086bd0d7e301a008c0050126077c36086bd00220a642ca4011806601240ef83b103420114119819f044e001404986c10d7e0a5c35e80070d860e2c23b847d012e0bcc04c80c50dc2030445380110195030636086c301821cbc48f40c58f662c6a04bc0330d821afc14b847d08ee077c1c5804907620684022819f000a024c35e86c3012e351408b80c501de0b3407940c58e761cbc2b386b5052100ce02481df0762067c00286bf052e00cc69e838b012a0692024c00503be1afc14b8d09009200cc69e83930d0e0692024c0050d7e0a5c68480491a7a1b7c25e40498d7e0a5c68486df08fd00ce3718594800b1b0435f829703be028c0198d09000a20f41fa80c50762062c022805b0d7a001c361883f0346187c0ed839d00920ecc1bf8881012e04bc29886010f9d01260038659008a222c158816302b21c8430080490aa225b20edc1db021e0c0c6fa403383be1b0435f829701460ec40bd86bd0d860684113819f0466187c537880d0cb2224c003839d066200cc39787b30fc500ce16086750d6a00cc153895e83bf361435f82970e42024c28f86df15f630dc2ac85010c9212f2010c31508a200820bdc6c302f626444ad8721131a1b044c08c1b0d7a001c04386b9130e0974391897d130a037c6a941b78682016a0d2c6df0901062e43081a1033a058c27b805b10ba02620bdc6c307b900ce00383cb0cea0f740198de882bf145414b408399c231aa040c15f05c901f60bd80c701e101d603b81a504f501862ae855f001100ae447828910cd009e2e98b12804b009403a88cc804b009435f88c0804b226c01286af1199009601286c11161009601388d5004a1c4403e4025919a020c01285bd1192009c38988d4805316740d08b48804f009403088b50052009c015854f09261fb440b8ac3118a020446685bd0b8616e446488a9117a18e45a080868103018445a80270056153c24987ed102e0204464872100fb234435a889a804b018445a8029004e00ac01288cd00fa1fac249407d8a9e14f4003871b1171009603088b5004e00ac35688ad069212b425488a9117206dc40c87650926153c46a879f093a0094658406180fa233403088b909520d2403e88cd00c222e4254801711aa00ac013854509221aac45e80290fda205c56188c50b8622a40fb808681071aa4468406180fa233404188d10316018445484ad0691018603e88cd0d5a22b461f8060831716f439388c8810701f435488cc80fb005c46a807d0e5a232401486c30e62226c44f88a5053e189203ec01711aa22e403e87ed15ce205c429808111921b0c44f872f15de2292040c0290056197c2d5407d802e235445c8545004e00ac2494025804a01f444d402580ea23342da8029005617b42f988c9010222e40ef8024810301d446685f3115217b446485b50052009c015871b0f46197c2d488190eca02044568657116a153c24940259152129c012408189121284247407d8d7222f203ac6af1135018635588bc80bf0b244b4405d8b6a1654525404b80e601d41a1815c80930e7402488530f621ad4187404987ee037c37b404791c21d2c180891300fa2374043804711fa1c94049851f0092236428d84d7045e344c3768c251002062c050404986a623e41808913008e1c8c480872511da1e142b486c311c9011e043830112261c84487805d00be012403080470096131c4818083123602042db85bf120a0974478408386021c44489408186a623e402e805f00920184023804b098e240c04080830bc90d4e18086c11225072608784fc837313140dc419789a215f203ec8e106a6191c48b87ef0c8e245c390890f098e01f414b88fd00ba017c0248061008e012c48185c10cbe31144158a9b0dee14fc3f9407d8c8e245c3f9879711e2191c48b8721121e017402f804900c2011c02584c7120601f447e87850e4a024c28f865f032e23b41c2890511d2) (ReplayFast.packedGroup 6 0x174c432882f07c20a3c14486590c1618744b742ab8d5e2194051853d1aa2189c00186410c9604f44b7897107ce09241478960807b028c0b4850d080e1414403853d1aa21abc0438bf90de2189c001864b10ca25bc4b883e7051e258412480a5124205dc01e8578851f20bc40385d30a560d24588403d97f2214c3e487bb0a7a1abc04380030c9621944b7897108be32644b08977049204c40528921058600f44ad8ad512ba0d5c1a982d90eca0d8c421834a84931b9c0434169900e028c29e8d510d5e0f842ba857302ee10142158169124108de1c98653084d05a6403853d0ae6114c2ba81750fee13b407c89410d5e05a411b86ed010e2d241ac8853100e09244bb8def1a260e4c3874249810e2d241ac871312e22ce44b0839109aa1c3c243813d063508de17b8865042608dc189822901262574062832101de188c4b741698d5e201c2ba816910ca15cc22981751282214c043828f0426195404980c5049225dc3898971167225841c88c3109aa26f44b68a5d0cc62054405839f153d0a3e5a4828f0006016c1c98426851f02940a141419072210c54d8b65049205cc0a041d1969a12ec56440d990aa0144013403d82ee0aac05b844b09561fc43b2845f0ede1edc42180d902c60a3c682875703a200f21abc7f70f9205dc5ff836106ca0c8c117435399120b0c0bb822f06c60b641b2434b8d2208bc36d832302060d7416f434982de08ba05cc05302b20b8c0f981f5014e02e4065430f85ba139c01942af82ee0b0c43b8b4681471abc1f082af01460c3c6a880870a3e140407c84f90a761e1c1a48393084e325c57d8d3908822ff426482b08693005c4bb80870a3e203417b8d8f1a26257c6f7895d064a2f0a187c6af12cd028e15786af0146259a167c5930909028e35786a90da60f8404380170a3e13e42808d5100061954051864b026212f403f84850afe0e4436686cf16350abe3698b0c853f197c21786f710a62144598881f0b4610cc44e406f892a01ba14bc6cd173509762fb80290dcd096651a896f054a262a037c06f14690836331834a83fb1bb4043817b10ea1bb40efcd13072616520e4c9a9010e072468986ed072605ec43a85948393021c28f86e902be2fe4001864b00fe07220bdc017010e2c340af851f1aca0c5468983130fbe0e4c2bf84d10d41057e043880d161904d650b89fd1bc214f400b8a0882530b84171812902b104ae4fe888d12720214181807081c30abc4aa820d131d00465558284801724e436589fd016e1a243da87650896223c50b8aff0fc1001604380e1000a1afc517800b1432057c35e8007026a1b0c359811f00222762002c00b1a4e04d4626815f0d7a03840bd80070d7e2bbc4298ae7010e001435a896d160600444b04005800a04aa0afc6c101c2316209ac0e10d8204d462c413b8cbe2b445dd41358016038409d815f0d7a001435f813513b217ec6c24135943228bc5818ae710a61cbc09a413b8d6a04ea0afc13b000a0384303413b8e5e002c35e80e112ea1afc4b68969000e2d8c4b886dd12c2097465f40e1810e1b0c39087250d7a1b04002800b119e001c35f853510a62b9c0bd81df02760cac6fb80e1136e33e412c413b8e4a077c36187210d7a1b04002800b119e001c35f853510a61ec40bd813b03fa21fc5088969136e136c63f86b9065202ec0d981b5141e057c12e8b71139907f639281df0d861c8435e86c1000a002c46780070d7e14d44298ae703fa26d44dd895f1606096635c834883fb1b0c360800500161c8409d872503be1af446780070d7e14d442c875310ae2d9442a805110a61ec40bd891103fa2214502896d12661ae4194829f09ae28741a0825d13a2129c64387e708b21414117848104b20d7c052870d092907f635e800702f61c940ef86c30e421b04002800b119e1afc29a88530f62244409d8ae719f207f414b84d3061e167c4b3892112d60b3c01f85fd097e245448f430f89a61b0c3608005001604ec0bd86bd000e1afc35c821f061e27d40d482cf007e17f444a891e852f273c35c87e283fb1b0c360800500161c8409d86bd000e197c46787250d7e14d44298ae703be33e40bd87b1122221643a9885710aa097449489cb0fc621c426b821f06521bf414f8565036606d405d8341128e057c2fa8af3070207f414b80a706ee0f8c029822f0e7d07f600289cb0d7a1b0400588cf0d7e10a422b843b14ea0f9c4e981fd19d5077e36187210d7a1b04002800b119e001c35f853510aa0144428878110a62cc43d8817b10f227cc4fb8adf136627ec4b2865f04ba0cac10f85651392252c2df8b710bea199c58983a303be189c1ce85950b2e0e4c0d08d1316921bc21a4c9b904ba26ba1a1ccf912c10d061838c608017002c04343398196014a199c7b114f10c3e50e89b9129a15944b5400b8e5a002c38c425f99c2108c02d400b8e46097439880050d7a001c36086c30d7e097c2fa800b03fa12541ab843684bf1afc39886bd000e1b0c2cf86b504bd011e02388968617011c4394263808e2a0a012c025008e098a181c025008e1d22180c025008e103a172c047004a177216cc02505b1035e02380d6828300940a042cd804a011c1d24145804a011c0a242c1804a1f4a14cc025008e105a14bc04715d50a4602388c6851300940238baa84f7011c2884235808e1d1a117c025008e))) (q (ReplayFast.packedGroup 6 0x10ac3b787b702c6212a094c52d0ca20e340e340d9942e14ec29f8b251411013e02780d1800a291a051c807100a2b9c3c1848d0eda13b202bcce9166a2ada027c021007b001452040218da60084586403387260e2c02d808d02420ce2010c6af010e354401080330f2a25a2019c0210d5e021c4b48529009e1bc43578d51010e00844b48529009e2fe44b7871512ee00cc490896110ca00f4001864b024225c45ef85d300ae1cac2d3405781460b0c36d88411072014454d871f0c86154c172404f8d5e00cc4b0803d0dda1abc043802112d21c544bb89210a52354405183e10e561c9c4af89710586174c36d883b10721e0454d80571a2625740278dee80af021c1c984270b0a021c02c80570fbd013e274804e80671abc0108969010e13442948d51032e11fc2c686f1010e1abc01089690a523544268847f032e16341c987d5014a016c01e80a307c2344c11486231be61abc04381970e2a00cc4bb85b5106a214c5988abd0db61cac6c984b10bc21c9c14a404f85ee2a945a882de807b00846a886af010e127436c896112d212b4260852912ca2484551847f0902065c0508393014a1c542c6859100b625dc37886cf0d961c9c395822912b61a7c5f0841b032500866a886af07c215bc01084a909762584043849d0d5e0e445f38483169226f415e8965009e0282010cd5101461abc1f080870042259401e8391098a30ac69d8483169225b44de804f01a225c42f78cb081a31abc04380a112422d24109850510ca1a3c2de80d10b4e1c5c4bb853f02821b6c367818481a315bc369835909c9013e1da8a9e807b1abc01080a312ca00f429f80d0807b1abc1f080a3004225840278965007a25bc30e865901b225c43898729096219cc4bb896d0dee170c61a40d98d5e258443286ab0d5202e437b80d18d8e25da05cc45f0ba6215442b805116ca1a4c10e8b4d08b218d4286804d104d00f635780a300422584027896510ca15bc369860907ce0f9405c897701a21ca44b8803d164e18bc306885110ae1e045b28b4d0a5614142738d6502522572068c6af12ee258425880d10d9625b2068c5c3186a060205cc6af014600844b0804f12ca1c5c389895f12e212c42e983e507ce1b6c0e88abd0a1a0d22027c6af0042028c6a8896510ca1b4c31380030c82192c090896f12e20f9c1f285d3009e00f438b895f051e2af405c86da809f2194369853f0a8225dc38b895f045e013c05cc6cf06f100f64b8896f12ee2f7c06c8b26806725dc5ef85db1769009e066859a80430f840438d51014614f401e8ae709160dd4219848d157a2cc43578865004e0aac4bb803312e202e41ac814d004230c40b48961080e14342e986db01a2196430e8bde81a3117c2e986f710aa215c0288b65043a14ac0a480d104c500863578865015a25b452e8be10db6169414e81a90042256c65e829a829b1abc01989711aa2028c29e803d15ce2af401382ab12ee21941f0808709160e7c54f83750866123459885051692084c0b4896d14ba33e4455896110a2215c1c8878316ca26f427685750ae602340a68123080a09ea0b4c53d010e30c44b08c8710062a6c59386f712de196430e40338e521abc6a880a30a7a00f45738abd004e0aac1f0808709160e7c54f80330de22d240b4896d19f225842f78029127e16ec6c941698d5e021c5e381690342174449f40338d5e028c29e8d5107c2021c37780330726109c3268465068625b2019c2f70d5e257c4bb88650146138c689895d1be20c9442887810f060b7c16e84e703da00cc3d6896e86a71e043c1803305b90aae357871701722d5a115c5ef0b3902e63578087017230c40b4810b8ba6258205cc6af12be1a3c245839f010e25b452e8cf91b2634141158960804f3544051853d007a2b9c245848d06ea10cc3d886af0006194c320864b0242009c17b8aa5062a257c4ae80b90d8a042a05cc6af12ba257c4b8896f10ca028c4bb8bdf1be20c9442887810f06207c05c82dc804f1abc6a8864b12e219044b78087000614bc09086550ca6189c43280a30a7a00f4573848b073e0dd4219848d157a2cc42b786d3055625dc5ef8c9910a221543c08783103e0144309802703da25841c880b912ba0bb439e82f306761a1c4ad8487016e135449040b987ca095401984e701710aae357808709121c5c4af86c514ba0a546c98d0504570e442fb83d1124105a636986db0d9a0de2085c86512da08ac364895a807b028c29e8d510d5e214c01e85a702161904325896f12e22c9c0b4410b87c23544051853d10a6021c01e85a7100e1eec357810b05ee0c44552895d072614b4213871708a625dc64e86f709ce196417081ed0c1e18844b7410b9aa2028c4298087007a169c40386af0e5225c40858961186225b445581698e2e25da085c53d0d5e25c464385050e2e2fe44bb8bdf0ded00f601e80a302d21434203850506b2214c29e8d510d5e0f8404382ab02161c4c6f889771a261bdc32686590c3a20da085c1690a0a101c051850d007a0aac29e8d510d5e0f840438971021625846188a5d06962a5c3578087186225b41c882f70a0a0d64403880b073e0d4c37385f70b3a0f4406689210e1e05dc5c6435386b220bc3e4893f11a6336a1a5c3910af6090a085c853014614f435783e1069210d433283e7120e25dc4b7810b12d90d26403852b02de) (q (ReplayFast.packedGroup 6 0x1bc46b2850d09ce0bdc4d481591b6d02be0108a17146a28ec446800107c2021c03780d91a4a1bdc42888550f0601442768335028e02ba055c0210d7e002c6df85df0bc2176c51d89d7010e2c342948a1708be2d241098505012228d44aa888d00020f84366898f01c202ac38b8a4300de036469286f710a6214442a87b10f0601440a584ed066a02be09182e481571b1439e409180421afc0058dbf161a0f8432085ad0c3901e65528d13138226a4192887b15c501b6375888314cd00ce05589fa80170014586803300420014366898f0d8a290c36583e1010e05244b9800b00da1ca43958a3b142e036403c84dd13ae117c048859501471bc41c98aa48123000401080870c4e000c32086ed014a05fc51a81430a0e02bc4d44079942e28ec4fe8a431272021405b8b2b11122b9c4d488531aca33f4600406d8016008400286cd0d9627f4362806d00f224e2036c021000a270400583e1006605244b986cd131e1b2c4fe86c51486021c26e819714a6285c06c8aef0bce214c05687b115ce087c24581a9073e2a7c2d980a10132196424280f907261fe40dd806d1351002e010800507c200cc0a489730d9a263c36589fd0d8a290c04385050a3e14bc5a485291412000c58c8a1701b230c42cb838b08ee11f44eb8a530342028c59c804514761ca422682d118ee002a03cc021131e290c1f089c1089a24443d8885315da219c29d84f9141100ce01080051b7e013c010800500662554366898f0d9627f43628a4307c2021c03c862700061904325852f146a28ec0378091127202dc07a83911962121424e81310a0201c207ac02113fa263c49c80b71476290c00089d70fc203d450b872b13820d340e480708123001426e819713ae03d450b407987c2013c019800500421b2c4fe86c514861b340438c310b2a09cc02283931692016c3788d13154a04f409981390f3211341688501093a282433d835b0f7d013e0028b0c806700140108b0d000a36fc0df80050d9627f43628a430d9a021c0ce8951181616642cb8193146a28ec03783910c4e07b4309882110aa33f450b872b032e01e46e940018042021c0278149000a03dc31386410c9628d451d8001012228b401983910b26275c2eb8955037e05a44d486c50d9a064c521898f03da01bc24f8bc082d300840028149009e03dc3258a3b0006021c2978001012228b4019839113ae175c4aa81bf0b26064c0f68641146a189c1f086c50d96318c52189fd141201bc24f8ca88067052402780f70006021c29780010dda16d42cc818f00662fec17940338042052402780f70c82192c0028003010e14bc2da85990066290c0378a3b000206744aa85d713ae30ac4fe8187146a1954313897307c226a43c88a0907d20f9c1f28ca902222144395881f0c2607cc09584d5110500ce01080050002052402780f70c9628ec0198091810e16fc2e089d70ffe2552000c04f01ee1bb40a48003010e14bc01080050c82195400089a9015e083a000c021000a013c04880f70292192c51d8641146a000432d80338d8a28b2000c021000a013c04887171382293c010800512e6013c048871713820be40a480f70c8228d431380010c2632ec16e4001804200140a4804f01ee190451a8091002e28241f287171382021c001803312e622340f881f5000206dc5574091810e00840278005029203dc00186410066192c51d8a350a5e25cc44683e1148601bc04889c102d226a417c83250ff22c8407c88510a021e0440f8a0905ba09541f281f5036d05a601080050292013c07b864b1476021c39e879513ae16fc51689730b6a065c52180030a5e0f8463186cd1412263c0b1c44d001502460108149009e03dc320864b00de021c3768005147628d4001852f0c4e0f843958a1701b22c9c429885110ae207c5b2861303da02444d482f3015f021c0988c9300d9024601080050292013c07b8641146a189c3098087000600cc3258a3b0a5e0f8416b82550002101c1f28405141215cc24e8c94806728d4297837307d217e450440018292013c07b800302420084002888d012a190451a81f503e60b5c043852f0caa0f8401980010f221214504809b014a0b940db8091015e24e2088c9c1147628d44468a4300de2c843fc8851036e207c12a40f78042001407b89a9010e013c0b48529142e147c5048b4912e605242da83e1158a165c4eb8a69034228d44aa85d714761ca438989c114860be40b140f7810e16d40a4804f02d22d241398021000a147c50486ef0a5214bc4b98ac50b2e16544eb81a1044e0e2c23b847d12aa011417982ed0b8e175c088831d0e0a28b451d8a430d9a1ca44c782d1030603dc00541698292013c2da808702d2077c37841698292013c2da83e102d229a44a84169810e013c0108005146a1bc417b89a912e622340a485b5158a165c2ca89d7072606ec55287690466048409989c11a7a28240b48a170e2a237c3938a4313fa28ec03783250a9e32643fc885109ce0d4a0b4c3e507ce0fa401080051382052404389a912e62234027816314861c4c51d85bf0bae28b44aa819d0d9a263c52d831f00660b743c087c706be2f34117403383e207d40194163804200144d4888d064a2c7429f88510f021e0c1878db6829b1bac0144149804200146df4141804227f449c80b713820aa450b8135010a05dc22584ab0fe2) (ReplayFast.packedGroup 6 0x2c3403f8a09001628b400080870e2a1c5c3898a3b015628d4146808d0d8e27f447989d70d922f9c4c784d5035e0502046cb0d010e00846df86eb0dde002c51680250e2628ec00080ab146a196c36389fd11e6275c1c880af0b36255441f8b3d068e263a038c025004225cc586807f141226a438a8717138201c42828021012213b4363813480e300840128b0d0e2628ec38b89c10e2a26a44b98dbf00fe28240058a2d010e01c40558a35012213b409a808d1856275a055c0211b7e2c3432080b4811b008406c4071804225cc4d48025161a1c5c4e082f90e2628ec38a8a171b7e01fc504800b145a223400083e1010e143404686f117f2189c0018a350cb62d3c1cf8a9f00e200844e08dbf0002021c1c8824910ba0294174893905720b144aa408d804201fc5048025161a1c5450b850d080e1c4c51d8717135225cc6df800b145a223400083e1010e1bb405a8a3507d2196c5a780ab073e0c6c54f82130466014c07489d7072216744de85f7011a255461c80ca81d300840058a2d004a2c343898a3b0dda02d451a80d991e623ba05ac025004236fc586800b145a00041f08087069618744eb86590ee223aa055c13d00422704000808707ce196c5a780ab0492275a055c13d00aa1434203888d075227f43cc849d099224e405582b51012203c0288753179a0a22038c9d7162620b43c0807103ea0b82048c7fb0ee600845278da680f30f941f48001020606dc07f82e50cd606c2038c65b07ca0fa43c0881f04aa184c0db81f305be0c8c17240258042290c4b98dbf161a01fc504800b145a00041f0808700e2255401289d70122051c2f189fd016a03a440b88550dee03642948727098628ec23f839300f103a60108955001628b40008b3d197102d60438021001628b401289d71486000403f8a0907c201c44aa8091028e178c4fe8973161a1bc42828529142e050c39489c11882015c65c4091804225cc6df8b0d00fe28240058a2d0002189c320864b146a28ec5cd80f70bc6285c4fe872b138214e465c4025804201c44aa8a431b7e2c3403f8a09001628b4446800107c2021c1c88243146a0fa41f383e50cd202d407486f11856189c001864b13fa048451d854f115602440128d1d1382018c0d5872b0256135434240e98cd20f941f383e90042223400083e1010e14145a48529042626f450b853f0bd63474429885103562cc43c185a309da0e7c54f808d0092032c07e8052816b00846df8b0d010e0e9c010800b161a36fc4b98a43145a0f8403880870722090c51a866912aa28ec03c852d046e118423183eb07a62f9a038c021148625cc6df8b0d00fe28240058a2d111a00041f0808701ea04440a380e9072217dc01480af04ba0d2c23f879501b216744fe8a35093a135450b86f70ed20fa41f383e500e224e4429885510ae08dc09480b5166201445b28453147608741854111911a189c00186410c96048418a8319146a2e6c51d89a913820f9c1f287f9020608bc2748b8481d300844eb80f5148625cc6df8b0d00fe28240058a2d111a00041f08087028e178c4fe80e90e561c9c46f84c3138228ec09e87df04260c4c4d4832516421fe4081810501fe2dc4429885508660dd4598805104f61024202869281d303d458686ef07c200840058a2d1b7e290c0a3800100fe282450b853f0dee214c59885a510aa01444eb80f5039a223407485f114761cf40a1845f071e0d64203850d043a08fc11a40e9800200840058a2d00fe282429f86f710a62cc42d281a9010e36fc586811113822a941b6836f072607a423f848501d2010a0a3c6590cd2187451a4111804201fc504853f13ae25cc6df8b0d001628b400083e1010e178c37b89fd10ae2d940888147072608dc23f8453093a13242bc81771271051e0438d1300b626a409e874d0f32132449c411180b201540dd40f5804236fc586807f1412002c516808701ea275c08885050a5e2d2429481a1028617c45454143800200845218a170a7e213451d873d0cbe117c09d83590dee3494429885110aa2cc43c180510b4a13b41c78147024608fc0974111804203d44eb8a4312e636fc586807f1412002c5168001010e1bc45fc86270006192c51a8b9b14760fa41f285e313fa03dc50b872b11be130c0528bfd154621f4021885d0b1a061c08889a90d9e0bcc10282d30322079a07bc2fb0bd503d60e68021148636fc586807f1412002c516888d00020f84043879501b202bc3788bf90c4e000c3258a35173616bc39e812114760f9468e8b8510a20d6411f881f046a085430940af8bee0532014c5f7185606e400180288157117c0cd40918cbe1c2a02bc1af00ad01fe58680211b7e0f84043851f09f214ec2808021002e290c0058101000201fc24084850afe0e441c98a1713ae024431386410c9616bc03782fb14750246043851f02be04cc0dd407f8a3e1404650813103fa000c406400b80420f84043800b0d7e2c345238dbf0bc2176c0488a090a3e0c3427c82430d9a01fa048c6c5010e02ac04880210d7e002c6df85db147617844aa8973161a00041f08a4300de02bc39589c104ce1b2c4fe86b10e16114c313823700f21bc2057c02100161afc6df85db0122290c0378087015628d41f283e7147617844aa85df13ae2c34446800107c2285c06c845f164e214442a878100a22ee410e8627015e)))) (q (q (ReplayFast.packedGroup 6 0x1e3c3d683f90d961f2a005c4c900da1c5c3958725012235941888b490a5a147c05582030016028401782ed06d60da4078400b89920e0c1da80e3185e110c00580fb07ad02462648090818f1c5c3928dc100aa1814069407d80da1c94378847f154a0e4c6e0407985961c9403c86f108fe12041b78aa5070e0e4c20a80a10c4629a40c881e50d9617fa03cc2cb01b21c5c39587250a5e2d2429680ab0dde09dc03e847d0142038c03c80090ad635c412888491806037424d4079818e03240b2849b0d9601e2071c3bb16f901f613b82cb185e01f408e80e307160dec367862314d21b2c2ff81cb03c9038e01780988123036439580e3059600fc0488a6701ce01ac6288aa481cf14b4055844301ce30bc0798383005d039e05083b508f1038e39287170e563704615864106960e4469d852f169202ac377859b123a120c40a8079045a20fc1fc83d719ce039c071868d1ae20dc2048c0a50121036628f8521192a01ac1fa8aa481a71c5c39587250c8225442ca839307162a9433e87ad17f2089c5a440c197c232a205ac52d1692147c689811b03fd02ae2968b490a3e0804408408d8da60232048c2cb0525023635788628073117c25383a90af210e41e3816f00721d64060407986fa01e2045cb3117a501e61dd8cea80ab01e4395805480f3022c02a872500f21b3405a40799486285c504853f00f1022e3208c310a3e2e5c02a87291b1e022c1c981a680ab0154002808c80ab19042948bf90122016402a8313046608a44d283b107161eb2048c52917f21c9c39186410122178406989510b2a1abc1c9838b01561da437286d4812314a45fc87270e46190461880d90b6a03bc2cd83b10726024468980ab0d5e169c4bb896112ce25944ae854f095a03a460b40ef8b6a14a45fc87270e4619042c8883f0d06187c048865901de1abc055ca09147602ac52140ef92e625dc4b389650a2e32a4074ca9d1b2503663208951073620fc30f8b9702c21a02069c52917f219042f089510b2a0e4c1c58d130ed21b340cb8c43010612742bf86d5089d0236586864118621cf42ed8c0b0ce6171430e883f044e11a45a48217011a1f7205ac6af0da62c343208c3112c2256c394872b12e225a42e984bb016a214c55e8d970bc225442ca81a107262d24065caa517f102d635786d3161a1cac4b489770c8202d44ae8d6502f62d244b3878f0a7e2d1205ac72b12d20cc41fb8aa90cb2259c28f81531b1d02ae5fc84e30c82021c04889fd0a9e01e451680ab099a275a055c65f0e3902460438c6b098604f423f8aa30fbe0e4c11487ac811b021c3788d1306260c541c9864d08fe16542cd84851aca17840d184d119ed01e62718001010e01e44d48b0d0c821b344c783311122214c42887ab0f021e0c275850517f20bdc16e81ed0c3e188c2248a750b2a166c24289730bc2065404d80e1050901e603c8939161a1bcc0008087011a14145a484eb0f1e1e0c32c8ab0811b021c5fc809106260c5426887de80ff026c14240798de6138c0678a47148225cc3208001010e1b3403f808d142e0244282852f169213ac61d845d0f062cfc4028078812319040438d6517f21934689408d931e1bcc395816280ff291c5208641019e1b344c78973010e30c44d4807f1112224443680d310b21cac3a9886b138101fe37984e3019e1b2c33d40798bb6177c2528a3a80e333dc242406383e607c4172403b8a7613ec46740258e0e321a010c097104a18d2007cdd513e500060028000801731f42b54001801600841f08087145a01fc5048b0d1b7e009400788190eca000451a864106961c544eb8a17160623aa000c021161a00942578021001628b45868025001e1c5c4e0807f141220643b280010156275a000c021010e2c3401d8dbf185627f40058a2d004a1c4c51d865b00fe28241f283e7001e2cc441788190eca223400080630c4e000c34a8121045e1b9c5f380a5093a322449c40638042021c01d8dbf185627f41c8800f10361edc012897300fe282403184e70a1a01c41948a4c80e300ec58686f105ee00840058a2d004a1c4c51d865b0002003c598882f0e3e01fc50483e507ce204c3c0888d07c20b94117820d0d32183422982e10e1e26a2031c08700762c3437882f70042002c5168dbf004a1c4c51d865b0002003c598882f0e3e15bc6158135072220645b288130f0601fc504888d07c213b403189a90e1e114c34c857704c205d40b782e480c7040c07f807901dd00ee0078b31105e206c3a9879b10321d944098783004a00844b98dbf161a01fc504800b145a223400080870a0a2d242948213142e1c5c4e08071146a023451d865b0156275c05789551882099c34c80910076018c2a082c1029e13b2055c021160623ba048c529142e05d4183838f06ca275c15980af12a900ee32d83e507ce00844e080870a52285c5a48213111a000404a8299045e0b943ac89d7015e255462081ad03aa074c01d8283175902365868713004901e619082e480e3008458680251b7e021c29780030a52285c282800f10322d9403f8a0907c20d2c38989d71476321c475400f804202344d4807f141201c4082810309ce13a401286f312e62c340058a2d111a00040558a3507d20f9c03c81f105fe1c4c51d828d0cb618bc12a800f0316208c41587730e3e1a5416e823f03b5023601280211b7e) (q (ReplayFast.packedGroup 6 0x257c126856f007204bc24e86db009217dc05884c51aad02c64218b6510722b9424e856f0286259402f8baf0d5a0e7c4b183d909aa114c58089208093030c0a1826d12be25c42b78039093a1b6c422875310862d9441c8ae510821d3c4b68865002e24fc133825112ca017c5d7801f0a9a0ebc12a84d5124205dc1258847191223ec0b980b10af2102c16c80490a16086c0d242559aae050a128c26d09961b24173412f8d8e005c061814304da257c4b8824d04a224fc2b78965011a017c6c988411072210c0288ae516ca2ebc1cf83d708a6247434d8c5d0ae62c243138a97025e0d2c4b142518ade17dc21f83df083a2f9c043424d82860e446ab41c792d2050c25a84bb038d09262518153054e05ea112c2a10449091e27183fe806f140401b423f89f200da11cc4fd006d045e08b8036821b043401b42378a4a00da084c109006d08562798036821f043c01b4115822a00da109c51f006d083e1f98036841b148c01b42098ac600da102c557006d07fe1fd803683fb158401b41f787de00da0f4c3fd006d07761fa803680fb196c22f807d0d2503de32d80f6801f07740074057854e015a0f3c5f10a8d012e19f804a83c321a4181405580aa021a0efc52d18a1077624c817483b7093407741d9857a050a0ebc5e90291074e55d813683a3163c05941c19b3e001a061ca5d028500e635788d312be0b0c49080390396258201cc1d112ca070402f808d12be0b0c4b488d3039a021c6a8804f0dae030c4bb86c5072e17345b78cf9048e2b9c403871312e2198401c40c392be0b0c49088d303720a740e986cd072e2f845da811f0be20c74608895105360e2c06141d3920e1b344b641d18d9e06e20e0c48900be023446981b9035207041cb81d112c2170c2e641d191a6257c16189210397021c6a88111809e135408841c98a0600da0e3c963037f2d044b04005800a2fba0dec00504b106e6002837881c3001407041b5800a370209ac0050269011e002804680bb001402e41b1800a1f820d3c005096d067600285c8833700143184191800a180a076c00501d9063e002844c831b00146db418b800a294a0c4c0051ac9061e00281bc830700145f4417f800a21b2042c005010905ee002895482eb001450b416f800a22320b4c00513810596002873c82c7001426f4161800a28d20afc00505a5056600282d082a700144c7414f800a28ea0a6c0050e69052e0028738829300144eb4147800a13820a2c00513f9050e00289728283001449c413f800a181209dc005145904de0028a22825f25d428589688257120424284c5195904a600285a71381030e0ce80c2823b1abc427895e82373624003411994521842045c65f011504460578be682032b9c148814481ff0c945cf40fd836e13ba00bc017006d018e30980630c2103ee0c7875081eb21443c180c8808b011463b40f387c213aa078c0f1000e14fc01b80050a7607f4378870309f903c638b8711138103be1ce89a8800f001c521405980b21202074c2790471039e2b9848b085a0c02071c4c5183d02d62ea81d680eb1bc41768203169101c629780b480b320040504037806e259a020c33d0fb100ee293805904be0bac23f4037800a1abc50440138bbe2b1465884d3027e177c65884d3006e1b1457f803b072208240098ac5084a1b9c3ff885d05fa1cd201bc0410bbe32c426a839100262b14104803b084a1b9c5fe87ff0232337c038803716da112417886c50d150106020801307221ffc2ef8ac5041200ec21286e71962134c36286cd198201c442e807480e3004c2ef83910b320edc03881d90b6501062ef8cb10722082426986c5008201d617e8b0c8083004c2ef8ac50722082401d84250dce1ffc65884d315fe166401b885d026e01c439e81e103ba0dc201dc5df01c500de09e80370dcd004e2ef8cb109a62b14009864b1619004e36286cd0bbe160465884d3158a004c001839104122d2424286410ca613540208071093a2bfc2cc873d05aa20fc09b876917fa2d2417980751b16100441e803b055a1abc33d407195fe0e442ef8ac5066e046421e841e8027177c65884d500820e441048599158a06345d8883f0026039c212857100e1039e2ef8cb109a62bfc1c88ac503ee039c2d983b907b5039e33f841f0b620f62071cac50c961d1458640318c46187c54c844900610376002898f0d5e256a06cc48108fe02941c981ba8193000427540c7836a0c9c1454095812a06243c540b980021842055c53d0f11019603287a4812f04bc2bc409184fa01f6416881f0002227203cc37b0b2900ce0198a1480db0004632402f80fa01e4392802f0e561ca437486090122025c05589710d5601b2055c6090e521c94395802f00f201f404886af012f1ba44468a171476275c4b98a2d1272282429f845f0cbe04ec37b850d0a1221540288b13043a025c41286b90c69024639287290202034c6e0407d8e2e1c946c540798e2e1c943948d6d1b161ca4005872b0e4a01e44b9896912c225b44b282c908cd01e6394800b00f21c9435c807d01221abc4eb40918e4a1ca435789fd144600340698101141101f639286af145901e639587250e5221b40058a5280db1abc432896912c2259c5f084bb0a7e02e437b402f8e4a1ca42da80d30b9d002e38b84c900da002c03e8b490a5a147c377802f00f2031a017c20314ca) (ReplayFast.packedGroup 6 0x50c0b782f71a260d841af818d050a099c09180948177130c268814502821a240a140b5804602d4024872b007902d6399802280bb008c0cd87270155008e0b0862701b604dc0118007016a04ec05d8049029e00f432d80870e2e05a406381490d92054c1c8814f027615ec2cd805d02f606540bc40c7816a02ec011800702c204ec0a7865b0d8e05d40a281350f3903160668484817b1aec0a140bb80461f4400340b580461b1400340238046021a03cc6f302ca17c457b80790a7607540c0827510a2207c05a80bb046e0834377805b034207ec07440bb8de200dc68983e10826185c35381ed04ae0bd205ac215022e1bc41c48d1280f317c457b80b5021e045c03c859503ce108411f40b58be208e40e48237041a01e4200846f00b610f413c87f4811f05ec3798153031e06bc0a9816904922f62011c02300cf034401e403f87161652011c0230c4e019c188803f0de1019e011816101b604dc313808f00ce027c09d401182ea14fc09b86f105ee2a940a183930b2a166c2f08195090a1b3404d86f701c2004204fc729029e03bc37882f7154a050c1c984850b2a166c04d85e1032a1b340a980e100222f02033c161011e008c06d81370c4e019c0ba86f1154a0e4c0a88bb30292024e0a281350499019e0b0808f01de1ba401180db026e05d40b78627009a1bc455283190726121423f8bfd19ee08e4033857b092e051a026c04d10a217aa026c53f000219a43c1881f019213bc5ff86170822040c0f9821903ea0b6c0268093022603f437f80c510ae0eb421d408f804600fe01f816080e717845cc403f82ea084c29f85050e52053c07a8b268047036c0b0814b004601cc09d800502ea05a412e88590ea6215c5b28851103e1e0c3c0885315ce1ec40a0803d026e1bcc313803f050e060c04780ef02ca2d040a4809f0de2344c1c98bb3049a051204fc14904262c0c3678144811f00f404785050192084a047c169064a00f409b86f302ea05bc31386f105ee059416f82dd0d1e2d040f982190292023c367818a811f023c2068455009a049c180408f84d60f14208804c807f05a409b86f302ea05bc3138153031e00fc0778253028606e43fc8cb70dfa0d0417c80c719ba2f3404781b306be0b7430681650d1e2d040268269029210343d082cd014e152421d403f8de6063c0a9803d02d204dc0ba816f0c4e050c0dc81650682337453c868f009a05ec2018bcb1a2607b4378803f169101ce0118141029600f406d81370de605843138013013e1b340b28c0b0c9a176c68985950de20e2c5a486cb045a089c0ae807305da11c403b8068813f050c0b4817502de03bc17c809f0a0a084c29f80b4813f05a4077814305f20c9400986f302ea05bc31386f102ca2c5460585db0ed206ec6138139028a04d40c586cd15a6054c0dc885310a221642a180bd01761ec43c08753015a32dc16e80ed048a07d40e68100813b05240ba816f028a062c1d08459036d008e0a1802302d205d40bb814b007a058437980db02de0ad404e816301de041c677821b173a0c740c7812f0d9a214442c8005103e0884026809f025a03e4000831705e90886201824b1795086e0a5816301de058406d809d02d205d40bb816f04460942083c16101b604dc0a5809d02d205d40bb80cf02de1f143e68a9b16ca04bc548810702760944009817f19d904be379812f031d041e15a8177173e041a0b1c16102d20ad40ba8177064a0be407f81078e120514365813a813b1bcc10d40238de605940b480db02c2052c0a182b5082205d40bb803d08e604dc0b786270d1e09440b1804d043233bc11087c70f8a02743c1881f1536000433886170cde19b401187fd0a2614fc58e81070df5058e0b48143056a14140ba8177019e05843798121024e143437881631a260e4c326848502762ff467b8709047200dc0c7863f088e1b3c1584163828603bc604832502c61f1a0a5c6f30295097654881810656060a12cc149002604ea12ac2f706121bc401e4251860a0c1c02642238c4e100c2068411081218cc01e8d130de2084c29f85770efa13aa110c221044633bc5638284849b09bc5498cf8849707b468982ec82971ba40a5421b8d1e0592029c62f0c5a014a026c04d104e18da0d3c49d034e2f9c0bf420997fa121424081fd872203ee367814680e701cc07d804a83ab08240fe8008838713245fe41a5847e320c01b4173978a239c63d823882c71e040c6415189aa2afa097c6cf02ea05840a2826f01cf1b3409d40db8b1606d205ac32506a6214458e40b18d46254c2ec89d4815705840a78629026d01260b0862b029d007e362801f036900fe0d080e8803f1f4400f40358b2a166c2fb883e803f007c4b48715009d007e00b801f12c225b4061814304da15bc01c84bb0db620e45728b030d8e259200fc26d028615bc01c895f12e2030c4b68865002e02c401a8049007e24fc13386c712ca023402f86db108220e4421884500a21d3c5728b650ea6075405a8baf003e06b42d08c5d1652088407382c10a1a0544089403f802e093413681430ade00e44af803f0bee24840ec81770db620e44218ae516ca1b1c2b7814312ca017c5d781c30af101260588035002e030c0a1826d12be15bc01c849d00921b6c01f884312421dec5b2817701b6026c363896502c602ac28286e68163005c061814304da))) (q (q (ReplayFast.packedGroup 6 0x35469c40f78a5202f468940f58a52237c1028bfd047103ce4b78935131628e405b839906cd03c651f8325134d031e1af80c706c103b649688671279031e0b580c681d728fc43389fa81d3271449e80e91325037606e848081d326b42228a0081c332a437b853f13e5035601b8bc50471034606a80d1136503760d2817308fd036e3c180f281af156c4d340d58a9e217a068c9f9130227ec19587c2819b2aa443389f2804f009c242406d82c2008c037806c8193001403640c782e208ba05ec0bd17fa00dc11c84151a7102f624084850afe105411f40bb8d5e008a05ac76b00e60e4c5a48d8e815f016c5a48481027a1bc2055c5bf01ed020638b800680bb0b7c4cd40339552084c02e8081154a1bec569853b047e08e420a81dd08fe12140e1803281031bec55482130a76151411f82390102028c01980a98d961462019c0330f8627e2051c21300d62fe4098809f986e1212040c2130de208e411f808100d62fe432481ff03d218640848131021a12f4004848502560f241e787c1038a16ca040c3e10a32004c3658d630066319c4fc405d8de60592015c1dd0c45008608780210c7a045a010c1e90c3900460dc80ab036a038405a80a9014606e402780c7004202ec0e0804f014605240a7805d016a03740dc856f08be02bc059802b031200443788aa5013e058400581dd0c3a00dc040823e813f03bc304865d013e008c0ce8b5a802302ec0e080a30ade013c02e80af016600ac0c480ef029e052422f802101ba02d40dc80bd037a008c03785070b96004205ec14f0a7e224442b8b6510a21e044298ae70662052422f856f02de033c1ac800b0de205140c582f7180a13c4437857908b20b7404b81ef04c500ae02780a3015e02cc0a7814908be02ec0e0856f0042017405a80dd01c206e42828b49042601cc29f81d3033a20c40b0800b028a062c64e880710062b9c54d802a815f028c05e40218176070402780a3029e06e43958175004203bc18880870146052409d85bf00ba06e401786f1037a008c07b82128043028c0a4845f0276197c2df86e901ba050c0b780e1039a06e41ac8331177a2d6c429885110aa008c3f28b310f020144304802f16fe0e3c10e80af03a20b8c16e84b3024a0a04010850f185a11d2010c23507aa0082057cb5b0d320874011823d0332182433c81f8814706d405180e101ba0a9400f8977015e17c42f08be0815f021c05180dd054a038400f897700ba02d40dc803f15ee02840648bdf17c2034c03980ae819306e4055c729009d028e36b8087009e06e439480dd054a017405a80e1037202ac00581bd003e25dc00081b50e5625a4064896d01461414109853f06aa17aa051c1b501462eca064c4c900e617845a480d8815702ac0eb80dd054a007c4bb87d710ca02d406781b906b2259425681b50e5625a402f845f0f3a1bdc4b6885310aa215c02a8ae700a22d940de84f1043a15e4602845b04c502d606e8185016a050a02ec05d0369031e3958174815f02bc694896881872f0437b80f101dd017602e80bb84da06e2054c5f709ba021a02ec0a900ba15bc05d8641029902ee02e80a90176053c06e81c103720d640de806f0185025e2b78145031613c404b40c38c4e021c000804f00da184432a833110422d24077885501e22c9a05dc0a900ba189c06e82a50fae02ac0eb85d308be02bc32081bd17be1a4c0008118815f15bc0a640ab830a072c070405d81ba06e405582a500ba25a2055c17500ba06e2054c64b009d02565fc823f03ba2a92041c7df014a020a032c54b0a921bd434c821d048201941124085821e00da031c6af002600740b78161004604ec0a78141028a05ec003865b0b82013c395808502ea04d414f826f1a3a2e1442981ab035a073c3bc8b3117e2078406b405d8e56013a00ec013072217dc02e8111009e1e5405780850dce026c2bd85990c4e000c3298bfd032a1da409080a9012a058409d814f028605040a281350cb6007438b8007014e16ba00ec17502de05a40b28017003a03bc56a80dd1656312406a401d85f200741428063103a1e9a04ac0a9009e004c02e81110f2a021404a40a980260174027857b0c4e1e5405580390e2e1abc41b896d12de25dc4b280a912d102ae009805d0222013c2bd86270f2a058409d814f028605040a281750cb60ad40b48717000e02a613780a790a2207c05c40958d5e007c030c0c312da25bc4bb896512d21e4c36d405d8052013a024c6af019214fc4b4403d80c20efc13f800902ae126a011c6270046017404a80ab009200f432280b30a521c5400386f10d9a029c367813b0e5605a403781610a52053c0a28795029216fc3b883a9102e2cec42a83250b5e32a4077853b1a260c5411f823903ee083c08a80eb022e02a400440a78c4e008c02e80950156012401e86450166058436685290de20bdc38a872b02d2001c03786cf028a053c0bd82670276170438a800702de1e540a4813f0ee20ea40cb881b102e2cec0a0875310aa0cb419780bb06ca1554053817100a502ee15f872b02d1025604a804e816b0a8c0a0405d80ba021a04ac7270045019e10280f904710176011805d0e4e019a02ec05d0c4e02d4024803d004614a40b08715000e053c0c787c310a61eac0a981690f6202ec23f839310b21d4c42887810c5a18bc2c581430372087c621809b0de2) (ReplayFast.packedGroup 6 0x240da801b0276001400f8161028605a403c817b0b8e14e43678152803f058404981748037006c357801e803704a435781b50036192c01e8009007225dc4b4896d038e012c4ae805b163a214c55e86db0b8606fa02dc04b001206d400d864b038e00f410986f105ee016c1c880c50455016e4bb895d064a25b44b4803912c2170c36d82af1072248454d8df10a76017c11c823f0992309c108815b10b6126a025c009036a006c32581c712d200f401c804b037e25dc4b685c30db620e454d8ae519d22c0c419404b801206d400d864b038e00f44b68039004220dc0df89770b861b6c4208839102e2a6c03d86f912ca1b3c34f403d8d5e00f2022c1b50bb6192c01f8c0b0c9a004c3668d130de22d240388073045a089c36584f5009611c42358068807b06d4009801b0c960f0c3268009007225dc4b08969038e00f44ae8325008614fc554885310a21ec455e87830862000449f84ef01f21b342ed864b15ee00fc32681e710ba25744bb895b156a02b404c40438bb6192c01f8c0b0c9a004c10986f1037608cc0808133015e15b43398239077a236c2d9403d836a004c00486cd1a261bc45a4852f08ee11f403982e702b2011201bc6fb063a01d2010c21302ca18ec3788d1303ba00dc01081150a6100ee0a38bfd01aa11fa018c10f01aa121423f80a5028d006e004816480332ff417940098e2a1c9c004400d92de25844b2896d0a9e348a004c0190d9e00f4004800702d2006400680ef028a053c0a4801b10a61b34045813a8037053c590865f01cd00360a2814f000e052429481b50d9a04ec00d81b1001a01b2004c1b5003214a400484d10f1a1f5406c847f014202942c68591030e1f7c0c982290de1002600481b1006220e454d80190d9a1abc01d4009836200c441c8a9b00123622018c11d01e5002600c81b5010614a400486cd017a2fe4320804303620d3c29d8239026606ec02d85b5027e08a4018861f03c6196414e86f901e637ac6f1809b13661a944df409b964203c4352899a810706c400480190d9a3624041885316622af43688295056e03ca041c1b1173609c40948b2103b500260da85290012006e268805c801300640da86cd0a5201b400d864117f20c4c689831507261f7c00484848037006c236885280371abc00d406d8a5203dc5fc86f101fa019e0878002801314a42c385850afe1bc418a8d1317fa11ec62583c10e1e0fc4004834502cd00ee4bb80c112c9006e4b2897712de32644b840198e2a1c9c00d8019007605a40a98007029e050c0da8013022204ec2b2817a8077362400d8019036a004c08886af0b3d006e39380190a5200ec0b4818f000e050c036808301de006c0a28c27176602940358a6706362c5411480a90f1a187c20c86230cb2091c03387f8803700ec0a181690032063c003815300da020c077814f029206d42948bf9162a19043c6858b05f2134400887d501b202bc04d80a10b6a080430f865909fe2f64429885110b21eac59887810ea60a1416e8c190ee2006a041c4d10a52031a01dc01909a214a40518c2717660294041806b14ce00ec58a831b045202a43c686230832091c13f82050b1205f411c40a9986e188a041cd890032134429480d10796028c6138011036a1e3404180a1033e02a442988510f62207c00086af025225bc5ef895b156e185c0d481ed03250346294801909a2031e02e81b481473624294801909a2028c0da805d0a522fe458a86410f1a134400887d5015e028410086af0c3e25844b28659095a13fc02cca9d01e500ee294806b1a26134402c820b0075028e00c84d10a5206d46c4801100ba03740688853157a03cc3578b5280bb11fc06c83930b1a345200cc019007b1e540da40198e4e14a400c818f000e00f426180f508fe06d4551839300da2fe432080a3015d00f60a18153029e05040b485290362051434480b70f5e1ec43df878110a61f0c0b081b517f2190417b80f701de0b745df8b20803314a402e803d0032237c261847f036a2fe43208aa3072604f402d80a38452188c03bc419048d006601e805d0a5206d45fc8d8905ee190400881b101e620e454d883b0f0200641e584ff10ce196468d899a80330bdc00881b101e6210c3bd8019108a1d4c41c8a9b1a26100c357869f01da219c0758ab9018e26ca01ec05d0a5206d403b88df098611fc1c9803d027a344c1e581bb0b6a035c357883912ee2a6c054403d8a5201740da807711be2ff401e80a30de1035e00886af12c22d1c49040a38796017403b8627014602a46c440a390a2207c04fc0010d5e25bc5ef8610807b14a4261847f07262a8c177846b0d96093c01e4077802206c407988391536034408d405d802214a407a81b101e620e454d8a6b00ba01dc5fc864101ee03a41a884ff0a76196411c861f026608a418d4077802203d40d880f3107229ac54d852900ee03dc07483510a7608e411f8bfd013d01de02e801101ea06c4079883914d62a6c294806b00ee03a41a8853b0472028c11f4077810a043c61b8d390471017600880f5036203cc41d8781107214a403b82f701ee0f2c07e80f901ae0172079c6af0db6042c4b840d787962a6c53580e901ae1f0c0794101827a04cc06a848480ef06d4021815f0a521bc405e865501fa2ff425e84850afe0e2c2c68593047e100403b823103d61abc17340fd8472)) (q (ReplayFast.packedGroup 6 0xd6400b8213016a05d4061800308be214c42a80310f62014407780dd0b061a5c0a381a904b60b2c05282cf03c9009600480e6803f00240a788f31946005c0ba4019800a1ca400c401d8e52001200cc0050e56001438b86cf010e00240a981b5000e002c0378161004605d40a7800506b2003c0a486cb027616fc0558b13042620ac54d80c280171b3c043800902a600440da804502f6001c0ba800d0a7e002c07783311122015442983330275002e004800702ea06d4006853f000a002c0a08641029e0c440c480370a0a2d2442b820316ca00645dd80e30291004e35d80b28013001438b8008801f00fc00e40099b12021c00781b50012084c5f980130d9e005c00686cd0d5e2c6a009c009042606d40068017001e004c06e849d0022016401340138426062402e8003099200c2006c213000a00fc5fc8aa5072607741214009810e35ac00780cf002e00140098287001a373c29f80010d5e21944b78bdf0012214c4288ae70f06207c02484ef013e143407c80530d9e00b43ba808d12ca257400a8be5020602fa006c1b5000a003c009800d002e190400d883f0c3e196400f88510f06012402a850517e600ba009c00d002e004c357895b127e2f7c00485d510a62cc455e8b3d1b2e25b4365808c8027003400781b5002e0014320800b01a602342da8d9710722a6c07086590c3e20fc5fb839100aa00ba006c1b5002600fc00e86cd0d9e1abc006401f8d9e0382009c011036a00fc00e8017007a1abc004896110a612ec55e80f2801f35ac043801f001e06d400b80050026084c01580dd00520aec01a8b9b007214ec37b8853157a00941c88c29006500e6109823917fa07f424240358d9a003a014c017036a003c00980290057084c0028209005900a60098017003e06d400e800f042603ec06e4013803e06d400b8005007a00a415d802b00260e440198c2909b214144288783009100ae01482bb003e005c0bf80f310722a6c0204029807a14fc00f800f036a162c00b86e9003a0a5c37b885310a2215455e881f00a2009401481db0d9a1abc04f886512de01344b64029803e06d400e800f002e001401686cd02aa022401c401f801e06d40028641007e006c41f801f0056084c065401f836a190401f800f003620fc30f8659000a034c2da82bb002e00f429f86f70d5e214c0ec8b6a803700145fb83910d9a00ba007cd6b010e003c45f81b5002e001400f801b011a00cc0798a9d005100ce046801300c60182014c01b003e005c046800f117e03cc0a3883915ca00a4109803b090100a60708b170cba12e44c5844b13f1006e00f800f117e06d400b86cb173600a410981a7185602c407988411072014440b8a9b00862c9c29d8033151e1abc00d4029803e003c45f81b5002e01044298851157a1e0c0128c2b0a0a0122012c17f01e5007e00781b5002e001432080d30b6a00940468d9710722a6c00f802f072200d430f8659111603841098094804b06d43208005003e00bc615839101c6077c1a582130a5e00d466f8076803f01540da400f810e011400b8029011a00440e681b5000a0d6400e814701e6210441c8051102e2a6c00f8bdb0ba6012c5cd85330086003c0128b26809706d400e8017000a02d432a80030ca6109425e803104ca0332022c1b5010e00fe32080050af602d401740298052021a019c005062208e403386f0805300fc3658b9b007a00440e681b5002e00141ac802902fe022407988411072014454d803300862c9c032845f01c9010e4b780bb0d6d01063578008807f06d402a8087000a00a4017403d802e373a01cc00506760c4416386cd10920dc45cd8b4904b62e440c44027803e084c26480dc804b117c03240218426001418886f100d602140ff861b008220a200fc0171142007c06f8caf066200ca00fc737133d006e5e0895a802f1cac002c005010d00264b7816d12d10016002801b036a05a43898009002e19041c880350e02187a00bc0130276053c0118161003a02440bd4009803600240da8169000a1c4c00f86410d8a1b1c09d8149029e005c0ba8143028a04d467c80250fd21fb428287a90fb609545b483810b360654364801100fe121200fc00500360584011814900121c4c0a78175003e04ec2df807c803f1b14002c1b5000a00241d38164800b006c003800902ea050c0b481b5000a19040b2801f01de0be41928021163a21443c082dd03da188c30f84190d3a00fc2ca8393048d008600d814302d2007c07782f9001206d400281650c82001c109804317f204ec58a80270716008401c86cf02f604ec0b483250322023c3d786590f02346a01cc6410be2079c4a88af7021a29a411c8469042e0752010c00701de0c940a48175023e051200fc009036a00140b286410036001c0ba8169008a04ec010801f0d9e054c02b817b0be225442ca81a107262d2433b401f8012006c0ba8007000a008429f81b502ca011409d8641029205140c583a916061ee4573831d10a6038401b8777171e19646898315116e068c2f88b92800b006c00381690046058400280ef064a0324365801b000e05a400280ef064a050c17c8161001205d40da8145026a2b4c07f885310a2215c0a08ae70f022d940c682dd01f207c40fa809d042603543de40058036001c00481b502ca0114002802302c204ec0ba81490c96007c05385ea803f) (ReplayFast.packedGroup 4 0x9e001439580050e2e021c0048175000605ec0008153000a001c0da800f0e521904069800d029e16d429f800b01de224402a885302762cc41f6400f836a0024003808702ea000c0bd800102a600141ac802302c200740a7806f001e2c9c061853f0425003e4298855166201445978bb904b1002e010800506221bc401b85051692214406d8a648013001439480088003001439480050e2e06d40048175029e001c000806f004605840058145001e14fc0538b26801f00240038161004601bc001817b029e021c05c8213103e30ac4168bb90291002e004800700020584011806f02ea053c0538cfc800300240038143036a000c0bd814f000a19040058145026a003c00880ef010e000402a80d3003604ec2da883f0cbe22ac30f841910a621443468b310f0608ec61c8bf1040e13bc0828103008d004600481b50c820014188833b171e1bc45a48012801f00340434003800a1ca400280090102021c0da8019001205140028359007e003c011816100de052400f802502a60044001872b028a153c0a4814f02ea062c67e845f002a1f9c429885510ae02dc3d88ae700a22d9434b8c051712025a001c1b5003200240a2803f02c2003c0a4801f004a04ec00881530bc201bc011814f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h58 h90 h105 h123 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4131,Z1037,Z1037⟩,(R Z1901 u69 69),Z2695⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3924,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1281,(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨⟨Z592,Z3999,Z592,Z592⟩,Z1487,(R (R Z2327 u105 105) u125 125),(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨Z787,Z4067,Z787,Z787⟩,Z1693,(R u128 Z2469 128),Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1076 6),Z4149,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z451,Z3950,Z451,Z451⟩,Z1377,Z2225,(R u128 Z2896 128)⟩,⟨⟨Z633,(R Z4016 u90 90),Z633,Z633⟩,Z1536,Z2362,(R u128 Z3301 128)⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,Z1748,Z2613,Z3545⟩⟩,⟨⟨⟨Z188,Z3862,Z188,Z188⟩,⟨(R u7 Z1118 7),Z4165,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,Z1393,Z2243,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z679 70),Z4033,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1569,Z2386,Z3317⟩,⟨⟨Z933,Z4099,Z933,Z933⟩,Z1798,Z2654,Z3611⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1172,Z2038,Z2812⟩,⟨⟨Z556,(R Z3983 u90 90),Z556,Z556⟩,(R (R Z1453 u25 25) u61 61),Z2274,(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨(R u71 Z729 71),(R Z4051 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1610 u64 64),Z2419,Z3376⟩,⟨⟨Z991,Z4115,Z991,Z991⟩,Z1852,Z2677,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,Z4137,Z1045,Z1045⟩,(R u6 Z1915 6),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3930,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1328,Z2170,Z2854⟩,⟨⟨Z610,Z4003,Z610,Z610⟩,Z1494,Z2331,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z795 1),Z4071,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1725,Z2483,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1958,Z2754⟩,⟨⟨(R Z471 u90 90),Z3955,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1381,Z2229,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z647 6),Z4020,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1540,Z2367,(R u128 Z3305 128)⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,Z1754,(R Z2619 u59 59),Z3564⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2788⟩,⟨⟨Z510,Z3971,Z510,Z510⟩,Z1408,Z2253,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u7 Z691 7),Z4037,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1575,Z2390,Z3321⟩,⟨⟨Z949,Z4103,Z949,Z949⟩,Z1827,Z2658,Z3616⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3909,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1184,Z2059,Z2817⟩,⟨⟨Z568,Z3987,Z568,Z568⟩,Z1462,Z2291,Z3158⟩,⟨⟨Z739,(R Z4055 u90 90),Z739,Z739⟩,(R u128 Z1620 128),Z2430,Z3384⟩,⟨⟨Z1002,Z4119,Z1002,Z1002⟩,Z1869,Z2681,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),Z4141,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1925 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3936,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1347 u59 59),(R Z2195 u59 59),Z2878⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,Z1511,Z2341,(R u128 Z3291 128)⟩,⟨⟨(R u65 Z830 65),Z4075,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1733,Z2583,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1968 7),Z2758⟩,⟨⟨Z478,Z3959,Z478,Z478⟩,Z1385,Z2233,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z664 70),Z4025,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1547,Z2376,(R u128 Z3309 128)⟩,⟨⟨Z911,Z4091,Z911,Z911⟩,Z1763,(R u123 Z2637 123),Z3575⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3882,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),Z2005,Z2793⟩,⟨⟨Z533,Z3975,Z533,Z533⟩,(R Z1423 u90 90),Z2262,(R u123 Z3050 123)⟩,⟨⟨(R u7 Z703 7),Z4043,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1583,Z2395,Z3337⟩,⟨⟨Z961,Z4107,Z961,Z961⟩,Z1841,Z2662,Z3620⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3915,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1191,Z2063,Z2823⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,(R Z1478 u125 125),Z2304,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z751,(R Z4059 u90 90),Z751,Z751⟩,Z1634,Z2450,Z3390⟩,⟨⟨Z1013,Z4123,Z1013,Z1013⟩,Z1881,Z2686,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3946,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u123 Z1366 123),Z2203,(R Z2884 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4012,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1523,Z2358,(R u128 Z3295 128)⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,Z1743,(R (R Z2591 u113 113) u122 122),Z3512⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨Z1105,Z4161,Z1105,Z1105⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨Z487,Z3963,Z487,Z487⟩,Z1389,Z2239,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4029,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1559,Z2381,(R u128 Z3313 128)⟩,⟨⟨Z921,Z4095,Z921,Z921⟩,Z1778,Z2649,Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3886,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z2022,Z2806⟩,⟨⟨Z552,Z3979,Z552,Z552⟩,Z1430,Z2266,(R u58 Z3068 58)⟩,⟨⟨(R u71 Z721 71),Z4047,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1587,Z2410,Z3353⟩,⟨⟨Z980,Z4111,Z980,Z980⟩,Z1848,Z2667,Z3654⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3919,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,Z2156,Z2838⟩,⟨⟨Z580,Z3995,Z580,Z580⟩,Z1482,(R (R Z2323 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z760,Z4063,Z760,Z760⟩,(R u65 Z1670 65),(R Z2460 u64 64),Z3434⟩,⟨⟨(R Z1027 u5 5),Z4127,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1890,Z2690,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z4132,Z1039,Z1039⟩,Z1905,Z2697⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3926,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u58 Z1287 58),(R (R Z2167 u105 105) u122 122),Z2846⟩,⟨⟨Z596,Z4000,Z596,Z596⟩,Z1488,(R (R Z2328 u105 105) u125 125),(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨Z789,Z4068,Z789,Z789⟩,Z1721,(R u128 Z2473 128),Z3462⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3809,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1077 6),Z4150,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z454,Z3952,Z454,Z454⟩,Z1378,Z2226,(R u128 Z2902 128)⟩,⟨⟨(R u6 Z635 6),Z4017,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1537,Z2363,(R u128 Z3302 128)⟩,⟨⟨(R Z892 u90 90),Z4084,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1749,(R (R Z2615 u49 49) u59 59),Z3546⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,⟨(R u7 Z1122 7),Z4166,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨Z503,Z3968,Z503,Z503⟩,Z1394,Z2250,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,Z1571,Z2387,Z3318⟩,⟨⟨Z935,Z4100,Z935,Z935⟩,Z1805,Z2655,Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3906,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1176,Z2048,Z2813⟩,⟨⟨Z564,(R Z3984 u90 90),Z564,Z564⟩,(R (R Z1454 u25 25) u61 61),Z2276,(R u123 Z3086 123)⟩,⟨⟨(R u71 Z730 71),(R Z4052 u90 90),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1612 u64 64),Z2421,Z3378⟩,⟨⟨Z998,Z4116,Z998,Z998⟩,Z1857,Z2678,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,Z4138,Z1048,Z1048⟩,(R u6 Z1920 6),Z2703⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3932,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),Z2856⟩,⟨⟨Z612,Z4004,Z612,Z612⟩,Z1506,Z2332,(R u123 Z3255 123)⟩,⟨⟨(R u1 Z804 1),Z4072,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1727,Z2541,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1093 70),Z4154,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1962 7),Z2755⟩,⟨⟨(R Z472 u90 90),Z3956,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1382,Z2230,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4021,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2368,(R u128 Z3306 128)⟩,⟨⟨Z902,Z4088,Z902,Z902⟩,Z1757,(R (R Z2620 u49 49) u59 59),Z3566⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2790⟩,⟨⟨Z525,Z3972,Z525,Z525⟩,Z1418,Z2258,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1576,Z2392,Z3328⟩,⟨⟨Z950,Z4104,Z950,Z950⟩,Z1828,Z2659,Z3617⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3910,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1186,Z2060,Z2819⟩,⟨⟨Z569,Z3988,Z569,Z569⟩,Z1468,(R (R Z2297 u41 41) u61 61),(R u128 Z3198 128)⟩,⟨⟨Z745,(R Z4056 u90 90),Z745,Z745⟩,(R u128 Z1623 128),Z2432,Z3385⟩,⟨⟨Z1003,Z4120,Z1003,Z1003⟩,(R Z1874 u5 5),Z2683,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,Z4142,Z1057,Z1057⟩,(R u70 Z1935 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z396 65),Z3937,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),(R Z2880 u64 64)⟩,⟨⟨Z619,Z4009,Z619,Z619⟩,Z1516,Z2354,(R u128 Z3292 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4076,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1736,Z2586,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),Z4158,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1971 7),Z2761⟩,⟨⟨Z480,Z3960,Z480,Z480⟩,Z1386,Z2234,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4026,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1549,Z2377,(R u128 Z3310 128)⟩,⟨⟨Z913,Z4092,Z913,Z913⟩,Z1773,(R Z2643 u113 113),Z3577⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3883,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z2011,Z2796⟩,⟨⟨Z534,Z3976,Z534,Z534⟩,(R Z1424 u90 90),Z2263,Z3052⟩,⟨⟨Z709,Z4044,Z709,Z709⟩,Z1584,Z2398,Z3339⟩,⟨⟨Z973,Z4108,Z973,Z973⟩,Z1842,Z2664,Z3627⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3916,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,Z2117,Z2833⟩,⟨⟨Z577,Z3992,Z577,Z577⟩,(R (R Z1479 u89 89) u125 125),Z2306,Z3211⟩,⟨⟨Z752,(R Z4060 u90 90),Z752,Z752⟩,Z1640,(R Z2456 u64 64),Z3405⟩,⟨⟨Z1019,Z4124,Z1019,Z1019⟩,Z1883,Z2687,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1071 6),Z4146,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1944 70),Z2736⟩,⟨⟨Z421,(R Z3947 u90 90),Z421,Z421⟩,(R Z1369 u89 89),(R Z2218 u105 105),(R Z2885 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4013,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1528 u90 90),Z2359,(R u128 Z3296 128)⟩,⟨⟨Z872,Z4080,Z872,Z872⟩,Z1744,(R (R Z2592 u113 113) u122 122),Z3515⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨Z1110,Z4162,Z1110,Z1110⟩,Z1979,Z2781⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,Z1390,Z2240,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z674 70),Z4030,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1561,Z2382,(R u128 Z3314 128)⟩,⟨⟨Z925,Z4096,Z925,Z925⟩,Z1783,Z2651,Z3593⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,Z2023,Z2807⟩,⟨⟨Z553,Z3980,Z553,Z553⟩,Z1442,Z2267,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),(R Z4048 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1593,Z2412,Z3372⟩,⟨⟨Z981,Z4112,Z981,Z981⟩,Z1849,Z2674,Z3656⟩⟩,⟨⟨⟨Z315,Z3920,Z315,Z315⟩,Z1212,Z2158,Z2839⟩,⟨⟨Z583,Z3996,Z583,Z583⟩,Z1483,(R Z2324 u105 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,(R u65 Z1673 65),(R Z2461 u64 64),Z3437⟩,⟨⟨Z1032,Z4128,Z1032,Z1032⟩,Z1892,Z2692,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4134,Z1041,Z1041⟩,(R u6 Z1909 6),Z2698⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3927,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1290 u25 25),(R (R Z2168 u105 105) u122 122),Z2847⟩,⟨⟨Z599,Z4001,Z599,Z599⟩,Z1492,Z2329,(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨Z790,Z4069,Z790,Z790⟩,Z1722,(R u128 Z2478 128),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z460,Z3953,Z460,Z460⟩,Z1379,Z2227,(R u128 Z2903 128)⟩,⟨⟨(R u6 Z641 6),Z4018,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1538,Z2365,(R u128 Z3303 128)⟩,⟨⟨(R Z896 u90 90),Z4085,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1751,(R (R Z2616 u49 49) u59 59),Z3550⟩⟩,⟨⟨⟨Z190,Z3864,Z190,Z190⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨Z504,Z3969,Z504,Z504⟩,Z1395,Z2251,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z686,Z4035,Z686,Z686⟩,Z1572,Z2388,Z3319⟩,⟨⟨Z937,Z4101,Z937,Z937⟩,Z1820,Z2656,Z3614⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3907 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1178,Z2049,Z2814⟩,⟨⟨Z566,Z3985,Z566,Z566⟩,Z1456,Z2278,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z732 71),(R Z4053 u90 90),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1613 u64 64),Z2422,Z3380⟩,⟨⟨Z999,Z4117,Z999,Z999⟩,Z1860,Z2679,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1051 u69 69),Z4139,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1921 6),Z2710⟩,⟨⟨Z368,Z3933,Z368,Z368⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),Z2857⟩,⟨⟨Z613,Z4006,Z613,Z613⟩,Z1509,Z2333,(R u123 Z3256 123)⟩,⟨⟨(R u65 Z821 65),Z4073,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1730,Z2579,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u7 Z1965 7),Z2756⟩,⟨⟨Z474,Z3957,Z474,Z474⟩,Z1383,Z2231,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z656,Z4022,Z656,Z656⟩,Z1543,Z2372,(R u128 Z3307 128)⟩,⟨⟨Z905,Z4089,Z905,Z905⟩,Z1758,(R u123 Z2625 123),Z3572⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2791⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,Z1420,Z2260,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1581,Z2393,Z3333⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,Z1837,Z2660,Z3618⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3912,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1189,Z2061,Z2820⟩,⟨⟨Z574,Z3989,Z574,Z574⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),(R u128 Z3199 128)⟩,⟨⟨Z746,(R Z4057 u90 90),Z746,Z746⟩,(R u128 Z1626 128),Z2433,Z3386⟩,⟨⟨Z1004,Z4121,Z1004,Z1004⟩,Z1879,Z2684,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1060 6),Z4143,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1938 70),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1353,Z2201,(R Z2881 u64 64)⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,Z1517,Z2356,(R u128 Z3293 128)⟩,⟨⟨Z845,Z4077,Z845,Z845⟩,Z1741,(R (R Z2588 u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R u70 Z1102 70),Z4159,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1974 7),Z2778⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,Z1387,Z2235,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z668 70),Z4027,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1550,Z2378,(R u128 Z3311 128)⟩,⟨⟨Z916,Z4093,Z916,Z916⟩,Z1774,Z2647,Z3578⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z2016,Z2797⟩,⟨⟨Z550,Z3977,Z550,Z550⟩,(R Z1425 u90 90),Z2264,(R u58 Z3066 58)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1585,Z2399,Z3341⟩,⟨⟨Z976,Z4109,Z976,Z976⟩,Z1846,Z2665,Z3652⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3917,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,(R Z2139 u41 41),Z2835⟩,⟨⟨Z578,Z3993,Z578,Z578⟩,(R (R Z1480 u89 89) u125 125),Z2311,Z3231⟩,⟨⟨Z755,(R Z4061 u90 90),Z755,Z755⟩,(R u1 Z1653 1),(R Z2458 u64 64),Z3422⟩,⟨⟨Z1022,Z4125,Z1022,Z1022⟩,Z1886,Z2688,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3801,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1073 6),Z4147,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z424,(R Z3948 u90 90),Z424,Z424⟩,Z1375,Z2223,(R u128 Z2890 128)⟩,⟨⟨(R Z630 u69 69),Z4014,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1534,Z2360,(R u128 Z3297 128)⟩,⟨⟨Z875,Z4081,Z875,Z875⟩,Z1745,(R Z2593 u122 122),Z3519⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨(R u7 Z1113 7),Z4163,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,Z1391,Z2241,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4031,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1562,Z2383,(R u128 Z3315 128)⟩,⟨⟨Z926,Z4097,Z926,Z926⟩,Z1794,Z2652,Z3596⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1167,Z2025,Z2808⟩,⟨⟨Z554,Z3981,Z554,Z554⟩,(R (R Z1450 u25 25) u61 61),Z2269,(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨(R u71 Z726 71),(R Z4049 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1598,Z2413,Z3373⟩,⟨⟨Z989,Z4113,Z989,Z989⟩,Z1850,Z2675,Z3658⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3922,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1213,Z2161,Z2843⟩,⟨⟨Z584,Z3997,Z584,Z584⟩,Z1484,(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,(R u65 Z1679 65),(R u128 Z2464 128),Z3439⟩,⟨⟨Z1034,Z4129,Z1034,Z1034⟩,Z1895,Z2693,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1043,Z4136,Z1043,Z1043⟩,(R u6 Z1914 6),Z2699⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3928,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,(R Z2169 u122 122),Z2853⟩,⟨⟨(R Z601 u5 5),Z4002,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1493,Z2330,(R u128 Z3246 128)⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,Z1724,(R u128 Z2480 128),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1952,Z2753⟩,⟨⟨(R Z468 u90 90),Z3954,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1380,Z2228,Z2908⟩,⟨⟨(R u6 Z642 6),Z4019,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1539,Z2366,(R u128 Z3304 128)⟩,⟨⟨(R Z897 u90 90),Z4086,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1752,(R (R Z2618 u49 49) u59 59),Z3563⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2787⟩,⟨⟨Z507,Z3970,Z507,Z507⟩,Z1406,Z2252,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z688 7),Z4036,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1573,Z2389,Z3320⟩,⟨⟨Z939,Z4102,Z939,Z939⟩,Z1824,Z2657,Z3615⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3908 u90 90),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1181,Z2054,Z2815⟩,⟨⟨Z567,Z3986,Z567,Z567⟩,Z1457,Z2285,(R u128 Z3096 128)⟩,⟨⟨Z735,(R Z4054 u90 90),Z735,Z735⟩,(R u128 Z1617 128),Z2424,Z3382⟩,⟨⟨Z1001,Z4118,Z1001,Z1001⟩,Z1866,Z2680,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z4140,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1924 6),Z2716⟩,⟨⟨(R u1 Z379 1),Z3934,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),Z2859⟩,⟨⟨Z616,Z4007,Z616,Z616⟩,Z1510,Z2340,Z3257⟩,⟨⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1731,Z2580,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u7 Z1967 7),Z2757⟩,⟨⟨Z475,Z3958,Z475,Z475⟩,Z1384,Z2232,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z661 70),Z4024,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1544,Z2374,(R u128 Z3308 128)⟩,⟨⟨Z907,Z4090,Z907,Z907⟩,Z1760,(R u123 Z2629 123),Z3574⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2792⟩,⟨⟨Z527,Z3974,Z527,Z527⟩,Z1421,Z2261,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4042,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1582,Z2394,Z3335⟩,⟨⟨Z957,Z4106,Z957,Z957⟩,Z1839,Z2661,Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3914,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1190,Z2062,Z2821⟩,⟨⟨Z575,Z3990,Z575,Z575⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),(R u128 Z3200 128)⟩,⟨⟨Z749,(R Z4058 u90 90),Z749,Z749⟩,(R u128 Z1628 128),Z2435,Z3388⟩,⟨⟨Z1006,Z4122,Z1006,Z1006⟩,Z1880,Z2685,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3789,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1063 6),Z4144,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1940 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z405 65),Z3940,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1365,(R u123 Z2202 123),(R Z2883 u64 64)⟩,⟨⟨Z625,Z4011,Z625,Z625⟩,Z1522,Z2357,(R u128 Z3294 128)⟩,⟨⟨Z860,Z4078,Z860,Z860⟩,Z1742,(R (R Z2589 u113 113) u122 122),Z3510⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨(R u70 Z1103 70),Z4160,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1976 7),Z2779⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,Z1388,Z2236,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z670 70),Z4028,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1553,Z2379,(R u128 Z3312 128)⟩,⟨⟨Z919,Z4094,Z919,Z919⟩,Z1775,Z2648,Z3579⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3885,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z2019,Z2803⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,Z1428,Z2265,(R u58 Z3067 58)⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1586,Z2409,Z3351⟩,⟨⟨Z977,Z4110,Z977,Z977⟩,Z1847,Z2666,Z3653⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3918,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,Z2154,Z2836⟩,⟨⟨Z579,Z3994,Z579,Z579⟩,Z1481,Z2317,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z758,(R Z4062 u90 90),Z758,Z758⟩,(R (R Z1661 u41 41) u49 49),(R Z2459 u64 64),Z3427⟩,⟨⟨(R Z1025 u5 5),Z4126,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1889,Z2689,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1074 6),Z4148,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z433,Z3949,Z433,Z433⟩,Z1376,Z2224,Z2892⟩,⟨⟨(R Z631 u69 69),Z4015,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1535,Z2361,(R u128 Z3299 128)⟩,⟨⟨Z878,Z4082,Z878,Z878⟩,Z1746,Z2594,Z3525⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u7 Z1116 7),Z4164,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨Z495,Z3966,Z495,Z495⟩,Z1392,Z2242,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z677 70),(R Z4032 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1563,Z2385,(R u128 Z3316 128)⟩,⟨⟨Z928,Z4098,Z928,Z928⟩,Z1795,Z2653,Z3602⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3903,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1170,Z2028,Z2811⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,(R (R Z1451 u25 25) u61 61),Z2272,(R u128 (R u123 Z3084 123) 128)⟩,⟨⟨(R u71 Z727 71),(R Z4050 u90 90),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1609 u64 64),Z2415,Z3375⟩,⟨⟨Z990,Z4114,Z990,Z990⟩,Z1851,Z2676,Z3661⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3923,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1215,(R (R Z2164 u105 105) u122 122),Z2844⟩,⟨⟨Z590,Z3998,Z590,Z590⟩,Z1486,(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,(R (R Z1687 u105 105) u113 113),(R u128 Z2467 128),Z3443⟩,⟨⟨Z1035,Z4130,Z1035,Z1035⟩,(R Z1900 u69 69),Z2694,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
