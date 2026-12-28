import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2358505 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 126456320278586) (lf 15906218155) (lf 15906218155)) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (lf 846777897163571364) (lf 1761491) (lf 132507192058063)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 9224362949183415074970) (lf 8523800663)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 14161600707) (lf 1859747) (lf 139105000063164))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (lf 14832738507) (lf 1941613)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 120960373522580) (lf 62129856946281)) (node (node (lf 4093878293) (lf 12214902838) (lf 4093878293) (lf 4093878293)) (lf 139100905971885) (lf 1810637) (lf 2039929)) (node (node (lf 819750800901554310) (lf 15435874321) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630687899719) (lf 1892455) (lf 140204310257855))) (node (node (node (lf 9740205138888510980100) (lf 3408183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215841098488869093392) (lf 131957099724906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6375989319) (lf 139104127639757)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 122609976533143) (lf 132506789224625)) (node (node (lf 6375858207) (lf 16644087928) (lf 6375858207) (lf 6375858207)) (lf 12819325087) (lf 14967070935) (lf 8523849851)) (node (node (lf 58827831877675) (lf 14362001448) (lf 58827831877675) (lf 58827831877675)) (lf 1646665) (lf 9076870068535266394310) (lf 3227907))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (lf 12550840499) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 12416376981) (lf 3408249) (lf 12416376981) (lf 12416376981)) (lf 103916399583387) (lf 52232909905947) (lf 2023651)) (node (node (lf 11208532131) (lf 13422362631) (lf 11208532131) (lf 11208532131)) (lf 104466222612656) (lf 14899970256) (lf 17114816699)) (node (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 936859236700815496) (lf 66527500509225) (lf 3162383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 109412288176133265261609002)) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 14698602707) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 1105925) (lf 102815008776339) (lf 102815008776339)) (lf 12685107373) (lf 68725718605853) (lf 7986667575)) (node (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 13490495683) (lf 15772442819) (lf 2089087))) (node (node (node (lf 1220741) (lf 3522861) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 68726792478797)) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 52232775720983) (lf 111225344864161882050265136)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 34638576148527) (lf 16980353181) (lf 13872528070710259417144)) (node (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 98531217785703672605851654) (lf 108203214782563847118798886) (lf 1148555360443547838))) (node (node (node (lf 630801) (lf 3359035) (lf 630801) (lf 630801)) (node (lf 16174686383) (lf 136355548954736) (lf 16174686383) (lf 16174686383)) (lf 14027448523) (lf 16175177901)) (node (node (lf 10256777031044682629126) (lf 3408241) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 2039993) (lf 1108003719927611542) (lf 1085498367650955440)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 17114325175) (lf 14967038159) (lf 8523833451)) (node (node (lf 10994736874783114616866) (lf 16107044904) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 48933166964745) (lf 9076870068535266164902) (lf 3449251))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (lf 12282388643) (lf 16174948559) (lf 61030076833871)) (node (node (lf 12349259924) (lf 3506553) (lf 12349259924) (lf 12349259924)) (lf 7010609527555859234970) (lf 104576584816600607743361050) (lf 2056403)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 12617973936) (lf 1818832) (lf 9372081034554964132026)) (node (node (lf 3020251173) (lf 109963377180726) (lf 3020251173) (lf 3020251173)) (lf 1044949476249731208) (lf 132506789404873) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 6241755211) (lf 131407411962027)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 14698569875) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 1187845) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 14832853197) (lf 16712130743)) (node (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 13758963909) (lf 15906709669) (lf 115457138711704186634616894))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 13429734148749316948012)) (node (node (lf 1220755) (lf 3457383) (lf 1220755) (lf 1220755)) (lf 1515577) (lf 47834326425623) (lf 132507192107241)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 69823216705567) (lf 52232909938767) (lf 136905775456441)) (node (node (lf 57728185999397) (lf 16912449553) (lf 57728185999397) (lf 57728185999397)) (lf 127007486189767) (lf 128108608643271) (lf 70927023841401))) (node (node (node (lf 1417349) (lf 3522875) (lf 1417349) (lf 1417349)) (node (lf 3691421747) (lf 139654620758136) (lf 3691421747) (lf 3691421747)) (lf 13893198023) (lf 16980484269)) (node (node (lf 12282224791) (lf 3359091) (lf 12282224791) (lf 12282224791)) (lf 94905178124558541550665770) (lf 189121973370952) (lf 1007715)) (node (node (lf 2617548835) (lf 327687) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 17114587295) (lf 8255266875)) (node (node (lf 129204361732267) (lf 100067638165556) (lf 129204361732267) (lf 129204361732267)) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3178761))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (lf 6863008549520194945170) (lf 16174948553) (lf 69826438291535)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 9224218816401005428890) (lf 122610245066955) (lf 1728691)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 5570617411) (lf 6913024067) (lf 14020102025499227553884)) (node (node (lf 4094042157) (lf 128655075131446) (lf 4094042157) (lf 4094042157)) (lf 58829979623499) (lf 16712016073) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 138551887888456) (lf 4228243499) (lf 4228243499)) (lf 7315628109) (lf 8781713157805590528170)) (node (node (lf 1812127763) (lf 3195229) (lf 1812127763) (lf 1812127763)) (lf 93696104730989123407757334) (lf 14832672917) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 1089576) (lf 1286173) (lf 1286173)) (lf 12685058205) (lf 16980353243) (lf 16577781975)) (node (node (lf 100617059360931) (lf 14362001425) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 129757943185572) (lf 140204578824383))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 131956831289446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 132507057873069)) (node (node (lf 12147990677) (lf 3441003) (lf 12147990677) (lf 12147990677)) (lf 66524279119913) (lf 103367511405016791359471638) (lf 132507192074417)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 11732696719070832541726) (lf 69825364451359) (lf 136905708339384)) (node (node (lf 89464347826474012186542088) (lf 12080021544) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023109831) (lf 135805324288199) (lf 3162371))) (node (node (node (lf 1679533) (lf 3211583) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 16040714439) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 52233044189211) (lf 811059)) (node (node (lf 3422871587) (lf 12214255623) (lf 3422871587) (lf 3422871587)) (lf 140200551833759) (lf 140202699579599) (lf 16980599003)) (node (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 110514274869385) (lf 57731273269289) (lf 3244301))) (node (node (node (lf 1433759) (lf 3457359) (lf 1433759) (lf 1433759)) (lf 11363446580124630417428) (lf 5839151171) (lf 140203907735787)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 9224371956933029675210) (lf 8121147495)) (node (node (lf 11611185315) (lf 16643981319) (lf 11611185315) (lf 11611185315)) (lf 13624713411) (lf 13060772241828601151522) (lf 139105067180221)) (node (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175328513094859710530) (lf 61030211084387) (lf 3211543))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (lf 846777897163571348) (lf 1794259) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 9224371956382669815962) (lf 8523800631)) (node (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (lf 15235342531) (lf 15772475619) (lf 139104999932092))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 131955757547606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480331) (lf 68727060930667)) (node (node (lf 10403094675) (lf 3162467) (lf 10403094675) (lf 10403094675)) (lf 135802505322663) (lf 14765555860) (lf 62129856946225)) (node (node (lf 6241361941) (lf 12482723845) (lf 6241361941) (lf 6241361941)) (lf 139100905971869) (lf 2072797) (lf 70926621024345)) (node (node (lf 1035923583015338118) (lf 15436226662) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687883331) (lf 61029808365607) (lf 140203773386943))) (node (node (node (lf 900799099506311300) (lf 3424567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 136355146301546) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449731143) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 1515701) (lf 1108007568553951430) (lf 1085498367919587536)) (node (node (lf 10671579287) (lf 16912449541) (lf 10671579287) (lf 10671579287)) (lf 17114325179) (lf 14967070927) (lf 8389615723)) (node (node (lf 58827831894059) (lf 14630469672) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 9076870068535266394278) (lf 3260675))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (lf 12148170915) (lf 12396576851988690042896) (lf 69826572574799)) (node (node (lf 12416360585) (lf 3424633) (lf 12416360585) (lf 12416360585)) (lf 105015911276715) (lf 104576584825608357357961290) (lf 2023635)) (node (node (lf 11476967587) (lf 13422878792) (lf 11476967587) (lf 11476967587)) (lf 12752224440) (lf 14899970256) (lf 16846250203)) (node (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560226109437932765320) (lf 16175145191) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 109412288176133265261412394)) (node (node (lf 1450129) (lf 3227993) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 14430134467) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 1089543) (lf 120407194820755) (lf 120407194820755)) (lf 12685107357) (lf 1567303803656044572) (lf 17114800375)) (node (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 13490495683) (lf 15772442787) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3457327) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 68726792478765)) (node (node (lf 29139004465171) (lf 3359079) (lf 29139004465171) (lf 29139004465171)) (lf 9076626847213796245654) (lf 48934106488855) (lf 111225898279995991998988336)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 34638576148511) (lf 16980353229) (lf 13872528070710259286072)) (node (node (lf 31339370061863) (lf 16107315312) (lf 31339370061863) (lf 31339370061863)) (lf 118210990497987) (lf 108203214755541699262988326) (lf 1148555359906676926))) (node (node (node (lf 630813) (lf 3391803) (lf 630813) (lf 630813)) (node (lf 16174686381) (lf 138554572243056) (lf 16174686381) (lf 16174686381)) (lf 14027448519) (lf 139104396091597)) (node (node (lf 10671546515) (lf 3441009) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 1108007568553853078) (lf 1085497268139327664)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 17114325167) (lf 17114587351) (lf 8523833435)) (node (node (lf 10994736881380184383522) (lf 16643981352) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 99135754527527676485877828) (lf 9076870067985174806694) (lf 3482023))) (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (lf 12282388627) (lf 14027432137) (lf 61030076833839)) (node (node (lf 101165137297544) (lf 3539321) (lf 101165137297544) (lf 101165137297544)) (lf 9224227824150620029098) (lf 104576584825607806998102042) (lf 2056371)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 5570601027) (lf 1802448) (lf 2072701)) (node (node (lf 4094009387) (lf 117659958689846) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 136904835915977) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 7315497035) (lf 131407411765419)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (lf 93696104730989123407855654) (lf 14832787653) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 1089553) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 16980353243) (lf 17114783975)) (node (node (lf 88858040197222780681601030) (lf 12483436602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1646789) (lf 15637979301) (lf 115457138711701987074490430))) (node (node (node (lf 188423) (lf 3326257) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 16175177963)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (lf 31339772813353) (lf 52232641372183) (lf 132507192107217)) (node (node (lf 990895282651873428) (lf 15435874309) (lf 990895282651873428) (lf 990895282651873428)) (lf 69823216672815) (lf 69825364451415) (lf 16712122600)) (node (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023060679) (lf 135805726957799) (lf 70927023841393))) (node (node (node (lf 1679493) (lf 3195197) (lf 1679493) (lf 1679493)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (lf 14966972619) (lf 9298240007368015970476)) (node (node (lf 14429708439) (lf 3391859) (lf 14429708439) (lf 14429708439)) (lf 94905178124558541550665754) (lf 189124053770312) (lf 1007699)) (node (node (lf 2885984291) (lf 1105960) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 122610245099727) (lf 8255135803)) (node (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485861384) (lf 62129454243881) (lf 3227913))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 8855378520966094717072) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 122610245066907) (lf 1126035161941164210)) (node (node (lf 29140078370853) (lf 15704580202) (lf 29140078370853) (lf 29140078370853)) (lf 6644359235) (lf 6913024035) (lf 14020102025499227553852)) (node (node (lf 4094009381) (lf 131953610063926) (lf 4094009381) (lf 4094009381)) (lf 58829979639883) (lf 136905372803273) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 139651399532616) (lf 7449468971) (lf 7449468971)) (lf 100344827939109294114947140) (lf 9224444023324234301610)) (node (node (lf 5570224147) (lf 3277149) (lf 5570224147) (lf 5570224147)) (lf 93696104730988573316399126) (lf 14765670596) (lf 9372026984762097385646)) (node (node (lf 1946378261) (lf 12080021509) (lf 1946378261) (lf 1946378261)) (lf 16980091061) (lf 14832853149) (lf 16577781943)) (node (node (lf 127005338427555) (lf 14362484822) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 127558517031076) (lf 140204578693311))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 16980484331)) (node (node (lf 1286293) (lf 3457387) (lf 1286293) (lf 1286293)) (lf 12416639157) (lf 103367511432038939215052822) (lf 132507191877809)) (node (node (lf 6375596059) (lf 16107044869) (lf 6375596059) (lf 6375596059)) (lf 11732696719070832476190) (lf 69825364418639) (lf 136905708339384)) (node (node (lf 89464347826477860678582280) (lf 12214255656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7896134315035445444742) (lf 135805324288167) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3244351) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405347) (lf 16040845519) (lf 62129856929871)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559963) (lf 51133398278219) (lf 679987)) (node (node (lf 6644097059) (lf 12214919222) (lf 6644097059) (lf 6644097059)) (lf 9371806279240076607646) (lf 140202699579551) (lf 16980598971)) (node (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 128107132035271) (lf 66528037642313) (lf 3260685))) (node (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 11363464594523139899412) (lf 5839151123) (lf 132507192090831)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 8191345281055680184474) (lf 8121147479)) (node (node (lf 12148056227) (lf 16644104312) (lf 12148056227) (lf 12148056227)) (lf 14161584323) (lf 1892579) (lf 139105067049149)) (node (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 113813212455107) (lf 61030211084363) (lf 3227927))))) (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 131953878499386) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 58830516477995)) (node (node (lf 401425) (lf 3424599) (lf 401425) (lf 401425)) (lf 828761849185206420) (lf 1728707) (lf 140203907735759)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 1810525) (lf 7986798679)) (node (node (lf 56627600613411) (lf 327697) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 15504007363) (lf 1139548160517701820))) (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 62129722712141)) (node (node (lf 10403111059) (lf 3195235) (lf 10403111059) (lf 10403111059)) (lf 7010591510958326464662) (lf 1761367) (lf 111225898279995991999184976)) (node (node (lf 6241624093) (lf 12483338298) (lf 6241624093) (lf 6241624093)) (lf 9298010295745849426076) (lf 1810589) (lf 66527500640313)) (node (node (lf 1035927981061849222) (lf 15704342545) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 56630687948871) (lf 61029808136231) (lf 1148555360443678942))) (node (node (node (lf 237585) (lf 3473719) (lf 237585) (lf 237585)) (node (lf 11216124826914660876304) (lf 138554169589866) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7449862223) (lf 16980517101)) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (lf 16711622837) (lf 999917328870719638) (lf 1085498367919587504)) (node (node (lf 12819095707) (lf 16912523388) (lf 12819095707) (lf 12819095707)) (lf 12819292335) (lf 17114587355) (lf 8389615707)) (node (node (lf 58827831861283) (lf 15435874344) (lf 58827831861283) (lf 58827831861283)) (lf 48933703852103) (lf 8781695141208057757862) (lf 3350935))) (node (node (node (lf 385031) (lf 3162439) (lf 385031) (lf 385031)) (lf 12148170899) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 101165137297544) (lf 3449251) (lf 101165137297544) (lf 101165137297544)) (lf 105015911276699) (lf 104576584825608357357961242) (lf 2023603)) (node (node (lf 12013838499) (lf 14362001415) (lf 12013838499) (lf 12013838499)) (lf 12752224432) (lf 1818844) (lf 16846250171)) (node (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1044945627757707400) (lf 16712016103) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 109412288176132714901618730)) (node (node (lf 1712273) (lf 3293529) (lf 1712273) (lf 1712273)) (lf 34638441930791) (lf 14430134419) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 1106053) (lf 120409073901723) (lf 120409073901723)) (lf 16980091067) (lf 1567320846287716380) (lf 16712130791)) (node (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 13758931139) (lf 15638225093) (lf 115457138711704186634747998))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 1243008891726479364) (lf 3408231) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 9076653869361651826838) (lf 52232641470535) (lf 111225898279995991730552880)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 16980353181) (lf 13872496543862660726840)) (node (node (lf 31339370061861) (lf 16643981329) (lf 31339370061861) (lf 31339370061861)) (lf 127007083520195) (lf 108203214782563847118569510) (lf 1148553160883421374))) (node (node (node (lf 9887797121271134814212) (lf 3440955) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1080961229026328720) (lf 139654083887216) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14966989007) (lf 139104396091565)) (node (node (lf 12282159251) (lf 3457393) (lf 12282159251) (lf 12282159251)) (lf 34638710399019) (lf 9076798001593970114710) (lf 1007735)) (node (node (lf 14966841503) (lf 1105937) (lf 14966841503) (lf 14966841503)) (lf 17114325151) (lf 14967038111) (lf 8523833403)) (node (node (lf 96218878664867) (lf 16912449576) (lf 96218878664867) (lf 96218878664867)) (lf 99135754491495030974873608) (lf 1908841) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3375433) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 132505178579145) (lf 69826438324303)) (node (node (lf 12349259912) (lf 3187075) (lf 12349259912) (lf 12349259912)) (lf 9224227824150620029082) (lf 122610379350219) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644342851) (lf 1859683) (lf 70926889492573)) (node (node (lf 7315234859) (lf 119858981978166) (lf 7315234859) (lf 7315234859)) (lf 50033081294923) (lf 16712081641) (lf 3358995)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 9224444023324234498250)) (node (node (lf 3422724115) (lf 3440987) (lf 3422724115) (lf 3422724115)) (lf 93696104730989123407855638) (lf 14832787605) (lf 140203773452463)) (node (node (lf 981886983818403986) (lf 1187973) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 14832853149) (lf 17114783959)) (node (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679557) (lf 15906414757) (lf 115457101795695841518534718))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 139104396091627)) (node (node (lf 10537312403) (lf 3359083) (lf 10537312403) (lf 10537312403)) (lf 66524279136309) (lf 103367511432038939215151174) (lf 132507192107185)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 52232909938719) (lf 136905708339384)) (node (node (lf 89464347826477860678582308) (lf 17046683665) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486173379) (lf 131407277777095) (lf 70927023808625))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (lf 3557187619) (lf 16040714443) (lf 1957999)) (node (node (lf 14429905047) (lf 3424627) (lf 14429905047) (lf 14429905047)) (lf 94905178115550791936065562) (lf 1794139) (lf 1007667)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 140202699612375) (lf 17114833147)) (node (node (lf 129204227498147) (lf 109963242962996) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 66527500755017) (lf 3178765))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (lf 11363464596172608782372) (lf 1728595) (lf 110620845065368920025317422)) (node (node (lf 50029859659795) (lf 3416479) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 122610245001371) (lf 2023543)) (node (node (lf 10773096719422698307588) (lf 16107044871) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6644392003) (lf 7181459523) (lf 14020102025499227422780)) (node (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 58829979607107) (lf 1117024664621465800) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 9224435015574619766954)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 101717107957911) (lf 14765670548) (lf 9372022478413690945710)) (node (node (lf 4093878299) (lf 12080685108) (lf 4093878299) (lf 4093878299)) (lf 16980091053) (lf 139103053766861) (lf 16577650871)) (node (node (lf 127005875298467) (lf 14630469649) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 129757540286628) (lf 140204310388959))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 62125695688745) (lf 138553901154406) (lf 62125695688745) (lf 62125695688745)) (lf 5302214727) (lf 15906726093)) (node (node (lf 1482901) (lf 3178861) (lf 1482901) (lf 1482901)) (lf 1515703) (lf 103367511432038389123694614) (lf 132507057856721)) (node (node (lf 4228112407) (lf 16107217008) (lf 4228112407) (lf 4228112407)) (lf 12819325111) (lf 69825364418591) (lf 16712007864)) (node (node (lf 89464347826477860678565896) (lf 12482723880) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486430125394151096454) (lf 128108608413863) (lf 3195139))) (node (node (node (lf 253969) (lf 3277119) (lf 253969) (lf 253969)) (lf 3691405331) (lf 1712209) (lf 69826572574823)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399648939) (lf 51133398278171) (lf 13651140118577370775602)) (node (node (lf 6644129827) (lf 12482723847) (lf 6644129827) (lf 6644129827)) (lf 12819341489) (lf 9371950412022486253726) (lf 17114816747)) (node (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147913) (lf 66528037642281) (lf 3293453))) (node (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 11363464596172608667668) (lf 6107586627) (lf 132507192090799)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 9224371956933029675162) (lf 8121147447)) (node (node (lf 12148121765) (lf 16912449543) (lf 12148121765) (lf 12148121765)) (lf 15235326147) (lf 1925347) (lf 139104127525053)) (node (node (lf 11611234469) (lf 117660227125306) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 61030211084331) (lf 3277079))))) (node (node (node (node (node (lf 548883) (lf 3359011) (lf 548883) (lf 548883)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 109412288176133265261609034)) (node (node (lf 663569) (lf 3473751) (lf 663569) (lf 663569)) (lf 846776247694688404) (lf 1728659) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 12685107381) (lf 68725718605901) (lf 7986798647)) (node (node (lf 30239724216359) (lf 1187880) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 15504007331) (lf 139104060407996))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 62129722712109)) (node (node (lf 14161240211) (lf 3228003) (lf 14161240211) (lf 14161240211)) (lf 9076653869361651925158) (lf 48934106587159) (lf 111225898279995991999184944)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 16980353229) (lf 13872528070710259417176)) (node (node (lf 1035927981531652230) (lf 15704662122) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 98530627489893313900199942) (lf 108203214782563847118798918) (lf 1148555360443678910))) (node (node (node (lf 368657) (lf 3522871) (lf 368657) (lf 368657)) (node (lf 11879702701) (lf 139653681234026) (lf 11879702701) (lf 11879702701)) (lf 100949364644900102929465414) (lf 16175177933)) (node (node (lf 10256632915856606773254) (lf 3375473) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16711622837) (lf 1108007568553951382) (lf 1085498367919390896)) (node (node (lf 14966579355) (lf 17046683653) (lf 14966579355) (lf 14966579355)) (lf 12819292319) (lf 14967070879) (lf 8389615675)) (node (node (lf 10994520702001000833058) (lf 15704342568) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453641) (lf 9076843046387410583718) (lf 3416479))) (node (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (lf 12550856883) (lf 14027448521) (lf 69826438324327)) (node (node (lf 10067542152) (lf 3473785) (lf 10067542152) (lf 10067542152)) (lf 105015911211163) (lf 104576584825608357357895706) (lf 2056419)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 12752191664) (lf 14899970256) (lf 16846119099)) (node (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 1044949476249747592) (lf 15638257865) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398221003) (lf 131407546245323)) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 14698569923) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 139269) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 1810651) (lf 16712130775)) (node (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 1614019) (lf 15906709701) (lf 115457138711704186634747966))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 68727060930605)) (node (node (lf 12147925139) (lf 3424615) (lf 12147925139) (lf 12147925139)) (lf 9076653868811560468630) (lf 52232641470487) (lf 111225898279994892218925104)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 1826911) (lf 13872528070709319761976)) (node (node (lf 26940786647049) (lf 16644186232) (lf 26940786647049) (lf 26940786647049)) (lf 118211393167559) (lf 108203214782563297027211302) (lf 9408965512754617893054))) (node (node (node (lf 1286277) (lf 3506491) (lf 1286277) (lf 1286277)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (lf 16040730831) (lf 16980484301)) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (lf 34638710399003) (lf 66526426882121) (lf 974947)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 17114587343) (lf 8255266907)) (node (node (lf 102816082665643) (lf 17046683688) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527523827993837576) (lf 66528037642343) (lf 3383707))) (node (node (node (lf 1302673) (lf 3457353) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 16174948557) (lf 69826438324271)) (node (node (lf 12349243528) (lf 3219847) (lf 12349243528) (lf 12349243528)) (lf 9224227824150619963546) (lf 121510733373595) (lf 1859763)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 7181492323) (lf 68726792364093)) (node (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 50032947060803) (lf 16175145161) (lf 3490067)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (lf 7315529805) (lf 9224444023324234498218)) (node (node (lf 5570207763) (lf 3490139) (lf 5570207763) (lf 5570207763)) (lf 93696104703966975552176150) (lf 14161584277) (lf 8855513644349823500462)) (node (node (lf 981886983952621714) (lf 327685) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685058221) (lf 14832853197) (lf 17114783927)) (node (node (lf 88859811120685952352403462) (lf 13422960712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 129757943185604) (lf 140204578824415))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 128658296356966) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 132507057873101)) (node (node (lf 12147925139) (lf 3391851) (lf 12147925139) (lf 12147925139)) (lf 66524279136297) (lf 103367511432038939215151126) (lf 132507192074449)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 11732412989545260630046) (lf 69825364451407) (lf 16712122552)) (node (node (lf 89464347790445215167578120) (lf 17046839422) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127008023044291) (lf 131407277777063) (lf 70926889590897))) (node (node (node (lf 1679517) (lf 3162431) (lf 1679517) (lf 1679517)) (lf 3557187603) (lf 14966972615) (lf 62129856929895)) (node (node (lf 118208171532435) (lf 3473779) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124557991190806554) (lf 52233044189259) (lf 811091)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 140202699612319) (lf 16980599019)) (node (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 128106595147973) (lf 66527500754985) (lf 3195149))) (node (node (node (lf 1695879) (lf 3440973) (lf 1695879) (lf 1695879)) (lf 11363464596172608782356) (lf 6107619411) (lf 132507192090855)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 120410684874907) (lf 8523817079)) (node (node (lf 10773132750418740527108) (lf 16107233392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13356277955) (lf 7181459491) (lf 14020088513050138345532)) (node (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 12175256455500821782594) (lf 1925227) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 9224444022773874507946)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107859607) (lf 14094467220) (lf 1974385)) (node (node (lf 6241361947) (lf 12214255621) (lf 6241361947) (lf 6241361947)) (lf 16980091037) (lf 139103053766813) (lf 9372063017957162926262)) (node (node (lf 127005875364007) (lf 14630920282) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 129757942939812) (lf 140204310388927))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 139653412798566) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 15906726061)) (node (node (lf 12147990677) (lf 3309933) (lf 12147990677) (lf 12147990677)) (lf 16711622839) (lf 118211661586583) (lf 132507057660081)) (node (node (lf 6375596055) (lf 16643981317) (lf 6375596055) (lf 6375596055)) (lf 12819325103) (lf 12913148743045081579550) (lf 2056315)) (node (node (lf 1400875) (lf 13422362664) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (lf 12282405043) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 10134659209) (lf 3375481) (lf 10134659209) (lf 10134659209)) (lf 103916399648923) (lf 52232909905995) (lf 2056439)) (node (node (lf 87650737709102135901454371) (lf 12483354682) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 104466222612656) (lf 14967087313) (lf 17114816731)) (node (node (lf 129205167022243) (lf 131953475846196) (lf 129205167022243) (lf 129205167022243)) (lf 1044949476249747652) (lf 62129453998121) (lf 3326221))) (node (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916265447589) (lf 6107586579) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 9224371956933029609626) (lf 8523800679)) (node (node (lf 810742502000967812) (lf 16912539772) (lf 810742502000967812) (lf 810742502000967812)) (lf 13624729795) (lf 1859779) (lf 139105000063196)) (node (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 129206375243971) (lf 59930565173323) (lf 3293463))))))
set_option maxRecDepth 524288 in
private def p2358505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa765dd829d1356152c29189b3176626bc4db87b10e822ed42978505011a022c55b85cd177f1b2c36486210caa1dc45dec9270f192eee14e89ab0a96148c4d98bb3135e26dc3d88741176a14bc282808d01162c5e46f88e10f9e1f1c47e88f30f1a1dc432a86210d8d0a762a5852313662ecc4d789b70f621c743a08bb5090214bc282894f122a2eec1588bbd04be099c134826b053a262c4c9801d09920bec1db877513462c5c47b4bbd85621ec43a082bb1316261c2ee872911be23843e787c711fa23cc3c6877514fe0bec4c94bbb8f622ee63a0808b177223c43e788fd0f220c9c1b34bb981161dd417a8368976f17b43994a7f972619744d389a30eca29fa5dac54b136e1bdc38189af131e2ece04480d5058203b25d8c657175f15bc2d34bad864e1e9a5d5c0b7050d2ea606a8abe8c2318441794b938e922e4a562cac500d92e9e0c585a895e7062c36e85a915e6234a5d2c2931747240c5d0c8e510852e7e4818b9d91ca22ba5cdc0d5057a03b25ccc0d501d92e5e44088de972b14142b34b938cb21e325c8c6e70dbe2e3e0ce85ca971b06742e34b8b8eb2144c3c14b898eaa1dfa5c3c6670b4d2e163b087a69707199c2d447bd91de1ef23f1c7e300d92e06128829496ff1834304841307ed2de604582b516f12df637c872c8fab1f5402647bb8a5e1e523dcc7bb0f712dee1d084b496f3263c5bbc34906cd2dd604587710eee1ec417a82fb136e0d941a1899290e323b4438429f82c20a7c1424b73890613f2580cb7115d2192c5804b718f061e042968b1c96df1d043ba88f10f9e23f45354ae9863e2ba25b6c429084a165a5b5c6830336170a5b3cb6716d3149c327877e96cf2c145b14b658a5215925b1c77f0f0214a45744b4987722d225b0c6830d9122d604685688a3b22d432786510a392d7e49a8b5d8af6166a5adc8b50c9a192c28ec51d00b62d6618f8782916b1dfc3c0831d0a39147e0a483648a3b147c28e44df8eee23c43e788b511a2181c26f86dc96af0d2c34387ac96ab0d243aa87a896a70c6c1414b51876217025a7c5490ac12d3637882a89697240c471872690df233c4374b498d0217025a3c1810b952d060ce82aa9223082402d4837927e20dc1588b410e22247c488891b0566245a5a0c2b10e6d2ac63b8892795c223c241bc93f1562246c012802305922d0c388870d123e24cc1288279106e1f1c40c873d0be2249c5a08916968b1c3c5a1c2c90e6d2d060128021031617640dc488591ca221259fc0bd01d12cf62f8873895630b1c558488191fe2202558c73712231b94488801f017a2ac4141820905092cee036833716731f9c461885c90a723bc4294b378df615bc2e783a10b4d2c8621c8b20913f098418382808fd7227c3e2c06d0f8a1faa455c2fb05a521b645588ff10d92cd6377861696670cf41b14b3186ee0ef2597c6ff0ce21e32596c25104f1207e323805a8f9b1f3440f481b91ca206a595ca610ee92ca61c98596963b192c58e4b278e2e0d245774a6194c220e2585c33d16152c4e133835116252bde012802315ed2c961d985c0964708cc03f4b2188761e3258fc8f5106d2c76326805a96370e4c2cd4b198cce16ba58bca5d11c71f24471480191da200258ac791088a1e3a589c76105d9200e4778802962315fc242838f07f60e12587c4b508861e32586c6630f192c2e13382a896131bec3954b0791ce22c42d4481d89361ba43bf47cb8f962072582c65100b52bb638a8aec960719fc3d34b018a561dfa57fc77515fb238457dc8f511e52be6387873295ef094c13c4af58ec20d0c5374af38f8e22b2578c52f098d2bbe12f82bb05512bb6240854b098d2b5e56b881c95d7120c28784fc907b1f3441e4ae9863a016a573c7b50cba1cbc572c78f15c7237c570c8ff11f92b7e55988de95bb238c47288ca95b70e7c2d34ad990de2b5e46788e6902723744094735857e1cd256ac2d115a71f3c4244ad185760aaa567c2bf0e6d2b362f783e987260fa2565c5e50e652b2631d87570f012b1e44288e512052b163f2886991ba21a2561c3930b392b0638284770a620e9425a4abf8902132255ec57b0bce171a54bca97106d2aee18d83689573094c17d8274956f1ec43944ab584a20acc0c582790b5620d4559c8ff11552ac637286e3093a127c1418aaf826210ac02d4aad862e016a54ec42115392aae2cd8599085a192402d4a9f88b22a7a554c69508b201fa553c1df0c3d2a9638686f295471ec4550c6f70f1d2a7e11b807e953b108c3bf4a9b8de20b7c27e4a998b021bca54bc8f511c12a5606280c3151d2a4e14985a915232114458c8cf11612a3e0c7819114cb29940044a8d84ea2a2e0b7859c95130bb40a684fc950f043c27e4a8583160a4a541c2ed0dca1e9a540c71314ff160c379451d8a3a016a53ec3150c8129ee136826f003929e630b861f041a108c02d47e38fc61f5e02687bf8f7e1f5a53bc6570b511ee63dc800894eb1624204861c94e7002402687b911da1f52538c29311be20fe47f883e8c83190c320805a94df098418382ec94db173c3934a6b8e060cb43c74a698766130a533c7050b4d299603687bd11de1f8a531c7e300d929863e488f686fb0df41bc861494bf03542644a5d8b9e1be43944a5b817a127a52cc9db0b9e277a52bc9e9099e27aa52ac0290146049c088806f00b5) (ReplayFast.packedGroup 6 0x2c6255bc6f7156d2a0e3b08a8297f31d543c1434f807e0d3a156c5e705592f361348c0c96d70af45fd4b558e362f32554c58716d529ae01f8aa8819300cc0644243810a090a122c085048902b601180ac88c71d345354241810a09020bbc02502ed05d60128174818f00cc0634195806a06520c9c0350325065e01a8196874f00dc1d343a9806e0ea2020c08708c50086010804095371bac54d4a818eba2a02551c74115452cc601f8b3088e71c5c5aa43bf807e0efa1ddc03f07750ef601f83bc808700e4021424d811a11ca045c08b04992a7e01f8a9e834f00f40d341a1807a068206ec03b01b9069601e81a4834700f40d14a758ec629d20bfc02b02fd2f9e20f8be697ef2fe45fb4c718772172a637cbc10f1d31b622d844d0d9131ae362844f0d9531a63ad8c3498cf101c2c1868b0c2922ee46788ba98cb23cc3954c638a5e158a5a4c71916912c9638c8b249073239441c4c618e321bca45bc8f5116d317e3898b8498bb1c2c5c248f391e6238262dc14705d93166237856698af18dc31c805a98ab075c1754c5382461dd23f0c7e100d9314610081e2989f1c542a587a8975f0e845d74c4d86061dd210fc221043e0a4a625c12304ed1f76026889d0fb931262998c4788ee12d2622c6210b39310e3a18c418c461dca61fcb93124e22ba61ec7410ee51ef63de80088f7f090402687bf105d2cd659a82ea987708541098292987307741754c37815209da61ac30d0f0130ce0b4816705d530c60f182ea985f2f0435348f391ea23cc3b94c2d83fa0baa615c6550f5d063e383818f0ae616a2614c46b0ac5309e37486df098d2ce632f866100da2ce419d4c258cce1e32611c1df05d5131637184c48aab15543d74c2195be1c9a60ecc1d0b4d307e2028384983b1b5c25c4c1b8d4e1dcc57d88c898330bcc175812914f1305e31086ae903f192440f486591da219260ac7630c2d304e12c832d05a5304660887030e1228a2608c9eb0e0227e2607c6fb0dfa27aa606c19d055d302e24185190f0630265b984f9041a04a454e805a855b15ec1d885c6854b0ab437282a4980f17541d08727172e12ea602c3350a7a1e42601cbc314d52e362c3871b17191b563da8728869f0d3c54f46cd8d9a1b543958c01952e09d25ffc5270a52016a5fec43709692fee1a380d105512fe63af876714152fde51a876113fd2fd6016859a91a7234c36e4bf38ade2a4a5eec70703162f742d34b23807a2c8a1a9c68706a61e9a5f8c029005a127a5f7c25304a2279a5f6c48109392fae1ac855b0f512fa60a484cc8fc323b43f04be786f210325f2c029005a12825f1c06d018e1f9c46187fc97c3094c13a4bdf86a20aba5eeca9105252f6e3a0877097b31a243d24bd197a224125ebc0bd05052f56193836497a702dc141484790c6211a5e8c8b10b4d2f3e3a4878e979b15ec5e5c25f0de52f2638e8bc781aa131a5e2c49901cd23f638c88fc977f22c44434bb995c61e325dbcb9f0f192ed603888b494b70e4c52d4b798afa1d943794b7595c61ca258bc7550f49233646788cc96131c542614a7f8902130a53dc7150f490a4614885ac8fcb1f9403649b7874212e23d6c5db115e2bf439347ab8f561b7c3d649a78bc6165a4c9c5e10e5d23f62408a68915f1d0c31187708f93238452e429d8e2a131a038c071053a1f244d747cf8c42166214ec29d01121f1e05e82c301dd0a764c580710a0a148c4d987cf053a23843e388f307d2264c1a1808b0a1e267c1b2874505ea1dd21f4c74705f61dd214ec29d13361f3c03883e905622de21f4c6fb011a02245848729099e17341f4484983160a5a421c2bd06cd1f3e29189b300e20a744cd852f0a0a210c4d786fb0f6e26ac287899f08ee1d1442489a70f9e22bc15e898e915f1d1423b86fb115e23f24d3c2b10df6023404588df11e20b0c4c58b750c421b2c2e6872d099e17bc4cb48fd9122234427286dd01e2094412c898b15ea264a457c8af0cfe19e44d1856f134d22be15886fb011a022c36486c70b9a18842f78997099e1cb447087c7058623cc5ba898a90931d14297808d01160d9c1b483270f461e6c1a1834905ea1b1c4c9898f0c4209643bb88f10f9e212444888d105a2138c36e81bf0c0a0fac2b6861f134d210e03887c98e162d0a038c29d00e201bc287855c853b152c4db852313660a743d887b3135e26ac3878bb6853b210c14e89af0e1e1cda14ec29d131e2ed42a58523136626dc297850517721f22421c29d131e2ed42a58523136626dc29785050562210c4d787c98e8229ec4d58481115e1f243e7871911fa268c32e878c94f71d04046808b14f6173458b872894f71d04046808b177d1f263a0808d0116253c48a88af0f9e23f43c687910caa0c9c196899306ca0bd41838775131623cc47b82510f8e1f244708839156e09dc2e680a90d92127c4d5838f14f629fa457c741011a022c04488df11e22adc3b885cd0c421b2c4d585db07d30fa44cb4843931e1d04240870f0e66173442184c9072e17b42f289ab1346261c32e818b0f1a2e7c2d648438e1e1ccc158898f0e8203042e685ed0bca26ac4d189870cba062c3c689030f92210c45782970db216a25e1c6a5178323f447f88c697771a6c30a4bb981120ac415a898b176702f4077429d8a9626dc29189b3176a14bc2828bb3135e1ec414e82b11771)) (q (ReplayFast.packedGroup 6 0x2e8c3c74d0782ce078264ec33119392bc60608af09a0b09a413588ce8aa71c742448d01033a13342a98cf29a070ecc2644d01833a0ee467941bd810602140de40818eb2244c040851c86db0db44484c9b852a087c64d80c899ff0e1c2ce4cfd8b06305267dc63b0c8a24e432c893c99f31d64490851c99ef15d44144cf58b16075460a4cf3802a004401e4cf19006208c0e482d5012603f25e6c57b0c662f32676c655128a2e4c3338ced149628f405a857b0bc61c6c2e1859b033a0e3c01e4cef8afa18fc2ce4ced936625145c98667149628f440f8c098af62f362f18598953b302418f8ae9153a10b42808bcd094133ae41c8ce984ee02a424e4c098eb21e0c604877e99cf19043c04c0b8eb214643c1877f041a120c5f28c0b0c76193c02d8129025a14042508ce588a62f9a5e6c0a31799338e2b98a6499c315dc3de8a63065e19bc5504cdf8cee170266ec65908c5336e15c8cbd84a632f266cc0d501d1335e665889119ab11fc3e04cd3992226ec3948ae31631297e38e8a5e99a326844b687e2999f14142734ccd8152127a5e3c481178d332e2ba8cc988fa22420afc8b104a615bc448847f08fa331c2d4866b0fca1f040e2817102bd331e0c4818514c92ee65dc8728998b05bc2cc4cc385721caa660c59b0b2e082c0bf4cb5996a127265fc49b0f0e0e545744cbd85ee05cc13a4151837a06ec0a881969977062c5c14cb988fe11f407b8a64996f008c0128278996b126c054858f04ee0bd43c34cb396320cb4159818b17472e8c6464cb1959e27aa39ec2c90e791cd63888734995f0cb414a4cad8ade199c44889010f1932ae22c83ba932f284c49489970a55268e49a89a30a5628da654c23d0fc5329e242838f0709327e198832f0fc52d8e4a089af0a56290a567c711159d2b1607c8a728a5b00dc197878d08862b141d4452b8eae327c296852b0c822d8a652c99f002a0044009889c9947094c4484c95992a03ea650c74d0ea628d264fc7570efe1e0c18f8640993b0cbc5f14c9b8ff61f9264cc2690345325e5108689143d32564018a62992711dc25b4c9199220adc15c89d0992326e415a89ba991f1d343a589fe991b09641494c8b8ab2156c00a4c89983a0e0c2644c8783be3032642c0bf06320a0a641c7270dee1bf44fc4c81828e044a63fc81f00b631f61ca859c98f708c411a816c98f3066c2e54c7798ae185263ac07d08a6187c47f81e098e71d1c3a18a02983b00fc01d84c8877f115c1df4c198e8a1d0c5164b838ade1bfc5c14c07963227cc5c989f097eb195c3034bcd828e04425adc02b17e92c66381832d0f212b9e0158029050929562c5898384c61bca4bfc7470e82282a4bdc4850b121bca4bbc39107c125ce0a580dc92df16142e040898112010a4b5c941135e016a4b3c4830afa0e3c20484a10c2a23fc280863d14a9258e00d816b0816187a138c02d071e09c24afc49f025e126a4adc265090e1bca4abc0d90551254e3a2874713fd253e045820703f6185a138c271007600f4152494d807e00f42e544b1912216ac2588296921b167447ac16311e924262be86170b3205ac47a45eb8bd61ce247fc6150402187a47ac1fd02fd23be1be857d072a102c30a48ed8df2301a3d6c7b70f5923962e78ae691bb1d645ad48db8dfe2c6200ec93d0039235e49688d691ab248446a48d3928a234a468c94111a1233e4a488ce918724e446148a9925222a2453c91d114d229649a88a49147246445148a1924a228244ec9311139236638d8bcc80ff245403f4899922a226244bc913112d00e60138038805f242c0174861803e2182021c027008500860418031004101fe486807e802b005403f4013802601fa008c01100fd00764bb801c91af259c00e48d592b60072469c97f003923464bd801c919f260c00e48c392e60072454c9630039229e4ab801c914b25bc00e48a392a60072450c95f003922764b5801c9133253c00e4897929a007203ac075003901ce039801c807f00fc00e403d807a007201cc039003900be017801c90c3242400e407780ee007201dc03b00390136430804c90672184419406d913a01b2446c89d11191ffe44e87fe8fb7230c3ed47c391861f0a004c8c300111fb646e87ec8f8323743e0488b91ba222a406c8dd10191fee46e87fa8feb23743fa47d391ba1f4a2bcc8ef0af1224e477889890e723bc439482391de208a405c8ef10151fce47787f28fdf23b43f7485791da215a410c8ed104120a64728828912323d4469488991ea224a425c8f51095202647f88088fcf23fc3f347df91fe1f7a431c8ff112107e643181f890a3218c428409f9142027a43cc8a1112d21de4508888888f233c2234223919e088a0afc8cf02bd1b7646d86dc9057236436e482991aa1b72404c8d10db9201e46b86dc8af322942bc47ef914615e23f6c8a70af11fa64548578888f21e4223441b90ee106a111c82b044507e641481f882bf20240af47e7900e057a04fc7ef013d1f7e3f6809e80db1fa403647db8fce01b2026c7df00991f663ec804c8f871f6c02640098f8600223e0c7c100112a9e2c58765154d137e3a184de956b1c1c55a4b398cba2ce2606c7651831301e2678c06980b1c1460e4a9580662a52573c6f715cd2a3e01a8a8e966b1d9459a4bfb8e06301236ac6f70da90a7e134829e966f195c59b4b198ade) (ReplayFast.packedGroup 6 0xb4046c523094501c604680710ad51fee3a682b91b2e237c570878d0cc619743c88b931632094c47088810a5614745098a2d12e2269426784770ff622424cdca491496266c6868a23057228542f0872911c2239c49e89ab135224ec4ba874d0a5614745208a2f0a6e14e40af8a390e3226ac49e852f16ca2d9c37484c30772148c670c49b0ac22d8e1ca824c9337292415c8a150bc21ca446f8ae111022384044874d04a62c644f9899b1736288a4cdc74d0f1a195458c89f30f220cc44448a15127a26ac4d4893b12ea292416584cf1b5212dc25a8891072e0e641d084431472357c520860319c2026428e84eb145d01be1658b630a5e369c0378a4f133626bc4a08533153a28c2037c74d0572365c46f8ae100de36843c786550cba28f46cf8b25144d01be0378dae99cf1d5c6734daf8a5e266e2918da507262d9424d892d133636ba037c52f0a6601ba4cfc037006612e2040c08113391f463e8802080df0ae46cb88e1163e094c165806e8a3b1d6428e406f8a4601bc5b28d1f1262267c6d7c6e916cd369e5258d0d1b4a288a6a4c56f1121343649e89ab059614cc6d34b6387821d346a48b6312fa26c45278d990572177447388df0f962b843c88b190f1a0c9c198832f13ee197433187e50fa6204c01082bd1a1a05425b1cdaf16c636945124b639b5e0b2c129874d16c507e617b8173047e070431381f89b6711742b54daf8e9a0ae46cb88df15c21e345c986550cba36ba5b1c9af1282148c5b18a9d146211dc6568a3b1b63362c68f864f0dd22ba43c14daf8a4636ac4d14dad8dd212726d5c3931a3e15ec2f38b5d19821b8c0b085c29a931d345248a4b135624f415c8dab0f22240c47187290b9a175c51c852307263524251864f0ca202ec02d4dab927a26ac193832d13e60af41b1831d15d22ffc235856a964b15ec5924da9927a26ac23b8da7953a28ba6cec4cf1a5d357e38d85830eae172c0cf819d0c76185c0f081ff0a46357a5ccc52f0572292c2ee874d0a6628cc5cc878f0cb2291460fc7630906143c27c8563080e10041264b998a6628cc2978b1f04a60c9c196878b13ee0af428780ef0ac602a422e8d9d04ed26ce6cc88df15c2220452580890e9a1e4458c878d172627dc32a865d0cc60af44d98b99144d26ce4fb8a3d0e3626c4197897d06621f6c3fe8a450b0628645278089099e34bc1cb85cb033e06744d9894501de03b405880d111a633cc242838f183d369629184811a3d368e2998d9b145d36862978327065a27dc15e8d9f169a289a6cfc5331b3628ca6cec6ad05ea08ec1af4d9b8a1e120c68f4d99949e292c15c8d978bba1ca26cac5a70dae12d2206c26908190bf617e8d938c5e1dca6c8c32f06621d343e28c9f118a0bf433a862b0ee5363e0c58c8c9b1b15cc0c285a89b17179c6a44cff82de33fa6c4c5750f8135ee1cc8d7a9b0f120424d4d85812203226c1c2150375360645b888909d61b5c3064d7f8eae357a692c15d1a4934e6129850509b22fb416980a91a7134ee3ee882705f6094c69d42718afa120c3b1849d09361bcc058826904e1356653186591ab1298653083e89adf298413b4d3b957234ec6b74bd18ce20e7c5e88b2e9afb0e4c24f4d7b88f212d26bcc48313d6288438887630afa1bcc135826911ae09c44868a749aef08fc31786a69aeb008c012827a8e7317342e98d6d0e7135ce2ef86a49ae3221425e4cfd837e195433281c9104e1f744d28cfd134135be16a8171039135b6386871113dd0ea61b983a88bd71c342f54d2984a60bdc69445198a3213e26b5c6330b2d2bf657e83e89ad3124413586f297531c745d44d678bc615ec32285988c4b118431286a49acb09a42c586f2993b139420884ea8ff70cc419787e50ff6353469784b706e63274002857899db0ea425e4641815209e40b78cec8a33051c280440d83320a9a037c4830eb214645f2849b093a2dcc27c80a9024e028c0888379083e09dc03d806f05ea103432087849ac705c405682789abb094c6ae4d6193e6348c5114b258bce2c925a6c71d01aa2d345e44d5f8c761e126aec2f91895356e5318d59904607226abc17104f1355631d859c9aa7327425b4d5185aa06fc60a4d4f85fa1dcc0f682d09a9b0cc41978a62995f0964657498b9316004400a8013114d242648486f287df0fbc2714d4b91c2237c4258ae105a613643c84d498af62ca26a3c84b012d3516240849e9a870af46a0c0d50e3a0aa269fc5cd0b3134f609b809901f934ee09c8d18812f024c04b82d5112208646924ad584a60bec1f4877308322b5469b811f02460b4c69cc2771072213269bc50b0f86226a69ac013114534ce00988d09a631cdc567870f13d52b561298ad49a5f12ec25a809b018d34b6048847b096d34ae3338a3a9a5305cc13d4d278e3a03541548abf054a09a4135849b06ee00f24b3c763090626bc4a08d210afa259c05d80b109363054468839503aa016a692c6010391348e38e8bc69a43120c24e4d1f8726126a68ecbe1197a29ce0b88a729a370e3c24d4d1984a632f413b87c30126201407e4d17963e33a256accbd03da2b5441a4b0f8a762c3a68ac443096932c65a28cb09a27072416a4a9d8eb214643bf878309062a72688c9df0cba276a687c9dd0cb2277a686c23b06cd342e2be85989a131d342f685e5149628f45d1c65d0316))) (q (q (ReplayFast.packedGroup 6 0x2bec3b986210c46166452185f50e3609c245ac78d17261954521863f12cd065e0cb881185f61d341298835107a2b4c57088fb11d61e443c68b9307d21dcc17e8d970caa198c52186210c5a24fc4bc89ad0afa327c284811f1aa228c20cbc2fb0e9a094c65b827701521fac0cb8791120624044718afb1096365c1f4877305a20b4c4bc89ad146214146ae85070c42188c0df80f909ba12742518a431a3a20a437686e9090a0e542b8861d0c2e28ec345840a832f094c17d8277157205c465e8cb70e9a065c481890111c62bec6cb83e90ee626b45188d5d0a0e1f543e188210fee14ae6a380ac832f0cbc1968ab902e232f412982fb04ee1d343c68b930cba198c2958477116a20440cb89ab1a9a00dc0198979097a2e5c6cb49ab810602144d685dd1b2e24c656b81ba916b1fcc41181c90e760b54426884f105221e42bc837509d51cee07c80f3015914ae55c8171197a094c17d8277146214ac6cb8d5d15f914ae19783310e9a28c44b4899d1b2e3534470884b19e107e652481f90a56288a302c2bd19b114ae15c82fb04a6120429582770152111e24e849f0a0a0e4c1f48a1511ee178422341f985720bec3a682530a562ae413b81f902de02a43c887eb1206240451788e315f611dc55b877310521734310856d0b3114ae15c874d106a20f457088fb11d61e341f48ab70caa14142f085d7142a36ac51c41f985720bec4d4893b12ea094c55c827702de02a43f58a2f03f228541c984a3093e141437683e90b3623dc2e6844791c62ada0fcc47705721d342f084cf156e238446f8afb11022b841f484b50f1a048c28383a1073a3642040c06f010227344e481f90a5e24644c3874d04a614ac56789c713761964196878f12062e84302829505621cdc38784471381181648c89870a5e2d940608605153a2702302c52f088f14cc4e185130ac907e64e48919130e14ac4e38b93120620e43a6825305962b3c4dd832d03f2270438787370562111a0fccacf137624644c3852b138e2e4c4818ba103f20a5415887370e1a271465684771816270a0fcc98701820b24076860500850206037808103f1147615882b31a61111e2238af88103020428e8a4a87b70b242b285690e76109c1ed844b04991fae241850f093914763a68acf133627dc51e832d05662e8a040c0810a3914fe3f5853e82bf057c5c58a2c82bf1d5c29587830a2624c2040cacf00e2020415882b31a6214cc4d54081933614bc5b28acf00e2094c45a89031202241441c8ba1196e02040af832d052a3234060818b126a287c54ecc2716cd057e6d08a9d159e01c43a689f112b227a44c689eb1356177c57c85370a7217940af89ee81032e843a6853d0a7614cc04087fb13560cb414a8c8d006612bc061818703061f946c48828916b36842978acf00e22d142998b590cb2118c49088b513d52d664f88a2108c62be432e85e5146d2d163fd865908c626ae67c89ec8a3b094c56789f3065a0acc56789f30a5e2d9449e89ab0a56290428e8b67145e1ba436f85330e66288c2e685e5098628e41cb856f0cce2f724d9c5290f051cd62b2856b089a0932223c523090232d20fcc06f136607e43a68acf13ee0cb41598cb31a1228f4386873283f3368439a80711816240c5ce8907120a24046d08a9d1336111c466884b0e9a094c5678b590cb207e45a28cb30ba632b42b78b831b1a25644f4891f131a27b45e88cd7031218940af87d919720cc417c82d2968b2d1450f444792062404482899b173a2e846d08a9d0e422b3c3a6825316b219645ad832d056632cc14a8c8d106e28444d0896d1456030c062844696b727a44f785df175d2d663a68b58888f061c0c18ccb088e299239ac74d180e2b2c2f2873496b328dc65989f095971e345c9865d146d2a7603885f10e661b8436f8b5b16ce14a45ac49b3949626cc5a28a229367094c1658da9127a26ac3a6852b148232b451c899b8e1a2b2a037c06f1232261c4e6899b136614bc54e88b5138126ce4e589c9137e176c044874d19a626cc5cd89c09367272c4e489bf0bb624644c384cf0e4e237c5708b930a56271a4cdc06f139a266c4d98a9d9232261c4e685330a3a270a4cdc99b136736944e0499b8e9a094c16586048a5b0cc429646059232261c2918a9d0a56270c4e38477195a36c44e2406f80de0224129899b0c0a293c6cc89b30572238447388df0a5e233441f8ae11732289c5cd85650ad227dc213832d052a323412680c10316112c51e8719099518166cf86049b73021c04286ac9b6f1d341978db58cca1e3a45ac8b516ca2c163278b049b670af41b14daf88ba159a6cfc52f197f148c2b247fb9b3e28b449c851c8c0b1fec50b8605197e28926d3c2b3173627d265fc5df135e25042958a430cb22e4c48288cd135e250429188b50c4236cc35248b58a46120465f46058ff6285c2ef89ad12f226bc4a0893f0e9a094c295851d148628c45c9865908ee240c4808905120e20a44258889199623340fc85770c4a111c45a8c9f0faa1ee407c860505ad22d612982f901e60b54302c60509d5111e22f839d07e6111a3fdc0890ff622d46d0c0711b3f14ac6afc57d0c7600ac016859c916b1d3415c8d9711be2b845c98a211736301a3fdc0710e9a0ae46cb88df15c21e3432e8b930ff600ac0168939126a33ec2c1859c80e301c445a4d0d8052) (ReplayFast.packedGroup 6 0x240c1b9419783f226a449d897505f61d34129819711ee23c441c8ad315c22ae413b8cbd05a20b4c3c78b1502e202a4049813b04361f9403687c10fd6209c51781c909c233da0cbc9a912760bec3a683e915aa14cc69c8a2280cf0bec3a682530a16065c3c88903120220e457d884b1aea0fa43b982fd05a20b4c3168623023e06c403382b30d46047c0d887d5173a1d3412983ef1a6e174c32e8d8d09a506c63a6805d00be01842958cb313363342033c83904a60bec13b8ab902e2047c6ba8066832f142c0cb874d11e22b843c6865d065a0fba0cbc19705620cbc19682fb0e9a094c1f4877305fa18b431186a3113614ac0d8850912d61f743ea8663104e1e3439c83ef120624045ce884b1b1a072416a84d381f213743dc8571105106c6196874d05f61dcc311862d05fa0fa40cb832f066214ac44d86a305621d341298d370246047c39c83ef0cba1e34481890110722e74425827b1b1a0b540d88d5a87df35b45a141b1835a05c40d887210e9a094c331878d1206240448288851096233416a86ad0392117c21b88270ffe22342698d2f0a39065e197832d06620bec3a682530d46226c295819711ee23c441c8ad310c62b8455c8277197a1e345c981710cc6298c41181c905aa046c04987d719e21ef42838cb907dd14ae567898c832f1d3417d87730c4618b41f482fd065a226c3518253032e327c3e187dd0cc61fdc413878d1206240441c8ab904ee05c4295489b959e247a351cacf12b1065e197832d06621d341298d5d023e20ec41a87cb15a62b8416a878d0cba198c35186a1113607244138825032e01b244dc17102ae06d2285c2fb0e9a094c4ba893b13520eac3c8890312022bec42583e90ee6353c16882d30a1607e615981f88a17047c20c87dd117e1f6441c8253157218c40b8860119ae34da1d5c32d03f32b3c4f940978102025c0fc83ab135e14bc285889b05620acc4fa88fb0a6628946d38b4d0e3a2f2406a8043068e0d14246848b099623441d7801291f707e41d5852f05f61d341298a3111f623c45698ae105a61e3c07886591486241e3b18aea91f728c417d874d0ee6188c4088a429137142c0fc83ab135a25e449f82fb0e9a094c44d85370a72136447b88f110722b4c5708ab9197a0b446db878f02e2356226cc5390a6e0bec3a6825307d20bf426c85070a120b4c3eb885114c6241c6db489b83f20eac17d82531462226c47b8839116b09dc05487ea913707e41d589ad127e1d3456a450b83f20eac2978327065a27d428582b1169a289429981f90756226c47c88cd0f1614bc518850f0ac611744088d9b1486285c3118d72913726b44bc893f05f61d3444d450b83f20eac4d68979127e0bec3a6850b107a23ec44dc3e90ee60bf4311889b146214dc4b5489b948614bc408cd9b183d142e1d5832d13ea14bc17d850b0a66348c512450b84a609dc05487eb1461111e3e18c9f113614dc28543ab85f61d3412982b90bba365c47088e711be2bec58f884b119a2b841f4877305fa35d413a8db71aba1884316862302e20eac16882d30f1e352c09d865d1a3233f44ce43ab9aba094c17d8d750e9a1e2c6dc87d51a76208426c8d1286e70b442fe878e83f3292415c89a912760bec3a6825303f20dcc41a883d15a623ec16983e909b22b521b9ca4905720bec129827701520ae43f58a2f0a66288c240844683f30ae449e852f065a27cc0fc883d11d62adc2e685e10bae285451c8da30e3615ec51183b30996130c2e38b8d01b2122c01e41f98572094c17d827701520cb429787eb145e14cc6b0409781020bec3a6825303f2025c1b987911206240441c88e315f6212c1f4877305fa0b4416986210c5a188c1d582b9056626bc5128a4313ea369c2be80430c0a02a413d816f15850eae08f825305f635d455c82771b2e05c44d680678faa1f0c41087f70392019c39d8d1886e70c9c196837305620ae44a089af144a27d46d3871d01aa010c15482a50de209a413584c9075600f21b9c2fb04a6204413b80a906e6240c48088e315f6365c1f48a25111714145f6437384a60bec408827701521d343c68373135a26646cb88e109022bec24e850507d10dce32e8655065a0dcc51289f514762c942bcc08917350dce331865d197a094c65b832f065a0bec3a685dd1b2e23844738afb0f960fa43b98d5d0c5a1a8c3ec8c9f032f204c0188150812f02040fc82fb0e9a094c0cb82b9056624fc4bc89ad012e1e44481890115f6212c1f4877305fa0b44169862d023e1f5c3ea87f91a6e221423b80f701f220a4063815d097a0dcc3dc4097832e0ae44d68979127e0bec3a682cb012e20d441e8ae111f61e345c983e90ee60bf432a866314861414310896b12ce28c204bc327032e0ae44d68979135e24fc15882fb0e9a094c16588b5146211dc2bc8903120224144148afb109623342b683e90ee60bf428385090c4225ac3ea87c30cc620843fb888b04f602b40028096911705bc0d881ad0b3a1ab41c9845f142d15e623b832f06621d343c68b930cba198c3f2888b0af202a407780e9008603041e084d3096e220c57d83e905fa25aa2bccd4d05f61d341298d2904f605c44b583e911ee23c441488630af20dd4271496b8a0e142464f48b585720acc4fa82b10fd6120c28780a9017602c424d827b02de366c1c7839511a225ac2c088b51202)) (q (ReplayFast.packedGroup 6 0x11bc57442718a5e0cb41938270859b0cb419382f50a5e09c665f82cc812f0ae4040874d04a6025c4d8852304e20bdc1ed427185ea0f6a04bc081012e0ae4196832701021d3412982cb059e0bdc4a289f7057a0d9c10283250a4a02ec2b5856504e21fac074846901a2157217bc5231a1a01c458086e90ef233ac24e8903015204b43c682770caa20f447587290b9a1b14361820508de016a167c32d064e0f0c166cdb313ed07e612586c682bf11c4566409785720c9c17a82f905ee0b3c166815f07de025c47187290bc2175c193815f086a106c0fc85230a4a2ed44a28a3d1432207c6c541f987b607e220dc74d0caa1e3448084371b02106c1f88c9e886f0f0c51e86771489106e1f98d8087df250c1e1c52307b5057e4be852302bb1e1c0a8c3650d7e15aa04bc74d12061e3444a82cf05ee0be417a82b9065e0cc404b8cc30e5217842eb8435088e327c3e28c9d111e11dc2684097865a0bd43a689030f1a225416782f705f20ae412988e1163e025c0a88d4d193e1fcc64e847f08fa02b46ab87bc82a31954338866d087e13ac27384770a0a10dc1e0808907b6136204bc8e1163e0cb417a874d12061e3417c82b904a6134c04b8d4d112614340a8815f02ba0f6c32089f682bf0bd427041518d3e0bdc197833100da20c412182f9193e238458f874d12060bd415c832d04a6025c0af815d015209e40b88151099e0fba0a8c74d12061e34333832f06621f9440987db0ffa237c44088e70f9623841968d2f0a1614b43e085e108f6054444883c7078617e4301841a8a170cb400384791aa5057e3ed87fd0f8a231446f88810f1a1a7c33a815f07560e846ce44d38e9a1e3432a82f5065a0cc4338866d0886134c270c32d086a0f040af808909b327dc5cd8a2689a70be415c825309a6133c04b843689a7237c44088e1163e34bc25a87f90ffa11ec23c87f31ac60022223c6550cda10fc667843783f2268c6d58996886b025c1f7c3ab07b719143c343ab9466366c50c41f9947a36ac50c415f80e2057a0aec0970fd6127451986e90f05025e291850f1465020604080671392025c0ae41ad952e09da0aec951122e261417d874d04a606b44e5815d07b624046db878f162a195432c865d138e27140fc88f711e220e456982d105a604ec3ed806d0fee209c10d827b0126046c056421b82a607a40e441f98e1a160c4a88917130a0bec3a6877309b218844e184830ec61794484415d922e261417d874d04a605743c841ad92a2245c4c282fb0e9a094c0d687911b6e1e3c58a852f07b6196432e88e1138e27140fc88f711e220e456982d105a603c409d87e5101a086c648871b178e270429989071385086e13a815303d205d20fcc951122e261417d874d0ee6136435089c3156e366c0fc8c90835b0bec129815d9206240441c8afb10960fa43b982fd05a20b4c316811f0f861f7469b87f7101e1374414815d02ea1cec13d4097865a26ec56789cb012e14bc19689bb064e272417d874d035a0ac45a689c10a66270c4e4821b0ee623dc4718d9b03f1086e4e486231022271a0d6c2fb04a606b44a88917130a0bec3a683e90ee60bf431684471aba142441e89c311d6366c55b85db137d031e0aa8174812f272c4e4809705620cb44dd83270e9a031c47b88f111c62b843c68b930caa19744e389c503f224644c3821b1b161494290863f00b507e604489bf1736176c0fc89c0843724641388dab138226fc2ed81f9899e1c9a063c9cb1392025c158832d13760c9c48c82fb0e9a094c16583e90ee60bf428286210c5a188c4e381f90f1a240c13889c1018e20e410d40c78e9a1e3448288cd1202222448188e3110a0cbc196833112a2245c4c285090fae1fe44178241018e25aa138c4811a4d031e23b82710e4a1ab421b8435097a13ac07c80c684e31c9c56085db138a362c4df421b8afa141448b8985138634dc1388d9b02461c6c2fa8cc504f507e6282832d13760c9c4a88917130a0b2c32e8663138a25ac38d82711385025e17d8253012e06b647b883911c609d455b8a5d02de17342ed89c5137e065e2bd8b1a812f254448b898505f61d3412983e90ee60bf43108623138e15f404b878d120620e44718275156e05bc69f40978c5a198c3508c9f156e2a5c6ae40678102025c0338197035a07e4159874d11360eac10d83ee87571a8c3a683db12020eac3c743db85f61d341298afb10960fa43b982fd09b20b4c316811f1a6d0eae32e83ee83f30f6c1d581f887b71c8441b43ab8e9a086c4cd89a086e705bc3e7421b8ba619746378db883f30bec3a6825303f2086c47b88f110722e845698ae1157232f416882d31b6e1e3c0b8813b0cb20724413806d00660a54351421b85f61d341f48ad50a66136469c896483f31d3429b8b15124e2b520d6c19700ce07e419682b10f1614bc17d82530e720dcc47b88f910722334658853304361fac28780a904f606b46d786ac86e714bc1f482bf8a0a15920fcc067065a065c17d825303f223dc41c827701521fac10d85331961086e56789ec83f30cb429586a311361e2c197852f05f61d3412983e90ee60bf4310862d0c46111c2848d5d023e20ec41a88b115a60b540fc853b1a9a208c0e4815d02ae202425685af07dd07e61968327059607e438783db14fd07e650e89eb057e35e20cbc0670756065a0d8c74d109a) (q (ReplayFast.packedGroup 6 0x24a400e862110da1dc43b98505060612a4331821f14c61f5c2838ae711392a7615a88fd156e237c41f8ae111ce22c44708afb0f621d041288703122600b4007800d003e002c015818b05262e0c19988c30afa167431086330ee21dcc00e83030602197410b878d0b5a105427048fd805a00ac2e685d716bd04fe3818335052a04fc3c8488f812603ea436c3011b2512a62ed87b10e821c0c489890b003e1e3455186a502820ccc22f84610fc501be007800d001623444538949003a1ed4037413780160034007813715390b162408bf0826f249403f8921026e247425482c5128112a6490807f026e24744a48aaf0f621d3419682590e06244c48584a90e56238446f88e315f6212c570883f15462c6458a82950526087c09f806d104e1ec43a68259065a353c381883d0052003c006800b00560a1c17a88a30ee60b440c181b1039112a6381802d005612a446f87290b9a2fc4376859a89531d3419682590e06003c006800b15c220fc58c8295052614bc25480c111ae1204263871910da229209bc9490e9a0cb412c87031226242c007800d003e002c17d888f07c623443d888fd026e09dc41a883915c220fc56988f715462c6458a8295043e0b4c6a783e90ee604fc3f08419023e1f5209bc2fb0e9a0cb412c87031226242c1e183e916de23dc4788ba115c22b4c14a8b19162a0b4c04881370952326a1e1c505078523f63d882fb0e9a0cb412c87031226007c632872b11c22bec58f884b07d2353c6a58d5d0e6f106469b43e3859200b4014849f0dc61cda03fcaf900fe002c1f18af912ce23f24b9c847052d23f63d3871512e623f203fc34b069a153c03f4af987c62fc4579c6e30dd21e92573c48317c92b56161828490ab1f0c42a830494ef155c27c43e387c6259c1a685510f5226be3718bf0935715443d442c5907a00a401582c492cf1ba45f84919869a1ea21f1c92107c61a1c11886910d2a24644b3847517e1259e49c8051005a00a402989af0dda26ac4b38652935726ac007800b001a229400e802d0056167c53b88d30a461dfa566c7b70e522ab640488de935f01440168053005634344d74a9d9a1a234a549c70703160adc5838d9692331a443438051005a014c015891887c72484028802d001a014c015807f0d0a116c22c844f0d261a3c0f183e312331b9c3aa89ae87c7003c006800b003a22941f18939135624621f1c02d004e003c006800b0b9a17441f14919801e002c00688a50ade1954016802b12321ea43708aad0b35246632a832712321c1c0c58a9d15252b0e1a1830d05d52abe41e82b1056a2a5a556c00f001600344528707005a009c451818b0b5222cc4238a9d05260c9c3d4870b07c217d254ec83d05620acc54bcae7123929de2e68707001e00340058743132e228a162c2c50509299e3528727078a169a4d5c00f001a002c12c89ab068622824d7c6530b3926ae41e800f001a002c12c8251114224744d1c30705d5265e32b856f15e5261e115808a92cf148c250494599f61672493c5450f51245e17d8c64922300b40158c4492130ccc10f8aa0920f077430b48fd8052009c07343e387c622a247dc6330b3922fe343868500fd226e2a8807e912717042e386830341223e1588029004e03ba446c3a10fff15bc3ff486d8316228a431c4530a0120f63788bf090630c843c187870dd6082c14048118e0a2dea3ffc65714cd1f3e31f863d00b51ce60c58571052e030c3e047258e0a12e45df85aa8d7b21b41e846a387460e9453246a186420c8c02d46418f021dfc2cc8131122114b623883e68a3b0bb40ff82f2842f1a9456e8728838f085c0ab81c68a1b1d841a882ea8a17160c66f44e1806e1f5c26844d98d261eba269c5850b0e230a268c441088f05045314437852a087414b43ab893a2abc24f42cd990a2ab20a8c56f14ed025e00980150075010e04082cb012e1dac0a88071065a0c9c166804313e90b3615c8081012e054417d832d04a60eac04482cd11ee20e44718277086a02a40ae89e8859b1d3417d87730c420ae4165876b065a10dc41e88eb086a27a416682bd181203bc104843f825a0c9221bc3e905f6141415c825304ee02a424e8481090e159407780e7057a25ca1d5c08100e20bec12983ab11ee20e455c827702de02a40af441b82620c920afc5ef02be0e4c01384a30b3e149440f43ef8a6e2cba1d5c08108e20fa4071c5050ad5037e1c98d1f09461b8c37880e301be0aa20a8c081012e0cb419383ab07de106c21b843511c22bec58f83e90a0a054221bcdb313e910d62f08ab688370ac41b1415184a60bec19383c302a22ae413b816f01521274376859906ca1b042b543ef9b6627a21e1c029005a128a1d5c5ef08e201c40af802702a21b2c2b5824b0a4a148402d42f988d22d3a166ca171422175c55b415180e2207c2928150812f0cb40408097059a2b3c4fb42cd85f2148c686807105990be60388d0d0a462dc43c386df0e661af42b542f7872a269a167c08701060f4c4ca4043857a0d9c1028325026204b42b580ef08e2010a0aec2bd01dd025e1938081012e25044d78a4f0a460574166cae904e311bc2b540978102025c29782b9059a09c416782f70e5217842eb8a19075628f429988fd144d0bde19689f70a5e0ae412988e1163e09dc05487eb146614cc6918a26859f148c68680710ac2) (ReplayFast.packedGroup 6 0x1d2c2998790803f13e422d8614801f0af4006c0d51615002e016800f001a002c015801f07c6234468688d30f6e24f45a2800f001a002c1f188d1003e343446987b7127a01fc3d8894906921c5c016802b004e16742cd86b112ce1e9a00fc07f003e2b3c4a0401f80fe003c006800b003e3434469815f0c19007e014802d0056007c49a8b5d00fe1c6c41e804f0b6e0a9c15e807e805300b4015801f126a15ec2ce8b5d0bc601fc38d8721107a00a437986d1124a01443b587550ef2252414386f700dd0146016802b003e24d42bd859d16ba178c41e8051001e0034029800b11a6194c0af8a811291013e016802b003e24d42bd859d16ba179c2f1807f0e360144007800d00a6002c374804f022a0f0c0f088d30ca6057c30f89490f5e31d4278840a8787007c49a857b005600b45ae85e7022a1ba402789250bc601fc38d8721107a00a43b583c312921bdc037828500fe0aec037411580fe1c6c41e800f00fa067c2e582af097e0eea027c04f005a00ac00f89350af616745ae85e3107a014402982ed022a013c41e82f3003e24d4007800d001601fc38d8d5f03ba234c0af89490787226c3d7415f82be00b4015801f126a15ec2ce8621001e003400588a3152e23f45ad88f3156d013e0af802d0056007c49a857b0b3a18845ae85e300fe1c6c007800d0016228c54b88fd107a22fc37983c309e61ebc4a486f716b61ca44708afb009e23946af877311a523960288053022b0c34329404f8016013c2418114917f0144027805300161b4408a87590ec6194a368c05100a61d943ad865289e70034005800f107a00a40158287114e057c016801f126a15ec2ce862116ba178c00e807f0e36228c54b88fd00a21ba41e187af12921bdc5ad80670daa228447088e711be0bac57d88cd15c21dcc4698d5f128a078c352821116410f0e027800b09e632020afc00f001a002c03f801f126a00ac0168b5d0bc620f401482f5050e229c2bd859d02be230c6af88d305f6228419e876505d601440ee808b03530af41af415f80a2014c2fb8d0d0ca5009e37386e100fe20f400687a70f5222fc343814b03460aba00fc6f9001e003400588a3152e23f403f872911ce237c4588ae10352007c2b686e10afa16a449c8027064e0d245e78948804f060403f883d1221007e007800d0016228c47e86f9152e2d7c453872911ce22c40d48d8d004e24f40af88e1116e2bec016802b0b3a166c47d86210c8a17bc49c88d3125215bc3a1877118ca0bec2d385a90c0e0c04181839b073e104400f41a9804e24f40af800d0016003c5af88a70df2228c54b807f005a00ac32a81a90b3a23ec31086451272234c333874318ca0bec4a488a1058b1c5c1a48b848353195403f86e10dce15f449c8667169e25220afc9150052003c006800b00560b1449684cf02be22a2013c9af16b21b4437c800f001a002c4518a971b2e239c45888e115f623f4016802b004e169c2b6856f0b3a230c3108d5f11a60f0c3b8402791ca06a41cb802d004e003c006800b08ba244a368c8e50df2003c006800b11462a5c6cb88e7116223f401680270da2242c0d485a708ba0e5c489c3c507c222a2472c6f9001e003400588a3152e365c47388b1135e23f403f883d11ca1b445ad89490692244c485c9af16b123964d78b5900fe23941a486f9001e003400588a3152e365c47388b1135e23f441e8b6f121606a422e800f001a002c45188fd0df22a5c5af88a71b2e239c458869f0b421c84016802b0b3a166c31085f5122e234c6af89390ade2dea485c8e503521174007800d0016228c47e86f9152e365c47388b100fe0d2446689af0d3e1684390802d0056228448586a704762dc42cd85f516f615bc4618d5f11a6319417a836496f700b401385a7072e0f825b8c07f107a2dbe2b689138b520604488c2bd054d242e3b0800f001a002c3108911186a234a0d4c6f9001e003400588a3152e2d7c4538d9711ce22c446688e1163e23f4016802b042e1ab431089110b3a234c2b686e70b521e040d482f5061a2f8449248e58df2003c006800b11462a5c5af88a71b2e237c57088e71162233434f88fd00fe0a2c489890b005a00ac4a4865d00ce23943c6814116de2c8419b821710be1884036859d088215b42d34b6f8df2003c006800b114623f4016802b043a08f42d486a70ada31125afc07f107a00a401582bb05092a5e41e82b105722a5a5adc00f001a002c3a487411186357c4694b2180fe0a2c489890b15422c843c6814116752d6603f800f001a002c32a86570cba230c4a4875d169f0d243d3460d8692252200fc8b71226242c00f87d90faa208443881c70c1a0fdc3e0825719ad2d362be8d54968b178c5ae48fb805a00ac47d4911801e00340058623122215f44614b258e86352244dc54f11352c1e17a82ec95fb20340ba4af98882169a4a2c02d00562512539c17314e52b9e29d839d09692b4e32c8bce955f237c44088e710de0e8440883cb0a5e36ba490c791162a14fa48ec489113912a63ad878280ff01fc1f18940826f35bc3b9407f826e20f4014802b00fe2474183828680ff248403f8949001e003400588a31a1a12a44694a9d8cda1f82254c7b10e820ad412887031226242c016800f001a007c005802b11fa2adc47088e711be2bec4668ae1107e04fc54e893516ba15ec2f385e30b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x146c28b805a936f133c4db4aad955a29726c7c7550eb228d26c4c20b050d34ce03880151a652e4622b845b172136063b186149af31e9c67882ae9aeb01c449286529ae71c1c559883f1aa61b6414b4d6d8dc21b8c6aa44278aca15a4213824c861f01c41874d3580e2005469a4a6d8df229b262dc14d18b525be37286ef0b8e25bc6b1c2350341358603885210a4a016a6afcd5b14a61d1451a4d5b8e821d2c5194d598c3a185411881e09aaf01c40098011002a22826aac0710726347c2cb859b12be10bc105805a9aa7062c2ec85aa9aa311441bf840a9a9f006c20281e29a9703641574d4784de09b44534d3f8d2a1eba69dc5e30b8534e62f385c29a63075c30b4d098cce2772447c14d1a1104ee27484e30276223a697c34d0696262a694c24b06d1349e03886c50d86092c237892511f61e1a06bc0d700e5349648084629a3b0cb412c829a8197032c0394bbd8e822f6c3818bbc9a33067c2e14d15912224043ca4d1384120baa686c53d0f2204f425e4d098a86262a683c9d304b22742679c0710f5233cc3d24d0380e2004404b4d0181a6131a67ec35719f133ee2ac868f0f4933e634887a699ef01c400980150022234a679c149153d33c611a894499cf036c263494580e225124d7c259135d010e1398042932f174c4cb4b7b8b122dea4b1c6eb12c52e1e37f8b8692531b84494495784d6255a2e4c071024e016a2e2c5c90b8926be38189ae932f1c1c4cb4cdf8e9a352a48bc747122d2a4e2eb8a928d4700dc351408184e60202663c035198d301e3a68c06963b1c1458e4b7b87f62dea587c701161d2cde2ea8b3692c71bbc4b14cd1926633425b8c6f716e10bde32382f685fb1d1c17e4ccb8e9e332a63ac45b18e92e1e2b78b8692531bb44944ca98e8e32a2446c5d111192d9e3338b6695871d8456140278e02009a015c7010055111e043844687df1d2c1f744d1806e134266cc7191a0531e62c38c7896331d3458c49578e3a255a609c74d18250d4e3b0835296bf162c5af4c678ec6319a279c68909e51436133850c83db07b46924ca78afe329a66bc22d1a0d31de2288c768ef3058c3bc44d38b06134a66ac0710026004400a88a496a32d44669c07100220054009892c964701c4591494580262512254c30d0951333e1c984a0998b096414b4cb9865a323265ac181191932ce13686f298df08546374cb18e2e099c1a882a695a3097c38e80d515a132b600c8110960f0c9c5834ca985f61dca64dc7130ec21bca0f9c1f303e206d20b4c169034125ce4b988b2835f06bc1e94c9981aa2c9a64ac1df0c2d32261a187a6990f094414b4c7f80360eea63bc37f077918d631a877e98df19943564c5788ee14cc4084c538a12141c3eb4c0587423012622c791186b04f425b4c21855232641524c1f8e2e0d243d44c1d8cca0ccc5514c0d888a3452587c88115c22c3a605c6731545300621c84450d492ffe37b87b50bb61c9a5f8c1e10c3d0e0e1c183bc966f1be42678c21166d2f9608782f08d9b2c7c57d830304fa1b346294bd1821e1402573c2551aad1b4e4408ae115ce198c369878c978f121468d4bbf816212725dac0ef01da028406e45c98dc217225d1c71b0de52e662878562971702f424e4b7b8c7a0e3430a8459070901fe389875d00fd2dc63da878c96df279c5058cbb14052d9e37f8bce96bf1d940ef861c96b30a14140812d16b10c3e187831100b52d6e1318581050a0a042cc859b025a10b45acc20d00b52d1e136826f11a92d163708616842b08546da4b218ee21dd431682ff0fa92c7655988811b292c16179812919012c06217813100b52aee23e8cd4921709845eb452995761d6c294892512160c4c3c04ae989d6138c09c811f19292aee3ad87830efe0c544854aab872e0e8453f89ea952f0d2c3d3498f931e004c008801511a929f63db82171aee1a9c312845f195129e62878bec94c311c42b548c1809a230431849af865a118c1498655168d02de05b80bf0225218e241886316e50b3650f89fd0e0e363a005c00b05991a8600586a0812f002c04b496780162c123e7c00b0f9d25360058ce68c83002c32043ab80160eaa4a4c00b1a0125160058cf28aa7002c2a94941801631fa49ec00b190d01d600580749273002c63b4073801601ca01dc00b007501de0058076807b002c01e49358016307201fc00b007d24b6005894c9253002c644481f8016207a492c00b17fd24560058c0c9227002c62b490b80162c72483c00b160123f60058b6691f7002c57448dd80162372479c00b1555016e005805a91cb002c53c489b801629f244cc00b0a46226c3788899160a02ec24e48bf8e9614cc3c6489b8a461bac3bf4831883e102a3bcc1fd03c113c600584f08da30b0c00587790da20c6c03a883111361bac3c082070115226e00588990502080c5ff483180161de436880751062022a41ec89111c21cb23bcc31b05860da2368c2c30016226418d8abb049619145ff87868d630ad437e825118021ca2223c439088d18362c1871b0b9513ce2c187130b9513c632a865d129a229225fc7190b950f8e005803d0076093c128825311aa228438b8bde87870d24627415f94c22ae208ac7650b061a34483407f8d121e9a037c1430225014e2998b9280a31acc2b3404f81b60aba016c53b165d00ae23b8533096d00a623486c2804f) (ReplayFast.packedGroup 6 0x28a4243848511ae1ba4371835306862e143d4868503e71544009406f8902120c50e899912ca24ac37486ed069e238446f8afb15c207cc0378a290e961bdc30582f509a20c9c16c878f162a1e4448586550a72289c3b987750c4210642848617144218ac33787e289a30d3c47088df15c212040f9806f14521bdc30582f5090628743a588e711622bec243848511ae266449586f10dd21bb458d8119062a04a451382f30ee61dd40ef81630c4210645108599181218ac2e68a1f0fae27043338b83170e2d9c3c6818909a12c6e1a788e111be2b8424081f300de28a437b860b05ea120c50e874b15f6121c24288d70de21ba458d82f3121632045138c2b857e1dd258dc6ed1855182e2408a29090e121446b84830de21ba437186ed0c162c6c1758c2b82c6074c4a04b1b943a1d2c193878f0caa2c6c17881450225182e2408483143a28a43a58487090a235c37886e90dc61bb402a860b064e1e3c3c886550a5e358458d82f1028a2b0c19f80129637077c0b38a2116ce29f2305c481090628743a58487090a235c37886e90dc61bb417582ed186607640ef812b01fe28840098ac308b6182a561c4690ac5182e29784570f1a172c3338a1e80df07cc2408487090a235c24186f10dd21b8c037860b1b4e016c1a182eb05da076407f80130d0a153c3d74a7d9a76287a44fc6f1017e0a1a305c34305ea12040f9806f069e239c45888e115f6121c24288d70906287437886e90dc61bb43058315026204a451382f30e8a1dcc0b186210b322e1435b856a8c17235c40f805b1b3e05e40ff8a210b3230240b682f30b9a287c0c08c810df215bc61585a880df1204243848511ae120c37886e90dc61bb402b805905ee250450f816f02c2058c0bd8b051b4a275c17a86b113d60d44157806f05e507ce240834f11ce23344708afb113e121c24288d7090628744cc896512561bc437486e30dda288c0f98ac3144e1d1458d860b18b618843b9877105ea04946d1859b1b4e36a402b863d144236940ec816706860bb40898c8100f604d40a187af0d2e0abc32a85e7181e270453e8a0c9b53194c0ef834305d5369e02a81d31b4b0bac17883550225368e2408487090a235c37886e9072a0d0c17581df03a6194a62dc6e30dd21bc424184870902121446b834f11c2288c0f98ac3144e2c6c50e86ed0b3a16641c98c5a9b3f077c30b8b5f0d1e102a62dca2315f61c8462d85f4992f0c2c184805a98b70d0c3a286f10dd21b8c37685a1192e310417a82eb09b207643d48c5b0025325e5108c9719292c6e0b7816102c605ec4e089d70bba0d0c17582f305ea0c2c08986b102860abc4f54ac383e61bc458d8ac2971b0c54189805a96371204243848511ae1ba40b181d3124a367a305c4810dda2c6a0f9c48114460d3c46f8ae111c222dc57d8487090a235c2418a1d14521d2c37b81f314422e4c32c8bcf171a06fc0b181d30c16368c5134b1b8b9a176c58d460b915e188c26b860a9b4735843748d9f98fa0c543c14d9d87e21f8a63ec6ed00b6259c63e4b8d864e12042418a1d0e961bc437482eb05e60bd40948c4111fa289a0f9c48114521bdc2418a1d0e96288c1a788df15c2239c3e588e115f6227c243848511ae26644b2892b0de21ba437186ed03be2e34193878f162a1e4432a865d0cca14e45538617143e1f8431087cf0c7618f408c8a271aa21dcc5ed85cb0a0e060469f87d503e627025c6c8d703be0bac179891505ea04a408987cf00f601e40a18b5f0d3620c446c859d0b2e27ac0b7817b0b9a1ac44eb490b8dd2241a1a7c90b0b9a12045828a1f0dda1b8c69f85c7090a170c22c83bb171a0d3c607889f090e235c37886e90726362c2cd816305d60bcc4e081291b2e207c5114d3f89021734243848511ae1bb40b089c10bc22c6e58d8a0c971b12044858b05143e173437186ed0b86171c1a088e4869f12044858b05143e1734243848511ae1b8c376819d171a170c1a7890b0b9a1204243848511ae2c1450f8b8d0dda067437185c308b2120c37886e911b234fc0b182eb05e604a40374d3f8de21bb463d8d3e960b12042eb89c09217227c2408487090a235c24186f10dd21b8c39486f70df2303c5148a1f06a223640ce890b160a34fe0688d02960b1ba437186ed0d261ebc22b85ca92170d440ec8d3f160a143226cc6e90dc6153c26c489f8902227c4f582b51216275a44fc481113e275c15c89c0913f0ac42408487090a235c37886e3113e366619e82a6913f0ac40b0889e92170ac4183890a9b2b120437487b10f6a289c4838a229b27074c1754c8b8cf619f40084b01960216242c588a296031d8c6c0861d046219ec69a407180e22c025acc07116b114a6038852896b701c45ad400b80e2002a350c0710d41025e038809692cf01c44b347fb80e21fea3e7c0710f9d2536038894c8c8301c432043ab80e20eaa4a4c0711291154e0388552928301c44a0493d80e224f249cc0711271004e0388012802301c4008401580e2005254fc0711915207e038881e869f01c41a7492580e2249248ac0711229244e0388912920f01c448348fd80e223f247dc07111f5237603888dc94d701c453548f380e223ca472c071153d016e038805a913701c4472485580e2226a0fbc1f710a929c637c85d7031629c43944d9180e225140088015002600fc2e2451b80e2)) (q (ReplayFast.packedGroup 6 0xd1c1a28dca9bbb1bdc37c8a3f0df628a437a8de1002e09ac6ee8de316d637126f1c6f70df628a406c86f5157d378637b86f9147e1bec51486f501aa2afc15e83b71a0a2d044674ddf876e172a6eec26b033e0d146a54ddb867a0bb26ecc8fb0f0d375e3db8a4c9bab08a43634dd3802200544674dd188b6053411b80129b9f0d1c591825f05760d1468182aa9b9b0ee46e5c0131b893726346868b1a05203640687d8953f1f2c0dd45bf8ab6036c1ac807911b216fc54f84cd091a01ca6e3c67f0f5537161db83b9002200fa6e1c19d0b0e004c3498c709b230054008801311ad16c66c88cd30b621bb42664dc194f62bcc37384cd0772334a4a4c19f1292133204bc0970f5536fe2ee89c48aab1d7c2aa40978d0e1a1404b4dbd80b636ee1ca849a9b6709342b14db18b0e161401d4daf8406022a6d5c44b077536966b0849c9b47067c1ab82a69b3f1a4c34a8d029b2b02240764a9f953e122c26643af875e131269fc3510ec21eba655c26504c6233a62cc22701152a763378a9c976f0af458544cb81720a0a262c4c509950c6618c831700b52c162418a7d96e613e4083840100b525062918bf88d431d5462746518df21bf44f745a38ea21d3c4ff449592ce163c09684a289271bac15344658f6e177410b429f8cce2edc5c141f38f061dfc32586a080df170c65585c6801712042418a1d00de27f42498a2703e628a437b8d9508ca002c6cf829f13d60c9c69f8cdf0ca2275a005c481159a288c0f98a291b2a1bdc03789fd0e42121c24288d70de21bb42d1816100160cb44f589c10086275c15d8281190a0c5c4a0400b8902121c24288d70906287403789fd0926289c0f98a290dee365423288df15c2168c0b08181107e2b3451187530de21e4466f8c8d0a5e275c4f582bb05020a14005849518b1168e23288df107e2b844708481159a288c0f98a291b2a1bdc2418a1d00de27f43a986f10dc611d43768b050caa34fc4f58259065a0a4c44885a314f934fe23288df15c212045668a2303e628a46ca86f70926289c2418a1d00de27f43a98721090e121446b86f10dc634fc1938345068e1e446d1801299bf238457d82fb04a6337c1f44d3f91c22bec51482a7057627044eb82fb04a60fa40218cde960b28a437b87211542118c19389eb054e0aec4e0804313ad11962408acd144607cc5148d950dee124c5138483143a01bc4fe8753090a1b8c3768465156e17345828d3f143e170c2e386550d020eec6d288f115c21e346d4c52f1b4f11c42b44da5890207cc5148493144e119455b8481159a288c5828a1f0dda34fc37185cd0b861a0424285c7077607cc5148d950926289c03789fd090e235c6c583930c42166c654817b13ad11962408d9f13d60a7c1a28487090a235c1a38013064e2b3451181f31452365437b8483143a01bc4fe875308ca23c457087911b4714bc62dc4690ad111962408d9f13d60a7c1a28487090a235c1a38013159a288c0f98a291b2a124c513806f13fa11944eb83e90a0a314e234856a88cb12046cf89eb053e0d14243848511ae0d1c00982b1159a288c0f98a291b2a124c5138483143a01bc4fe87530de22f5c17a800b0eea1194071465189020ac4243848511ae1bc40b08650853f12046cf89eb0562121c24288d70de21b8c14f4acd890207cc5148d950926289c03789fd090628744cc89651256316c4b58acd0da925ae37b875311c2237c57d8ae11b6e314c4b586630a6e2dc24b5c33105fa1d4c4b587e11641314e46f8ae11b6e238457d82fd0ea61e4458a85390fc2298c6298b20959b1a7c24081f31452365437b806f13fa0ac45668d758102275a566c6f10902121c24288d7017a227e0bd828483e712042498a27090e121446b86f10dc6227c0f988f711c635d45118c5b159a0ac46cf89eb06920a7e15382a913820ae44eb80bd053d2b363948a5d181e287c1a4819d1221227e3db8acc83e7120444f8d751446367c4f5834903e5367e24082b7138135d62408487090a2ab446b489f8902121c24288d7113e2b365118aad8dd21b8c55686870d0a004c4d5c34d1355227e2408483143a01bc4fe8753090e121446b8475113e0d2c1a4834d13d6004c12c8aad0d261a3c50f84d11441227e62d84810926289c2418a1d00de27f43a98487090a235c23a81f313d6303c12c8acd0dd21b8c55687a908b615440098691113e28842b78a1e83e712042498a270906287403789fd0ea6121c24288d70de207cc3b98ca905ea275c63ec2bb17ad07ce3118a210dd21b8c55687a919fa116c0f94c5b890217744e041db83b6004a58dc5231711124e24084931b2a28a4374831f8a462e243c1831f12cd2ab637486e315e61e9c0a6854f0696004a328c0bd0509124e2408483143a01bc4fe8753090e121446b86e90dc611d4376849302f224943bf817b13ae094c4e082b902c205bc322863b0b22288c51084d1143e170c2e386510dee303c5148a6b06b2034446c46519382288c2ee82b90e52238458f8be105ea1e0a268c6f90ade2ab2249c6e909a2124c322864f0ca218ec6ba878289271ba4376878509261672485c5cb0b86179c1dd44d1863e134244fc6e90dc6182e34a87a689a30c7463e434f869e0c841918c7c869f1bc43748287113e12544b3878480df01bc240834f14461edc51384a98a4612a21a7c4811b2a) (ReplayFast.packedGroup 6 0x15046c84e31971e235446988cf1186007445188a50f66385c5cfcb9f16cd38a63b38a871c5213e2717c76700fa08bc114886317ce2f44280807505b6041c1c68e309c4f00442298bd18ece12445e8488f911e1d643bf488f89fe38d41c98395111e17b4567835b00fa2efe126856a911f120c1c78e3509fe0a8c4478e27177d382e5038a43149e292470589e09c4f375c1c9838f18e613fc2c683270b9a0d14713852f1c8e38442a08e2f1c8a1e442a18903002233546c88b9d003a230c45483a11761391e1a2871b0a8638e2722ca471436293451f8b371451390e5058a531436273c4f28e2d14520ae42678916911f120c1c78e3509fe0a8c4478bbf86b62efc03a4bab863209945d5488f9c6a178c708839507260e3c63984ff0b260a8c19385cd068a389c2978e191bee390c3c8890311c6150470883271c5e1ca42a1888f00220ae44514e438a862b126fbc25f1bed06c65b38a0104a60bec0d88ca89c8329144fb8a3d1976273271fce3b1bea380271ec28105121bac093850096df28045b789bc9c77013c7048a509c33150c56280150022386467b4e398d32334a700ca0714a238044e54dd79bae294c52787b51495343e68789e49c6f28245298a4f139a278c02780669c6b13fc3af84831c3e036a166c9eb059a2702719c319050d38c6107805a9aeb35d44fe4e2f94a2290c50b8a2514762d9c1d08b9f170d38b65238623149913fe03d8be709fd2bde57b89229c57199c3ca4e2997ce0de403b4e279c1a388c5f38e258892158a711c4831c3e13ea684cd0913b538864fc82b513c9387e093849c87af0f5c1504e0d80f6383270ec0110039386e38882670ece1bca70cc7b111a1385e0c5815096a7097c5a94e15891e124403b4e139c261d343a48a029c27282c3a88a469c0f013c7038a509c23013c51d86ff14a1375e6eb8a510f662922093c0a3024d381e3808a2498e731cc50487511489218e247849100e90a8e1518e0d0026218c2c085931c0d2e3e5c789f90e0e28fa707c8e30e51218e1518e0d002608bc11b8b230b02164c60a88629837188c60d4dd78f62375a706c14d028a2dcc27d876317cd218e241801710c6036c093849c90c71b9c4314e0b8c4632a2704c04f0e0627d2703c26d046637b60ec816c972337b45c84e0592fe1d345044e03846e08bc30b4e0180ce27826facc910e512e466fa8a52971f1bfc38189ee89ff05340a284fb89f61ba427f48638dd605b2151c3930545049e093811085470a8c43185930a86120c03d807d06b616040f28ac3159e17d20f2c26900fa01ec00b8c670e360674379816d1722079402a811109f6114422a8b8e90c70a8c03d80170ebe218c08881271a4122ae12988aa9bff1bcc0b68717034d37f62b785a885cf013c1738a249bf7195c5494df98eb223ec3c24df7863237ae15d828085cf013c3828a3a854701f43b3826d1bd6218c24182e70b02164c2f1816d0de60a8c0d34df58e821d245224df185862f5a695cd2b148537ae136876700fa37ac431848305ce2a942c085931be21bca6f9c18b053d2a962c38aa49be31c446f7c1a702d937b63a08743148d37ae13687670b02164c431848307260b9c379816d0b7617d25a5cb4b0f21338602789f50e122892278c4f10cba196426988a497ff0ac415a82ab131d235e03a807300ee34cc3a0869f0f6a0f040278655007e00ec2418de911ae133c5ff88df15c21e34297850f090633826f4c719099137960f88d369bbb2a3c1494dd38dc2100431e8d809a3b05240a182f281bb050c05280dc8c371c0c68e46198c361b9c30c4db18bde2ca2543c491150d26ce194832b14c523f64d988fc87071bb42bd84c9098e115c1c14c0f831219ac2d44acd8a9a1524562c0131ba51bf61a283668df70c84326878081b7120c4318be70a01013e02786fd01b51bde33d867d1a05132e02d8319099519462d38adf0e59036e5628c0f0dee27e46ee80db13e6194437d8acd0dea36c25abc68916ad37762ac855b131d370e379826304ca00fa6e0c57b0342172a6d8cb09098e0ee40698d02958b2b1437b86fd009e27e43288695181e352e2a587aa96af1d743d74af3817a3512562c6f70dfa013c1a589f88f3315ec2e546f981e62b1206dc6fd009e303c37a86f713f2194433f80db1b8e2d5c579834d131e0f0e1dc84c281b71bf40278c0f0dee152c4fc404f87861bec02786f51bba036c37c87990a9e36444a4c3570f4d1e6637a87a48df30d642a887ae87871bec02780db0df2377437a86930d2a36441ac83c30f5116fe2bd85e71aa90f0e6ee86fb009e1be434a86930aa2364206dc04f0df2377437d86f50dd6036c2a785511b220af46d142a1871e0eea06dc04f0df6377437586f90dea036c349869516d6364206dcde50f563772027c6f91bba1bd41e186e70dd21bac6a580db06ae0d643cc8dc11b860a8402740db8f56036c15785bf1291352e373855b0ab21e6c3cb8cd30ab615646a5819f1b621bbc1348ddf0b9536c60cf82af1b62130463c4d4b84d600440cf8d4a9bcb0d246ee46f98df2379437d8a1f1bba379e06a8c27098a313c53d835911c9379637c86fb143e152c6ee4de381aa371615e82a4809f013c6d883570f3237142e54ddf876e00fa06dc0db1b3d36c602782af1a96367c6d88ddf0075013e1ac804e9bc333c42e34dcb8772))) (q (q (ReplayFast.packedGroup 6 0x28a44f282b9099e0bec129872d1a2e23825aac2bd0ad629563608366935f14bc2b240e1854e03841574105928a340c15240d98272040408580d90aa60412488c4570779154e53c8541024e388c06d8be708a20f5e36f8a7e85b3188c3534105872617d41ca84831c76375c63985930b1a17340828a071486293c5288a4913ea020432c862313c2300c5d5855308ba23442a1826300262f9c1eb8e3318f6393c7184105872a0b641ca84831c76375c26a89110632154c2978543020a2f9c4818e0f1c79244671d8dd718e6341c71f84ff192229c45ba88e111ce196457d8b1f119a399c6dc8b548aa70e547118e251b650b6671d8dd71c860c646558df0820b301c0828a0283cb15bc6fd40d9827204040858911072617d438e84890b26163415182d901b200ec13481e517ce38e463d892d0982388a16cc71d135e154c71c82d9055d2446080810b1bae381c151858d0b2604e41c983951bee120c2fa8d0514aa24440f280a109392dd6502808113bd2d563118c41115e196435386a5024a10546f24a71940602044ee49118bea1c6c71c819f1221295638d82bd05510296052803a935f236438d819f00ea09ac15741398a8e1592082cb9314090406085858d054604142f18483072a007c09c8101135e19f4645898f002633546ab8ac519ee34d446882b704b20cb43d88a70827316341ca810b020a178c708859305460404241801f1bee04e44d7cc1519ea396c0ff824b06c904e632a867d1916004c6ab8ac519ee34d44c588d10e8e094c15c82fb0f62010c6758903154104061ca81050ec6151c5b981010d6e159a082c10b0b2616347028b551bfe179c1ca8139020a173463384831c76375c3b186e514aa38fc70088df19222b8441f89af19a638dc24e49af8d1a16d44c78d57135e2b1252ac6e51c762eac52a8cab1b8624b445088d11146235432a82b716ea118a082c5cd18ce120c71d8dd70ec6135437985b3182a33d40df8e351a0e38fc27f8e0111c2237c6488afb163e212c5708e67020a2dcc2978e1f1c8a39746ab4e4581022c644e84e1f9a0e26d450589e51c960bec1f4811f1ce10416082805b1c8a387a71ace3b175638cc05f8111114201d446788a911a623545b987471c6904e66ff85e7072a319c12681389c6b0cb471a401f8ec6007a724c0bb1b49007e203801e9c8b0744123820e9c43096415b8e4496ab0e4c2fa810b1bae1d8c2c6871b09062d547244e05821616342e68e6b1bfe179c6338e3b1bae1d8c24183950632093471f8e0111be2b847108b730a5e381424e4e2198ce04a419281ff182a1a3409c8e1e9c0b341c17a80a9025a0c940ff8c150caa39647028e209cb339640d689e49ce325fc3b98775083234dc31781f513e61ac44ef4e6f9cb228fc5148a1b07422c72736cd5d1a6d39ae3b1810b0b1a0a8c6ff871b1cd60c6412f82bb083e0a9c2db86149cd7375c2418e498de609a41358d05009e23426ffc3930be93416682826904d6228404088a68273151c2b140fd85a204e407e410b8906042a53bc2d505a608640e445578e8e3922085c2a31cd6155c7368b5700f21d7c2c9858d14ee13f420f810b020201cc3098e6f0dca37fa737ce6b0aae1d7c15187a89cdb155c03d875f17ce120c27c4e6b8ebe15145b981270fd539a633c87aa9ccf32dc48d4e6591ce22c46a94e638742354a730c12d06c9041602a810500ea078263cc25913e924b66698c79125906b60d687288143028401d4e378ec6397c2008cf5182a074471b4e5f8c2a08c430e4e5d8b061a3467a8c1503a2396e71b849c9c0b38143c64e599c0a2ee272bc0790d35395650283e913bd2d5e3898b569ca71ebc27c845517cd39460278bb89c9f1b7c373892d18f2158c2a38e4d8a86004a725ca0b14a627944bf8e4985f60b52723c4c9014224d2722c32d14e133d62c581db18290406080810b19ea016a71bc05b03c202d403a4e3189f238c42804cf599ea01ca683cbef1a0d066615482a7007606646814e31828e049a707c2b11c1d38be38e84c89c4f09243634e1f80220442706ce0d0cba196451b4e0d9472199c5204df984ce1c443794dd5845e08a41074d098e32130a5d1c267174531d60eb861c960b1c64379826f04da24d2143c261050d2a064f8862313e505a62c6871318ce2a0434483d702d2172a3d0c2b714e11e7e1f4874393be22bc4ee44ff9bae38da18ac9d11a12118a151c50f05450b6e03d82da85cb22bc50142e3846e375216dc07d06b50b66134826b00ed0a8e19385cd054613fc3b187430b1a164c70182d9071e38341c9839505c60b6c713807711a622a446787411c3e17b45df42db85c6120c3b18e03150e2c145b9807703ae0b6c1728c15041e2de435c85b30d350b8e2418763062a1e8c3d08c1505c61bca18ac4830ec62c145b981d705ca30543cf8b7885b335fc189831505b2016c20f861c911f2b8c5514287861e0a1a3a1c3951bf20e3c15183931c1a13fc3b1858d1c061d0c63a80111152355c19385cd11a61d1c447835b159e387e0088d33009e38d2447ce0d09fe15143a1c4830ec6387c5b944ff911e1d9c27f830d0f0913fe1518593111e38bc3b384ff0b1a0c9c2e6838f09060e4c06d8e29021e0b9446988c311521bcc3a186f50f4238d42f685e50e2238c271ac8cf00ee14bc4688e190f22240c4718727099e) (ReplayFast.packedGroup 6 0x9bc5f24ab195621e3a5ddc39717612eae01e859c971b0c246198c668d7323d435c817e89970b0c2654b47802234ca580c4830a3629f2552c013002a00446c884cf11512a6e1338b46950f380c61c4a839a2605fa493c1810182235e19e8dc4919f0cfc10748a78906143c5c548a589061cc23f3c7e1105a090a3d6c483007a1cc6287849a830b05c412a81850fcd1c2e5878cd08d730824177460b96d604122f6c04f14761c1c4fa45539bfa16b41d08a128a33007445487ad11850b7e2b785aa85bb00fc01d84c48547325c177403d8a1e00f2143c2610de5083e124836481b31d8c06c41d98dca0baa0e9c7130c1506c664b8364807b0e3c01e40db889a116c36340d9891e146400f8e5f002900f615180d90ece120c01e80db150e13e446b81d9036238a45f3826d154a074c03e859305bd076638587a8836303640eb87670546083c184816881b700f415181b101b21d9c241803d050e1dfc06d8ce50a322f4415182dd04da150c00981d905d60e5464b42dd91a6233c3d985ed00390a1e01e848301b21d9c06d82dd050e13e427e8e2911ae2a6c5f382e1154a082403e82df8b1a154a143c0d918d203643b38483007a0b7406d8ce50a020b7c151828705c216342c985e50de605b42a98731044e0d9a2a9cdf91bdd0a1e6728bd100ee0a1c2f6855285bb036c01e848301b21d9c151878505ba38a446b826d1b250b760d882dc8aa701d42f2869718b90b763b38ce50a320a1c13682eb03b23932143cb9119ca2f4429788c317a2233c2e6858d0bca386c45288a3171e37cc46a420f8bda101c03a82870b1a305206dc0db01b2120c16e40db807a120c06c8767054605a406d820f150e29f403a807703ae2cd40d882878bca1a6a107c2a3007a06c406d82a301b21d9c01e84830b1a17942a9841f09ea0bbc0eb81dd00b6022c73087ea81b717b401ec48301b21d9c151803d01b60a1c1078bbb0ece1dfc2a28dd6841f1d9c3c38dd7041e249c3d584f90dca184c175428785460364241803d01b60a1c16ec58d185e107c64b42878ece05a43c3820f150e29f446888d303ae1ec435c88ce841f1d9c0b4820f17a2146403a85451c31083e3b3816909ea0bb4177826f03ba184c0398a831c3105a61368c2281b7164c2c6820f007a036c24180d90ece0a1c15185cd05ba35fc616816904da077c619816c82d31514708852f0ece05a420f84f505de075c724805a82d31d9c5e885191b022c0446888a7119e234c32a816885bb1634107803d01b6120c06c8767050e0a8c2e685451c2230bc20f84f5061e2e342978bab04de099c16e88d1119e234c6488c150e822f725d5cc2f09ea1d9c17981d7175530be3b3850105c21872616c0db1bfd0c3e136830e8d7319e43d786e11829083e06c803d0ece120c53e81d70b1a30542c980db185a083c35c8dfe985b00f406c876709062eee1848a7c977338343c645558d0e389a01ec0d9090600f415187670aaa235c6728501020e2df61ca805a91af1d9c27c84fd083e041c02d455584da074c18482ea807b036c24180d90ece0a1c15185cd1c5214bc6728bd10a3223444538075114a230c01e804f0a8a233c333874917721dfc70c403d807600f415882b5054a23520b4c74105722ee206dc0db0b06120c06c82a302d209b449e85b316f105a606d80d902d20c346bf41698906036c06c81150ece160c5d181690bc60a1c15185cd1bae155429788d7083e13d45be86e505da0bcc0ff8bab8616016a5becdd71c762de413788d1003a233c4698c9109e22df246bce3b17a2360446888cf11a619546488b7c8aab120c06d80d9022a1d9c2c18ba302d2178c2f38a8714fa007446788a911a6075c46b8c1482d30a8c38986890aaa05a22ddcb930cb230ba189c26d0b0e2eec0cd801281b7120c06c8767050e0a8c2c685930bc6036c1ca810d021e041c02d8c41185a1bcc2dd8c6717560c4c3c24c6783a605b25d5cc2d0ece01dc714852f175531063b387130a8a394a616c6e504da30b25d5cdd717222e8c71d85cd0de616ec5dd8bab11a200744618c910cb22ee2616c07500ee01cc71c4bbf94961964529442b916e1822187c1df05e50a1e06c8767054609845df842b0932146c1878c2d050d301e13083071be12f7632a8bb8977f120c5c54bbb9bda004a5d5c8cf1bda2b125bec74117712dbe50884cf143d2d5672f869a9557067c15340d98a1e03623afc65d0b5903661ca80d90be217b42c6875f0906127409386df16851d7e241801f177d049e2418e3101b62f9c03d81268ca302f414445538ec6397c00f8bba83631c2c3af892682732eac719826311a1042e4bf877481b3143c06c87590f0a0e5447d4101998e16aa06cc10b0b9a040409c80d90bde178c5aa84830aa62df40d88a071486285c4e58a3b13ea28941d086670ade0cb412c8bdd05662e2c4f041b183622e2c32841b196fa1c7c7088b8b192237d447088e711be238c57d88b115c22dbc7208aab146e27bc4ed832d03612aae6038b6715560cb452b4aab9906237c57088e711622e1c5b38667065a39bc4f4852f15552df67088a51148e28fc4e78a1b13f228a42b782b7099e0e845be4c079406271c71089f096fb39945be4b5581b20a8c5aa46519c22301c3d88a3d144e273450c89e3148a199c2b784cf05720e843284c079c22282c52989cf1436)) (q (ReplayFast.packedGroup 6 0x1a9a69dc89111c21c9a685c5db0bba26fa5d5c57b1a75242e2bd890a957b17942bd8cf08a330044009803f128a1a7c55e85188c7718ec5d58d0a92931c5c4a44d8984961b123d7c0711b111a5e2f3857b0415051634b81450f5d399656f8a5c9cc727744ef8c4313c52f7e1a586910f552a3e5ef8717131d10ee2ea872711be220447388b110de0e844768d7b10220f2c58e809b018a1b5c21d8a8e8a8b15146f24e5d8b9e175450a4e5b8b0205e42cc478592ce016c3c282090b313966470872a9caf325c1754a9984d22a620e9c34b03a53956346861e9ca70b1c2f54aa99552004a3d9c7b30b75393e22b845b0b81310662082f29c9b08ac11385c28c73075c31c86169c9733c459188e50b85391611b869898bb1d243038c5d179d00ee00a8013007537866f0892c92df0eb44b74cf18b8e33c42e044598b8611642e34e43889615a2489c913160129f664b8362922701642888a7c8def1bdc48986189c8315bc3044bd18ece08bc5e8826d00e938fe37286e103ba245271ec01b198133961238ce4976b0b245da4e378afa075c3e7861c95631ecc3a08ab09c6b146c53e420b8b36082c2cb4e3386861ea23f1c93712e226943f144cd885e194a01dc03f00761332714c70f01aa0b047148d4099671604659422f845e0bc2718c81f0b2d2e7e5cf8b86950f08245434e2996460aaa5d2cba50f1d35be6b787749c2b101c70a85009c4f15f4130817b02d9389602a817d11e5388e2ce803d0b312f7e4a280151a06263c54d8bde988314740f143a38e0a0e8c6204e21942617644e34e1f86aa1ea270bc037006600d43924dff8f221e34193865508d9379e3a3874d14a535ae2be8d6a99fb22b46a94cf9849218cc33e86c497cb0d2c67c48a98022005400988a8900f22ec4034439888a10e435547398ae61ce2590c2fd16410a462ea82908e131c245f24bff9a062ffa369c7010da516c638c85b0853f1d2414f477d8ba61df267dc69f1bcd036620480d896d31d7467e46fb8e2a33ea0f9c6fb124a07ca47ec8fd16d223ea6eec705052a03140618ddc8e731c2439c4b218e8e2c82258c5d709610a4638482908a33013c28c496b8f6e25aa5f2c6d917c92ffe4a28bfe9a1b1c046864d798e2e35e2369c53b0da5085e027821680871e240214c038e9a300a0ccc2bb033117ce2f9873c8fcf02143f345538e0a154a5c6c26d171906b602781ac88cb013c23245b19a0616c214fc6ff053d35ce0c58d72922f013c48b4c65809e3192033c27300cd06362b9818c9b671d746d94baf8e0a2eba5d3c707174d2a1e3b28a86820b01dc08241278932049a3bec7071c2d12563be8494981f15bc6074a7d8eca29f26a9c7071aa525be00d896e936f013c4db4d97809e365a6f6c7631bd92e060278b80984b1bfc6124de78b4237fa06cc58901b131d63b28c7495571c6c55541858ae60612326c64d03f1155e129855691571d1c45546358eae18d2534c71914d10e0e37083829b471c5c6d14d398af634e26a7c54b1bcd33ee3ae8cfa995f1c0c6574ae785722b9a661c04f19851cb6027872c8e57013c3954729809e1ca2393c04f0e4d2f463b38bd082d31d940b4430f8eca0c3a5a9c2bb16a52b362a58acc913f098c44f4d4780fa353a17bc57b05ed20c61308d4686f30de44184071841a01c2685c63b1a150636330818d0b51387632f8a629b671c5c6d9466b8cd606446fe4e1b812629da70cc2770ea220d2085c2f502152d6e0bd8b5a9c1f397c3bc861c9c1b1b2c36486390d3936ce3d2868f1b653816525865d14a5380e03d8e56930716044c14dff9c1a195c5234dcf8026387235ec6bd0b4d2956224841d049917ce2f98089059203b42b48bb5029229520ccc25f1b9e06626fdc20304120d926edc34b069a376c0098011002a1edc00e4df9940a1edc5044df594821edc5224df394721edc51e4def856627824b9c25912e52fd61a5834d168d1a5e03d80790d2d1e7e2b78bf485cb1e7c1728e549bdb101c47f4de58a1e15926d9c7170f5208dc6d94ddb86960d3467b4dc58d0e355e1a587aa859b0b344e082b713d5344e4c582fb1aad30be3a38c2e8ea31d4468944b191be20fc47388b111c2013c15b818b04b212c2682c9a11a0a26526e1c0c50d452a3e54785aa851f16ac14788089a7f1c5c69f4db386b233da67ec71719f9364e067803a99471d346514d8381761faa5c0c2b5170105b60ef816c9a6b2b8c5b84d3384da0bc268bc14d06c908be11782ec9a27094c4044ce5992e3392612c7491849003638e800c9a0b021c041899907420f4267ac267067a2c0664b8caa927b10045af46378ec62c02236c58b04da24f2007c71d001d10c631b840108da0e442184ceb802234d2655c7631955339619f836499570bb417581071917075c02d44318a2210c2641c037006a16aa3acc39701821312289c7590a2607ca639ca3917062902633ca010cce280a62ec8bb12092d66066803a8b23164431e8b58988315c42d34c05980211044658b9d170d2a2e58f8afb19522ae43108a8a8523133c1d08291180930e62978d22820b01cc03a82bb020930be17d825305a130b61d084cf180a16b406081811b89308e0c48d8297cf163c01e48a5992e2f9a100c30904020baa3d6c7ad0b1e22925f3c2671bb52dce28d8b7297cb09444ea8e6313712f7634286c697a3) (q (ReplayFast.packedGroup 6 0xf84374831f007200fc552869b09061bc437188a31a06044c02d879319ee039c00a8013002202a405e898b17fe0f8c0d682f51a260d0c17647939282148c1068b888d3711ac4bb431f802a004c00887b7063e234a1f0c013002200541f3801d168e0f843da87b7158a234c4a084978a4636ec47d43e1968e125c0098011002a0f9c00e88a3007e340c1f082dd1bd224d42978cd50e2a2b1434d865d07cb013c00a801300221ca472888df0e9a1d2c3a48ae1114222744618dd30f250f865a384970026004400a83e7003a228c01f80391a062a9452d898b0e5223844738ceb01da039c58f88b1057a02a405d898f072609441f283e104f211ac0b7805b0bce33bc66a877d11851e16291849c892f0ac40098015002200e468180ec87cf2d1c0098015002200fc681849707ce12046f444978f0a2d1c3d68ca519aa228c0098015002200fc01c8d03092e2344552892905ba120449a8e2f0a5e2b3436f898f15e63a743a5849b1a8a262c6b085230152094415a8cf7035a394468986550cce18e446148d188e20f8224bccd5002a004c00880391a0624e4468849701cd24e60098015002200e46818bc491a30de465288d10bde2a92468cb8b1316228c0098015002200fc681892905ba2afc717852f159a1b7c4c78e9d0e96127415a80bb1ca21954333893911851e165a388a300260054008803f0072340c4a288d1154a24a416e8d31159a152c2408abf14be3a7437286df131e2af41ca8bc5093a2e2c05480bb13161e1402d878311e60ad41288cf703fa08240d682f11a252af624d8d610abe092c70648d180260054008803f1579228e4688cd50b9a004c00a8011007e00e4451801d0ba22f9a451c8a31152004c00a8011007e173455ec0390a59228e4688cd5002a004c00885d911452346009801500222f8c468870d002a0044009803f15792f8e00889450026340c00a803f0b9a34c401c8be3154934c649487190b8d2f9e4548be387260f92583c72b0e4e00540098011160e33542eb88a2960f0054009801111460054009801119860adc4c588d50e3606621f3c013002a004401f8039154a11c42f483e688772d1c02788df15c22b143c883871102004c00a8011007e225c430802f128a1b7c58385c519aa2044476843b165e11ec09e8be2960f2f9c2c788ee8b93013c0098015002200fc6818d9100163a6471789291bd20b7424d8935131e335429783950dca1b7c38a8ac51632309445088c3192e35fc67b87411ca21e4469a8655064e373c31c85c905d918ee31d87e98dd223f2366c5e70b8918ee2918d1e832b005400880130dea3a7415a8d9105161e24390871f0caa00fc4a285c50b9a1ca447088df15c220fc74281951142094410f88810b4209cc44b802f0bc6179c00e8ceb11522a94331865914c601b446187f3102a05fc46180150022004c4508b1f056a3a7437a863b194a14cc0158d7b01861fa46d0815515ce33dc36680ac8c773a7437a86df0dca1b8c3708e351cee18ec29786210f9e33dc3c88c65020e2c1a40ac6df0dc2111631f8d30832b094410f865500220054009803f128a17142d08897005e2c641968caf088a12bc646806d112220540ad81950bc6019a74ec6df1d3d2dfe6c888c30e921bd400a80130022237c5708b7f0a761e345b887950f62373c19688d30a5222825bfcd9111be20fc7428ae10dea230c3a4825111c23a6c15a86df0022004c00a889710c200bc5bf82970526030c1998a630f7a15dc44884af1d3e1e325bfcd9111be20fc7428ae10dea230c3a4825111c23a6c15a86df0dca00440098015112e21840178b7f0dae15dc74e8a630f7a030c5c08caf064e228462080f10fbe02a474f878d0a661fac44e4e9f802a004c00887b50f62373c48388d29d3b004c00a8011030e228a5bfc7491d36224423b8b7f14c60ccc21b84af0f293a6e23c857511212dfe43988b711222dfc23d81570f79374e36f86e50dc20c9c48a81d71ba6016c20087cf0c29374e372832700ae2c02655c71919aa0c1c36f86e1002a004432a865d0cce373c4618ce31ba632aa671ca6f0226015c20586330c292a560618a950b5a16ac3308ce285df278c3db89de85d30bbc37582e8985314846144d639ac6171a69ac65d1a6a29b22f9c70f0e2217cc5da807b084d3a66005849c95ff2bfc3944e89890a0e3c25080710b3938ce4ce8545136935663b08e32850f12044ad89830de60a1c49a838f1ab23a2274bc14b01d93a560e182d09d2716141bb8892990339345b045618a9615823c1c541190107de3a08bdb0eea104c08e81f68c871e0c3218924971f27e451f8b8f0316321a748c17d00b53a3e1cd839f14c90ebe2a483ae9d1b292451d815114853a2e2bd85e70b2d113e227845b0ad117c62f88d6c92c7131c069803a87bb05ac37586ef12c6185c211861e87b30f7437783d919813a263788d1a9d0f27fc65489d89ab315f43e7859d02fa05ec6ac842100b531862bd8c609d0b0cd40628b809d071d247284e81840e08341b24bd98e262f626e7c0151b9d39fe38b83510f51230e00a80110026230a73ec23d0fc139ee267872697fb30045fe86a49cf30104120883310fd39de3708e229ceb1a1c4a44e738af6178c2e0403b802200ea738c167034139be0c581ba9cd727ac15a89d68a33005428c4e6783fa078a313c627047e) (ReplayFast.packedGroup 6 0xbb40958782805b04fc39c802d0fc9026e00a80130022340c4a288d511ae0054008801311aa026c38e8d910dbe1b941f384f1168e33ac2eb80b7158a1ec439388df15c21d0445081111316094c0c2411189e22d1c02780150026004415d8105190a0c9c0888791004e14bc575889c830b0054008801311420f9c2788b4719d6175c05b8ac50f621c9c470884b163e2bec027889710c2262c68982b90309026e00a80110026235401c83e709e22d1c67585d7016e2b143d8872711c2212c58f8afb0e82013c44b88611a0625140cc898b0572026c36c81011142344c0c2c04319be22ac65e83e9122e06b408d873682030cf454d82ae81372244651824f11420cf4157403987ce13c45a38ceb0bae02dc56287b10e4e237c41f88e71162013c36b80390136040423c83711b2216ac38e818b131d026e36d8ceb09e22d1c027847b0136364438e898f056e2122080c0390dca1b842788b47016e2b143d883e719d6175c39388e71162237c570825d11861b6c41f87410b42013c00a80130022225c430802f02021e344518b2f0f2219543398dcf064e0ca44c7871f056e04fc58c87e511421f0448a8cab037e06144c54329864e0f9c2788b4719d6175c39388e71162237c570825d11861b5c05b8ac5009e00540098011112e218438e81051b22262c23b83290086227445488a1086233d2080c3e709e22d1c67585d7016e2b143d8872711be2b8447388b10e82013c00a80130022225c43083e111aa1c746c8853d02010f8636d86d70bae2e9c3c587a082031b5c016810080731b5c1f384f1168e33ac2eb80b7158a1ec439388df15c2239c4588741009e00540098011112e21841f08d91005a11ec23c80390a7a04062568100807302dc2788011002600541f08d9108ee22743d6847908f62d1c56287b107ce33ac2eb872711be2b843a0802d11ce22c436b804f007e225c01c886111461e446e783290a5a22a2194c5d7009e0e8447685ab027a331a12ec0b7158a33ac2788b470bae004c00a8011007e340c65d8c25170e23542568d910e3a2afa12dcceb09e22d1c6818015002625140088976822f1d3c6a440b7816e045c67b825b002a004c008825d11aa340c4a2828f857a17c212ec0150022004c45084f1168e0f9c5838545194a1d14675889710c200bc68186a3056e013c46f883f03163234194832b04b2220456084b10e721f9212dc0b709e22d1c1f3811719ee2c1c46f883f11ce22c42a28ca50e8a33ac2eb804f002a004c008889710c200bc54782b703160f8c31c801d0fa211dc14886550cc224a419387a105321b6412d825d1b860a3a3e8cd030d472bb46c8429191be20fc027818b056e239c45885d70b521b6414b8293027a15c42d68d8d11021f2c14880c30d461ee43e88c2292530f8c3b080b709e22d1c1f38b0711be22042a28ca50f4e1eac3718715102a14bc6c88d6108ee204468f88a88c7315f43b08545002a004c00886330cf223bc31c859d02fe0d0c67143e399d62a3c0c58761016e13c45a383e7022e33dc58388e7116223842a28ca50e8a175c027801500260044461856f1bfa19541a183110f4e0f8c38a889108ee364208bc0b7002a004400988990eaa33ac2788b471a06241c6d0801d1186195c2b78a9311aa0d246bc40b799d613c45a385d7009e0f9c68180150026251400889770e5a239c4588a5b131e062c05b88d3120e368400e8151118502de67584f1168e175c008894500260054681897714b6263c0c583e70e5a239c4588545009e2bb46c88a95131624e436c8929174e16ac08b8113016e19541d08343170a149445486e3199d24e654a898b0a8a32946818011128a004c00a84f1168e33ac2eb897715da364423b87b71b9e0f9c39688e1009e24e459288c30eba18cc33c88ee952b0f9c2a28ca509e22d1c67585d70022251400980151a0625dc39688df11022bb46c88ac108ee1edc6e7874514b6263c0c5883f11ce22c4470804f112e218401783e3190e0a4c5928891027a230c2b687390fca18cc10f8db1052222a252dc4f1168e33ac2eb83e70022251400980151a0625dc39688e10a8a32943c4804f164e1c5c1a4898b055e0f8c3758899183e1e9c67b8acd0f6e36446e784770cf22c94461497785620adc2f888d4927333ac6818b27131e062c2788b470bae0f9c39688df107e23842a28ca50e8a013c00a8011164a224414988c30ada0c9c3ae86330cf2167430b8ce30ef118ee31d8c68862300540098011131620c4620811300aa0c44618493588ee14cc57484b506de0fe2447c4f1168e0f9c4478b0692530054009801107c609644c58af51141241e3aa890687c30054009801107c12346470872c91471ed469a485589e22d1c0098015002200fc4a285cd0b9e33542bd87130b8d1c466d088c28c872b042e78477009e20441d089b70a6a2a5231dc8550c8513c65a184f10026004400a80390e222ed2278c0130022005427845f186920a92278c70f07c10f9e07580150026004401c83e70e221c3c5da43e7968603aa1f0c48112690c7e2f88b3c81d70f8424083e10de21b8c0098011002a0f9c00e8b47009e228c01c8d031b222a942418ca50f260c7c56287b50a6613c43a5878d1206238c31d82b117fe03ac05e898a8c7700540098011156e18ec46947938176039a18fcb470026004400a83e7003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb61a6834b0059134e6b08dbc881f114c20740bf817e12fe292849c895b15ec2f384a99c9e33c2248c58300fa1a2c5f844798d161a3400844418682004203bcddf097e01dc591443b8922123c0394077829a2fa203ac659149101ce039807700ea0042218cd610ad50f9e64b834106c90f9618d8ac887c71a0c340801087c323ec1b1437183f6022a1acc6df0dd23402194c54b0ac9033e3738b490dbe1ba453f84c7019e034c5548dde862314c44d9430595e232ba16ec5070eed0a3e0b081a084bb02f43c2425b804e2b1c01542218182309a0feccbb152201b20ccc033006a321c4ac41958f1a08843c8411190461ef4082c0f914ed04064fc89eb182222fa01fc3590021005603783810b8d004e2c581db0c2d00460098015002200744698039158a00be3aa88fc803b00b466a801500722b143898011002600fc2bd8de10bce22a44968655007a007442a8545194a251427988c30e9e096c67584f1168e013c1f3889710c200bc68187b7160e188c28c846518ca239c46f8125082a117c46688811aee0b6457687d7047a364453184770a6a12dc062828f11a900f601c8ac500260054008803f005a3354389867f1ce500e62788b470f1200e474e811109e22d1c01c87b51b9e3a740168cd500260054008803f0b0619dc496403989e22d1c1f38b070f1200b466a8105007a00e4088871b0202263a088c02d19aa15ec0098015002200fc6f085e31c7104060168cd509e22d1c38c8b7e807300f4461802d19aa004c00a8011007e251432a86590072171204dc62b060230f201ec4f1168e0f9c04d8cf7160e237c5708741009e04443c6852f032a00f46c8800b007500f604d8cf70e8213c45a383e7160e004c0088015005a33542c1819519a6251401f85c70222223c080804f11be2b843c6852f064e1d9445f889d03322c04378850f09f2183c01e849a8333016431b4195813633dc3a084f1168e013c1f38b0711be2b84088878d0a5e223c1938101005a335400a801300221b8c37287191b2222fc489889c822304141398655005a33542c18013002a004401f892d0dca04042788b47009e0f9c04d8cf7160e237c5708741128a12fc306898f02221e44193891511ea20fc67582b904a2087c6c888e10f1206543668891115211dc21d889d0b3a18f4580411189e22d1c1f3809b19ee2c1c46f883f009e09446c888e10e821e2c5c084af032a2242082c10109e22d1c1f3809b19ee2c1c46f8ae10e8200b466a804f0026005400881050f1e1e4432a852f0b623644013889d0222230c0cc84d319a5066637188151c6904462788b47009e0f9c04d8cf7160e237c5708741020a00b466a878f0caa004c00a8011007e25142e28ad300710416080898b060e005441884f1168e0f9c04d8cf7160e237c57087410f1200b466a804f0026004419381110caa1e3429781050dc21b8c36f87190b660bac6c888bf113a066434c8e2503c506660eb8e34820b026c67b874109e22d1c02783e7160e237c57081110caa1e3429780111316004c00a8327020a263c19a833302020c1c41882cb11ce23344708afb0f1200b466a8ceb007e225c430802f128a06642c187650cee171c53782eb003a17340eb8d7716f207f4531885304ba0c143eb862d1879097600881190c6e044a0fec0150026004429d8537123a36420ccc0111316004c00a8105005a335401f86990332178c4494199805a15ec66a41118022262c0098015064e04140168cd5007e3704009801513160c9c080830710621b8437186df14de0bac088831103c631440fe8e768223005400888311316075c088811300ae132a088c1d71c6a041c27a87cf1b0104062788b4719d6013c00a801300222284080832700860cb44c5810511a9040600a8011002613c45a383e7013633dc58388df15c21d040168cd5009e00fc4a2878f0f22195429785c50b623644299889d0202229c4c54101802a004400988a109e22d1c0168cd5009e178c04040b780862a8204dc711013633ac2788b4707ce004400a80130da2262c66188df15c2013c5e780430952228204dc011002a004c0168cd5007e251432a85c51b42230c32c80398bc6373a016c03900260054008802d1b42234a01cc0150022004c04d88a109e22d1c67585d707ce00b446986d113160ae439688df15c2239c45880b7158a16840278d03128a230c34e8cbb0cce303c46a81011d3a0f9401c8b66813713c45a38ceb0bae0f9c0088015002600b446986d113160ae439688df107e2b8447388b111c202dc562804f1a0625143a6806d11aa3684461856f170e328c04d832700863a7444c82ae813711d405b8ac50cce13c45a3804f0f2a12b45b3852f1b223a7401d406d809e0adc0c58cb88073050416580150026004444b802f1a06251446a83370202217c38e806d0a763642016c0150026004404d802d04a209644c58c07114100b62788b47009e33ac2eb80b7158a1ec43a083e70e4e239c45888df15c2026c0c58185056e00e441f88e1002a004c008889710c200bc44887a1027e15cc2b88333065a228401687e50f820444603898a830b2cbc33884410b5904466c88ceb09e22d1c2eb83e70e4e239c45880b7158a32ec46180150022004c3d0832d11421d9419388df107e062c02782b7052e2b844708b1f007e340c0488277157e0bd437285c905ba) (ReplayFast.packedGroup 6 0x74c4a24289851205f41d5849f05060e3c1324289850a2c0c1444b1b815a001470d4b0d8e96198c29b8e50960f174426787b507422c7446f872696071bbc744826496030e3c2ce4af98ec20bca256c71919b2034c2568d08928312fc70f8010892b2c6c24a894095eb152c5848e43084d19863308e1c95e31d846444aeb96da0932573cd1914f52b3e3c4807716e9156638e854d19cd08062ac820089c318ac6128b6709c22e1a566c50918992b1e6b08564907b013c23b84cf10792b162348bdc957f1d841a984bf0f490f0e38c83c2957b1aec23783e69553154454a492d873a03144964aa58e02312254dc0ad15cd1a763628c6b0d392a3e1258d6080530f8c0148a8e952b0d346e34a918a921534547c3e3003a09243624a858a7a31121a3c345068e004253dc4bf0f5529de33f834318bd29be389867f0bc630245d5842f051d050e5378143002d29be052814300310a862af849b07aa0a8252dc5690aaa12fa4d3c6491b611f7e05587de8ce32cbc3388af8931f133c4fe498b856a094409f497f84a20ad41818c4b15fd24260278908912f160c44b497b9ca60b1a4bbc16102fd256e29d8b0c92af174c33586d9174d168e4ab85a2869f2824447854512a5097612e834f02f6044a355c6a70d56176c02049578a8a384a4a2c4bf0f5124e632b8e40926b03e4496c2590f821ef43f289b31d291e163c2852301762f1c4b3892989a6396c058491d8162369248bc49d12272f1c05848e5992e06a246ac24d0896152453f440f8f3e135c3b840d7876e2f1c6538a7f0a42103a050c6e9014215242a6801101ae126c24e83950b62028c64b805b039e0ba206bc52119ca3582050c6df0dd2342426383b9014a028406b849d002214846b081cf192e0ba2469c7011269190e26786428e731b6439c41858dfe0612381c7031749124e3a4849291871c8402148bf80363a4a0a2c1470289156e37f855a865f1d3419741fd8bae07f2335c7071509014e3808052890f122c723426b8e0222fa134c7070cd5044e242826a820709a40894073820601ca084c10900e502c60588072815f02bc039410f821e01ca053c0a700e509ae24380728147028c039411384d601ca047c08f00e5006600c8112802f005c08945f18f9e17c2454c1171481229e52e87290bae272231ccb690eba18e244ecb690c7118f63e786330c7a2274450c0bb0a4a0e4c251489d8a4a1cd244cc95b12f601ca42fc36910be0d8a44bc7630e3635a46b2807281672d6c0598282911f379c4bf8a0890c7360c3e7416b911e151c2a187cf020e18fc28d801110c6102431e8c9702d5218e3b1889310c61402449c30f1ba22a9a447c7cf020e1d8c31f8b7284df09b41374861972e1cb21b0c361062e1c5c62c82a686c31c5c1538361044e36bc14040b981722d4a42fc2291b5d215615b804f11ce237c14888b1107e22046b98d53018a1b5c36c8739181a087c3f2470f8182321a2f9c3a108ee1c1c2b7811719f90c7e2b2856b0a9e0932164cb43159e0c7c044870f05922ed474b85f2858f0b1c429c089176521266b88902863f0b2418f46f592021e42160cb2b04e901de0278a490dea293437f87010e0628e451189f30582035403b86f11682122a03bc2c11792297c1dc84c1029a01dc3778e288983255c260407794be0ee45e4814d1c522394134826b00ed13066ef84c111b120c60a68e4a8b0b1bbc5e985848fa30f8c2e245858b0a161c03946fd98321bf452242338466069a3c1c54b14f51dfe03d854d084d1cde1f58e0e8e2315643428a7a8dfb1d3c51946db8d1e1a4400846d18e262c0a1f9c3f31b391b3600880d1068e3082351c9eb08ee27b2341c34d06c919f6505825313c9168e2d18a030ea628b2249c32d1c5510be11a82270d890d7e73a8638840f081c49241fb84920d2c1b3412b885e01c4095409799220ac404b8492819b099c1af867d00aa07ec17482eb0dbe1d9c5b58bb7019a044a33ec2670116316411282a70dbe0baa249c9b9009e036c33e836706c608ec027867d040a022c4c38c590d06273c38b84930f4d1a0e17a804f0cfa272404089bd04ce0c3455582a7139a271471f87410b9e197460d89c68cfb0d2419e89cf010226f206dc4730cfa3584125836906ce01c41a3801108d2036c2b4431d863a249233ec47318a6004406883e194c2365204bcc910562025c4e787b10f6a27344e4847307c20044234831d124a15aa18ec31d1a51192e293827087c30d1c1f085270c961dfc37586df16d511ce12486fc812f0d2438b836708e627343db89c9049218e43758b6b05520044066854f012d18e638b8c1f135618e2239c71706921d5423989ab0f4e153c115801082b315cc44881590b5519ee32c8c028ce7358c2e046398a9e004231bc6fb16d22fac00843238af6269a132c26304ca01ca190c94106420c8c4b38925171102ce0598072897f153c2a8801088b321e4427416b8ece2f44117816b04df09bc03940b580b601cc05a84be80df11642e3806f054238f2307c67b0cfa0042306c8f711c61ca22f8c6e90dda172630b84550c3912363458c708847185c30f84230815122e246848b00e516ce05d81310939156e32e88be8403156c008412b85da0804095805a8b6302d4039452d8eca077c699432f8ce60cbc5504519809e34ea27acc151aa21862278c5711991)) (q (ReplayFast.packedGroup 6 0x1d1c17d8253009e24b44d08cb71572299425f8a950eba307c5ec8aaf003a1b845568975145e27cc51c8a2309e211dc448815507da1a3c3d58327168a30bc455862103d20b7437c43ed945e11dc4ba816f0e8e0afc3bb862103ea167408883790c3a06fc16882d513661be429883ed09c500763ae87a513561a3c00e4aaf8eba1c5437d89ab00212ab63a387b715f621b417d8775195210640828b1f04a632dc6ae87dd104e1f0c3fb827710962c6a54aca65097e0bec3a38afb007624b43b58df51855299658f82fb04a61d1c57d803b125a268413b8cb7020a212c3b58a651bea2904654877510da10646ae8a8b8f861f743fb8827163529961a5807d163e0bec12989a104ee15143ae869117ca1b8c05488ef9b4a127c74088ee934309cc5ee492d80762bec17d8987125a0ae44e4492d85f62bec58f874704a62ae413b892d0eee00ec28280a902de2bec3a382fb06da15ac18f8425094524b6027803b05f62bec4c3893b12ea15145178b1f1572094c13b80a902de04143a386291252224423a847714460db457a46bd95f60bec3a387750a0a1af2494c7470aee18ac4d0403b8e8e00ec57d82fb0c421ddc494850514ca37143d5834d125929962b584bf069610a435f8e8100b6398424e8935955a044a496cac3002124a628286870d6612fc2b3403b8a8a0b241298a8b007619fc49484b50d0a1a1c00880d315d924a601d86850d0e00441a6803b163e0bec13986a302de2f745f046a38d0e12fc557403b80760d2453d84b78492210a25ac2e714622eb451241a192f224fc532403b8342352c2a584b70dbe1ba46e2834d18b600ea0d0c4b70dce2a2c2a282c9020a212c58f874705f6094c67086a3164a22442ba8577034228ec25a8a1e834312dc36f86e70bc61b0c36285c30b8211a42388e4d18fe0682351c4b70dbe1b9c35185e30d861b142348e4d15520042351c4b70dd2151458f82fb04a61a8c50f847714551a8e49684bf0aaa157c24e892903f512de54582c9163e0bec12982730f062d3c3d286e30e2612dc5128a1f1cd624d225bc7a50e261e0c1648b4f19c2151412984b714762a5451844b78f4a1c4c3718b4f0f06151458f82fb04a612dc23b86a314560ad449ac277015224b425f85550abe1272496c7ab005a2b14234824b1ac2159a25bc74704a61e0c1648b4f19c23a6c2a2810510962c7c17d8b25112215b42bb84b593de24cc4b682b5157209dc0b785990b9a17bc5b78a110e5a237c44084b50a5e1eac19388ab145614d42988934896b12d4696892d096d1e963d387a5069612fa5a7c717169d2ed65548028968b1d74193834b185e12fc0df8b450f492a2e1648b1f05f609cc545816f17c22ed45f14be78eba15f433c861697c709cc5218bdd8572025a545ca8b17a70d341a58011097e316a545ca8b17a31eac557caaf0b321b8437387a8955f1adc2b44a8b98122c7c17d82530a96153c25f86870aaa0924238855f06ce1b1415885cd04ee02a425185450592212c3a382fb04a60e1c1bc8a8b148628b45108a37142611dc2678aaf0e592ed63ae857d0cf223d430b4bad94762a5623b8b248c170af438b83491b8a307c3d586eb0d0a182a4d0c84b199618044d04a8b8eba186430a81bf0dc22eb416849a18df20b52406c1f5101a031a418ce4f10611636376858c92530ac461b4105820a22f616489ac824f02a413d816f1c46167c373857d024d041657d874705f6041471987b10eea14146548621133a120c3d68d1b1b0624a43f546bd963e094c67443778742199c35e4105963e2bec3a382fb04a6041423b899906ee26a43db87750a0a2fb405488bc86ef041423b899908ea2c7c57d82fb04a60ddc45e80a917da127c2828d6107260fa412587b1136a2bb42a58715158a371453f8d03152a2cc245ecbb504ed0dde3108649195235843d885650a9626d2082c04f00c2017c02e8049008a011c58f8afb0e8e0bec12988910ada041465487770f621edc28289b513522ed455c827702de02a41b68bed0c6218cc3f1856f13421c4c2f1867f0b822d741bb83bb1b56393c2b34631932a26642678599181217343968ad91a090416027874704a622442b68621020a14143b68bb5163e0bec1298ab904ee2a2c0b780a9070e0e4c2cc8bed132a17344cc8729099e239c43782ce820b1884027874704a622444a5806100be0174024890f008a011c4258b1f15f60bec1f487b713522ed455c816f02aa302466884f1022e18c445e8821020a1ee25dac2b913090db61c9849f09461bb42828b410b390dae1b5836c85c709241b4836700e20b8a306c60d0ee12e962eb85e11436362c51f4b898592273c15c8a50970b0b245284b7f89320a225bac72715bb2b74357420b8b2e082c3294a8d8dde093c5464aab8e362aac3054b739386276403389fe96b702c424f41a9868e06a25aac01b0b161152270c62909c104b6104812d00b52d4e5aa8614968f1d9413786f292df097c4b78264968702f41444b418c421dda22ac6170c3a11542054b3f80fa01e42ae4b3d945e19645164b2f8162039a595ccfb147d16362c6849e9513381451e422f951208bc27e850108a60042544c10d151120462678e5d10222c765cb8726960729346eb8b74930f1edc621494986921c5c15e884306c6081462c808b130e0a9c3758948928b0b0c59f43ab8e26) (ReplayFast.packedGroup 6 0x21404180870eba1d5c4da89b11bae10d447388cd0f9621bc35781bd079a188467f40d98de6122c1c083bb08a223fc24840c78eca389c130889881571e3c3c681410156031c531899d04d62662063c96904d62592055c53b0a6e287204ec2150481025e3538bfd1cf9024e01c82b900ef23843944051903e192472440398e8e0bec1298afb163e212c08282c90262019c03b816f004a00e45288981149a013c4e78b8902e209dc05480510232357408d80ab103e1ddc1698557174a0db410c87eb143602246048a3501ce057451f80c113f213c45c7818b06561f044228e8f104a22c40f685aa80a32c7c17d8253026200e45c4827701520b2452889cf00ee05c466d804f00ce29344c0802502de04144258afb0e8e014404987dd0fb2209c3fa8abb1122025c3bb850506da286c5f685e11452133c39688df11022c6c0548bed145226040128253199629cc4d78d2c812f24a4460409389aa2e2413b80a90a0e1ddc3108629148e15f45c489cf06da2e9450d80890b3a30241c780e702ba03045c7884711d61cb42678a2900163a646c980d31b4a14940ea860f04961bdc363844906f101460988039163e28d417d8253171222d201cc2c90086272c17d81050592019c03b816f004a010c0988b1f04a600e4158827710960af44fa8c130236024c524809702e21d1c0288a430c6625e4056811f0fe228c407e87b880a302a45248afb00a21ddc2828d21024e141c5184051949218a409340398592019c0218a49163e2bec3a382fb04a601444fa82b304ee02a4074809d08e2369c2f780d914c20b8c0a58038813b02240774051859204c403b816f00ce010c524876b012e05c40b98979004a0414444884b15f61d1c17d825304e60b2c239809d144a01443d685ef0bc628c40448a3b096a11dc29980e509e204442198d4d018e22ac3bb84e308261be2028c2fb0e8e2bec1648067008629243b58273059604bc04480e508d20144125843081cb11cc1a3803910860d8c068824b087e0392097c76b01b229841a3884306c6092c20d409d973602246d385ef01b2153401c40979c0e38ec70880d50c0a0af42f1857b07c204bc4794043963e2bec3a382fb0f621dd402189a11ab9010e3d882730086025c04e41538bb215bc1bb412782e625e4012816f15f629cc07e8a311a6e29e43bb8a251d36230207ec4f1199628ec5e68a42813b013c3a38253020a01dc0128afb05f61dd46548419101a224423a86bc808701dc57d87b1195207d43a382fb0eea1064027802500ce04144258b1f11860ae44558d5d1182027402140c7859225e403b8025020a212c3a382fb04a6142428380c705a6155c0f48c9e818f141c28482c900ee04c4082874704a603e44e58979004a29cc2f18e1109e228ea03bc1310592094c17d8b1f17c209ec05480771342294415889cb01d20acc4fa847301a2031c01c40d988d2369c2b5845b0a0a2d0436140c788d205742b4808908ae0e4c2f783de80a301441b4409d89ba34da028c46918d61b24636807100a1010e57d8ca90592212c3a382531122010c3008c2e80ef019c16481310ed60b2c03b82731605019e09882c9020a212c58f8afb0e8e0bec3b582530d3e375c6548775188621b420c809d0a12019c13d80231515019e57d82c902621dac34f8dd7195218840338e071c7638446c5857880cf02744258afb05f60b24098876b0d3e375c621874710da1dd46548419020a142401287dd104e055426e880f0f861fdc58f82531122031c0338b89163609da04ecafb0e8e0bec16481310ed61a7c6eb8775195210644368105163e03f41028025013a0ae4736409d840a0b2c139876b15f60b24098869f1bae32a4310874705f61dd428280d910da310c425809c823f15f471140fd85961dac57d82c902621a7c6eb8ca90c421d1c17d87750a0a2c7c1298a310f5a049c69040d99bae013c7038e3b1c2228c4705848901b2225a04ec09d023e155c0aa815315fa209204ec02515f60b24098876b0d3e375c654874705f61dd420c886d1886041442582530f861f744068805101e209c448817502aa02740a980fc840b2bec3a382fb059204c43b5869f1bae1dd4654841910da310c082884b163e094c13d802302462a2a0aac74705f6094c16985570432086a00ecbe5003904c6164803b05ba29244258afb0e8e0bec3b58253059605542b08247148604c41a58bf5097e1a3c5a28621057e1dda098c2b104e60d9c1b18205064a04c41f68b6913ea0acc4e542478562151457d876b04e6188c25a8777113a14143748565097e1e6c24e836706c602ec12383248ac329242a5888b1486188c3bb850509022c242b0849b07aa112c5b1488b8a9623ba0aac2c900760b745248b1f15f61d1c17d825304ee02a40aa854b11161ddc3118a4311df2f7c5574155963e0bec129827701520b2401d82dd1492151457d874702aa188c25a87770a0a36b444ec71307561e943498bf482ab0b741648a430eba0c4451d889d02a90c463ae87130d121e920aacb1f1572151416482dd1462289423b874704a63384448815513ea290c01d8a49127e25e4082888910962bec17d84f111de1ddc0fa862d02221be4169831109c923be2a282530eba2c7c17d8277015224b403e834b0d222f9437188ee925b14141f6c4bf0ac90b7601d8545020a22244258b1f15f6))) (q (q (ReplayFast.packedGroup 6 0x594660817f0b2a0e2c10181030ce60f5436540d9815e26a42f181111312266c4d680d9016e1bac37286f10dde078432289b102aa024c072899102de2e8c13788bf16b9078605789a90bc604444cd89ad01b202dc37586e50dde30240b7816502fe039402c81550c8226c2057c99b135a036405b86eb008e0184024805f008a017405787e301de23f44d84111822225ec4d64111816e1bac372811102aa07844d841558f6e1ec40aa89a883c307a40f089a882230b0c08880b7008e0184024805f008a017405787e303ea07b44d841f5822202bc05b82610b46036402380610092017c022805d0fc603bc07289a902de302439488e115f618843b982f50ca107b612f898d04c22644375808706361e0431081e9135219ec19089b483d31bac0f941b78712126a0aac9b5025f19fc3d24111816e17342f0896f1329036605b80d91312033c4d682b10bd60b1a06cc0b7019e05544d640cf85720adc4c4825f131902de45e812f03c226a405b82b701b207a205bc12f03c226a408889950bc202dc0b781bd0f96239c17b81b7136a1c4c06741b783c226a43d889b101d3148c3228dd8819f178c2bd872d099e03a44cc86f30a96033a097c111132a178405b816f01ca04bc4da8713016e15ec15882b9056e26244c6817d02f62c9c6d1834916d6132c5ac801107f60e341da84d9070904be08889950bc2013c05b816f008e0184024805f008a017405787e3010a020c09789a90cb236e446588c710362b840de81b715a60ac415b8181064e263438d82a6825f04444ca85e1016e05bc09786df01ca07a62f180b70af60ae415b8989131a05f45b584cb07c62db432386c2825f04444ca85e1016e15ec0b780e505720adc4c4898d02f61c6c0898bca822304bc05b81110bce15ec2e38161022616fa0eacdfb02fd044645e8d8b0c4204444d483b1016e05bc04280870bba04bc0ea881b11961abc0f0c7b70f6a05744d841d5810a020c0de81b705620adc0c0898d068e0a9a097c6e30b7d049e089849e8223362c450881e816f011c030804900be011402e80af0fc6266c4d6812f13120ae405b89b101de26a42f18c0916ba04442f08126833f32045a84111808e0184024805f008a017405787e3133626b40978989057202dc4d880ef1352178c2bd8085010604444738ab7136a1c4c33f8a770b8626440c08039103206ea088c387008e0184024805f008a017405787e3133626b40978989057202dc4d880ef135221bc088812787262652088c083010e0f4c074805081df021404385dd0c461edc09340b7825e26244cd89ad0572011c030804900be011402e80af0fc60214041808701de17346b389a90af6179c4ca819f11ce23343e5886f0376060405b83d1059e0e5c1c3859d0c421aa432a865902221e6205bc99b135a04bc4c482b901de17346b389a9008e0184024805f008a017405787e30bce26540cf88df15c2013c26780e91332318424a873f0eb626d44c887b50cb202da0cfc72d0daa133c07489b513321d5463040ef81de359c4d440ef857215ec07787b502bb00bc4da4155856614aa097c0bd15a904166e28dcd161102be0578105025e04c604487c6825f25bc05e82c317ae047e18c85210722128a072c0e50e5103be04280870bba03bc6cb816f11ce16644668c1682231c4c4da4105823e04444d481051b4226240578583010a021c38687130b3226b46eb862105721774093cadd1b2d047e08889a91b4226c44c480af0b06049c4d682b90bba1edc6cb811f11ce060446685c30caa36e2093c0af0e65047e0428083057217743db89311b2d04460828bcc81fb18cc07e8d6a820b23d44c480af022204146b589a8820b26240b78da1020a26c2088c16f0b2a36844d880af01fa26a4082c8bd05721edc07740fd8b0619dc30b8c150c321b7c20f8d510a1503be2ee8d9701cb2b5c0de40b9856e0ae44c6898901720c6c4a640d98e362632063c389093d02be2e685e50bc6179c4d68995018e02bc38d8719131a266415b84cf01b102be06385e7132a178c2f289ad0b9a02bc4c482b901b226544d489ad010a020c26780e91332130c264854b0a9a26d46e486d50f32239c0c08a9e815f031c2f289ad0bce26542f185cd015e036407480bd05860a2206cc9a9135a160c0428083010e03bc47388cd0f9621bc0dd81bd07a606040b7838709e62d342ce8dd7182d02be06385e5135a0ac415b898d04be16445b580d90b6e06740cf80af00220a14141817d060e0c640f083fd0c3103662c185cb1b920aaa057c5830b6e06740cf80af0022101430a86190eca335c3bc80591bed031e2f38089132a17942f185cd0b0616e42da85bd01b20394063898881b316f42da85b9072e179c04489950bc626a42f289ad0b9a160c072898901fa041408880d8820b0e5c041808704ca097c1db898d13320adc26783d115b203ba07ec9a9135a1734131811101f903961cb89ad0b060ae40728105099e03a44cc86f3076e123408f83dd02ca218c711411f8162364c5ad8bc5093904464d6875d0ec61d5c07289b5133a375c15882b7057226344c482ab15a20a9c0608999064e133c12d40fd8b9a03f44c482b9020a03a437941058106021c1e88ad90e5903f62e68083010e260c07483d110de239c07782b1017a227a077c9930f6e36844d840e9899e002a072c9a9135a) (ReplayFast.packedGroup 6 0x25f2072c0cf0f6e25d4072810b12c1039606787b712ea03ac4b4847701ca00c40198037099e26dc70b88870ade21bc4b883cf070e35aa085cda708e2298425f8a5b1ac20d2c74040cf8216133c4b080e50726033c08f8d54821703ac4b484770e0a00cc01b8b1d097103ae07589790a8a2604085897d1b36258408887b511ba25d2085c0eb12f215144c087b1021604463828035006600dc2ea8e7b11ce237c45888810b561b5c4db410b9b362582075c73d01cb036408884cf12c203944aa87ad12d211dc2f7839301d6042a088c0e512aa1eb44b484770b9a1c1408880ef85722542072c0e5099e25843d6896908ee17bc1c980eb01dd03963d6896908ee17343828035006600dc4cf8725022221dc2b788e912e21c9c1f2897d0f6e1ec44ba898101ca254415b8958821725d42d087210b9a1c144a885f505720e4c450810b0b3a049e376811f8b0215fc5ad41118e5a2e5c4cf410b806e259c3e7897d12e21edc5d88adf0e5103be05e849f0b1a128c378859d0f5e3582075c5cd02de03ac4aa817b017a049a075c95112ea1c1401a8031006600dc15c81b9102e1f2c559883f1102239c3ff8199097a229c36a89710a5e1edc4c08da11b65033e37685970b36044c0b7817b12aa254406780d9859225e2067c035006200dc15c85d70372228440b881f0f9e2acc4ba87ff12e102e62f4871319022d8437382290da102be3338b9f06de3172043c9530ea628ca042c1df03ae042407f83ff00b50036006898481070ecc25640738b9e195c10b40618a4209c200ac6ed0029017e3b08abf06a61a144a0405d8a92316a024c07300b5011e3718da50176134a021c0430f62396201dc04f0f6a19745728a5c801b0b244d6800d019e0ae415b8989131a03644cc803b099e02f44ca8045823e31f201dc0d913320b244d6800d056200ec027805d00be011c0308045009202bc6688083010e02e43f18153132a02143da87b1135226c418e8a60810b017402f804700c2011402480af19a2021c16489ad009e020c01d80d9133202e43f18153132a175c393803b00ba017c0238061008a01240578cd111ce237c4668ae1010a30946d489a881730b244d6800d056e263415c8989056202e41838b3281730b244d6800d00ba017c0238061008a01240578cd10bae036405c8da113621c9c473886f1a0a233404289a914c214144708afb056200ec3c489910e9a03ac193810b06c5021601d805d00be011c0308045009202bc66882c9135a175c04280870cba1ab205cc2c9135a003401d87b1017226c2075c03b00ba017c0238061008a01240578cd1059226b42eb80eb135219746dc8bc1154103ae06c82c9135a00ec02e805f008e01840228049015e33442eb804f0e4e239c46f886f15c234146d4879081b30b244d6800d056e263415c8989017a181205bc2671b31003602e805f008e01840228049015e33440428083059226b42eb803b01b202dc4d88ab711ce1f2c0dd818b131a06043d882bd01d62664568800d1312024c4c840eb80760b244d680d9016e26c43d8805d00be011c0308045009202bc66885d7156e237c5708741009e03ac3c8852f01dd03ae02e805f008e01840228049015e33440428083059226b42eb803b01b202dc4d88ab711ce1f2c0dd80eb0b4a062c4c6818111be22043d8804f064e1e2c6f18999057a0a9406084bd11da11dc4ca899d08e2143c2b540eb80ba017c0238061008a01240578cd1059226b42eb803b01b202dc4d887b10e82394429780eb01df14cc6f2899c81d7017402f804700c2011402480af19a2021404182c9135a175c01d80d9016e26c455b88e70f9606ec0c5898d13321d043d88c391ca1036601d805d00be011c0308045009202bc66882c9135a175c4d487b50cba36e446588e3114d02de01d804700c2012402f804500ba02dc4c481f30eae1f8c16489ad015e3344294899103fa26343338513133a1b7c37586e90e7e175c02782bb01b205bc0de881715c22acc5c18181054e0c9c3ca852f0a662f244cc40d984be0c6c6f540b7859226b401d805d00be011c0308045009202bc66885d711ba3684294899d0fc6264412981fd131a02dc0de816f11fa191437385990bde02245cd8630816f00ec02e805f008e01840228049015e334416489ad0bae013c40c8817022e2acc23a8477170e26641cb8a5e807700ec4d880d91352241c4da403b80ba017c0238061008a01240578cd1059226b42eb80ef13120ae401d80eb0e5900ee0778989059226b406c89a9136a017402f804700c2011402480af19a2175c47088e700761f2c4c880b70ec20d7c4c640eb859226b40778989057203644d489b500ba017c0238061008a01240578cd10bae013c4a5890f01d60af44c6818b04a202dc40c881700762acc41f8991190e0a4c3b083430676313c42d89990e7212ac2d540eb859226b406c89a9136a07ec25f8da70ad226540448469099e03b407580d3133103be16189b501b226a40fd84bf1b4e214a072c2bb0c1611cc25f40d982ba26c44da869f059226b406c82b71292263206cc2c9135a1edc02e805f008e01840228049015e33442eb8085010603bc52e89a511ce18e43e581bb0316263205bc05d00be011c0308045009202bc668808501060acc73740af815e26a4088899b135a02dc37286ef0bc603642f08995032e)) (q (ReplayFast.packedGroup 6 0xc0068096834300340d04283801a138213dc003001a2482139c003001a1982132c00d00060fca131c003001a2cea12dc003001a2152123c00d000629ca121c003001a3a3a112c003001a0a4210dc00d0006190a102c00d0006234a0fbc00d03ed080e0068ddc83f700343df41f580061f9a0f9c00d000614fa0f7c00d000626ca0f6c003001a1be20f4c003001a2a720f0c00d000625aa0dec003001a2ba20dcc003157506ce0068b208353000c223419f80061ce20ccc00d0006327a0cbc00d1a6d0026001800882ff000c3de417d80061f020bbc0030f710596001800d14c50576001800d0fc9055600680030fc1054e001800d0f8904c6001800d0fb504be00687c2823f00343ee404d801a013208ac00d0fb1044600687d6820b00343ea40ef801a331a06cc003001a2ce206bc619084213d2067c76516be10845aa40c79ac22fb205fcc79140d021e043834e81431c440aa406582861322031c18703222712022c22506e100de20a8040806b0b4416b811d1a7900ce6f882650de202f406340318a92153400840038062033c4bc800301de2552001c0cf12f200c400180bd12a20adc4ac825f008900c603288df110220fc47387cb11c22bec00180cf12f204444be804f00c625b401a8031006600dc4a8857b1b160e4c2f3811f1ada16fc6cd86210b3611d4089896902de12e40bd81610e8a06e40d9872312aa0ab43b9823b03320bd40d4406592a2019400180cf12f2018c4b685dd12ea15ec4d380031ac22982032c003019e25e4088897d00c625b455b872913021edc3898975025e17a4238867f15521b9c0cf4003819e25e4088897d12c202fc4ba89510bc2000c06c80cf12f2028406b895512a202fc03289748007033c4bc80a101ae25544a880bf12ea000c032c2b1056e256412f8c85103d000e47387cb019e25e44b080d712a2178405f8065006a00c400181b9037607bc121882f101605da06bc951017e25d44b080cf12f204444be85e10572035c06cc72d086a133c4c0810512c9035e0678979057225842f080bf12ea04444be804f00c625b401a803111c2239c46f80390f9620fc4ae81bb033208ec17b833d11c902fe4b0813112aa25440678979022225f42ed87b7009e018c4b6803500620ae40498d9712ba239c46f87cb107e06ec0cc823b0e360af45db8b7701b22602050c961019e25e4088897d009e00c4019803702a61edc2ed80a112ca133c73d88e711be21bc44083cf09720e1c23a84770e6225a2050c96102a612040bf8981014225545c5896102a605fc4c080bf05621204050895500c625b42908d61063216140be8b7f0b3902fe0678979022225f424080a112aa02fc031896d0e32176c3db86d511c22bec5c58505115e25c42bd80d70dd60a1a06bc0bf09a60c5c6f840a1819e25e4088897d02ca018c4b687190f6e1a7c027815d0a82153400880a101ae020408a895c82bb1204031896d0e32131c53f83b701a60286031896d0af6033c4bc811112fa059424087b70d3e013c0088951010205744ae816f06262c1419f80a082ff059434f806312da2bb42a5877f1b3e1eac1a5801082a7054c4ba412f822225f4067897900c625b43d8812f13010596240806312da15241e141058902018c4b68aa90a9604120aacdc5002102ce13280b282a7018c4b685e302a615ec2cb838f18120bdc4b0811112fa00a4554898102aa016c0b281130b6236920b2c16f02f625444aa815d822225f40678979006a00c42f082b903722b5c21a41558496082468b856482a7018c4b68c0902a608246b041538a0a018c4b68c0902de178c17b857b022225f4067897900523584554824b1c4a26041b483e712aa1ec4158815f12b9047e06789790016018c2df896c8223018c4b688fd0a461ba42df81110f0e19143278734822323f4374849681b3033c4bc804f006200cc01b80d512ca133c73d88e711be21bc44083d109762a9422e852f173225a2067c063133625b2031c2c912f2033c4b280d91302047c34f811112e215bc0a9815512b225440278065006a00c403180330bae320c45987cd108e06ec0dc81ef048620b442b8299052e096419d4155857a182c1a482011a821bac73a4153819e25940aa895082231c543ae86790221047e02780d9130225d42e78153019e259408f8951114e055615c82b712aa32644ac4153819e259438a8035006600dc47388df116220fc5d885ab0b5a25c436c86550eba18dc3d38959064e0a6a08fc0cf12ca1c543db897d0a961a8458b844f0059044637d802d0f4d036601a8033023e256406c89750222054c45982b5108e255430d8c0712b9036608f895902ba03640aa804f006a00c401b87cb1162236c2d689710caa18cc363823b12a20adc0dd415d819e259408f8959009e00d4018803708ba11c44b085d502ba1f2c43788b1079a236c2d5838712e215b43198af30b3a25540b782b5037225420aec95902ab00d4019884511ce186c4ae81550f6214a44be41558e520adc4a841538f6a3994088411f819e25940058d230ab21524067896500220d1c6f18227108504460278035006e173c3af40eb871e040a067c2c9019e25e406cc5d712a1033e06780d881cb21242ad40cf819e03ac4b484770e0a00d4019803701ca260429987b10f6a12f44be8975110e148c31a88b111b625c2072c0e5005e) (q (ReplayFast.packedGroup 6 0xec515857b04b9097e1648a310f6e013c3c8852f0ad109761648a31145e1edc02789c316e6365c46f8ae115462cf43b2894e83d70d741148327008a27641648a31009e15a429784bf146a07ac19e89ff06ee082c51987b100721bd2105c3cf07b507ae2b48229097e0534018855d143a14bc19382db146a0b24518804f0a5228cc6af87b10f222b8c190412588d211bc00883190696083a05ec2c91462178417b4045808a28bc019c2c30065011609280bd13da0b24518825d008a28d41598269156e237c41f8caf018225120d5cc0103e5049660389fe808b09740228a2d03d627b409281ab0e26082c515412584ba011451686230d3e0aec1648a310f6e0acc092856f0501074e38981d31356097c3d2412583d627b412e8045145a188c34f82bb059228c43db82b3125e0494140ca2b04d21ca44708afb0ee60bd4161831710be0a0218bc7130dd60f540e989ab04bf1a4c00841eb8d3e097c0f54269859228c40b6c5dd1385049631187b714ba173c039865711c2239c3068a9315f6233445884150ee60bf43538269024a07ea022c69f02da01144ff42bb92a6011460c425d84ba28ca05ec2bb04be2f5c15d83171ac20c6405e8bb309460e4404442b385620acc1f0403380c22ecc18c803301110f864ec83ab859228c415c89c2871b175473d43538bb639ea190c2c91462270c19082b105720acc4ec4321859228c43958729099e0bde2eb8a0f007e28aa171c2cb146a2fdc1a94217859228c43db8a5d11c22bec2e7892f0cba2f6c10b841505350ab638a81aa84db0bdc4a942598ae605f20b6c545064228cc3a382c914621edc027892f0f12222c1888639143a05b44f6825907c20adc3d08a5d065612c4112865f050901163ae8343060e0b8c0ee804514f61a0c3478010841715141648a310f6e1e242b7865715260f820d5c69f0a8a1e245fb89ff0686313c50e83ab02da00746ac87a7183228b425f823105c627640d5894913d906ae2a282c914621edc59b8a0f0c46173c12882b50c1a134428284751a3d05ee0bd854511fa28ca0bdc8fd14a505b651f854514550386136816c807f179c2bd803f1aa902361f18baa807f00fc1c98697035500fe37183930d2e179c5ae817b12ee34e415686f10af62ca4105808d017603843e7803f1c89082e05d881e811b0e4c2f3857b1652023437185e702f61204242857b16520e3410580bb0f9d082e37183930d2e179c5ae817b12ee34e41568481090615ec34c820b167e30a21c6c5e707262d7434b89770af60e34167820b097e30a20bdc393022605ec5ae43fb8226126c24e83910b62016a1fbc0b101950fce2ea8bae854b0a9454643e58e262eaa1a9c7150e220d4c00882011c3d0f864e18545139d0bde3b58d5f183219e417b43df91c2019c0f089d887bb092435a8a7a87ab1b9437587a487a7092c1f343d1897e15a2046c967017602321e7c64d124908d645984c7108e1c3a119c7651c6d02460488294834f074430b40d181a203b202ec05d002106960d281a7046608d4236400980121fda1e6c8f505d10f16401816487670fd41f881c1012d0ec633281870e050eb6020804d10fd0e362a285830d121d742e185c107620eb4211822d1ce10e2e3118745117223dc20743898252050a1c2c7611cfd080e47088df09e220fc10143818bae089439643779942323c50543719a2209aa1b1c393024e36c217bcd5f0dfa2bc417b83619c7e29ea1abc32d0cd50d3e363846908de0f9c00843258cc6059218ec3331b690c6e2368112860323d454142f78ed6357c1a1895285c709844d142d79bfa154c51040cb8196039a167c71300fa1a5448540fd8bc603f2163c64b01d109960e181c104c90afe16182b3817a2d0c44f8112855707140f642a5871e09ba146c71b022612040ce801485130edc6534241941a176450f42198592293a109ce911bed07ae15d834906c20d9a01fc357007d06ae6b084a283271fa43c2852309360e542c78dd882af175c4df4133817604ca01bc58b0c3900062e780af0ade197437f803702ae2e4c00088b9116e2e7447188c914cd055e2e78903120a2e7447188cd14cd02be2b787490cba1bfc602878d120624045ce88b70b4e10f43cf40378e92173c32e86ff015e09045c98001117622dc47c88c90ee200dc35240018b9e084c10c814102ba204c0a9887502ca1d2432e879f1c82000447b88f9173a238c4668b83156e1a9c14681570356064a000cc3d0ee204940f5841109ae044400083f68483173c480890515f622dc46687710f3e1a942088040815f173c10987490cba1bfc43d887f015e20cc3c68e51053e16ec48081ab15f622dc1208c3d03d6390210cc5cf042615bc3a4865d0dfe1e3c5588b9f007631744818901120a104421e8b9d11c62bec45b88cd17061c9c61e8e410d4e1a940f581ab078a39e2057c56f0dfe21940aa81410a7a2e7c05783a6842715bc3a4865d0dfe084c4828ad3042a086414482d88427197446688b10d4e084c5c142a38cba1bfc47388df119a2b8410a86a680eb0b2403a417382e60c04358429b824a065a14cc1d7054501d603a8a42852f1d9c21d810f0a010a46315862902090a2621588c8850f32444e58def13e90a1636c88df107e0adc112819f043e05720fbc89511ee240c27284e3163207da04bc177020900360aa81048007) (ReplayFast.packedGroup 6 0x1ea2042c56f04da0acc0248655059228c402289d9009e238447388df007222c457089ff175e37f42d38a1d073e0b8c3d88e51179e050410e81f280ef012432a82c9146201144ec8da10cf219dc3078a33146a357c51582b30f621754039c7291ca22384297803913fe2af42b44049808a27641648a3100ee01cc51780851466056c4e180e3145a18cc2be820b1456175c12e8a0f042e238401c89ff02d21d9459a80490c29038e03b8073145e270c0428a33059228c4071820b1456175c1268217141e097623885ef0d850936071820b145601dc0398a2f02b6270c0428a3304da01144ec82c91462238447388df007222c457089ff045228d44678a7a8453013c2eb8c0f0ade1ec43388cbb16ce30940a08262841701dc0398a2f02b6270c0428a33008a27641648a310bc600a436186c5155211c4237824b146a283c02d87b10bc2024c4ff80ff079a3022071c9c3017a0b245188085146601dc0398a2f02b60d941ee8a350f621afc310826d0566038c306415b810a28cc0398a2f00ee01144ec815b08e211bc5078c9713fe00e4470820b042f0acc1648a310e5a2adc2678a351a962872105c073145e056c2388a0f059228c40f5c5e11385056e0ad80710ad5056e17a8073145e0214519826d056601dc1648a310d861b1c2e6824914f628d43d880e315fd02160398a2f00ee23f404288fb0ef609c2042c6450416349c360836480e7021451980730237148c2b5408580ee0b24518804513b224bc3b587b70236056c51a8d5f03d623841ef8afb163e27fc236821710da021210bc2c914621edc159811906061dd43b981230c4209f408982a502de15f45bc859d102a2df20adc11b00ee0b24518804513b229ec3ae801d02b638fc47082dd13fd021608d82c914621edc3b58077008a24bc6ad81eb11c20f7c57d89ff0eca11b410b86210afa185430b82290eea0bd4024c04905da09bc1be86b90b3901260ee81d7010a00441fe8d47009108a6497862d032d085e57d876b1ab60b2451887b70ee214140dfc113122d06c63b58d5b059228c43db82b3009e24bc5b88aa3036204440df887d00d6085435541b1859228c43db82b3082a085c35282bb1455046e1648a310f6e28b40d881eb11c22bec4578505023506fe0a087b7009e04140888155105e06a421c8465013906c651686230ed61bf41648a310f6e01dc02289d9146a0f540ad88e115f622dc16e89871d0e2fdc17a8c5f05d628ac0df8938823728b41648a310f6e01cc02781eb11be2b846318b9280e7046c5198073146a06c40f5c2b304bd06c608d8073146a0b245188a330566117434f81b1145a2cf43118465138506c60d88a2b00e628d41648a31023628cc022892f07be27fc0f582c91462046c51987b700e6357c4708afb0ee60bd447388cd08ba01dc1b2823b02da1aba0f5c5830eca1a7c3108615089210741bc8e8b049906c60398a35059228c408d8a33008a24bc1ef89ff11ce23343db845d00ee19742e786a50d5a1884311823b145a1d942be8615083a06c2039c2c91462046c51987b70566117403b804513b229ec0ad88e105ba27fc62f8af11c7e28ac516862300e5056e159869f0451046e0178a350d3e0b2451887b5008a0b24518804f058501de02283e1064e01144ec82c91462013c0f58a35023628cc6af87b100ee056c517846908e20d1c16d8a0f13da27fc5f7803910822384480898b12121cac267827a82b701dc22e82c9146207ac51a811b14661ec46af8327008a2764027892f0d3e00ec14088e111ce237c1ef886f15c220fc4ff8aa315a61e4458a833d05b619944f6846704a204fc5c08a0f0526057413d84b30bb6133c25785190796056c1b587ec80ef07ac08d8d5f146628d403b8a2f04ba0a06517825f859228c43d8820684bb28cc19388df15c2097a03bc2c9146207ac51a811b14661ec46af8077064e013c36386c90c4217343068ab70a0a237c5708c630f21046e03b811b04ba28bc32286c684bb046c0f58a35064e09741648a310f6a0a0446f820685030b2451887b5009e2b845698ac91459097647d85270ad5046e0f58a35064e0b24518804513b2013c12e834713da094416d89ff06ee0a0417a88fb08de11ac5178a0f0f6a176c0d686d511c2237c4258ae1107e304c09f8db7162a2e0408d83c51a790a0617b828101d228ba17bc52708521e1a140c2c914621a7c01d824d050228aa16dc33f08810a061648a310f6a01144ec82510ff619643a48703030223f436f8d3884bb0b24518804f08d2119c5178a0f0f6a176c39488df15c22b4c3fd41eb86860d341a584bf13fe004401782c9146201144ec8a3305ba23840f5856884530b245188a2f0f6e081e6cb89c283d70b24518846908ce28bc50787b70bb61ca203bc2c9146201144ec822906ba07ac12e8343069a27fc008846908ce28bc50785db040e28cc3db806700ed081e3aa820717f109760f582c9146201140278a35050228bc3da825d058723f43ad8b7284bb28d41648a3103d60a045178229064e011412e8a328577176c01f8a0e850308a402289d9059228c423484710d821afc4e18011141e349c1a085e1146627fc3d88092840f081c3c041eb83d628bc1648a31008a27640278281146623f43ad8d8f13fe1ed4040428184520f441648a3103d628bc3b58229064e011451a825d9abe))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc1578545028a01dc0d1807d1af1021e022826706a21d841798717003e0abc043808b028a35e2045c26706a21c5c00f8761055223642bd805f0b31021e1a882670ec21c5c2a2807b00fa01dc0d186930af6393c69f405f84fe0c02022c71700bd007e1a882670ec2151400f804505d5007e00f85450ec2099c1a8808704620b12043cc4103c601540a1407785d602ac179401f84ce15141a88201057a32c200dc01b0dfa15145c8401b803e357c03b80870db60d5433c86910e7e03fc00d826105d6075c04583648037033c1c7801f1abe01dc04386db06aa043c31e859d003e033c00d8d5f00ee021c36d83550e7e041c18041099ac22f1a07fc01f01fe042403b8d5f0db61cfc4d54109819e0e3c00f8d5f0dca033c00d8077010e1b6c1aa810f0c7a1cfc180859c81ff007c1838086819f007c0438d5f00ee1b6c1aa80cf061e09bc39f851d02262472067c01f010e357c03b86db0c7a1cfc0a380ff021207ac0ef80cf16be10742b3410f8dc21bb42c585890212081a083c01f1abe01dc36d873f0dca26aa03bc077003e357c04383430f5501de00f80871abe1cfc31e857d0c2e077425f4073827a036201bc1531189007e39f8545111e00dc136826f021e077c2c5801f0c3e245420382da803f00dc2a2888f04da043c137810d020e09a40b58b5f09ee162c49e801f00b600445438c7a806f09b42a2888f0e7e09bc01b82f10a5a075c21d851b045d00de01b8545111e325c2008aa700ed00de2a2888f04de1cfc01b84070c260b6c17940378a8a223c39f80730a0613ec21d81df006e01c429640738e7e1514447826f00e6224c28d829680e7075c28e82f1046e083430e86ed00e6140a134c545111e1cfc1388269021d09c62778545111e1cfc0ef8863006d09b600d80770a8a223c39f8269821a041c24784090b1205ac71b8e5f00b62dec00840778a8a223c39f82690a3601dc28b829884d310ec2a2888f0e7e1404200840904de325c11742658e9613aa12fc2c9127e281c52180f901e6025a0f5c57d0f9e07aa12ec5450079093630482650c0d09063838bf282c7058c733422b84822702063c0bb018d085e1ba817c840f1d941378611168d01960eb876505d60ba4377826f18ea29d41bf806480ef120c3b282db1c2a101c28b851b0a06325c0eb807705e21bbc6f642018ec2059c619838915f103862c580e083df37fc5dc41b78592281a04bc3f507e2025a04ac58b1929024604a8090836315fc580417b84ae05f20b6c5a90b5a15c41d3415b843a098a0a6c761014104de1998c0a823705fc0f740a18e2a02841008687152d028638a89190141019e03387c8815704a400b4085822606dc1fd404983ba15f448a404587120bca01ec049010a01dc01e8a2f059228c40558a350f6a0124042845b0a5e195402289d9009e046c59f8699026e1e3448188e30756081a09bc73f06ee18ec6af411b807a28bc1648a31015628d43da80850a5e012432a80310456046c1b38365056239441bb830d1abd046e1348a2e8157012404284bf0d2a28ac3488a2d0ade00f451782c9146208ac3cb87a30f12195442189ed13862a4c3db817a810b01141f08085146a00f41648a31145e02ac3db802f146502ae0248085146a01144ec82c9146200f451780ab14562974470802f146600e44ff82ad143a24bc32a838513da08944e140ab810a28d401e8a2f00920b24518804513b21a4c0e986890e7e1ba46c78bf7145a28cc12982fb0c460acc3db8137015235f42134085807a28bc0248655059228c402289d9125e1ed408d8cbf1466356c15980850c4618bc3168a2d02b606c40a68217192e0934515868b041627b4128816d022202ac551890311c6081a0b6c57d02320c0c02d8aff058231d42e6816f06f2167a055c03d145e0b24518816d008a012401e8cbf146628bc0428623145a056c1648a311ab60acc0d8862f0c5a053410b8c97049a28ac34681690f6a1ca446f8ae101550936159803d145e0b2451887b50092195402289d9009e24bc2e7803b14ba394457f814111ce237c18188cd11622b840888105105e09344f6833303520554356818503160272126c03d019b0af40664217823632fc5198085008a00f45178623145a015c0ad40ab8caa0b24518804f0d16004410589ed066602aa105c2bd04ce2aaa055c0ab09161c64680405780b2015c6b0820b0ac5053608d8cbf14660214022803d145e188c516857d02b60534316862f125e14140cb8563178e04640f58059041710742698b5f022507ae645845483630b24518832705b600ec3458a2a82b728bc1648a310f6a013c5b9414d945e0b2451887b5009e1d945b9411b8c4202145198b6512cd02f61938ad2810b00f451782c91462012432a804513b205b43a082b3059228c43da860d0e52238447388df15f62334570886d0ee60c0c0d84077846e01ce0a6845b002100f602480730d661ad42b5844f0ad201c468b8365046e00f2039c9c3017a01dc519826d059228c402289d900e6283c4e182b908e2012432a8da714b614bc51a87b11ca101de0398a0f08e2046a039c2c9146207ac03982c7146501ce03b8a2d009219541648a31008a2764159826d010a28ac33f85e3005228d43d8807281c709444844085856601241648a31010a1cb455b84cf146a28742a586870d0a1c54008802d06b2) (ReplayFast.packedGroup 6 0x1e240438395071e041c08781250bb2062c65d88b30f9a02cc096c6c50d3a08dc1b240b38476092c0da805b056202cc10340cb871e178c6048029025a358424c8e5b0112032a096c02900f215942b58d1715221aec6d5828f0b8902fe087839501d20864314862b00360ca408388370c420bd464b8319036e02fc0538039120204b40cc86d70ade15d42bb85f90c0217fc04381ed06960b545c2884f08c621e43b684e8825b0e5407482190632029c64b81b700722404087825d05da0c345c2849d025a302404389af056506661ca80e9192e02fc10c80cf020e18840cc8b850696021c104854b01560d7e2f981248697178c5da420994b62b1c234820904022f420ccc39501d2086418c80a7192e06dc01c8901115a210405f82f5019e041c41b81e3033214bc29980ab09020d2c06084c7098a1c641cb80871aa604921a5c107040e32ba0ccc32d0c5218ac14b8b190eda0662194c621022e0e4c10182190a46207216ccba91222348a164c57f071e165a0d1c1a302c60aae15e8ba91a46372c26042a184a206dc00f8106844f0fac01e41998e9219b42fe822708b20b5416880f303310a5e3a487951a2a240423e884b05a60aac168424f8b0e2c12113c7490cda19bc2fd84e701ee03cc006421b9a1627242f08a148407043c31180fe829b15bc3348ada822f228440f8362821711dc164402f805e2524017810b06be1c5c3758b6a821700bc1a48379017312dc008402f9372029c08b810b040e00bc2f085d713aa276c23880b9097e371a085c10b13be029c13085db007e275208bc34b097e34bc053832913aa081c4dc85e1005d042e103802e80ff237c2b888811566086a017c07f05b200ba03fc9d1014e246c4dc807f11c2239c46f88b1107e042c1278d070ec229dc1a1814d13b6275c11287090caa11c453d855502562982085c25d00be27743a789b9014e013c08583270406275c23b8891022e15b44ed85e30e26074c33f8aa91b8e12a43748a7b05423202101c05f13ba152c6a58dc70caa276c2b78ba68217029c02782930cd6060414b89da80ff029c085872c805f09744eb847713a2029c027891b13be089c47088df005e01fc57d883f0036278c140832706960d0c69784bf13a6341c2198c8d1122080c0c0856d13b61c4c18886930b961d0c2258b94844f029c113872885b3277c05382d900fe1a84140872885b3152c69782d913aa0ca6233856885b3129405383c100162bd2085c0a70e52274411389df05b2275c267810b13a90b6602f89dd014e013c050814d0e2a152c3748c2713a6130c060839705b2276c6e383b91a5d0b660c5897305bd089e34f802f050101fe01788e115f61a7c4f1828100fe275c44587430a0a0ca203fc69f0502278c47388cd11c22bec4e880a7123626e42ee807f0f56195411289db16ae1a5434989dd1cc6004416c82f504761a0a03fc9b9040e129434f828113c6238457d89d1097e0dec4ed807f1cc61d0c17a850506ca089c5e382ce86f7278c00d88df107e239c45880a7009e246c3be818b044a277432a865f003a38fc4e98cc5096203141424379869201f43428a7a811b2c8c046437784a638621b5c6a7082e1ab2122c04f1695027604e824484b70e8412d40cd867a0332000c62300010aa62a482a884670154119436789aa15721aec4d50ed1005e26a80168033135400c435989aa102a01ec4f900790d5627e803c86a313b401e434d880600f2086c10d00790d062a3803c867f150c01e43338a8200f2190c51500790c5e288803c861b143c01e4307880e00f2180c40900790bde200803c85e310ec01e42ef891200f2176c48300790b9e3b3803c85c71d8c01e42b58ed6006c3ba42058e960812126c74f04990a16367828480df15ec03740e3856a038a170c33307610ade15b838085bb1c0454242cd8e362b9a164c3c11021096e267825a8543113415042c5857a1b32161c6230f650b0616680aa85771c044ad40018f6e000215cc65d160d0ace3838492848f0094123420b868e082a00ec75d003900563718014855b12046aa42a989020f0a152c5831ca90a666ed816a812b1d9404a42978cfe0f92143c54d06b10a0617780a684ff37e40db427d9be6021a138cdf5021d09b65b7808684d3295c083426194b2029a118c503007908be2e785a8845b1d343c8420d859234aa103c2c9050d02fe16480be83430b240d0420185922fd20f5c2c90bd9078e1648e0883470b2471d4139859204e20b5c2c91bad059e1648e1082c70b247034153859213fa0a2c2c91c01050e1648ce082530b2417341258592272a087c2c91485041e16489f481ff0b2452440cf8592285a055c2c91449029e16489e081470b2438f408b859217d2043c2c9147501de3d089e680bf19e43ae85450afa18cc02f861517a639a453d84530aa215541bc81251219017e3198be6808b0b245ce88e30e523a3200fc35104ce1d8438b801f055e0114619850d162608b46288163034615ec64d859d06f6029a022c26706a21c5c00f82af0ec201140b3822d05c23102022c71704ce0d4400f82a90ec20114043820d0ca610b403b88d90156017c5ae40778a8a1d8413383510e2e0114179814500ee04a400c80a3014e021c1068653085a13342504087803e021c04580ab8e2e099c1a882af0b6e0b12045c01f008a099c1a887170ec2)) (q (ReplayFast.packedGroup 6 0x15945e3849d068202c4307801283d323844738039116228044fd89fd18ce0fcc50140e381c610a40f481550a6e0f32148c291020a141c1c841278902049c4af8e3082b72d9c612815b170504ce6b08061192e016c3c980dd02650a9619e8061057a29f20eecae111020aec67640978eca160c176830d032a066423c801105b638fc0ee809683330b8c0cc4097854a0c045a3401b8036025a05cc01b01710c7600d834c84b3006c12c41a9803606a2100c01b063906f600d81bc83c7006c0f141938036080205fc193017d10b600d8acc86bb064c1ae401f8326007a0f7c01b03dd038e00d80e285c3006c17042bb80360aea114c01b04510a8e00d82a283ef006c0fb442b8036183204ec01b01390db600d836c8077006c01d4035803600d2214c01b131509ee00d827a85bb006c16e4425803620f2211c193177d10860c98a88883f006c4bf441d803613c20acc01b02b1061600d81848837006c57f428183260a0220cc01b1145105e00d8e9a8827006c6b7441180363902207c01b0e05102e00d8dfe84ff064c13f427d832609f2204c01b0961101e00d879e84e3064c138429983260a620b5c19302d5101600d8e5082a7064c0a9440380361342200c01b1a1904ee00d813a842b006c10a413f803604fa1ffc01b10d90ff600d899687f7006c63243f5803632721f6c01b15950f9600d882a87c3006c41443df80361b721eec01b10110f6e00d889087ab006c5fd43d180362a821e7c19312850f3600d878c8797006c27243c58036138a1e1c01b09d10ee600d84ea876f064c52243b380361e521d8c19313ed08660c98218875b064c4f143ab8326292a1d3c19314790e7e0c98a52873b064c50c43978326289a1c8c01b0ee10e2600d8606870b006c3b9438180361dda1bfc193139909be0c98a08848b1d94186837f048a0c0417b81dd04dd0dfe176830d05c600f21bec01b11022b8416e870a86f7064c1298251141227dc31c801e84df09bc72b4379899e315a1b8c30d06661592090c251165a048413a4329803631ba182c01b0c5a141c306422d907e2b841968305045906561738328806f006c4408ae108ee14cc1358b0f05ba065401b40d1857a11cc07980d100210dbe00d806b042a0aba181c25304a206dc00781068543064c12982a08247006c1818aff024606b2191c3330645006e0c9801a8347068c0b340978ade363404b86068483313c3c183270caa0902122c24506aa0434008436b93e2271c5d38a3686c7133c50a40b993ae02e44ed434f818600aa1a6c8070c110d164548a3884b313c412c8890865304341a08354864b2b3c526415b8282056a157c36b055d0c8e1778a688633118420c86ae855f0eb43564037806e19d20f2ca01140626f40f289e684ab099c68e82ae82f709540bd424d906e00a40878657049906f6003836f0379093e38c8d09098e0edc1278d92860f15ec5d142c7858e009c3a5803b143d0b564f2837113ad0a5e24087150a960a5a169cc7314990b4639788df1102013c5868a1b14520e742988c46858f29340138a228567109446a4139869a04e214ec1b902b90a5e14e8cf3161106860a08c348123024405640ef906e05740d080ef10d236342d785d9074d09263a785f7005220dc30383b30c110916183803c8487113c1a7423b8072349211bc7610686313a0c8c18f032215c40be4191831e16a42d38191048506a618e878d03521e3a0e1c765060e08cc5af81c284271d642d642098cca0c92100c5db13ca1ec419382db0552275c2678353048a237c297853315c20bb4173830d154600f41838d0e806300c44b141e388be198c5e182ba81cb14cc23b83a101c907562bd8b48838703dc1788199860e04e619f803c818f031c269412d86120c2c26941198ba6173c09240e9861a0bb468f40bf9472188c51e40b98a66228a033ca4100ce280a059cb2b149900a63108029016500ce08b8bc705b100a601980291ac2092c42180290a46045c06780330a4a148410980a7021e08643148d610496079c186874f106e18841938349067a0d1c5c281b7017231ac074803905f6094c04381670b9a22b405f856f052e04942d38d8d181e20a429c847f048500a6014856481ef0c5c190805a817311a431086810bc61b0a014c2c7006600a42f7808901720d1425b40b98066188405c801108d2116c0fc843081730af406840298066188408c8347043200a407b80b8823311a422d86c281ef01ec03c85510d3a092c02382c4805315ec014871b1062052c57788d903aa1662079c469067e159a074c203021e20dc3108655041a178c01486c50d8604d4125846f03d2016c08c8290817f213448182d305a203dc07985fd038604143ca853702a900ce31080330167080c10c852311fa37643748dba8067188405983290646043c043856f019e041c09380330b3a165c0538125040e05bc2e68251016a02ac1d085f3156a0bb466640b584a205bc6c38d451ac202a46fd8279064e20d441f866a81670ca431080bf01662e1405a80cb849609246b083ec816b2b14100836481670e5407482190196021c00d838f019e041c087878903c6083405981250bb232ec45988b1108e241405a812d0332126409c80a7040e09445ea866a83330d942b283270f7504b612586c1086102d61ca838f0b321bb42c0812d049602d2059c59302de) (q (ReplayFast.packedGroup 6 0x540058009005e00a46838033140209b450889c5007217844684033926a014452d806101962b14014805f022e00cc12e856f01a200b41b282f50b66016c6fd81ff0d461eac53d855f0472127448b81810152053c13b883b106a22c441f83dd0b560b5c23b847f08fa110c49589eb13fa046c1604033946e24dc51089f1142638844e384cf04b61cb200ac0090142152c6e2828700b9002e00483490196210a004c00902c6002c0b3401381c60a42004c0090066004c036802901fa0d7403d8079007e178c0448043051e00540378051008e0b2472d83f68087178c2bd88f30086052c3c9408d931e27ea03dc5e300ed01b6004803300da004a03bc03f0af61c6c1468a990de603ac660406d87c6178c03686e3008e01446c4406d87c6178c2bd85c100da115c1b3406d8ad22b1c0218469011a37ea021c5e30af60b642b240338012002e2f181d50e3215ec240800b07c600442e18051085d002e24087190bc615ec2a68565098e358416c81491bf5002600580090053045c0218032801700242408029025a002a021c089054a01841e9813280670a940308089192e04cc46786490496090c00840298a9a01842b28a8f07cd002e467805c801300240db8219014e00e4441884104a6021c5c280290026045c0678043043200e44208253010e2e142408559020e0d5c0924009805201ec0048a3f073e2794505803911c2045c50d85d50e5a133c514800b0a9a034c2ac8051098a27e41de8b31036202d44e740098052004c00489d3075a276c08b89d50baa076c55b89d70016237c2ac883f13a201b44dc40098052004c019807b022e01dc1d3839d03b60e5c005854d0ab215941d885251ac2207c125837f001207f417a83b70a3e15f461384c518ee0ef470781b080130e740ed8397011200241bf4077822e1ec401c88e1156e17340ab82fb022e094c2a685650a0a057c209816f01520a0a019c26f0f62280408b829d01e62adc2a688e10aca2bec2828d6100ee0ad2014c033036e004c0538117019e086401c88831082094c0438b850052010e055853308ee0e8425e80c1024a022407682bd06ae041a014c013014e045c06782190072240445682fb04a6021c5c284a50086141409385cd024a035c0878029041a15bc607814d170e137c1c0839b076623dc19883e108fe03ba06bc525103e35842be860f03f211a42af801103a2185c06b83d68087120410c82fb04a6021c5f6849b178e0be40548395077a0d6413b8161107620d441c810f0052083445d88f70ade1d441c484db070100ce009811700860e7c1d3839d03b60e5c0098033022e010c1d68d610496149440f83a7024e02241bf81cd05ea2e6c1b283b106b637542c980b4839b0dfc137839f0013094c1e78b9b076201b44208b1f109610745f08277182605c407c80090e75049e6b0824b0a4a207c0934043822e00cc28280130086246c4f289db13a627543d885d508561ca40e6862111be277441f88810c1e0de44eb89b91ac201b40fc89d10abe348a021c1170066010c51f8a0b0cfa286c01c85d51082238439684cf1452002c6b080510112273c5cd8b8f13f20304335838301ce0c9c24c823b9bf61672093cd61024e396c16486cb18d6364c2af8b310989010e08b80330a0a004c3d8823b01e6094c02182fb07d2057c136841b11e205bc2ea85250b9a283447984770ada0f7211dc117047600ca16cc52511e50a7650085d513f508ee3d885050476094c17d815f0826106c0b780a90b9a0a0e24085251ac223cc24f881f04961b843658c6b0abe2cc453f423b8f62141450089fb0baa358420d807784960bd41b48365137a0af41938d0700ed07363d88ab70856106c47388df05fe22c4570832f050500ce00980330399076e2ea84cf10c2315a0e6c56b08d20d9c2b240f3940227f44fd8379172e0e32019c117002603cc4f283ad13b6274c4ea87b10baa1ca446f8ae109022fb424d8bc705f22cc41ca835902c200cc18a40f3822e004c0798a3f073e251c505867d143600e417d85d5108222b45e382f905b201842408bed077a0d6400889f9122e02a40b08211139e053c523866b0ade0ddc0a6832b053903ce08b801301e609bc2408bed09362f1c17c8b31072a0d640b083b7178e0e9c16c83b103fa0dfa079c0130902126c5e382f9072a00441ac80f282c300442be86330c1e397c30c86df03b6121a079c48100a2031c48b856b1cb6073435b85cd0c3207a455b401380260dc418682ed007e178c2b28051178e245c079834118120eec0b087d081fb178c07e863319f21de4604422795f622dc1c883890a0a089a115c03912022104129832d047604fc10f827a83d3238447388df007222c45708a01137a08a450140d18bae17544df40b1861a0bb448b4013861a045c1768371045602c40db8219014e2e1404380cf015600e41d088ad024a17645c38013021d02c61158371061a045c058839f074e0e741cb826f0baa133c39688df107e0dfc044806d01a20ec2058c22b06e2045c05887b1147e279450d8a2914161754267803911a102c61b8830d022e02240ab822b0162246c4ed89d713aa26e412d80d113a102c608b815711c200e450580b103d108ae08b808906e20c3417682e70456028c659891684570c3406841578e521cac115826d099e055a058c30d05da004e31982e30332) (ReplayFast.packedGroup 6 0x10c23b83a302f6096420183db00da00140cf810113e2007437186e50ec20d0c096816905d6023c0eb8108800b0014011811502f604bc3fb811f101e044442c804f137605d406180251659010e52e88e115f60ffc2e78305085a2c7c011811110b20454165806111be20fc47388b10f9623340278a2913d609440c781b9080601c451086db026a01ec0c589570b5a0cec0358c3b1846010c037407b84a204bc3fb811f101e044442c87f9009e05d45968d85004b024421b833a8047008c0128b2d123d01ce02d800b0092008416580610caa195c038847700ca29744708afb085a173c18283ff11be20fc0278111022a09cc039834315e229ec71f89f1138e09440cf83da80e727e44e780c5171d01c65148a2106860d8400e40658596018452e88e115f610b42e7830507fe237c44088e711622334444804f0516099c19e801f1452251c23b8111020a045442c882110e2273c03283a31b1a05ec0be8403039601b419c80710a62059411e8189044501c623b89470b9e013c004810b00de0e942d68927097901be0b2823d055d01b623b80690a6a03d41fc83b880cb002432a8cfb04e611b42be8535122a042c0eb8a1b1ac20212030ca5d11c22bec21685cf060a0ffc46f8ae111ce22c43e588cd11122c7c02780010cba00ec2ad8b0d079a05044958111020a047c08a885902ca2004438880f183a0a8c0c6821d00c206e411781750db215c413a827907f21dbc09d405b8092002c004805c8093002c010804900b608dc03289ef147e36fc1288ab7060a2c3409188e111be2bec570883f07fe30742148cd080cb002c11b805b009212941658021009e173c52e830511c2239c46f8afb119a1f2c458883f07fe10b403289cf171e251c4fc818b02220944149885910ce04f419d80d900d630ec61185ad008605b2032ca5d11c22bec21683ff11be2b8458f85cf060a013c32e8b0d079a14e40328251026e32dc006406594ba237c57088e711621f2c466891f1376044442c806080b70124252800b0042013c004825d05de0ccc02d89ef147e094402f89c511ce237c2ee82e1119a2b8441f842904f60c9c122825d147e28dc1f680bf0355016e19982ef00160b9c12e8049004229744708065139e27e402d82510f420c9c122406594ba239c45885cf0002197401d832706660bbc1738245061a031c1b5891702f215b45c6405b84ba00240598e2d148e15bc1134049801e002e010804f0012012448d802f04c2276c4f2800b13a62adc688803b03c2239c46f83271162220402d89d705da0c3468f8c2d13a9016e0248021005e279400482611a2210142978ab71236274c0f0805b00150126010804f0092017c47088df163e00e441f8af7140226f44fe80651a0e279c033c18b0f4208940398c8680cb00241458949009e173c52e88e111ce237c57d8b1f007223344588ae107fe2bdc4fe8a0b0576197401d84050a7a098c10a821d045e16b436c83a102460aba024c021009e017c47088e711be2bec58f88b7007223343e588b115c220fc1ff8af7140226f42e78049085a0c1408880651a0e279c0f2818b0f42222c6438a0b027a0fbc170816480cb173c18281051042044442c804f00120a2c0308a0b0c720d242a587ab00ce19543118151038e1042030c5cf009e197401d84050a720cdc194818906de308c1e385ac8093017c47080391402173c4de88df15c2239c45884a500120974505865d007610140a080491a0e279c0c582e1030a07ca024c33305de1c74024405f9b2e29744e2404984ba238401c8a0b03d215f417186f30092040a00ac5cf009e197460e801480b70bbc5e44049860200f411880f7064232b470188fe80670b2c108804904c619541e840218012277c019802100b600245118a3913be268445388df11022b8447089c91276013c02e8ac108ee017c4f982510f420f6c0d0828480bf033400f812d149a044c29981ee80bb0974176830d05ce04b448b80cd014632ca02dc0091472277c4d088a711be20fc47388b11392175c019804f001e27cc128818b0f42321c19380c109022bb4063812d05a6015e02a81d70c7e01943b281d8803f18e400f4021801228e44ef89a1114e237c41f88e7116200cc16589c90bae238449d804f0042293412e894906861d844f98c4f04a2062c3d08a23083a321c11284ab0186129c09e821f02b205f442d833a8043002451c89df1342229c46f883f15c2239c45887cb11c2222458f8033059627242eb893b009e08a4520805713e60694128818b02e61e8420f81370852321c0c2813102ba05940fa87fd0fa604440dd81b500420f240b784cf1aa616b407080c90dae1e2c058809907e9015e007833d019a288c1858c97099e1f3c2908057142a2f1c06f83bf0d35010e1e386ac806728e450289c90bae024a016c91317d9005608881fb03521ab2005c2070012276c4e889df13a60cb401d40098012081c15880da80130024005802d0cfe15ec2f1801502860d24166402d80160024014c1eb1a9e04a2005c009005e002c00a8029043202ac083804300be0a84043805f021e0974016835f019d00a600a800b001200bc014839700b60e9c0198a6e80b709741bd805f076e15bc028802d073901462ea8424805300240148043869600ce0e986e900a100b62388a611b4e296c038854f097e00b41074029822e)))) (q (q (ReplayFast.packedGroup 6 0x27ec04686d302ca04443168461035e2dd2016c00904361ca44708b1f00462bec1ff88e7119a013c040800104d227a401689e6809b00fc0004049800200240b5832505ce0bb41868917032a32cc023817900870c4c19f85648083013c004816b0102000415e8031159e26f46cb803b91be2b8401bc009159e1c6c176830d122e2f1c0ce8a9902060b8c15380bd14e100c615e871b1616082c06682e7016e325c0ce831716b20bc409c402d8bb6025c54089f108560fec32c80258c4a0a6a010c729000a0c1447088df13d609a457d8ae1110211dc1ff842d02020b740888208802700dc04d8012802b000400a80198556081a002c251009e1ca409188e111be2bec58f8ae1107e0ffc0118004802b0054000800902d6008400c8025123627944ea85db0e52078400b89d2804b0024000801900420054006816b004a286c2ed872911c200e400b8a0a800b08042148004804b000438c804f001200fc1548481018e00c40f38211002e086c04089e71a0e248c394812311be0014570883f027d0086000871900120c8c199830d1b0e0acc2b14013885a013c0094015801205ac00689f3149a00540008017064900662408082802f1c6401f82a90902031c096808905b600c402a81cf00f20ba400b8019014a2cba00ac00913be0004252804f04562814173833305de093a006c2ab0001002e17787190af608b413782e719662c14127802d06a20a22002cb0d060a0032000c00900020f3c1d683a7075600140b5837b04ba002c1cb847713420dfc01083b107fa00541db839d0afa18f43ae8393121a167430b85c90d220a6425f8dfb158d00860048005129205aa00ac5cf099e014403f872c80170024002816b00020eb41bd83ab074e013c38a854b111609c4005820707620dfc1fe877d031611d411a400b800a00246a7816a800b002400083ab074e0eb41e7804f13420dfc02f88df107e002c1658005003e08dc1bd83b100ce0e5a002c00b0596002400083ab075a268402f88df107e2b8447388b106fe0e9c2e783cf009e10841cf840507a214bc0a08015072e14cc15d822502b600141d84015801e0ec40c58213190d002e004800107560eb44d0805f11ce22c41bf83a7079e09bc0a9825312920ec43d0877d06560edc44583970812089432f8284800b00941db4001801200043db893b02d6097413e8281009e00145118477134227244a489f304a2002c01c834504fe15f400e876506861b9400a86550f3a0adc1b18565025635841c9823a802b0d840b5400b8316002414082510bae1edc511816b009e210445688e10cd6321c39683270956133c2d582df0b5a28542b68a410caa228400e875d14f61f3c0d38046800b0024000827d05021edc0b5804f1a9e152c4458237040e27cc683827104fe00e442089c90bae062c64382210481000600280011342276a000c005040e00840048015005e279400089dd0afa00ec133833d0eca002c4eb8041099e27541c988a101d203343e78c97025a243461485f105e6051c1b34041802a001401085cf005e00244f2800113ba00ec00589d71a22081c53684190172237c29e853b15c20094551403b802a00bc004802113ca00044ee857d1a22246c2e7804f13a600ec4eb89b900820b5405c853308ee240c48084cf173a2bec44489d50746363417e839311421f3c2ce80430a0a141c68f81ed0dd21cdc132404383660f2c07c8176808300bc004857d13ca0bb418680e9033227540458aeb18c60ae201dc0050067081c158871d1736035404483af068e0b146a1840d0de20f6452f401593420012005c00f040d001601080090016001448d802f04c2276c4f28ab71a22000401d88e111ce237c2028afb111223344588ae1028200cc16a8305161a003c4e88137031e05940ae81b910e6010c00a8111174e14242b8841b07f204741e14015956e237c570813702aa21ec416816510e6057447388b1031e06e418288cd11c22224000804f002a027428486ad0836010408e81910786001c1fc40438c5e1a9c0f88384806700144ed8021005e279401d800904c234442028141156e00044ee891b0016010c29d802513a208944dc40258eca15f446f8ae1064e0b2c14582670066098c15186210049010e01d832700022774202852f13ae0bbc122400580160b2c010804f001201240028933143e016c23b8043147e0d0c00f89ef04a2017c4e288e111ce237c2ee817311120f6c46687cb107e22041828123009a04442b6886b00c20194034853119a201bc031823d078206d4353808b06e501a6499804d10d60194097885d100a04544e2825108ee013c034806b06762e0414980c3030603ec10b83b880d324cc08889c50bba09440278cd100de018c11e8437099e35ec0da80c3048d019623b804f00d214d40628c93097a133c1d440619266041432a821f15e229ec3d58e3f0a5e28dc32d85770aea180c668817701ea0ee2021c05b0092001450f80210a66010c6df84048087016c0248005143e14cc3c484771266002c1658021009e0024332866300be271447088df0bba2bec4448ae111020c141ff842d058e0134668837d027a21ac20084cf037a0772012c1c316a6004417b810d11490016024800b0596008402785cf14ba238447388df15f62c7c44488b115c220fc1ff805b060a10b403080650046041408a807310e2) (ReplayFast.packedGroup 6 0x43c1fe81248023002c00183430ec2000410c801d0dca011c1848c548017000c12e8001010e001c0558477001203fc0538219036e00e417d88ad0016043c2b783770ea2223405488f1106a033c55c816f06d9002e00081b70002000c10c80a70072210412980090016358431f8639020e15f404381250cd60c9c6fd85990b3a0e4c045400b843200743718d1f008e016418f40078012000407f80a7043208dc0db8039115a001c14b85cd0ba21b9c15680ce800f1c542a5888b14fe2eec0874003834600840008b85002e02ac299812500260044004816b01fe029c41b8219007e033c2ef800b04d6240c4808ba115f60ffc21680030406043c0f185bb052208f40aa802d020e094406283350529000e0008219014e02ac135890115f610b400480ff07fe22244818885007e033c2998477059616842fb8003020e09441f08007177a0f1431083eb04662d7c6b081be800f11dc41b82190a0a141c0df8105029e20043f7800707320dd425e83b9018a03ea001c7650e360cf40018077060e11e42db811303be0952005c011007e02240008b85002e004c2bd80090caa01d4001800b004a358401181be804b1d942224023812a14b43e780dd0f25005e0088021002e004a010c001024a00440048b85004201d400982e7021e05ac07f8837043200fc176830d019e008c297803d14aa158a011c5df172630fc1618901120a08fc57d88cd004a310a010c011012e004a008c001170a00240b580210022006e004800101fe021c08c8125015619740538837043201742ad84770a66240c4808b9d15f6222445b83ff085a009c06780230406043c59282570035009e2ad8903173a19741d080e50b5a03040c0818b11ae041a011c7650afa22841c987cf121a18742e4859d07d60b6c13280f1061e1ae2010c009000203fc0438119024a1204009812d094a2e1432e816b014e0864181800f018e041c0c582e1081e0c9c19a80570406043c02280af053e0e2c0f9401380020046004816b0289002e3b2830b192e226c3e783951219000e3b2833d06360c1a000c003005e268400480130756000c017800103a61d84008827f04a60c44138825d009e00fc1ce80050bb60e5c21284cf0aea15dc39688e10016237a009c00300221edc0048013144600040e9876104fe00bc01c88e1007e2854267821b0e5900460088013072e000c00081d30ec209bc017837b06220edc00483ab04ba013c01f839d0bb60d4c21288e111be15d42bb800b963e222441f837f19b600fc12e839708ee074c3b0826f06220edc1e786e70016252428283b1002a14bc1e583c507e207b200ac7130ad2109c225807d0d2629ec2e583271969004e001800103a60024374854b14d20012008c0010006074c3b08311001200fc002821b0e52238457d82e5001b1414005c1d30dd2159448b8bc7097e066c167400583a61ba42a582a916121dfc0088a6b1aad000e00183ad134200240b5800307560e7c1bf8d9711be2b84002839705760eb441f800b076210a4027820102ca21cc3f9815d110223844448b1f010200041e7803f073a133c0068533004e014c1a78d7b040a05f40258a9a801b000c000803f073a00240b583ab073e0dfc6cb88df15c200141cb82bb075a20fc00583b10852013c100816504a2239c46688e1163e17740a983cf05da0c341738097076e108c74184170c4a189c297811106aa0484078817102fe11ec06187de801700240018153005a0002002c00900060eac0b5837f1b2e237c027839f001a0ec40a98001002e002a001c003000a26844f2400580060054004816b000a275c00489df1236081c1588001009e00fc01689d513a60d4c0f0803a800b2684001c015001205ac02780230006246c4ef89e513ae26e423b85331b2e177420288df11c607846878ae113a6102c0158113122e274428281f6800700144a38009149a05ac4e78d9711c22bec1ff80230bba0c14216812f100a04543fa811110ce041446f8881107e239c3e588cd1112024c5058015145211dc00085a1009e00fc50d84cf05a200b44fc825107b601940b2821f086e30ec0c38003018606d407d8247015a0dd40d6876f078500160118001002a004c018803f001205ac10d8005123e0082018c04f001205ac0408023002a00ae15e8001001200fc10d808901da1ca406088df110200b402780091aea023401540138046000400a800902d61684027893b14460c9401689f3007e086c50a8729099e238446f8afb15c220fc009402d8e360af4585820b019a02dc64b819d16b20ed45884023801205ac01189df13ca00544eb89b91b2e237c57082bb0002238401689d107aa013c10081651046200c02689d5107e212c2bd82ed061a127448b80bb029e134c0f3817900620b9c0c98b8c8063274400489df1a0e274c1968cdd195e072401a402d8012000402782bd006200da011c001002a00240b58023149a28a44e78d970bba024c47088e714162bec58f88cd10de00c41ff89f9009a286c267816b149a177420f80931416251c176830d012e127424d8e2d01520e1c2158b2d032e0c6420a81ae80470054004816b00820124026800904361ca44708b1f005a107c46f8ae1009e080441f842900462bec1ff88e710de020400082ed061a127424d891701520e1c596816f00a2065402140518012086c0278d75137a)) (q (ReplayFast.packedGroup 3 0x43c15081b70ade195c01c82fb115a001c09480ab08ee22343a883df07c20f9418e80cf11e2214445c81c1038a0e04203825f0a0a1424455824d04920e4c251813d0152027a003c033000500160008009170a059c0b58003040e0514007801a8007000c0038009007e001400589490285002e00180010012001c10c80a703a61d840db803910820bec18882a10406002c1c088f7107209dc054803f000a074c3b081b70dd21b9c389849f071e02244a480e7020e030400a8cc50a9e1e5c0c0890a8017000c0048007007e00140064007800600a400080870006097400480ff014e001c05584770016007c08382510022) (q (ReplayFast.packedGroup 1 0x240018207129200040038163001205ac0028003040e00b40a24007800a006400140058006081c004800101fe029c10c8087000a097431c801f0406) (ReplayFast.packedGroup 0 0x57e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2358505 : (runProg 6 (evenMask 217) (s2358505,get4 s2358505 0) p2358505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h76 h84 h96 h106 h112 h114 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u112 (R u106 (R u76 Z2262 76) 106) 112)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2358505 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1093 70),Z4084,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1886,Z2707⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,(R Z1317 u122 122),(R u121 (R u106 Z2093 106) 121),Z2838⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1499,Z2327,(R u57 Z3011 57)⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,(R u65 Z1681 65),(R u121 (R u114 Z2523 114) 121),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1130 7),Z4127,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1940 70),Z2753⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1365,(R (R u106 Z2168 106) u122 122),Z2860⟩,⟨⟨(R u6 Z650 6),Z3910,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1525,(R u112 (R u106 Z2366 106) 112),Z3052⟩,⟨⟨(R Z945 u84 84),Z4003,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1754,Z2594,Z3256⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3574,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1184 u32 32),Z4158,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1976 7),Z2787⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,(R u76 Z1411 76),Z2214,Z2904⟩,⟨⟨(R u7 Z706 7),Z3934,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1563 96),(R u112 Z2409 112),(R u57 Z3106 57)⟩,⟨⟨Z1013,(R Z4038 u84 84),Z1013,Z1013⟩,Z1799,Z2641,Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1249 121),Z2023,Z2813⟩,⟨⟨(R u76 Z556 76),Z3859,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1462,Z2289,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z821 65),Z3955,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u96 Z1635 96) u128 128),(R (R u112 (R Z2482 u108 108) 112) u128 128),(R u121 Z3144 121)⟩,⟨⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1847 u108 108),Z2667,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3483,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,Z2722⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1321 u122 122),(R u121 Z2102 121),Z2843⟩,⟨⟨Z618,Z3896,Z618,Z618⟩,(R u96 Z1509 96),Z2339,(R u57 Z3015 57)⟩,⟨⟨Z905,Z3983,Z905,Z905⟩,(R u106 Z1721 106),(R u121 Z2531 121),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3534,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2761⟩,⟨⟨Z421,Z3773,Z421,Z421⟩,Z1371,Z2177,Z2882⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1545,(R u112 Z2371 112),(R Z3074 u58 58)⟩,⟨⟨Z952,Z4007,Z952,Z952⟩,Z1769,Z2616,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3589,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u96 Z1198 96),Z4162,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u71 Z1988 71),(R u114 Z2792 114)⟩,⟨⟨(R Z496 u12 12),Z3827,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u96 (R u76 Z1420 76) 96),(R Z2220 u108 108),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1567 96),(R u112 Z2413 112),(R u57 Z3116 57)⟩,⟨⟨(R Z1027 u5 5),(R Z4044 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1808,Z2645,Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1257 121),(R u112 Z2045 112),Z2818⟩,⟨⟨(R (R (R u76 Z576 76) u80 80) u108 108),Z3863,(R (R (R u76 Z576 76) u80 80) u108 108),(R (R (R u76 Z576 76) u80 80) u108 108)⟩,Z1475,Z2301,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u96 (R Z1639 u80 80) 96) u128 128),(R (R u112 (R (R Z2486 u80 80) u108 108) 112) u128 128),Z3155⟩,⟨⟨(R u6 Z1063 6),Z4065,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1851 u108 108),Z2679,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z4107,Z1110,Z1110⟩,(R u6 Z1914 6),Z2739⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1339,(R u121 Z2109 121),Z2847⟩,⟨⟨(R Z627 u69 69),Z3900,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,(R u112 Z2357 112),(R u121 Z3029 121)⟩,⟨⟨Z916,Z3987,Z916,Z916⟩,(R u106 Z1730 106),(R u114 Z2580 114),Z3234⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,(R Z2776 u50 50)⟩,⟨⟨(R u106 (R u76 Z451 76) 106),Z3789,(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,Z1375,Z2185,Z2886⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1550,Z2393,Z3087⟩,⟨⟨Z966,Z4011,Z966,Z966⟩,Z1778,Z2623,Z3265⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3596,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1220 57),Z4166,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1997 71),(R u114 Z2797 114)⟩,⟨⟨(R u76 Z506 76),Z3833,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1450,(R (R (R Z2245 u12 12) u42 42) u48 48),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z795 1),(R Z3945 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,(R u112 Z2418 112),(R u57 Z3123 57)⟩,⟨⟨Z1034,Z4048,Z1034,Z1034⟩,Z1824,Z2653,Z3351⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1263,(R u112 Z2054 112),Z2823⟩,⟨⟨Z580,Z3873,Z580,Z580⟩,Z1479,Z2313,(R u121 Z2944 121)⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,(R u1 Z1655 1),(R u57 Z2502 57),(R Z3179 u58 58)⟩,⟨⟨(R u6 Z1071 6),Z4072,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1860,(R u114 Z2687 114),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1124 7),Z4111,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1925 6),Z2749⟩,⟨⟨(R u1 Z379 1),Z3743,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1347,(R u106 Z2161 106),Z2856⟩,⟨⟨Z633,(R Z3906 u84 84),Z633,Z633⟩,(R u96 Z1519 96),(R u106 Z2361 106),(R u121 Z3039 121)⟩,⟨⟨Z935,Z3995,Z935,Z935⟩,Z1748,(R (R u114 Z2589 114) u122 122),Z3252⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1158,Z4154,Z1158,Z1158⟩,(R u7 Z1967 7),Z2783⟩,⟨⟨(R u76 Z459 76),Z3805,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1390,Z2194,Z2892⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1557 u32 32),Z2398,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z975,(R Z4032 u84 84),Z975,Z975⟩,Z1789,Z2628,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3608,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R u71 Z2003 71),Z2808⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,Z1456,Z2280,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z806 1),Z3949,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1579,Z2425,(R u121 Z3137 121)⟩,⟨⟨Z1041,Z4054,Z1041,Z1041⟩,Z1829,Z2657,Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3684,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1293 u58 58),(R u57 Z2078 57),Z2834⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1487,Z2323,(R u57 Z3001 57)⟩,⟨⟨(R u114 Z878 114),Z3973,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u65 Z1673 65),(R Z2511 u50 50),Z3193⟩,⟨⟨Z1079,Z4076,Z1079,Z1079⟩,(R Z1875 u5 5),Z2701,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,Z2712⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1318 u122 122),(R u121 (R u106 Z2096 106) 121),Z2839⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,Z1500,Z2328,(R u57 Z3012 57)⟩,⟨⟨Z900,Z3978,Z900,Z900⟩,(R u65 Z1682 65),(R u121 Z2525 121),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1132,Z4128,Z1132,Z1132⟩,(R u70 Z1941 70),Z2755⟩,⟨⟨(R u65 Z399 65),Z3765,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1366,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2863⟩,⟨⟨(R u6 Z651 6),Z3911,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1526,(R u112 (R u106 Z2367 106) 112),Z3069⟩,⟨⟨(R Z947 u84 84),Z4004,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1760,Z2607,Z3257⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1187 u32 32),Z4159,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1977 7),Z2788⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,(R u96 (R u76 Z1413 76) 96),(R Z2217 u108 108),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z723 71),Z3935,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1564 96),(R u112 Z2410 112),(R u57 Z3110 57)⟩,⟨⟨Z1019,(R Z4039 u84 84),Z1019,Z1019⟩,Z1803,Z2642,Z3323⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3620,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u121 Z1251 121),(R Z2033 u48 48),Z2814⟩,⟨⟨(R u76 Z567 76),Z3860,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1465,Z2297,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z824 65),Z3956,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u96 (R Z1636 u80 80) 96) u128 128),(R u112 (R (R Z2483 u80 80) u108 108) 112),(R u121 Z3148 121)⟩,⟨⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1848,(R u114 Z2674 114),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2724⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3727,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,(R u121 Z2104 121),Z2844⟩,⟨⟨Z619,Z3897,Z619,Z619⟩,(R u96 Z1510 96),(R (R Z2351 u42 42) u48 48),(R u121 Z3026 121)⟩,⟨⟨Z907,Z3984,Z907,Z907⟩,(R u114 Z1722 114),(R u121 Z2532 121),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3540,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1146 71),Z4134,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2762⟩,⟨⟨Z427,Z3784,Z427,Z427⟩,Z1372,Z2179,Z2883⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1546,(R u106 Z2372 106),(R Z3075 u58 58)⟩,⟨⟨Z956,Z4008,Z956,Z956⟩,Z1774,Z2618,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3591,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u96 Z1204 96),Z4163,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u71 Z1991 71),Z2793⟩,⟨⟨(R u76 Z501 76),Z3828,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1428,(R Z2221 u108 108),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1569 96),(R u112 Z2414 112),(R u57 Z3117 57)⟩,⟨⟨(R Z1029 u5 5),(R Z4045 u84 84),(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1820,Z2646,Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1258 121),(R u112 Z2048 112),Z2819⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3864,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1476,Z2302,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1649 1),(R (R u112 (R (R Z2487 u80 80) u108 108) 112) u128 128),Z3158⟩,⟨⟨(R u6 Z1065 6),Z4067,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2681,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1915 6),Z2742⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1344,(R u106 Z2148 106),Z2849⟩,⟨⟨(R Z628 u69 69),Z3901,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1516,(R u112 Z2358 112),(R u121 Z3036 121)⟩,⟨⟨Z919,Z3988,Z919,Z919⟩,(R u114 (R u106 Z1733 106) 114),(R u114 Z2583 114),Z3236⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3551,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,(R u114 Z2780 114)⟩,⟨⟨Z453,Z3792,Z453,Z453⟩,Z1377,Z2188,Z2888⟩,⟨⟨(R Z682 u80 80),Z3927,(R Z682 u80 80),(R Z682 u80 80)⟩,Z1552,Z2394,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z972,Z4012,Z972,Z972⟩,Z1780,Z2625,Z3266⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3599,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1223 57),Z4167,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1999 71),Z2803⟩,⟨⟨(R u76 Z507 76),Z3835,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1451,(R (R (R Z2249 u12 12) u42 42) u48 48),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z798 1),(R Z3946 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2419,(R u57 Z3124 57)⟩,⟨⟨Z1035,Z4049,Z1035,Z1035⟩,Z1825,Z2654,Z3353⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1269,Z2060,Z2824⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,Z1480,Z2315,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z856,Z3970,Z856,Z856⟩,(R u1 Z1656 1),(R u57 Z2503 57),(R Z3180 u58 58)⟩,⟨⟨(R u6 Z1074 6),Z4073,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1866,Z2690,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1126 7),Z4112,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1926,Z2750⟩,⟨⟨(R u1 Z383 1),Z3746,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1348,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2857⟩,⟨⟨(R u6 Z638 6),Z3907,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1520 96),(R u106 Z2362 106),(R u121 Z3040 121)⟩,⟨⟨Z937,Z3996,Z937,Z937⟩,Z1749,(R (R u114 Z2591 114) u122 122),Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1163,Z4155,Z1163,Z1163⟩,(R u7 Z1968 7),(R u114 Z2784 114)⟩,⟨⟨(R u106 (R u76 Z460 76) 106),Z3806,(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,(R u96 Z1402 96),Z2195,Z2895⟩,⟨⟨(R u7 Z701 7),Z3931,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1558 u32 32),Z2399,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z976,(R Z4033 u84 84),Z976,Z976⟩,Z1794,Z2629,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3609,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1231 57),(R u71 Z2004 71),Z2809⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1457,Z2281,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z808 1),Z3950,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1586,Z2427,(R u121 Z3138 121)⟩,⟨⟨Z1043,Z4057,Z1043,Z1043⟩,Z1831,Z2664,Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z2835⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,Z2324,(R u57 Z3002 57)⟩,⟨⟨(R u114 Z880 114),Z3974,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u65 Z1675 65),(R u121 (R u114 Z2516 114) 121),Z3194⟩,⟨⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1879,Z2703,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1097 70),Z4086,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,Z2719⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3719,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1319 u122 122),(R u121 (R u106 Z2098 106) 121),Z2840⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R Z1502 u32 32),Z2329,(R u57 Z3013 57)⟩,⟨⟨Z902,(R Z3981 u84 84),Z902,Z902⟩,Z1687,(R u121 Z2528 121),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3521,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2756⟩,⟨⟨(R u65 Z405 65),Z3767,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1369,Z2170,Z2880⟩,⟨⟨(R u6 Z653 6),Z3912,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1532,(R u112 (R u106 Z2368 106) 112),Z3072⟩,⟨⟨(R Z948 u84 84),Z4005,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1763,Z2613,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3577,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1189 u32 32),Z4160,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1978 7),(R u114 Z2790 114)⟩,⟨⟨Z493,Z3825,Z493,Z493⟩,(R u96 Z1414 96),(R Z2218 u108 108),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z726 71),Z3936,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1565 96),(R u112 Z2411 112),(R u57 Z3111 57)⟩,⟨⟨Z1022,(R Z4042 u84 84),Z1022,Z1022⟩,Z1804,Z2643,Z3328⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3642,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u121 Z1252 121),Z2040,Z2815⟩,⟨⟨(R (R u76 Z574 76) u80 80),Z3861,(R (R u76 Z574 76) u80 80),(R (R u76 Z574 76) u80 80)⟩,Z1466,Z2299,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z826 65),Z3959,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u96 (R Z1637 u80 80) 96) u128 128),(R (R u112 (R (R Z2484 u80 80) u108 108) 112) u128 128),(R u121 Z3149 121)⟩,⟨⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1849 u108 108),(R u114 Z2675 114),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2726⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3730,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1327,(R u121 Z2106 121),Z2845⟩,⟨⟨Z622,Z3898,Z622,Z622⟩,(R u96 Z1511 96),(R (R Z2352 u42 42) u48 48),(R u121 Z3027 121)⟩,⟨⟨Z911,Z3985,Z911,Z911⟩,(R u114 Z1725 114),(R u114 Z2570 114),Z3232⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨(R (R Z443 u12 12) u42 42),Z3786,(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,Z1373,Z2181,Z2884⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,(R u106 Z2374 106),(R Z3076 u58 58)⟩,⟨⟨Z962,Z4009,Z962,Z962⟩,Z1775,Z2619,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3593,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1212 u84 84),Z4164,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u71 Z1993 71),Z2794⟩,⟨⟨(R u76 Z503 76),Z3829,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1430,Z2222,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z732 71),Z3941,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1570 96),(R u112 Z2415 112),(R u57 Z3118 57)⟩,⟨⟨Z1031,(R Z4046 u84 84),Z1031,Z1031⟩,Z1822,Z2647,Z3339⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3652,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1260 121),Z2049,Z2820⟩,⟨⟨(R (R (R u76 Z578 76) u80 80) u108 108),Z3866,(R (R (R u76 Z578 76) u80 80) u108 108),(R (R (R u76 Z578 76) u80 80) u108 108)⟩,Z1477,Z2304,(R u121 Z2942 121)⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,(R u1 Z1650 1),Z2488,Z3172⟩,⟨⟨(R u6 Z1067 6),Z4068,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1854,(R u114 Z2684 114),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),Z2747⟩,⟨⟨(R u1 Z376 1),Z3737,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1345,(R u106 Z2150 106),Z2850⟩,⟨⟨(R Z631 u69 69),Z3902,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1517,(R u112 Z2359 112),(R u121 Z3037 121)⟩,⟨⟨Z921,Z3991,Z921,Z921⟩,(R u114 (R u106 Z1736 106) 114),(R u114 Z2586 114),Z3237⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2781⟩,⟨⟨(R u106 Z454 106),Z3801,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1379,Z2191,Z2889⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1553,Z2395,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z973,Z4013,Z973,Z973⟩,Z1784,Z2626,Z3269⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u76 Z510 76),Z3837,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1453,Z2276,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2420,(R u121 Z3132 121)⟩,⟨⟨Z1037,Z4051,Z1037,Z1037⟩,Z1826,Z2655,Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1291 u58 58),Z2064,Z2829⟩,⟨⟨Z593,Z3875,Z593,Z593⟩,Z1481,Z2317,Z2999⟩,⟨⟨(R Z868 u50 50),Z3971,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u1 Z1659 1),(R u57 Z2505 57),(R Z3181 u58 58)⟩,⟨⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1869,(R Z2698 u84 84),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2751⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1351,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2858⟩,⟨⟨(R u6 Z641 6),Z3908,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1522 96),Z2363,(R u121 Z3041 121)⟩,⟨⟨Z939,Z3997,Z939,Z939⟩,Z1751,(R (R u114 Z2592 114) u122 122),Z3254⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1170,Z4156,Z1170,Z1170⟩,(R u7 Z1971 7),(R u114 Z2785 114)⟩,⟨⟨(R u106 (R u76 Z463 76) 106),Z3810,(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,(R u96 (R u76 Z1407 76) 96),Z2196,Z2897⟩,⟨⟨(R u7 Z703 7),Z3932,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1561 96),Z2401,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z977,(R Z4034 u84 84),Z977,Z977⟩,Z1795,Z2630,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3610,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1232 57),Z2011,Z2811⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,Z1459,Z2283,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z811 1),Z3951,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1615 96),Z2434,(R u121 Z3142 121)⟩,⟨⟨Z1045,Z4058,Z1045,Z1045⟩,Z1835,Z2665,Z3378⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z2836⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2325,(R u57 Z3003 57)⟩,⟨⟨(R u114 Z889 114),Z3975,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u65 Z1676 65),(R u121 (R u114 Z2519 114) 121),Z3204⟩,⟨⟨(R u70 Z1089 70),Z4080,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,Z2704,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3477,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,Z2721⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3721,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1320 u122 122),(R u121 (R u106 Z2100 106) 121),Z2841⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,(R u96 Z1508 96),Z2337,(R u57 Z3014 57)⟩,⟨⟨Z903,(R Z3982 u84 84),Z903,Z903⟩,Z1693,(R u121 Z2529 121),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2757⟩,⟨⟨(R u65 Z412 65),Z3769,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1370,Z2174,Z2881⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,(R u112 Z2369 112),(R Z3073 u58 58)⟩,⟨⟨(R Z949 u84 84),Z4006,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1768,Z2615,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3579,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u96 Z1191 96),Z4161,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1979,(R u114 Z2791 114)⟩,⟨⟨(R Z495 u12 12),Z3826,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u76 Z1417 76),(R Z2219 u108 108),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3937,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1566 96),(R u112 Z2412 112),(R u57 Z3112 57)⟩,⟨⟨(R Z1025 u5 5),(R Z4043 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1806,Z2644,Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1255 121),(R u112 Z2042 112),Z2817⟩,⟨⟨(R (R (R u76 Z575 76) u80 80) u108 108),Z3862,(R (R (R u76 Z575 76) u80 80) u108 108),(R (R (R u76 Z575 76) u80 80) u108 108)⟩,Z1468,Z2300,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u96 (R Z1638 u80 80) 96) u128 128),(R (R u112 (R Z2485 u80 80) 112) u128 128),(R u121 Z3150 121)⟩,⟨⟨Z1057,Z4063,Z1057,Z1057⟩,(R Z1850 u108 108),(R u114 Z2676 114),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,(R Z1902 u69 69),Z2729⟩,⟨⟨Z368,Z3732,Z368,Z368⟩,Z1336,(R u121 Z2107 121),Z2846⟩,⟨⟨Z625,Z3899,Z625,Z625⟩,Z1512,(R u112 (R u106 Z2356 106) 112),(R u121 Z3028 121)⟩,⟨⟨Z913,Z3986,Z913,Z913⟩,(R u114 (R u106 Z1727 106) 114),(R u114 Z2579 114),Z3233⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨(R u71 Z1150 71),Z4136,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2768⟩,⟨⟨(R u76 Z450 76),Z3787,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1374,Z2183,Z2885⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1549,Z2382,(R Z3078 u58 58)⟩,⟨⟨Z963,Z4010,Z963,Z963⟩,Z1777,Z2620,Z3263⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3595,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1216,Z4165,Z1216,Z1216⟩,(R u71 Z1994 71),(R u114 Z2796 114)⟩,⟨⟨(R u76 Z504 76),Z3830,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1431,Z2231,(R u57 Z2920 57)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1572,(R u112 Z2416 112),(R u57 Z3122 57)⟩,⟨⟨Z1032,(R Z4047 u84 84),Z1032,Z1032⟩,Z1823,Z2652,Z3341⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3656,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1261 121),(R u112 Z2051 112),Z2821⟩,⟨⟨(R (R (R u76 Z579 76) u80 80) u108 108),Z3868,(R (R (R u76 Z579 76) u80 80) u108 108),(R (R (R u76 Z579 76) u80 80) u108 108)⟩,Z1478,Z2311,(R u121 Z2943 121)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3178⟩,⟨⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1857,(R u114 Z2685 114),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1122 7),Z4110,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1921 6),Z2748⟩,⟨⟨(R u1 Z377 1),Z3739,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1346,(R u106 Z2152 106),Z2855⟩,⟨⟨(R Z632 u69 69),(R Z3905 u84 84),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1518 96),(R u106 Z2360 106),(R u121 Z3038 121)⟩,⟨⟨Z924,Z3992,Z924,Z924⟩,Z1746,(R (R u114 Z2588 114) u122 122),Z3251⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1156 71),Z4153,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2782⟩,⟨⟨(R u106 Z457 106),Z3803,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1384,Z2193,Z2891⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1555 u32 32),Z2396,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z974,Z4014,Z974,Z974⟩,Z1786,Z2627,Z3275⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3606,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2807⟩,⟨⟨Z513,Z3839,Z513,Z513⟩,Z1454,Z2278,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1578,Z2424,(R u121 Z3136 121)⟩,⟨⟨Z1039,Z4053,Z1039,Z1039⟩,Z1828,Z2656,Z3373⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3674,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1292 u58 58),(R u57 Z2076 57),Z2833⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,Z1486,Z2320,(R u57 Z3000 57)⟩,⟨⟨(R Z870 u50 50),Z3972,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u65 Z1670 65),(R u57 Z2506 57),(R Z3183 u58 58)⟩,⟨⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1874 u5 5),Z2700,Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨(R u7 Z1129 7),Z4126,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2752⟩,⟨⟨Z391,Z3757,Z391,Z391⟩,Z1356,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2859⟩,⟨⟨(R u6 Z642 6),Z3909,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1523 96),Z2365,Z3050⟩,⟨⟨Z942,Z3998,Z942,Z942⟩,Z1752,(R (R u114 Z2593 114) u122 122),Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1176,Z4157,Z1176,Z1176⟩,(R u7 Z1974 7),(R u114 Z2786 114)⟩,⟨⟨(R u106 Z466 106),Z3816,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u96 Z1408 96),Z2211,Z2901⟩,⟨⟨(R u7 Z704 7),Z3933,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1562 96),(R Z2404 u48 48),Z3105⟩,⟨⟨Z1004,(R Z4036 u84 84),Z1004,Z1004⟩,Z1798,Z2639,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1246 121),Z2017,Z2812⟩,⟨⟨(R u76 Z555 76),Z3858,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1460,Z2287,(R u121 Z2935 121)⟩,⟨⟨Z814,Z3952,Z814,Z814⟩,(R u96 (R Z1634 u80 80) 96),(R u112 Z2463 112),(R u121 Z3143 121)⟩,⟨⟨Z1048,Z4059,Z1048,Z1048⟩,(R Z1846 u108 108),Z2666,Z3380⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3696,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1306,(R u57 Z2083 57),Z2837⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1491,Z2326,(R u57 Z3010 57)⟩,⟨⟨(R Z892 u84 84),Z3976,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1679 65),(R u121 (R u114 Z2522 114) 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1884,Z2706,Z3428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2358505 ok2358505)
