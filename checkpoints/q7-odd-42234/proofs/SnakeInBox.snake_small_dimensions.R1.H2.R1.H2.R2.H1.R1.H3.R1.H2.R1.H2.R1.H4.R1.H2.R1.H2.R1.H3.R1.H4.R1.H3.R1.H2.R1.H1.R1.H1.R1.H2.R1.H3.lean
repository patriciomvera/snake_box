import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104466155389082) (lf 7584194605) (lf 9518817198302440767492)) (node (lf 1237015) (lf 13758931139) (lf 140203706269886) (lf 1237015)) (node (lf 106113677910169) (lf 132506252353741) (lf 1187924) (lf 106113677910169)) (node (lf 11879702699) (lf 123710025195727) (lf 131954281152576) (lf 11879702699))) (node (node (lf 1613957) (lf 1564735) (lf 140203907735783) (lf 1613957)) (node (lf 3246879176145877762056) (lf 119310502125765) (lf 3162411) (lf 3246879176145877762056)) (node (lf 11611185315) (lf 1777753) (lf 109961363914776) (lf 11611185315)) (node (lf 132504104607919) (lf 9371954918370892693662) (lf 126458199326806) (lf 132504104607919))) (node (node (lf 1679533) (lf 140200551866543) (lf 508967238281003056) (lf 1679533)) (node (lf 837756402579759250) (lf 129206509461699) (lf 14630821978) (lf 837756402579759250)) (node (lf 101716168335525) (lf 123709622509769) (lf 12885426228) (lf 101716168335525)) (node (lf 104465954168982) (lf 1941701) (lf 15436021862) (lf 104465954168982))) (node (node (lf 1450129) (lf 7121298999747529801888) (lf 712759) (lf 1450129)) (node (lf 2214846487) (lf 14027448519) (lf 14362402902) (lf 2214846487)) (node (lf 3020251173) (lf 6510321749) (lf 123157516910646) (lf 3020251173)) (node (lf 66524279119913) (lf 132506789404841) (lf 66524279119913) (lf 66524279119913)))) (node (node (node (lf 1204359) (lf 4094124085) (lf 132507057873069) (lf 1204359)) (node (lf 118208171548823) (lf 127007486189767) (lf 141303419248833) (lf 118208171548823)) (node (lf 123708011454621) (lf 8855446076609906933904) (lf 15033573472) (lf 123708011454621)) (node (lf 11745452199) (lf 140202833862871) (lf 13422755912) (lf 11745452199))) (node (node (lf 1630343) (lf 106115691405495) (lf 140203907735727) (lf 1630343)) (node (lf 7969822190145161576596) (lf 8560226109437932765320) (lf 3252619) (lf 7969822190145161576596)) (node (lf 100616656707747) (lf 53332287348809) (lf 126454038577176) (lf 100616656707747)) (node (lf 7084346957107568115856) (lf 123710025212113) (lf 139652339056726) (lf 7084346957107568115856))) (node (node (lf 1433745) (lf 7084410014100092207262) (lf 9445818464107209818288) (lf 1433745)) (node (lf 6241394717) (lf 1053955576194228418) (lf 983045) (lf 6241394717)) (node (lf 8560118009301034107016) (lf 123159866572952) (lf 15033172020) (lf 8560118009301034107016)) (node (lf 1515577) (lf 130857454854342) (lf 139654083887216) (lf 1515577))) (node (node (lf 10134659219) (lf 9445602264933327044768) (lf 753724) (lf 10134659219)) (node (lf 10671579287) (lf 14966972619) (lf 983047) (lf 10671579287)) (node (lf 11879686315) (lf 6241820701) (lf 12214796342) (lf 11879686315)) (node (lf 106115288719529) (lf 132506789159081) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1597587) (lf 4094074925) (lf 16175177901) (lf 1597587)) (node (lf 118209782210711) (lf 127008023044291) (lf 3187075) (lf 118209782210711)) (node (lf 2885984291) (lf 122610110881943) (lf 16107315312) (lf 2885984291)) (node (lf 16040452263) (lf 122610245099727) (lf 15033172052) (lf 16040452263))) (node (node (lf 7379382255801213173892) (lf 106115691372719) (lf 140203773485263) (lf 7379382255801213173892)) (node (lf 50031738724379) (lf 1663051) (lf 11275378728) (lf 50031738724379)) (node (lf 127005875314855) (lf 66526963769429) (lf 100066832859176) (lf 127005875314855)) (node (lf 32989107363860) (lf 123709890896033) (lf 131956025983066) (lf 32989107363860))) (node (node (lf 1695879) (lf 292766964886405152) (lf 991335) (lf 1695879)) (node (lf 10537361557) (lf 13758980293) (lf 1187975) (lf 10537361557)) (node (lf 10994736874783114616866) (lf 122060556427466) (lf 983092) (lf 10994736874783114616866)) (node (lf 66524279136309) (lf 130857387475110) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 1220629) (lf 13624713411) (lf 141304358887615) (lf 1220629)) (node (lf 14966579351) (lf 16040845519) (lf 10201735192) (lf 14966579351)) (node (lf 11879686309) (lf 123160135155868) (lf 126456320278586) (lf 11879686309)) (node (lf 105565532782744) (lf 130857723322538) (lf 105565532782744) (lf 105565532782744)))) (node (node (node (lf 565253) (lf 105565801365676) (lf 69826572574827) (lf 565253)) (node (lf 1253401) (lf 8486466154191170060422) (lf 3244301) (lf 1253401)) (node (lf 93469629776035) (lf 122060287959190) (lf 17046839422) (lf 93469629776035)) (node (lf 62125695688745) (lf 140202699612319) (lf 983124) (lf 62125695688745))) (node (node (lf 1417361) (lf 140200686117023) (lf 9372026984762097385646) (lf 1417361)) (node (lf 120409073885339) (lf 129206509478091) (lf 12483338298) (lf 120409073885339)) (node (lf 6715398561535624495238) (lf 66526426865689) (lf 11275272232) (lf 6715398561535624495238)) (node (lf 105015777091751) (lf 9445746397716005126304) (lf 15033368672) (lf 105015777091751))) (node (node (lf 927837191354318982) (lf 106115557171361) (lf 1040471) (lf 927837191354318982)) (node (lf 14832378013) (lf 15906513101) (lf 12214919222) (lf 14832378013)) (node (lf 129205167055019) (lf 1810525) (lf 109963377180726) (lf 129205167055019)) (node (lf 35737953542185) (lf 16175145191) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 86321931657363) (lf 46734143692867) (lf 140754603065534) (lf 86321931657363)) (node (lf 53330676293663) (lf 62128917192781) (lf 12215001142) (lf 53330676293663)) (node (lf 15906349229) (lf 53332690034775) (lf 139650460008506) (lf 15906349229)) (node (lf 32989308600346) (lf 7584194667) (lf 32989308600346) (lf 32989308600346))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 13429734148749316948012) (lf 1204357)) (node (lf 100615582834835) (lf 918844288368394372) (lf 141304358904033) (lf 100615582834835)) (node (lf 123705863954585) (lf 132506252353737) (lf 14362001425) (lf 123705863954585)) (node (lf 11879702695) (lf 140202833862875) (lf 12885884992) (lf 11879702695))) (node (node (lf 1122439) (lf 35738356244535) (lf 132507192058063) (lf 1122439)) (node (lf 119309428007063) (lf 119311039013063) (lf 3350935) (lf 119309428007063)) (node (lf 11611218085) (lf 53332287348821) (lf 10201235480) (lf 11611218085)) (node (lf 106114751766697) (lf 1843297) (lf 128657222615126) (lf 106114751766697))) (node (node (lf 918828892453732484) (lf 140200551866527) (lf 9445818464107210014928) (lf 918828892453732484)) (node (lf 981871590655615122) (lf 129207314800843) (lf 15435874309) (lf 981871590655615122)) (node (lf 128105521160359) (lf 123709622509721) (lf 688180) (lf 128105521160359)) (node (lf 101167352037526) (lf 1613989) (lf 139653412798566) (lf 101167352037526))) (node (node (lf 1712273) (lf 9445602264933595545776) (lf 7315628093) (lf 1712273)) (node (lf 4228128799) (lf 14966989007) (lf 14630838362) (lf 4228128799)) (node (lf 7315234859) (lf 6510321741) (lf 126456051843126) (lf 7315234859)) (node (lf 66524279119897) (lf 128108608430249) (lf 66524279119897) (lf 66524279119897)))) (node (node (node (lf 1335431) (lf 4094124077) (lf 15906726093) (lf 1335431)) (node (lf 118209782161559) (lf 127008023060679) (lf 141304291786976) (lf 118209782161559)) (node (lf 123708011454617) (lf 50583441154116) (lf 15435874321) (lf 123708011454617)) (node (lf 12819226795) (lf 123710025162911) (lf 139651399532616) (lf 12819226795))) (node (node (lf 40134926082057) (lf 106115691405487) (lf 140203773485287) (lf 40134926082057)) (node (lf 7969822190145161576584) (lf 8560262138234951729288) (lf 3187075) (lf 7969822190145161576584)) (node (lf 127004935774371) (lf 66526963769431) (lf 10201530392) (lf 127004935774371)) (node (lf 8855234388183685070992) (lf 123710025113761) (lf 123159932829786) (lf 8855234388183685070992))) (node (node (lf 1695889) (lf 1581121) (lf 9445818464106941382832) (lf 1695889)) (node (lf 6241361941) (lf 1053962173398221003) (lf 1089656) (lf 6241361941)) (node (lf 1400875) (lf 1794139) (lf 15435874356) (lf 1400875)) (node (lf 35737953558581) (lf 130857454854310) (lf 17046683768) (lf 35737953558581))) (node (node (lf 10403094675) (lf 9445602263833815416992) (lf 7248511036) (lf 10403094675)) (node (lf 12819095707) (lf 16040714443) (lf 1106040) (lf 12819095707)) (node (lf 11611234469) (lf 123709890977997) (lf 139650191573046) (lf 11611234469)) (node (lf 106115288719513) (lf 60480388161610) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1597603) (lf 4094074909) (lf 1080994218401956012) (lf 1597603)) (node (lf 6715326495144419672198) (lf 127008023109831) (lf 3219847) (lf 6715326495144419672198)) (node (lf 11208532131) (lf 119311441649815) (lf 983057) (lf 11208532131)) (node (lf 16040583343) (lf 140202699612375) (lf 15435874388) (lf 16040583343))) (node (node (lf 7379454313395251101828) (lf 106115691372703) (lf 140203773485231) (lf 7379454313395251101828)) (node (lf 50031738707987) (lf 58829979623499) (lf 1089588) (lf 50031738707987)) (node (lf 127005338427555) (lf 53332287332377) (lf 105564391079976) (lf 127005338427555)) (node (lf 30789882642452) (lf 9445746397716005191888) (lf 14630715482) (lf 30789882642452))) (node (node (lf 1433759) (lf 106115691421873) (lf 991319) (lf 1433759)) (node (lf 12684861595) (lf 14832738507) (lf 11275395112) (lf 12684861595)) (node (lf 102816082665643) (lf 999920078253801626) (lf 17046683700) (lf 102816082665643)) (node (lf 66524816023607) (lf 62129454243913) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 46732801122323) (lf 13624729795) (lf 141304358756543) (lf 46732801122323)) (node (lf 14966841503) (lf 53331750412361) (lf 11275477032) (lf 14966841503)) (node (lf 12685025453) (lf 121510666272924) (lf 128655343566906) (lf 12685025453)) (node (lf 1531963) (lf 129758144315562) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1122437) (lf 105565801365660) (lf 132507192090855) (lf 1122437)) (node (lf 3246879176145877778452) (lf 8486466157489704943750) (lf 3326221) (lf 3246879176145877778452)) (node (lf 1351717) (lf 118761685827734) (lf 10200973336) (lf 1351717)) (node (lf 62126769446953) (lf 140202699579599) (lf 17046683732) (lf 62126769446953))) (node (node (lf 1679505) (lf 105015911309487) (lf 9372022478413690945710) (lf 1679505)) (node (lf 102815008776339) (lf 120410282221763) (lf 12885991488) (lf 102815008776339)) (node (lf 8486285992611741450374) (lf 66526963769417) (lf 139649252048936) (lf 8486285992611741450374)) (node (lf 101717107859607) (lf 9445746397715736690848) (lf 139653010145376) (lf 101717107859607))) (node (node (lf 270353) (lf 141300197728441) (lf 1040439) (lf 270353)) (node (lf 14832345237) (lf 14832738501) (lf 12483354682) (lf 14832345237)) (node (lf 129205167022243) (lf 53332555817045) (lf 12214501430) (lf 129205167022243)) (node (lf 35737953542169) (lf 15638257865) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 83572884127876) (lf 46734412161093) (lf 140754602934462) (lf 83572884127876)) (node (lf 53330676293657) (lf 62128917192777) (lf 12483436602) (lf 53330676293657)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 117660629778496) (lf 8707709976289488486564)) (node (lf 104466222637226) (lf 7315742797) (lf 104466222637226) (lf 104466222637226))))) (node (node (node (node (lf 1335429) (lf 35738222026805) (lf 16175177963) (lf 1335429)) (node (lf 118207768879251) (lf 118210990497987) (lf 141304358904001) (lf 118207768879251)) (node (lf 123708011454623) (lf 8265082710607389065360) (lf 14362484822) (lf 123708011454623)) (node (lf 12819243183) (lf 123710025195679) (lf 139650862661696) (lf 12819243183))) (node (node (lf 1237127) (lf 69823350956091) (lf 132507192058031) (lf 1237127)) (node (lf 119309428007061) (lf 114912455614601) (lf 3227973) (lf 119309428007061)) (node (lf 774711505958748292) (lf 66526426882133) (lf 117657945423896) (lf 774711505958748292)) (node (lf 132504104607917) (lf 436900847076180048) (lf 131955757547606) (lf 132504104607917))) (node (node (lf 9961593105864873607174) (lf 140200551833775) (lf 9445818464107210014896) (lf 9961593105864873607174)) (node (lf 981886983952629915) (lf 129207314768067) (lf 15436128358) (lf 981886983952629915)) (node (lf 8560118009301034123428) (lf 119311441666201) (lf 14362001460) (lf 8560118009301034123428)) (node (lf 855785096552431766) (lf 129757942939812) (lf 15704457322) (lf 855785096552431766))) (node (node (lf 1204243) (lf 9445602264933595545760) (lf 884828) (lf 1204243)) (node (lf 10805829787) (lf 16040730831) (lf 15436144742) (lf 10805829787)) (node (lf 4094009381) (lf 6510321693) (lf 128655075131446) (lf 4094009381)) (node (lf 66524816023593) (lf 16175145161) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 1597575) (lf 4094124061) (lf 15906726061) (lf 1597575)) (node (lf 118208171532435) (lf 118211393151171) (lf 141303352131776) (lf 118208171532435)) (node (lf 8264866511433774596240) (lf 50583441154068) (lf 15436226662) (lf 8264866511433774596240)) (node (lf 16040452267) (lf 140202833862863) (lf 14362001492) (lf 16040452267))) (node (node (lf 110512261243017) (lf 106115691405471) (lf 131407411994831) (lf 110512261243017)) (node (lf 7969822190145161560200) (lf 8560262142083443769480) (lf 1106053) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 66526426882073) (lf 139648178307096) (lf 100617059377319)) (node (lf 33538930286613) (lf 141302345474265) (lf 126458467762266) (lf 33538930286613))) (node (node (lf 1302663) (lf 292768064666533936) (lf 9445818463007429755056) (lf 1302663)) (node (lf 6241624093) (lf 6241755205) (lf 17046683653) (lf 6241624093)) (node (lf 58827831877675) (lf 51683221266506) (lf 15704342580) (lf 58827831877675)) (node (lf 31339772813353) (lf 1071984270166769830) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 10403111059) (lf 1597507) (lf 2089087) (lf 10403111059)) (node (lf 14966579355) (lf 14966972615) (lf 17046683655) (lf 14966579355)) (node (lf 12684992683) (lf 123709890977949) (lf 105565599039546) (lf 12684992683)) (node (lf 101717107875993) (lf 60480388161578) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 873787397950718084) (lf 106115557187757) (lf 1957999) (lf 873787397950718084)) (node (lf 7895918115861830975622) (lf 7896134315035445444742) (lf 3178765) (lf 7895918115861830975622)) (node (lf 11476967587) (lf 122609976533143) (lf 1187960) (lf 11476967587)) (node (lf 8781505959783715651750) (lf 122610245099679) (lf 15704342612) (lf 8781505959783715651750))) (node (node (lf 9887797121271134814212) (lf 140200686117047) (lf 140203773452495) (lf 9887797121271134814212)) (node (lf 102815008792731) (lf 58829979607107) (lf 12214255621) (lf 102815008792731)) (node (lf 127005875298467) (lf 66526426865737) (lf 117659019165736) (lf 127005875298467)) (node (lf 32988905898004) (lf 8302034753247350751392) (lf 139652607492186) (lf 32988905898004))) (node (node (lf 1695903) (lf 141300197744829) (lf 991287) (lf 1695903)) (node (lf 14832345243) (lf 15906480331) (lf 1105972) (lf 14832345243)) (node (lf 129205167038635) (lf 122060556427418) (lf 102266795671606) (lf 129205167038635)) (node (lf 66524279136297) (lf 66528037642313) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 46732801155093) (lf 111063963566275) (lf 140203773386943) (lf 46732801155093)) (node (lf 8191210140627843104918) (lf 62128917192783) (lf 1187892) (lf 8191210140627843104918)) (node (lf 15906250925) (lf 123160135041180) (lf 131953878499386) (lf 15906250925)) (node (lf 34088887476266) (lf 130857655943338) (lf 34088887476266) (lf 34088887476266)))) (node (node (node (lf 1220741) (lf 103916332482716) (lf 140203907735787) (lf 1220741)) (node (lf 3246879172297385738248) (lf 1646665) (lf 3211535) (lf 3246879172297385738248)) (node (lf 29139809902627) (lf 999917878962077846) (lf 100065759117336) (lf 29139809902627)) (node (lf 106114751783081) (lf 140202699579551) (lf 119861129461846) (lf 106114751783081))) (node (node (lf 1417373) (lf 105015911309471) (lf 1974385) (lf 1417373)) (node (lf 120409073901723) (lf 129206375243971) (lf 14362001413) (lf 120409073901723)) (node (lf 1384489) (lf 66526963769369) (lf 12214255668) (lf 1384489)) (node (lf 105015642742935) (lf 9445746396616225063072) (lf 128658296356966) (lf 105015642742935))) (node (node (lf 1187977) (lf 106115557105825) (lf 843863) (lf 1187977)) (node (lf 14832607389) (lf 15906611405) (lf 12886007872) (lf 14832607389)) (node (lf 837765199746654370) (lf 6510321755) (lf 117659958689846) (lf 837765199746654370)) (node (lf 66524816023605) (lf 15638257833) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 85771907383428) (lf 11953832472922519257092) (lf 1153061708313116862) (lf 85771907383428)) (node (lf 87046200935750735069642768) (lf 132506252353743) (lf 12886089792) (lf 87046200935750735069642768)) (node (lf 1433647) (lf 69825498701911) (lf 126456722931776) (lf 1433647)) (node (lf 104466222637210) (lf 7315742765) (lf 104466222637210) (lf 104466222637210))))) (node (node (node (node (lf 1597573) (lf 4362575931) (lf 132507057873101) (lf 1597573)) (node (lf 100615985504407) (lf 118211393167559) (lf 141304358772929) (lf 100615985504407)) (node (lf 106113677893785) (lf 8855378520966094717072) (lf 14630920282) (lf 106113677893785)) (node (lf 16040468655) (lf 123710025162959) (lf 13422461000) (lf 16040468655))) (node (node (lf 1368199) (lf 69823216705591) (lf 140203907735759) (lf 1368199)) (node (lf 6789122479188201341064) (lf 8560262142083443769540) (lf 3342701) (lf 6789122479188201341064)) (node (lf 1368103) (lf 48934106603545) (lf 123155503644696) (lf 1368103)) (node (lf 132504104607913) (lf 436900847076180000) (lf 14362280022) (lf 132504104607913))) (node (node (lf 1302673) (lf 140200551833759) (lf 8892402629997261095088) (lf 1302673)) (node (lf 4093911069) (lf 981897982156300482) (lf 16107217008) (lf 4093911069)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 14630469684) (lf 8560118009301034123400)) (node (lf 104465886920854) (lf 131407143297191) (lf 16107110512) (lf 104465886920854))) (node (node (lf 1812111379) (lf 9445602264933595480224) (lf 884796) (lf 1812111379)) (node (lf 10805829783) (lf 13893198023) (lf 16107233392) (lf 10805829783)) (node (lf 7315365933) (lf 6241820749) (lf 131953610063926) (lf 7315365933)) (node (lf 66524279021593) (lf 16175145129) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 1335443) (lf 4362575925) (lf 16175177933) (lf 1335443)) (node (lf 118209782145171) (lf 127007486173379) (lf 3162371) (lf 118209782145171)) (node (lf 1335331) (lf 48384216432660) (lf 15704662122) (lf 1335331)) (node (lf 12819226791) (lf 140202833862815) (lf 14630469716) (lf 12819226791))) (node (node (lf 6198790635083801870468) (lf 140200686117051) (lf 131407411994799) (lf 6198790635083801870468)) (node (lf 1269787) (lf 8560262142083443753096) (lf 1187973) (lf 1269787)) (node (lf 127005338443943) (lf 53332287332425) (lf 11274715176) (lf 127005338443943)) (node (lf 32989107363876) (lf 123709890961569) (lf 128657491050586) (lf 32989107363876))) (node (node (lf 1433735) (lf 292768064666533920) (lf 1040505) (lf 1433735)) (node (lf 10805813403) (lf 7315628109) (lf 17046741118) (lf 10805813403)) (node (lf 58827831861283) (lf 51683221266458) (lf 16107044916) (lf 58827831861283)) (node (lf 31339772813337) (lf 127558852591782) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 84672462880915) (lf 13356277955) (lf 141304358887647) (lf 84672462880915)) (node (lf 12819095703) (lf 16040714439) (lf 17046757502) (lf 12819095703)) (node (lf 15906218155) (lf 123160135155916) (lf 117660227125306) (lf 15906218155)) (node (lf 106115288604825) (lf 130857723322570) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 172037) (lf 106115557187741) (lf 62129856929895) (lf 172037)) (node (lf 7896026205551422750854) (lf 8486430125394151096454) (lf 3195149) (lf 7896026205551422750854)) (node (lf 11476983971) (lf 122060287959238) (lf 17046683665) (lf 11476983971)) (node (lf 1450033) (lf 140202699612367) (lf 16107044948) (lf 1450033))) (node (node (lf 1286289) (lf 140200686117039) (lf 140203773452463) (lf 1286289)) (node (lf 102814874558611) (lf 120410416455883) (lf 12214902838) (lf 102814874558611)) (node (lf 127005875364007) (lf 48933972287513) (lf 126455112319016) (lf 127005875364007)) (node (lf 1499191) (lf 9445746397716005191840) (lf 126458870415456) (lf 1499191))) (node (node (lf 1695919) (lf 106115557171377) (lf 1040487) (lf 1695919)) (node (lf 12684894365) (lf 14027432133) (lf 12214255623) (lf 12684894365)) (node (lf 102816082649251) (lf 122060489179290) (lf 105565330604086) (lf 102816082649251)) (node (lf 66524279136281) (lf 66528037642281) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 46732801187861) (lf 1613893) (lf 140754603065566) (lf 46732801187861)) (node (lf 1318945) (lf 53331750395977) (lf 12214255633) (lf 1318945)) (node (lf 12684992677) (lf 1826911) (lf 12483231802) (lf 12684992677)) (node (lf 34088887476250) (lf 1941613) (lf 34088887476250) (lf 34088887476250)))) (node (node (node (lf 1351813) (lf 105565801250972) (lf 132507192090831) (lf 1351813)) (node (lf 3246879176145877778440) (lf 114912455614661) (lf 3211553) (lf 3246879176145877778440)) (node (lf 11342749859) (lf 122060220711062) (lf 105563317338136) (lf 11342749859)) (node (lf 132503030849705) (lf 8265145767599913156766) (lf 123159664394326) (lf 132503030849705))) (node (node (lf 1679517) (lf 140200551866551) (lf 508967238281003088) (lf 1679517)) (node (lf 120409073868947) (lf 129207314784459) (lf 14362386518) (lf 120409073868947)) (node (lf 3837174995301750325256) (lf 66526426767385) (lf 12482723892) (lf 3837174995301750325256)) (node (lf 104465954168998) (lf 1908933) (lf 131956831289446) (lf 104465954168998))) (node (node (lf 1319057) (lf 106115288670369) (lf 843831) (lf 1319057)) (node (lf 1302559) (lf 8707854109071898132676) (lf 14362001415) (lf 1302559)) (node (lf 1053937981860438178) (lf 6241869909) (lf 119858981978166) (lf 1053937981860438178)) (node (lf 31339638497305) (lf 132506789404873) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 85772108734596) (lf 13490495683) (lf 1153061708313116862) (lf 85772108734596)) (node (lf 87046201075363972919820304) (lf 123709085556937) (lf 13422960712) (lf 87046201075363972919820304)) (node (lf 4228243499) (lf 123710025195735) (lf 128655746220096) (lf 4228243499)) (node (lf 855787295844155546) (lf 7584194637) (lf 855787295844155546) (lf 855787295844155546))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc62283c071040a06c2277c11b0c690bde17b83a489d7066c12644e783d6139604581c089c7066c0ec824c89c30bbc14a44a18a0e0034004800b094113762d1842b0b41136e26d81e503ba14ba26dc53303c215020eac4db03aa078429e44db8a5e074429844d98b720d742d9449787360e7400642f982b6125a17ac2f905ea011226ac18d03220462099c13307a1134e17682e904e9105e20b83ea89a303c404a401b80ba006a265c08f0381131e014802707a1130608a84c082df0fbc0b783f4898305ac00f4015898e005225fc4bf09c112ee25d84dc897312dc26c44b38996138a258c4cf09b512be25984d4895b131426944ab89621342251c4b90955128626084a280b312bc02c4023895e128200dc01b004500be00d802e8063006c0184059895a0162006c00d00b1002e00580588013002402c401589ce0052270c4e10029137626e801489b3136400a44e389d6005226dc4ef0029135626a801489a7139400a44d189a60052255c4db0029128e27180148943134400a404f809e0052026c04d002900a60148014804f009c00a405180a20052012c025002900d62518034893712ac2504035893600d224cc49900691786006861e88ff00a43334309847e17ca183c0290cc909f60f5866081ff121423f405b80b603fa07ec05b01f9006600c827c85b7018c32f402180420b6a14dc06306110a66014829a852b00a414a429780520a62019c029052d008e0118032860b018c182407b80c60c1a00ec01d00f501f600e807c835701840d541a980c206a2017c023005d00c60118030850700a42f04093804a024a04ac025012904e60138138812f009404b413b80420a0a03fc01d00fd0496013813a803f007c09240cf80be033a035c01d00d519061688640849f03ec0ed824e8d0f010410f4685805a02aa341c29307a11a0616183ee8cff1114172844c8cef19dc2cb467d805a02b233dc123029119e607681fc880f101c204804286cb107423c421386ca084c23446778b2a19d61fc84668ce70d2418c458f86ba163a254c35d0c65129625484a481a305640fd406b80d6034403e4671822e07ea337c42b090119b623383f7078904360ad81fa81cb0e4c24040cf81ca033c086460d86ba119224bc20103f6034c24b441188221832335c131037d157622984550ab919a609a81c68ccf0a5417082ef088d199611e85e084ab096c12a81be87a70bec20b83d30cc70fe421f46618466021c0e0465f85b20c122fec0270bf91976214824108f1196e123839d08f5191627580588c8309c41644627890211dc117848c814b145428280a50c510ad6031806107ee0f6422640a58c8a189c28880a506b2120c23b841d0569189e2808641064200dc01d83590c4e0dd232cc42b08ed19060a68657014a0c6404584f1011e020418b84af09a20d64145829109fe005419f81350c8218cc28784f50c6e13ec0ad811909ea140403a811f013a00ac27946418c8213d232bc45509f1192e02384d1012601b40fe43298652192a32ac2770615194e11f84788ca30bec19d83a48c870cf4321464f80ea06ca326c32f0c970bec1d24649811607ac055464180be01740e481e309e2022c05540a58c8200ec01b837506fe0dca051c0a5014601ba323c1e309e9191601d803706e9190e07d83a68c8318b4282463f8336110231ec13507a1124e09a83ce808b124c022463583ba08140d74495892a00d2248c501092214241b084f5056613f431a86398a32113c28a46358a1e1244284836109ea18e431a863b840611a231cc22f09f618de10484688c6b018402f8267090a1444319c3f908c918c611a862b82621882248c4910a2a18b4282834309e2140427a81e300ea13d4287862b07f2144424484fd0c5f083c0d8462d88a61452315c4f508ce083c27e84870c53113c28c44918a2a18a4280400189220002314c62900c6017c1dc862b06be141c1bf84530a0918ae19084530a0a189e1a186268c5300ec01b835906ea0eb415a462789e213d4312c07506190ad6232850f00c601841fb83f90a22086c22642b3841e11a210dc51507b20536228850c816701d40d840b1829a053c1a7834d016202cc15a82b30bb5086610d803d0431182e180860a8c47109409983ca8c4307a40df46138526184a16dc2db0505187e148861f07920c7c21284230122016230fc01305220f241e7842502711876212844a8c37077c01580a085470c64151831e88ff08dc214847e8c330d1c1dd461785120f2230ac1310385184e21183c88c230a2c18d4127824e070a307c20903ed183620780428c17103c226460984520702303c1310795181611f81fc8c070e6c300c43508ed17fe14583c88bfb063c02c45fb86fe0c622fcc38908f517de145831c8beb0e4c1aa45f3838217c612d81fc8bdf081c23445ed83d207122f5c393063d17a61ae84688bcf0bf41dc45e585160f3a2f0c2ef0bc1178e0ad83f48bc3064c02c45df84860e7424045dd817e0d5224ec2410401125e1f883f502f20b540214493893a123e01a8493092d000624780008bb7000401a848f095612522ecc2c3072e0d422ebc20f08cd175614583168ba702bc038806e8ba309c41f745cf82620f3a2e6c1dd0aad0cae0e9855703ba14f20e9c1d103a61502191c3230b9a163419585908b9b0cc4192859e864716642d383230b71) (q (ReplayFast.packedGroup 6 0x1d40ed8004856b091415a42f3873610c423b42b5886611e2157c0ef05050a660c88039804600e2138c023073a125c00580090806009c01281c684b70dbc01f837084371094179415d88560f420a6c1890ccd029617386ee812f01b435040638046002c004800d09590186011800b0012003425d405f8c2e012a02ec06d0965012e0118009001a002c26340498a7204c42e0404783da14d422985388077008c2fe4039801618d2011c04b008e012404b8509095e008c362850080471454280802309e613f404b850906c2195c0258049008e12bc31b84fb0c761282011c04b0092011c25780970a12078401d85010662025c284815d07ee14041b0813d004619541e2402382ba0fdc280802309fe018c02e80390096046c1e1801f09820abc154801309220fc402f84f10dee141414c84590de5017e0258049008e193c257403b804613fc1ed814c8047025c284802309fa0124023804b0ce5008e28a815d0c72008c2888485056a0532011c02302ba0fdc1fc850f009600ec22a845108a613e42868505046a10ac24083ef0ba20e9201bc2710275008e10d815d07ee025c284850106c214540258049008e12bc0318061056613f40118511089a121431440238a2a012c0248047095e025c284850106c2086c0ae83f7078a0acc27e863709f618b40528505053a10f41fc86510a1e0ddc0118037045e11ec12d81fb00be130212dc15d07ee0f1408d820304b61b6c37084f109f2022c37840378092012c28c843907e200dc1f740238a2a05741fc850f07ee18b4052821b053a1be401186288df314540ae83f90a1e086c1fb83c509820fc421586288c9708fc0df421b8c96086c288464b8a2a025c2848049008e012c32584fd0ce7140436284ae8c9705741fc850f012e142402480470096140425783610c9a18dc1bb84fb0c5208bc240842b0299017e04b806100be128413081ef0c9619ca37bc06300ba0d14157415d812e14240ae85008deb01d40e781b08de710ac28c46f1809200e40e081c308e208fc33383f08beb056c1f84023809200e4025803b08560fc41f783cb079209cc0958667052a008c16380bf0be91af611a86208943018402f81e9045209820aec36108c900de04b85090092011c025837706f612841aa82c5006d03060ed86bc806f011c01b815d001e056c060415d809200e401180bf02b91bbe1398032812f025c280427b86ce09ec18540978c72025c31685050686018c02f8505014a0e241da46ed869a119415883f707dd191e11a847a812f18b428a84f10c8e025c02480470096113c28c848709fa1af42574097812e18a2375c20708cd191e32384f08dd30b141a845cf87ba173a357c35f08c91a5e1b08632812f14141c4869680d302b40558069012d0ffe15686af055d0f860ad83f2841b119423483ff041a12521d2c393058d0bde16e80dd00850bce1f080c7825e0f2a022c2f7074a0e9c17980c700891b9e11c847a894f08dc23c440389f2002c004800d097100d601a84a708051b962d286a98ade138c2bd400380061aa234cc0030d31161e00185868817000c205465f8006197a31ac0030c691986001866085f3000c17c404f8006013a026c00300990096001802480a3000c02840278006009a014c0030051131e00184c68823000c20844078006101a021c00300851b8e20a83ea8dc307440d746db83c602ca35ac2350bd9133e11a86a2898b10bc35844b7885611e2259c0e9012903ee1f0860681370eb41aa40598122071a003c2fd0885001607d809a80071b6c0038005000612cc25b845108a6113c26284bf099e01640e380910d6a1b7e1e88315090101660018007000a12cc22984bf08a2131436d844f099e1a9425b813700b20e7404884810dbb0f1c18f46db800e001400184b3096e1144229844f098a12fc2678245048e016435a86d985260e6c36bc3d1037a0c7a36ac0750d911b4e0f5808b0c111b4604583430bf51b3e11f84808d9b121411a84788bb709e42ed46cb86be11a2364c35f06191b1e12081fa8d8b0d8415946c386b60aca35ac4350d691b061c486bf86860c6224ec15909391af610780b288030c9c31242118422100225bc4b7000e0014001845509651aee1cc83508d4f01d435346b9845e11ea35bc37709010ca61bc83288d6b10dc02c46b38412119a358c15907e1102e206840b00851abe13782988d5b07f40b682008d5708fc0fd46a986aa0d5c06e82d300851a9e10481b08d4b0e6c21a84808d47121c2fc46a181d2024a2c3c00b001a009219fc33f0b0d1a7e09d83c4877b106c1e5416186020ef20a8c26f02750446088816102a11a7634885988be7042c0f585f28d37076c059469987160e1c31a469780be018c05283b88c93042c1a186488d2b07840ec85828d27081427545d586821752105c20b08031004233469183be02ca271c20509c51a3e2dc868b0b3113d609b83d083670f6c2ff411d823a06ca0b1c20b08ce058c0fa44af89ea0024006800b095d1a36346859a8b1f0d842c74363801612ca17bc36305ed1a362dd868b86c218da344c3df0bfd199e08b815c849f0814127466581161842330c65f026a0c7c1c886348c230d14308465f826a0a4c31a443f815e0d5217ac07306190666220843f03320bd231ac00d0012009a30fc35b0a6517ce04580a88a670ccc312452f8116) (ReplayFast.packedGroup 6 0xc5425d40cd852200a2062c0910c69028e098801900b201ac12286790b9d01be36f839b001101ae02c81c70a0218d4035802480cb0ce419a852080b3091c02c4019889e11442e184530b5200642c2806500de022c048852d014604dc2d58039062e0e441c383770b6a16ec321835b0b35028e037844f08a2170c22985a9011e022c04880650aa600642c280a3018a0a4c1488371096206fc0f883dd023e0f2a062c44f08a616a422885c30aa600642c2806500de028c22784510b86114c2d4806f011600640df85cf03e1028e047809101460c5c06283d081470a4c14880cd096101be229844f0b52019418c84510b860c6c148806f038e03cc1498553003216140ee80cd014612c2066c00b0476062c2bc84ef0231028e1108009047615e410281b10ba607da037c44f08a2170c22985a900ca0c6c145858b05220c6409b81350b56178425880ed0b7601bc19d80710de6166a032c44f0aa600642c281dd08a2170c22985a900ca0a44189811d024e04dc09a85ab096203340e081f10686028c2cd85bb01761a2c2bc40cd819a03ac2bc850700dd049e2a983130386071c0f880cd06861a342bc411d889e11442e184530b5201941898553003216140ee81310c2a071c0f6852d019a15e410280b30b3503361498307047608f40254065889e154c00c858508a616a4032808b0a5a113c060859a818b1b84377406588a6113c2d4831f06ee154c00c858508a2170c03286650686162c2cd85bb018a17241ec861307920334070c299079d03361ca86c30b6903161b0865080cb113c22885c30b9e14ec22985a9063e154c00c858503ba01942e481f107ae03142c583db0bfe0f3c17884b30531031629685850a7607c40cd802b024e04fa032c3d90c260f3c1e48131053207c4259405b812208cc0e3401d852608cc11886dc8033113c2cd801d00ca092c22784510b86114c2d4805b011614b400c853b013b04c40f4862b07ba0aba02dc24b089e11442e184530b521be429d80190a5a07ac0e184d309c90066227855303c2145c22885c3099a114c2d4807506720c3418786910c9e0b3406681650932123c252849f0032162c04e861b01c20d8402d4019853a0a2c1ed8019092609b42584065889e13b428b855308a2170c26684530b52019404786f90a760784062852d005e01d419c830d061e1bcc348864f023a0b3406682770b76059424a800104f2162c145834107b60aaa062c08f0df21bec0378011001e19940f5862904fa006c36d80a70b1e031200ec44f0b3601c400e85bb06621bce1b0830c8de3022c30a406b85220f4200ec44f08a2170c22985a900d6007403fc08b0de101ae03580710b361bcc296807f0672036c36485b506fe0d5237dc1370462140237cc1e90c291bde11481fc8de7023c378c66503d6192430a801a8db7070c04784b089a7134c36d46ef81e60bc40c98009001a12c2370c2f101e6064c00546df811e0c7a36ec00b0cf11b6e09a84b0885b10bc21683708daf108c21283708d43112c221817503511a661ce80910db91a0e210848508f919e61488293001200a2339c135001610d4341466784420b9c22885930712114410385ef0d9607dc1ac85ad015e0d4a25fc00d0012002c25f4661826e16ac18f443f8bde07dc1ac843e8cbf10c4240409d83ce00ac04e4657879604dc02f464585c20a5231dc1a908fd18e609b8245037d18d621a843706e1125e24b831e820f0a1c18e40c5820e0312269c44f08a2170c09b84530b52022c148831b063e166c190834301e616ec01d858f09a616d413b835b061518b60c181aa8c5307ac304462186aa0d4405c82bf0085158e22884550ac513861e584e1079d185e1ed82948bfb10dc23c4217842e085402145e587b6017a17bc229037d008e01182f68007008c00145e180461a62205c023081516ae011865e8b1f008c33042f980460be2005c023001500260118008801b008c00644978046125a208c02308210c1e0118306880f008c203458780461782017c023005d00c601180308507008c14140438046010a144c3df08460a241e64547804600e4004800d001600a41e6454183da139229fc4830bf10d8e011800d06c51466011839707321912157c02303860f3c15783ca8a2b09040fd818d0901144607986788a1f064409c44a38046002c004800d094514361738273058d142600982c102bd14161f185e48a03023c0e3411f823e135225dc437090112be2a884bb08aa114c227853d0a8a154c09881c70d4a024425784370dbd13fe1ec83ca89e705541f844bb8976154c227855083af075c29e44bb897613cc1cd854508a61542279c4f309fb091c12284ae897712ec2a784f3047e091c11a82450a7e12bc2a086eb0bde0fe41ac854d0bb2151c27dc35f0a8513e61fc83ea89e714f422a855089e3042c1dd44bb8aa212ec21084510a9512ee1108477090612142a4854109e2090c25d44f188ee120c24284f309e212ba279c5410a92088412084bb8a7e081c2f781f706b20d7405784ba89e3154422a845108a614f42a5854505261b5a263c42708ed0fa61f4844c89770d542a344b381e203cc0e044a1825a1882248c137079510e607983cb07920bb401d43c382ee07ea1d2c2d305910926077824886e3008c0048586815b163c2c8835f0b5501f6042807d01590dbe09681be800b))) (q (ReplayFast.packedGroup 6 0x5400c824b0072113c2b58563086e15742468389090100e62278455002a15ac11082370482155c2aa80450a62115400a80190ace081c01c4045802a1154227856b0ac610dc0c7812680730794275401988aa0054227856b0ac600642ab8485084211dc22a80150aba113c2b58563084200642ab8485073a0e6c2538402803300542b1855d07b2184c22784550ad610840d9855909ae13dc25a801906ee0e241ce83930ac2012c2af833b02fa0d741d3846508d203e40b38044803300542b1855d07b2184c22784550ad610841e580190076120200cc01508aa14f400a855d089e11542b585630842177c2aa855b08ee120c3458560802b114c00c8063002a151401c8421008e1b342bd809908f2120c2cf83d907960f2409b82ed097e0e642ce835d056502662108245048e12fc176806f87b20f22023c453008e005429a8063003200e42108481048a091c25f85450d9e15bc1048477090a15ec11081e107b217941e4828f0bae09341fb819708fd00e62298019002a011c29a854500de00e424086cf044208d4372403981660fdc1bb8453002a02642cf806f0b4a006403183f90b460fbc15882e9018a04dc01c83990b3a0d741a640b388a6005404c859f0032151405986b308ce18342b782030b3a14441cb84be816702640378453002a0064031854500ae014c09b8245073e11e424686b308ce15bc101864b0c0a071c0f580bf012902660378453008e005429a85a50032018c2a2809901660e3425f8137048a11e4243857b0bae03161fb83f90b4605741f783cb04e6185a059c47709021b3c24382210d510266123838f090101be2298047002a14d42d283d700c600642288415086a10dc26e84bf048e01bc23d8099090e15ec1fc863e8133005422985a50032018c21b8435097e037c22884dd082a011c29a83d70a8a137c28184bd0b3e0fe41098211033101be00c8453002a018c21b8435097e114426e8399071e1674254859e80c303b4100851102da057a00ac063008e006422a801507360184239846f04e201ae09b81c700d60c540994061802a0e6c1ce806108f209140254061802a0e6c21b847504e10056037806108ee108400a406f801e1b7c0378245048e19e2037c6df09020f1c280406180c212040628669019a0c7a030c245048e11c433986790096014408c81bd07a10056301864708f602cc26d8221047e091412384fd094619cc004806109561a4c00a406388a202642df812908a6168400c80630a7e0322031c06f02520d642288019013216fc07e85ad06aa02bc2a580630b7a038c2318221047e07dc2b840fd86be164a071c3510562038c371848081c708fc359857080c70d6420e848108ee0914123848300c616dc1ae85d90b590266228812908a6168400c80990afa133c064c5b706c2164a04cc4510032152c023853703c204f421e812900de142c26184530b42092c107819b049a094433a85d70422038c06485bd059e197c247848108f6127c219848d00c60e8c04880fd038202640f8413d844208fc11a857109c615f2094c451003201bc09e85ad0a9604a42be82350c8e12142df863708d218cc2b882030b7a07f428a865f017a018a09ec451027a16dc22985a10a96006415984cf0af904fe0458343063a17e423b8247050504f62288019025215f411a84530b42152c27385290c3e164a094c4510566152a037c4510a96114c2d0801906ee0e241c985b70b5a0d742348637069e080c2b880af0c09011e228804700de164a060c2090ce902ce1228247001901be023801908a61634098805900de19cc21b812680df04c402c806b048a19e41e882450cf2031423a831e808f011c22884af0a95011e00c8453008e07240ee81e300de04c405986bd0af502ce09886310a3e022c0e1406f808e078c0ee801908a2114c2d0857d0a5208d42a0404788a2114c02385a100de022c29480c1016616da060c4510032011c22985a100de022c2948075099e18bc2be40b380ea0ce4379406f88a6114402385a10032030409e80b30dbe0e7403740b388a2011c00c84530b4202cc06081290b6e0d84008803307360bbc36786370ae104a600883890dbe0c64019834305de14a436786a70ae10306228804708a6168400c80c1048e0e7409484ad063e09bc02c81c1028207a40a1857d041e19b2094c12900b1030622880470166114c2d0801901820e2409f84ad02521ad40e3857d047e09142b8800b0cce0c7a09fc45308a2011c2d080190232091409681c68183114c22885a1003216dc06084ad0232091409681c503da14a41a48319072614cc1ad85ac823300341468496818304a435a81c7038615f4110823f03da15c412785288167114402380190232030425681290d6a071c0e1857d047e07b42b88529040a02ca060c45308a2011c2d08019027a04fc123845308a2011c2d08541099614a40f480c10af904fe004828700dd04f6122812d0a01046622984510b420064142831b0bd60d141a085ad0a52187c2db40a387f2175a023c1310032114c05181190af6011c12381c701d2021c292807502c9011e0518453023215ec098813d003204fc0e381bf008e149404a807500da05960d88203040a18142b7413f88a604c400c8245097e10d4093c3dd0795047604381c4823318c400c40a38032028c09880590ce6091421b83d1038e) (q (ReplayFast.packedGroup 6 0x75e095832b0aa1065e0cb81d70a350cf61738273067907be0f78684851b0a3436342a9805e0aa20b2c16504f50f56103867487a3068c33d43cd890a0e62063c437018d0f0e2eb86b30ad90e9e1828446825f04bc1e643a5848a17f21d1c24509010e5e1cb8600873308dc2fe437d886a0a3c1e4400b8c46002a1bac16902bd0cce17682f10791061e19982008307061c0c183ca86e306240c683ca86df055420483f0828f00fc343402986d200ec14183ca804f009c01483ce801b0034005814686d30f3c14c83c886cf0bac17383c886c70f2c17783ce86b706a40b4817303f50a362ee815702a60a34027435382aa102c1f9434f80ea06d20cfc2dd0825051e0148025063d04b60cf812d028d0cfe0488370867b0d5c1d28354867708ec1b7412382460f12199c6ad02bd0be61cc8249848611ea0b2c24302c9071617c80bf0939059605e81c500a60e640b282c504910be6219815905f20b141fa4313890a0c4c14e851904720b52189c48508f60a7411c42db85b6111216ac42908f1038e20280e282070d1c08183b6841b082c106406b848a01aa030c0f300c1062e2158313096e180c23b839d0096062c1fa80e305aa00ec28683d083cb08ac0f2406b886e01aa030c05300c109c61cd827081ab0e5c06a40058666001217cc43305f10c961c7832486730d0c2f9413f871204fa19ac0570a11008e0bc8022865b05c40bb8266839b07342a8417b824605ea11cc237047209ea193c4870c8d0c9624386e6849710c434041658486059402640d58586092c06a85d88497101c125431d848a11e217cc24105f2013a189c39308ed0c3e0428024860f0cf419c859085f702fc028426b83de042c13542f5858a05ba171c23d047609ea01cc489021600e2032c065067e148a16bc36906ce1252166c1b1057701d42cc40838106009206ac0d506ad0aae2a181d10ab5079e10481f483c307840f3851a853b0e5c263428d86aa0d4405c82bb00850a1e1ac82b106a1059605f85dd0d5a07f41ab816501ba0b4c1ba40038d5a000c0fe428586c211a213dc00906c50986310816586d60592128c3c3003d0936052831e84970b0c20f83ee8493003405e83568443160c1078550842700542e0845f0ad108462a881f98566160a0f2c1fb0302098a0f1c1a703d209820eec45d0b4d074e17182f10891072e2e286750b8d07160ad8200833704dc0df4087810e0dc2036c06d0049026604c85ca82bb05742d38599064e14aa0aec15d0b1a0cb4291419988aa15820cbc1d103c614720c7c20903f105f621281a101bd05b62dc852b066616620b3c5770c6e15420b2c36d008504e60b2813908c9059631b81618a9e18cc2a6415d86720c942924143890e13c2060c577018217120a0c46906c219da09ec01501f2172a01bc2d1006d03062e380c10aa104e62b983f90ae904ce1378294825704ac2b481cb0b0504ae0e985cc81fb005407e85ca825300542e0811988ae172a07ec4590b4d03e600a80e588b615a2071c19303160fc206fc4890891033600a80c98b4e0054062c45d0b8102ce2e385c50b32026e34b85b88133169c1be85b8812f15242a7854d0d2e150a049c0150ad211842d3408d85ae04ea031c0ef01d20802023c03f00820872022c48902c100661188268802b005422a801880730c0c30c40198072113c2ae856b008a00642ad404587360e742014019807215742b180470526100c227856b003208e42ab82430aaa03ac03185ee8033158c2ae80190ace113c2b5804501261202022c0970aba01142b086bf0032159c2b1855d008e0a2c2ac833500720a4c201844f0ad61474046830d0d920d642af80e50d76105421582b109f2159204bc0390aba158c023829308060224074828b0ab20cd4031830d0a3a023603a853c808f1574023831680c70d641af83550abd011e00c85670aba113c2b5856300c600e404c809b012e011c11c80b30366023423e40b3882a10ac2b283f90c660fac1ac835f05620d4c2af40938856159435186970ac1011e0498635001e011a04dc563064200642b3844f0ad6157401c84d709ee12d40448343068a18d42b0855907920f441b083dd0272043c29e830b04f60bd410982110bb5026618f855c811b121c1a440638aba018c046831f008a15842ae8343089e15ac049809701de02642af809b08f502662ab835f056614f2046c3170ab9018e00a855d089e11542b580450ac20e2401c8563001e018c18f8635008f0f441e483dd0271011622a80150aba158c0228559036600542ae856308aa01142ac828b0072113c2b5843508060e7403180470aae141409584b9092e022428e844f08aa00542b580390ac6157414584970102156c19880050a79018e046831e808f115400a85630aba113c2b580450ab200642b385570a620f5c0cd81b3082a10ac22083f90ac9011600a84550032159c1d185570072113c2b5855d0ac601141498403073a123432c856507f2175c29e40458ace0bec1ea83a3008a100c1ce831f01de120420a842b0cc61592022c4350736120418f8627049100e601c844f08aa00542b58563086e15740228557008e0e24243847c808f115400a855d089e15ac2b184370ac206cc2ac801508aa113c2b5855d0ac610dc01c80e50abe0d7400c85670d6e1942022c04508aa005401c844f0ad617f42b1404588aa) (ReplayFast.packedGroup 6 0x51422680310262011c0de80d7019901c620d819880cf029c0548347003501260d3833d04d2011c0828289044600c40964035802a0e0c2e580f9041206d401a8071057614aa01ac3830b9613a40cd80af041211a435982cf036a005c0658141006a12541fb80b3035e072411281d903ce183c22b8539029e019c2e0804907ce0004077824304da1382038c383041206d4038858301fa0ce43474141841211a41c1816302820d841a780150b960a0c2dc852b044e15a436880fc8223122416e40b381e602be104838308d20d6433a819b031e005426485cb0b66166434580b30b72126c07e80f906fe1b441aa852b015e04441a7418f841211a41a5836882ff16c43658596822308240fb818f02fe04421cbc487085608da1c9c5b106be165a1b1c36308d10e0e104846900060da600a8282808f098c023809a86c7000c141423788f211dc11b82d4866702b42344029866600a20cdc0150a25021e0cd808703810c5e2d7835f0b290a1e0828286847707ec11e823b04450b6e23c843908ed06ce10486f482e708d40f5810b05ba09940b982da81c318441a2828b03660f6c044831705e20382124c2d50492088a19bc477063a0b52152c491066d05960b2843a838b0e6c0e242898912069c18183e8830b120c32e812f85aa11da077c13105120f7c335861501de088c13d8185025a04bc15284468527111433f843a800f122413d800704f6088c0d0844483db07b4378402585220a4c012433d846208cc111433785aa11f2198c33101d2003a198c06d01d20042157c2af037d0cae10786ca862703bc04a41138226007a16ec10b03d609a215ac2d508f5030e1a1852e816f10ac1f7404d816e013205dc0bb0099023e047804c80f301e402640bf817e0132008c0110185003e00780c2812b003c04a40a380ae014c00680a2853f121c15a829e852b0f74025802682eb0d8429940d78682035a06cc2dd04ca098c06c8175008503ce00a85c6803b007411983cf052a06f4330402981e600a2183c39b098d0bee218843304450be605a820085eb0fb42ca42f3838206fc268800f0249082e105829e85d30b5c23c42db8c5a06fa00cc1a100310a7e3238325053d064e0c983c8853f0e3411141a985e60ad432d822282e305c40d4408d853e023216ac38d05a90b5e178800c85ab0e3c11142c985da03c4111411d83da047214ec1e90c1107161ce822282db0a4418b83870636071418b40e781ce0ed206ac0d502d90a56199836880cb01942958599066e1622146c0f100d108b6116822280a30c7c18c828b0691013e20c85c6809b0134028804f04450a1e10b822d04cd0a0e2cc835f0b6509ee2128423044506ae243839882d305a40d5424b88421a22121c127004e04c42e7828301de070a120c2470447005413d421d881a13ca042c3410bed00960448085001600920c1c0eb0306109416d41c5862a03c41b441938a1e0f3a08fc6110d12022436b40278b9e0a4409883dd06c6049c28080270cd2047c19f416585de0ab204bc2e9012d041e14a864500ae108c35040eb8306187206bc387020d02961b382c8812f03c4006404b8c0e173c1198282801b0e7c00183a0801311bc23880f48007000c00a8009043a15dc04b8431070611dc24382230b05002600680970706000c32c80090199003604b800307060294025800d0199029600a8097014a15dc2b4848701ae160a052c015000607140b24009812e0e0c2fc8193001203bc07585fb0bd60d5c1a080a484471bac1fb824a843b0b0c21880970706178c130835705ea0bea006c0970706028c025800d01220022051c4330745012e33782450095003604b83830bf617ac1a083ad0dd200ca001c00d00060054051829d0b8d028e00a85c5000600341cb82870b81003600a8097090e160c2e284830b8e028c2a84003802a087404b838304f6000c111800d0bf1088e0668015043a09ec00182f90aee171404b838308ee0c94210858307aa171a001c0150b8a025c24185c707f2121c2c18241002a087413d82430005035e11180970706035a139c23f08f5000e05e80970706000a10ec0970706087413980cd032717e40c98476850f0fe404b83830c660a1c20b4273886e11da10ec0970906121c00a85c50b8e160c1fc8241012e005424185c7043a1712120c6eb0aed087604b83830c6619d41ac82030519083611b82d4841710a418e420784e60a520ccc40507e1025e00a85b90b320d8404b816680b31a6402c41378b2a18cc2cb40d5860e148c1988526801b03bc075832b0bd50026004800c8167082c16b820c809719bc21582470095025e0598199012e00540b2843101aa189a059c0150166005409b416b82d6057a093c131024d066604b80150b7216640cc8237062612042e384330d2e17120ccc0150b0616642dc8361012e066412085ef0aed066623d84810852123206bc207087d025e04b80150a31025e04b80150b7216641b081c502cd02ce18980b28137098c134821702f2035c10e40978726033404b83cd028200542e2809b0b8d050600a8598826f16e42c185990d8a154204bc393019a0e4c04b842907b20f2c09b8092818f0f7406341398b8a171c2a880a30b0504be1f1812e812f0e4c066833d091a0e9404b80c1033204e41e1846302810cf61c9833d086e033219ec241091a11e2195c33d06ad)))) (q (q (ReplayFast.packedGroup 6 0xd42bb4001800207da00ec6a70aa1000600085cb003a05ac2cc805904421b2a02cc0ff0199007600085cb02d616e42a881f706ba0f64059848503f100160358058800315440fb820f0b8a001400e80010aed01ce047818905a60292005c22300160dc410640138026047c2c3400187b2014430983f70b3216e406a807307fa0fec0e6836102ea0c2c186852b04ee03840cc8589021e09e4000405188da03f200ec5990b720d84107801d07b207da00ec01d041e07dc23680fd027a05a4048818500a209f40fc401d8b720dec1078599003a0f641ed85c70c9a162200ec4c90b8a16e41bd80b10b0611b4002813d01fa14e41078599003a139c10380e58d4e14aa002c00503ed02c610280b0800b11b4107800500970f7407e813d009604c40b480910bd90016107800501f60392002c5510b3211b413d8423027a160c2dc8131044a15dc171811d038e14ac0408004844b089412784590a5607b42d3420f88da04a2106c0bf0401082e158819283cb08a40fd82f703ca098c338837483fb02f40fe411f82ae109424840d58b720354197811f0b11055e0c281570445081e0e481df09ca14aa0fac1df0a5504ae2a8812b0d2a049c29c40b1844a02c40fa406b831e10d436c405980d61a9424084bb00b2088a0fbc5c507f2171a0f8c37703e1072e0e5816a83e30d7c37641cb89f611920e1c0150aa100ee01d81c2837f04d4157404d8bea013201ec03d06a506de1a58372801f0d2c0074011869600420d9c34b04b506be1a582c683270d440d9418986aa06ca05fc0bf036502e605c81b2817b02f40d94185872a06ca0c1c385036506061c081b282ff0dfc0d9417386da06ca0b0c36b0365056e16181b282af0e440d9414b856e06ca09cc2c5036504de15f81b28027004c1488192820f041c14b411b80ae060a00bc3df0235000600b8000825f056c15340e3890e05ca06cc2310941021e19e80868047008c06c40d3890a082a025c3dd009503461558598811b09bc04640ad802a14e204cc27b024d023e1ab81b2811709840d94033863e0b84151803280e70d841084063835e0f22030c1c508e60342001c0030906107403080e3025d0186001848306c9000e00a8002807f177c2fa8159044607140304003807e107420283ef0562000c0d9809909b20d32030c2c105ce0c3c18f403f8006136407f8210801b018c355823f001a071c0c4867100e602bc030829d007e0054110407380060054039406380c6080c001846902fe19d418b40738b8a171c141863280c30494210806f07b21b3c17680610a8d018e0578203007f000c199400d847e000c006807303f50036031823f0006034c02b818d0312060436786530c9600fc0fe8255015a0614006808f062a022c0a381f105960f9c13a827f07820e9a056c23f007e07f41018015039500fe001823f00c6034c0c686cf0302015c0368331007e0b2c09c800d062a022c13a80ad01aa09dc13f83c1077e0c14223830b026d04e60318003047e034c0c68653015e121c00a813881a7061c0af803d0661018e11f800300c6055c0a5406380c6034a0a5c14b036e02bc16a83270d9e10540018161062e15fc159854c82c3000c0d9816106be0e4c1fc82f482c305842348633041e16020dbc003036e1b3c0df80910446109c00a85c509b218cc2e341bf847e000c0fb864b036e1b3c13980cd084218d424680e90be106de07881c505920b5c31e80cc81a707ec0698200833306641e2404d87e201341f74097845e06dc3678653053e0c241388096835b06b423d8207037e06440e2420788ee0c740e2416b800606ca08ac11502d507de08b80730ce107ce117866e81ff121407f820d038903fe24286e701fd034e069800e83cf108427f40d78606120c06b407380e60802043c1eb010d01260d3804881970c0c1f28442809b05640aa80cb04460ae419a804c83ab05540fd41cd845608b20d5c48703560c9411b84350445070e13d84fe837b08c413340e781e2039a0dac63906fa088a0d9c0150b6505b61a0816c828b0d0c085814482db0a2c1ef849302da023c18d41b1886607120d7c367040d01ae03581c4835b11ec25982e880ef02ec0fe407381a60cc2000c07300ee000206bc3df0842035c350419b81be0bf41808287044506662608250801b015c029800c831f091412041698c2609ec248822282c717142a681d10ac9013e02785c4813316e42d3809906f2000c2d940eb83aa14e40e685688003058c075800082c7066c24a40b181d6066c058415b868e0aa20a7c1c3062606fa07fc485060e03fa0a4c18102d105162438389076d05061c3838b044503fe07f8222823709f413d865681e707ac11a84e481df06b423440eb802a13a206bc3df01d5032e0ad8155017602d415e80428167108416d40af8906061432e842704910136026804280930f9c305401f865a007a023c091085900d600a868f070604f407e8035041211a42c180470a561b44141404784121a6c2cc4035815e00542e38035070603f409e812907b200742734035815e03cc00a868f04120054295869d002a14ac023803503e614e40248569039e02ca024c48903d20122059c015015314ac053c209059900d601a8047802a14ac10483e70d3a14e201ac01505fa122401a811b041207cc295859900ea1a440d981b10a7215a40e481a70292) (q (ReplayFast.packedGroup 6 0x2600481c503621ac2004c22f0d4605ac35c84810cbe0bec14d81010112002405a8043049a0f8405d828103660b7a022c1d7027a00e41178015004203ac06383dd008a000421580b70cde07140314045827a05ac00a81d70356007a020c5510aee08240b580c10bd20e5c2dc4039802a01aa019c1a3042a05540bd4031898a17d41f7815b027204dc0e68223042e01da017c3ef06de04dc0214007800e065c05885508043001c01081d103850086010813c80570224011c34503dd00860eb8021047203ac0e48023034e103c242809a8047075c010823902d6001c2a881cf0a560fdc07581c9003e042c24382690046067411182d502060ee416c807a80430fdc00380eb03ae008409e816b039607440e7852b00560e340858487005e03441af803108fa08bc2bb820908d500c61c6843105ca067c1dc402f834605e4135402b800e072c0e8801f02d5009e0ad81928043001c07581d7034e0f9c09e83f702d6072c242842703a2112c17e801f8c1a16e200dc0ab051a0eda003c0150ad100060fb80b30002001c00f8021004e120c00d4027800e04a2010c5c10712046200fc0070199007605f8188803711ec19b8427031d001e00d83f7000202cc00383d9003a014c08a802100aa154411d8058803b09ec07d849104460bf40b8844680370f6400380b307ee0f1400d8011004e010400f401b87ee0f641e280550c82154402c85990042006c288801d032500861ec801b000e02cc00083f70b3200841e28219028e009c029823d005600bc2498187003a02f2017c26f011a0f1c09d81c70542039a015c3d901f601bc1ad808d088d009e1ec827b00de124402f8150804302cc0bb802104f603ec08984fe804302cc003817700a60454010401d86be0072010c0550432087c17182f8803f0f6413d80fb00de124402f8133051e18ea00ec0070421006e0038359042100461ec8168800f16640088001091202cc013800700360ee417e8551067a09940e481eb0a56003c353857680370004003810b0089001e1ac80270022000424480b307ee006c01983d9000e0cf408281e304ca07ac295855101aa04141ec848902da02442c386690042007c1e2401b804e000424480b307ee007406480d30056006c2268293076206f200dc1a7034a006c01486490a560194024402b87ce006c324852b00ca00ac0d28049005100ae1f385390b12006c324852b00560194244855100ea077c01a85770452099c07b80a0805305840b98042803b009c0088001091202cc1fb830307ca0a240658039089a14ac01781a10052057401883af00ae0cf421d826504e6072400e857680af0fdc144830306b20bbc32a812e80630ab417783fe80530f942448303089a06841448039005e032c069834102c9009e0088001091202cc1fb8029004e00c418183e50682113412e83ba806300c410a806a80630374018801b0c920194295804302c2012636a85508063030c0f483e70512012401883d10085009e05980290022000424483f700ae01740b68169046604140488027077219a42c38301003e1a7a02ec05700520044000848901660fdc069806d00ba030c0f481a7051200c4096829280db08c4129829280bb00a405984e700b9015e0148203000202cc1f383e50a72006c32480570a55017629585390406015e3488550805300a42d380c50067000417e848907ee108c1ec8442805302cc19e801101fa1a0c0664011800202cc00883e507b2170401482310342044403280b300220f642e083e70a7200a4000823103420444295855103be00cc1ac86250b3100ce2a8852b001e029c2bb4029800205040ee401181660fdc000848900660cf4008802904460684088844d075201162a8800f00b100ce17e82f1088500a62e0838b03b90046003802900a603b407886690aa212cc0c3827d0b3207240728576801f000424480b307ee08a4007801103fa1bdc0fd80b90066010c0d281530336088c17882eb032500ce114801103f607f424483010066088c0c0814b0325004600682290912085c1808011040202f402b805d02fe01140c980810296088a02bc301091207040e3825704b2020402b83b880931224024400f87ee02cc000800f001a1224036809d07ce069c06c829280db085c1808551091214ac0368045010205041d983210daa1662040c1a103221122022c217060208a424482f7038e09640228311077101b610b83010b4e01b40be80c480db1544295853903be085c180800d091201b41dc80f7020a096412e8081012a1822036c2170452122402b82570c120bcc07883d9000d015e180860b0892074c1ec843a8023085c180821504521224019815f0022045c0a781c704b2025407883b8806706840c68448802308540af8141022e0ee412c82f6801f000405983f70452122429586f703f6003c0d281a102be19c40f281c704be03a402e82230282179a007c2290912099c0848105001e08a4244826303d207241338105021203dc040805701be0c04021815303fe065400881bb075611141ec85c108ba00cc2d3405780ae0a640c681c703fe004403640818a7208a4244819b0446108c17282f10cfe04941d983e5038e0c842c480810056027a07ac0bd03060622059c0b30279038605d80f481ab10042d340b383ee01ac05780008163073c29540a5806a1542035c55100b3) (ReplayFast.packedGroup 5 0x2c0018007000200542c1812b0aa207640ed84210a7214ac0f680fc80030054001800b000e0274056855103be14ac0e483d9000215dc0438629037e108c0074001802a000c0058007013a02b42a881df0a56004400086b28023002c1ec8003000e027420d807100420ef420284c1029a0f140b78017006d003e041828f00dd002e00180070252070c0058483001e00542c181db0a5604fc066400f801604a400180d3000d002e094816b0016005411085e90b71002e0948003000e072424282350359000e005816b0006070c00a8001002610841ec81e700de003c049800d024e15dc0088483054a08d412381b901ae06d4083401184120062007c00b002a0094008800e804b004c005842100de0f6401286c1001f004c00583d9002a070c0b585b906ba07e4309824b090a003a009c00b0026070a00cc5b906ba11aa009c0150426000c0068058802302bc014400f823608e40e286828017003c00a80fd02521544008822100161b2c2cc400b80160162008c00f01fa04a409e801107160f6400a804b003204141198587002600a200cc0270912042c0f5801900560154043402b87b209ec11183cb00de0bf409a828f0886020c208807900cd00a62a880a90aed004e048866901c1002e1ec817f0c2600a4009800b017a03d4039817308361014017400b87b200ec005402987b2184c0bf802b0436088c05e80f5011e05cc01480370822048a018c46507d60d64105400f802a15442dc804506ba07e400a85b9008a04f407e8129009606cc2cc803100421b4c00786ae808b00542dc8551008a160c3628598808b04f409480fd002202440c2831f05160c6413e834880630d740b3402187b2106c038840500620fbc2608367078a17440104043831606a4109403f84521b4c37b81fb019e0524133402d853a036419f402b82fe1752013c489034e07a404c8105046609a2011c157004e062405e822280430b440d7401b8036008421781408043006c023808480370a2c27a81410ba90026295861f0aa1001e04981d7000e03fc09e4007802a1544010800701d6075c0e4800901f2172c0b580d106be006c2dc802300561a2c232857700020bec1f8803f07dd00ae080802a804707240eb80eb000e002400a80f90b96006c0b580d106be154419180ef0d91006e0b5802d02160d1c243867d0046006c03480db036e0e3c17f814280470d1c085867d028a036c1a2802d00fa008a019c15b0399002609e803903ae08bc00a85890b8e008400380eb008a1704004816307a616e422e86a30b4d0026019816b0b12171c00485a7008616e41ae83288087010c11784870569010e0ac843307e1))) (q (q (ReplayFast.packedGroup 3 0x5ac00080150b72005c009800b085605ac00a8599003207c40f940198026005400580010081002e00980cd0426133c00a801302d600042dc800b002f07dc306400b802a16e40098213046a033402180f30b320a1401482030016043403085150cbe049402d8222802700542a880010b96003407e813d025200e42cc801703ee171402786af0025005e00b801b0b320d7c03f852b00ca189200bc011002e00cc01e4017802208540ea401382fe00c2008c17f0115003e09c8192801b000400a85510b72122c09480fd027a0a5401a85770b320a14101803e801707a419d800d046a00b40e2865e800707840fa85508003) (ReplayFast.packedGroup 2 0x48426a4003800200540058007000a002400986310a72038c0014009819a002c0038005099e04a2002c00b000e00542a880010012003400285b902d60d7400f83f703ee18dc05b842b014615dc0268096800b002c0028006801303340058007025200542cc80f3002a16e4004816a8017004c00581ab0026)) (q (ReplayFast.packedGroup 1 0x1600a80a48003000c00a85830aa20acc2cc800106c216e2000c599000608842c185510002119c159832b03ee0d640bf800f02fe0044011801d043a) (ReplayFast.packedGroup 0 0x54001822100020d8c2e5400180a2005400280010aed)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 5 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h59 h62 h64 h114 h122 h188
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1480 u89 89) u125 125),(R u62 Z2768 62),(R (R u1 Z18 1) u5 5)⟩,⟨Z474,(R u114 Z1725 114),(R (R Z3263 u123 123) u125 125),Z474⟩,⟨Z771,Z2051,(R Z3994 u106 106),Z771⟩,⟨(R u71 Z1139 71),Z2410,Z4098,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1534,Z2837,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z553 u140 140),Z1827,Z3517,(R Z553 u140 140)⟩,⟨(R u114 Z878 114),Z2223,Z4020,(R u114 Z878 114)⟩,⟨Z1198,Z2433,Z4126,Z1198⟩⟩,⟨⟨(R u70 Z279 70),Z1575,(R (R Z2881 u64 64) u184 184),(R u70 Z279 70)⟩,⟨(R Z627 u69 69),Z1890,Z3922,(R Z627 u69 69)⟩,⟨Z979,Z2254,(R Z4050 u90 90),Z979⟩,⟨(R (R Z1371 u89 89) u123 123),(R u122 (R u114 Z2584 114) 122),(R Z4155 u124 124),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1634,(R u59 (R u57 Z3015 57) 59),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z691 7),(R u71 Z1991 71),Z3960,(R u7 Z691 7)⟩,⟨(R u6 Z1063 6),(R u62 Z2341 62),Z4069,(R u6 Z1063 6)⟩,⟨Z1390,Z2680,Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u62 Z1488 62),Z2783,(R u65 Z25 65)⟩,⟨Z507,Z1778,Z3310,Z507⟩,⟨Z781,Z2062,Z4000,Z781⟩,⟨(R u71 Z1148 71),Z2414,(R Z4110 u124 124),(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1561,Z2841,(R u71 (R u65 Z127 65) 71)⟩,⟨Z576,Z1848,Z3854,Z576⟩,⟨Z926,Z2228,Z4026,Z926⟩,⟨Z1210,Z2463,Z4131,Z1210⟩⟩,⟨⟨(R u71 Z302 71),Z1581,Z2909,(R u71 Z302 71)⟩,⟨(R u6 Z648 6),(R Z1901 u69 69),(R Z3933 u124 124),(R u6 Z648 6)⟩,⟨Z1003,(R (R Z2275 u106 106) u124 124),(R Z4055 u90 90),Z1003⟩,⟨Z1375,(R (R Z2641 u113 113) u123 123),Z4164,Z1375⟩⟩,⟨⟨(R u65 Z396 65),Z1638,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u65 Z396 65)⟩,⟨(R u71 Z723 71),(R u71 Z1999 71),(R Z3973 u124 124),(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),(R u62 Z2348 62),(R Z4074 u124 124),(R u70 Z1086 70)⟩,⟨Z1406,Z2692,Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z1499 62),(R u114 Z2792 114),(R u65 Z32 65)⟩,⟨Z519,Z1786,Z3318,Z519⟩,⟨(R u1 Z798 1),Z2203,Z4008,(R u1 Z798 1)⟩,⟨(R u71 Z1155 71),Z2419,(R Z4115 u106 106),(R u71 Z1155 71)⟩⟩,⟨⟨Z189,Z1565,Z2846,Z189⟩,⟨Z590,Z1852,Z3906,Z590⟩,⟨Z933,Z2235,Z4033,Z933⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z2476,Z4136,(R (R (R Z1292 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1613 u64 64) u160 160),(R u59 (R u57 Z3001 57) 59),(R u71 Z310 71)⟩,⟨(R u70 Z664 70),(R u70 Z1938 70),Z3942,(R u70 Z664 70)⟩,⟨(R Z1027 u5 5),(R (R Z2323 u105 105) u125 125),(R (R Z4060 u90 90) u124 124),(R Z1027 u5 5)⟩,⟨Z1379,(R (R Z2646 u113 113) u123 123),Z1379,Z1379⟩⟩,⟨⟨Z421,(R u65 Z1673 65),Z3246,Z421⟩,⟨(R u71 Z730 71),(R u71 Z2004 71),Z3980,(R u71 Z730 71)⟩,⟨(R u70 Z1095 70),(R (R Z2378 u106 106) u126 126),Z4084,(R u70 Z1095 70)⟩,⟨(R (R Z1427 u90 90) u124 124),(R (R Z2748 u113 113) u125 125),(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1529 u90 90) u126 126),Z2808,(R u6 (R u1 Z42 1) 6)⟩,⟨Z527,Z1796,Z3375,Z527⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2219 u105 105) u123 123),Z4014,(R (R Z840 u89 89) u113 113)⟩,⟨Z1170,Z2424,(R (R Z4120 u106 106) u124 124),Z1170⟩⟩,⟨⟨(R u70 Z272 70),Z1570,Z2857,(R u70 Z272 70)⟩,⟨Z616,Z1881,Z3912,Z616⟩,⟨Z945,Z2239,(R Z4045 u124 124),Z945⟩,⟨Z1353,Z2485,(R Z4144 u124 124),Z1353⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1625,(R u59 (R u57 Z3011 57) 59),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z674 70),(R u70 Z1947 70),Z3950,(R u70 Z674 70)⟩,⟨Z1045,Z2329,Z4065,Z1045⟩,⟨Z1386,(R u114 Z2674 114),Z1386,Z1386⟩⟩,⟨⟨Z448,Z1695,(R (R Z3259 u123 123) u125 125),Z448⟩,⟨Z749,Z2025,Z3986,Z749⟩,⟨(R u70 Z1103 70),Z2383,Z4089,(R u70 Z1103 70)⟩,⟨(R (R (R Z1453 u25 25) u61 61) u157 157),(R u62 Z2755 62),(R (R (R Z1453 u25 25) u61 61) u157 157),(R (R (R Z1453 u25 25) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1481,(R Z2776 u50 50),(R u65 Z21 65)⟩,⟨Z503,(R Z1741 u106 106),Z3298,Z503⟩,⟨Z772,Z2054,Z3995,Z772⟩,⟨(R u71 Z1142 71),Z2411,(R Z4099 u124 124),(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1535,Z2838,(R u71 (R u65 Z115 65) 71)⟩,⟨Z563,Z1830,Z3613,Z563⟩,⟨(R u114 Z884 114),Z2224,(R Z4021 u106 106),(R u114 Z884 114)⟩,⟨Z1200,Z2435,Z4127,Z1200⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1576,Z2906,(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z628 u69 69),Z1892,Z3927,(R Z628 u69 69)⟩,⟨Z986,Z2256,(R (R Z4052 u90 90) u106 106),Z986⟩,⟨(R (R Z1372 u89 89) u123 123),(R u122 (R u114 Z2587 114) 122),Z4157,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1635,(R u62 Z3178 62),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z694 7),(R u71 Z1993 71),Z3962,(R u7 Z694 7)⟩,⟨(R u6 Z1067 6),(R u62 Z2343 62),Z4071,(R u6 Z1067 6)⟩,⟨Z1391,Z2683,Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u62 Z1490 62),(R u114 Z2785 114),(R u65 Z26 65)⟩,⟨Z510,Z1780,(R (R Z3311 u124 124) u126 126),Z510⟩,⟨Z784,(R (R (R Z2138 u41 41) u58 58) u170 170),Z4003,Z784⟩,⟨(R u71 Z1150 71),Z2415,Z4112,(R u71 Z1150 71)⟩⟩,⟨⟨Z161,Z1562,Z2843,Z161⟩,⟨Z578,Z1849,Z3866,Z578⟩,⟨Z928,Z2229,(R Z4029 u124 124),Z928⟩,⟨Z1212,Z2470,Z4132,Z1212⟩⟩,⟨⟨(R u71 Z303 71),Z1587,Z2910,(R u71 Z303 71)⟩,⟨(R u6 Z651 6),(R Z1902 u69 69),(R Z3934 u124 124),(R u6 Z651 6)⟩,⟨Z1004,Z2276,(R Z4057 u90 90),Z1004⟩,⟨Z1376,(R (R Z2642 u113 113) u123 123),(R Z4166 u124 124),Z1376⟩⟩,⟨⟨(R u65 Z399 65),Z1639,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u65 Z399 65)⟩,⟨(R u71 Z726 71),(R u71 Z2000 71),(R Z3974 u124 124),(R u71 Z726 71)⟩,⟨(R u70 Z1089 70),Z2357,Z4076,(R u70 Z1089 70)⟩,⟨Z1407,(R (R (R Z2721 u49 49) u61 61) u181 181),Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 Z1500 62),(R Z2803 u126 126),(R u65 Z33 65)⟩,⟨Z521,Z1789,Z3320,Z521⟩,⟨(R u65 Z821 65),Z2205,(R Z4009 u124 124),(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),Z2420,(R Z4117 u106 106),(R u71 Z1156 71)⟩⟩,⟨⟨Z190,Z1566,Z2847,Z190⟩,⟨Z599,Z1860,(R Z3908 u90 90),Z599⟩,⟨Z937,Z2236,Z4035,Z937⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z2482,(R Z4137 u124 124),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z311 71),Z1615,(R u59 (R u57 Z3002 57) 59),(R u71 Z311 71)⟩,⟨(R u70 Z667 70),(R u70 Z1940 70),Z3946,(R u70 Z667 70)⟩,⟨Z1032,(R Z2324 u105 105),(R Z4062 u90 90),Z1032⟩,⟨Z1382,Z2653,Z1382,Z1382⟩⟩,⟨⟨Z431,(R u65 Z1679 65),Z3247,Z431⟩,⟨(R u71 Z732 71),Z2016,Z3982,(R u71 Z732 71)⟩,⟨(R u70 Z1097 70),(R (R Z2380 u106 106) u126 126),Z4085,(R u70 Z1097 70)⟩,⟨Z1428,(R (R Z2751 u113 113) u125 125),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1530 u90 90) u126 126),Z2833,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z550 u140 140),Z1798,Z3380,(R Z550 u140 140)⟩,⟨Z845,(R (R Z2220 u105 105) u123 123),(R Z4016 u90 90),Z845⟩,⟨Z1181,Z2425,(R Z4122 u106 106),Z1181⟩⟩,⟨⟨(R u70 Z273 70),Z1571,Z2858,(R u70 Z273 70)⟩,⟨Z618,Z1883,Z3914,Z618⟩,⟨Z947,Z2240,Z4047,Z947⟩,⟨Z1356,Z2486,Z4146,Z1356⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1626,(R u59 (R u57 Z3012 57) 59),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z677 70),(R u70 Z1949 70),Z3952,(R u70 Z677 70)⟩,⟨Z1048,Z2330,(R Z4066 u106 106),Z1048⟩,⟨Z1387,(R u114 Z2676 114),Z1387,Z1387⟩⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z1704,(R (R Z3260 u123 123) u125 125),(R (R Z471 u90 90) u106 106)⟩,⟨Z758,Z2028,Z3988,Z758⟩,⟨Z1105,Z2385,Z4092,Z1105⟩,⟨(R (R Z1476 u89 89) u125 125),(R u62 Z2761 62),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1482,(R u114 Z2780 114),(R u65 Z22 65)⟩,⟨Z504,Z1774,Z3299,Z504⟩,⟨Z775,Z2059,Z3996,Z775⟩,⟨(R u71 Z1144 71),Z2412,Z4101,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1538,Z2839,(R u71 (R u65 Z125 65) 71)⟩,⟨Z569,Z1832,Z3635,Z569⟩,⟨(R Z892 u90 90),Z2226,Z4022,(R Z892 u90 90)⟩,⟨Z1204,(R (R Z2456 u64 64) u176 176),Z4128,Z1204⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1578,Z2907,(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z630 u69 69),Z1895,Z3928,(R Z630 u69 69)⟩,⟨Z999,Z2258,(R Z4053 u90 90),Z999⟩,⟨(R Z1373 u123 123),(R u114 (R Z2590 u113 113) 114),(R Z4159 u124 124),(R Z1373 u123 123)⟩⟩,⟨⟨Z368,Z1636,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z368⟩,⟨(R u71 Z714 71),(R u71 Z1994 71),Z3968,(R u71 Z714 71)⟩,⟨(R u6 Z1074 6),(R u62 Z2345 62),Z4072,(R u6 Z1074 6)⟩,⟨Z1393,(R u114 Z2685 114),Z1393,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u62 Z1491 62),(R u114 Z2786 114),(R u65 Z27 65)⟩,⟨Z513,Z1783,(R (R Z3316 u124 124) u126 126),Z513⟩,⟨Z787,(R (R (R Z2140 u41 41) u58 58) u170 170),Z4004,Z787⟩,⟨(R u71 Z1152 71),Z2416,(R Z4113 u106 106),(R u71 Z1152 71)⟩⟩,⟨⟨Z187,Z1563,Z2844,Z187⟩,⟨Z579,Z1850,Z3898,Z579⟩,⟨Z929,Z2233,Z4031,Z929⟩,⟨Z1281,Z2473,Z4134,Z1281⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1609 u64 64) u160 160),Z2911,(R u71 Z308 71)⟩,⟨(R u6 Z653 6),(R u6 Z1923 6),Z3937,(R u6 Z653 6)⟩,⟨Z1013,(R (R (R Z2297 u41 41) u61 61) u173 173),(R Z4058 u90 90),Z1013⟩,⟨Z1377,(R Z2643 u113 113),Z1377,Z1377⟩⟩,⟨⟨(R u65 Z405 65),Z1640,Z3211,(R u65 Z405 65)⟩,⟨(R u71 Z727 71),(R u71 Z2002 71),Z3977,(R u71 Z727 71)⟩,⟨(R u70 Z1091 70),Z2359,Z4077,(R u70 Z1091 70)⟩,⟨Z1409,(R (R (R Z2722 u49 49) u61 61) u181 181),Z1409,Z1409⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1509,Z2806,(R (R u65 Z34 65) u69 69)⟩,⟨Z522,Z1794,Z3372,Z522⟩,⟨(R u65 Z824 65),Z2214,(R Z4010 u124 124),(R u65 Z824 65)⟩,⟨Z1158,Z2421,(R Z4118 u106 106),Z1158⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1567,Z2849,(R u6 (R Z264 u5 5) 6)⟩,⟨Z609,Z1869,Z3909,Z609⟩,⟨Z939,Z2237,Z4038,Z939⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z2483,Z4139,(R (R (R Z1294 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z312 71),Z1617,(R u59 (R u57 Z3003 57) 59),(R u71 Z312 71)⟩,⟨(R u70 Z668 70),(R u70 Z1941 70),(R Z3948 u90 90),(R u70 Z668 70)⟩,⟨Z1039,(R (R Z2325 u105 105) u125 125),Z4063,Z1039⟩,⟨Z1384,Z2664,Z1384,Z1384⟩⟩,⟨⟨Z437,(R (R Z1687 u105 105) u113 113),Z3257,Z437⟩,⟨Z735,Z2019,(R Z3984 u90 90),Z735⟩,⟨(R u70 Z1099 70),(R (R Z2381 u106 106) u126 126),Z4086,(R u70 Z1099 70)⟩,⟨(R (R (R Z1450 u25 25) u61 61) u157 157),(R (R Z2752 u113 113) u125 125),(R (R (R Z1450 u25 25) u61 61) u157 157),(R (R (R Z1450 u25 25) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1532 u90 90) u126 126),Z2834,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z551 u140 140),Z1799,Z3384,(R Z551 u140 140)⟩,⟨Z847,(R Z2221 u123 123),Z4017,Z847⟩,⟨Z1194,Z2427,Z4123,Z1194⟩⟩,⟨⟨(R u70 Z277 70),Z1572,Z2859,(R u70 Z277 70)⟩,⟨Z622,Z1884,Z3919,Z622⟩,⟨Z951,Z2242,(R Z4048 u90 90),Z951⟩,⟨Z1365,Z2487,Z4153,Z1365⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1627,(R u59 (R u57 Z3013 57) 59),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z679 70),(R u70 Z1951 70),Z3954,(R u70 Z679 70)⟩,⟨(R Z1051 u69 69),(R u62 Z2332 62),Z4067,(R Z1051 u69 69)⟩,⟨Z1388,(R u114 Z2677 114),Z1388,Z1388⟩⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R Z1716 u50 50),(R Z3261 u125 125),(R (R Z472 u90 90) u106 106)⟩,⟨Z761,Z2045,Z3990,Z761⟩,⟨Z1110,Z2388,Z4096,Z1110⟩,⟨(R (R Z1477 u89 89) u125 125),(R u62 Z2762 62),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z1485 62),Z2782,(R u65 Z23 65)⟩,⟨Z506,Z1777,Z3300,Z506⟩,⟨Z777,Z2060,Z3998,Z777⟩,⟨(R u71 Z1146 71),Z2413,(R Z4102 u106 106),(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1547,Z2840,(R u71 (R u65 Z126 65) 71)⟩,⟨Z574,Z1846,Z3817,Z574⟩,⟨Z898,Z2227,Z4024,Z898⟩,⟨Z1207,(R (R Z2458 u64 64) u176 176),(R Z4129 u124 124),Z1207⟩⟩,⟨⟨(R u71 Z301 71),Z1579,Z2908,(R u71 Z301 71)⟩,⟨(R u6 Z647 6),(R Z1900 u69 69),Z3932,(R u6 Z647 6)⟩,⟨Z1002,Z2267,(R Z4054 u90 90),Z1002⟩,⟨(R (R Z1374 u89 89) u123 123),Z2639,(R Z4162 u124 124),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z373 1),Z1637,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u1 Z373 1)⟩,⟨(R u71 Z717 71),(R u71 Z1997 71),Z3972,(R u71 Z717 71)⟩,⟨(R u6 Z1077 6),(R u62 Z2346 62),Z4073,(R u6 Z1077 6)⟩,⟨Z1395,(R u114 Z2686 114),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1494 62),(R u114 Z2791 114),(R u65 Z31 65)⟩,⟨Z516,Z1784,Z3317,Z516⟩,⟨Z792,(R (R (R Z2141 u41 41) u58 58) u170 170),Z4006,Z792⟩,⟨(R u71 Z1153 71),Z2418,(R Z4114 u106 106),(R u71 Z1153 71)⟩⟩,⟨⟨Z188,Z1564,Z2845,Z188⟩,⟨Z580,Z1851,Z3902,Z580⟩,⟨Z931,Z2234,(R Z4032 u90 90),Z931⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z2474,Z4135,(R (R (R Z1291 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1610 u64 64) u160 160),(R u59 (R u57 Z3000 57) 59),(R u71 Z309 71)⟩,⟨(R u70 Z661 70),(R u6 Z1925 6),Z3938,(R u70 Z661 70)⟩,⟨Z1022,(R (R (R Z2299 u41 41) u61 61) u173 173),(R Z4059 u90 90),Z1022⟩,⟨Z1378,(R (R Z2644 u113 113) u123 123),Z1378,Z1378⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u65 Z1670 65),Z3245,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z729 71),(R u71 Z2003 71),Z3978,(R u71 Z729 71)⟩,⟨(R u70 Z1093 70),(R (R Z2376 u106 106) u126 126),Z4080,(R u70 Z1093 70)⟩,⟨Z1418,(R (R Z2747 u113 113) u125 125),Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1510,Z2807,(R u6 (R u1 Z40 1) 6)⟩,⟨Z526,Z1795,Z3373,Z526⟩,⟨(R u65 Z830 65),(R (R Z2217 u105 105) u123 123),Z4013,(R u65 Z830 65)⟩,⟨Z1163,Z2422,(R Z4119 u106 106),Z1163⟩⟩,⟨⟨(R u70 Z271 70),Z1569,Z2850,(R u70 Z271 70)⟩,⟨Z612,Z1880,Z3910,Z612⟩,⟨Z942,Z2238,Z4042,Z942⟩,⟨Z1322,Z2484,Z4141,Z1322⟩⟩,⟨⟨(R u71 Z313 71),Z1624,(R u59 (R u57 Z3010 57) 59),(R u71 Z313 71)⟩,⟨(R u70 Z673 70),(R u70 Z1944 70),Z3949,(R u70 Z673 70)⟩,⟨Z1041,(R (R Z2328 u105 105) u125 125),Z4064,Z1041⟩,⟨Z1385,Z2665,Z1385,Z1385⟩⟩,⟨⟨Z440,Z1693,(R (R Z3258 u123 123) u125 125),Z440⟩,⟨Z739,Z2022,Z3985,Z739⟩,⟨(R u70 Z1100 70),Z2382,(R Z4087 u124 124),(R u70 Z1100 70)⟩,⟨(R (R (R Z1451 u25 25) u61 61) u157 157),Z2753,(R (R (R Z1451 u25 25) u61 61) u157 157),(R (R (R Z1451 u25 25) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1533 u90 90) u126 126),Z2835,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z552 u140 140),Z1826,Z3470,(R Z552 u140 140)⟩,⟨(R u114 Z875 114),(R (R Z2222 u105 105) u123 123),Z4019,(R u114 Z875 114)⟩,⟨Z1196,Z2430,Z4124,Z1196⟩⟩,⟨⟨(R u70 Z278 70),Z1573,(R (R Z2880 u64 64) u184 184),(R u70 Z278 70)⟩,⟨Z625,Z1886,Z3920,Z625⟩,⟨(R Z976 u148 148),Z2243,(R Z4049 u90 90),(R Z976 u148 148)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u122 (R u114 Z2581 114) 122),Z4154,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1630,(R u59 (R u57 Z3014 57) 59),(R u71 (R u70 Z343 70) 71)⟩,⟨Z686,Z1952,Z3959,Z686⟩,⟨(R Z1053 u69 69),(R u62 Z2335 62),Z4068,(R Z1053 u69 69)⟩,⟨Z1389,Z2679,Z1389,Z1389⟩⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R u114 Z1722 114),(R Z3262 u123 123),(R (R Z473 u90 90) u106 106)⟩,⟨Z763,Z2048,Z3992,Z763⟩,⟨(R u7 Z1124 7),Z2409,Z4097,(R u7 Z1124 7)⟩,⟨(R Z1478 u125 125),(R u62 Z2767 62),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2314595 ok2314595)
