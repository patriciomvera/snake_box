import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1515577) (lf 69825498701903) (lf 16107217008)) (node (lf 99516339658901) (lf 106115691372703) (lf 57731273269289) (lf 131953475846196)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 16712016057) (lf 131956428636256)) (node (lf 483373) (lf 122610110881943) (lf 3342663) (lf 483373))) (node (node (lf 73735) (lf 136902151184567) (lf 9371954918370892693662) (lf 15436144742)) (node (lf 118209782145171) (lf 1581121) (lf 136905372803273) (lf 105565599039546)) (node (lf 123705863954585) (lf 128106595131529) (lf 1148555359906676926) (lf 17046683772)) (node (lf 16040452263) (lf 53332287348761) (lf 3440993) (lf 16040452263))) (node (node (lf 1417373) (lf 105015911276699) (lf 15504007331) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 4765294659) (lf 1144046262788341934) (lf 131954281152576)) (node (lf 125906229502117) (lf 647239) (lf 3482023) (lf 125906229502117)) (node (lf 12550840499) (lf 1008925627905540248) (lf 3482023) (lf 12550840499))) (node (node (lf 1450129) (lf 864795044787683500) (lf 1612345848116068390) (lf 11274977320)) (node (lf 120409073868947) (lf 56630151028807) (lf 1859795) (lf 15301640276)) (node (lf 127005338427555) (lf 8855446076609906966672) (lf 3457321) (lf 127005338427555)) (node (lf 828761849185206420) (lf 68725987057755) (lf 3441023) (lf 828761849185206420)))) (node (node (node (lf 1204359) (lf 31339772715033) (lf 69825364418591) (lf 17046741118)) (node (lf 1237015) (lf 105015911309471) (lf 136904835916005) (lf 102266795671606)) (node (lf 14966579355) (lf 99135754527527676485877828) (lf 17114816731) (lf 126459138850916)) (node (lf 11879686309) (lf 999917878962176198) (lf 3391829) (lf 11879686309))) (node (node (lf 1122439) (lf 106115288703129) (lf 12986944728738332016672) (lf 1106044)) (node (lf 7896026202252887867526) (lf 11806208975238511067168) (lf 132507057823917) (lf 123157785346106)) (node (lf 8265006124671490523280) (lf 8560262142083443769480) (lf 16712081633) (lf 8265006124671490523280)) (node (lf 62125695688745) (lf 53332287332377) (lf 3539297) (lf 62125695688745))) (node (node (lf 9961593105864873607174) (lf 1126004373065261210) (lf 128108474425509) (lf 117657945423896)) (node (lf 1269787) (lf 15235342531) (lf 1974385) (lf 117661166649416)) (node (lf 1368103) (lf 14966972615) (lf 3178765) (lf 1368103)) (node (lf 12282388643) (lf 138003676373211) (lf 3473785) (lf 12282388643))) (node (node (lf 12013707411) (lf 864795044384964764) (lf 128108608413863) (lf 125355600674856)) (node (lf 10537361557) (lf 98531217785703672605851654) (lf 1024121) (lf 1015892)) (node (lf 8486285992611741450374) (lf 14430134467) (lf 3359031) (lf 8486285992611741450374)) (node (lf 1396149973103861798) (lf 53332555767837) (lf 10201636888) (lf 1396149973103861798)))) (node (node (node (lf 1597587) (lf 35737953443865) (lf 123710025195679) (lf 12214919222)) (node (lf 47832446984211) (lf 140200551833775) (lf 136904835915977) (lf 117659958689846)) (node (lf 8191210140627843104918) (lf 114912455614661) (lf 208915598639164) (lf 131956831289446)) (node (lf 15906218149) (lf 999917328870719638) (lf 3424599) (lf 15906218149))) (node (node (lf 1122313) (lf 136901614280857) (lf 15101321377) (lf 12215001142)) (node (lf 13745439023113) (lf 12953575613) (lf 1080994217999302828) (lf 139650460008506)) (node (lf 15235080355) (lf 14027432133) (lf 139654621561024) (lf 15235080355)) (node (lf 132503030849705) (lf 136904298930391) (lf 3457383) (lf 132503030849705))) (node (node (lf 1433759) (lf 68723839311931) (lf 1062977070778040516) (lf 131951596797976)) (node (lf 102815008792731) (lf 125907840311491) (lf 202317723467824) (lf 126457259802696)) (node (lf 56628540137507) (lf 1712209) (lf 3260687) (lf 56628540137507)) (node (lf 6863008549520194945170) (lf 1126021967399051474) (lf 3391869) (lf 6863008549520194945170))) (node (node (lf 14161207443) (lf 35738356211743) (lf 1044962122311188646) (lf 139649252048936)) (node (lf 12684894365) (lf 118211393167559) (lf 1024101) (lf 131955757547606)) (node (lf 1384489) (lf 5704818709) (lf 3522871) (lf 1384489)) (node (lf 105015777091751) (lf 123709890977949) (lf 12885991488) (lf 105015777091751)))) (node (node (node (lf 1122437) (lf 101717107974297) (lf 122610245099679) (lf 1106004)) (node (lf 100615985504407) (lf 9371810785588751548574) (lf 132506789388457) (lf 126456051843126)) (node (lf 53328528777241) (lf 114912455614601) (lf 210015244501054) (lf 16107143280)) (node (lf 11879702695) (lf 66526426882133) (lf 3359067) (lf 11879702695))) (node (node (lf 6198790635083801870468) (lf 7084382990303170461848) (lf 15504023779) (lf 1015825)) (node (lf 119307280507029) (lf 12953559217) (lf 140203907735759) (lf 119859653066816)) (node (lf 99517413499043) (lf 15906480325) (lf 3195139) (lf 99517413499043)) (node (lf 8855301943827497320592) (lf 136904298930377) (lf 3375473) (lf 8855301943827497320592))) (node (node (lf 139273) (lf 103916399665325) (lf 1062977070777794724) (lf 100066832859176)) (node (lf 120409073885339) (lf 1026932878448541828) (lf 8892402629997261095088) (lf 139651399532616)) (node (lf 100617059377319) (lf 123709085573325) (lf 3522841) (lf 100617059377319)) (node (lf 101716973625493) (lf 1126020867820241050) (lf 3539325) (lf 101716973625493))) (node (node (lf 1220629) (lf 106115691405495) (lf 62129454243941) (lf 12080283700)) (node (lf 14832607389) (lf 127007486173379) (lf 696373) (lf 123159932829786)) (node (lf 89464347826477860678565896) (lf 1540282755513507862) (lf 3440961) (lf 89464347826477860678565896)) (node (lf 855785096552530070) (lf 1826911) (lf 14362386518) (lf 855785096552530070))))) (node (node (node (node (lf 1204357) (lf 66524279136309) (lf 69825498701855) (lf 16644087928)) (node (lf 702645114753925252) (lf 140200686117047) (lf 66528037642281) (lf 136351522422836)) (node (lf 14966595743) (lf 8486466154191170060422) (lf 16711884985) (lf 136354475212896)) (node (lf 483375) (lf 119311441649815) (lf 3375433) (lf 483375))) (node (node (lf 188423) (lf 136901614297257) (lf 1843297) (lf 16107233392)) (node (lf 118209782210711) (lf 11806208975238779568176) (lf 136905372803241) (lf 109963645616186)) (node (lf 8264866511433774596240) (lf 119311039013001) (lf 17114800369) (lf 8264866511433774596240)) (node (lf 16040583343) (lf 48934106505241) (lf 3473761) (lf 16040583343))) (node (node (lf 1679517) (lf 855787295844221082) (lf 1035953273856082082) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 581699) (lf 1080995317645164718) (lf 12885917760)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 3547567) (lf 6641602578041397330052)) (node (lf 12148170915) (lf 1794139) (lf 3375481) (lf 12148170915))) (node (node (lf 1712273) (lf 864795044787683484) (lf 1612345848116068390) (lf 117659019165736)) (node (lf 837756402579759250) (lf 56630687899719) (lf 1859763) (lf 15435874388)) (node (lf 127005875298467) (lf 8855446076609906933904) (lf 3506473) (lf 127005875298467)) (node (lf 846776247694688404) (lf 68725718605909) (lf 3473791) (lf 846776247694688404)))) (node (node (node (lf 1335431) (lf 66524279136297) (lf 123710025195735) (lf 10201653272)) (node (lf 47830433718291) (lf 140200551866551) (lf 128108608659657) (lf 105565330604086)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 17114816699) (lf 131956697071716)) (node (lf 12685025453) (lf 999917878962176150) (lf 3424597) (lf 12685025453))) (node (node (lf 1237127) (lf 136902151184565) (lf 12986944727638820388896) (lf 17046757502)) (node (lf 7896026205551489900678) (lf 11806208974138999439392) (lf 131957302001868) (lf 126456320278586)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 16712081601) (lf 11208532131)) (node (lf 62126769446953) (lf 48933972287513) (lf 3359079) (lf 62126769446953))) (node (node (lf 1302663) (lf 1126003273486450842) (lf 125909316706469) (lf 119856968712216)) (node (lf 50031738724379) (lf 1017928977795809475) (lf 62129454063665) (lf 119860189937736)) (node (lf 56627600613411) (lf 16040714439) (lf 3195149) (lf 56627600613411)) (node (lf 12282388627) (lf 122610379350171) (lf 3187075) (lf 12282388627))) (node (node (lf 14161191059) (lf 1564735) (lf 131407143297191) (lf 126455112319016)) (node (lf 12684861595) (lf 98531217821735768159698950) (lf 991333) (lf 17046683732)) (node (lf 8486322021408760414342) (lf 14430134419) (lf 3424567) (lf 8486322021408760414342)) (node (lf 1396149973103861782) (lf 68725987057741) (lf 11275378728) (lf 1396149973103861782)))) (node (node (node (lf 1597603) (lf 66524816023593) (lf 123710025162911) (lf 12886007872)) (node (lf 47832447049751) (lf 140200551833759) (lf 136904835915945) (lf 119858981978166)) (node (lf 1318945) (lf 119310502125765) (lf 2089087) (lf 136354877866086)) (node (lf 15906349229) (lf 1777753) (lf 3473751) (lf 15906349229))) (node (node (lf 40134926082057) (lf 136902151184553) (lf 15101305049) (lf 688145)) (node (lf 84628054252200188107210772) (lf 12953575609) (lf 140203907735783) (lf 109964048269376)) (node (lf 1017911383462019235) (lf 14832771277) (lf 139654084690112) (lf 1017911383462019235)) (node (lf 106114751766697) (lf 123709622509721) (lf 3506535) (lf 106114751766697))) (node (node (lf 1695903) (lf 106115557187765) (lf 1062977070778040484) (lf 10201563160)) (node (lf 120407194837147) (lf 125907840344261) (lf 1657386792259289136) (lf 131954818023496)) (node (lf 56628540203047) (lf 53331750395977) (lf 3326223) (lf 56628540203047)) (node (lf 1482805) (lf 999920078253867162) (lf 3416479) (lf 1482805))) (node (node (lf 12013756563) (lf 69823350956087) (lf 1071984270166769830) (lf 100067638165556)) (node (lf 14832378013) (lf 127007486189767) (lf 1024085) (lf 136353804124246)) (node (lf 89464347826477860678582308) (lf 12544200349672429617172) (lf 3350935) (lf 89464347826477860678582308)) (node (lf 105015777091735) (lf 123160135155916) (lf 13422862408) (lf 105015777091735)))) (node (node (node (lf 1220741) (lf 136901614297269) (lf 140202699612367) (lf 14362402902)) (node (lf 118209782161559) (lf 9371810785588751483038) (lf 136904835899593) (lf 131953610063926)) (node (lf 53330676293657) (lf 128107132035269) (lf 210015244501054) (lf 139654083887216)) (node (lf 12819243183) (lf 48934106603545) (lf 3391835) (lf 12819243183))) (node (node (lf 7379382255801213173892) (lf 9150449853405299277976) (lf 15369789635) (lf 1187964)) (node (lf 119307817394325) (lf 12953559201) (lf 140203773452495) (lf 123158187999296)) (node (lf 125905692565667) (lf 15906611405) (lf 3219847) (lf 125905692565667)) (node (lf 8855301943827497287824) (lf 136904298930329) (lf 3408241) (lf 8855301943827497287824))) (node (node (lf 270353) (lf 103916399665309) (lf 1892455) (lf 102265856147496)) (node (lf 102815008776339) (lf 1026932878649892996) (lf 2056419) (lf 14362001492)) (node (lf 127005338443943) (lf 132505178579145) (lf 3277089) (lf 127005338443943)) (node (lf 103915996881045) (lf 1126021967331868826) (lf 3359103) (lf 103915996881045))) (node (node (lf 46730922074131) (lf 106115691405471) (lf 57731273498665) (lf 117659824472116)) (node (lf 8117414157133615939732) (lf 127008023044291) (lf 2039929) (lf 14630748250)) (node (lf 8560118005452542083208) (lf 1540279456911376406) (lf 3506497) (lf 8560118005452542083208)) (node (lf 828762948696850582) (lf 53332690034775) (lf 15033475168) (lf 828762948696850582))))) (node (node (node (node (lf 1335429) (lf 35737953558569) (lf 69825364451415) (lf 1015813)) (node (lf 810733704834072708) (lf 140200686117039) (lf 62129453998121) (lf 12080611380)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 136904835801273) (lf 15033401440)) (node (lf 483363) (lf 122609976631447) (lf 3424585) (lf 483363))) (node (node (lf 319495) (lf 136901614297241) (lf 12986944728738600517712) (lf 16644104312)) (node (lf 6715326495144419672198) (lf 11806208975238779568160) (lf 136904835670185) (lf 12482936890)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 17114800353) (lf 8265006124671624773776)) (node (lf 1071961176731410598) (lf 53332287332425) (lf 3490145) (lf 1071961176731410598))) (node (node (lf 1679533) (lf 1126004373065261234) (lf 1876069) (lf 109961363914776)) (node (lf 7969822190145161576584) (lf 13356277955) (lf 1144046262788145326) (lf 139650862661696)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 3383707) (lf 8412490009117514285188)) (node (lf 12148170899) (lf 1558297154291458074) (lf 3424633) (lf 12148170899))) (node (node (lf 10134659219) (lf 864795044787617948) (lf 196819494158374) (lf 119858042454056)) (node (lf 6241394717) (lf 56630687883331) (lf 1728691) (lf 16107044948)) (node (lf 127005875364007) (lf 8855446076609772716176) (lf 3522857) (lf 127005875364007)) (node (lf 846777897163456660) (lf 53332555767885) (lf 3506559) (lf 846777897163456660)))) (node (node (node (lf 1597575) (lf 66524816023605) (lf 123710025195727) (lf 11275395112)) (node (lf 47830836387863) (lf 140200551866543) (lf 128108608659625) (lf 109963377180726)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 16846119099) (lf 15301836900)) (node (lf 15906250925) (lf 972895731106496662) (lf 3359063) (lf 15906250925))) (node (node (lf 1368199) (lf 101716973658265) (lf 15101321437) (lf 10201735192)) (node (lf 7896026205551422750854) (lf 106115691421881) (lf 131957302001836) (lf 131953878499386)) (node (lf 15235063971) (lf 745549) (lf 16711950529) (lf 15235063971)) (node (lf 91880723694654925561987088) (lf 53332287234073) (lf 3408231) (lf 91880723694654925561987088))) (node (node (lf 1433735) (lf 1126004372998078618) (lf 130307766132933) (lf 123155503644696)) (node (lf 50031738707987) (lf 1613893) (lf 202317723664464) (lf 123158724870216)) (node (lf 56628003282983) (lf 16040845519) (lf 3162383) (lf 56628003282983)) (node (lf 12550824099) (lf 121510733439131) (lf 3219847) (lf 12550824099))) (node (node (lf 10403111059) (lf 35738356244535) (lf 1071984270166999238) (lf 131952670539816)) (node (lf 14832345243) (lf 118210990497987) (lf 991317) (lf 119861129461846)) (node (lf 8486322024707362447494) (lf 14698569923) (lf 3473719) (lf 8486322024707362447494)) (node (lf 1396146674501730326) (lf 68725987057693) (lf 12080685108) (lf 1396146674501730326)))) (node (node (node (lf 873787397950718084) (lf 106115288719541) (lf 122610245099727) (lf 13422878792)) (node (lf 87421443301523) (lf 7084410014100092207262) (lf 136905372803301) (lf 123157516910646)) (node (lf 35736342749209) (lf 128106595147973) (lf 25636626526) (lf 15436054630)) (node (lf 1062952877965025444) (lf 53332287348821) (lf 3490135) (lf 1062952877965025444))) (node (node (lf 79791760533807327459983364) (lf 136902151184537) (lf 15101304993) (lf 1187924)) (node (lf 84628054252196339615170568) (lf 12953575601) (lf 132507192058063) (lf 12885590080)) (node (lf 1351717) (lf 15906513101) (lf 136355549806784) (lf 1351717)) (node (lf 7084346957107568115856) (lf 136903762043081) (lf 3539303) (lf 7084346957107568115856))) (node (node (lf 1695919) (lf 106115557187757) (lf 1044961022799544484) (lf 139648178307096)) (node (lf 102814874558611) (lf 918844288368394372) (lf 1657386792259289136) (lf 136352864600136)) (node (lf 100616656707747) (lf 62128917192781) (lf 3424537) (lf 100616656707747)) (node (lf 103916265447589) (lf 9224371956933029675162) (lf 3441021) (lf 103916265447589))) (node (node (lf 14161240211) (lf 69823216705591) (lf 1071983720075411622) (lf 105565196386356)) (node (lf 12684861589) (lf 127008023060679) (lf 1024053) (lf 14362312790)) (node (lf 89464347826474012186542088) (lf 1761367) (lf 3375425) (lf 89464347826474012186542088)) (node (lf 105015642742935) (lf 123160135155868) (lf 688133) (lf 105015642742935)))) (node (node (node (lf 1351813) (lf 106115288719529) (lf 140202699612319) (lf 15033491552)) (node (lf 100615985488019) (lf 9371810785588483047582) (lf 136904835899561) (lf 12214829110)) (node (lf 87045020344130017658339344) (lf 128107668906181) (lf 17114718399) (lf 16644014200)) (node (lf 16040468655) (lf 53332287348809) (lf 3375457) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 1531963) (lf 15369789603) (lf 92369177608216)) (node (lf 119307280490633) (lf 7121298999747529801888) (lf 140203773452463) (lf 125357211287616)) (node (lf 125906229436579) (lf 1062970472298815684) (lf 3326211) (lf 125906229436579)) (node (lf 8855301943827363070096) (lf 136903761928345) (lf 3441009) (lf 8855301943827363070096))) (node (node (lf 1187977) (lf 106115557138605) (lf 196819561537606) (lf 105564391079976)) (node (lf 120407194820755) (lf 1630279) (lf 2056403) (lf 14630469716)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 3375401) (lf 127005875314855)) (node (lf 846777897163571364) (lf 1810525) (lf 3383707) (lf 846777897163571364))) (node (node (lf 99516071190675) (lf 140200686117051) (lf 62129454243913) (lf 123157382692916)) (node (lf 2214846487) (lf 127008023109831) (lf 1693419987324829752) (lf 139652607492186)) (node (lf 8560118009301034123400) (lf 12617996333166656798742) (lf 3522881) (lf 8560118009301034123400)) (node (lf 855785096552431766) (lf 69825498701915) (lf 15301910628) (lf 855785096552431766))))) (node (node (node (node (lf 1597573) (lf 35737953558553) (lf 69825364418639) (lf 1089660)) (node (lf 810733705035423876) (lf 105015911309487) (lf 132506789404901) (lf 139650057355316)) (node (lf 12819095707) (lf 1646665) (lf 136904768684216) (lf 139653010145376)) (node (lf 401453) (lf 122609976533143) (lf 3457353) (lf 401453))) (node (node (lf 581639) (lf 106115288703145) (lf 12986944728738600517664) (lf 1015815)) (node (lf 7895918115861830975622) (lf 11806208975238779502624) (lf 132507057823949) (lf 117660227125306)) (node (lf 8265006124671624741008) (lf 8560262138234951729288) (lf 17114800321) (lf 8265006124671624741008)) (node (lf 1450033) (lf 66526963769429) (lf 3514795) (lf 1450033))) (node (node (lf 918828892453732484) (lf 9224227824150620029082) (lf 128108474425541) (lf 10201235480)) (node (lf 7969822190145161560200) (lf 15235326147) (lf 9372026984762097385646) (lf 13422461000)) (node (lf 8412526040113757855876) (lf 16040730831) (lf 3178761) (lf 8412526040113757855876)) (node (lf 12550856883) (lf 122610379350227) (lf 3449251) (lf 12550856883))) (node (node (lf 10403094675) (lf 851282596235411612) (lf 131407277777063) (lf 123156577386536)) (node (lf 10805813403) (lf 56630687948871) (lf 137454121795762) (lf 16643981396)) (node (lf 6715398561535624495238) (lf 14698602707) (lf 3211569) (lf 6715398561535624495238)) (node (lf 1499191) (lf 68725987057749) (lf 3539327) (lf 1499191)))) (node (node (node (lf 1335443) (lf 66524279119913) (lf 140202833862875) (lf 12080701492)) (node (lf 47832447000599) (lf 140200551866527) (lf 136905372803303) (lf 12214501430)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 139654822838458) (lf 139653278580836)) (node (lf 12684992677) (lf 999917878962077846) (lf 3408215) (lf 12684992677))) (node (node (lf 1630343) (lf 136901614280873) (lf 15101321433) (lf 12080783412)) (node (lf 1253401) (lf 106115691421857) (lf 131957301805228) (lf 12483264570)) (node (lf 12013854883) (lf 745539) (lf 139654621692096) (lf 12013854883)) (node (lf 106114751783081) (lf 66526963769369) (lf 3424615) (lf 106114751783081))) (node (node (lf 1695879) (lf 1548349) (lf 128108474179749) (lf 126454038577176)) (node (lf 87421711769747) (lf 125907571876035) (lf 202317723664432) (lf 125357748158536)) (node (lf 56628540153895) (lf 1071978771065200838) (lf 3211535) (lf 56628540153895)) (node (lf 12550824083) (lf 122610245066907) (lf 3375485) (lf 12550824083))) (node (node (lf 12013723795) (lf 69823350956091) (lf 1071984270166999206) (lf 11275305000)) (node (lf 10805813397) (lf 127007083520195) (lf 991285) (lf 123159664394326)) (node (lf 8486322024707295297670) (lf 14698569875) (lf 3506487) (lf 8486322024707295297670)) (node (lf 11437260579666835849238) (lf 123709890977997) (lf 12214902838) (lf 11437260579666835849238)))) (node (node (node (lf 73733) (lf 101717107974313) (lf 140202699612375) (lf 688135)) (node (lf 100615582834835) (lf 9371810785588751548590) (lf 132506789388489) (lf 125356540198966)) (node (lf 53330676293663) (lf 110514274869385) (lf 25636626494) (lf 139653412798566)) (node (lf 1433647) (lf 48934106603593) (lf 3539287) (lf 1433647))) (node (node (lf 110512261243017) (lf 136901614182553) (lf 8302034753247350751392) (lf 15033573472)) (node (lf 84628054252200188107210760) (lf 12953575585) (lf 132507192058031) (lf 117660629778496)) (node (lf 125905424130211) (lf 14832738501) (lf 3162371) (lf 125905424130211)) (node (lf 8855234388183685070992) (lf 136903762043033) (lf 3285391) (lf 8855234388183685070992))) (node (node (lf 927837191354318982) (lf 106115557187741) (lf 1062975421309026468) (lf 98967321215016)) (node (lf 120407060603027) (lf 1026930679425286276) (lf 16175194349) (lf 13422788680)) (node (lf 127004935774371) (lf 62128917192777) (lf 3490073) (lf 127004935774371)) (node (lf 103916265447573) (lf 1126021967399051418) (lf 3506557) (lf 103916265447573))) (node (node (lf 7748434236364146507923) (lf 69823216705583) (lf 1908841) (lf 109963242962996)) (node (lf 14832345237) (lf 118211393151171) (lf 827477) (lf 139652339056726)) (node (lf 89464347826477860678582280) (lf 1540282755513507910) (lf 3408193) (lf 89464347826477860678582280)) (node (lf 855785096552530086) (lf 123160135041180) (lf 1089620) (lf 855785096552530086)))) (node (node (node (lf 1613957) (lf 106115288719513) (lf 9371954918371161129118) (lf 15301927012)) (node (lf 118208171532435) (lf 9371806279240076607646) (lf 128108474212521) (lf 139650191573046)) (node (lf 88521357631641) (lf 119310502109321) (lf 17114587327) (lf 139654620758136)) (node (lf 12819226791) (lf 66526963769431) (lf 3408225) (lf 12819226791))) (node (node (lf 9887797121271134814212) (lf 105016045559963) (lf 15504007363) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 1597507) (lf 1144046262788341966) (lf 126456722931776)) (node (lf 125906229469349) (lf 1695823) (lf 3350935) (lf 125906229469349)) (node (lf 12282405043) (lf 1117015867454570696) (lf 3457393) (lf 12282405043))) (node (node (lf 1319057) (lf 106115557138589) (lf 196819561537574) (lf 109962437656616)) (node (lf 120409073901723) (lf 47834058006599) (lf 2056371) (lf 15033172052)) (node (lf 100617059360931) (lf 8855378520966094717072) (lf 3424553) (lf 100617059360931)) (node (lf 846777897163571348) (lf 53332555817045) (lf 3408255) (lf 846777897163571348))) (node (node (lf 99516339626131) (lf 106115691372719) (lf 62129454243881) (lf 126455917625396)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 16712016089) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 122610110881991) (lf 3547567) (lf 8560118009301034107016)) (node (lf 855784546461073558) (lf 69825498701911) (lf 15436128358) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa400a404f809e0052015c02b002900062b98000809316dc024457f8ba6166a2acc5dd0b3115462bf85588a7b169c2ca40498aa20122000c53d00011c9600687888047008c3924151804a05421a1c02f06851cae1b787708533072414c4729846e201210fc21f0fd116ee220878c85d700bc395411d80b60472174c02705d500d601382e8802f005c01a436589361ea21b1c22b0aa50d8611385ba86bf00bc3b7401f803e1e2a031c06306c50c16017830485ff00bc17f4303805e0c0a180c02f06010b5e00f82d6807b00a401e435d80c60d920dec06306b906de03183608107018c1af401b8036020a042c01b0109018603081b6836b01840da41bb80c206ea093c0610379017e02f8126807300a401c412980be04a201dc0290075048e02f812285ab00bc39440a580560292053c02b014d02ae01580aa815300ac054416d805a05b20b3c02d02cd02b601580ac8373007c16a40878036021a0a3c0610371007600e8146824b017c092416b805a05aa0b7c02d02dd05a6016816885b3007c16c42db803e0b6a0a2c01d0289050e00e81429017006c4054811893a141a404c0f907ee011413445ab8f26191a0d6c1ad0dce16ac404480f89d21ba22d5c2270b5520362028376900f0f8436e4567834e05fa29dc3570bb61dca0d6c6e9100e08cc2dd8802807f06b401f853b0acd202e03380e9010920263fe86e110121ba2097c12f048920262dd880789ea19e2402c037077a0312401c7fd0dc12006176838c8fff105c29047af86ce139a2d5c4ef0cf1133626687af0b551f463e8845e8ecf12943d445bb827e154a2a6c5d10b75151e1698450895b01242a68546895312a43b344ab8956011425647fd89e21ba22e3c15d03ed16be2e385af08bd1fee2e685170ff309bc345429982c607fa14bc29900a20a5a3fbc5db0b991fd604783a306f516c62d885168fe7118c3f8c5af0b8e178428b434385fe0d0c1a584d88fdf043c14d47ed86ae11f426647eb83c2077407a80828fd30a0404c81f88e5b1cb400f84548fcf081413681e88eb300b43ac47e5820e0f6a3f1c49508b1172e312805684e3060c138454d8b9615323f0c70d09ee1ba23efc28b03fd13560d584d48b17171c2c547dd838e139a2aac5c70aa916c62d885e28c7708e428346358c7618d22c2c5c70b0915c62bf85708fb701cc07147d988721f5e0df84e68fab054c2c9476d8eda16e23e9c79d0a311e861ce87a08fa31e7428a45c18ae215fc2f385168b7f17042df47cf88fa1d923e6c2e306ae0c223e5c1c509cd1f2621c813f091a11523e3c26f0a2d1f1617187c38eee14523e0c08f040e1e4c139879903d51efe0f5872503d11ef617187bb86ee164c2d8c5c10b6211723dcc3790f6f16542d385e50a291d6e3ad84268b4b169c2d247b589ce09041ed47b382361e4c21387b18b1a16722edc4cd0bb61ebe2ee85b88b3f17442cf4745844a03122a2c1ab029e1d142a285b9099d1eb63ae87a28f570bd424883b506511ea61da85068f4f046c21347a5829e117a3d1c3a50f430d5c212479f8bc215ae2e3856a8f3b17843cdc5c70b5d1e662ca85a70add1e5e0078011088518ee279863a8f2b06ac0bb4793811e0de23c8c1ab099d1e3e11181fa8afb179c15285438a8615f22a4c357099915061ab84d48a6f023c13681ea84e315240244117822e09c4154432f845e05fa196c5b1011e15042b681ec819b052422f40cb830206141e280cb019a0cbc196853684c709bc28d426184c601041304335866a0cc4228478d896e0584237478585fa1e123c5c33705a91e261b482fb0f1211b41c884b7096a028c02b478980260bec2368471096e059a3c3c43908a90bce179846c8b0f17042c34785896a11b23c1c3fb084d1e0613a87608eff05240fd477d87fe1dee13985188ef30ffc3b087778e720dda2c8c5c70b211dd611885068b1b17742c64179835605e23b6c5450ed9154e0e0825303b914fe024853f0aa5160e2d585dd0b051dce1ff85148ee303841ed457586ce15d23b7c2c506011db62ed85148ed7086c283476981c209323b3c4a7008d15962a185648abf171c2af476585c6117223cc47908bd1d8e17183768e9f09e43a74755838e0a2c3aa476187fe14623afc2f508d91d7628a875b8e7616723acc19f00ad15d6205838a8aaf169c2ab45698ad217742ba45c58b8a171c2bc4757894a1cf21eec3dd07a91d5628582468ea709cc0f4475184e6145a2e1c5c30a311d3e0e381f88e9b06fc10d81f88ac315042b045d18ba617423a5c439091211b2393c7270bb51d2624485068e8f06fc10a81f88e8b16ac22f474388320e423a0c1bf042e07ea2c4c5d30b111cfe28b873b0b051cf611785068b87170c39dc5dd0bb51ce62c885c70bc11cde0df821b03f51cd617a8491076a11c4270838c8e670b9c22e47318bba16aa397c45508a60ce425480468e5b1154229833905a91ca61a587288e5712f41a580568e53068c02b417382e616ac393c5dd0ab91c96049809102a1054e2e085b082a305440a985398a720002391c0e107a91c0e04781ea8a9f053c0f4454b88ae114424e81428a93153c01f853b8a76152a29bc001007e14dc2e585488b9b09d428b4539809214e42e6854e874f0574238439f89da1b8a1ccc70307321b6c1cf86de87330e9c1cc86ee8e071b9c37983950e05) (q (ReplayFast.packedGroup 6 0x223e31a800b0012003402b488d8c6a002c004800d0bb90bce179888a906701b4419488b8c6a0024006800b0bf11d6631a87588a73002c29c48898dd21c8431286f48fe711fc0a782730fe5221e112876e8eff003c09e87ea8abf0ff421341758aaa157c05b877f02e922160b3847091070734273488187fa0f84212487f876e1dd243ec35708fa13343b2487b8b26054c3b24879838e0a2c0fb48778e721d8243ac1bf013608640fd4873837e1fac430800f10a921c61b383d08a9312142a4486f84a20a8a116c22d03c10cbe09f832e89ab142c27343ed8b7e13520aac15503ed00fe1f6803e90db06fc3f4486b86ce1f72312c3950c4911ee102847b029e117c2da85710ea521a61fe877a8f1b1e342f04867844a141a204c0890e990236046840906f121961b780e10a1a0f520bcc033042205e2431c2730e050e9e24683a690c3078403287ea90bf140c0be485d8ef6046c3ad485b81c20f62422c47d1089216627a8572818f031c06280650159215e3d2868890ab07ec41381f8909f07840ee80f5109d214e0e081dd04b3096412d804690a3070c21e81e103ba114c22a80f50672213e0c98046909b07340e785d2909708bc118803890930f0401c8324908f068c14f8053098921161d187bc88af10f422b483786de0db42e940ff87a20f4c28680ff01ce038a318c6310016002400685d28f5310ec21e85d28c5b11bc23682ef02c600ba2ffc0710bfd0f96316800b001a002402c435586aa0f9441b40a789ca07dc0fd810b014d000e00187a88ab3000c2ac4539800614e2026c0030099180600186008097000c025402b800600aa027c003009d00b6001802c8c33000c30c402f800600ba2fcc0030bf10e36001838c8953000c25447eb80061faa397c0030e5d152e001854a808f000c023484381f203b4124484188fa1ef241fc18b028d20f607580e29077006c0f14839807a13dc2f4483787fe109241ac21d03f902ce04780b290670414053483187f60dda417c30107211dfe044877e905b10141bc482b880a1462414c3fb06f10ece04d83b30ae9209e0cf8168861b0c3422e482585c6201a2bbc5d10aed208e1cd87928a8306ac2a048218926141a203c16708e90ab60f082ad03c50b7e20382de8bef0fec3d0459b82b209fc0fe40078b36001627685e8800717dc00380050006205240fc471096e059a40ec17b02fe06640a3481b8b7e150240cc4ff086d0a8e0d582a2902f0e6c3e047b18ec61ec43d1481589e616da409c1030249201e1bd87d508c10c362c1830c900b094401a47f9827e114a31bc637001600242d347e9843607da2a9c2290aa51f0e08280a48f53002c006802a85bf0b7c3e1478d8f361d9213bc2770a2d1bb621c86ec8f17123c2834675842219d2160c3ad05810c3e0e4830e8f13084408d82a8854b09bc152430985c60c223b7c3bd0be11d7e2298457093606e2315c62b0db917ce1de85f28e8b026c1db8744823b04741e8472586de072c27340e5873a0d5c3d080e50851156e0848076823b04241ec4049823a01242ad430f82be07da160c033061a0b0418746ed89161d7a33ac26f0c5f0944152c11b054915ce3178009001a002c2b9467387ce201a32bc00b00511946005859a87d71694213434187d60d02315c68f0c8e1b6c0a6c367076e0532314c4070f85118e24084628c4b0ffc1bc462388721d2c17d872c8c431b14136869e8ab3058c17e853886570ed41954539801a002401644d380660c3a1a9c439090e114a174c357075a1092160c2c105d1053604d838a829705340a5853886830d4c212433588aa11440c88142837b0cd40de42ab813607e2109c1ab0555083e10786df072e1b32107c395073a1b1a106c5430bcd06a6244849b0da105de13a81ea819706a42694035835605da013c559019500060138341006a00042c0420b8416084c10686568417197410786748407080c105820f0ce5080e32b82030cb1187e30f86210df21014377462187fa0ffc376461f8e0e1bdc1fd86fc868b0d141a48328871b1864164838c8c3b0684099461b82c211d230cc02f00560e3230ac6510c9e1fb43224613821a02aa182c34906091836305860c8c2309bc13a868a8c17146430587f88c1f0424071460d8d421dec344460b84ea1462304c35700660c32263c34d098e181e02884208c07070c2734601809e012c21045ff821a029a2fec10d0159017621f846c8077017401d45fb814207e22fcc02f005a11d20a2c1e103be063c0a245f38922141a151c26d040a0a8a2f8c49b0a0d0aae08d8211055505de1368205029e07a42b482a2802f08140a78177002e0e843c945ef887e1c922f6c50d0e55005630080148bd717e430a45e98bee184a2eec5f10c21174e2f7860e8b6f181c30645a78bf6182a2cdc6030bb9166630485d28b2b17cc2db45738bda169a02cc5e90b35015e2ff8598807b17f42ca40298bd615ca00cc019005100ee00c803c8073006401c4021803200ea00bc0590042005a006c00d00ad002e00580568013002402b40158c46005230ac61b0029184e30c80148c23184c00a460f8c220052306c6290029182e30e80148bbb189400a45d38c5600522dbc6150029169e30780148b37182c00a45998c4200522cac61f002915ce3068014809b013400a404b80960052017c02f002900b601680148053) (ReplayFast.packedGroup 6 0x13741eb42838eb20a0c26f81328507003c3ac80e307b21394099426781d2038a0fac4950e0213d433f867b0cfa1a1c340867708c607c633f867b0f9e19da0c4c3670711030e3f0844f087a0b6402a80530026003c0c4829f0536072413388f5092a1d7c110804301c60a0c1fc8415081a04cc0a481f50086126c24e803b092a003c23b8701108a07c40ee8085073e030c1c982ae873f23dc15741f18e0207c41c98845055f0abc27983218fa21b8a157c9050ded0a0e1eb80530026003c26e83d30296038c02188ed0371099e0e4844f087a058c099420b8e421f4438a41f184ce0abc062877e83131f84227843d05b201540298013001e09ac23b850908360e7c1e880e309ca0d9c02180e901d6039c3af81b903c60c74190831b0916127c24b8437026605240b681f503e20a0c06284690e3a1c64382866f0d86194c105818888d30e6447f88fd0b92054c22f8890873f142420d83d685b30b64009839f0942125416b439f85b2073423b84eb087a113c243846909de0fe4099814909721f441cf48fd841613f2277c2d909d611a400984970372010c243844f087a0734286800f04d611dc1eb823f09dd12e638f84e90e4111a624b841b097223f423444ef920e04cc0a484ef1216054c22f839e9217178c28b439f873e1c4a277c71f09de1a1a483c05500a607740f1801b0aa6086414e47a1829e1f42380c6d712161c6230ac22f03b917f639086f507fe1c12233c71b0de20ffc38042d991ea0b6400987e10936113c0dc84670086011420a840d07f2126c24e803b091210f402a800f08ee18542fe8393120e1e8436b890b8e421bd4382871508c61f3a483c7bb0de11e8621e81cd11de1e8409947bb8e2224243dd47a18912126c13584770292211448285190bca16943e884890dfe1b8c0d483e70f41241638386d90dd61c5c1f387b0908b1c6c3e887108c2b0734007801b120a078c30a86d70e321bd438a88450ca5185647b826b11de241c28c85e10bc6179c2c885bf0a860de41bb8909121609e4478808f0c2a1932485c89105c61b34359865f117e1912484c71105c61b4a483c6d90e361c5c4228654920b0734099816d04f207c443982688bfb01540298905053a17f41b18235010a030a482c2790a65240e27a84f90dd123d647a890189d223fe27986e688cf23f4227843d05b20734234814b08ce04ca47ec50d10e123e622084e689d723e427548fb8882220a3f0c7e111f313c427986e091ef23dc47c864707421b7a47cc3950736193247bc6ef0db60ea432448ef89e61b6a16cc8ef05b11a0e34184f511eb1c74479c4ed0dd11a0e34184ed0cf123c6346869b0d321fb434a48ef887a106c0e6850d0a3a139c1b3846911db0c5418d834e88d3113c21e81cd002606e4198834f060611a409944eb89d61c7216cc41b0026147416c82d706620c541a744eb89d61c32328c4e90ca1227612c889c84cf010c02282668e470dbc3914227827e089c0f248eb89ce070c0e2802e91d30dac04f839091cf10e4246846e909710e442548e5838e0932304c6530e32182438248e3805a07fa470c1c9009505660ac81fe91bf0a44149800c91bb0bec01743a788720e9a468c0a111a1236e16682ca919302841b5839085030a043ac81bf042a09fc00181fa8fff12a426c42fd85f60bf4004802e8b8b0034004800b0bd5120e0df821711910ebe28487fe83130ebc24185c5117d051e0be817b0312051a46cc1bf042e188a46bc8d701ee006a46bc01b11a7010c07788d291ab099402180f101f2234e041843691a3110421f802a919f059414881f6919b12ec25e80028b8b171427e48cb8e2e19c434387c90e1d01860cc8060919305740fd425d84be097402348c786da0dbc02b48c5844a088c01c48c3842e06fc42748c18ba2144245fc1ab0f1122f623a846f09160bfa12bc25704aa011a425c48b05e518d631a884a909f18d442748538c6a214a424c6351091214631a88508ab318d42ac400b8c6a002a004c6350011003631a800c895318d425445ef8c6a17ba175c63505d51cbe31a872e807318d401c40218c6a008216ac63505a9011e31a804690571bec415872088e718d425f8009001a002c017847291770fec3b146518c6a003432845cb8c6a106c20e85ca917318d409f87f908aa0ce442748b784e607aa45ac47d0b6122ce1b580a484b318d412c48b181f20992457c1930322079232bc635001a195a29cc63503f611c429c846e915b03b444948ab84e609d436183630d5d22a60d081668fa70e743b144798fa611e23eac4f30cf1118e2d9853d073a0ffc3b143a3829e118a1bec2e307461f3c3ea837c914f02840ff48a5826e1872451c4bd0a41224e08288929143121c237489f891611ba44ec0d9049515ce087857287d7046c1f5489b87620e222b9c40d0ae522663ea845e912f0f6c1e880ed01c5225602083f6912701b407140038c6a002400148918dc613e433f46f98ce61b7c1f186f886330c5c18c833c90c70f6c1e880ed066e0fda311c15903ed186e31a800b001a00242db45fb864e0ca419882d88a73042c16a44c1834212fe31a853887eb081c43142c389120b0a1f9c1cb0bf5052e25f80550981016e1f9804307e90096012814a8093016c02442c38dda188a000c2c300010e36270838c8b37110430d421d843a166a3e1c06d0f85))) (q (q (ReplayFast.packedGroup 6 0x1a620afc4e502be07fa435c4e50c3a172242dc85b0d1d17e6445859b0bf1216e13686b490b30f9c37f46838396238233bc6c50d6e1dcc35d410987a204241ec426784ce078a298c26d0d3907e60fc81f70056057c001427f84ea1a3a084c10904cd09f635782750d39066e35785cd0d39030e357826f0d85001600283370186143447a827f06da0b1c29887e1089e1f7433b868304fa066c12c890a8d071a0c02347d9881a0d3a33bc36d0a1a19dc3da419b83360652341c0f700da242a33ec3db01da0fda33bc28d08360032298c10f0fc9062620b818880db070403644e984b2092a23ac50d055b242c14fc1c109cd039e3b986a681871f842278447000a0cdc06183c7079209fc16782ad053e11d42168489021e108407387d703e911d61e483c708160fdc07b80f912161f5c0f2822b052d0a7e15687e104fe0b3c14f847504d611dc27444758d0600143f083370186102c1fb80f901ee0ab422781e5056614c214fc2ad0fc209fc16280050186113c223833708ea1a0c08783c9078e1f6414b80e7053e0974210819b032a195e1f8804688eb043c20a8759001a068c23a42ad8a3e030a0f9c1c3038a1862061c7e1089e001419b827f00220db416780c307b6137c28481f311ea122424e890b04d619441568297043621cc0a684998e3e13cc36b86f50e2a1c6436a87208767145c37541f384fe0db4002801101860f6c28484df0fc20b3c162844f066e11dc24c8487092a195c1f881f3052e242c156c2ad04ba006c11481dc83e7195c009882706da242c13584e907660e440f986f28caf0fdc341865181ee03e40f140e780a6039a2e1c21711f912e636b86f50e2a1f3c38c439984ba089a13fc7e1089e111c00283370ebe23d210cc1e51215080e10c88fc81cf015414f40c381da041c071406d84b2078a003c36711d9001606187e1089e01b407382d9088e11dc0028495091212742b98007040609f614e823f86c6242a101c8270a1a071c273836d0cf616dc015873710b1001e2b9850d051609f433e888d0c62003444786570a8a0052002c0c30fc2113c03680e70a1a0b641358477000a194413c885b04fe0fe42b9800706da003416883d9081a08fc06c82410732241c0238195036619dc25c85c30405216e1b38723082a003400480068e4714341e84651800a0b64328829c81cf14340cd85c90ae60f64026823f01b20b440734651888e071c286891309cd15ce286836f10b50a0e286886a84ff143439183d106da001a002c2d9051a09fc20d85cb001a0024002427f851a143416c87230cfa1942036c28300da1f8422780c308ee09fc2b984950912127424d88ff12160fe416c829f0b9209ac115835f04ba0b4402681c5055a01f448b840b09d5245e14a85190bc2178c3cd85bf121e23c427986e30f4a1982487c69d0e2a1e943374295852a1c8247fc2d9053e17241e882af09be099c156890a90af0e441c483b70f8515ce341828305b209fc14f80c30b9201b43f0844f05620acc1afc1dd03ca137c13383d886bb1aac42b865a84ff01b413f828305b21f8422780c311ea122424d835d06be23fc0fa840d0ae613d430d48ff844206fc15881dc86bf09fc20a861b050223fa1aec489093a12540a582210936113c157826711fa0d7429681f486bb0abc1b3835f07a2224426f83b110aa224c1c1804306ba0d3a479c4c511151e363c686ea91230e2c4488188916b224c157435f80060d7c1c84285842a23f413382ae850701b4061828512260a0a18ac6ff05371a543d286668507142416c83d108360034004890f0c35039e0ca804680db01b41fc82d901ce0a6c3f0826b062a1254244849b0506203c37487210dea1b5c38a83970f89203e279871e8f1b1b641cb86f68e3f1bac36386e50db61b8c36ac2e3116914be36c86f70f7a1c5a141c29708160a0a18ac0e700da1f842988314892f13b44074315888e0b6414d81a3033e015418a847504d611dc24b84e98daa13a44794497892e14ba389c07f00ed13a627486d48a63102c29846f3837e21840fd406d85b2039c14d80c30b9201b41e846d58e3e1b5437987130f1a145a073c51f01cd13ae275891589e61b6c34786c70dc6191c1be86e492270db41b789118b6e243e27985e8921b1adc35986bf0f9e1b02036c4df01ce0a5c3f0829b033e0abc486806d03f6140447a490d855e099c26f844f01c603ac0f1890b91fe1ba4482c4f90d0923fe27a87d4893f13cc352429589e61baa073c0c30a12039c1e8836d06de172402582948477015414a40e78a121f84227844701860a4c1e884e506da0dbc0168019005607ec157826701c6010c07580e703721d7c0f1831d093e030411d48fd837e0782328c6510c3523b620a800d00121862448c0a105ee00ba18ac3150d0d083610682628d0f0b1417f46818c321802203c493080d19fe1d286ee8cfb106c1e8867b86da0dbc027426780ce099a33bc8ff0e3917261b6836f009913f618d833105b513be021804504c913ae36b87150dea1c64329869d06fb023c1be446986fe0bfa141c27f0a65083610686748187030c14187e1087a113c234800b01be043c1574469839a067c0994463851a0a3c00543d38cd21c2434b8517073f1e743d2428381860a0c3f0849b11e9080e10184fc8507004c16b81b9087a113c021828305b3043c08382af87a6) (ReplayFast.packedGroup 6 0x1f8447a81a9003e0db40028083066e03e428485250cf903e647a8083066e03fc0d4801f059e0b141b68011089e001407c816909be06ec0ca890b04ba246a0ddc6511215065624c8295018613cc35a826f0d4905a60418337000a113c0d4801f06da0b1416788f501fe03e424e8013002211dc1ed80ed1126038c02383f700a205a429681bb032a093c1308737050a241c24c84f30c221a9207cc89b07120fdc28280f701f208620f2c6110c41078e28684e5079a09320e8c6df06ae1b1a0d4c50d089e111c0028083066e23d43af801106da0f6c076890b034b09640e0891a824f19840a7868e8213014c02884c2800b23d4002849b0fc1041642183f6800b042420b840b11ea041404183c9078e0fe419b800505b6111c227812682db1984371868f029e0c820b5c66d0e221a6c0a78844824f1274244847707ee03dc07c884312161f5c0f2822b034904263f08083066e001447a81270a4a0fdc07c80f7020a0f241e383f9059a11dc223844f0912126c084875f0022004c42181f5041e0df40e8816b03c9049e3f0810511ea020c1fc8337000a122424d8127098e181c0d481b8824f10b4041410591ea020c19b80ff892a128416d4083800a05b4008836d11ea049c1e882af0e46137c284822901061f841628011059a11dc22782cf09121274168890b052a099c0f180d3020a246c33b874d049e1c0410782a3093d020e1e884df0e460abc07f881906360cc404184fd00a6113c133890a824f1a5c0b688f50576049c3f0841d06da223c008883d0a4a142420b83f9058e004c1668477089e0b3c2448109041e0df40f881f58fae242a0f8c1d106be05ae1188914824f0aec34b83f902da23d400281f500aa014409384210fc20db423b844f059e122424e82d1121605ac0d2821b11fd069614a85150bc21e6c1ae8611122d05ae115825d06bd049e3f081f5058e0db40098011089e0b3c24e803b08160fe423b84890a5e014428a85e10f3612e4296890d024e137c485816b0fd20524470826f101d05ae41d850108622092093c3f90a2a17843cd814b07b2183c0208127034a05240b588450fae13d40f841f587f2101c35e81f5035306a43f041f5882a106400641a9802612742448169059e06a443681f48d7b0d342624407881a104400642bb82da0db428687e10212070448541a9858e0b140098407052a14542f085e50b4a1f8423b879b062a0b34167820f05761c440d486e310b21e8a34bc22911e9160e27886bc845312543f041e384ba099c0f181dd01a608a400d4267907a099a2a9c5a1084d14be3c6852e87a70734220813302c2002a1dfc1cd009505b60b6890a86fb1f342c184b880970134027804b11e50c7647786f486031a5c35e827307a505b61be81c10a1a00140b6833704b209120b6c301063a0b5c0b6848911e905b61be850d03820014180831d05ae111c3d785730372010c227855311560efc1e08495093a14140f084e70172244c3a6871b02da04ca455c301063a0b5c227837d0ae6070447a883b8a0a0eec3f5430186021f8233fc0df04990c061be800508ee111c22788f5092a122424e849b0ebe0d8c198867f060214ca412c0c70fd51c6e14a83670e02187624c867109e609cc35a43018a1a070418084e7041e244c099814902da1d34044861d0e2a1bd441286d68c3b083c27988ef0dc62094363416d8a1a05b430e824d079e1482364c4f30dc519fe2868919060614940a587d906c615cc0e08295093219fc3388273115613cc35a467f8e9a086c08281f88ce31a3c279869c8aa7070412985531075181e02a8606823b137c08e421f843e1c82331c16503ed0df600f87e0861313bc0ee42a38ff617842f3854305761c4433586bf05461a6215dc79b08ba117c15d89090de10aee3cd8585061219040a782e30cc50a1635887170e3619c436280350d3d09d64838720843f1ac438b871b0ce21b14402869e8213111c273401f91ea113c223867f000a1d7c485810909be1374021849b003e12742448495089e11dc15d822b03ba078410f84ff0a5a0a54142837d07f2145448b85e10bc61e6c2df835d04ea23c21bec8b507150a16296829500760a1400d8067055e0fe428a891706fa178c13a85bf11e1087e11588ff043e21ca15dc4ef0a020772084c0430936007c227891d1216126c08e849d0076122424a844f04561b240f0810906ce0dbc00d821f09fe0a1611582bb018e0414062421f8e9a087c04482850a5a0fe414a8701041e1ee4477491d808613bc48586c9823a246c0f1836f021105160df821b11fa139c096814486fb1a8c355837d0d5919063d2865e86fb1a9c320837d0d1119fe3f088f509361424223801f089e1d7c021811d09ce0dbc48e890a841f083c364867f0db5216642c8714923b010c48d852709dd246e0f181dd0462006a08ec4e507b204743ed41f389ca07ca445c7e7111615b23f3c14f0fcd0c060c483af06960c023e6c7150dea1c6438287cd0dad24661b3840b07a1241e487879d033523fe0df88ed855621ca0fec4bf000607f2470c45f0d551d0e1b7815e8c431884358467786ce1d0a082c10d020a0aba073c6770f8e039c3544835805600b441a4217837e085c0ee488f8a120f620afc4e503fe12fc0af802c8427191c33082130d690c2634686950d220d5c184488b82a60e8a184c68d0612)) (q (ReplayFast.packedGroup 6 0x1f1c08d844f0bce08442a18661054e159e09f8566865f242c0d381e90a0e0edc1b385270a4618ba0d3c1a70a5a07a43f0890b034e08ac24f8527065e1c5437487050dea1c842fe83950a2a1f142f086d70b22222404486a90d3a06fc34b874c8d531ba438283950f261dbc329432f83d21f840d3890b065e13cc263c22b0a4e127c37186df0db61bac37283ff0a2a17842c883dd0d8e131c33881bf110e23dc1bc80890e8e1a5e42a85ab856204fc10b44c78ede131a266c47f0f49131e36d88f70b55127e09e885087bb11f438d432f8a56069a15ac33708a109b615a817c834f07a40d3826d0d5e1c5437a86c31216149439085290f8e17842b5879b04fe1a7410d8507077212e213fc4fd0fce194c33783bb0e7909b60d381e9121609fc10d81bf04da141c0c78433055d09fe0d3890b0a4a14a4279829504fe1b8c22482a987721d5a0d8c13f045e21440bf817b036205ba136c3bb10cd069e3f083dd0d5e1c5437487050dea1b0c1ca81a70e4217f406182630c6e178436b856b0b220ddc17282e7055209b434e42a987ba1c140d387150dea1c8436186af0bfa098c2f08591111202243748395018618dc36b890b0fc207a410d81bf110e1d3439b80670efe063c41383db09b622e2136c6390c4e181440b87bf0ca608043b741a792160f743f081e90a46069c38a87190dae11f43828357099a12e20d3c7190e0a1ba437a83950d861abc34b869d093e00c6136811b011e081c27e856f0ad6155c2bc80b7117e0aa4018866f034e0cba24fc69b0ca50f76364849f07ba083c3b286a90d4e1ac41ff80e70e72131a3b2c3dd093e13cc3b0c20f0dbe1b6c35a86eb0d8e09bc31b449f89e60f7424f46a3873e1b9233bc13d0e59127e1cf85230dc90f760f487e1093e242c27983dd077a1dd21eec6eb0db61b7c35286b504de1d842f285a507fe23dc29b86470c06086c0df80670236063c45c842709b60f7224fc677093d1a6e118876e8cef1f8433b890b0d2f142410d81bf0ede063c03383da847708ec29046778fc2148c279862a8c5f142408483db031e1f6c07683d08213142408487e50a4118ae33b8537046e1dba29bc85b0d1e1ad432382070dbe1b6c35a868f0c8e18bc2b484fd840e14da277c6b510b618ac34740fd81fa1a920c7c01b03be078427784fc814f063c0234067837e0dbc1b680a70ca21faa00dc06701d2006a33ac2370a0d195e2f087fa81fb1ba4375885b0cc2191c35a80fd0ad219d2315c2070c5d180e37486eb0cc21b6c32386570d6914be050885483d307a4204c6c90e290f0e135840883d307a4485430d8b160dca184c43d0c0507a647a86970fc2001424d849d061a0f0c37486d70a5e1bd425c839705c616cc29e837b01120c2429381e88a7703b43ed4309843606fc2938855027a115c184884e87870c3447a87e10a5e14941e1452f8a121a8c47a43c391ea126c34b83c2873f0e7c36344498cee1a921e1c67d0eca13cc1cfc6df10fa1b6a186c8f50fc2127423b839f0e42241c1cf86970e3223d43f0849d0cde126c36b86e90a76001423b821b037e05342e186530efe11240a080330756215405085b70c561c141ab830c873f14ec1b388f50fc2127424d869708ee0f0c190c295064214b444d82dd08ba054c3cd85e30b7a1fec29743218642127c279868f03a21fda190c66d0d360e7c19043c391ea14ec3f0849d09361a5c10d81bf029a170c3bf814110aa02841e1862b829a06fc10d83670a5a0ec444888d511ae077a1e1c8f50fc2126c3b284770d2e23d43f0849b093a086c29d867d037e05343bf8855014200ac2e1844903ce0dd400283c309e61b7c330862b03a200cc1d6830d861a0b741b382ca8a7723d43f0849d09361a5c23b853b0dd21bd436b872109721c041cb82e30b6614f41bd80890de214b40f4453b91ea1f8424d869708ee0a5423384f309321a94137852d0d69119e14a84670a761d9627986c68a7713cc36f853b0db51bc639b874d029209ac3f8845e88cf083c37884670f751c7e0e1877e84ff13cc13f871e8e371e6c3b286da8b87086c2e146a389fe183a33ec4f30dc900f6004803c8cef1b94330868f100a1ad232bc3ff0419101e3fa808f0412101c2cb4651825600b231bc2e30ef118460df828103f1183e1b3857d0715170e0a6887284ff09fc35241e98d5e1b5c33786c303d21a722bec3d1115a0f6a2a6c2510f221534288452f8d5a196c3c886a08a0b04fc2e1423b80a608ea071c0530022038c1ed44fd831e03ac02344f586960b2c02744e989c611240ee42bd8202042c06241b383660af20f4c2e3111503f609381e90d1d012607e8048807b002c006803c898f1aac35387630d45130e2f0856b07e9113e2be8516889b0384027444784ba0af2216c6c30f8e1aba077c0ef01e2077a203c57103dd0f36006863687931e5c0e784e6878f15cc2f44155839205521bec1c1113a011a152c21105490d7e05082ed005d0d7646184ef042d0c8635685cd0d350c6e46387cb00ad0016226800485b7070412542bb838213a2159c6d70d8e0f9c36642a381c20acc126428585120a1c005426786da0f42130c4e5049908660e3884c83eb0fbc32b41f1801a000c41741bb919206520d4c0451129065607c839082d3063c13440ff8ee200ba07cc43b087a00aa041c36d001a007e06f83da800b) (ReplayFast.packedGroup 6 0x138421d8507078211e4169835b027e212418280fe845b129c228827f04590c960e0825903be006c16d427f894e0c9208bc90b0a66080c24a84fb002e08c4207849f094e045c37186df0d6a1bac347877d0bc21e6c1168459027e1a6c09386c705c61192116c2d1066e0f1a08bc1170a6613ec00b890b092a08c410181c10a0e1a6c1c9822d04fe112e279870484ff0ffc252826307fe09fc32e844b0d6509fe139839d04fd129634c86590d1a112e24087bc845b125409f81b1017a08b2192c45105a20cdc2b988148407125427d80170382143410d849f0a0e119c270843b04060f0423c813f089600e442a883301f20b6c3b88259060a0d6c192447990a60e7e25382d30fc5080e24a821b093e119c21d84e10382080c09f839f10a9080e20784a7092a086c24f82030fc601f419b86010e45119e10d81c10a1a10843ee872510aa0db4015444988fe1512207c231081d108624e822f1171103e0e0825910a6077c0a08081008d1026107888711ed086625f800d000618c410c87de87d3071c0fb43dd8d3a221c36b439f812e03e2066c0cd10f10d7623f879082330fa408c842685cb071c3c7426f877a129433a401f8a1a007a0a8c151032d0796102875282a3242c3f0840902a203a41fc85290a2a17842c8879b03ca086c081826f04fe15641ae427f89e61b5a137c6db0cae1b920f2c52901d20fe40a8840f0a2a17842b5826f06ba079428a85e10ad613cc33884990d86126c13f426f8dd207a422483bb093a1cf20a8c0e9081e0a52081c3b90be1024609f849f0205005e00b80910e39040e0bf817b033205ba048c901002f024400b409387861462048c4091216065c293852b01d20fe404880930e0a1c8438c85150bc216443cd888901121d3439b826b029211e422f870d08fe16ac337409389e6200c13784c68123149c29580e907f20e7c37a86e90e0a181431c87210e321a7413e83950a2a0e7417385e10dae16443cd88890f260ddc04980910ca60b940a8810308be11fc337439f91de149c29587e109e61b7c37586e50d1e131c3c0849b0bc20f74363435d89e61bd2137c4770936119c3804017802e1022131c4f30e29005e00b819788421a9208bc4f30e41005e481826304de005c29940318f261e6427e401781d2107420d826f07f2005c27986f50e0a1a1430d8719072a0a4446c886d0e9a19bc0a4808908fe22641bc401789e61bd438286390c4e1b0c342861b0e321a741ca8197002e19bc01888410dad00c638286f5072a1c642528757077a1f840188652802f11fc0d587e7040a15b42b7856b0ac2054c29e85790e66005c08b84ac84df03a429186070fde242c137874d011213cc37a87050e42030c43b888884df0fe4137835d020613cc39086c30d3a19bc305879f0fcd0d760f284f30dea1c14390839d0dad09be47b84f30dea1c84361869d0f82194a131c9030cf20e7c29980e90ffa1b8424a86e90dbe098c10d85070ec21dbc301826f027e0c7c1ae87e284c71ba435a86eb07f2098c2f0856b0a6e1a3c3f3866102061d821cfc6e901d2107420d810d0a4613c437086e50d6a094436f839f0c6e18ac14888d910da1984109814908fe16bc2bc40c78862031a32bc7cf0d8d108627986ae821b0024006865682070ef401b84a5068a108408681030e51195e00585e88c6f221c31546298542195a033c36700cd14be007852e877f073c1df40078832001a0e5c1cb114d005e3e9801681cf144c073439d873a18da308c50d07b5183e1d287b085cf0b9c314452f839614ba10ac2150c210efe27183be8bff03dc4694355872a0d52041c50d0105170e1b687428ab30e5c3b1437d8a1a0df20ddc4e103750656270819489a710e444f4469887a2292227c39d11750e160b2855883cb08f40f2435f89c221aa197c34908d10c861c285fe843f13841b6872c83d31b6c35a864709fa1a3a0d3c3b507160d7c1c4419b876e141a074c1e9034e0d9c074889b0762149429682dd0a0e0e2c29482010112242c10d822f043e066c3fd85e10ad605dc338419b8d561a8435686890fe6196a074c0e903360ae6115890a833703a40d38503057203a4485863504361f840f4852306421abc361872103361e7c358432181d2148c485822f0462086c19042758dae09d4240866e8643080436480fd89a613cc07e42b98a66142430740e9834e0d9c3f081e90a0e0d941db80211216127c197844f0a560a5419087150e321b5c23e867d037e0ae437885c30a5e0e0c015814101f203a4165467d8d2e09d2190c6c90642134e27986de86430cbc0d387e103d2113c295890b093e141c1db836500420e4c1b38321037e0ae442a866d0a5e0e0c01580f90cfa13cc26940e985a2097402381df01d203dc15744d38c8e1b1c33081d10fda16f42c288db09a50ae609f8217057205fa190c52b0a0e0edc1b280210d2e0c84336c6d3090211f433646d38da611fc32f4697893e04fc0bf817b035e05ba26dc6c70dca1a3c1ab847d0fed113e197890b034e1f840f48507076e0d94010839306ce14cc34b86af0e2a1c1436187210ca61b5c08d87c70bc215ac35881bf031e0f6c26d88b90b86113c33746b18e2a06c4354c69d0fce19ba34bc1e90fc2069c1b2890b065e141c1db80210c5f13cc137444f826a1204108803302e909be35286df0d6a191c375825104de)))) (q (q (q (ReplayFast.packedGroup 6 0x21c24e819b05ce0084084805900aa05bc281814680b3105c1b381f1051a0ebc260819d10bd001e1b38509010e105c3ee85ed037610ec01740058fc2001c00b80a1000e14ac3f08059002e03a41fc8007052a00140aa823310220edc010838d014a1b8c36f84db0d49029648284f90fa90016003801700b203a420c841506ce0884052852f121608541b1843b07020e1c2838005059502961108811093a0edc1c08021043a07f425f826c81430ae41b24059802e050c20c80a100b2001c3f083b50a1a0d9c1b28087060202940e782a28143001c02c80a102860fe42958155864a0a5428a85e10bc617943cd85bf0b4a0c54478816b02d9050e003852b0a1a005c43881a901420d9c3f08087025a04c421d872b01f904c61b3850d010e139c0e0814308a600142a5412d867612ba07ec02f00560e42050c00712160d843f04059802e028402c890a8143005c00382210e9e028c13c83f307d214341b381ff0142055425f883505ee0f6c1e880d907ee0ccc1a7852b0295001e00380e907f214cc00b890b026204b43f0849510fe03f437f86bf0e2e19ac32786ab041a1c5207ec1a7040203f439081450f3e18320d3c039092a0d943178274828b1abc35486c2825b04c4299890b002e128c39e812d045e0ed401080910fc104c6299890b002e001c0748419082a04c43f081bf0436125424f850707022152098c4a30e7a0e041be412d8946066a003c533025a128400b83b50a1a0d9c28380071216070427387e1046207041da850d06ce0c2421d82e70d020384125825903aa0e7a043c43d1105001e00b812d076a14cc2508507036214341b381c70506086c4628007048e0f2417882ed005e0a14122813110120e1c1e84007838e0ed41b3843b087a18640d38087000d04b614a81db002e06c4485805906ce14340e084e708ce08a409683f90a2a17842f2879b0b4a160c14d8144825b005c1b3850d079201640e084e705ce0acc221812d0a061faa159c2c9089105160a286ce8453119c21d843d032a0fe428a85e10bca1e6c2d282290d7e1a2c359865d09020c6a114c22905370a6c15986e30cc21164347429b8dfe199c240829a85670f741f382b3084e046c32784590c7d065621e843b002e0d6c01781948453165411483f906b5119e38a86c30cde1b5c34e84810f4a09cc3f842b38cb2217431e42298d9a0acc346864507ba21720edc017121614cc1db82310452141a0a2c6d10cbe11ec346405986ce14340e084e700b2086c2978873025a008c21d81450036076a232c43b087a17a222cc4810f49112e0518002814b1864052880088930d9c42b83da836306c43f041ff844602840038223014207fa0d8c01703620ed43ab890a87bb0ca436383a90c890ca61d283ad0c8d0b6e22586de836314cc00b82db0946066c01081b112150c9e1f386c285b714341b381c704460a0c21d843d004603841f982db082a0f6a0dbc329064e0cc40db419b846e066a1e3c6b50c8e081c347438d893a08bc048436386c61cda1bec74106c71d643a643258cda1c4433584850da105ae0b5890f07ce0c921adc50d002e0d9c3b842e589e61b0a163c2730b6107fe20a8419070212fc1724131871a04c40ff4247864e0b1c2fd4007882a106400580068143071c1438622810f0384286836700b202841438077048e03d404343258f461904368431b8d7e1e8432e42e786ce0e2c3e183da85b7073c0508287051212fc0fd414d832609a202cc1c7029a026c11282ab082a0a1442a4023805600b40fd4017863a1f8402c852b00b2149c02c890b045613ec00b81c104a6077c1b0850d05b6006c01186e30dbe1b9433082030dd611fc44383ff024e1f42011c05909f6005c485836106c604f411581c104a6077c28682db01c2006c27987150dd21c1430287210bfa18e438c866f0b6e0e543e282e70f7211fc15f83dd00461f42180c2350edd016602c831c84c704fc30a405980b21f820edc1db049508b6384870b0e1e19a423f8300812b0a2404e874c80cf01f404a807680b30164291806682f7129c2a3406780b2019c131831b045a05ea18dc067121604fc18d86e30d6a1b9434784490cc105ee27084fb002e242c0bd80e1038214343b8851f049905ee21e843b003200b4014822f02f50c6e13184e100ce242c02c813f00520c6c2254029887a10ec3d4801500521774224805686370e5427d801703821434070877105b60fe420e81db00ee022405583790d36164c0a984f30971098e03384fb002e242c0e0850d0842139c1b780ff027a0694116c49b045a080a08bc043022d08b6225826309e61c6443e86d6834b114c22a8339034a045e02084ae81ff0dbc1b68015106e00a418d84490bb9019e27d8017121601640e0850d05161d34033876901f1019e48584fb002e0164145874d0112086c43c81490812070428684210fba119c033849f110e11dc07f811704071a8c37140ff8dfe03fc35d411784c603fc360887d0d6503fe22f85b30f3614f42de837b12120b8c3c8865e80b313ec00b890b0a661254101811711ee03fc11684e103ae10f421d87a90b3201642db85a70bba0ffc2f4830587ce1eca0ebc1c10a1a1dc4070861305b6075c03b422d84fe08b409e872f00860df2116c27f045a0df213fc04102821cba07fc117121614cc24a84fb002e143424f8325045a) (ReplayFast.packedGroup 6 0x13cc30d40a9808a17b4001850d003a03fc054810980560432054c50d000619ec0278863015103fe14688a2800f000c0528441003a143400584bb007a1484179812b0fc2087c00340f78dbe084c37240f18a0602fa074c0d91016049406040c5878218ea052c01d0a1a000c052843f087217a4026804f0055029601680570106228c006405789760be423640458a4a00760018015002f003c2868003002e123c022801d039a16ec00580df00ad021e07480a480970ddc348401d8a1a000c00b848f003901161a4834d08d9005e00b800f0a1a000c23a84e506da0d9c1e780450096015e087824c8097002c12680830346124417f859a808b11d41b7836d0096000a00fc19d033211ba00bc003001e0d341a4874b0fc1003e001800f002b10e43f0400f802a14a400a852d000603f400f8013001e000c00b805500a6143401e816302560a7409787e1010e01142294017802a14a400a852d000603f400f81cd0a1a000c02b801707a6037c1254017839a04ac23780170489015e02b800306ce007c00980a705fe1f8400a83b90026003c0018087008a114c228813b02d20c440fa80f1086d015e07f801f800603f4001850d003b03841564015800600542f6801c802b000c02b848f002a03142dd801f00a600f40b1852b0539007e0018057091e031400980150a1a020c06f801f06ce242c08482ff0fc205ec157813d07ee03dc0364109839a123c238812b0496096c39787e081d303a437440f990120f5a074c705072a1bd2062c00300ae123c28680e1018a12d423683db05f21132062c057002a000c247801f0105015e286800300ae031402b800301d203e407e8003007a04ac11f4105846a17ca07fc1cd0a1a23e400140f981d2015c02a8053002a000c14e816301fa00f202bc0f90bda015a07cc00301f203f624487e081f30054001808304f614ca074c00301d20db41b7804a81d3005428687b481c30db41b7802c8107025c3ac82d508dd005e0d184c4802b14340018015091e17b400b836701d21e1447d8082802f00542f68003091e143400e80e100a6015425a803d05e611b417c804f039a055c12680d90a56123c00b834309521f82052c5fd0e0a1bd436180a50d390386001848f0a1a020c0e685bb0cfe002a041c5ed0006123c286802d06da1c8c04183db096e036423783f703320cec19984d8805b00b4017847080c7202412440158a1a17b402b801506ce0ab200ac50d000617b402b801500c61f82054c2f90595018e0d48489025a114419b810480af000c00ec43901510056299850d00062194070801504ce012c3f0850d04ce21940018489007a1944097805708aa0b4c12b40158a66219428680030e4613941b6804b01f212ac00a8491014e031c23584c5033a0d7c122825304ae095418c801d046605f200ac0f909561c8c1b6886500c60bfc00a40f980061c8c1b68865010e242a074c43f088203f2062c43f08821cac02740a788e211b40d084c4802b143400183bf05ae139c06284c5002a0d7c06c8245067a029a070c4e10e45031e286846f02c219fc23940c58a1a19fc2fc40a9888210fc41c40a58eee1df204bc471098211b2043c4890872069409e804a800b10e417f80050e59015e286886507a20db4328821e807b11bc1a58470800b1944238400380061494002402b89ee00f2003c3db01c2090402b84e680070014001840b01d214341b3889b1216070427382c9000a102c07481c10a1a0d9c44d887107de0fc40fa83db04b2038448d8139005d000e0028007000a14b400140298a1a00aa001c0050a52021c04b8003014213c41164003812e021c48580030936001434d810300520dbc0eb40298382143401484e701fe04f40d240a18e2a1c8438c86c30cde1a743a8879d0999025e485800500060ee410d85f10fc1021e48580050552000a042c6b70d16208c3214057887610f40274045822e0532015c1cf0ed1000e00285290005005e0da818b04890056286826107a9000e0018005000f14b40a84003800a000c00383ef0796143415d890a80071f8400383f9000613ac0018005000e1044206850d002a15cc00b401586da0dbc19085c304d60a1400a4017838e139c21d808700ae0282001c005000e10441dd80170076000c4858231018d000e1dd8411081a14341128431018a025c07c80030fba0a1c18785c8800f001429687e1010a001c28685ed03c6021c05080a508760ab2003c0850e4613940a580070a1a00ac15780d9048a0db427080a904d205a40a680450ebd02a627284e108420a5430e846680570db418184e510ca143400282af01b200ac05487d906b2011c0dc813b048a064c22b40a989ca07e40af8225106500ae1b6867b0055015e13580158b2a005402b85eb0daa1662052c595002a015c2f585dd0b32174c171847d058d028604381c70fba10ec07c88e2805700ac0af405988aa064422840078fc2001402c8007010b09ac24c4007800e037c28685ed01520444130850d086a0f5202cc053000a0eec09080170076016415e810b046203042ff85ed0109016606f850d04c2184200bc2371021001e06f850d05122392002c01706ce001420b850901d2001c1da818905da17b407e80870fc1001e00285270a461f840038017000a105c074850910e206a409681950261001e00b8005082e03a400383670a12)) (q (ReplayFast.packedGroup 6 0x39c2f0856b0b2205dc31286a680ef0154028805309ba148c00f8439091e00b40e2842104fe12a4023845105a60bfc2388167012a03742874055803e10e4247802d038a108413f852b00e6002403b84a9008e11441698687068601540da400988de00f425b800880e7030425a807280ef123c21c802d00fe1374291801f038a020c10d8231015601dc06a80d70a1d020e235807f008613742918439038a123c13f852b0e92077c12c80eb116201dc041869b05e602ac0cf866281070cbc157850e803f123c21c802d038a1e141b580db0132025c004808309820bd400f809f095201fc29180c70a060e0c0ef80eb00ed031e247852900fe0e140a4887f038a14ac3c5820101c602243e181070ce20a54063827303de15ac314819682230944288410784b6090a071c36b00ee0e2c06b841e813f136429481bc81330dac24784390f0a0714210827f0a56014404f81b50132038c08786ed037a1ffa06dc48f087200b41b5852b08de11c425984b705fa027c39b80e3021e12a422880db059a041a087c1c5019e1c4a071c41307620e2a06dc439091e114417a887f0a56036c071878a81b7027c0e2850306fe06e402181290222036c0c74107813e10e41b5887f038a09ac14b810f020e005c1c5807707260ec407982db00f20a5428b85e10bca162c2d283730d6a1b74323811b0abd026604f846b02ce04b4474400d8872123c22884b7096a1fe413f82c5059e0b4400684710076011c0b3876b043606fc0778099025617bc051812d821e1d3204cc0990259047e04c811f025b020405f412b859e0f0206ec1bf013a03743a6807705b201fc19b8046824b135c3fc41218a521dac34a85070462193437785230e0e08ac35d82730402145c2f0856b0e05038e0f9843906a61e1409e81d9005a048404b800905ea12dc00f80e282430dac04f855b0715047623784d9003e059a08bc08f074220a2086c745056e0aaa084c4e506d219440ee40f38df21bec38283df0dd103c637486f50df60f7c3c140e184ba06cc02340d982b606bc0be40d3840a053c0b987a4818b108c1ba86fd0c3e0f843d940578d8a108c1ba80070dd61bf430f83df0f65001647a85250009005624687f8801713cc03440058a12002c47a80030a46001c3f08439000a0d9c27383d107b6034c29d400591ea000c3f084890a4610e400a8005018a03c431684bb00ae034c14980e102c621b448540c5800a23d400187e108721224003800b0a46005406280570a4e034c27280e101e6042406c86b5064e1aea06cc0d9121613cc34d8068821323d429380c711ea000c00585230fc212240028015018a015c06984e508720384079800701fe13cc06cc71901b2018c48540ff8dd21a9434786e50cc2094443785770a2103ce21c8157026e04ca02bc43909120bcc1758072800b1f8400588f50a46001400184390912015c01e80c50e5a03c4328400591ea000c3f084390912005402780d306da0dbc00240d391ea000c3f084890872002c28483d107b606a409680d3056a011a062c0070006142429380c4809f003402740d98d5e14c406c40c785ca1ad2060c439090e11b2059c2cd06e5008e14988df0012008a052c48507d901660ae88e6805702cc323401591ea002c0158367000614240288007114601542be838b09fe0054041402b80aa23d400184bd00161424451819f00a2001c02c802b0fc101be21c88a080b30044017c36d112d00ae21c88bc8017106c20e8059021a0294004800b005e01bc001802b00e7122421c809680df016420e841b021a13b42e5405980b2149c47a405980b2148c47a40698d4a14dc37440598a6a1f8400184bd0836105c284848908721d2c02c846f02ca056c0b083350b921a1c18b831309ce03fc169874900de01cc0348239111e030407983f680b3000c25e8007083a106c20b8509091210e4084874b018e1a1c1b6845100b2139c08b812d0239042621c84d30916058404b85c905de23aa07cc1d10dc903c6284872481db0a440ac40b38236081c05940e988721352071c1bd09b1037e01d80be80af10fc02b40d98e0a1a7437a866f0d5e194c0d584fd0ad21e22063c41b083a013a062c4bb0475029620d841d0019021617183a3029e0824196404f85fe025a026c15d044614e42e340458ce207a427986c30dea13f43294029810a1ad200cc3db07a203b40714007803a001c293852501be0a3c20e850d049a070407c8248800f00740018019000e0a2c02680290089013614584410532058c46688790a0211ba022c01d0032001c0e381e700060114027841b0432140446740458032001c0f3801d0006029420d8219097a01340b2843f08dd0066293801c800f000c07e801d000e106c001804500320024146802880c708c42f94045888207340058463097a031a00cc01d000e106c2868003003210e401680e1012e0a7c00682eb058a11bc0ad83348033011400e8007082e0064056841b0a1a000c08484bd051a1724026843f08de0a7c0ad803b00c6036406240638a1a018c1ec40d981b2202c074881301e1006600e80070836105c1fc80450006006407fc4bd009a0bbc02e40198b8a003410c83cd021a223430d8395060a00b4017801907ca0ef41234007803a143400180ff0bda03f400340a981de0492027c003091217b4286801d01fe02a421f85e9009e) (ReplayFast.packedGroup 6 0x242c20487370112015a032c6e7006e14b436f802f00061b7436386e50dc6149c37587ed07fa1db201bc6e7005e1b9401386610dc600dc34784cd0f3616f435a80650dc500de37380270cc200bc37286b503561b8c23f8003006e149448586e901e6086c267854d0b7a1a943cd80cc80cb0d743724037804e198401786e50d6a1b8c01b85bd06b900de0138661005e1b9435a81ab0dc611fc3cd845f02921b8c0138661005e1b9423f890b10da133c13585b90e760eca017c02700061b7437185230a5614a448587e10dd61ad436f80f3092a0ff428a85e10bca15ac2d2802f0ed6086c0df8393093e109c42a811b0112191c02b887f0db500be330868f024e0792013c7e100061b7437185f50c66185c01b802f00e61b7c03281ad0a4e1a9448586e901e61bac09f83fd042e009c12785cf0a2101ce1c983b90a4a0ec436386eb00561b6a032c6b50dbe01cc3728037005e0e4c111849d0dc6000c48586e901e604fc282804d042e1194127807d00ca144432386f30e9a17542eb85d902360524135879b0b4a150c22f842b09960a9a039c037005e0e4c111849d00061b74291852b0a52242c07986eb0d6a1b7c282804d07fa119428a807d0bca0fac323403792161a3c24e822f012201fc117813f093a024434780030ece00dc36d807309c6098c12786e9006e191c11786dd02061b7c07981171182163a03fc49d004221fc36d86c700061b74371807f0a52148c36f86eb089e020639c877280ff21fc36d86c70dc61b9410187cf0a4a14b40a986eb0d6a178c3a840778c8e1ad436f811b01ee14cc2bd80050b4a1b74079878280eb130c28b4073893a02444088455063e0082027c7350d8d00d610d822b0dd21ad4128868f047a1b9436f822f0cc203fc01a86730dc600140274071803a1a92037c90b04d609cc338821b11d901b61b583691221010e02186de80b70d5c02d406b8dd61b7c36e80f9110101a624f81bf11fa01a442a80b910c101a621c878708a60ce4427406781de048a021c0f908490106021804104be020411384b080b3237423684f5014d00b602c802d02ba0e9c16a810b03f60bec341405f868a06da02dc11b075a10aa02bc82d080a1eda02ac3fb0f65014638280f3001d013e485800d0a6501360df88b8809708c40df8745055604040544047892606fc24188d1009900f621c874b115211c2016c3a705f605742468439007a01640e5802d03920a64234844a808b0d9431a832a805f088c408402b880a1f12014c72107fa1bea008c0110ca5007e3db879280231b0c008869c802f063c15740118e4217f4261877a801f194c361869d0dd21c8437d811b07520ff43ad8868801b00243f0400b84a21ba2004c009027a0d4c00584d70181002e16e8529001204f41a984a7091e127c118821b08721cbc0e185bb002614ac29184d7058610e422a82cd0e5a212c00582db11ee003400b806d01a203cc30f8079020e09ac28c85e10bca162c2aa85910b4a0dcc0258029005601aa006c069032e01142b585e109e617f4306400b91ee1c84383869f0dee195402b800a801310e42478009002214a4007876b043606fc026800d0e9601bc31682fb058a0be40b283c100761144027811f09510036294800909ae0032007c009003e0bec004801f058a1f2421c848f08a2135c037816700a2052425487870a460b740388529088a14ac0e9845b005e1e2c11881d503b2181c02f805b001e0154005869d008e1bd202dc20f00b60a5407d80c900cd007e21c848f0182049400f402f8a52123c00480710782140c1078523002210e429587c908a200ec25484a709ae0204207806f02ce014430380ad010602fc26f8113005e03cc30f82db084e167439d860d052901c616782ef0f92007a035c6490dde1e9c35b4067863a019c34986650d721b2c3258273080d019e20283770b1e16442bf85e1078a019c3bd868f07c61a72033c6c307c61ad202ac6d911961a7c37b86550c42101a023c6d70ca619bc0618406803f10e440f80c08013007c21c848f005a0714210827f0a5614a402a84e700d601c400484a9008e1144169833100ce047425a84b705fe2212033c1c50ed6086c1e081df0106025413240098a52123c21c802d00aa0714273836f01e6007c291861f00e201ac210852b00860024060847105b601cc25b84d702ce114410d80950e9a10240dc81df04d61a6c12782950a3617942f385a50a86109c03384f30d6a046c32340678ca619bc36182a50d5d0026294848f087200b402a81c509ce0dbc02d801f0a4601d4038806b084214ac16e8067001211ac041805f11ee03ec12d807f03c2086c03b40838462018c05480de80ff016c21c805f11ee03ec0ea874907820bcc0b2807780d201dc39086c50e0e1a7c37b80c50ca901de279808680cf0b74294848f087200b402a81c509ce0dbc079801f0a46187c03a807100d61084029805105fe1a6c47b806702ce086c3a681df04d6093c14a85190bc2177c2c885d106ee144437a40678a521a6c47b80f300b6148c30f8439091e14ac237873709ae0d4c228831302421e2c0ea80fb022619c421385a10b3a164439d80290ef60a5202ac5290a46007c21c848f005a0714210852b09ba0154029805100ee033c08780670112042c04e816708de11c426b82ff08a2041c189806902421e2c1008671052a))) (q (q (ReplayFast.packedGroup 6 0xba200cc00109e61b5c29680070a4e009438a8009099200643378485006100661158527003a10e443f8021001e01b409f842101b21cb416184df0d7a00642624031800e08ac293801d000213cc36b852d004a1c5421c80090e0a0d5c14a84c90a0e21fc32983ab001e01b40b8802d037e01a40a085db0a2e09ac3a683f303ee028c02c891100c2019c1688446805b05c443f84c9007a09f416e873f0c11009622d80030061001e00084f30dae11dc244849d000e00b401a8527000213cc24e866f09121c5423b86c3006e15743988477000213cc2448715093a19bc36180370ac6155c329821100660eac31c86050076086c0df852f0e3e244442a82bf011202d405b845d00f6045422f82e1004900ee00084f30cde00242668670806f00042798653042200cc00481790f2a04d40a4814f006e19c201ac00109e6194c33780030e2a002414a80310a5a1b0c01a845f0f4a0524338886d043621cc135800b826a002c28b4035800213cc00180310a5a0a540a985e3006a07042164031852a002400084f30e0a03cc018403582a6178c2da8565000213cc00482950cde1b0c0bc8517026a01ba016c00109e61b5c00386530756127433784890e2a002426486f5010a0b8c338821b037e1c7c42a808906f6164c0a984b8800f000427984890e2a11dc36b80070dea0e5c171887b000213cc00186fb101a20c414a85250e09001e24e803b0912000427984770dae00b4003403180521eb2016c231000213cc38a802d037e043401a804b0a4a0a52016c00109e61c54004866f099219c401884cd04a61e6c36180a10b7a14940168704800f08c400084f3093a19bc24480030e2a11dc00484c909d2001c0e081dd027a01b414f850b052a00d433880a1029e14b410580290e0900d604d86f0800f08c4274849d00760004279866f0912000c38a8477000e00c4297887502121f5a018c00109e619bc38a80090ce2241c26682950b6a149c2b88144800f002400084f30462137c28781dd0a4a149c09a804b0d86001c3384027827e207200dc05f036e0e241c780531165004e1da849b0f560bd43768347036d003e009843d0ced00361b880b480171c9c0bc4009800213cc38c87e1000213cc276871d0a52000427984ed0e3a14ac00084f309da1c74291800109e60034005890b09da1c7400480030d360142006c00109e61c14005890b09da1c7400480030df61254295876b110e1b0c1c983b50a46194c37a85fd052a046c07885a10b3a164439d80931059002e00084f3121613b438e80090e2a000c24a86d70a5214ac291870501e60a541d280290016003409f82170a0a01e407a84a90a2a1f8c2f082cd0619003610d849f037e1dac36187150cde1204034813510aa022400686f5076e194c08d8033042205d42a9400d85c60e74403826b018605241f4400b852a000427986c3121613b438e8671001e09cc43f839d0de9000624b8000800f06ac06940018dce009c00086e5001a242a000c90b000e1bac37385250086001c37580050dba000435a80270dce1b7c00586a503821f840798439084219840d5801b10fe018c36d86c70bee121440d85a280371b9c00586a50fc2070401384390842001c37580e9008600042648039003610e403683690cee0ed437682f5097606da00dc647000a03cc0e086df0dba1ad436d88f707f61ecc03b868f049e086c3aa801b03bd002e36f8043000e1bac00286dd00021ad426480270dce013c323811b00161b1c37487e101e6044401a85d706ca169436d88f70f05002e35a86df0c8e001436e8031001615ec2d2804781e6016a005c6470d6a015c023800b0425015e27786e880631b7c19483070c8e1b6c1e083fb0ed600c2027c6df0086001c37580050dba000435a86e7004e21fc03186db0d8e1ba407985f70b3e0442018c0310d1d010e37380fd004d00de10d86f2805b12142a04007800e178c2df85e10ad6000435a86e70992009c48587e10872122401686db006e00fc32383f50d1e086c02681030cc21b1c2428790807f08c41dd8748806f144c299402d8dce144c00084c9005a00be1d88532805b242c37380270fc2122443f80070bc616fc2f0856b00021ad439e876b0cc21a3c1e3879104e607ac3a9848501120524027400780021ad437380270f8e145428b86a504e6001c34786dd080a0ff436d86df0762242c3f084890ed50006373802f0dd600b436d80010ee614b436f40018dce009c01686db099200bc37582a10bca169400081050a5a083c36f86e907fe01ac01f80708003242c32385e10b221b9c01387e1005a1b6c01786eb08b617d411587490a5a0e4c36f83c107fe0c1c1bb879306f219c4044808b0e9e00040c286a4805b1f841ba86e7005e1bac150802708b618cc30b84890a5a1b7c48586e9045621fc1b2864700420f7436381d1006e0074352803f0806100402185bd0b72161439d85cd04ee19c429f802d0b02198424282c08087152426885670cc100fe0e886c70dbe13242fa86330a2a178c2f285bf0b4a152426880430682060c0c3803e806f1bac36f84c90dba01ac1fe875c805f149c37340278dce00dc03280270a4e1baa013c52d0dbe1b8c0138661005e1b9423f80030dba0ff43e881270442015c1b287e080af1b8c01780270cc21b9429686df08fe000c36e83fd0fa2049c0a486db0fc2) (ReplayFast.packedGroup 5 0x2c337800909921bd41cd800d0d86003c382811b002214cc00286fb01e20fec2d085a90b22150c1bc83c3117d004600084f30e0a1b0c32986f5073619c400880050df603cc02a400f800213cc361800709360ee43b585250ce20a541398074801b000427986530a5a149c00084f30dea1c142fe822b0a4e0a54000839b09e6189c31c86050012003433887730bc217942c885a506f2023408c835501121d343a782810d5e0cfc0c08270801b00041cd801e8017001c24d800109e608bc09f826f1022040c1b2871f0ca60e4c38286f50016149c14a85fd001a02041bc400d8112023c338821705621d32005c00109e61bd4382839304de194c117800909921b0c299811b000a03c437d80f30b420fec2c887b306ee20a433882dd011206fc10b874d01da20fc28e851f004605fc191834e800f002426480070016006421c800d045e04fc41080150f921cb419c82c500ba003c00b8029017a22bc2574017887210840e080150f920ce4117804d1042149c1cc8041108e02ec070400f80420f042968028801b006400084f300161bd4003800f0dae0094002801d004e194c006821b037e1dac1e08433085e14b400b4027800213cc36b800900161bd41cb8025000a0a5416f80190cde189c26480af007e1c1429985fd05420d5c24283970ee617842f185e50b2216fc2d28379019610a40728048804b006400084f30dae002c37a8397000e003c00486fb004a00fc38280f307f617dc2d0859d0b221cec1bb882905ba022401e874b0e9a09ac28e882a804b000427986fb0dae002433784850032002c37a8397000e003c329800d04361dac03483c1026a149429682950d8605e42ae873b0b1a20ac1e1882c801b0004279866f0066002424283970ce200f4047820905ba0dec2c985970b0e1544006830a80330004279800b0dea1b5c00084f300061bec38a8397001200ac14a85250e0a03cc1fd860e8017001c00084f30dae0024264887f00420064361800b004a19bc117813f012205fc013818b042d0096004800109e61c5423e800310fe194c0b88037006a158c29285a5008e1c12005c019000213cc36b800710fe194c1d58021001e00242648439005219bc242800b000a007414a8025043600f401682fb0762102c396857502821f0c0fa82ae805310e4117813f002a05fc0c680268017000427980190d861b5c003887f0ca6002400585250e0a03cc1ab805b014a168a005c00109e60064361800710fe194c36b8009090a05c421c800f09920a54012821b0ce200f413982fb00161cb2012c02f0a0d006600084f30dae001c43f8653001214b42938705052a006407980290eba)) (q (ReplayFast.packedGroup 2 0x2404485c1116d0026139800109e6170413987530a9e052439a87148007001c24d8005076a0d9410d8671000213cc11586c30402002c01c86530cde002426487050026006c1d4811b0e2a000c16e847f029e03cc23085ad0b6616d42c485a50aca15c4215879503da0d4405880b30089001600084f30ca6) (ReplayFast.packedGroup 1 0x11ea1f8448580070d360004279800b0cde001c0028365040208ac10d86c30ce2000c292829504e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095575 : (runProg 6 (evenMask 217) (s1095575,get4 s1095575 0) p1095575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h106 h123 h126 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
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
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1375,Z2390,Z3932⟩,⟨Z459,Z1566,Z2657,Z4059⟩,⟨(R u71 Z720 71),Z1795,(R u128 Z3096 128),Z4143⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2203,Z3651,(R u53 (R u21 Z1013 21) 53)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1408,Z2433,Z3968⟩,⟨Z516,Z1587,Z2690,Z4077⟩,⟨Z772,Z1841,(R Z3263 u123 123),(R Z4167 u126 126)⟩,⟨(R u71 Z1155 71),Z2230,Z3760,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1466,(R u121 Z2529 121),Z4018⟩,⟨Z575,(R u1 Z1644 1),(R Z2854 u117 117),Z4098⟩,⟨Z889,(R u37 (R u7 Z1971 7) 37),Z3335,Z889⟩,⟨(R u121 Z1249 121),(R Z2271 u106 106),Z3830,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1529 u126 126),(R (R Z2618 u49 49) u59 59),(R Z4037 u106 106)⟩,⟨Z625,Z1752,(R u121 Z2942 121),(R Z4116 u106 106)⟩,⟨Z937,Z2061,Z3512,Z937⟩,⟨(R Z1319 u122 122),Z2332,Z3883,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1383,Z2401,Z3938⟩,⟨Z474,Z1572,Z2675,Z4063⟩,⟨(R u71 Z727 71),Z1820,(R u121 Z3143 121),Z4147⟩,⟨(R u70 Z1095 70),(R Z2217 u123 123),Z3708,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1413,(R Z2460 u64 64),(R Z3976 u126 126)⟩,⟨Z524,(R Z1612 u64 64),Z2792,Z4082⟩,⟨Z791,Z1850,(R u128 Z3307 128),Z791⟩,⟨Z1170,Z2236,Z3764,Z1170⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1478 u85 85),Z2571,Z4022⟩,⟨Z580,(R u65 Z1682 65),Z2859,Z4103⟩,⟨Z898,(R u71 Z2002 71),Z3372,Z898⟩,⟨(R u121 Z1257 121),Z2305,Z3862,(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1533 u126 126),Z2630,Z4041⟩,⟨(R u70 Z664 70),Z1769,(R u58 (R u57 Z2947 57) 58),(R (R Z4121 u106 106) u126 126)⟩,⟨Z947,(R u121 Z2104 121),Z3572,Z947⟩,⟨(R (R Z1344 u25 25) u59 59),Z2342,Z3904,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1392,Z2412,Z3950⟩,⟨Z490,Z1578,Z2681,Z4067⟩,⟨Z735,Z1826,(R (R (R Z3182 u54 54) u61 61) u64 64),Z4154⟩,⟨(R u70 Z1102 70),(R Z2222 u123 123),Z3719,(R u70 Z1102 70)⟩⟩,⟨⟨Z141,Z1417,(R u128 Z2471 128),Z3986⟩,⟨Z529,(R u128 Z1617 128),(R Z2805 u126 126),Z4089⟩,⟨(R u65 Z834 65),(R u70 Z1944 70),(R u128 (R Z3313 u126 126) 128),(R u65 Z834 65)⟩,⟨Z1196,Z2255,Z3789,Z1196⟩⟩,⟨⟨(R u71 Z311 71),Z1485,(R Z2588 u122 122),Z4028⟩,⟨Z609,Z1725,(R (R (R Z2883 u54 54) u55 55) u64 64),Z4107⟩,⟨Z913,Z2011,Z3386,Z913⟩,⟨Z1263,(R Z2323 u101 101),Z3874,Z1263⟩⟩,⟨⟨(R u65 Z409 65),Z1540,(R Z2644 u123 123),Z4047⟩,⟨(R u70 Z673 70),Z1777,(R u58 (R u57 Z2951 57) 58),Z4128⟩,⟨Z951,(R u58 Z2137 58),Z3579,Z951⟩,⟨Z1353,Z2359,Z3914,Z1353⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1404,Z2421,(R Z3958 u106 106)⟩,⟨Z506,Z1583,Z2686,Z4071⟩,⟨Z752,Z1832,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4163 u126 126)⟩,⟨(R u71 Z1142 71),Z2226,Z3733,(R u71 Z1142 71)⟩⟩,⟨⟨Z188,Z1422,(R u121 Z2516 121),(R Z4011 u126 126)⟩,⟨Z557,(R u128 Z1628 128),Z2840,Z4093⟩,⟨Z876,(R u70 Z1950 70),Z3319,Z876⟩,⟨Z1213,Z2266,Z3826,Z1213⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1512,(R Z2593 u122 122),Z4033⟩,⟨Z616,(R Z1744 u106 106),Z2908,Z4112⟩,⟨Z929,Z2039,Z3439,Z929⟩,⟨Z1309,(R Z2327 u101 101),Z3879,Z1309⟩⟩,⟨⟨Z421,Z1561,Z2648,(R Z4052 u106 106)⟩,⟨(R u70 Z679 70),Z1784,(R u58 (R u57 Z2956 57) 58),Z4132⟩,⟨Z977,(R (R Z2193 u41 41) u59 59),Z3616,Z977⟩,⟨(R Z1371 u123 123),Z2382,Z3920,(R Z1371 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1379,Z2392,Z3934⟩,⟨(R Z469 u106 106),Z1567,Z2665,Z4060⟩,⟨(R u71 Z721 71),Z1796,(R u128 Z3097 128),Z4144⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2205,Z3652,(R u53 (R u21 Z1019 21) 53)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1410,Z2435,Z3972⟩,⟨Z519,(R Z1609 u64 64),Z2691,Z4078⟩,⟨Z787,Z1843,(R u128 Z3295 128),Z787⟩,⟨(R u71 Z1156 71),Z2232,Z3761,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1475 u85 85),(R Z2537 u117 117),Z4019⟩,⟨Z577,(R u37 (R u1 Z1653 1) 37),(R Z2855 u117 117),(R Z4100 u126 126)⟩,⟨Z892,(R u71 Z1991 71),Z3339,Z892⟩,⟨(R u121 Z1251 121),Z2276,Z3858,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1530 u126 126),(R (R Z2619 u55 55) u59 59),Z4038⟩,⟨(R Z627 u69 69),Z1754,(R u121 Z2943 121),(R Z4117 u106 106)⟩,⟨Z939,Z2062,Z3514,Z939⟩,⟨(R Z1320 u122 122),Z2335,Z3884,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1384,Z2409,Z3944⟩,⟨Z478,Z1573,Z2676,Z4064⟩,⟨(R u71 Z729 71),Z1823,(R u121 Z3144 121),Z4149⟩,⟨(R u70 Z1097 70),(R Z2219 u123 123),Z3710,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1414,(R Z2461 u64 64),Z3978⟩,⟨Z525,(R Z1613 u64 64),(R (R Z2800 u117 117) u126 126),Z4084⟩,⟨(R u65 Z821 65),Z1851,(R u128 Z3308 128),(R u65 Z821 65)⟩,⟨Z1181,Z2238,Z3784,Z1181⟩⟩,⟨⟨(R u71 Z308 71),(R Z1479 u85 85),Z2577,Z4023⟩,⟨Z590,(R Z1687 u101 101),Z2878,Z4104⟩,⟨Z902,(R u71 Z2003 71),Z3373,Z902⟩,⟨(R u121 Z1258 121),Z2306,Z3866,(R u121 Z1258 121)⟩⟩,⟨⟨(R u65 Z403 65),Z1534,Z2639,Z4042⟩,⟨(R u70 Z667 70),Z1772,(R u58 (R u57 Z2948 57) 58),(R Z4122 u106 106)⟩,⟨Z948,(R u121 Z2106 121),Z3575,Z948⟩,⟨(R (R Z1345 u25 25) u59 59),Z2343,Z3906,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1393,Z2415,Z3954⟩,⟨Z493,Z1579,Z2682,Z4068⟩,⟨Z739,Z1827,Z3211,Z4155⟩,⟨(R u70 Z1103 70),Z2223,Z3721,(R u70 Z1103 70)⟩⟩,⟨⟨Z161,Z1419,(R u128 Z2473 128),(R Z3993 u106 106)⟩,⟨Z550,(R u128 Z1620 128),Z2837,Z4090⟩,⟨(R Z840 u85 85),(R u70 Z1946 70),(R u128 (R Z3314 u126 126) 128),(R Z840 u85 85)⟩,⟨Z1200,Z2256,Z3791,Z1200⟩⟩,⟨⟨(R u71 Z312 71),Z1508,(R Z2589 u122 122),(R Z4030 u126 126)⟩,⟨Z610,Z1731,(R (R Z2884 u55 55) u64 64),Z4109⟩,⟨Z916,Z2022,Z3390,Z916⟩,⟨Z1269,(R Z2324 u101 101),Z3875,Z1269⟩⟩,⟨⟨(R u65 Z411 65),Z1541,(R Z2645 u123 123),Z4048⟩,⟨(R u70 Z674 70),Z1778,(R u58 (R u57 Z2952 57) 58),Z4129⟩,⟨Z973,(R Z2139 u41 41),Z3613,Z973⟩,⟨Z1354,(R (R Z2376 u106 106) u126 126),Z3916,Z1354⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1405,Z2422,Z3960⟩,⟨Z510,Z1584,Z2687,Z4073⟩,⟨Z758,Z1837,(R (R (R Z3235 u55 55) u61 61) u64 64),Z4164⟩,⟨(R u71 Z1144 71),Z2227,Z3735,(R u71 Z1144 71)⟩⟩,⟨⟨Z189,Z1427,(R u121 Z2522 121),(R Z4012 u126 126)⟩,⟨Z566,(R u128 Z1629 128),Z2849,Z4094⟩,⟨Z878,(R u70 Z1951 70),Z3320,Z878⟩,⟨Z1214,Z2268,Z3827,Z1214⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1513,Z2594,Z4034⟩,⟨Z618,(R Z1745 u106 106),(R u121 Z2939 121),(R Z4113 u106 106)⟩,⟨Z931,Z2049,Z3472,Z931⟩,⟨Z1312,(R Z2328 u101 101),Z3880,Z1312⟩⟩,⟨⟨Z425,Z1563,Z2651,Z4053⟩,⟨Z682,Z1786,Z3052,(R Z4138 u126 126)⟩,⟨Z1001,(R (R Z2194 u41 41) u59 59),Z3618,Z1001⟩,⟨(R Z1372 u123 123),Z2383,Z3924,(R Z1372 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1380,Z2394,(R Z3935 u126 126)⟩,⟨(R Z472 u106 106),Z1569,Z2666,(R Z4061 u126 126)⟩,⟨(R u71 Z723 71),Z1798,Z3098,(R Z4145 u126 126)⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2209,Z3654,(R u53 (R u21 Z1022 21) 53)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1411,(R Z2456 u64 64),Z3974⟩,⟨Z521,(R Z1610 u64 64),Z2693,(R Z4079 u106 106)⟩,⟨Z789,Z1848,(R u128 Z3296 128),Z789⟩,⟨(R Z1158 u85 85),Z2234,Z3762,(R Z1158 u85 85)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1476 u85 85),Z2541,Z4020⟩,⟨Z578,(R u65 Z1670 65),(R Z2856 u117 117),Z4101⟩,⟨Z894,(R u71 Z1993 71),Z3341,Z894⟩,⟨(R u121 Z1252 121),(R (R Z2299 u41 41) u61 61),Z3860,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1531 u126 126),(R (R (R Z2620 u49 49) u55 55) u59 59),Z4039⟩,⟨(R u6 Z648 6),Z1760,(R u121 Z2944 121),(R Z4119 u106 106)⟩,⟨Z942,Z2063,Z3515,Z942⟩,⟨(R Z1321 u122 122),Z2340,Z3885,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1388,Z2410,Z3946⟩,⟨Z481,Z1575,Z2677,Z4065⟩,⟨(R u71 Z730 71),Z1824,(R u121 Z3150 121),(R Z4151 u126 126)⟩,⟨(R u70 Z1099 70),(R Z2220 u123 123),Z3716,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1415,(R u128 Z2464 128),Z3980⟩,⟨Z526,Z1614,(R (R Z2801 u117 117) u126 126),Z4086⟩,⟨(R u65 Z828 65),(R u53 (R u37 Z1860 37) 53),(R u128 Z3309 128),(R u65 Z828 65)⟩,⟨Z1184,Z2241,Z3786,Z1184⟩⟩,⟨⟨(R u71 Z309 71),(R Z1480 u85 85),Z2579,Z4024⟩,⟨Z599,Z1693,(R (R (R Z2880 u54 54) u55 55) u64 64),Z4105⟩,⟨Z905,(R u71 Z2004 71),Z3382,Z905⟩,⟨(R u121 Z1260 121),Z2309,Z3868,(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1535,(R Z2641 u123 123),Z4044⟩,⟨(R u70 Z668 70),Z1774,(R u58 (R u57 Z2949 57) 58),Z4123⟩,⟨Z949,(R u121 Z2107 121),Z3577,Z949⟩,⟨(R (R Z1346 u25 25) u59 59),Z2345,Z3908,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1402,Z2419,Z3956⟩,⟨Z501,Z1581,Z2684,Z4069⟩,⟨Z745,Z1828,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64),(R Z4156 u126 126)⟩,⟨(R Z1105 u85 85),Z2224,Z3722,(R Z1105 u85 85)⟩⟩,⟨⟨Z163,Z1420,(R u128 Z2477 128),(R Z3994 u106 106)⟩,⟨Z551,(R u128 Z1622 128),Z2838,(R Z4091 u106 106)⟩,⟨Z845,(R u70 Z1947 70),(R u128 (R Z3316 u126 126) 128),Z845⟩,⟨Z1210,Z2257,Z3792,Z1210⟩⟩,⟨⟨(R u71 Z313 71),Z1509,(R Z2591 u122 122),Z4031⟩,⟨Z612,(R Z1741 u106 106),(R (R Z2885 u54 54) u64 64),Z4110⟩,⟨Z926,Z2025,Z3434,Z926⟩,⟨Z1306,Z2325,Z3876,Z1306⟩⟩,⟨⟨(R u65 Z412 65),Z1547,(R Z2646 u123 123),Z4050⟩,⟨(R u70 Z676 70),Z1780,(R u58 (R u57 Z2953 57) 58),(R Z4130 u126 126)⟩,⟨Z975,Z2170,Z3614,Z975⟩,⟨Z1365,(R (R Z2378 u106 106) u126 126),(R Z3917 u106 106),Z1365⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1406,Z2424,Z3964⟩,⟨Z512,Z1585,Z2688,(R Z4075 u126 126)⟩,⟨Z760,Z1839,(R u128 Z3246 128),(R Z4165 u126 126)⟩,⟨(R u71 Z1146 71),Z2228,Z3758,(R u71 Z1146 71)⟩⟩,⟨⟨Z190,Z1428,(R u121 Z2523 121),Z4015⟩,⟨Z568,Z1634,Z2850,Z4095⟩,⟨Z880,(R Z1952 u101 101),Z3327,Z880⟩,⟨Z1215,Z2269,Z3828,Z1215⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1518,(R (R (R Z2615 u49 49) u55 55) u59 59),Z4035⟩,⟨Z619,Z1746,(R u121 Z2940 121),(R Z4114 u106 106)⟩,⟨Z933,Z2059,Z3508,Z933⟩,⟨(R Z1317 u122 122),Z2329,Z3881,(R Z1317 u122 122)⟩⟩,⟨⟨Z450,Z1564,Z2653,Z4055⟩,⟨(R u7 Z691 7),Z1789,(R (R Z3077 u59 59) u64 64),Z4139⟩,⟨Z1002,(R Z2195 u59 59),Z3619,Z1002⟩,⟨(R Z1373 u123 123),Z2385,Z3926,(R Z1373 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1381,Z2399,(R Z3936 u126 126)⟩,⟨(R Z473 u106 106),Z1571,Z2674,Z4062⟩,⟨(R u71 Z726 71),Z1799,(R (R Z3102 u122 122) u123 123),Z4146⟩,⟨(R u21 (R u6 Z1060 6) 21),Z2214,Z3656,(R u21 (R u6 Z1060 6) 21)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1412,(R Z2458 u64 64),(R Z3975 u126 126)⟩,⟨Z522,(R Z1611 u64 64),Z2791,Z4080⟩,⟨Z790,Z1849,(R u128 Z3297 128),Z790⟩,⟨Z1163,Z2235,Z3763,Z1163⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1477,Z2570,(R Z4021 u106 106)⟩,⟨Z579,(R u65 Z1676 65),Z2857,(R Z4102 u106 106)⟩,⟨Z897,(R u71 Z1994 71),Z3351,Z897⟩,⟨(R u121 Z1255 121),Z2303,Z3861,(R u121 Z1255 121)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1532 u126 126),Z2627,Z4040⟩,⟨(R u70 Z661 70),Z1763,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4120 u106 106)⟩,⟨Z945,(R u121 Z2102 121),Z3546,Z945⟩,⟨Z1322,Z2341,Z3886,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1390,Z2411,Z3948⟩,⟨Z484,Z1576,Z2678,(R Z4066 u106 106)⟩,⟨(R u71 Z732 71),Z1825,(R (R Z3155 u117 117) u126 126),Z4152⟩,⟨(R u70 Z1100 70),(R Z2221 u123 123),Z3718,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1416,(R u128 Z2467 128),Z3984⟩,⟨Z527,Z1616,(R (R Z2803 u117 117) u126 126),(R Z4088 u126 126)⟩,⟨(R u65 Z832 65),(R u53 (R u37 Z1869 37) 53),(R u128 (R Z3312 u126 126) 128),(R u65 Z832 65)⟩,⟨Z1194,Z2242,Z3787,Z1194⟩⟩,⟨⟨(R u71 Z310 71),Z1481,Z2583,Z4026⟩,⟨Z607,Z1722,(R (R (R Z2881 u54 54) u55 55) u64 64),Z4106⟩,⟨Z907,(R Z2005 u101 101),Z3384,Z907⟩,⟨(R u121 Z1261 121),Z2315,Z3873,(R u121 Z1261 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1538,(R Z2642 u123 123),(R Z4046 u126 126)⟩,⟨(R u70 Z670 70),Z1775,(R u58 (R u57 Z2950 57) 58),Z4124⟩,⟨Z950,(R u121 Z2109 121),Z3578,Z950⟩,⟨(R Z1347 u59 59),Z2357,Z3910,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1403,Z2420,(R Z3957 u106 106)⟩,⟨Z503,Z1582,Z2685,Z4070⟩,⟨Z749,Z1829,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64),Z4157⟩,⟨Z1110,Z2225,Z3724,Z1110⟩⟩,⟨⟨Z187,Z1421,Z2483,Z4000⟩,⟨Z552,(R u128 Z1623 128),Z2839,Z4092⟩,⟨Z875,(R u70 Z1949 70),Z3317,Z875⟩,⟨Z1212,Z2259,Z3823,Z1212⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1510,(R Z2592 u122 122),Z4032⟩,⟨Z613,(R Z1743 u106 106),(R u128 Z2887 128),(R Z4111 u126 126)⟩,⟨Z928,Z2028,Z3437,Z928⟩,⟨Z1307,(R Z2326 u101 101),Z3878,Z1307⟩⟩,⟨⟨Z417,Z1549,Z2647,Z4051⟩,⟨(R u70 Z677 70),Z1783,(R u58 (R u57 Z2954 57) 58),Z4131⟩,⟨Z976,(R (R Z2191 u41 41) u59 59),Z3615,Z976⟩,⟨(R Z1370 u123 123),(R (R Z2381 u106 106) u126 126),(R Z3918 u106 106),(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1407,Z2432,Z3966⟩,⟨Z513,Z1586,Z2689,Z4076⟩,⟨Z766,Z1840,(R u128 Z3247 128),Z4166⟩,⟨(R u71 Z1153 71),Z2229,Z3759,(R u71 Z1153 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1457,(R u121 Z2528 121),Z4017⟩,⟨Z574,Z1640,(R Z2853 u117 117),Z4096⟩,⟨Z886,Z1958,Z3328,Z886⟩,⟨(R u121 Z1246 121),(R Z2270 u106 106),Z3829,(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1519,(R (R (R Z2616 u49 49) u55 55) u59 59),Z4036⟩,⟨Z622,Z1751,(R u121 Z2941 121),(R Z4115 u106 106)⟩,⟨Z935,Z2060,Z3510,Z935⟩,⟨(R Z1318 u122 122),Z2330,Z3882,(R Z1318 u122 122)⟩⟩,⟨⟨Z453,Z1565,Z2654,Z4057⟩,⟨(R u71 Z714 71),Z1794,(R u128 Z3095 128),Z4141⟩,⟨Z1003,Z2201,Z3620,Z1003⟩,⟨(R Z1374 u123 123),Z2388,Z3928,(R Z1374 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
