import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 140200686117047) (lf 139104396091621) (lf 128655343566906)) (node (lf 10805813397) (lf 58829979607107) (lf 1900728) (lf 139654083887216)) (node (lf 128104984289445) (lf 52233044189259) (lf 3309867) (lf 128104984289445)) (node (lf 93696104730989123407855654) (lf 6913024035) (lf 3383707) (lf 93696104730989123407855654))) (node (node (lf 1695903) (lf 106115288670369) (lf 132507192090799) (lf 123158724870216)) (node (lf 8191210140627843104918) (lf 6375989319) (lf 8389501021) (lf 8191210140627843104918)) (node (lf 12685025453) (lf 51133398294557) (lf 3350935) (lf 12685025453)) (node (lf 106115288719541) (lf 1892455) (lf 139648178307096) (lf 106115288719541))) (node (node (lf 117110136316053) (lf 125908377215173) (lf 132507192107217) (lf 1785946)) (node (lf 29140078370853) (lf 132506252353737) (lf 8389533761) (lf 29140078370853)) (node (lf 8781505959783715651750) (lf 53332690034767) (lf 3318163) (lf 8781505959783715651750)) (node (lf 34638576115755) (lf 62129454227497) (lf 102266661453876) (lf 34638576115755))) (node (node (lf 119307817394327) (lf 1646665) (lf 974899) (lf 131956428636256)) (node (lf 56628540203047) (lf 120960776315076) (lf 3195149) (lf 56628540203047)) (node (lf 3959840803) (lf 123710025113761) (lf 3506539) (lf 3959840803)) (node (lf 139101174472861) (lf 15638012073) (lf 1490998) (lf 139101174472861)))) (node (node (node (lf 13020446866) (lf 9371810785588751548590) (lf 139104127590605) (lf 109964048269376)) (node (lf 14832345237) (lf 1679437) (lf 2089213) (lf 14832345237)) (node (lf 58827831877675) (lf 52232909905995) (lf 3391797) (lf 58827831877675)) (node (lf 101167352037526) (lf 107598678076773038304280644) (lf 98966247473176) (lf 101167352037526))) (node (node (lf 10134659219) (lf 869299194036617376) (lf 140203907735727) (lf 131954818023496)) (node (lf 123705863954589) (lf 16040730831) (lf 139104060407996) (lf 123705863954589)) (node (lf 15906349229) (lf 123709890978005) (lf 3457353) (lf 15906349229)) (node (lf 12416639129) (lf 131407277777063) (lf 105564391079976) (lf 12416639129))) (node (node (lf 954862087519248530) (lf 1026937276696404162) (lf 132507057856689) (lf 1917034)) (node (lf 125906229436579) (lf 5704933443) (lf 3187075) (lf 125906229436579)) (node (lf 106114751783085) (lf 123710025195727) (lf 3424613) (lf 106114751783085)) (node (lf 1548349) (lf 128108608659657) (lf 1474612) (lf 1548349))) (node (node (lf 7969822186296669536392) (lf 99135754527527676485861384) (lf 13651122103079349665842) (lf 128658162139236)) (node (lf 1035923583082487970) (lf 1777753) (lf 3211535) (lf 1035923583082487970)) (node (lf 93091568025198314593337364) (lf 1013431976714764496) (lf 3473779) (lf 93091568025198314593337364)) (node (lf 9298023808194401632412) (lf 13355938164705535475754) (lf 126456051843126) (lf 9298023808194401632412)))) (node (node (node (lf 13423149193) (lf 1581121) (lf 62129856929895) (lf 123158187999296)) (node (lf 10805829787) (lf 14027432133) (lf 2089195) (lf 10805829787)) (node (lf 129204361732267) (lf 12765570287405265141786) (lf 3522869) (lf 129204361732267)) (node (lf 31339772813337) (lf 107598678076773038304034852) (lf 116558433779736) (lf 31339772813337))) (node (node (lf 29138736029715) (lf 1613893) (lf 9372026984762366017742) (lf 119860995244116)) (node (lf 864779649745649816) (lf 16040714439) (lf 140203706269886) (lf 864779649745649816)) (node (lf 7449468967) (lf 121510733455517) (lf 3375445) (lf 7449468967)) (node (lf 12416622745) (lf 127558852591782) (lf 119858042454056) (lf 12416622745))) (node (node (lf 86871620378770) (lf 56630151028807) (lf 1085498367919390896) (lf 123159932829786)) (node (lf 1026915284316102818) (lf 1744981) (lf 3326211) (lf 1026915284316102818)) (node (lf 864788446912544936) (lf 1008928926708908190) (lf 3359079) (lf 864788446912544936)) (node (lf 33539064504349) (lf 15638257865) (lf 128654940913716) (lf 33539064504349))) (node (node (lf 50031738724379) (lf 119311039013061) (lf 7852564565) (lf 128658296356966)) (node (lf 89464347826477860678582308) (lf 53332287234073) (lf 3490073) (lf 89464347826477860678582308)) (node (lf 103916265447573) (lf 1013431976446263456) (lf 3449251) (lf 103916265447573)) (node (lf 69823350956091) (lf 68726792478821) (lf 139650191573046) (lf 69823350956091)))) (node (node (node (lf 1679533) (lf 106115691389105) (lf 61030076833871) (lf 131954281152576)) (node (lf 12819095707) (lf 8707854109071898132676) (lf 1925307) (lf 12819095707)) (node (lf 3288703013) (lf 53332555817045) (lf 3473719) (lf 3288703013)) (node (lf 35737953542185) (lf 129757943210180) (lf 125354526933016) (lf 35737953542185))) (node (node (lf 46732801155093) (lf 55531042054213) (lf 9372022478413690945710) (lf 128657088397396)) (node (lf 93469629776035) (lf 53331750412361) (lf 8523751521) (lf 93469629776035)) (node (lf 12819226795) (lf 139103053717709) (lf 3490133) (lf 12819226795)) (node (lf 7084382990303170461848) (lf 57731273498665) (lf 131952670539816) (lf 7084382990303170461848))) (node (node (lf 13745439023113) (lf 127007486173379) (lf 958563) (lf 139652607492186)) (node (lf 1368103) (lf 121510599237829) (lf 3514795) (lf 1368103)) (node (lf 3557187619) (lf 1843297) (lf 3359083) (lf 3557187619)) (node (lf 106115557138605) (lf 15638241481) (lf 102266795671606) (lf 106115557138605))) (node (node (lf 1946378261) (lf 8560262142083443753096) (lf 8523800631) (lf 131957099724906)) (node (lf 97318121824421) (lf 15101272265) (lf 3375401) (lf 97318121824421)) (node (lf 103366442524820) (lf 6778806339) (lf 3391869) (lf 103366442524820)) (node (lf 69823216705583) (lf 132507057873125) (lf 119859250413626) (lf 69823216705583))))) (node (node (node (node (lf 1335443) (lf 140200686117039) (lf 132507057823917) (lf 131953878499386)) (node (lf 12684894365) (lf 120410416455883) (lf 1769656) (lf 139654889193596)) (node (lf 128105521160357) (lf 52233044189211) (lf 3178801) (lf 128105521160357)) (node (lf 93696104703966975552176150) (lf 7181459523) (lf 3408255) (lf 93696104703966975552176150))) (node (node (lf 1695919) (lf 869299194305118384) (lf 140203907735783) (lf 125357748158536)) (node (lf 53328528793625) (lf 14027448523) (lf 14020088509751603462204) (lf 53328528793625)) (node (lf 15906250925) (lf 68725718605901) (lf 3547567) (lf 15906250925)) (node (lf 12416639157) (lf 108203214782563847118798918) (lf 98967321215016) (lf 12416639157))) (node (node (lf 117110136348821) (lf 125908377247941) (lf 132507192074449) (lf 1835104)) (node (lf 55528357437477) (lf 1008921229322191048) (lf 8389402689) (lf 55528357437477)) (node (lf 1450033) (lf 69825498701915) (lf 3514795) (lf 1450033)) (node (lf 11584834534455804051498) (lf 57731139051561) (lf 105565196386356) (lf 11584834534455804051498))) (node (node (lf 101715631349909) (lf 40136939708425) (lf 811091) (lf 138553498501216)) (node (lf 127005338427555) (lf 120960776315028) (lf 3244301) (lf 127005338427555)) (node (lf 3959840787) (lf 123709890961617) (lf 3482023) (lf 3959840787)) (node (lf 139100905971885) (lf 8855486620552901755048) (lf 119858981978166) (lf 139100905971885)))) (node (node (node (lf 40134926082057) (lf 9371810785588751548574) (lf 139104127590573) (lf 116561118134336)) (node (lf 2214846487) (lf 5436448843) (lf 2072811) (lf 2214846487)) (node (lf 58827831894059) (lf 52232909905947) (lf 3424565) (lf 58827831894059)) (node (lf 104465886920854) (lf 107598678076773038304280612) (lf 100065759117336) (lf 104465886920854))) (node (node (lf 10403094675) (lf 869298094524989600) (lf 140203773485231) (lf 138551887888456)) (node (lf 123708011454623) (lf 13893198023) (lf 2089087) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 123709890977997) (lf 3490121) (lf 8707709976289488486564)) (node (lf 106115288703129) (lf 131407143297191) (lf 109962437656616) (lf 106115288703129))) (node (node (lf 30238650343447) (lf 1026937276964839618) (lf 132506789224625) (lf 1966192)) (node (lf 125906229469349) (lf 5704933395) (lf 3195139) (lf 125906229469349)) (node (lf 132504104607919) (lf 140202833862875) (lf 3457381) (lf 132504104607919)) (node (lf 35738222026805) (lf 128108608659625) (lf 123157382692916) (lf 35738222026805))) (node (node (lf 7969822190145161576584) (lf 119310502125765) (lf 8389566565) (lf 131956697071716)) (node (lf 1035927981128999074) (lf 53332287332425) (lf 3244303) (lf 1035927981128999074)) (node (lf 93091568007182266614972436) (lf 8302034753247350751392) (lf 3506547) (lf 93091568007182266614972436)) (node (lf 9298010295745849426076) (lf 1941613) (lf 128655075131446) (lf 9298010295745849426076)))) (node (node (node (lf 147339658756124) (lf 106115691421881) (lf 69826572574827) (lf 125357211287616)) (node (lf 10805829783) (lf 15906513101) (lf 2089179) (lf 10805829783)) (node (lf 1053944579064430763) (lf 14967070875) (lf 3359031) (lf 1053944579064430763)) (node (lf 35737953558569) (lf 130307766132901) (lf 1245208) (lf 35737953558569))) (node (node (lf 46730922074131) (lf 46734143692867) (lf 9372026984762366017710) (lf 123159530176596)) (node (lf 1008894837821505688) (lf 16040845519) (lf 8523849841) (lf 1008894837821505688)) (node (lf 11879702695) (lf 139103322218709) (lf 3391829) (lf 11879702695)) (node (lf 12953526441) (lf 130857387475110) (lf 123156577386536) (lf 12953526441))) (node (node (lf 100065759912082) (lf 1468216364308684866) (lf 1085498367650955440) (lf 125358956118106)) (node (lf 1026919682362613922) (lf 102762974726248130400632900) (lf 3350935) (lf 1026919682362613922)) (node (lf 1080961229026328744) (lf 1144037465621479582) (lf 3408231) (lf 1080961229026328744)) (node (lf 68723570860085) (lf 15638257833) (lf 131953475846196) (lf 68723570860085))) (node (node (lf 50031738740763) (lf 128107132035269) (lf 7852564533) (lf 131956831289446)) (node (lf 89464347826474012186542088) (lf 15101272277) (lf 3440927) (lf 89464347826474012186542088)) (node (lf 101716973625493) (lf 1013430876934635680) (lf 3187075) (lf 101716973625493)) (node (lf 69823350956087) (lf 68727060930661) (lf 105565599039546) (lf 69823350956087)))) (node (node (node (lf 13691617436) (lf 106115691389089) (lf 61030076833839) (lf 138551351017536)) (node (lf 12819095703) (lf 1695823) (lf 1794235) (lf 12819095703)) (node (lf 7315267629) (lf 68725987057755) (lf 3522871) (lf 7315267629)) (node (lf 35737953542169) (lf 129757943210148) (lf 126454038577176) (lf 35737953542169))) (node (node (lf 46732801187861) (lf 117111478853827) (lf 1974385) (lf 131955623329876)) (node (lf 1351717) (lf 12396716473473078771788) (lf 8523751489) (lf 1351717)) (node (lf 12819226791) (lf 139103053717661) (lf 3539285) (lf 12819226791)) (node (lf 1531963) (lf 62129454243881) (lf 138549740404776) (lf 1531963))) (node (node (lf 84628054252196339615170568) (lf 113263121064130) (lf 958547) (lf 125359358771296)) (node (lf 56627600613411) (lf 121510599237781) (lf 3547567) (lf 56627600613411)) (node (lf 3959873587) (lf 6510338137) (lf 3391851) (lf 3959873587)) (node (lf 106115557138589) (lf 15638241449) (lf 105565330604086) (lf 106115557138589))) (node (node (lf 10805813403) (lf 1663051) (lf 7986798647) (lf 138554169589866)) (node (lf 101716168335525) (lf 15101272217) (lf 3408169) (lf 101716168335525)) (node (lf 101167217803412) (lf 6778806307) (lf 3416479) (lf 101167217803412)) (node (lf 69823216705567) (lf 132507057873101) (lf 123157785346106) (lf 69823216705567))))) (node (node (node (node (lf 1597587) (lf 140200686117023) (lf 139104396091597) (lf 138550948364346)) (node (lf 14832378013) (lf 129207314784459) (lf 15571026104) (lf 14832378013)) (node (lf 8560118009301034123400) (lf 51133398278219) (lf 3211569) (lf 8560118009301034123400)) (node (lf 104465954168998) (lf 1876069) (lf 3441023) (lf 104465954168998))) (node (node (lf 13825851550) (lf 869299194305118368) (lf 132507192058063) (lf 126457259802696)) (node (lf 53330676293657) (lf 14027448519) (lf 16980484285) (lf 53330676293657)) (node (lf 12684992677) (lf 68725987057749) (lf 3342663) (lf 12684992677)) (node (lf 12953526455) (lf 108203214782563847118798886) (lf 100066832859176) (lf 12953526455))) (node (node (lf 810733705035423890) (lf 954875284611965122) (lf 132507192074417) (lf 1867876)) (node (lf 55528894308389) (lf 1080978823360118984) (lf 7584096321) (lf 55528894308389)) (node (lf 35737416605737) (lf 53332690034719) (lf 3375461) (lf 35737416605737)) (node (lf 11584834534455804051482) (lf 132506789404901) (lf 109963242962996) (lf 11584834534455804051482))) (node (node (lf 119307817394325) (lf 99135754527523827993837576) (lf 811059) (lf 139653010145376)) (node (lf 127005875298467) (lf 118761551593620) (lf 3293453) (lf 127005875298467)) (node (lf 1482805) (lf 123709890961569) (lf 3359091) (lf 1482805)) (node (lf 139100905971869) (lf 1925227) (lf 123157516910646) (lf 139100905971869)))) (node (node (node (lf 11275534473) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 1572928)) (node (lf 4228112407) (lf 13758980293) (lf 2072795) (lf 4228112407)) (node (lf 58827831861283) (lf 12765570287955625001034) (lf 3473717) (lf 58827831861283)) (node (lf 1515577) (lf 107598382910851810972958756) (lf 102264782405656) (lf 1515577))) (node (node (lf 10403111059) (lf 13356277955) (lf 140203773452495) (lf 139651399532616)) (node (lf 123708011454621) (lf 16040714443) (lf 14093884494345342271550) (lf 123708011454621)) (node (lf 7449485359) (lf 121510733455565) (lf 3178833) (lf 7449485359)) (node (lf 12953526453) (lf 130857454854342) (lf 116559507521576) (lf 12953526453))) (node (node (lf 100615582834835) (lf 1026937276964864197) (lf 1085498367919587536) (lf 2064508)) (node (lf 125906229502117) (lf 6107586627) (lf 3219847) (lf 125906229502117)) (node (lf 132504104607917) (lf 123710025195679) (lf 3506533) (lf 132504104607917)) (node (lf 68723839311931) (lf 16175145191) (lf 125356405981236) (lf 68723839311931))) (node (node (lf 7969822190145161560200) (lf 128106595147973) (lf 8389566549) (lf 138553766936676)) (node (lf 1035927981531652258) (lf 53332287332377) (lf 3326223) (lf 1035927981531652258)) (node (lf 93091568025196665124454420) (lf 1013431976714764448) (lf 3539315) (lf 93091568025196665124454420)) (node (lf 1564735) (lf 62129722712165) (lf 131953610063926) (lf 1564735)))) (node (node (node (lf 1417373) (lf 106115691421873) (lf 69826572574823) (lf 126456722931776)) (node (lf 12819112095) (lf 14832738501) (lf 2089147) (lf 12819112095)) (node (lf 1053944579064422562) (lf 999920078253801626) (lf 3408183) (lf 1053944579064422562)) (node (lf 35737953558553) (lf 128108474179749) (lf 119856968712216) (lf 35737953558553))) (node (node (lf 29139004497941) (lf 46734412161093) (lf 8855513644349823500462) (lf 125358553464916)) (node (lf 2885984291) (lf 8781650092566125297862) (lf 8523849825) (lf 2885984291)) (node (lf 12819243183) (lf 139103322218701) (lf 3424597) (lf 12819243183)) (node (lf 12953526425) (lf 1908841) (lf 126455112319016) (lf 12953526425))) (node (node (lf 100066162565266) (lf 127007083520195) (lf 1085497268139327664) (lf 126458467762266)) (node (lf 1026919682631049378) (lf 102762974726248130400632852) (lf 3416479) (lf 1026919682631049378)) (node (lf 3691421747) (lf 1144037465621381278) (lf 3424615) (lf 3691421747)) (node (lf 68723570860061) (lf 16175145189) (lf 138550545711156) (lf 68723570860061))) (node (node (lf 50031738707987) (lf 128107668906181) (lf 7852433461) (lf 138553901154406)) (node (lf 89464347826477860678582280) (lf 14564368585) (lf 3178785) (lf 89464347826477860678582280)) (node (lf 103915996881045) (lf 6913040483) (lf 3219847) (lf 103915996881045)) (node (lf 34638576148511) (lf 68726792429645) (lf 109963645616186) (lf 34638576148511)))) (node (node (node (lf 148439304618014) (lf 106115557171377) (lf 69826438291503) (lf 139650862661696)) (node (lf 14966579351) (lf 5436465223) (lf 1144052859522465978) (lf 14966579351)) (node (lf 7315234853) (lf 51133398294605) (lf 3359035) (lf 7315234853)) (node (lf 31339638497305) (lf 127558718357668) (lf 128653061865496) (lf 31339638497305))) (node (node (lf 117108257235091) (lf 117111747289283) (lf 7584194609) (lf 138552693194836)) (node (lf 29139809902627) (lf 132505178595533) (lf 8523620417) (lf 29139809902627)) (node (lf 16040452263) (lf 8265136760400524181660) (lf 3359067) (lf 16040452263)) (node (lf 34638710399019) (lf 57731273269289) (lf 139649252048936) (lf 34638710399019))) (node (node (lf 84628054252200188107194376) (lf 126457260597442) (lf 974947) (lf 126458870415456)) (node (lf 56628003282983) (lf 119311307415701) (lf 3383707) (lf 56628003282983)) (node (lf 3691405347) (lf 123710025179345) (lf 3441003) (lf 3691405347)) (node (lf 139101174472885) (lf 16175145161) (lf 109963377180726) (lf 139101174472885))) (node (node (lf 10537361557) (lf 58829979623499) (lf 15638143161) (lf 139653681234026)) (node (lf 128104984289447) (lf 14564270233) (lf 3457321) (lf 128104984289447)) (node (lf 103366241058964) (lf 7181492323) (lf 3441021) (lf 103366241058964)) (node (lf 106115691372719) (lf 132507057873069) (lf 125356808634426) (lf 106115691372719))))) (node (node (node (node (lf 1597603) (lf 7084410014100092207262) (lf 139104396091565) (lf 139650460008506)) (node (lf 12684861589) (lf 1053955576194228418) (lf 15571026104) (lf 12684861589)) (node (lf 8560118009301034107016) (lf 51133398212635) (lf 3375413) (lf 8560118009301034107016)) (node (lf 104465954168982) (lf 59930162520101) (lf 92369177608216) (lf 104465954168982))) (node (node (lf 1812111379) (lf 869299194305052832) (lf 132507192058031) (lf 128656283091016)) (node (lf 10625756967207516225564) (lf 14966989007) (lf 16980353213) (lf 10625756967207516225564)) (node (lf 15906218149) (lf 68725718556749) (lf 3408201) (lf 15906218149)) (node (lf 12416639145) (lf 108203214755541699262988326) (lf 102265856147496) (lf 12416639145))) (node (node (lf 954848893111279762) (lf 1026932878649893058) (lf 132507057856721) (lf 1884262)) (node (lf 10773348923201055662114) (lf 6107603027) (lf 3162371) (lf 10773348923201055662114)) (node (lf 11216124835161333678124) (lf 69825364451359) (lf 3391845) (lf 11216124835161333678124)) (node (lf 11584825526706189451290) (lf 15638257893) (lf 116560312827956) (lf 11584825526706189451290))) (node (node (lf 119309428007061) (lf 99135754527527676485877768) (lf 679987) (lf 126459138850916)) (node (lf 819750800968704162) (lf 120960574849172) (lf 3162383) (lf 819750800968704162)) (node (lf 93091568025198314593337380) (lf 123709622460577) (lf 3391859) (lf 93091568025198314593337380)) (node (lf 7084401006900703232156) (lf 13355938164705535475786) (lf 125356540198966) (lf 7084401006900703232156)))) (node (node (node (lf 13423018121) (lf 9371806279240076607646) (lf 1957999) (lf 119859653066816)) (node (lf 86441664369572614550798358) (lf 14832738507) (lf 2072763) (lf 86441664369572614550798358)) (node (lf 10994736874783114616866) (lf 12765570287955625000986) (lf 3506485) (lf 10994736874783114616866)) (node (lf 31339772813353) (lf 107598678058756990325784612) (lf 105563317338136) (lf 31339772813353))) (node (node (lf 1220629) (lf 13624713411) (lf 140203773452463) (lf 1736788)) (node (lf 123708011454617) (lf 14966972615) (lf 17114718431) (lf 123708011454617)) (node (lf 4228243499) (lf 139103053766869) (lf 3244369) (lf 4228243499)) (node (lf 12416622761) (lf 130857454854310) (lf 1376296) (lf 12416622761))) (node (node (lf 100615985504407) (lf 56629748359235) (lf 1085498367919587504) (lf 2080894)) (node (lf 810742502202319010) (lf 6107586579) (lf 3227907) (lf 810742502202319010)) (node (lf 132504104607913) (lf 1144037465621479630) (lf 3539301) (lf 132504104607913)) (node (lf 33539064504365) (lf 132506789404873) (lf 126455917625396) (lf 33539064504365))) (node (node (lf 1269787) (lf 119311039013063) (lf 8389566517) (lf 139653278580836)) (node (lf 1384489) (lf 48933972287513) (lf 3408153) (lf 1384489)) (node (lf 103916265447589) (lf 1013431976714698912) (lf 3252619) (lf 103916265447589)) (node (lf 35738356244535) (lf 68727060930667) (lf 138550679928886) (lf 35738356244535)))) (node (node (node (lf 1679517) (lf 106115691421857) (lf 69826438324327) (lf 128655746220096)) (node (lf 14966595743) (lf 15906480325) (lf 1925339) (lf 14966595743)) (node (lf 3020251173) (lf 1810525) (lf 3424567) (lf 3020251173)) (node (lf 31339772715033) (lf 130307497435301) (lf 123155503644696) (lf 31339772715033))) (node (node (lf 46731190542357) (lf 55530505183301) (lf 9372026984762365821102) (lf 126458065109076)) (node (lf 11208532131) (lf 1712209) (lf 8523849793) (lf 11208532131)) (node (lf 16040468655) (lf 139103322218653) (lf 3473749) (lf 16040468655)) (node (lf 12416524441) (lf 57731273498697) (lf 128654135607336) (lf 12416524441))) (node (node (lf 1253401) (lf 127007486189767) (lf 974965) (lf 131956025983066)) (node (lf 1026919682631073957) (lf 102762974708232082422267924) (lf 3482023) (lf 1026919682631073957)) (node (lf 3959857203) (lf 1144036915530023070) (lf 3457383) (lf 3959857203)) (node (lf 106115557187765) (lf 132506789388457) (lf 139650057355316) (lf 106115557187765))) (node (node (lf 837756402579759250) (lf 8560262142083443769480) (lf 8523800679) (lf 139653412798566)) (node (lf 89464347826477860678565896) (lf 14564368537) (lf 3178789) (lf 89464347826477860678565896)) (node (lf 103366442524836) (lf 7181475939) (lf 3375485) (lf 103366442524836)) (node (lf 69823216705591) (lf 68726792429613) (lf 1523770) (lf 69823216705591)))) (node (node (node (lf 1433759) (lf 106115557105825) (lf 132507192090855) (lf 1638472)) (node (lf 14966841503) (lf 5302214727) (lf 2072701) (lf 14966841503)) (node (lf 11879686309) (lf 68725718605909) (lf 3391803) (lf 11879686309)) (node (lf 35737953443865) (lf 129757741613220) (lf 138548666662936) (lf 35737953443865))) (node (node (lf 117110136283283) (lf 117111747322053) (lf 132507192107241) (lf 139652204838996)) (node (lf 55528088969251) (lf 132506252353741) (lf 8389533793) (lf 55528088969251)) (node (lf 16040583343) (lf 1826911) (lf 3440987) (lf 16040583343)) (node (lf 33539064487963) (lf 62129454227529) (lf 100067638165556) (lf 33539064487963))) (node (node (lf 119307280507029) (lf 126457663250626) (lf 974931) (lf 128657893703776)) (node (lf 56628540153895) (lf 121510330671253) (lf 3178765) (lf 56628540153895)) (node (lf 3691405331) (lf 123710025179297) (lf 3457387) (lf 3691405331)) (node (lf 139101174472877) (lf 16175145129) (lf 116560447045686) (lf 139101174472877))) (node (node (lf 12684861595) (lf 58829979639883) (lf 1900760) (lf 138554572243056)) (node (lf 101716705222821) (lf 1008925627771322520) (lf 3522857) (lf 101716705222821)) (node (lf 1499191) (lf 6913024067) (lf 3359103) (lf 1499191)) (node (lf 106115691372703) (lf 139104127639781) (lf 126456320278586) (lf 106115691372703))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xee41c747a787aa1aca3d2c1a5090505b617b8592817b02f426f403b807605b23d1c55709a11e861bb85d08f3f197420b865e8f3b18740f785f08263138c2a2838a825b04b409880f08f37104c324479986ee19220e7c1cf01821cb23cbc2fd0ed91e561ea84808f27055c0e8803b02d11e4600582688f1f0f141cd438d818a0e3220fc41f07591aee35b816a859700e435d870485930b2416584c68e0b0bb4382478d8072161a3c5c2cf099d1e262a38509071e1c740b5438387061e1e166856489d3037406d84e88f0b0e741cc8127019d1e0e37982c28f03037c385477f81ce001c05b869e8efb0f541cd477b836a121a3bcc2b104b51dde1e383ac8eeb10041cc477385ee1dc60d484828edf01d426f476785ee1d9a3b6c3d108fd1dae0ab85648ed3122432646fb8a7a1a6437d83e88ecf06d424140018002149229fc5350a7d15be0e5856e8687193c32183430c811d960ad81808ec70a9c15782768ec3010c0ed81788ebf17ac1f885e68ebb025c059475b81c60eca385c37d08ee1c2a0f8c1f103ee176a3aac7550eb319f41f8866e8eaf10441f347558cfa0d4c33747538db21d461f8838886a70ddc1c4434f86a600841a74195813a01420c9c1930b4a06542c34193833e064c2c5474f8bce1bfc2df47318636190a01fc003007d1cbe00b80768dff03142fc403f807e16060bd8179024a03422bdc3d1090915be0ab8199018a059a2b6c3d9090915ae06186a48ad311c4398456787721cba290c4710dfd00062908000899f15bc26745658af6159a28fc57b0a3d138e2c084e28a7b160429e44698ada11a2279c56b08d1138e2b2846889a315a4234408f89e6023a009c4e3002500062688000899f133c000473186ee1a8238bc3c30e2d1cbe23987308a9711c42a543a386ea0e8a37fc3b70dfd1aa61ed86c88d2f0ee434b45f988de1aa22b8c28d0e5d158e39e85f88abf02b411542a9889e0aa422a455b8ac6157a285c5710a1515062bd855a89cf01ec11243fd87f60ff400d401d89ce0072272c0130a821392282c36708a90a4e227829308a5132e2658000899b004c26685048e9b024403d80b28e970f6c24047498452088c04180b28e8f0b04229474582b607dc0e2420b8bc211e432742098416007c104474386760ce400d4741866a0cdc00d41e7802e00640f3473f82f605dc0438046809f07fc02781868e7b124c24d86068bf3196424a85f88e770a4c16146ff86ea1bfa39cc1930e6f056c0f781808dfb0f7c38842eb858e0bac37e45678ace11a239ac2eb058e1c4a399c15702aa1762350c2390d420e2434885688e63031439886968db30dd41bb86708ae71b6407944e78ae6139a398c6b702cd1cbe117828687470e8c27683888e5b055c0b3454b85a6152c1c7472b8d2a06022a4c57d094514d62b885348a4715c42a4451b8a46146a394c3c7075d1c9e1f68377071513ae275801c8e4b103c2284723834a08a2390c04100d91c7e208837d07451c76017823105c91a5e23980c50d49144e34b85128e37037c1d2471982aa135606f8469074a13542b345178ae2145a2aac5710aa91c5e23880c502ce1adc353471583ee12b2389c23905a51c460d784808e1f03941d9470d834605da385c41707491c2611b83888aeb0f3424044cb8aea132a383c03502d11c1601c82d48e0708e41c444c98d7a0e22263c4c9098d1c0601c81688dff08e437ec3890a960b4a37dc109021a0c3c186807100ea0a0413e84de88c3117422b80c508c21be635b838a88c3118422b8039018a06740b546f7845e0a3412546f582d605b40c681c904551afe0f086be8de70a4c14883988de3109c07183ae8ddf0a5412246ed8c3e0be432146eb852a092a374c42708a51b9e0ce800b00b91b960aa81570bb212542f845778ab218941e185b48ab30edc1dc85aa89bb128c2bb84dd0ab215941f3830908d11b8e0ee81788dc3108c1d646df879e0eba294c5630a511b76092801a8db706c4240457f8a8a105426e857f09591a5e2c0854489ff1a5c07944ed8aa21512269c01d09a613b226dc4db09fd1b0e35e86a6848309041cc4543880a150a22cc2010d850e461ba83a2871b0e3422c83908db3151c27d46d78562114a36ac13b00491b4e1e6847e8da3068c24146cf835a120a284c57b0a11151e2bd85468a87101c00d44f18a8613c227ec3dd08fd135e26b84fc8d9b11a428385810ac9102e205801a8d970f4c364c1b3090115e62bd85788d8f12b435a85068d8b1a1c28344d589aa154a361c1a1030d1b0620783ae8a23136c28846bf83be006a29cc2d709b3136429c46bd85ae152e2a585630a6d1aee0b586b98a72150c28745338af614ca35bc6910a191ad62c0857e8d670694240451d89ba1472358c3c708fd14ae26c852a8d5f0bd423f46ad835a1202355c1a303111aa60ab81d302cd15462c085508d4f11c411c838e8d4b0dd41c546a385f6120a0ecc1d900351a86163846888070e741cd82970806006a34fc39d07360a5c122469d86ee0fb41f4469b86ee0fc41f346998b02156234bc5510b0213e234ac5190aaf158c2ab44e989d20002349c02f02d51a4626b854a8d1f03142d9468d81be0602345c50702d1138600984cd899a1382344c4110749131e263800089bf000400984c70ae6137a343c5810a2513a600e84cb0aea13a2342c4e90039) (ReplayFast.packedGroup 6 0x16ec2ea86750b3e0314239819d0573002c15c479f908a180c327868f896a1e7c34786448f5b0cc43aa884f096a196a301c5cb096a175a1c6c6790c0619ac33f85b90bda0fc4141c1d30719044e0038855072a044c14187ac90af0df41d246398c720df431b45738ae616ca089c8550936008c0108493041e044c1ea8857069212341ea88598cc2193242bc021000e000c24b8315086201dc00b824504da09cc15a4113872a008c00384970792039412280b90032044a42ac49b00460084003824904ea124c429c20f0f4a08323cfc79f0db2148c322846b071d1e7e2c284ad096a1e7a428c5230c8a213e36c8331109b0e3c1f285d1018a16da422c8450c9d212e10c8450909319a420b8666908f0e24322484588ee191a36cc6d90cd20df43334661908a1a0425a8660908b12cc25f86648c331a0425b8618908711ac236863485db190c31782ed0b2521062f0847b0c8d20fe1388291048920f633a831f0ca91b861e686e083d7005c00c81ea907703140cc80f290730fa42a08552906f037420d83a4906b0a4414a83728e3f0df438f483383fa08a2264c471099120c6169876f858e1902389c16309c51ae6038876e88af117c22b8712846700e42f986b90c3501d6119807488c30fb4230429d83fe07f4012412388a61134091815084d3108c258426584ca0a74134482f823e054a152c2a504b5076e008806a83b3076c0ec409786e6025c1b444fd85ea13f235bc4330d6e1bfa416c3d109011b362b7847306ea1b323bcc3af0ef20ec2198c46b08de173212bc4230dbe0eb412b86d4865b0cc4196801a9057020c3e9470386ee1c0a414c12501a91c3e15782b30e1d15ce2f280df0cb90ae62b987a884cf094415c8266904f04f4073458180061aac0d180290b010e9e06f83bd074d1af60d986bc904b105c2e84823829a08aa410c44f089a053415f87410d7e12a2215c42b0842175c25985d287fb0d8405683fd08a11d8e2b2858309591d1e17c84b70966170c2e983dd0fb21d1c0da81b3029600343b180248ea30ddc3a844a18a8e14cc1c484a105a51f461ee82c105f21f641b481b5036600343e88277045a1baa3ddc5c102b616fa3d1c5fd018a169a3a7c74f0b491c7e3d1871e8ea704f401244d58776135235cc2c70d710f961f28752886711cc3dd44318862008c2194075858e01d23c4c4730f11135623d84d4871b11cc1c646b982ae1ae2165c47505951f5e0ab87d68f9711cc3e5475388d61d4a401c37710051f9e0cc87e682b311cc0ac470588ea1c12280c4750a010efe1bb83be818311b4060479388ea1e4a2b7c4730add15b60d4856c903f07dc3b247278006032439f43d787ae1c9a40ec00b033e03da40dc6db05fd206605b83b090171cfc40580030ffd205e1ea86ac902b00e40c881688d830364360438d831e03141c686b70e59204e0aa81828dbf108c36f48118ece1b3c022480f86ea0e92193c0b701a108d62368327046a0b4a406c3c70901202e0bd80290e7d1c0e1f8838a877f11c41df87029013063c2b3427980da01ac014805484bf09dc12f82788df30f0c06286f90add201e1ef8805834e1202401c3ed07cd20062ec86070f0218023ffc1890fc2061a3fec0890dde0014023429782f605dc1cd839d010e0a5c094801a8ff706bc0d8800c886f04fc1078021086d1c0e1f687028f170b343c5407b862a126c048807b00ed1c2623583f50e111fe60a682228fef0b041b947f5813601423f9c08700891ece32385f708f61eca3f8c1dd043602040bc46a5835a088a2b5c081044d021604280b289d305e40be81af01a1046e1ba80c309d204b408d44e98d4a15ac3f8411b89d21a14078811b09c104b606e812d0749030e06187f1817e137a3f7c3dd0fd11fb617c876c881700e420547eb85f21f6235ec3df090d102e23983c304721af420547e985f211fa3f1c00b0fc51f9e0e581570acd1a9e09982288817031420584650d4d1f9604982288fc7093c13247e1827603a21b5c0ab06d50a7614e82ba8fbf08cc26f40c1858e0c7c16a40bd818202f23eec09300a91f6e1e984848fb30f74243440b818a0f0c20547d7858e1f5a18ec3c106391f5e01c86b889ab10441be84d48a530eb415bc3b1084e039a0a1c37501be11ec3b285150a32151c26b85290aae0e2407a8269074a0fac0a182b70e49102e11c84750d4e05ac231840a8fab0f8424247d3808205e2206c017002a10323e8c3dd04f11f3e0f181e500351f3628d846884bf08b412f472781960e6a18ec47306ee0c7439347cb8a46142c1c5846502cd025e04b80b08d4311c4350437b863a0e220acc37b02b215923e4c1a303091ae623a81d3063e05a435c82d48d130df434447c7817617e23e2c2f30f491f0e0b586b70f511f060a684508f7f1364279470183361c023dec26d045a091a34ec32905c506f62a281bd0d321a723ddc3c10e4d1ee624586488e4f0314393440b8d720b5a204c2f309050c7634884d08623102420541d186fa159203ac311061a01d4038831d09bd00ee0ab81d100751ede1f683888f6b03d40798119028d1ece06f87648f630e0406d83a48f5f08bc14682468adb0bf42b647ad87360e7c1ec82448a03067438044e589ca14022bdc2fd0af51c1e03e802b008907ee0ab81d10e0d07e60fd81f90d091eae18d864089eb007427a47a986ea)) (q (ReplayFast.packedGroup 6 0xa441b48373067e125c4228483031a018c04b81ad0f8a0884198864f08a2103c32688510b0a12b419685450a9e1544288836103ee1d3a022c57105e60fcc249804507c604e4056c1b3090501162b882f30d3a0fcc1468493005a08c41da827307c208fc37c88530f8a04bc422861d06e60cfc1a480ad015e009400d80450292000c0758283022210c43a341118dd604440a0840f08561bd433a866d0b7617bc3088375018a063c25687890b050a0e33786070d061a042de85d7050617c237cc57105e61b3c429457187e609241ee849310c10fce24683f285470c541b482a30ae10fce24986f885070fcc141470f8c96176625f86428bab05f40bb81b1008d139e06f873886d7112c11441c78f3a181a048c34d062a02441b7412f869a0daa087c1c7038a04bc087407f80fe139a2b5c5f70bc218340f78312810f021c2b5442b885617520f9c5f303e61762375c7330f75184630281f70bdd0cb619681f70c2100fe036803f0fba01a230ec27504e60da2308c6110bf90cb619685e68c231d44300432d8bd61d7c1a9428d86521baa109c00301a100b624d802c841f0f541ee8246841b1e64322402d8926123401688608257202c08ac2fb0ee1034e317846d0c99027e010820e805b0f5424b8493005a027c1978329051a04ac0168295013e0b64249832f065a0ca4123800710b204541ef83cd0fc208340a684830d9e084c069420d8db20834104809b0d5615fe10d83b38476198c25e861a847712dc25a8610843719bc30e8682825700b414a87bd013e0b64249832f065a0ca4011813f027604d4095821b04760ecc2bf87c110b115fe10484510e7a0f8a10dc02d013e0ca414a8493065e0a34123420f8046083a089c46b0c89027e246802d052a093411884930226027c10d802506920a361ee885884370cfc42181ed076a0f741f083d1051a1b6410d86f50cfe1e7c2bf867486f7056c1bd421b841611dc0fe885a822700b414a8677049a09d424983dd0c9a044c33083710436120a016c497091a124c01686f987aa218237ac4b30c951706325859f8966193221bc4370c7a11d42ea443788de11b42e343618bfe20042d343138bc21ecc2d7426d83b205f2103c15703960712081c023040d00b624d802c8133105c256402d891a026408184930df200b4387820f086e008c09d831306c209b417983b3090606cc431827307c50d86081870f0eb6083a198c33110d902e63d185c0805300a43ff402d8df2124c04c810303da08c41da802d0172083c011813f027604d418984510e5e0cfc1b0820b0b3e0f7c171802f0d9e120c327818d0c9a21441988585095a2124427854f0a221a3c39986f502d2074c3d1468f904a173a05cc02d0df21f1404c402d8926040c016820f00460d54189402d8df2124c04c8103017207b411883b5005a0cfc3d282dd06aa0acc153884b07be0f3417b8451042a05e432685a1908a1eb4301854f0a221a3c33786070b4216f40ce86fe90db19b423985d4805b040c1ee83df079a1ebc3f087a5005a0c5237cc4930df204e2136c26d0ded1cf60d384828df3040c249820d06260cfc09a813f004608240f68231076a0d5439783dd07be0f3442286d10c9a1be430984b70cdd1be636c884f0a8a1ad430e84b7095a185c20b86148c3b0cc439e861d0bae18b43ac86f90b791cbe1ae84508b3f0f3c39741038042040a189c4930132008c00f8571062a167c171831305e62162397c3b30def08b412d402d85ee11f40c4802d00a10c4e04c801f0b3e0b8c09a813f00460bcc228812b84e60a4416140d381a604aa125c0df0d11026624d848d0e5e19dc12586f7092621b404c83130daa009415a83dd07a210c2436c72f09261bdc18a809f004a0d24435c64f10d31934433c4b50c851d1e32684b3071a1d1a2cfc02b0b3d219632584c10c191cbe249848d0e5e2182431c21b06e52186326885f8c962156259864e90a7124c09c47b781761c323cfc66d0cf61edc33f475b80460d52397c13f026a19dc22846d584920934002872e8cef09cc148824c872b005c00c81e8849709b411682488173126c05c413982261a0c33f84bb0c35044e30c885281af11e42f8847b0ced02e60898103004a04e436a80d7072a02e2081c09f01320c5424b857081af125c24981390276092c001810304ea02e41f082e3090605cc06b8015102201140d48208851b19bc341885508d607f4105828c82071d6c0898571092604d409f801f0496001c0018247002e0a4403b83150f3e11441f1810309060bcc1aa485d88e60e3a3adc13f10ba09b43ad485d822604fc003825b0eb51c0e23587028497126c12546198966186242dc6730eab12ec30a428d8b7a1a0c33b867d0d0217c43aa80df0a8a1544344424b82260a341ec8113051a09d4003824b0dee1e7c00c849307c2035c36786d10411215634188538c3a1304340447988ee11e42f44843908619b4238863c851b001c1248245072a0a343cfc79f013e026418a479f804a1b5409c80b88227126c249811304ea008401188528b3f01f403b41138936124c089859f091a0084011820f041a0f54387c7c510b1167e010849b0046124c107820d0226001c0018247002e0a341488077062a125c246833f06920acc387885903da08c41da884b07be11443b38483042a014416e818902f203643cf862b0cda) (q (ReplayFast.packedGroup 6 0x2c2125c3bb0495046e1dc811a82870edc0a1443188d6128203fc84100fd026e04d82ba87830f04230442b877a1f8a20ec4750e01105e23d871a81630ee4058424b88f6092a083c2ef020d0f3e1be8836874f11ec1d34257879e095a01dc4750075102e23d84e68343068437143fd895618621fdc2af04b50fce16f87fc81c3106c070885687cb11d43b543b38972192a1c6c45505520b0a0f8c1f10c9d0dce30682858c9e12f4321407d891a01f204fc633096a18fa03ec09f050a1ab4142809f0d6610dc142807d03d6193404f82bb0dd6124c31785f70bc21724327859303ee074c01c819102d2141c34386a906250cb6323864b0b5e0eec196436d85f60e3214bc15b0bc1032e06581af052d0d9e17d81b1090d01f603e864c85770bec3bd407d80fa192c2498854829f068c240407d86da01f40c6862f029e06943e881ad0366191437586470bee0a561ba861f0b920dcc2d7414f8c1a124c09c4107833a102a082c2bb0dd903b624382fb05f2003c1ac80ed0c8e0a5432240d5829e041408380b71052035411581270a090a562ac864f0c5e164c17486ed0bc20a542d740ed829e041408380b701da04f409d845306ce08a21b6c49306d90e8e1ba864486e3130c306436d82820db403e818d0366069406b83710cc6196c2fd86650b9616cc2f285730dfe07dc362876480fb027c240402b805601f4023438d836e12121c4c37504720cba1bdc5770c890dce0e9871686e3193425a864e86db1ab404fc48d013d0dae2e683ed0ba100b601685c886d312e4321433185fa1dc2197c7bf05a50cb6420807f0d2a0c4a195c18f033a162a194c2390c59048608f812102f90b7617c86d0859308e41bd409f80c6170424b809e807f01040d882f7007d0b1630f82bb86ea0aea04dc3dd07be00440da80af05f601ac1b8827901360daa15dc5af0c5e164c2e4815703a60a8e0ce8716852b08e414a429b847205e40bb802f01761b0a004c0b70011027e32684930c9e027c4334295801607dc0cb81428517219c327409f813e0a1624982b88507183409cc4b70c9d027e323828506b2124c1ea83b5013e0a0c0d287a5030a1bb432280d9108a1934324862f012e08e409c880e85070f54142849307be0f741da824f81ae187c32686490c5e191404b823900fe04e627683e4813f0f54142884306b2124c36c83df07ba10ec1da809f0f4a0ba417d86ed0c8a21142fb85af0c9a192431780970506164c11c83f105360f941d1821b0a8a1534127855d0aa214ac34d87b10f2204e4145852d0575027e142849307be0f541ee83b5013e0a0a142c32905e61d9c17186cf05c21c1c15142839086211436c86470c3e1934324862f0c8a025c1f88239071215142a8829d00fd025e04b864e84eb189c20b862c84e7212433741038c8e104432540218042040a126c021003e10d2117c37d0ead089e0ad81d3101106060ad81c48003000412940838102020c0bc41498c7612cc31e413985921c4c2634111829610841fe40eb8a2a060206ec40703be12a2048c5f702ae172200bc2bf07f6005c04840b181ba1074407409187f60a14195829880f717fc20b860080ef074c0ab81c2808b155c3444017802e0a5402283cd00ee0cbc19480ea808b1234249807b002e0a541f9824d07c2011413a8231076a126c24b81390f4a1b3c088407f8b5e191c32485e101be215a03dc493002e0ca41978859002e0ca419782d904620ed41ea83df092e05043d286cf0c9e05243264077878e0f44126404587aa0f74126402d88ea18ba00bc02d008a0014117848d002e0244075849309360c5403d836f04e60a44162802100ee04e403f847d06d90246117849309360c541ea83dd01621b5433b864f012221a2058c22f0926001c18a800500f608f4113814107be0f543b380b10e0e0b8c23e807f044a08a4090801a844f0bcc1b640178926005c430421b8db2148c4234017891a005c0f5c49310d502c60ec81ad0ff203440bb40638926193a00bc48d008a0d3424b802d09260f341ef83dd07aa001c00283b50936018c126801901a2005c23e82fb06be1cfc0f5864f044e0a9a00bc24d002e1b64118883509060a0c05882a70362086a141c6cf0f4a193c141864c80c7124c00282f305c6018c1b9844b05ba0ae2031c00505c6120c040881100c602c216ec08710210ae632782a7847e1932146c6230c6a0bbc2cc428390861b64322884d0a8a154432485af0c8e1e042f0423f896e1832113c349044e052c01242218b8e03142d6420f854e0acc2284149829213b43d64149896a197c2b9870b0cb904be1f88648812f105c324404589360112033c17d00ce05da022c48d0926011404b83cd10b1025e022857107e6124c0168231076a025c1ee83df041e1ebc00b8295029207ac11f82f708fa08840978224847f0b8c24b82210f4a20443b3802b0c9e0c5419f864d0bee12d42d081f70bc9088624b86d90afd05261ee820f00320f7c11883b5028206b424182dd05ee05ec05d83270f92193c32684b50cb6188432e85b30b2e17942b9846b032e0ae20a0c3b30c9d04be3ae874d062903ae2498858812f124c42c80458ae20fcc2498231076a01141e683d3092e025c07587c502230a0c2cf838d0ba503ae1e68138812f0bcc3678138808b15c4179869d07e60a342498231076a01141ef820f002e) (ReplayFast.packedGroup 6 0x1962034c2f70362010403442e18a42191211ac083016500ce23682c705de03041698235006e00cc3ef410186fe1e1a07cc10101f10b26238838885870bec36942b989560dca13bc5930b5e187c31781070c89096614b85f684ab10041eb40e7816e039a123c1ab03ba0892104c0c508e60ccc09182e1005e08c43e141f3888613120f8c62307da189a0f5c3cb0761071e18c82c7059506063a084a882e7055c3664171818a1e22091c33305c504862298121024504ce2b98133084e12f20b7c03705a905063bb8827076104ee13f841907cd049e17c806a82430b0c00c81508193126c2fb40a98c861eac326406f8952101c2a1840500860b9c2748007048d014e32284710c5d00ae06483cd0d5a0d9c0a7871108fe120417482f905e600ac002800700a602a4105806f091e1234245826f02e218bc1f58407094a13a4017825501a319142d785e10c3e083423883c3059101be1e6814f0e2200ac00380a900de193a054c3cd08460ebc073813b0ae609dc25840a18c9e124c137406f879a1ab4153405380560f343888007090211fc06486ad02de05cc0688121024e113c22a842306c612a415c402b879a11fc17c87110d5a014c0158819079a053c38886ad08fe0be4294805384b60a94011825880570f34388814f0a520f3420f8481031a11fc1798711029e0d9c356800300a60eb41d88423084a1d4c06c80a902e205041a6849b041200ac0be81c9072a07ac050806f030206ee0e381f103e5060610581810bb617c425b85ee8303020428a851f030206ec30340a1869a0c541b280a0837717cc25b860481031d942fb402b8056011c04080a0828303241e6847f05e61ab41b387110902000c0b882f905d2050415387590d05050624e81bb02810ade06082d70c5608e4336426f8ede18ba0f4c239099105c60b8817d03c61f3c15f834a82e305c4094c047011212a2054c423081e0f34240818d08fe0bcc17c82e90e22053c06486ad07d61104094848f091a150c20287cf066e02a40be836f005e0cfc327862f04161dbc12a81f1095a161428b857b0bce17ac2d281e90bb909562fe85f50b4e18040f4c37704720f0c264412987d6000c20685d5025207a40dd849b02830a9c421862d0d060ca431f85bd0cfa158c33783c306a60c7c2a684d9106103261e68255000e032423f814105f20bcc34f4141879a1ab413783c508460954064878f08020502137c3cd04aa03241ce807d0de2001c356847f04d60a9412d8259884a048a12ac26f079a1ab40a7871108fe0adc116825504b20e6420083ab05e61e0c2b98123084605021d5c26f079a1c440a782b7045a0e6420086ad07560ebc21182b8875709bc1e68711029e0adc12a86db08fe0bfc116839908021ab407383ab027615cc13b84b1057115fe30d831f0c1515ee0f8876484df0f3403e814f08fe0adc2bd82f505f209ac3ba826e8af70a9412d857301ce0522137c3cd00fa053c15b847f0db61ab417f826f0ae6039c36f81408ae704cc37442b7856e0f1201ec2f7007915c6179847e8abb04dc1c684a90902047c07f821d02a101660aa85450a9e1a1c26d8511102603cc02c816a8ab30f4c240428788e20a6a0f5c1eb050d0d5604e835186a2124c1aa40f981f20ec21e4c3c9073114b60d6876080db010c0d882f7105601b209bc5550732008c09b852d089915561cc82a908aa14b61388782865318fc194866e81d707440754087810e190a282c3d30e210f161e283ac84eb0f1c13a42e58332161a01ec03d05c913b61f0847e89cf0f6435744cf840206940c3442d84b609d21b6c69f0f0a033c00c824486bb06c42bd42b3885a09641d641d983b21202158c2af05660eb2099c13702660eba13bc35d08fd003615d82f904ee01ac00642ad8826192a155c36b0b2d0a562e681550bcd09d61d88753075907ae15682ab075905261d782b10761005e249801681ab06c4351404d84ea1892024c2f900d60aec026401783d6052424d8049052a172440b80170bed003e1ef80d506da003a262c36308fd1086003878484f306d405782788807020411543bb8c960ede25d860c86d705541dd41fd829607f43a4435f8c0a186c2dd840b0bdd0d2e22a844d026e05421a4c1a70e950b161b585d2853b179c2f583ed0bd90a4e1ef86c884bf1efc382424f88fe07660da82fe82bf057c26740cb802a0334201407d87b6032a00bc07d0696005c0a4c48d10c104460a4863e802f191c03e834d0692005c076c1ad0f4a0a740c2835f0d4e009200bc07d0692097c2468843069606b41a68645004a187c1db8017049e0f7c076401782961084088822b03b2005c149427985f609e212fc3dd05f20b0424387fb04bd0a56246807d06960ae2082c57d0aaa01fa043c4c50c9501ae0d987d48093191c2fb848d00fa07ac326834d06920d2c19f885f02ca0ae4317804900d60f541ef83dd0c8a0594162406b83a6055c422806b010e193c2c986450f4e125c2f0809703ee1b1c1dd4087801e055c1ac8165070a03540828487031a0a52035c2f905821af4026c00d04bd012615d80af036a0bec23e83df002209e4036806b009a0094024814b03fa021a06ac1b301aa1af2229c453097b1cec22744a18c9e12161d9864288fb06d417e87d883d712340f54461896a193221bc3e1100910d61b88642877711d440a40b188ee)))) (q (q (ReplayFast.packedGroup 6 0x78c193858100a50176014860d01aa0a12014c48f029a0f34422816700271234009826e803319541638636802b006400a833d01b9006e0d080e702521cfa009c14d07ba00140c580130f4a006c0d081dd00dd006e00984890316122c0d2877308be05341ee83cd07be0ed400286450c3e16bc32385930c9217240058097033a031400d81ff030a036427f88568037004c0c581a50f8a1dcc0a683cd07be017401486bf010a037417384a90036112420140858e8602140a84029880a0ce425482e70fe6000c014405d8316004c3e28773034a06e4012848d09121e941a783430c9e122c247846708be118c22d814d07ba0f341ef83b5000a08c416c87af00ba12a40e481e10d7e02cc144823d0522097415a840f088a08a40f684ad0b0a160c291821b0a3e19141c780b9023a07140e180b50c820b3435c405d888e101421f87bd0569004e0c58013006b077c368401383161dcc2478463091a05341ee83cd07be0ed400281f305d20bcc30686450c82187c2d786470bee164c2e486430332002c062856f014a1434287869109ae13c442e883b103a017411b80db028a00d400941f383161dcc247814d07ba0f341ef83b5000a120c0c6846708c61834322861f0b5e191c2fb85930b920824062856f0c861e2428682f1014a13bc34886e70e3a21720c5c18b091e118c0a683cd03d70f7c1da860d0bc216bc32385f7081614642ab84170912122c04b418b829a0f74002818b0b92071e0d686cf03ba05e4037c2db00dd062e3b384890916193c2f0814d07ba0f341ef83b502e6187c2d786470c92164c062818f0016037c27f8780819705341e68489091e032c0c583df038d032e065864e838f16bc0c78312831705cc239814d0a2a0f3424480d702aa001424586d90ac905ce002864482d711cc28c855709ae14542a3837501be0e9c062883b04c61ea20b3c3df000a19142fb85c90c1a16bc0b98646820f16fc2d285df0b16041c2ee414d891211fc0b382f30316122423f816705e612040e380050b921914002848b041a11cc23f816705ee123424482f3090207ac0d28125091e0bd40c685e10bee082c375834303ee164c30f85af0786002c062814d0a2a07cc189414d8a8e14241c7838b02d608c41f5802f05ce1d0c19c814d071907ce27d858301e61b0425641eb88fe059c0efc2f3057204920b3c47f090212240b382fb036a0dca009c78b0025059e0ef848d04de00b4240818d0916123c244800502ce1b2440386eb0416172430685930c5e17dc10680390396138c345416783be12341378167000a079e13b85c883bf1234137816708fe0bfc0168481031a122c2478489000a068c01586fd0bc206b410586d9001317dc0ad800882cf120424487ef02ce071e0d6837282cf1fbc240848f091a122400281670fde062e364837282cf063432285f70b92055c2d7862f018a190432181c70b2504fe268855700fd04de2858473018a1cb43e585a7078617d208fc64508e6172207fc7a10b9903962e485af0fce1832067c6d9005a1d8c322832f04720132065c1f70bed02660fb8098801311a428d856a800b0f5423f80e505d200141ea84010736047c05d8399046212342458489091e032c240818d01fe033c09b8007034a06d410e86eb09520c5c16c802d0dde0024105826f027e18bc19781670ba20df42e741678596190a09fc02d0b2216742cd837d065d039600283d508020e6c08f839905e61d0425480cb090203fc10e80cf0696001c41f400588020f542458455089e103c072801f084e10a409f813d091a0e641cd86f3046202ec24780cb090211fc0c682e90aaa0bcc17d8363108a00b4137883f095200140e486bf00a2062c0dd86eb0b92059c283850f0d6a147427184d90c9e18e416982d7095a00e42c785950b1a0c0c10340e588020f54154844f08aa122c1cc8489019611fc21c82710aaa0bcc1b180e4826f155409b839a83b7123c2fb41d98b8a0efc2e341b9803e07f20d5c093046906060a8874082a702bc3fb81da82a3077c411414b8952085410740d3829620ca029c7c90fea1aaa016c053005a18bc23680d30c9904a60ba812881f3190c18c864080cf077435683db090605e40338065019a054c12340d3824a03e41b480d2824b122432740f98912193c069843b01f20f1c35683ba81f3034c24586490826123c2fb807d087603e42f081f7065a06341dd80fb890207740c040f981a6053c1db83d9035a07740bb8393024a12a2069c64b01a6014a073c1dd0a861124201817881a7034c065802c80130f543c783c90da61fb4138826b0aaa11341d880f9023e002406740e581ce0f54240847f08020e641cd848f0952079c2ae824501ca08b407d81ea81cf039c0ec4137826e047c0a8412583ba0cd43a080cd04da0e7c0bb81ab07e5032e12a8401102e0f5423f80cb024a155409b8150830305dc1c980cd030104963a0834b09520afc3e740e7879a10041cd86b30d5a0a4c41087ed084e039c0a440e5879a10041cd839905861fb4015857503720524072836d019e08b4092811f078a12a40f9845486a71124115434d87aa053a0a0c22d02810a961fc877c82a708ac09a815284b7096c15286d6829305241d887790dee1082004c007000600241d4839a83b30f1c0ec86b0866f063c0aa86970a261a32194c15b0f9a1d9218ac651096a) (q (ReplayFast.packedGroup 6 0x1d40a784890c9a0c7c09383d5008101d62e480910072072c20e85070a1e147429e84d9040e070c16a82d706060c1c084810d00e903a61958589032e16fa071c14901d2008c00f80e3085a09d4116878481d31dfc0a44033863e00ca060c49109560bcc050802d05f20bec17484930c3e190431785930c9204bc323837d0ed20c7c09380c10c960f54240818d092a17dc3eb85c900fa205c0a785af0c1a21042f0802981be00a2060c4ab05e6028424882f90c3e18bc3b4812f0c8e124c320831f024e192417d8593005a0ba420880c10b9201f407685af092a04943e481a30e4e03a2060c64907de124c320831f0072030429a857d094604d60e98131892a17da097c4910ed204a624a85f70c920bcc31784930c820be430f802d05d20c7c09480e10c8a08e441885370a6a1a442be83bf0946192c0e9802b0b9104a624a85f705f6164c179862f09261904174880d031a1f5c2e4802b035a2192076c4910c920bcc31784930c820be430f84ab014200b4076864b000a00ac24a86fd0c9a191c2d7831f06fa0ef409383d5029e210412c813e824f0ba407082e081db124432482f30c5e124c32082f90c3e12ac05080ed092a10bc2fb84b109120cfc32683ef063e130430681ad101a191410683bf0df61512076c6470ed2125417c861f05e618bc25580a1092219241f782e90926190418f85210c8a01f42d7802d003e008c260860d024a1f24076813d0961049612c84d50bc1047617c84ec8227044c2f087c50d660a4c08e8003879a06940dc8201099e061405280e90962000c22287e4823b178408ac7c50515044e3b985e08187030c07940cf8ee6033c1ef801081f3049c00740f783aa0712075c1a30ae9039e10087c881c304bc32240dd85e61b4a06dc2f50ed9034e04c8465082d033e17b877a80df11cc0374059832e0162065c47b01d502c623a825e815f03bc09b406188e20182055c3c302d5027623d833681370df409d409988f61a32044c4710e69014623d80e08007000c02840858afe183a041c56d0c3d01b61fc83ff09222182034c60f058e182a02ac60d0c9a0106260864a807f20f431b403d8456089409a882e802301040d8801100da00f401f82430fa61b740bd403d80d206c417b8721012600f402a407b82aa0dd40c783b902e101be0aa80c50261018618c823907860baa02fc1130c99017617b81b70fb5013e17c86d2809b06dc2ac404787aa11fa01ac01b0b1e0b942c4401b803606740cd85a88037170c0cf85a2802b182c2c7860905de004e305858f0b8608cc30740098ba607642e64005829a0f343238009008e12240a6848f000a1d9c00a821100260f7430f85c90bee19141ef83b5087611cc2d785930c9e03140ce800b02ae0dd423b876b09c613ec2a985450a0e03dc058885d039e07ec0a38237099900560278009034a1e94246814d07be00140d0804d03ba039c254870d010a005419386ab0b02017c00d4009891e0024317814d079a00d42448844806b00d4009814d079a059a029c47302ae13ca01ac035009f014c023848f009a05341e6800509161b640f5404d829a0f7400281c6808f18bc004c013029a0f741ef8005009a002416881e68013013c0238009029a0f741ef8011015e06d413c82fb0136060404e8152809f05341ef80470912123c1da848b079a001436c82d1005a035c009804d0dd615942a983610b0612341a1864f0bc2032c32480990b9d0136244814d079a011c06b800905a200b400983df076a001424781ad0916077407386d9095205e418b86cf005e0ba416a85310aa2138c14b8360808f0024168848d029a0f7c00287a5034a02ac00a804f009a07740d08177010601941098046809b02ac245848f00121e941748489002612340a683dd079a0014092804d009e02ac0a683cd000a122c36c848f00121e940d2848905a200b4009848d07ba21141a182ff024a018402e8186809f02ac0a683cd000a122c36c848f00121e9417481a509120b44009848d07ba0f7c1da80d301b601ec35f81dd094e022402788450686049415e806f01b203a40038249053209ec026864301ba033c32240dd8c4a17d42e283a507ca154a067c2d1005a190418c87350a7e0c32026c84501f20132037c18503120854392806e81130b4400480ab029a1e941ee82fe80f7053400481a501b6034c05587a505a212341ee84a9044a08ac0ff844b088a009403d8089067a0a3c17f80ab001206943d28489091a05341ee83cd07be017c1a787ff056a001c12e407b8012069411281ed029a036c25483170156122c24787a505d212241688013091a0f741e68005034221141a181250122033a026c6d905a200b4026868f00f609cc11c8157065d036e2528352815700240d2814d0156150c25284490abd02ae00487a5034a021408a8489091a05341e683df09521afc15f80ab01a60dbc05281ff02960d5a052c187030a02940ca40ab843e085c0558451030e061405cc051027a029600180e8810b0d940c0406f85a200b4030822900bb07b40488762809f013c01240538026178406585c880131224004402983de0ca2004c14d07ba187c02e82d1005205cc016814d079a0014029860d0012122c36c4009829a0f7c0c9848f079a211400980090bc1014e168802d002605341e683df076a00140d186d110160ba424586d90536) (ReplayFast.packedGroup 6 0x13743eb841707d60384317824101f1032e387833f004a0a4c24a85f703da080406586ad090217240c680070a2a0c4a065c33f0e1e009432382930b5e08042f080df092a096442081ed092219241be84930c82190c1a0834506b617dc24f83dd07aa187c322805f01c2018431787670b26065c00581250196050c28a8519059a0b3c18582370a8e147c26b855701ee046a012c02504d102e619881a50d6610dc0018185030e093405c40258406081401283cd0dc2095c2ba82b30432096a05bc1a3005604040954023878e1ab435484af0eee1ca41fd822d016d007e011801f06a104960cb8098823b12ec3274119897616a208bc64d021f00141d9410583ee0102080c2f30da10106020824a81f3187c1de864681d3192c20a80d389721972063c3a30c8d02f62a8868701a502d633580050cd902ae014864f000a0eea03cc4c30c8501de0da8574806305740af402780720bbc3734007806215e4003802703a611bc0314031800e00a424f80310151018e251849101c100c62498007800e193a013c00700c61904003864f00521cc428481d3000e193c2bc846f09460fac05583d509020e6c0c687c6800f1bd425b860d10ce001c06e82f30a3e14240e9846f02ae05943e286bd08f21d9c01d85f902d202ec017869d00621bfc03c865300ee1d3c013874480f30bcc023407782020e0c33382a50ce1009e284846f0f8a0bcc35e8767007605a40138079017615e405e832309460fac3be8644806314240e9846f02ae00ec0b485f908f2147c2bc85a50b0e16d42d8874503ee00c40808077022e02d435c84c7064613dc25183f5018d00ee0b280e90b4a06442c34007895614240e9849f0076005c11f80070c5e03e425a88590cb61e9c40685e5036a0aaa07cc4ab000e1984284803b002e001c11f84b50aea0a4c0c686ff0b65001e11f803b002e059400380f90c6a1fb436583c70d66038a07cc007047e00ec00b850902ca0e14259863b079a0aec07c8591021e06742d64007847e00ec00b84b30a12001c24083cd0c95001e0e9846f02ae06340d981b5034a17e40b4810f017600e40038598807708fc433803b0a1201f4082818d036606942fc80bb021e1914003c3c7073a1fb434f80070281043e0e9846f02ae05a42fc81650dfe1e341104105807601f40b2880d096609bc32587eb001e079a03ec1b50d4500ee25b84ab0a12074c0ab803b020a18c4329860f062a043c2ca807d0a02178c1a485b0821f0aec1ea84b30cad041601d862f0966192c163831f0c8a15e40e9846f09460fac284853307aa0e641cd823101760b4c39682e9031a121a01fc4ab08ee192c06b86670f4e185201dc4ab0af2074c237849f020a18dc32a803f0032128c42283f107ea0fdc28f850903a6055c1f2815906f20e1c35c810f00761392082c46f02ae11dc1ba826f0ac9040e129829f05420c3204ac09503ba00f40bb8235003e20ba07ac4a107b21fa2064c1d3019101ee03d8552812b06b40ee8223045602543f880b281e70d7400840ed897e192a072c24f090102de1ce80b70f09033632580c3897e1932060c4950c9d02be35683fc814b192c3cd864f0912192432680a50157192c25f80290c850296156864e81430bcc367407f8052069410084b1014a061c011835480fb074c1b540758826200a01ec1dd007a05da021c0430e86078c03a404380fa0c4402181e505ce0e5c0be407d80fe01f41cf8175095101fe173807d84861f3c25440758e8603340be8743019a0cec18882df073d0116099812080831a5404c4033815e1522014c0330052011c23f80410f4a1b3c24a849109120f6c1da86b109260112038c64902060cb2022c04502061922022c64d0bee1904324864b0c8e16bc2e4807f07de074c2378553008a04942a08305045d01161f785c908de041425140418c1a00a401980470182192a014c03300ea1b442f0807500661b3c30687690066125403a80450d9e0354322847f090606bc249818d0052191c0158040805317dc1da83a107c61834002864d0b5e073423581ef08f60dd41d0815b01be1ecc01485150a32151c28f84d70c82187c2c98709038a0b34167800b00e2030a022c075092a00cc36786d108fe0ed424181af0fde0f444208865091219d42dd867f0bde12441af80df0cf6011428c407580ea191c03e8033090611fc0508075092a17dc32280ab03660f8c00284910b9217842d7864d01c2089a055c5c9006611fc05583df0c961834060c4c10ed102ae322807d014201d424a80330906063430f856b0c1a178405585ae80fb1224248811d006611fc1ee8483031a12542fb864500fa16ba050c075092a17dc32280330922122424187a5034e191c324864d07e2039203ac075006611fc1e985ae80eb191401980a10b9212542fb849100661b4c244807481430634241407d8b9201d6326864b0d6e1922019c48900661244094864c806712542fb82f305f60ba424986410c5e164c03a85e1006617240c887d70ed1014e29c80528067125403a82fb0b260bcc31784930c820be430f80c103da12ac050802d0ed209642f088410bee191c174831f0592191403e85af00160ef40cb80df06260ca428a8519070214cc26b803301e6046407a40758c8e0bec2c982f30c5e124c32082f90c3e12542fb80c103da12ac050802d05d20804248860d0c92))) (q (ReplayFast.packedGroup 6 0x127c37e85c08043163c1778608803f0f1c35980528037004c014885e802b004c24f80290fde2182006c3dd0582013c3e8800d055e0122009c70f0036004c1ee86ad0869004e00d82d10026011c1ea881a8027004c00a88410516006c37e84930c82007c09880e1058e034200fc4910515006e321849f0186006c00f8013002a210414584930c820b1c321832508da192c03c85e10c8a1724063860d02aa138c23e8531004d006e00f86430bb2192c1ea801b06e1007e2e4859305a20bb4009828b0926190400f803b0fae04c200fc6430986183435486450516124c32085930c86004c19282c7002a191c42084ab06ea1b940584015803e005416882ed0516124c32085d90c9615d424a818d0bee164c3eb85c8803f005416884350d5a1b3c1e882fe802b1e5c00a828b05a217643258423079a013407284b10562007c090401b836a120200ac0130516190c3cb804d01da125421183cd00ee00840224013802a004c0d486430aea03b2009c0150516190c168801b05da124c24f84c300aa03ac2ba818d0025006e0d287a5105a0bfa00ac28b002a0102009c4950025005600a82fd0c3e190c00d84bf006a191200dc01b00c20a2c2498641058e190c192846d070a022429885350a7a15f418784950bee018c0df84e309221b6200dc01505d20a2c321832508da006c322802f00e20bf430f84570a6a15f403140718516010600a864305a20bfc1b8843700fd00be1458041005e07240d180a90c1a080411281ab08b1010600a82fd0c3e005417e81c900361914145845d05d2124c32082c70c860c9411c84bf0c96125440385f70aee074c2a587b70b91006e32184bf003500be09a85c880370a2c00a82e909261904168803505fe09841ec864b005e1acc1a68495100e172400d87d70bed00d60d487950c95005600a87a510c900be0418592802b1e94145849505161b44249864305a2127c403847f0ee200d41ee84c30029009e044861e80030004020864c8013123c32640018c9a123c32680010bee1834004802f0052123424580710c9e0014013846704de19142b887c50d520f1c02d40278c9a00042fb860d001200bc01386eb0c8a00a4002848b0c9e01c4354805300b71724324864b0bc216bc323803b0209014e35483c70ae2038a013c64d000217dc3068009005e00a4245807106b200143d286b30f8a0ba41da802d0c8a1aa41e388450c3e1724324864b0122164c31785af0c8e002c01c819d06fa1c7c0e884e304a213bc2a98507004e016c1e787930116029a017c645035a03ea004c48d0916002405086cf0d5a06b40ee826f076a0ba41c2861f041a0a1c31740098916002419982f30f8a120c37582e3031a06cc01785c9000a11cc324864b0b5e031435d8432801317dc31780710b2600a42468641058e00b41c280050916029432780090c52171431381f102ae0ddc02985ab07820c72029c2c703661b2c241862505d211dc0e884d10b06156c04e40098052123432082c7005a0e14002848b014a08e4177807503661b2c24086d9076a2114004803900a501d6246864100e20e1401bc2c703cd002617782c7005a0e142e880ff058a00242b481e90a8a058c01b8074813b0f9c1f4827f050209f4085810d02120274271853101561384190816e815707e434283470ec502760b181c1099612b41a3868480eb1a6427183e707d20584140827d0212137a038c2fb090606d40554041800a192c014811c8003193417c847f07c200a4327800500321e9400081190b71000632680050c96122c17c80190f4a00a432780010976185a000c2f90f4a0b74014864f008200040ab81da808312ec2e140018052193c17c87a50fda1d54014864f08260be43d2847f07b20ed4246864104c211dc00084bb0c2500061f68433063a151416682cf0aa21a641c887b10136000200cc2f90906063423f83e107b200a43f6848d0c9e001406b80710d9e122c05280190082123c2fb86eb03ee17b42f5829d0b7e179c2d28697037a159a020c0050fda0be4246802908fe0f641f08483031a035c03886cf091600641da864f008219e42dc85ed0ba61e0406f81550e55010600287ed05f21234014847f07b20f84241818d01ae01c4367848b003202941da80410b6e17ac33485d1017a037c062809d09f210f4078404180e2010417c847f07c216ba020c0050fda0be4246802908fe0f641f08483031a035c367848b003201d414a80410bcd01d600287ed05f21234014847f07b20f84241818d01ae1b3c2458019014a1b641da864104c2193c1f680b90b7e10cc06285450a9e1ad42a886990a7a136c2568391025a01d404d834709a60c2418082810a4a040a05cc0050fda0be4246802908fe0f641f08483031a035c367848b0032010424786ea803317a433385b50ce6173c3388155018a11cc219831d0a9e00642888693024501c601487ed05f2120c0c6847f07c20014247848b037601c2053c4f5014d01ee1ba807b082d01fe03f8491040200a405c40a9839a04c2030c4350516127c19f8493092a124432085f70c92190c38780a906b60094323837d052616bc06584b1081e03dc1ee83d5088a187c322805f01c20184317811302b611ec11384dd0b92072435240f789221924323837d0bee124c32086ad0d6612042e486eb0bc221040c681b508de001c0e985930aa6) (q (ReplayFast.packedGroup 6 0x400380a1001a098400286ad001617842d780e7040203f42968016800b193c00180390002001c0508484800700e400380010006193c050800510d1000e01c8007001a098400080cf01421ab437e80030bc206b42ba801a800f00c40138039000206b4006864b0042123435686cf03ba09bc1da82e90032193c317800707a60024143837501a5002601380190c5e193c004802b0cb5001e01c8001004207743678007035a007401e4009800e008401c8001035a019a003c027001a098401c80150003002400080070025002600f8031000f003c0038493091a193c32684b5004603743214007800e047c00780390d96001c011800501ba15d4326818d004a124407085c90c8600242fb81d30c820034130831b0b5e00cc3224025801e001432680dd0515008e017801f89421224387864c800f00e400783c7001a098400f86b3000e082c24480230c9a00943874007801a09840078039003e0f1c35985e1001200a42e485f7006a145401680070ed20d0a01ac00d04c2003c01c801f078e20340c686b30bc20024354814901b217dc40f80810c9e07b424480230c9a09a4387402d801217dc28a8517000e161432680050916122405287150c9d00a601c800f078e1acc354800d04c2052406c85e1101a063400f80090bee124c246864f0416193440f8515000e180a007c00f0c5e00b432784890c8e00a41ac802d0c9e00e43b3864d006e00d42f0800d04c2002a01bc0ed005100d601c86b3100e000a016c029021e1184014c6430b92003c00485f70002001c28a80290c9e00e431787670f8a0bcc2c985e1090607dc0c881b30625003e00780010c86003c32684890c9e003c08b402b801e12e405a401d80ca05e2006c61f001a007400cc0130ed1003600e800d07b21fa407a8005006d003600e800d00721acc32783dd006a127c0008484802f00e40d2818700561c8a006c01d001a005c326801d0025005e1e8864f000a11fc32584b90dd9003600680350032031c00b834304de193c00485f70bc207dc0ad820b005a03a43b1400d8072001400680378c9a003c04f40358c9a003c088401d8c3e036c00e864f05ea00e427e88610d9e002404880390bee122c3b387a5015a016a00ec2f5007213f401487a50ece1b3c2f0806b09ce036c23f83b50c86172432585930b5e191408f86471082037c06284bf00b2193421987b88037002c32340118ee60174079400b801600a432185af0022001414983710c99004632580290c861224061400b8052002c0308768801712443b480290c86124c32080df01de00242fb847b02fe192430f80f906fa006c2e480110b26065c26182f10016183425f864b102e038401b8035003a042c20d8839079d00d60ad80a3009607d403981830a2e023a00ec01d09d6140c01a40378136099c2958560806b183424f80df08f600242fb815b0c961ed440b84fb0c8a017c2a381d10e0602fc3c5401b86fa037c077847b001217dc0ad817f000e063c27d85150aa6204c04c87370ad60e9c028824b011a1d9c128801d0b26140c00587b48013123c3268009096a0302004c643000200ec00780090c5e06cc20440098036191c0008035004e15c41da82f30052126400485e10b5e025c03d80370c8900d601a80390b92000400780a10c5d00d601a803e807300e4306403f891e125442c4039807200fc00280790c9900fe0438039805204e40004031800a008200dc01b006200d6002864d092a0a2a018c48f0c9a1c3c00dc01b01ba00be014885f0001009e00980008013125401380088057024c0594027804e045400d40278c9e08ec00d87c50075006e00d862e8043004c326401b801e002200ac2ff0d9d004e317800f8082006c00980290c9e12cc00a8021004e003c32540218036004c014864f09660054010864b0c3e19142e4802b00610086009802105f6006c00a82d102ca079c00982fb00360054168846704de032423185af0c3e191415185928043008400d80e1002600a400a849f08da1b3c01a864100721b64422837b0b9201f43d2802e8073004c014864f09661b4c3254035802600a432784b30c960b443698016805f0b1c168802f051a166414a803909c614c415b402f858e0b44083815500de1a842d5401b802600a4327849f054e0e1401080130052193c25b84b3002a0b4423686a9005e005c01f876f0036205c3d385c90c8e16bc32485e1012e0df407c8718805f005400983c7005e007a010c0130052008401a8041102e217a020c013007700a414140358042004c0148035006f0f5442f4035804201b424b8641063e11b4240847f07320e6c0c682e9046202ec418853b0a2212642fb85f90b9100be00980290c9e00ac0574021802600a40178035004200ac42f40218c8a004c01086ad002a0f8c36783590dda00c616880170c820c7c009876f0052211436782e908da08e441885370d22191c2d7823900261ab41da86cf05d206b4236837505921ea414380bb03ae02dc12c402180260354014864f096e12cc00a849f05a20d6423683fd0c12184c2d4858f004200ac11c83c30016005c30a8069010a11dc1ba854b0a420cbc21880bb07ea149c05b82650856176c018852e806b004c014864f096e00d403e860c806b00bc00a82d1092e00dc320402f804e004c014864f002a127c00d800f054d009e00980290c9e) (ReplayFast.packedGroup 2 0xa00042828009000603340008007000a00440018039014206b404a40098002001c01c80a10c8500163238003001a098400280ef074200241f1800b0c9a00e4000800701421c3a005c00700860002004c0390d5a0002002c0390002001c002816d0d9d001602b83a10072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h60 h64 h107 h122 h123 h125
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1567,Z2790,Z4085⟩,⟨(R u70 Z670 70),Z1869,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4164⟩,⟨Z990,Z2278,Z3524,Z990⟩,⟨Z1344,(R u57 Z2503 57),Z3881,Z1344⟩⟩,⟨⟨(R u71 Z312 71),Z1630,Z2836,Z4105⟩,⟨Z735,(R u7 Z1976 7),(R u64 Z3172 64),Z735⟩,⟨(R u70 Z1097 70),Z2336,Z3613,(R u70 Z1097 70)⟩,⟨Z1402,Z2594,Z4031,Z1402⟩⟩,⟨⟨Z463,Z1733,Z2888,(R (R Z4123 u43 43) u107 107)⟩,⟨Z856,Z2054,(R u64 Z3279 64),Z856⟩,⟨Z1158,Z2384,Z3756,Z1158⟩,⟨Z1439,Z2660,Z4049,Z1439⟩⟩,⟨⟨Z560,Z1799,(R u57 Z2922 57),Z4143⟩,⟨Z916,(R (R Z2164 u105 105) u122 122),Z3373,Z916⟩,⟨(R u57 Z1234 57),Z2470,Z3808,(R u57 Z1234 57)⟩,⟨Z1523,(R u124 Z2693 124),(R (R Z4067 u43 43) u107 107),Z1523⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1582,Z2796,Z4090⟩,⟨(R u70 Z677 70),Z1905,(R u125 (R u121 Z3132 121) 125),(R u70 Z677 70)⟩,⟨Z1013,Z2287,Z3564,Z1013⟩,⟨(R (R Z1372 u89 89) u123 123),Z2562,Z4016,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1638 u128 128),Z2841,Z4109⟩,⟨Z769,(R u71 Z1994 71),(R (R Z3210 u122 122) u128 128),Z769⟩,⟨(R u70 Z1103 70),Z2356,Z3656,(R u70 Z1103 70)⟩,⟨(R u124 Z1411 124),Z2627,Z4035,(R u124 Z1411 124)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1743 u66 66),Z2898,(R (R Z4127 u43 43) u107 107)⟩,⟨Z880,(R u57 Z2072 57),Z3318,Z880⟩,⟨Z1191,Z2410,Z3778,Z1191⟩,⟨Z1481,Z2676,(R (R Z4053 u43 43) u107 107),Z1481⟩⟩,⟨⟨Z577,Z1825,(R (R u57 Z2929 57) u61 61),Z4148⟩,⟨(R Z947 u67 67),Z2223,Z3384,(R Z947 u67 67)⟩,⟨Z1292,(R Z2482 u128 128),Z3839,Z1292⟩,⟨Z1531,(R Z2722 u61 61),Z4071,Z1531⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1587,Z2807,Z4094⟩,⟨(R u71 Z714 71),(R u70 Z1944 70),(R u125 (R u121 Z3142 121) 125),(R u71 Z714 71)⟩,⟨Z1034,(R Z2302 u61 61),Z3570,Z1034⟩,⟨Z1378,Z2567,Z4021,Z1378⟩⟩,⟨⟨Z424,Z1693,Z2853,Z4114⟩,⟨(R Z786 u72 72),(R u71 Z2003 71),(R (R Z3262 u123 123) u128 128),(R Z786 u72 72)⟩,⟨(R u7 Z1129 7),Z2362,Z3707,(R u7 Z1129 7)⟩,⟨(R u124 Z1417 124),(R (R Z2644 u113 113) u123 123),Z4039,(R u124 Z1417 124)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1752,(R Z2909 u128 128),Z4132⟩,⟨(R Z894 u66 66),Z2117,Z3327,(R Z894 u66 66)⟩,⟨(R Z1210 u72 72),(R Z2430 u107 107),Z3784,(R Z1210 u72 72)⟩,⟨Z1487,(R u124 Z2681 124),Z4058,Z1487⟩⟩,⟨⟨Z590,Z1836,(R u57 Z2954 57),Z4153⟩,⟨Z973,Z2241,Z3437,Z973⟩,⟨Z1307,(R Z2486 u128 128),Z3861,Z1307⟩,⟨Z1538,Z2758,Z4076,Z1538⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1618,Z2818,Z4098⟩,⟨(R u71 Z726 71),Z1952,(R u125 (R u121 Z3149 121) 125),(R u71 Z726 71)⟩,⟨(R u6 Z1069 6),Z2330,Z3577,(R u6 Z1069 6)⟩,⟨Z1386,(R (R Z2588 u113 113) u122 122),Z4025,Z1386⟩⟩,⟨⟨Z437,Z1707,Z2858,Z4118⟩,⟨(R (R Z840 u89 89) u113 113),Z2016,(R u64 Z3272 64),(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1150 71),Z2372,Z3713,(R u71 Z1150 71)⟩,⟨Z1422,Z2651,Z4044,Z1422⟩⟩,⟨⟨Z529,Z1784,(R u57 Z2916 57),Z4139⟩,⟨Z898,Z2154,Z3337,Z898⟩,⟨(R u57 Z1225 57),Z2435,Z3801,(R u57 Z1225 57)⟩,⟨Z1518,(R u124 Z2687 124),Z4063,Z1518⟩⟩,⟨⟨(R u6 Z638 6),Z1851,(R u57 Z3012 57),Z4158⟩,⟨Z978,(R u124 Z2266 124),Z3508,Z978⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2496 57),Z3874,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1549,Z2780,Z4081,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1569,Z2792,Z4086⟩,⟨(R u70 Z673 70),Z1880,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4167⟩,⟨Z992,Z2280,Z3545,Z992⟩,⟨Z1346,(R u57 Z2505 57),Z3882,Z1346⟩⟩,⟨⟨(R u71 Z313 71),(R Z1635 u128 128),Z2837,Z4106⟩,⟨Z746,(R u71 Z1988 71),(R Z3183 u61 61),Z746⟩,⟨(R u70 Z1099 70),Z2337,Z3620,(R u70 Z1099 70)⟩,⟨(R u124 Z1405 124),Z2615,Z4032,(R u124 Z1405 124)⟩⟩,⟨⟨Z466,Z1736,Z2891,(R (R Z4124 u43 43) u107 107)⟩,⟨Z858,(R Z2059 u72 72),(R u64 Z3280 64),Z858⟩,⟨Z1163,Z2385,Z3763,Z1163⟩,⟨(R Z1450 u61 61),Z2663,Z4050,(R Z1450 u61 61)⟩⟩,⟨⟨Z565,Z1803,(R u57 Z2926 57),Z4145⟩,⟨Z937,(R (R Z2166 u105 105) u122 122),Z3375,Z937⟩,⟨(R u57 Z1235 57),Z2472,Z3830,(R u57 Z1235 57)⟩,⟨Z1525,Z2696,Z4068,Z1525⟩⟩⟩,⟨⟨⟨Z161,Z1583,Z2797,Z4091⟩,⟨(R u7 Z691 7),(R u6 Z1909 6),(R u125 (R u121 Z3136 121) 125),(R u7 Z691 7)⟩,⟨Z1019,Z2289,Z3566,Z1019⟩,⟨(R (R Z1374 u89 89) u123 123),Z2563,Z4017,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1639 u128 128),Z2847,Z4111⟩,⟨Z775,(R u71 Z1997 71),Z3211,Z775⟩,⟨Z1105,Z2357,Z3658,Z1105⟩,⟨Z1413,Z2639,Z4036,Z1413⟩⟩,⟨⟨Z480,(R Z1744 u66 66),Z2904,(R (R Z4128 u43 43) u107 107)⟩,⟨Z886,(R u57 Z2074 57),Z3319,Z886⟩,⟨Z1198,Z2411,Z3780,Z1198⟩,⟨Z1482,Z2677,Z4055,Z1482⟩⟩,⟨⟨Z578,Z1827,(R u57 Z2951 57),Z4149⟩,⟨(R Z948 u67 67),Z2234,Z3385,(R Z948 u67 67)⟩,⟨Z1293,Z2483,Z3840,Z1293⟩,⟨Z1532,Z2753,Z4072,Z1532⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1614,Z2808,Z4095⟩,⟨(R u71 Z717 71),(R u70 Z1947 70),(R u125 (R u121 Z3143 121) 125),(R u71 Z717 71)⟩,⟨(R Z1054 u69 69),(R u125 Z2318 125),Z3572,(R Z1054 u69 69)⟩,⟨Z1380,Z2580,(R (R Z4022 u43 43) u107 107),Z1380⟩⟩,⟨⟨Z425,Z1695,Z2854,Z4115⟩,⟨(R Z787 u72 72),(R u71 Z2004 71),(R u64 Z3266 64),(R Z787 u72 72)⟩,⟨(R u71 Z1142 71),Z2367,Z3708,(R u71 Z1142 71)⟩,⟨(R u124 Z1419 124),(R (R Z2646 u113 113) u123 123),Z4040,(R u124 Z1419 124)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z1768 u3 3) u43 43),(R Z2910 u128 128),Z4133⟩,⟨(R Z895 u66 66),Z2138,Z3328,(R Z895 u66 66)⟩,⟨(R Z1212 u72 72),(R Z2431 u107 107),Z3786,(R Z1212 u72 72)⟩,⟨Z1488,(R u124 Z2682 124),Z4059,Z1488⟩⟩,⟨⟨Z596,Z1837,(R u57 Z2955 57),Z4154⟩,⟨Z975,(R u124 Z2261 124),Z3463,Z975⟩,⟨Z1309,(R Z2487 u128 128),Z3866,Z1309⟩,⟨Z1541,Z2764,Z4077,Z1541⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1619,Z2819,Z4100⟩,⟨(R u71 Z729 71),Z1958,(R u125 (R u121 Z3150 121) 125),(R u71 Z729 71)⟩,⟨(R u6 Z1073 6),Z2332,Z3579,(R u6 Z1073 6)⟩,⟨Z1387,(R (R Z2589 u113 113) u122 122),Z4026,Z1387⟩⟩,⟨⟨Z440,Z1721,Z2859,Z4119⟩,⟨Z845,(R Z2035 u8 8),(R u64 Z3273 64),Z845⟩,⟨(R u71 Z1153 71),Z2374,Z3715,(R u71 Z1153 71)⟩,⟨Z1428,Z2654,Z4046,Z1428⟩⟩,⟨⟨Z551,(R (R Z1794 u67 67) u107 107),(R u57 Z2917 57),Z4140⟩,⟨Z902,Z2156,Z3339,Z902⟩,⟨(R u57 Z1229 57),(R u64 Z2441 64),Z3803,(R u57 Z1229 57)⟩,⟨Z1519,(R u124 Z2688 124),Z4064,Z1519⟩⟩,⟨⟨(R u70 Z661 70),Z1852,(R u57 Z3014 57),Z4160⟩,⟨Z979,(R u124 Z2268 124),Z3509,Z979⟩,⟨(R (R Z1319 u89 89) u122 122),(R u57 Z2497 57),Z3875,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1550,Z2782,Z4082,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1570,Z2793,Z4088⟩,⟨(R u70 Z674 70),Z1886,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z674 70)⟩,⟨Z1002,Z2281,Z3546,Z1002⟩,⟨(R (R Z1370 u89 89) u123 123),Z2541,Z3883,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1636 u128 128),Z2838,Z4107⟩,⟨Z758,(R u71 Z1991 71),(R u125 Z3193 125),Z758⟩,⟨(R u70 Z1100 70),Z2341,Z3651,(R u70 Z1100 70)⟩,⟨(R u124 Z1408 124),Z2616,Z4033,(R u124 Z1408 124)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1741 u66 66),Z2892,(R (R Z4125 u43 43) u107 107)⟩,⟨Z860,(R Z2060 u72 72),(R u64 Z3284 64),Z860⟩,⟨Z1174,Z2386,Z3775,Z1174⟩,⟨(R Z1451 u61 61),Z2674,Z4051,(R Z1451 u61 61)⟩⟩,⟨⟨Z566,Z1823,(R u57 Z2927 57),Z4146⟩,⟨Z939,(R (R Z2167 u105 105) u122 122),Z3378,Z939⟩,⟨Z1269,Z2474,Z3833,Z1269⟩,⟨Z1526,Z2700,Z4069,Z1526⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1584,Z2804,(R (R Z4092 u43 43) u107 107)⟩,⟨(R u7 Z703 7),(R u70 Z1938 70),(R u125 (R u121 Z3137 121) 125),(R u7 Z703 7)⟩,⟨Z1022,(R Z2297 u61 61),Z3568,Z1022⟩,⟨Z1375,Z2564,Z4018,Z1375⟩⟩,⟨⟨(R u65 Z405 65),(R u65 Z1670 65),Z2849,Z4112⟩,⟨Z781,(R u71 Z2000 71),(R Z3237 u61 61),Z781⟩,⟨(R u7 Z1120 7),Z2360,Z3689,(R u7 Z1120 7)⟩,⟨(R u124 Z1414 124),(R (R Z2641 u113 113) u123 123),Z4037,(R u124 Z1414 124)⟩⟩,⟨⟨Z503,(R Z1745 u66 66),(R Z2906 u128 128),(R (R Z4130 u43 43) u107 107)⟩,⟨Z889,(R u57 Z2081 57),Z3320,Z889⟩,⟨Z1204,Z2412,Z3782,Z1204⟩,⟨Z1485,(R u124 Z2678 124),Z4056,Z1485⟩⟩,⟨⟨Z579,Z1828,(R u57 Z2952 57),Z4151⟩,⟨(R Z950 u67 67),Z2236,Z3390,(R Z950 u67 67)⟩,⟨Z1294,(R Z2484 u128 128),Z3841,Z1294⟩,⟨Z1534,Z2754,Z4073,Z1534⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1615,Z2811,Z4096⟩,⟨(R u71 Z720 71),(R u70 Z1949 70),(R u125 (R u121 Z3144 121) 125),(R u71 Z720 71)⟩,⟨(R Z1056 u69 69),(R Z2324 u105 105),Z3574,(R Z1056 u69 69)⟩,⟨Z1381,Z2583,Z4023,Z1381⟩⟩,⟨⟨Z433,Z1704,Z2855,Z4116⟩,⟨(R u1 Z798 1),Z2005,(R u64 Z3267 64),(R u1 Z798 1)⟩,⟨(R u71 Z1144 71),Z2369,Z3710,(R u71 Z1144 71)⟩,⟨(R u124 Z1420 124),Z2647,Z4042,(R u124 Z1420 124)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1775,(R Z2911 u128 128),Z4134⟩,⟨(R Z896 u66 66),Z2140,Z3331,(R Z896 u66 66)⟩,⟨(R u57 Z1220 57),(R Z2433 u107 107),Z3787,(R u57 Z1220 57)⟩,⟨Z1491,(R u124 Z2684 124),Z4061,Z1491⟩⟩,⟨⟨Z599,Z1839,(R u57 Z2956 57),Z4156⟩,⟨Z976,(R u124 Z2263 124),Z3469,Z976⟩,⟨Z1312,(R u57 Z2490 57),Z3868,Z1312⟩,⟨Z1546,Z2770,Z4078,Z1546⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1624,Z2824,Z4101⟩,⟨(R u71 Z730 71),(R u7 Z1965 7),(R u125 Z3155 125),(R u71 Z730 71)⟩,⟨(R u6 Z1076 6),Z2334,Z3589,(R u6 Z1076 6)⟩,⟨Z1389,(R (R Z2591 u113 113) u122 122),Z4027,Z1389⟩⟩,⟨⟨Z451,Z1724,(R u64 Z2874 64),Z4121⟩,⟨Z847,Z2040,(R u64 Z3274 64),Z847⟩,⟨(R u71 Z1155 71),Z2377,Z3733,(R u71 Z1155 71)⟩,⟨Z1430,Z2657,Z4047,Z1430⟩⟩,⟨⟨Z553,(R (R Z1796 u67 67) u107 107),(R u57 Z2920 57),Z4141⟩,⟨Z905,Z2158,Z3341,Z905⟩,⟨(R u57 Z1231 57),Z2466,Z3805,(R u57 Z1231 57)⟩,⟨Z1520,(R u124 Z2690 124),Z4065,Z1520⟩⟩,⟨⟨(R u70 Z664 70),Z1860,(R u124 Z3098 124),Z4161⟩,⟨Z984,(R u124 Z2269 124),Z3512,Z984⟩,⟨(R (R Z1320 u89 89) u122 122),(R u57 Z2499 57),Z3876,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1565,Z2783,Z4083,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1581,Z2794,Z4089⟩,⟨(R u70 Z676 70),(R Z1901 u69 69),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u70 Z676 70)⟩,⟨Z1003,Z2285,Z3563,Z1003⟩,⟨(R (R Z1371 u89 89) u123 123),Z2548,Z4015,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1637 u128 128),Z2839,Z4108⟩,⟨(R Z763 u8 8),(R u71 Z1993 71),(R u125 Z3194 125),(R Z763 u8 8)⟩,⟨(R u70 Z1102 70),Z2346,Z3653,(R u70 Z1102 70)⟩,⟨(R u124 Z1410 124),Z2618,Z4034,(R u124 Z1410 124)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1742 u66 66),Z2897,(R (R Z4126 u43 43) u107 107)⟩,⟨(R Z868 u2 2),(R u57 Z2070 57),Z3317,(R Z868 u2 2)⟩,⟨(R Z1187 u8 8),Z2398,Z3776,(R Z1187 u8 8)⟩,⟨(R Z1453 u61 61),(R u124 Z2675 124),Z4052,(R Z1453 u61 61)⟩⟩,⟨⟨Z569,Z1824,(R u57 Z2928 57),Z4147⟩,⟨(R Z945 u67 67),(R (R Z2168 u105 105) u122 122),Z3382,(R Z945 u67 67)⟩,⟨Z1291,Z2479,Z3835,Z1291⟩,⟨Z1528,(R Z2721 u61 61),Z4070,Z1528⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1586,Z2806,Z4093⟩,⟨Z709,(R u70 Z1940 70),(R u125 (R u121 Z3138 121) 125),Z709⟩,⟨(R Z1027 u5 5),(R Z2299 u61 61),Z3569,(R Z1027 u5 5)⟩,⟨Z1377,Z2565,Z4019,Z1377⟩⟩,⟨⟨Z421,(R u65 Z1673 65),Z2850,(R (R Z4113 u43 43) u107 107)⟩,⟨Z784,(R u71 Z2002 71),(R u125 Z3251 125),Z784⟩,⟨(R u7 Z1124 7),Z2361,Z3691,(R u7 Z1124 7)⟩,⟨(R u124 Z1416 124),(R (R Z2642 u113 113) u123 123),(R (R Z4038 u43 43) u107 107),(R u124 Z1416 124)⟩⟩,⟨⟨Z506,Z1749,(R Z2907 u128 128),(R (R Z4131 u43 43) u107 107)⟩,⟨(R Z892 u66 66),(R u57 Z2083 57),Z3321,(R Z892 u66 66)⟩,⟨Z1207,(R Z2429 u107 107),Z3783,Z1207⟩,⟨Z1486,Z2679,Z4057,Z1486⟩⟩,⟨⟨Z580,Z1830,(R u57 Z2953 57),Z4152⟩,⟨Z951,Z2238,Z3433,Z951⟩,⟨Z1306,(R Z2485 u128 128),Z3854,Z1306⟩,⟨Z1535,Z2755,Z4075,Z1535⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1616,Z2817,Z4097⟩,⟨(R u71 Z721 71),(R u70 Z1950 70),(R u125 (R u121 Z3148 121) 125),(R u71 Z721 71)⟩,⟨(R u6 Z1063 6),Z2329,Z3575,(R u6 Z1063 6)⟩,⟨Z1383,Z2586,Z4024,Z1383⟩⟩,⟨⟨Z434,Z1705,Z2856,Z4117⟩,⟨(R u65 Z821 65),Z2011,(R u64 Z3268 64),(R u65 Z821 65)⟩,⟨(R u71 Z1146 71),Z2371,Z3712,(R u71 Z1146 71)⟩,⟨(R u124 Z1421 124),Z2650,Z4043,(R u124 Z1421 124)⟩⟩,⟨⟨Z527,Z1778,(R u57 Z2914 57),Z4136⟩,⟨(R Z897 u66 66),Z2141,Z3335,(R Z897 u66 66)⟩,⟨(R u57 Z1223 57),(R Z2434 u107 107),Z3789,(R u57 Z1223 57)⟩,⟨Z1508,Z2686,Z4062,Z1508⟩⟩,⟨⟨(R Z627 u69 69),Z1850,(R u57 Z3010 57),Z4157⟩,⟨Z977,(R u124 Z2265 124),Z3488,Z977⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2493 57),Z3873,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1547,Z2771,(R (R Z4080 u43 43) u107 107),Z1547⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1627,Z2833,(R (R Z4103 u43 43) u107 107)⟩,⟨(R u71 Z732 71),(R u7 Z1971 7),Z3158,(R u71 Z732 71)⟩,⟨(R u70 Z1095 70),Z2335,Z3591,(R u70 Z1095 70)⟩,⟨Z1392,(R (R Z2592 u113 113) u122 122),Z4030,Z1392⟩⟩,⟨⟨Z457,Z1730,Z2886,Z4122⟩,⟨Z849,Z2051,(R u64 Z3278 64),Z849⟩,⟨(R u71 Z1156 71),Z2382,Z3737,(R u71 Z1156 71)⟩,⟨Z1434,Z2659,Z4048,Z1434⟩⟩,⟨⟨Z557,(R (R Z1798 u67 67) u107 107),(R u57 Z2921 57),Z4142⟩,⟨Z907,Z2161,Z3372,Z907⟩,⟨(R u57 Z1232 57),Z2468,Z3806,(R u57 Z1232 57)⟩,⟨Z1522,(R u124 Z2691 124),Z4066,Z1522⟩⟩,⟨⟨(R u70 Z667 70),Z1866,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4163⟩,⟨Z988,(R Z2271 u107 107),Z3515,Z988⟩,⟨Z1322,(R u57 Z2502 57),Z3880,Z1322⟩,⟨Z1566,Z2784,Z4084,Z1566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
