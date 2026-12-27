import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1866989 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994520702001000833058) (lf 16644833376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593222676) (lf 8855378520966094717072) (lf 62129856929839)) (node (node (lf 50031738740763) (lf 2064401) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 123709622493337) (lf 141303956054201)) (node (node (lf 55528894275619) (lf 17047142454) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 53332690051105) (lf 3514795))) (node (node (node (lf 1220741) (lf 3424585) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 16913399920) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730988573316399126) (lf 102762089264516544363790356) (lf 8855513644349823500462)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 1810525) (lf 1925307)) (node (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 123709890961569) (lf 3473683))) (node (node (node (lf 6198790635083801870468) (lf 3408215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 15906513101) (lf 136905372803273)) (node (node (lf 84022336846697872777953286) (lf 2064517) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953542185) (lf 103366625961301253300994070) (lf 132507192074449)) (node (node (lf 12819095703) (lf 128654135607336) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 139103322218701) (lf 17114718431)) (node (node (lf 127005875298467) (lf 17047289928) (lf 127005875298467) (lf 127005875298467)) (lf 47834057990211) (lf 7181459523) (lf 3178785))) (node (node (node (lf 139273) (lf 3490145) (lf 139273) (lf 139273)) (lf 8855301943827497320592) (lf 16040714439) (lf 59930565189709)) (node (node (lf 84628054252196339615170568) (lf 16107044871) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184553) (lf 48934106603545) (lf 974947)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421857) (lf 123710025162959) (lf 141303956250849)) (node (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (lf 8486430125394151096454) (lf 129757943210180) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 127558852591782)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 6107603027) (lf 61030076833839)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 136904298930329) (lf 140754200232120)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 53332555735073) (lf 3227913))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 2081020) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 128108608659657)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168998) (lf 121510599237829) (lf 62129856946281)) (node (node (lf 2214846487) (lf 17046896664) (lf 2214846487) (lf 2214846487)) (lf 35738356244511) (lf 51133398294605) (lf 17249050845)) (node (node (lf 56628003282983) (lf 16913006656) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 8302034753247350751392) (lf 3162391))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 35737416622121) (lf 8707854109071898132676) (lf 9150666052579047833768)) (node (node (lf 118209782161559) (lf 11274616839) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719541) (lf 103367511432038389123694614) (lf 141303419314385)) (node (node (lf 1318945) (lf 17047027752) (lf 1318945) (lf 1318945)) (lf 9371810785588751548574) (lf 8265136760400524181660) (lf 2105473)) (node (node (lf 8486322024707295297670) (lf 125358553464916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3211559))) (node (node (node (lf 1187977) (lf 3391845) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 53331750412361) (lf 139104127639781)) (node (node (lf 119307280507029) (lf 2080775) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 53332287332425) (lf 811059)) (node (node (lf 8265006124671624773776) (lf 102266795671606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744801) (lf 140202833862815) (lf 9482770506746634698944)) (node (node (lf 101716168335497) (lf 123159932829786) (lf 101716168335497) (lf 101716168335497)) (lf 44535120453701) (lf 1062977070777794724) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 17047519332) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 103366241058964) (lf 5839151171) (lf 132507192058063)) (node (node (lf 6241394717) (lf 105563317338136) (lf 6241394717) (lf 6241394717)) (lf 139101174472885) (lf 52233044189259) (lf 2089213)) (node (node (lf 125905692565667) (lf 128655343566906) (lf 125905692565667) (lf 125905692565667)) (lf 55530236715075) (lf 106390194929471084095537184) (lf 3260685))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 7315497035) (lf 132506789404841)) (node (node (lf 7822230220957683957892) (lf 10200743941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 120960776315076) (lf 111225898279995991999184976)) (node (node (lf 6375596055) (lf 105564391079976) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 12839366271999406604316) (lf 141304224653501)) (node (node (lf 88859811084653856798556166) (lf 119860189937736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125908377247941) (lf 9445746396616225063072) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3473755) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 6715326495144419672198) (lf 13422362631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184567) (lf 122060287959238) (lf 8892402629997261095088)) (node (node (lf 35736342732825) (lf 109963242962996) (lf 35736342732825) (lf 35736342732825)) (lf 35738356162593) (lf 53332690034775) (lf 141304358969569)) (node (node (lf 22542605918217) (lf 16644735060) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 107598382910851810972958756) (lf 3424553))) (node (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 119307817394325) (lf 12080021521) (lf 119307817394325) (lf 119307817394325)) (lf 11584834534455804051498) (lf 123709622509781) (lf 7852564533)) (node (node (lf 2886000675) (lf 117659958689846) (lf 2886000675) (lf 2886000675)) (lf 106115557105825) (lf 8265145767599913156766) (lf 3219847)) (node (node (lf 128104447385737) (lf 131956025983066) (lf 128104447385737) (lf 128104447385737)) (lf 99135754527527676485877828) (lf 108203214782563847118798918) (lf 3473719)))) (node (node (node (node (lf 172037) (lf 3227975) (lf 172037) (lf 172037)) (node (lf 11879686309) (lf 17047535718) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 62129454243881)) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 93696104730989123407855654) (lf 1744981) (lf 140203773485287)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 12765570287955625000986) (lf 2089195)) (node (node (lf 125906229469349) (lf 109964048269376) (lf 125906229469349) (lf 125906229469349)) (lf 55530505183301) (lf 123710025179345) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 14832738507) (lf 136905372803301)) (node (node (lf 47830836387863) (lf 14630469637) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 990910679573102740) (lf 111225898279995991730552880)) (node (node (lf 12819112095) (lf 119858042454056) (lf 12819112095) (lf 12819112095)) (lf 140200686117039) (lf 121510733455517) (lf 17249067231)) (node (node (lf 127005338443943) (lf 128656283091016) (lf 127005338443943) (lf 127005338443943)) (lf 47833655337027) (lf 6778806307) (lf 3244315))) (node (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 14966989007) (lf 1941613)) (node (node (lf 18143619768341) (lf 15033171975) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184565) (lf 122060220711062) (lf 974965)) (node (node (lf 87045020344130017658339344) (lf 123157382692916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 96718788228421268288241696) (lf 53332690001951) (lf 141304224751841)) (node (node (lf 89464347790445215167578120) (lf 123159664394326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127007486173379) (lf 130307766132933) (lf 3162411))) (node (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 93089501971846011145191444) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 7969822186296669536392) (lf 15033171985) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 136904298930391) (lf 7986798647)) (node (node (lf 93469629776035) (lf 126456051843126) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933327044768) (lf 9371950412022486253726) (lf 3350935)) (node (node (lf 8560118009301034107016) (lf 125359358771296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527527676485877768) (lf 108203214782563847118569510) (lf 3391803))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 16913268832) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107132035271) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 103916265447589) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 50031738707987) (lf 2064529) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 136903762026697) (lf 136904835801273)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 53332690018385) (lf 3547567))) (node (node (node (lf 1351813) (lf 3457353) (lf 1351813) (lf 1351813)) (node (lf 15906349229) (lf 17047617648) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 117110136283283) (lf 3277173) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 102762974726248130400632852) (lf 9372026984762365821102)) (node (node (lf 14832345237) (lf 131951596797976) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 53332555817045) (lf 1794235)) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (lf 97926681115943859833552900) (lf 141302345474209) (lf 3490067))) (node (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 14832738501) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 2080773) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 103367511432038939215151126) (lf 132507192074417)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 139103322218653) (lf 17114718399)) (node (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 56630687883331) (lf 7181459491) (lf 3277089))) (node (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (lf 3691421747) (lf 16040845519) (lf 59930565189677)) (node (node (lf 84628054252200188107210760) (lf 2031623) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184537) (lf 53332287348809) (lf 974931)) (node (node (lf 123708011454617) (lf 16644472884) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744829) (lf 140202833862871) (lf 141303956250817)) (node (node (lf 101716168335525) (lf 16644751446) (lf 101716168335525) (lf 101716168335525)) (lf 8486466154191170060422) (lf 129757943210148) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 131956697071716) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 103366442524836) (lf 5704933443) (lf 132507192090855)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 136903761928345) (lf 136904768684216)) (node (node (lf 88255274378863047984037892) (lf 123157785346106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 111063963566275) (lf 70925010313249) (lf 3178765))) (node (node (node (lf 319495) (lf 3260747) (lf 319495) (lf 319495)) (lf 3288719399) (lf 5436448843) (lf 128108608659625)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168982) (lf 121510599237781) (lf 62129856946257)) (node (node (lf 6375612447) (lf 98967321215016) (lf 6375612447) (lf 6375612447)) (lf 35738356211759) (lf 51133398294557) (lf 17249050813)) (node (node (lf 56628540153895) (lf 17047224384) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 9445746397716005191840) (lf 3277079))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 5436465227) (lf 1925227)) (node (node (lf 118208171532435) (lf 12080021511) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974313) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 35736342749209) (lf 100067638165556) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 9298167940976811278492) (lf 70926084087873)) (node (node (lf 1384489) (lf 126458065109076) (lf 1384489) (lf 1384489)) (lf 98531217821735768159698950) (lf 64328208785445) (lf 3309863))) (node (node (node (lf 1319057) (lf 3424613) (lf 1319057) (lf 1319057)) (lf 3959873587) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 101715631349911) (lf 2080903) (lf 101715631349911) (lf 101715631349911)) (lf 34638710399019) (lf 53332287332377) (lf 679987)) (node (node (lf 8265006124671490523280) (lf 105565330604086) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557171377) (lf 140202699579599) (lf 3162371)) (node (node (lf 128104447402121) (lf 125358956118106) (lf 128104447402121) (lf 128104447402121)) (lf 48933166964805) (lf 1892455) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 4094009381) (lf 128658296356966) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 5839151123) (lf 132507192058031)) (node (node (lf 6241361941) (lf 109961363914776) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 51133398278219) (lf 2072811)) (node (node (lf 125906229436579) (lf 131953878499386) (lf 125906229436579) (lf 125906229436579)) (lf 46734412128323) (lf 106390194929471084095471648) (lf 3326221))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 5436448837) (lf 136904835915977)) (node (node (lf 1237015) (lf 11274616837) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 120960776315028) (lf 111225898279995991999184944)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 123709890978005) (lf 141304224522429)) (node (node (lf 100616656707747) (lf 123158724870216) (lf 100616656707747) (lf 100616656707747)) (lf 7822338331541218279556) (lf 6913040483) (lf 3473689))) (node (node (node (lf 1302663) (lf 3490139) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 7449862223) (lf 13355938164705535475754)) (node (node (lf 7895918115861830975622) (lf 14227767303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107875993) (lf 122060287959190) (lf 9445818464107209818288)) (node (node (lf 53328528777241) (lf 116560312827956) (lf 53328528777241) (lf 53328528777241)) (lf 70922862583841) (lf 53332690034767) (lf 141304358969537)) (node (node (lf 26940786663433) (lf 16913170516) (lf 26940786663433) (lf 26940786663433)) (lf 127007486189767) (lf 107598678058756990325784612) (lf 3457321))) (node (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 101715094446217) (lf 13422362641) (lf 101715094446217) (lf 101715094446217)) (lf 11584834534455804051482) (lf 119311441764553) (lf 7852433461)) (node (node (lf 87650737709102135901454371) (lf 119858981978166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7121298999747529801888) (lf 9371954918371161194654) (lf 3227907)) (node (node (lf 8560081976655523119240) (lf 16644784218) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135164195684672269221896) (lf 108203214782563847118798886) (lf 3506487)))) (node (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 93696104730989123407855638) (lf 51132995624981) (lf 140203773485231)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 7084401006900703232156) (lf 12765570287955624935450) (lf 2089179)) (node (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 141302345490641) (lf 3260687))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 15906480331) (lf 132506789388457)) (node (node (lf 47832447000599) (lf 15033171973) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 1761367) (lf 111225898279994892218925104)) (node (node (lf 14966595743) (lf 123156577386536) (lf 14966595743) (lf 14966595743)) (lf 140200686117023) (lf 123709890928845) (lf 17249067199)) (node (node (lf 127005875314855) (lf 131954818023496) (lf 127005875314855) (lf 127005875314855)) (lf 47834058006599) (lf 7181492323) (lf 3277083))) (node (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 16040730831) (lf 62129722712165)) (node (node (lf 13745439023113) (lf 15301640199) (lf 13745439023113) (lf 13745439023113)) (lf 101716973658265) (lf 1777753) (lf 958563)) (node (node (lf 123705863954589) (lf 125356405981236) (lf 123705863954589) (lf 123705863954589)) (lf 96718788228421268019740704) (lf 52232909938767) (lf 141304224751809)) (node (node (lf 89464347826474012186542088) (lf 125358687682646) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023044291) (lf 130307766132901) (lf 3195179))) (node (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337380) (lf 132506252353741) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 15301640209) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026805) (lf 136903762043081) (lf 7986667575)) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (lf 9445602263833815416992) (lf 1843297) (lf 3416479)) (node (node (lf 58827831877675) (lf 126458870415456) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485861384) (lf 108203214782563297027211302) (lf 3440955))))) (node (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 17047486560) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125705) (lf 130857454854342)) (node (node (lf 84672462880915) (lf 3457387) (lf 84672462880915) (lf 84672462880915)) (lf 103916265447573) (lf 8855446076609906933904) (lf 62129856897071)) (node (node (lf 10404368998033204142098) (lf 2080785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977645) (lf 136903762026649) (lf 140754200363224)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 6644359235) (lf 70925010329681) (lf 3383707))) (node (node (node (lf 1613957) (lf 3490121) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 2064632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113813212455107) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 102762974708232082422267924) (lf 9372022478413690945710)) (node (node (lf 14832607389) (lf 16644243480) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 53332555817037) (lf 1144052859522465978)) (node (node (lf 25841275035683) (lf 128655746220096) (lf 25841275035683) (lf 25841275035683)) (lf 117111478853827) (lf 141302345441489) (lf 3227925))) (node (node (node (lf 7379454313395251101828) (lf 3473751) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 15906480325) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 2080901) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 103367511405016791359471638) (lf 132507057856721)) (node (node (lf 14966841503) (lf 16644374568) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 139103053717709) (lf 17114587327)) (node (node (lf 6715398561535624495238) (lf 119860995244116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 1876069) (lf 3457315))) (node (node (node (lf 401425) (lf 3539297) (lf 401425) (lf 401425)) (lf 3959857203) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 2064391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614182553) (lf 53332287348761) (lf 974899)) (node (node (lf 7084274890716363292816) (lf 16912908340) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691389089) (lf 123710025162911) (lf 141303956119745)) (node (node (lf 128104447402149) (lf 16913186902) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489704943750) (lf 127558718357668) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 16644866148) (lf 3020251173) (lf 3020251173)) (lf 119310502109321) (lf 130857387475110)) (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 103366442524820) (lf 5704933395) (lf 140203907735787)) (node (node (lf 1946378261) (lf 100065759117336) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 8265118743802991411352) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 125356808634426) (lf 125905424130211) (lf 125905424130211)) (lf 1613893) (lf 106390194929471084095537232) (lf 3195149))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (lf 7449485359) (lf 5167996997) (lf 136905372803303)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101167352037526) (lf 119311307415701) (lf 70926084202577)) (node (node (lf 2080595991) (lf 100066832859176) (lf 2080595991) (lf 2080595991)) (lf 35738356211743) (lf 53332555767885) (lf 16980484285)) (node (node (lf 56628540137507) (lf 116561655005256) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 9445746397716005126304) (lf 3375385))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 62126769446959) (lf 5436465223) (lf 61030211084363)) (node (node (lf 118209782145171) (lf 12214255623) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 119311441649815) (lf 9445818464107210014928)) (node (node (lf 53328528793625) (lf 102266661453876) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588483047582) (lf 9298154428528259072156) (lf 141304359002361)) (node (node (lf 26940786663461) (lf 128657088397396) (lf 26940786663461) (lf 26940786663461)) (lf 118210990497987) (lf 107598678076773038304280644) (lf 3375401))) (node (node (node (lf 1450129) (lf 3457381) (lf 1450129) (lf 1450129)) (lf 3691405347) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 101715094462601) (lf 10200743953) (lf 101715094462601) (lf 101715094462601)) (lf 34638710399003) (lf 48933972287513) (lf 13651122103079349665842)) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (lf 106115557171361) (lf 140202699579551) (lf 3187075)) (node (node (lf 101716705222821) (lf 126458467762266) (lf 101716705222821) (lf 101716705222821)) (lf 57729259987013) (lf 61029808365639) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 3539313) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 6107586627) (lf 140203907735759)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 51133398212635) (lf 2072795)) (node (node (lf 99517413531813) (lf 16912957498) (lf 99517413531813) (lf 99517413531813)) (lf 55531042021443) (lf 106390194929471083827036192) (lf 3162383))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 6241787981) (lf 136904835915945)) (node (node (lf 47830433718291) (lf 12080021509) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558581) (lf 118761551593620) (lf 111225344864161882050265136)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372703) (lf 121510733455565) (lf 1153060608667254972)) (node (node (lf 127004935774371) (lf 125357748158536) (lf 127004935774371) (lf 127004935774371)) (lf 8412634141899923931268) (lf 7181475939) (lf 3490073))) (node (node (node (lf 1433735) (lf 3342685) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 100949364644900102929465414) (lf 13355938164155175485482)) (node (node (lf 7896026205551422750854) (lf 14362001415) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 118761685827734) (lf 9445818464106941382832)) (node (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (lf 70922862469153) (lf 53332690034719) (lf 141304358904033)) (node (node (lf 31339370061861) (lf 17047388244) (lf 31339370061861) (lf 31339370061861)) (lf 127008023060679) (lf 107598678076771388835266596) (lf 3506473))) (node (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 101553901350691461298487312) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 14362001425) (lf 119307280490633) (lf 119307280490633)) (lf 11584825526706189451290) (lf 136903762043093) (lf 1675403389523623988)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595545776) (lf 9371954918371161129118) (lf 3260675)) (node (node (lf 8560118005452542083208) (lf 16913219674) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754491495030974873608) (lf 108202919607636519910162470) (lf 3522871)))) (node (node (node (node (lf 565253) (lf 3375433) (lf 565253) (lf 565253)) (node (lf 15906250925) (lf 16913350762) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 62129454227529)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 93696104703966975552176150) (lf 64327135043605) (lf 140203773452495)) (node (node (lf 12684894365) (lf 125354526933016) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697964) (lf 14967087323) (lf 2089147)) (node (node (lf 6641602578041397330052) (lf 117660629778496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042086981) (lf 141302345490593) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 14027432133) (lf 136904835899593)) (node (node (lf 47832446984211) (lf 15704342533) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 52232641372183) (lf 132507192107241)) (node (node (lf 10671579287) (lf 125355600674856) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 139103322218709) (lf 141304358887647)) (node (node (lf 100617059360931) (lf 16644636744) (lf 100617059360931) (lf 100617059360931)) (lf 56630151028807) (lf 6913024067) (lf 3408159))) (node (node (node (lf 1695919) (lf 3440993) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 13893198023) (lf 62129722712141)) (node (node (lf 31337759301653) (lf 15435874311) (lf 31337759301653) (lf 31337759301653)) (lf 136901614280873) (lf 53332287348821) (lf 958547)) (node (node (lf 123705863954585) (lf 126455917625396) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228420168508112928) (lf 52232909938719) (lf 141304224686305)) (node (node (lf 89464347826477860678582280) (lf 126458199326806) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023109831) (lf 128108474179749) (lf 3506479))) (node (node (node (lf 82814444134824463330082835) (lf 3539303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593337364) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 15435874321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026797) (lf 136903762043033) (lf 141303956185305)) (node (node (lf 29139809902627) (lf 131953610063926) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 53332690051161) (lf 3449251)) (node (node (lf 58827831894059) (lf 128657893703776) (lf 58827831894059) (lf 58827831894059)) (lf 119310502125765) (lf 131407277777095) (lf 3522875))))) (node (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147913) (lf 130857454854310)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 5839167571) (lf 61030076833871)) (node (node (lf 87421711769747) (lf 2080913) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977629) (lf 136904298930377) (lf 140754200363192)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (lf 6644392003) (lf 53332689952801) (lf 3178761))) (node (node (node (lf 73735) (lf 3539273) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 2081016) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 102762974726248130400518164) (lf 1974385)) (node (node (lf 1302559) (lf 16912678936) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 53332555816989) (lf 17249050861)) (node (node (lf 56627600613411) (lf 131954281152576) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 9445746397716005191888) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450033) (lf 15906611405) (lf 8855486620552901755048)) (node (node (lf 118208171548823) (lf 10200743943) (lf 118208171548823) (lf 118208171548823)) (lf 35737953443865) (lf 103367511432038939215052822) (lf 132507057856689)) (node (node (lf 8191210140627843104918) (lf 16912810024) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588751548590) (lf 139103053717661) (lf 1153061708313116862)) (node (node (lf 8486285992611741450374) (lf 123159530176596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98530627489893313900199942) (lf 64328745918501) (lf 3227941))) (node (node (node (lf 663569) (lf 3375461) (lf 663569) (lf 663569)) (lf 3557187619) (lf 1712209) (lf 62129722662957)) (node (node (lf 101715094462613) (lf 2064519) (lf 101715094462613) (lf 101715094462613)) (lf 7084382990303170461848) (lf 48934106505241) (lf 811091)) (node (node (lf 8264866511433774596240) (lf 17047126068) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744825) (lf 140202833862863) (lf 141303419248833)) (node (node (lf 101716705222823) (lf 17047404630) (lf 101716705222823) (lf 101716705222823)) (lf 1646665) (lf 129757741613220) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 4094009387) (lf 16913301604) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 101167217803412) (lf 6107619411) (lf 140203907735783)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 1794139) (lf 1153058409375531192)) (node (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (lf 46734143692867) (lf 106389051217826615441096736) (lf 3244301))) (node (node (node (lf 1122439) (lf 3457359) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 6241755211) (lf 132506789404873)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 121510330671253) (lf 70926084202545)) (node (node (lf 4228112411) (lf 102265856147496) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 53332555767837) (lf 141304224653533)) (node (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 9445746397715736690848) (lf 3408153))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737416605737) (lf 5302214727) (lf 61030076801099)) (node (node (lf 118209782210711) (lf 12885426183) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 122609976533143) (lf 9445818464107210014896)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 1826911) (lf 141304358969585)) (node (node (lf 31338833174565) (lf 131955623329876) (lf 31338833174565) (lf 31338833174565)) (lf 127007083520195) (lf 107598678076773038304280612) (lf 3408169))) (node (node (node (lf 1712273) (lf 3506533) (lf 1712273) (lf 1712273)) (lf 3691405331) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 101715631349909) (lf 11274616849) (lf 101715631349909) (lf 101715631349909)) (lf 33539064487979) (lf 53332287234073) (lf 7852564565)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (lf 141300197728441) (lf 9371954918371161194702) (lf 3195139)) (node (node (lf 128104984289445) (lf 128657491050586) (lf 128104984289445) (lf 128104984289445)) (lf 40136939708425) (lf 61029808136231) (lf 3424567)))) (node (node (node (node (lf 73733) (lf 3211591) (lf 73733) (lf 73733)) (node (lf 15906218155) (lf 16913317990) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 62129454243913)) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (lf 93694038668630720082395158) (lf 6107586579) (lf 140203907735727)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 12765570287955625001034) (lf 2072763)) (node (node (lf 125905692598437) (lf 17047175226) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 106390194929469984315408416) (lf 3211535))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 91277957943850287122169894) (lf 100344827939109294114947140) (lf 128108608430249)) (node (node (lf 30238650343447) (lf 13422362629) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813353) (lf 120960574849172) (lf 111225898279995991998988336)) (node (node (lf 10805829783) (lf 117659019165736) (lf 10805829783) (lf 10805829783)) (lf 140200686117047) (lf 139103053766869) (lf 17249067247)) (node (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 6778806339) (lf 3522841))) (node (node (node (lf 1695879) (lf 3318163) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 14027448519) (lf 15906726091)) (node (node (lf 1253401) (lf 14630469639) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 999917878962077846) (lf 9445818463007429755056)) (node (node (lf 53330676293657) (lf 119858847760436) (lf 53330676293657) (lf 53330676293657)) (lf 96718788228421268288241712) (lf 53332690001999) (lf 141304224751857)) (node (node (lf 89464347826477860678582308) (lf 119861129461846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211393151171) (lf 107598678076773038304034852) (lf 3522857))) (node (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (lf 64324987297813) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 119311441764505) (lf 7986798679)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595545760) (lf 9371954918370892693662) (lf 3326211)) (node (node (lf 8560118009301034123400) (lf 17047437402) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527523827993837576) (lf 108203214755541699262988326) (lf 3359035)))) (node (node (node (node (lf 1122437) (lf 3408201) (lf 1122437) (lf 1122437)) (node (lf 12684992677) (lf 17047568490) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 62129454227497)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730989123407757334) (lf 102762974726248130400632900) (lf 140203773452463)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 1925339)) (node (node (lf 8412490009117514285188) (lf 119859653066816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 123709890961617) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 14832771277) (lf 136904835899561)) (node (node (lf 47832447049751) (lf 2064389) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 103367511432038939215151174) (lf 132507192107217)) (node (node (lf 14966579355) (lf 126455112319016) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 123709890928797) (lf 141304358887615)) (node (node (lf 127005338427555) (lf 16913072200) (lf 127005338427555) (lf 127005338427555)) (lf 56630687899719) (lf 6913024035) (lf 3522847))) (node (node (node (lf 927837191354318982) (lf 3473761) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 14966972615) (lf 62129722712109)) (node (node (lf 84628054252200188107210772) (lf 15704342535) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280857) (lf 48934106603593) (lf 958515)) (node (node (lf 123708011454623) (lf 128654940913716) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421873) (lf 123710025195735) (lf 141304224686273)) (node (node (lf 89464347826477860678565896) (lf 128657222615126) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7896134315035445444742) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 8265082710607389065360) (lf 62129856929871)) (node (node (lf 50031738724379) (lf 15704342545) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 136904298930389) (lf 141303956185273)) (node (node (lf 55528088969251) (lf 16912924726) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 70925010329693) (lf 3482023)) (node (node (lf 58827831861283) (lf 131956428636256) (lf 58827831861283) (lf 58827831861283)) (lf 128106595147973) (lf 131407277777063) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p1866989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6e3a9870897b31d8c5774bd78ec62ba2410c8a7104113ce2798a388feb20343fa4bd58cfa17c25e9c01107b6034426c4bd1897e17c45c0c8791089240e5c08902900f2f244034b9989c62e625e7c1ab0072076a5e6c32305512f2e3138606979322444474bc7877e2f1623983f0952b066431585e4907720ec54a827c9787196c5df4bc1972e0a6a5dfc5b50b9d1e663cc8050977b19ec369486190c621825ddc157171a2edc2c84bb985a20de25dbc83f10b12ed64578888976702a407e4bb18fae077a5d7c2d701f52eb633e87e18b7617c23bec26304f51dee42d885d0ef61df43f0882104fe0fec5d5c08717551e063c08860965b03245964bab871a12d25d4c6f1030e298a5d3c4fd162d2e961ea863309f610525d1c4fb0e152e8627581570b212e7e04a827e973b06ac2f94b9b89d22e66239858c955706ac37685f3155622623f7c8a70fdd21de45388768f032de43c08892972f211c5cac8630fe52e4e42088ad11312e4637b8487077e0e6c25f8797093d2c6658c880a971b1bec5c6457784aa07722b8c5710e3615da5c7c6f316b52e3605d84c2971709543594b898736127a5c3c487093d2e1616a8aa297070b74383480b890e128a3c1c78310152e06388890696ff09ac14d4b7d859e0a2a5bdc4730d612de63a584730d752dde1df85f696eb0c9414d4b738a420e3425b4b71835617da5b7c48b091a28fa5b6c5b50cc20e742e64b6b8c5a1d5c38347eb8fd622bc3d64b69810e0a3a5b3c26b0dd92d9626283ef01c11dbe455876e8f1b1e340284a3b842608441ae4655877e11cc3588889115e1bdc51d44218caa194c218842096c7053c196835a96c3024413e4ad1812a2b425afc2fb06b11e2e3c5804696bb153c2d64b5b890e2d6604a84a296af0e6c2e6476d953617323b5c76d0ed52d561df84be96a7025413e4b5187362d3e2e6886d093d2d360fd81ff0a32145c07f8103083e106c51f48298dc21b640c3882916972a342e748298dca1b6404a8187058a09fa18fc8a910510c7618f804906392a8e0dd81f6862b0c545514b49888210f42f04b478d2606fc3034b2987ba2ca25a2c44307652d0e00983db0c0a182434981c4966b2cd45a089330c3e26d25a0c6230c3a24f259fc6930da92cf64e0862114212cd659a8a0a96770b1401c80e49673279c27a89d4966f098c13289690e3a260259ac9bb0c42250a599ca250e22289a598c31105192cbe3478604965b13dc26a4b2b8c5e181a411c89110452ca63488604964f19642f04b258aa21642591c3b70c192c860d18606963f0b7c3834b1d89fa1c2a2cec59d09a5210e45388429637292c0ed4b198f2e12fa41fc8af107d2c5e16f8708962b0b7c3854b1384aa077a588ca6710cd2c3e0cc863b0bc51f061df85f08f3f1ea445487c08ef301443bc879e961b21cc457881c96170acc3844af195e2128241ac835115a216a584c38907c12c1e167870a960b19b402747d78f061f5a3e8c8a70fa12c0e0a2824106952c0654d8a6495ff136c3824afd875e1782571c67115c52aa619b8aa895f716cc2f845d78b6617da2e8c5d10db6175a57cc1bb0c0d2bde43487ce95eb0f543024af38482017a578c8370b2e1df442e4aef8c5a1c12576c2cf0e112bae573880295d30b643844ae7915a1f82572c81f10d322b44344ae38ce6013a570ca3d0f991ed643187b495bf299c42c4add8c821c1256dc7eb115e2002253c645151d128625086dd094d2b6618882c906ed2b5e00e801915a12b561d884b095a70ec40274ad1890e12923e9c2cf05551dfe3bf87d2959f1bb43ef88af112d2b3633b804e95971d4c564c635158f0b843834ac58c4e1812561c4f915831d943824abf89ea1c2a55ec4f50e112aee168833705552ae60dd82ac94f3007400c8a78956f13d43824ab589ea2ace313870a95631d4c557c2d90e0d2ab651e87de95571dec43a4aa789f22a9a554c2c905552a9e2b184d28fd31e0c3f44aa589f229ba551c313009d2a863c0883a953f1d6c3844a9d8eb21c2254dc4a510db21b44488838953309fc54bc83b152b218c3f34a93903e2a464568834951f0b743854a8d948a1f923fbc75b05030b44383427984f21b7c14047858f0a1fda545c75b15130b443844a7787aa29da543ca830fa92a16313870495071e044124a818a061c12229c3c5097e114c2f84a7f85b21d8c3834a7d87aa182240cc8a51031156e37b848f0ab60f1425f4a7b876e182253cc489094929de27984d494eb0b3c1564a7389f229c63168a6f8ec21c12536c8c30e2222fa535c3d50c661822534c263056e06ac13f85f70fbe299e457887294cb1bbc1cd85d294c716cc2e74a618ea214243844a5f89121bb252ec4f509a50806114820094b717942f184450cde013a52cc5e50bc611141d94a5188c2294252bc69f08c2017a52ac5b50cb6194a529c1b50c6a182243fc8af10fd2946122805e949f19f44fd4a4d83ae292e43988af0f9929263f88879912221e20d7c1ad035e28ce5198000948f021c2514a458efe21b2521c0bb05351e5e41f878510651e363cb8771808e1dc43c64a418cfa17ca3b5c76b000128fe00080470ed622a43c54a3d915e1faa51dc8730be128e61ea84d0946f0e6c4d94a358dee17c2519c0510ede22ac3cb4a318f2e0142517c0c909a928b60dd8608945727444f184dd1401) (ReplayFast.packedGroup 6 0xb140ac8519109e20dc1d187a282b304a407f810302b21e7c06045b780ce1134016818709121f0c2db85b9074620cc41e87fd0fd2146428b8be701fe040c2158ba8874716e42db85b3005a127c405839b011e0e8a3e1c067030e122413287a30f7a1bb44278aa10fd2146428b880b112e2f9c07f842b012a0c040ac87770f85108e291848904ca2a44573880d105a29e424f880b112e146428b85b30b6e16e42da839b073a025c04a808f0202113c25f883f10b216342c8844b02b2108c41587c2889f00b422783a38746000440d4be38a5a0e7424f4bd392ae15444aa4ba9860228fa44bc2fb112d2e4650289e70aa227da5b8c26b05312d1622c845f0829297e238846b0f19295e4c889a5064a0bca527c0ab061e0a3211fc23f048605e2475c03500621352473c67d0ca123062da85cc915f24a45028949138213bc456c47300720fe22b9ca11129228644c085b30df22dc22b7c57300b615ba455c14301a522a65cb829c914f293c4fe406980d2007a452c8a5125a0af448448a5858e0aec48648a3896a048c25848a1819a0aaa44fc00f01462276147828d043e067a44dc503113318cc385489784ca0b040c3827a91230c9415d8356910f140c431c63d0e15214e37c885290af055c163835c90a709ac19282bb03560a6456d8356909b164c425c88f0d75211e3778a5e905f1bbc5a247ff8ea230c202fc4df14ad00564608014805f23143ff401f803e00ba020c01f0081010e00f8042802f018400b403d80c200f200bc027002d00f6013803c801b003402f400b8016017a004c00900bd005647380148fff23ac00a405580aa0052029c053002900d601a8014806700cc00a405780ae0052018c0310029011e3ff804680031ffc000405190ae01423bbc8870eed1dd644387749057221c4154813910e204a3b9c8a50ee51f1e45287c68f4b22943d24789914a1e223edc8ab0fb51f6645487d88f5322a43d447a3914e1e8a416c8ad11312036456884c8ff322b43fc47a1915e1e823fec8af109504d640681348fbb20343fe47b7901a1eda21bc863086d01f6431807c8f8b218c42947bf90c6211a22ac89108a905ce44881728deb228c37a46ed91421bb23dec89f0dd91e8e44d86ec8f43225c376479d913a1bb222ac82f08a910de4168436846f1f7411b41738f8a05ca09ac7bf02691e4e3de813480fb1e8c03e47918f4201f2028c79d00a1011e3c980468f1f1e3c02347778f22011a000c77700011dd63ba80008ee71dcc0004b6d8dde2f8a52fc5b514bd29a637c8a6896a31bbc5f24b118b662c425a2c61316a12d0e0068b4288a71bdc22941af805606ba584c00d17a5295e3778b9094a31bec605470d85ca1c32242c63f158d120e30a8ba889031bbc5b643cb806a295a0acc06302b1026600c80988137006404d418b8036062a060c029018106c601581b0878f00b41e343c9805a0f2a1d1c02d07910e8600e83a0873f00741cf403b803a0e8a00bc017007511d60338474807b005c01e447f8c7a2e8a037c06f17fd0f9601a8b08804b00945a243e380de12121f0c03507c90f7e01a83de84bf00d41f14045806a0f82017c02f00890976037847e841701bc24140ad80de1202010c021015902be01080ae81630084058406d80da097a0b2c06d04b901ae0358164808300bc020416b80d605aa021c02f00850806105820082cf01ac0b343b5806a2942068c03101a1034e01880d2838b00cc0e240d5806203521d9c02507650986036826082d301ac0b441c9806607220e3c033038d068601283b48047008c0d0419f8046067a0cec023033930ce31f870a986313e43844c2f82ae0b0c1ac416182c20dea616c6cf08b61b5a442c891110929ee0d18a7a8fc7229c3f14881915a22021d6c3ad0bd11e563ca80508fc30efc3f04c2b871a0fc2447c88f1122217a614c2630df602ec15c829d172e131a613cb270d611dbe3b78000984b02cc1db84d6902322ac408470d8c8a142c3864c2381762452610c609183f068c14e41ad8df206b42df85f2887710ec33c4c1d8c8a13ec3864c1b879a135260cc1490b2910462338410982f18fc3834bb58d6221ce5da8872982b19143864b05891e271225ec4bd053919be3378b04982706ec1544c118c3e2e2a607c9810df6279a606c1c105612f0636f86dd0db202ec5e08c0a869305040a28a5c868f0d2402c8346981702ec27384c48a83151c2a2804e86df15042a1804e86c70dbc1b182a88637012c026831a98130b5c0648c0901f6101c26a4c09823605a409d84d2980f05141a54c058e9e1c12601c4dd170d3006147828b024202ba52cca59004a17925ffc44108fd2d462d98b5097fb0aec5fdc26b17f30c9414c4bf78c862e0a5a7c48909d22d3a44cc8990dd90d561f583e907de163c2c6835503b92bce0198af297eb008401284b4971313a42448b8897e713ec56e4bf184ca098c4b44bef89ea12ca52fc39b14be1734522889c97db050426c4beb8b6616d45094b938df62d9e5b38b9317192bde57b81da8f2b22a43ca4be993e6140c4d84b118be22c442e647ab8dda2e4c25f479b80a203043cd88870f552f9e132827a97cb127c43685d297a31bdc5e84be38c220e6c1f88a93093d2f8633385ce97bf098c5214bdd84aa1aea5cac6110b9920de453883690d7229c43547b1914e1ec2412cb951049)) (q (ReplayFast.packedGroup 6 0x146428b858d01fe040c1c3842b147d2d66132818716b224a427e87050e120acc16b82e3130226ac192889705f61f7c57387a1100616cc1ab8a1904aa18b45114b6f82fa060c5b74bcf90461eca5acc2c51533025454c83c88b6f0e3431385e4891b122c246876a8a3713f42db43c989d62d62094c1291409069e1bf83c8825304a406c8a2913ee259c0d3854f084609945088949030e16d451384f514ba1c1438484d10166183c15983b717561ebc3f6881f10ea146c320863314462f5450c451b8e120acc382860f1292270428d89810ae60a6c5778325144626ac5d488ae8a370acc16882d7135624a4277803907d7055c07141a792ce28a44a48a11144e069c21141cd90ae224449482d71301069e27a870905661c143078265030e16d45d588751116069c4e086410c66288c50c865b0cfa30442f989ab03560b444c041a7830e099427a87050c1e1c2415985b51756222c42d81a7143218b4511865b08e6173c35d887104aa1fa44d5827f1752021c4948bef09de14842c641a7830e0994382860f0e120acc2da8bab0f9e241447488c3034e21c43f4889713560b445d48981179e24a20d3c18704ca16d45d5887510b6173c2e9838d096a12c4043852104fe1f7c3fe87a107d217c42fb86890c9a069c28d868703990fa61f583e90b192eae4348ae70ba62eac13f4c5b89ee316606484d298af06a40d38a32825304a45134c558a4a11b42c64c538bca1784110819c989f2d2412e4c3d84aa0d5a5fac0c9055504a606c812914511dee12a8856825313d4382863d0c4e18e430787090252153c26883b7140a25245118a1913821c4c2398a1f0b7619f42f8887b14ce2a0c44488af0d720b8c12a89aa8253259c502812909ea1c1431e86270c721c244a48a2314322704277892905ae0b8c0e9c981187a26aa0e6c497092a0404519412984ca13d438482b30e0a18f431386390c1e28144a48a231432270423981290a421634389885d10be287c43b8bc90b7619f42f986b9039a074c3bd412989ea1c143138a190c72288c483860f17ea12c409483b10bb21f9439a8bc90e260c5450f89ab0cfa095435c444f93320b444b64237943611cc4dc40198032006c13f412989ea1c24159870517de12c404385d904fa0be439a40d9825208dc51480d9144d103e41a849e81b32e4450289e713aa27dc4b384dd0a46121c1328c4f0e26287c22785bb0f5620b43d083b7077e210442d88331382130c2c685910946127c23380d9071a103c2858928889f09944f389d5090e281429184dd11861c143838c531252143404a83e7101620cc41f87fd0f4212fc26185170b82170c05a844e98a70acc132890511d2230c16b82e3130226ac19282fb0ff620dc3f1849f18a22f9a3fdc7fb109e2d341784c51871a05ec2f24437838a0cbe009817514b108de0948a2714522e44502894913ce27dc4b3823709b6138c62589c0846f09942478c4f046e28643898a1f0b761eac1df8a81138108de2478265189e0cbc4d582c105f6241447488c30e0a141428189291382055c01c8713143e31443d887e310861e8c0718b3b17ce12fc2e085c3017202d4048817b03060edc1dd876f0ed617942f1878b158a1824518838d0cb2149420d846d0cf6068c193824903fa10dc11b4c5182ae0bec402885d185e215c2c88595064e0ca412785270a4a1156234878c865f123c140842313020cbc50c85bb172624a42828c44865f0a044c082b704ca123c48288e911861c145d485031252270401c8b8d172602ec42288490b82170c3db87f501c6038414d829d029a022419781a308a9313e313863d143227041df87ab0b76108a626c3bf17a1312e31e8704989309541608356988f189c31e89b6988b0b8c38744558ee6181c30487990cf60edc20e846908a9310e23083de93c709545bc49638cd61782174c0a7097108261d4838a82b3115c12e412994220ba40ac8a271722279c09489f6834b18b438341298252259c26d848f140a138c272894904ca27040d289ab112e1f7c3d085b313e628620d2cba9125105ce38482d105ae2442094ca051452259c247826512c61e843de879d0f56219c42c87df0f7e1f1401689e3098629b446289071292061c2118c430a42150428b85910a322d34104841d0706106c09480ff02061dc43c78773146206940b94c43912e26ac0c38ba912520b145c68be713020be416887350e0e196430785ce9883141461fc2d70e1130e60818a3e975314142db4a2b82920de2506c47307f1280628189f38c661c124f1c06700c616524b1c5b508471c4c50f4159884605644a2c711132920ae16b850b0e1105660ac8c0b105615445ff41599752283451589d113c628044b189f302b225125d4cba91862136c61c893712aa276427484eb0e121c144d7891705ae0b8c319864112e226744ee89e1187b0bec61dc25510a530e626e882a97532ea461bc711141d30d61d0800110292ea65d48c318e22274a5d4cba918171c444f24ba997522ffe38889f4975320ac5d48be58e2225925d4c15914f31c444a3482b8e22280a211c423132d206e3fe887f169a194a3e1c6330f3f0b5c383442392ce275450889f71292108c4f384dd140916de171870888472e444f3815914090e8e38989fc82b3122413285230846210442d84bf098616342c8844d14da04a42db82b70582) (ReplayFast.packedGroup 6 0x12d41db8805071a0ebc41089c108e6188c1f8407b92921d6c4d587571446095416082fb00f628440c388970c3e1f94573877f1006075c44881cd06ae068c5e6898080f725243ad89ab0eae288c12a82c105f602344ea807b0fca1f7c5738bc9107e200c448885706ba07344c089290292218c03489c109d211cc31186b90cf632a44f38487097e0edc1df8ac5143101ee04689d512921d6c4d587571446095416082fb04ca32c413e8929010e01ec26d84dd09d2007c4f389c1100a11fc3f782d713020c9414c8853034629ac50c407b92921d6c4d582c105f62f9c0bd826504fa021c04689d5196224a43ab8a2304aa01ec50f86690bc61bf437f863d003e01a44e0880901fa11cc4308c1880f725241608c5d05f6099413e8be7196224a404c817d02f6023c043830104aa01ec1c3885910022e6c00f850b13810e1e48288e9118632dc3d0885d0b7620dc50c85b7093d01ee4a482c105f62f9c0be826504fa023c0438cb112523174180890511d2230c2968cb50f16322440085c111220d7400f882d029e142c27e8841138201ec4f34099810e252412a82c105f6241447488c3090e126c5b789e708e213f42c68cbf003d02364a4875b13561d5c511825505820bec3d484db011a2b9c401889110ae0d740e68981125205244318069138203ec27180c913cd02363d484db12921d6c4d587571446095416082fb120a23a4461826504fa2f9c043817d196627dc42585210e5e007c401880110121fe440688610132055407f808d194a164c179849508d60c9c1948a3281330b0417d8be702fa099413e8499120a23a44618cbb0131007e4a4890710ae0d740e68929029203f4431801e81330b0417d8be702fa05ec132827d04aa1ff43d085190a2e040c1c385e319121dd4307847108621e9c4268157013132ee04384db093223a44618497092a12d43ba83af0f4e270427780989097136c5f784b913ce0ebc27189c08f5325243ad89ab0eae288c12a82c105f61ea43ef8ae7107e200c448885706ba07344c0892902921414431870b00d2270431380fb143202cc06489e7077e131a3d4c49912921d6c4d587571446095416082fb120a23a4461826504fa021c65d851f0a4214dc4fb884b02aa1ea41ae8cbf8f062192425c2c10602095417d8cbf10962164400858d0b220d5c2358471029e0c9c3c6484b97ce05ec13287fd0a2e1e8428c8387020632242f184710862183c425858c997f0b0417d8be702fa099413e8255092e1254644877508e21e9c2c6809910ca1e0c42b4cbd995a0fc265dc75b13560bec1328949058209f4043875714461cbc28fc255096e12cc1d78505138224a442b8623100a208428f4c7182f631c265ac49b196a170c3d04cb98912127a65bccb50b1a11c43c5848d0ed617043d04cb58a5a126c3c787a10b821dca657c3b9195d1ea60aa81130b2101ee3d4876b077201ea28fc38d075e147c4e04cb38a6e12ca431c50b10c532c61628b52995f124425f442994ba2fbc03f842894bf019c52f4cad907e2072631c2c318c532ae24384be902f18cc57a43c7902e0f1a654c0c909fa03ea44cc50b11312ebe06484fd175d28e627d8a38994f1ff442c4c4985f6312264ec59518aa05343c6451f88e61a2a22ec503191510a627a8bef0962327401083890a3e012c38f845d085132962938ca4985f0bec617411189c611cc5cc81110b2911be237865d0d61329607f85189647068c5914ca380720fda09fc13f010932860e1860c993f0e3434541bd837a0aa264ec1150102008264dc7f91005069e01c83f9034e0fea506c02d004e28344684c998c522bd25b0c3b707f10c0e132830316c1318e1328c6288d31ec442e43bb88d20eec1fc4c97853a260264ac1330aae28c2649c5b30c2a174a060c82307e101ee26384bf00f60302648c6390501323e0438bee991b233c4698ba9118d322e1d784b099132f9c180849382fa28fa03cc49300f2130a643c3a90961321627e8c58990721e43ce43938f2a0e4c5184c818e2a259263fc5b512bd31f604980e48b130e6c1fb43938f160e4c3b7448b8fce1ed455087e51046291404a84eb00720e6c2458b3b0b120fea63dcac507b62962631c2fb18c531e631c8627144630ec50c4c778a16312a63ac48713cd31ce4d5832513011eee3d088670b9d1ee627e8c3e8eef1ee43dd87730eee14b41c9448b8736188424f86e714c908b6116823503ad0e4e2458393093d31c61c685e698df0e6c2e84c6d89f627ca635c5b513bd0c06180818317cd31a628589f298cf13ec20b4c65891617043d14c63812a30bc575827c98c3121c2614c5f85f6053c1ac4c5d84ca0c0c5eac09704f92d66006800900651a2e01c83fa8bdb18942f1442b8cca11c435840d981b2074e38a8a2881b303644b341298d16181206cca05025203644fb8a2713aa148c2448949120a23a4461826516b228440e9892909d60b1404a8a99079210ac0bd8833107220f42a787a11792208c3db87e904fa0be417d89ab17aa13ec4e08039167603840a48587016617b42f28a59184b0e2426c45ed8c1e1c0c313863907f20dec50c8a230bda091c35c4bd592522524382860f0c7a18e44e08a23007222bc61280e083a713f438287090c4e18e416b82e31432074c511442b8a46122413284eb15320f240be818310662a443fe87a110b6))) (q (q (ReplayFast.packedGroup 6 0x257a6a4c0990df60a6414d81ab0176247a429c2550e96214a04cc9dd130e1be404c4cb784a61e32001c003196d1aee00186ba979f000c5e7451f8006147a569c00315a52d660018b5880ab000c02a40538006014a018c0030061015e00180568067000c01948eb800623aa01ac0030069150600185408cdf000c337436f80060dba600c00318012b8e0018ae2862b000c18a4a5b8006296a027c003009d351e22281a09a8b086c1304d4386220d9408d828c9a830a3414882dd033d34fe2628451098508b60d4822d0be52d762618b5d01bd28fe0c2817f147d099e0c0826704fd231605d80de8007000c4624d098c82342269ec50713e52a6e04a8a9a9a77190c3874bc78eca2f1a54dc6f10c420e6c54d8776860b1d646844189860a062413c4d39891e154425f4d37817234da09ac101065204d269bc55d18c134d630a83bf0736328a699c2f9052134c619a80d28eef061c3bb86e914c934be09b83789a5b055c06f4d2b891e15442614d298b6a2992693c7530e0d34963ad87069a4708ec1304d219702131268fc241038d34765cb84c496bb05245ae4d1b89c22e3268cc75715dd345e12a8d1588e61ae2689c305030609ea108c21106ad18c627b84b4865b18c430340bf8df6098c15a832d017e0a6a249c18309252f56379830717a92d7e15a832516bd344609b80d49a1f18d43854d0d8b761ef25b2c48709c202543798ca904fa1f7c3f3883f0f6a2d925adc64305cd20ee04a84e110762d6a245c0950de6122a685c0e10fd60a72684c5070e091dde0c386210eed341e0e2860c9a0b2ab413e4d038fea0a72680c2e314c133fe05f84c28b0f28f414e4007877e2942002c61f0b0d000e003800500061c4400a4aab8cfa16ec5554c5f8652317a67ec5511731043e1ad810f06ad10d62198435170d33ee2a88ccc99f313e467bc76515d133d627c8a9c99e72a0c4044cf18c0a33be304869303892ef62d981ab0df22dc43f687f110d21dfc41188790b9a07741fd85f30cb2091c2338bbc99db031c0b4448b830e122c13f4ceb83ea07e411c82608eef0e6c3798a6504fe1b9c3bb4ce989fa339e172870899cb09540eb4ce38356075a670c5ad0dfa16a2448c255112128d61df85bb1469337e37d8a4299bb03f407c813702d1336e2438b55176e2e6a66cc4dd02ae2d6c66bc8350b2133561cd818716a1334e322870a99a313742438b8d0f2e0f2265fccbf06b1333e09d8168999b1d2c5cc4b558dee2d5251ac67d1469332e27884b2977f06245df4cc985be331e054828c998b1bdc2628cc3970217da660cb0d07f10d460d580bb0dee0efc30d803914a22114424877f0f6e1fd40ee80e306a20a7a65dc3bf09ce00e45288cad07f132de18b8319009d32d63fa86ec9953121c2708095107612921f0c38907c1325e0cc85e2992b30443d3c8691115161e37885b50b0e1e9a648c29b04660cb43ca4c89827601aa1cfc42d073d32162c385cc98f30b3c1544133805a04ca632c4f509a104ce3b8813298bb1d4c28d413d827a0342099c451026628c2119c29b04660a72623c08904d209f260cc76319212b4e25984b5024a2b4a520c5bb14812f3e005800d00612f3626a845f07c92f1e27f8a888d8b1b142d84bc3891214625b7c07f00412d4e3b28ba8846308c45184acd81c629f63db884894d71d945444907843601b2457caa10f7921661618b52909b2fbc25a853b10970ffc1c481a090032f3c34547a98c3e1e9e0c38bc28eef2a5c25247758eca141c62546bb8aca15845ac45b788ce16ba2c3ca450f39160e013802b11b6061c0ed458180ce019435c451f8cea2b3224dc48904ca023c081807c886314f425943f5805a00a426243878b7620b20e7c5f10dce12fa0e6c62d0e15069e0e78356825713bc0d3410584a21aea00fc01f12cd0366163815706b502660d58b7080f718a457e40378c7a0ebc2f2401f9292241447488c3140a03645148a270eb61d5c4d58a2305f60b0412a807b003e28440c388970c3e1f945738bc90efe200c0ef81d71122215c1ae81cd06ae00dc1198981125205240aa858719521aec4f386650cce1dc464a401f940a01ec4a4875b13561d5c511825505820bec00f8ae71006224442b835d039a2604494814910c601a4654808d8e2a2e4200fca0500f625243ad89ab0eae288c12a82c105f6099413e8be7010e023426d8583003e20143f788210132275426e8cb109d2279c49489c10c7a11fc16b8981064a214c5b88a19034629f204cc54f129232cc25a8b91071a0ebc2688a5d13820edc059862307ea22bc0e88c5b192d02364a4875b13560b0417d8be702fa05ec132827d010e0c04502807b0a9e1d5c511890511d2230c04689d518ba32c40478929013220144018801106e1fbc41087f9025604141c38a1f0cd2178c37f8c790c7a260403480c909fa03e21c3c83704ca09f40478c5d17ce05ec1808c65196a1e84644849f0b760e341cb8c470bc9041650288c3120a23a43bb8b9113ce143c2ac8557020a0e1c50f86690bc6179c307863d0c4e0e344e08bc714310e1e65a82f3064e0e4a095c48713ce13f464284d3130202cc5ba40999292095448288e911860d741ab801f025616042c383270a1613f44e089e70c46155c64a83930ee21dbc41c839707720302046c54f12920954502851f0a6e2e4427a84d1003e) (ReplayFast.packedGroup 6 0xccc1bc476d8dde1db2721cb87093e12244eb4e418196136271fc18d14b138f61c68a94964f2f2441186b1164e0fc227bc4f71c6e02a425984430a82000c0ca82929c77134426983dd018e2f3a71cc0ff05e538de0548630987318ac30340ff81fe30e2704c3d51c1138ce2b68e329c6b13cc53b856d0ad62f3a719c56b16b138c63148c8a9c5f1ea432d8c949c5b251c715c927144222b45014e298a460f22713ca450ba50b4e25a88a30041031616980c48a731a7429c40c586860314157432d8d1e0cb2712c3db0069388e0678e049c4318ac304481990321e3a414c65b105131f611d86d2801b0024006802e8423084412781de82a3054463e4e1f866a2bcc1648333179e0ab270ec6910d262f3a70dc6d50d9a08740b24e198efe208c0ee83f9048e119c36a4e178cde1b4270ac2cb1825384e1ed83dd001200d2708c11d00d52ae61658ab89c1f07dc0fa821904c106de16581b695ab2b540274e0d980202bc024819e9c1708640364e098c6e182a703c45707bd381634e869f179d380e03480fa9c03066c6b385e6861f08e4036430d861e0c34027444597de357c0908445009d37fe58f8b170a16191a6fec35715d609ea6fdc2d705aa01026fcc6450a060b543854c898b6232242d34df78a061904602440f8a460e6c2078dba9beb070c1544df38e96095406c4acf89e21bc42d98ace9887181c62186089be31834303862907bd1e3620d878c9abb0efc3d5421184260842481c9031ab9358e4818d629acf240c6b34d69920635a2001c90300051aee48186ba8a3f240c28f4ad392062b4a005c903001500264818008801b240c0064c09920630222a0c9030a8119be481866e86df240c1b74ae392062b8a18ac90306290f2e48183ca94b7240c52d404192060102021c90300850ed648183b4809f240c027453987a6182a29ac9030a7214d40274def891e15445aa4ded823a331a6f5c7111bd31c544fb4de79206066464b85e5088a359a6f2c6f914ce28f469d86e9053910fe2d585af087e02b26f1c6f9175a292414d4de18ec22fca6efc125064136c648182ad0c1236c43034ddd80fe034257bcaf71925376e12181c4997b32f42624dd9920614ec29f804e9baf003c53a82cf00fe2272645c903075e322c2f085e51146111c110804e9a7706ac30d85f697030b843b18d3a898f0efc27386f7146a2e042634dd5819a0ac211fc18d047d374e02c805d07be374600880d29b9f046c0354dcd8c52181a1e8c3d109a1096e12d837a9b97240c36786cd04b611ec1b783150e69372606580529b8f02b42d34dc589f213426e1c1c30c0d370622f8af29b7f0e6c1df8613162136f64a6826b129536ee26e85510b192dd615a8b74978b18741cd84e9178936e6309861113752f3e4818009179d2e562d98b949a9725846a5895c9b6f320c5d64cd789d6055c66b83c8836f06dc1544d2d812a0b0c6964db5971a249a19fc33b067e26a417d899496bb098c24380bb012a138415c8cdf0fda1fcc54887b50f7e128c2908b5c9a0b341466f4db3959e13c200ac9030016003400480149b6305041da4daf830e2a626bec24316b135e606784d296b3240c5ac4aab8dde2aaa51fc619147d122e162848a86a3139c1a84c7b8c4e31ea5efc2b917bd2efe3318bbe8f531bc43d44bab8de22eaa1aac3ed06a92aae30e8d78947f1be455547778c421dda245c6210915006e00d8a3e86a30aec1a84cd98de6336254cc6f31531315e0158c569adb19f46be41cf8dee073a69ac4e11a6920ee379883a99531bcc6544cd18de63342631c6f318c531ee64c8c7a9a6f16d46b64b9f8de62e7a5efc6fb17bd344e2708d3699630b046894bbf8de22efa1e4c6f307910eee27183ba96af1bcc6584a358c2e28d244bc5b516ad099e378826689e31bc444b439f89e210c209ec381073d020e041813c95e7240c5794b5980162d626d6c7b7107936ae16b88629b53142c3854da785920cdc1544da5801e064c600477d856a1df258ac4fd1629368e01c82c703bd36860ba8608867b0cf415442cd81920b341564d9f980235ec0078d1e9b3b13f407e4d9b8c7229fa6ccc095057209f26cbc0a91b2b0b6c1474d939a0621f264fc821193e357a6c8c753175106ce0d982a896ff0c945bf4d8f84c60a726c6c82d10812cae3478b2a95c30a7457081da8b93188401c82c702ae0954239859510ba217c3e888211792077c34585c916f1362e2d985f29b1305d40cf4d878cce1e2a65bc24d196d361631387069b0702cc3e94d818c462c4e01c82c716252c9e1c68b269aff05ec5314a2d8c5628b26bec6170b7635826bdc28f00fe30025abc6ef0c3a2d5a6bcc47307361ac43d385cc9aef185c6b04a43905a1fb45214d7581fa03ec03f80d49ae702a425943e1882a0f8420b4b4b8c42061c5a588969ae3190c6b7c2d50e0d35b632d86509a3f0ab468f82aa9ad7048c0128011015d326e64d82f09acf0a3c14581211acd35a6147828b0bc6179409084451acf088c0274d658c6a2a3a0e7ca67107e073a6b1c2dd05be01025c7c4e1171d35862738c4c96af196c5ab4d5f89ea12c26aec447024a013a6adc7351ab312dc2ef82909aaf13cc53b814301a12fe64d4899517f225fa6aac47d0ece16c26a9c4dd0de6025c6a88835101535460aa852f0b21353e0a080d29a9b04840104d4b8cfa)) (q (ReplayFast.packedGroup 6 0x3cce16787069def09ac15e8ef695370b1454d4f31856a0ae4488411782f62992040c081051a0a3c1908116822b087c0274081810204540574f2f85ca1c2a523c6eb148e0a32796c9ab18e624a463189669e5716cc1cd8f22939f253c3a589589327264c4e74f29859e367a793c0cd1a3d073e0e788890d713c964b389c11292122c4944f23915e127a66ac967138225244c38cd49e231d647884e2b8646360a679c2b7058a2432641ca2104aa280c4938e2b19e6215a3e0cc830f8136fe37b8dbe9e4320dc2504f1f8736321278eceef124d29a604a8a689e3719f450f4f1980b20cd478bc1c718f13c5629984ff0961330666085f09e273acc44e4b1187362702333c21904360a42089c4870dee0e6c26f8ed3162221d4333866502253c462838aec9d1b0e6c7464f0f82f62da2786c2c51951344605482df0a0a3442772ca5101760afc77288489e17142461f4eb78ec21904321806905c6058c28480fb0b5e35d40a08eb696030e6c146828b010e05ec5804f0982ea00ca089ca9102262e1a783c4f913c93c1602281411e070044068411382261292776c995137e251c4d48eed12fd14c64ca826b12fd044e08985309e0302ec15f829c9dff09943798db69dfb266c4a78b9f12213bee4d3897d17fa250a77cc9fd02ae248274bc1991d2d39ee02d8e7a822f087c08b804e9def0c9466f4ef592ea25bc4a583c912191a8602d80590d41239e2dd88e69de704e40a080fa9de30ce419d80149ddf274c4f28b8f12c93bb61df8ed797fa292469d48fd930a3b5c5b8896e91e709ac416406191fa018447946859352280c4bf89e50d0a249a6c5c05b00ba1a541a287468d0b055c46240c3818600c2185c2f9061609f41328996845721e45e486851b1608ac3594eeb9102295242ac38d0ba114c602388550a613ba608d811d05193b9e13287a09dcb1fd414f4ee38ce60c4c39a48f5801e02ba033c98b04ca2562030c06700c223d41df83f89c03018c032835a889b11342f848318166037a3bcc02d005617da23ace1f05550a4e0268e00814b029414944338ef220c41fb83f9086611d2770c2c501c13b7e43c8a409dbb26fc1df89e49db728745d68a209db304dc21f4ec3930e3b0a76bc935035625ba76ace630bf20efc4dc4ed38b661f02768c9fd0e962692767ce6f1432252450f89ab1302265c73a8a4917f93b3643a8e949d933b244b24ecb88c61a8a764c9bf13a6251c5078a030916249a73fce7f13493b1e4dc894113be257c4e68921090e2a6c762c4df09c2244a369c45908c61b4a741ce891d05002e0df800a840b08140bc4ec3943225244e089e7130226ac1a889289d83288c4a48981147f098c51f4eab9d56251a75fc263000932f61df8cbc90a7214c4ca4ebd93ce39bc50c89491382259c4c08929035600e415b80bb09ce342a741ce8313a93aee2a784c696ef39545bb4eb993460c944bc485390a626a25fec1ab17f9161e2c3883296ef265c50f8a19129226044c3826b035616ec5bb879c9d6f1b2c1bc4e5988be01122d5cdcf0b5531ce639899696ef21e45bb4c7590461a2a4c3cc7513a922d6165828a85eb27745c6891e845f26ec491897d1cb22942101c2f505e608bc1014019803222d204cc98712e2267419280989d6b25b45aa89789d633ac44b74eb380fe00c2758c32513352b464f289d312ca2b444934eaf832a0a2a756c9e5142e2d544df4dbd864a25fa5f8cbf11b79344607e889f1a2203e2755c18712c93aa6007819e9d4f2e6c4cc4ea585b20a32751c6390c820682635cc6b13b53a864f2896512fe2f7c4934e9f8ea62ba274eca0514461d2c4d54b579292259c5ab8928803f265c4ea801f12cd3a6e50289d512ce26ac66b89289d33274c24389e49d2f0b2c1474e95943a26fc4f28a17146a28821b3c36506ce16ba749c9cf138e1d2c4cd4e9184d628fa429c2fb10a531f61228c7c90a72654501897f1352285c5108853128d3a3e3ad851a9d1b09ac6424e8b93a61bcc4b24e899d0a275204cc971013224da743c9ff13f627f44ba8e7512753a164e084df13cd3a0e50f89c11446279c50c83bf090e16ec33e8bd0813f027c0424e819af60ab2716ce2d137d39fe4ce8999134628d44d34e7d84ca0bec179401f8de6007a73dc05d06892b96572868a96230efc5884e79941e1bc44b243d789a613445e780cd07ae00d273bc38907bd341e31a8d069ceb06ac5204e73944226a43a58a029cd739ac5074e718e3628a2190c04b009a0c82737c9810df22862263c9bf143a285c4f28a21124e25fc05d84c69cdb1bc42e94e699cd2283a735c5cd1cd3287432d8a209ccf1d9c3694e65941e1bbc4e94429885231925bbce5513ce28645bb89c0816303e407d811b0161398e2dd85f29cc327ec4c789a312ba30bc48f49939326269c4b089ff18c6248a72fc9cd0b76272a205c2c905150ffe20583ff09a1397638d81d29cab39544f34e5b85ba0a2a72cca15077e26ea5f5cbeb141216ec5034e57940a275426e89e69cab1bdc50c4e539ca6395448a84e5138d395626e84e11235394e4ec89c309d6245a728ce510df61be44ee4e5192e21bdc4bc4e4f881210f41d9434d84820d32726c65b0b6a3212597c62d165d392e0c382c103b539260a685910262038a0d4c1a90d1217ca006c00b0019391e21e84430b6136de2dd8db69c8b) (ReplayFast.packedGroup 6 0x2682817c1b9187140b6501897f13ca251c4ca892704aa3bdc56d80d8a05713c454687a8a05306e430550278e9e0692812c1bb1c1d3e86160890882d314147e8411b82d2046c08f84b296b32d646be8fa0a047027425a50218a06129a7e7ce6917d63f3a80fc50519cd21ce4398d16a03b09ac6c94f719ee2285a7b5c5031ed52a0631e8a80a037364c1df86e714a122b62728619115940663d386b09b270efc37b81ab057e02ec6c98d3aa02f0f7c7f54db194b2314c0ce804d0765304e0dd82d51b62304a80ac7590e093836706889ca02719642f08e68a02326a44a389bf14061724493500f85be2262202c2dd080940367748168955716d45554c839352251c64189be9f273e4c383500b88be118c30250099446284430e89c0a00f08f411c8606a00b16642cd8704a007279c4b3898117be24a2800c3dd1b893b167628b869fff288c4a48c1114213d964ea8f6513cd3ff62cf87049ff7274c50184dd13c930f64d58c3d12913fe67f58af3076a181a7fbca0f094a0e6c4df4033806600d43044ebf941e28844bf89471d7e25927fac9d51fe727044b3894912522a6c5084ff19c5e2842351c6090c0a090c3514fef8c6a06e43044cd58b6a3352202c70b080a07da7f6c2d518253fae3048d7d0c093fa630384610c11298616f8a609fcf115c2d74fe58b76194a7f1c61917153eae7d58a0e9d8f3b1c5044fe193ca274c50789bf12ca251c493848715353f7e0098c529aeb0b8c0b18d749fbb0a340278fdb82360dea7ecc50919ce191c3824fd7943e3b044b34d9984c636627eac3bf03563b527e9c5e5044217821a8c9e5142e26fc493894706a225fa7e8c2e518653f3e5078a171f1e28827cdc25706663e6a223c4470cf13f364b2897f04c625944bf89271f970ae45cf4fc985c21d8c321870699a713ec6694f9d81920b5c7ce8bf49f8b262c7e289a09f8f1fbc7e14fc592ea111449d4fc3932a26a44a3844512fd3f063218fb49f7f1b5c366823d02c93b264e989271d9225945078947137e3ef63758a9a9f771d5c5144bcf819e2f3a60dc8eb01a2306a7dccfb9135a13ac4894fb989d213bc48a4fb782ae249a105c415082610f410548599316271c4d0891b12b20bec42c4fb585ca2c727d9c63f05ba3de27d8c9f913fe26cc44b89fc96b32d647074faf85aa334a792c99713aa28144b382651e493d467a88a15127e188c4db4fad85aa305a7d5ca1d12ca26a45108e2f128d3ea616a8c1c9f4f3e9c4ea4f2982f63ca27d3cbeb143228445028a2313823d8450f45e9832e17a27d2c0951a153e8e0cb85e29f4308f40fb4f9f89f63daa7cecaf3055900c6018803305593e6e1bc811d86ea04740b34f99915e0f227cbc763050136be4a48daf12513e563828f9385c61432431c2e310c5396e0cc8e5a9f231d3c5fb4f8f92fe287433e89a91ede251a7c6c67d14392c662438b189f17012c024867894b701240cd8a5a9f1318fc7a24d158c2e34527c3c32b049a0d6a7c1c4731f053e164bf8dab137d3e0e65b86b89f0327046d58980915b0efc45648078d66201c1ae415382a6164253ec4dd1a5a29f46304c95992a120a5dac67d08e628d430b8bb49eff142c797c6451e5d36a63208da89efb141c31e870e9aeb14246ba4f7b88ce163a7bcc1991e9207260fc81f5047207227bbc8751a753dd6308865b0cfa13742438bd117160f0c446889310d61e8c43084810b9e09cc6a8801a9ee72e345cb8ef69ee33b5c4f24f6f8c2230444398b9c818321141c680c0982b0b8460a4f6d942219a450f4f6b8c8a1c127b4c9ab10b224a27b3c6d500df01bc3674f65971e24a27b1c929171a26027b0c67d15553d7e1728c169adf19146b74f3f8e2a265279dca291e4f1d5c3218f3a9ddb19042858c04888311041054d998de63662772c6f3012e14bc25141138dde044a207c4dd081d2d763798b5c8b9313bc2e44d0584c634126e5c00f1e4d36ee3098dca89ef18646dd422385b613da032c06504452ef63098bbc8227187408947c18dee1f0276bc6f71dd9103e243840e96bb1bec5ae4c098a163022523c6df148d3b5637d8ee495a33a2c5684af78c2a2bda2e4c74b0b91336e2748cda9a0b1bcc6824ed38df23b5a115c61104553ade75b8c449ceb1bdc76a48298c3e20a26f2c1ab1bc9354e2978d5296971bc45a54cbb8c3632ea42cc6f310b136fe3778dbe8fc31bdc3f04dcb8dee3b4a5cec6f917392f8e3778be29b771be473a4a9b89da2a6a0d4c5bb035134ee37c8d3a9a5b13ac6964bfd8a4636ea3b3c7671b952dd61318b74888b1be45fe422384461112771c4891c5137be2718dee9ad70d3c79f475f8ebe3b8a29bc53709610b261648b30920712bc6b540658446240a031c06300ca0d727aec6690bc53d6e0a785908efb0bec3be4f5994323b3c30c8948875b1cc41d6800285eb0bd44bc4f579386266c48a8ef712dd3c967928a109557196c5554f558dae30b412e49cf939e2582611cc2313853d4e3a78a288877178421d838a9ea33d4430d861712853d464dd861912653d3e3b28aae9e9b0b647a5cd2714513d260c98d689e8f1d4c5144d05812a0ae46824f4583320b746b44f438a120b7c3874f4185ca1c3a79fcf31057a242a79ec19314b13cee17287069e730b7c4314a5f94be165a79bc911064a243279ac2e510c531163b285091889)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc256ec76315b9054e2938152999327d4501852313a5293e7dc89b309da246a203c40700d10c1e3b583070f151fae5ef84e50fd640e21b1c6350e0d07c616b8cc9188202a42828d970e1607940f882a906c6293c07e4c3f810e22725eaccc901521ccc00183ab09712c9631a8c12953b1bbc5804a4f9de64032526cf0f094915c60a1857084b327544c384a4804707dc0fa82590045275e4e989e513ea148c59243278f920c9c25147c98912121c4eb41e183c21822193c52313e90366124832701b118a631485e080f301e451180a9010e252450f8481142216d432d861f0bbe403c7ac8f111451177e508898713aa2c44742876c8903142416f8a2315663d6461f81198eb228a203cc9ab144602a40438949143e3a7403c8997144e046450884811cba177a240d00f1b563d6203cca271d3a02a472b8a05130e279c4d58a2313aa021c4a48a1f120a23a439189f71722148c3e48a110dde16d432d861f09461db4240883310722a441ca8b11107e1ff4522885b201e2f0c2e78d511caa01e400d47c981521c8c4d5808712923ce42efc9d5140a27dc2918b911cae279c51189c10bbe33341c68f2110b9177e5118623140a27544fb8b910a461f2474141198152395c502898713ce2754043890511d2171437785b50cb6187c3b68b11201e286472e8e5517223dd2042c45b08c616ba017c02f0a060ebc451402f815601244e08a4d1252293c4d58a9d1ab6260415e8ce30522396c0c98949007212cc29085411bb214d408c8a0517aa13bc0ab88a3075217742ef802f0e0a02143b480b301c61eb43d8885d0b22165c2a78b9108ce134406583b71bca286470e8e13200e1b42671c04b19c5356e05582cf160e0a3c14685dd024a12e254ec0ab00962a744c082cf051a338e0018a28953b2f5472e8a9c97ab02ac024804b0e9228a400185411ab52a7627f8a0509322ce427a84db149e26ac52689290156012c4fb8b91091e2eec51485210006356c380828c949f0b645274a5f8cd628a2526c16900d228ee05582df0a0a37b407e43a18cea178402e823d07421b3233ac5e1185a1b5c1d0c409189d083e15d81ab149a2e720e7ca19071a17142bd834f039e17942f3860f0c72196433a86691eda288c74e8f1b1716223443b84f713020b3c6b341cf869e15ec1c6871513ee28642e28905118605ec0e785e10cb219ac28f86691eda288c74e810b1e36095430c8a5f17162234445889510ee22043c184f711ce3f947c0841b083e24a41d08857102a083c02341cf82f60d3c2bd87151432183c31e86391382288c74e847304aa073c4ea84910b0e2ed451d858d0b2e153c0ab8929153a13f462c87cd13020aec6714a3b8c72288c1a7857b1d3a18f44e0860f10be2f2451d8d16976b15ec4f38b9119b5073e31c8a2304aa18f44e08473069e15ec74e860f03361c5450c85411abe279c5c884e3077e28ec0e74a9d869e15ec74e8a231c6e13f44ea85871736153c2688c5909a60edc4c080b30576379252fc2550c461d2c2e285e10cb23db45bc8bb5111a279c3e88b151b4624a23e4c2550c461d2c2bd86270bca17840bd865916f2223444987d110c2368c5cd8929162a2e422c3c9d50943148c6f540fb839601a424889c113aa1f2436c86df0e2a1d2c513862308e603ec42e885f10422f2452f40fb88e61d2c2bd8b9b0b2e2e440a4815712520b7c5d784fd130203f407d8ab30576021c0598a19094206ac2c347c993821d2c51389490c4601a423984910f92165c0ab892905be155c5e4882314bf345c1f8867b076e2b1450c8a3b8e263c6a3e5c48913ed1f264ea885d106e127c2448e5d13ed155e42f883913aa128424f8597010e261c0a48d9c892327044ea84db09da13a45138929140a0b7c54e44699cba0b7416a898105ca0b8415989f708d2281480a8a2888d32754244870507831d244b38263135624a44ea88e9118615ec0ab85231dc613ac5148e9b153220f454887570aaa1fa43c1885b14462f547c38a3b14bd06c606f84690b2901460d887c90f961dbc02884910aae0f0425f4df18c4e3fa46f8502d907e18241db8a50962327545888a109e3f274c30786270c6639947349037141e3c7c4df4f578c56325a6dec635170534764ca8dbd2059308e4e1898512de308c7ab86fb1a3941163df84c49f8b1fe473e487390e62e72312c6250c093ae64d189b71a2e24fa758c38d0941043e0878a3098933ac46244e619d72398269fcfc513f5326e4ba8cff053531264e3899b12a630bc48a4ad78bc23f4c223486d8f1e1e2c3b98d3f017a08ca1d6c199075a22d22c0c2530cbe1aca21ac58115ae1acc3588435196d0d5e17d8265064e07f464d8c48821f043c1ab448197c621b424040c5945a06ec61c80c5079530e60dd8c389a7f1e543b580bd1a7d3e0e4c8832512f528de4e38a3713f133fe4c58975064a26822acc55919fd38062378f8286af380465b877105fa0d5a821c6271fd51e6e014879aa0831d34510503f85ae2262814c5b517251e9e3d38b7896471bec3f7884305322c8c6554bfb97f6262a31bc637205140f64fe89f912b21ea449d4fb19f62271a29cc1bb0a7140ee3148fd2a073055c15e88c4a06f28742da8a0ea06b313c36841918322178a16dc2db1bcd40ce5108947171626a2818ca21143a34dc507445588da11525fdc97517f6) (ReplayFast.packedGroup 6 0x29fc2008147201e28a412cc715033f24a44cb8e5313562e4461e89e6828f051c16f816b96d628a20a3c09f0a1a3464514409f801218b453f87611e862a947998b830e0a1c1c26d850709fe0acc0a38011002633c41db819f0a6e303c14187170e2a1c4c639802f02d6308c32c86730e5a3504043809f0a86270458889811252287c5088bc104b209ac2da88ae8a87276c49b8971135e31ac37786211d1914de3b0862d0d1e181c0e28241019640143a34401930e1c6c01742838c5a1d8438284ff154a3a6431687610e0a13fc7998b83028e004c67883b71e86136c55280090a0e08864df8927128e25fc4e989e5141e0d1c01c8a510c4232b41fb419f828e18b43b08b8300261c1c382800905060a1c0cf866704421b3c36b868f0b3e0f3e39a8a28828f18b43b087050a0e2e0c5528a7f020e051c6d0862d0ec23ccc5c18a7f154a1c142838cf1020f0f7c703805d020d051e316876117063ccc0a38cf0805f00bc3e489c2828f18b430286090d1e1a446be81470c5a1d8438284ff14fe3d0c5c18707001e05ac5144347937e0e6c50741cd87361db20b5c16b05220c5c001847b1f7d05ae142815b815e048c39a41478d1e18b43b0870509fe136c7998aa51e8629fc35f8a290e2e2b8c2a1815b0b5a153c4d5898113ce261c4948f73132d027e4c68983125e26442da839b0c421db2004c09f0c4a1a3c004819314be17b204fc09f0c5a00240c985e51f122d1c0098a7f0e0a0ff452c8ab71c0e0f7c083c6911c35027e00481930bda19ac7a9400981020022017c7c916090026004862d14fe3ccc5c18705013e0e241e783d90bca1784336810709fe313c0658e1b0d1e00ba083c0090c5a2e0c799809f0712178433581070c0e04263478a28820f00243168b831e66027c1e78b1f0e0a2d0c28683890bc219ac0e286030482032c8028747145100263168f89001202047998705013e0424281850707fa258c08341099c0e0f7c06581c51fd1041e3168f8901023ccc04f8705163e00242868401019607145958a288197401c59f409f99de1892040c74f1f75002631680331652020404f8feb001235f41ea9007019619ac5528f531ecd032e36886cf0ec2313a04fc62d16523e2452d8a7f00b2032c0b285450212027c64c8c4f1c2d0206316803314fe181c304868f0d26384c0658a750212027c33783470101027e083809e8213159427c84d2810318b42f083d516522c547c48a5b14fe313c7df8757010214dc0e64081819613d438084cb0766012c0b58147021202021a3c3470bd31c5c51445d59b5a03922a2c0cb0c06071472081450fa514de2f68b2903260a1c019813f1fd600241ea8693200e40d209fc0cb027e134a169c643151d06c65e683e500b63772028c1ab077a1a0c2fc40219c121ca40d880211f6a38243a684f50e160b543ac8a8f0eb61d241698d5f071a1c5c38989ab140a284449489671302287c4cb815716be0144402434989aa13440a185d48363008470484f503620ec41d4834917de0fa40cb818d009e028447543e98e4e178a1a4c5410e5e3e8a111ca771bb906c60108e091abe150439785e8806b288c4d58a0512ce26044cb8c7316ea2b6c3b8403189ea355a010ce090eb21d6c3a682d309ea18fc32286ff0c6a008411180310192316c5968bcd08be228c29b8ccf0aea2ebc1a481eb055d00c630787590e9a1d2401885411abe0e343898a23140a28444e08a1912ce287c2398f1b0de2196c80c8b9480631d34737860f0eb21d2427a803109a2153c3898a23140a28444e08a1912ce1bc42d98473143e3c6c32d86b1111a224c435887710c223042f8838d07d214846af4031809a212c01840219c120084018c7291abd008631a8e090dfe191431f8bcd1966008401885410e663aba018c4f51c121d343ad86450dfe18d45e680cd019e00d4268875917de02ac01880031d5e013a018c3a71cba1c5c018857503660174603403587120f9401a805d03661c5c1a540218c8a18d45e6863f196603340d88c651096012c2a2802117dd06c627a86450c6a2f3470487590eb61d343a482d30a9e06c439484b2836302cc0438a23135628144e0892912ce13bc23982c302ae06c25e6c4f51799382627a8f6b156e1c2480f863f0c6a0b7416a8d57846632cc5e6cbcd14b932ce27a85d514ef016c0a183e518c917566ee80d1096600442a281a085a7190c3ab8ab6846712d4169807f0022297472c84d483d302ec37d84e51a550146511865b0b6a0acc51382d51302098c0e589290de2171442187ef0f6221ac48288e911862e542ea85cd1432060430790091ed6140c3ac8a0503d2279c60780bb09ca40e405f829d0466022402841e99aae29dc279807f019632cc2ba8b4508c607a47044d878a0a408a332c6651b0d3bce25280951e7624a2742ca1f1c3b1c4c5144ded912e108a6f2c9ab05f628a46cec717132d0da65d7836917e9365e4c08a191cde06ac6c74d67903a20fc6f74d5b8efe368a6a8c4ff202900be017819b009d338e3ab83a11eaa1cd4383821903da0dac0b24c3d9ee62602331c5e10dfa1cd20bfc713143e1c5c4cb8495092e1bac37386dd0ff221a448288e91186174c2e686610cc6196c51187570e0a190c4a4818702fe006c4b380ff15d22bb44d58c7305fe0bca3b8c9ab05f630bc61e8f7f1251093e59d824f0122)) (q (ReplayFast.packedGroup 6 0x34344904e8d8de6268c4b589a50df2321e2dd8c869d0b25f450a8a1b1a1b098c37c8d0c880f1d2c2034e5b92c2242c4ac89cf129e101c4a84e598de628dc13183c91dca29b448889191226248c48f892111da231c2aa874b0df2185c1c3888b1c01392650289ab1d3a288c203c473080d28de37984a3093e025451b8f5f1235339e7cf84db19ce293a643c2631f31195e27f8ad50966321c050c0a100a513361318fca887728644d58981129211144cb44278bc20b3c7a48199084a347c0cd8b071e66034c02984cd07161c9c32b8f53087510961678d1f00b2050478b433189fa1c0c27a8da50c4e397437e8dcb1b3e3c6468f805303361774266838b0666109419b8330884b31e4187837886673ba40b343318662387c1998427084a382c39280031fb938461b08e1096b3383c02c8b5892c713544b184d095ab376456a49d18bc617840cd83b1009d26f6055853f0965249649289d109da26f270bc88f0d6d384e24489f483c307bc0f04d3180fe34c25f6c14517d901563ad8aae80a7014c02a40578e3228a202ac05700aa0032704c09509da061c15b8263173e2a343bb4b8185c613f43874af78ec6146c4c08a1909761d8c4948e0913aa2ce455b801517022ba43848639138200c44a4896704660acc5088e79007206ac1c6818715ed38264c0826b1cde2864502876309d639744fb84890a4638244b38bf31b36270450886ef1e553826291848904d61bcc7cc85bb1d09381e2848a709bb710044f38f650f2e3d8a6d0c5b50e3224824c7c98f134625e477b891e93b7245c49b89af13862a6c4ed4d7d8ea60a02603d0410e0d1cae507861f128d1ca62b5856d07aa18dc00640798e221c5c3898deb13ce289c16f8b170e921d5c3ac87290e56288c5028d73051a27546038078875712c425983ab0156013a3aac7550ac61d1a6b3cee900d51f263e485a6961f19ac587453982ea0712280c0a90a0210c21dac341068614e40064033987200cc0dd8a2d076a05041564d578ada15ac0064d398dee34e23edc0290056363c46642038c7e349a081c7db0ede040c1014d4d8ac609d43a884f9200237143828709087e17f431a82e706ca1d1a694c48f0f8129ee311877f104615dc53d83f69a330b64678c7650e1d33be3a8870499db13e480a4cb986860032659c7590d823ff2656c2d9153d323e7ac8a2298e30e6c4894c6b859e0a32633c2cf1301313e2728bba988f123c28c4c1589ca123c5dd4c079cb63dfc50889c10dde11cc20744f389ea0f5431984f317f32d141054bcf92f6225c4bb4b979b4631c4345440782ae13bc2cb41eb962a13f447582cd019207ac20384d6972b26d432d89b88f2719f47f143298a46122454c40898202052c194855d01723f143c9407d84ca123c08180b50112311c03e87e6959f099456745b7829216da5bac7b50f7e038c26181490a9e10fa5a3c18717552cfe2a88bba95bb06ac15b82630176406c5cb8d8e802b140c56e400d802a1c440064b2d8fde20141ad4b2b8e422872582c4b508862fba572c71d13292b6e3168acd980a28a22a6c1250a99297e105845b082926461a38cb913e914c62988bf884bb3d9c12e8e1a930f27043a689be80df032c803869300dd258e26781431fd5041632f8104925f36f45088ba712c624bc494496398da2702497c4eb0a461bbc2448b41073611cc24f883910461a2c4a440d988da04a416780d88ccf0e6c31084eb08e62b9444b40fd89ea0b7c51d80a90cce03e407e875b19d923ae16f8baf17ea04e4806462b958a08fe6ed8608806728b41ed81bb0c563fa461c8dd50066303411f8bce915f26044f389d5125226ac4cb84e11ee50f861f0805b168a22b62d385af0f93047c035477188fe358c6334649938213bc511847302ae183c50c89490c920b1c33780390d1617bc4f388270a42148c3db89d5191e0392399c53d073e353439a46d185aa30ca343c41d0d0e194235fc7650a0e3052348cbef096a0ec42a546738a4625fc010896e8ce31c444bf466f9ace22b22f7c2550c2e11cc01c81570b2e217442f87d110422f242bb83f90bde3452333c5051476397471b8d730bf3110c2a54587958a0f6c64c862718f605d40f18db084bb097402681648b0b01242a545459df226922a1c175070511564d488a508a904a60948537859e11b65b5902714510e0e44e807f1c190a167898011115504a6094816b9f220b740b541298a42027c3168a7f02520a141c1871b204e1d3c6028df705660b7c55b84db08ab249c4a38a03135225fc4fa89bf13ca055c0f4803901762b321c1c1290a4228a4142c0090c5a29fc5b58d190eae140c0a38317050a1cb40018fbf087a12da0a3c7570e6a19cc5718671015612dc6a08013034104a604f81470252161c514428390421a2a108c9d502a3148c4fb4147813e0a0c094c71b0e22332206cc1471452346427d84db16d60acc00487170e2a18b458a809f14fe26ac502892913aa055c06c88e9120a252450889f7167a270458886ef091200e424f8833107220f43fe8a4510461edc34583f701ca05442c2846d076e022c28b81290706287c00d8d2881b327dc06c86ef142103662448c73118623a44828949132e2cf44e08b110072127c41c883d15221dfc41187b70f06216c345815101b208447248454828f17a40a34283813e28120a3c09f0c5a) (ReplayFast.packedGroup 6 0x19ac2f085e30e2e1cd418d8ce30766087c1c481e31c411a4e3ab86390e0e1c1433585e105021a4c56386fd0cea2d0c1b580250e692c3e37983a18e22259a0b2c3a104320592513c7110006289a52dc3b71da5000e587866b1b361d5c31c870514b6000c33a83a102c91d7629085188cbf1b6c32f81fb0ca5000e3ae836f1f7e1cd423d80028ecf095410746938c5a19ac2f18757050229fc7e48767154a34f434985390e45087e316866b0bc6178470387571a7a2a9404f8b6b05ce1c8c0e08db1033a0e2410f82190c4a1cd465986d69417159c5054cbf98a61c1c1738c690c5636c41ec8e76997b0b3c7404cb58c46345a625c2df0a122aca618c7111cc92fd627d8c4a97c31b1c1bd4bb5986227525b8ce8b1cca2cde31c8f329607101c0ab85110b292ae63ad8484953f1c444ea406d86ee0dec11d806c94fb18d47da4a5f997e101a505c56900192826141885c90af41143de47eb8026310a3bac50319151c8e7f48609188639dc7ef46838026003c78485ff0bc5198e5a88a271cba27dc2918a050bba28a2166ca05093239744fb852305ae26ac50c89e71caa2e441668a1100be27042858f7f105636a438587490ed201e400f42cd8a460b5c14a8f811bde210c42e8cfb144618e47dd870680f328144ea8e5d13ee148c4d58a19059a279c5c880791bde017c4218a1110ba18e467d8a2280f327042858078859b0b5c5fa82cd160607aa2eec7591e15176e38a89f709121d6c25d8683140a1c4c3ba8717143e27044cb84850e46183c31c86271446395450c83bf1dfe259c16c831119ee0a2c2ee85db03360dbc3314723929212ec24c8e8913821c1c5578281188a0acc4b38981166e303c4948039012a02ec75e80e11a161eb40d1902c8d071c544fb85510af612ec24c875b0e26287c34189c1090a252437e8a190b7637bc1df861b108a3a0c43c8c191a76260237ec6271f262a12341c71513ee154426e8523097612643ad863d10c62abc1408ddb12cd182e09c8137056111363088683089a1ac22efca491739155e1358cb516e1143e247848913ca2adc4e94469949e2fcc7294125814e049425940f98a0a0b7c05480f8880b0f748058c64873b0b8c54f43958d4e15ec4d58e9d1a2d0bb64a48717132e24a41308715055b26ac12a815709d61a9c2bd8e9d13ee2e442c8885b10ca20343c18bc310ae0bb46f9425988021c5c2bd825884c3259c353857b04c2270400e8633201e13ec1ea804114be1812130c96709321a9c2bd8e9d07ce11cc274826105be2c5431a862700d2284458886ef0aae29146f6426189d211cc1f386a70af63a744d580431252101c42e885f106e1f444108bc904c228443778b891bd509864b389ab0d4e189c0f289491eae0b740cc867703f2401c13041e584aa188c5ee8659172d06564b384990d4e15ec74e89ab1b7a252412a8195174e31b47dc89291382101c239862310ba217c3e8882117922c4c34586b902f62c4433d8c7a832b259c38b84990af610040ca89c10c6631a47998258832b36f40a8c949011b37a431189ab04aa279c24386a70af63a7423985510a462ff442d885f101a2f2435c8bdd1452145c3268422806b05445da401d8c8a02344ea85030e1600744b3808d13aa37e44c086450a061c143ad89ab056a1d5c3a48021181e279c18282e5125202ec38b8034811b191400e8967060a281424c808d05aa0b941708469130224a44d584fb012a279c60787eb017631cc53e87231721023638a8cd30c8a00741828b9103ca34944d5401d8c8a0b74383801d2042275200ec75905ba334c04682dd19a6279c3ac8a0509ba121c24c875b13561d5c51187490e2e19140ca8e5d143227dc2918f7f125222bc0ab83ad0b22284442e86ef0c2220dc00e849e83cb0d3c72e8cd30c8a0c147bf89f7140a148c4b389e7093224a42708eaf1bb61d246b88e9c832b22646698717115e00fe236900f0c8a2ae470a81bb1af605040ca834b1a460914202860a803b0e6c3ab874d0bd6288c2d9874d0eb61d6424c8749138219141568cd31caa20dc244849903ca128c1ca801d007e23a43d180770ee609c46ce42ad8e0211a201fc837091212640f284a3010e24141ce838d003a210c435850f19a6279c25f83b7007e142c4948eaf051e024c0bd8be10f1d00fe3228faf082600fc7b141e58c8a136c72b846919a5044e377826b1e5501fe31a86430c7e01fc38984bb09fe3974017850909b6044c25d8e51141626d4503891d141225dc1df8a3501763482089c4ff1cba15ec30787171dca1c444ea89810dde079445c88f713e227b478d811283cb2fac4cb8a19144609ac78d8d2880ff13fc28486fd05ba136c38882ad1af6079403f89c0855b18d425d863f09fe1c44321860f05ba0ab40f2828f010e1c4c5f581ef9446284450f865b0bbd01fe25d81ef0c6a3974017863f0c1e1c5c16e8e8118f229d40ca80b302820dbc1a580d300ba01fc2bc828d1c22338423384bb1caa28645888cbc83df0b7418882c9051607bc0f283751a6229d2772c711138104663a881189d4f334c0214987935627dc511892909120b0c77183c11522260442d82d5080e334c4c34d1b87922a4442d8cd71d4d2e6e48d890b1246244448c89130de61d2c2448b9b10c21c4c686479792b2276448d8b8f0f2e346a757c9f709123a6a686c90d123e))) (q (q (ReplayFast.packedGroup 6 0x3ec4d481e5032a251c16e81991ef207e4454821b1169065618d8a170c2e397458a8927032a28a43ea830910c2280c664840683cb03ec0468057162a010c18d86a70532251c73881e485330b740cc8f5703f2087445441e5976a023407d89a9137e015c58a892709da0c6c35382990612280c7398cc908e6101c42e885f0fa220845e481e4861313e46774299811a28a207dc08d1e9a015e0468bb5137e0c6c353860f0c4e18fc50b894701f6249c02b8a2906120b6467c875317b6280c198847312fe06ac14c84f7084f1c6450e4299857e00e427686df0db221ec43e87b515061f5c3fa868b03ba0a6424e8247064628ac0724309811a18fc4a38627142e183c4d481950f9a299c046860f176a189c50b863f128e26a40ca87d50f6a1f3451e8927058e28a401c84ed120222fc18d86a70db20c241678dcb1b4a014c68f837d01661c6407080e3143a3b6c045814b14820ef462b4309811a251c18d897f1f8613dc5954195924e0b1c01c831b162615dc0bd81a3035632f44bf4057976a02344df80fb124e13b431f89470c4e285c18d86a70dbe1b7436d86d913ca364c1df897f059e369468f80b3098a211443c80571d2903ee5da808d0c4e39744fa863f128e285c30789bf06361b6c36c80fb13ca137c1df8195108a210c43c885d0bee34ec51481a312fe298463c8a0319920cdc67d89a8832b39744fa8a171a7228a45308a0281f718fc0348627011a26fc18d80fb032a0c244bf842718ba28a2213c2f9174e1d2431f89470c4e285c4d48c3b0e422652184c4fd174e0b7c5d780c906d216744754195974e0b7c0ca836911d6073e3a88a28832b285c18d8a1d0cfa2e9c3a4894712fe065427b830910ee26a4514888d14c232d450140fb811a03ec09fc71d145103ee31f8069011a251c3138e5d142e183c07d813e832b28744a38a17063625fc27b8a2910fa31743fa8fc2827f0c6c50e867d05be1b6c392828b14c231740bd88eb13521d9c4bf40fb80ae023638b808d032a03ec313863f039e01a45d3875b0eb21d3447587130c9103ee0ca808d06361a9c58a804300aa04fc16780fb033222d418b88a881f71a4c72e813f1e661d34167808d00aa065458a8ced1ad2372c213838d140a0c6c5da89f70a46252407d89aa8d2704fc799874d011a0154349413f811a01540ca8b15027e1c1c3a687310d271c5434948a9833233aa349cced0d262812398c08d162a065402a813f0e0e1d3402187170e263ecc3244195811a1c5c18d86a70c7a3ce423f8ced05b2358c16782dd032a1d3410587131eb20c6a366cbf909a1082e27d863d174a0f5464c845b041504fe38a808d039e12045da8ced149e1c5c38981950e021d3416e82b306361b7c36c86490c560f6c71283dd14b21c9c14385e1027e0e342ba84d301661a4c4d0891b136624ec64d803914f61fc2349c31b176a1bcc4fb852304c1065604681cf0e0a13ec389871505ba33b438b87110c92281418d8bb50de627dc29181948c930c6c3538f511d9d12060098f3c875b1c4474e42599a7e292474341cf8c4e18fc0e782cf0e260b64307871706361c4476741cf811a33d412c863f0c7a189c307831b0db61c4438981cf06220a2c0bd8929143227044a4898100720afc78d8b9d03562c6a0e7c7111cba0c6c35381ce84b3023472e863f06361a9c388825915da0cc40e7ce9d0c7e18f431381ce82b70a240ad42598e22189c72e863f0c7a0c6c35387490eb6073e494894913ee28144d581cf0c9105462f98eb8811b0234052c71113cd0236240831b176a1bcc1d68627014a0b3c6098f331a4a1d34502808d09420bb2046c62718263ccc3a68949059e349414a808d1f0102961d6848106362ed4349875b0e9a281412c82df1e7227040a881991eae147c39880a48d270eb431384810e2e1b7438a8b1f155e1c440cf46838e962eea1d6c48106361a9c5da83ad0d061c4c3888717140a176c6478f5f04b11a0e72e87490eb61d345028a19006a096479c89c0875b3974240831b0d4e1a0c31f81991f5a0eb47ae874d0c52270430b8a188d072ed434187110bb51a0e14a8e5d09021c5c18d8bb50d061d243a68997140a25244fb8a19006a148c7c082ad12511a0e2408e5d06361a9c3898f330c1e18f4388862997223a0a240c71706361a9c5da87590e221c4c7c4894913ce287c2ed8481135624a412a82c70c5228647ac8619059e3c446cf89c102f628d401c8a4b03bd18a64d582c7176a138418d86df0c4e34f479989c1130231cc01c80bb19be1fc43f98a7b0f6a17b624e80e088fb18fc5c1431b86360ff651083b38e22288a18dc31b07650f861888ae30d8e3f6c14643b3976a1bbc732871114210c6e18d8a251d16002431c83b307fa1d846f08f7d08fa141c7a182d91ac60f821fece8b144a18e453f83fd12fe280c1d98e8b144a002472e89f5142e1b7c36c89a914521d3c7768f9117e6249c452894713ca06ac2b5c0bb115207a21fece8b144a18e47a98f32876728947a989bf1d1628940048a170c721b7c36d8b7112fe2c7c49380431f66251c01c861b1b260afc4f28aa51b3628a41d987f10e3a3f0a1d9c1ab0efe21e40ee8b9d048e19ec7b3856b0e3a362a18dca270635078631c85ed0c522bbc69e840907fa19d4366860903c20864341819c86372c3c5da421f8d261d5c31c87070e0a) (ReplayFast.packedGroup 6 0x1d5c5d487110e2a00bc320862d000609d4018867593ce123c4fb466b97d620b232ec0030e222844017862d0e22286432e802f0c8618b43888717087519763888967005e183c32186410e22270433586f10fe221e43bf87ed10d216cc498896b035634ec0c382b70cba076a335c7ed15ce00bc32186410e222704335892d09e21c5c4b4466b8e2200bc321860f1292198637887f110f21dfc3f688690b6606ac69d81871c9619761f78c928b3f137c2d98d5c849f259c5088997135625245678a1883db26d44a889831266266456789b6833f167c4b9402f80061d5c38887150e0a136c01784f509fe14145c8819f1ae22fdc0f6419f8e2a1c443ab8705005e13d427f8b910a0a136c3838717033e0b3c16c89f713ce123c124c997125230f44d5419f8e2a1c443ab8705005e13d427f8b910a0a136c3838003033e0b440f6c7130e2e1c446f589671422279c50f899712522604378848f2051067e3ab8705005e141427f850309ea136c38880030492067c36d81ec84931c4437081ed94221c4c38b87111bd6270446188e9120a259c50289e7143e265c49489ab12921884044803902ae13c45a581870fca1f9c330877f10461ed46d183bb0492093c518419f8e261c5c3888deb12ce28444f38a1f132e087c4d58949091e16d46d9402f8eae1c1426d87070e22000c017850905be13f42858f2713aa067638987111bd6281429181ec805f1d5c38284db0e0e0acc38987170e2a1c44001819f005e0b3c5fb82d913aa03644fb865d131a06744bb465d81b231cc02b89c1132e24a458889811292286413dc03917790676244826b033900be3ab8705005e067c38b87150e22000c13d836a8b3f27ac4d8893912ae246470489c484f71c1426d8ac71ae22fc413d436f92ae12244a9427b92ce265c0f089ab05f609ea017c19f0eae1c1c15987170e2a1c44001802f06de259c4f3821f125227545888ff519522b1c6f2440993b625521b7c19f0eae1c1428687070e220b3c04f8bf705b23b0a0cfc7570e0a1c1c38b87150e2213ec684802f1722067c16782d9115d067e3ab8d090e0e0acc38b87150e22000c0cf8deb12ce2844502821f125225241b789d4833f342438284fb158e35c40cf436f830e0ca21b5c00309f21c44792427b80ae259c4ea8b111ed22a5c779424598fe256a0cfc02f033d087e4cb826512cd08666d7896683db252450889d5143e2cf466a41e18f9627520cece6f17d6015c37687f5087500964a58977125a061c378827a800718e43ab8705048a136c10f86390cd6178c10c817b0bc20e343ab87150e261c4438b80030e0e0acc0f6819d02ca004c16882e306d62fc439a85210952015c01284fb03c22e44607802f06de167c791840912be16ec4ae459f80ae26144e1896f1cbe2d9a204ca990f2e25d21b7c057122a248448f85bb1e45091610f86390cd6178c10c85e10eae13fc1b7873500061c1c0f6836b033a3efc0098e4e843f19ac31c87570dae1b3c10f80590d2e091412185e10bc62d240bd871700061c1c38282b30cea2a9427f85090b3e015c727873500220be418a80d3056231cc5f8896704f61f7c51e9002843f19ac3ab8639185a1b3c36b87130bc21c4400187050d4a102433a84ff0b3e087a0b2c67502ca178a324c4fb0c660f5451c846312c517b627d8c6d0c660f543b4873d0e16135c7118e05018e0b9a2cec951112e254a08fc43f0096047c6e3435f94f22522189c0591f350c1e1558ad9026e0cca12dc25b06dd09e60b18d551c05096e189825a84cf1cd41af86d284af095c722418984ce06241838278893b31c448a43a198f2353c53a42eb84aa055c36d867d0f26201c445889511021e0c32982eb1be508fe11f860486371e0420341e582ae0af452f41cf8aa21a0a087ccfb111e32d207dc3250fe21fbc5e4880516f22d8c32e810e80af2ccc02b8bb50dde284402b8c30811b32045e94057976a1bcc02b83a11d15015e02b8f39011a015c31e81cf01f60c2451440fb80ae18f40e784fb0e0a1d24046847f059e25fc5da82d913520acc07d8041124e251c18d86a70dbe1b6c36c8a0304161b342758157142e39741db8619035633242fb887510f621f454888610fae1fd42cb8577053a119c06d8eb10ee1073e0468bb5124e03ec4a380570c7a0c6c35386d913ca13840e789a903ca280c7398157093a3ccc3b4871b13ea275c2a8885d10ca210c3c18c611c5637ca24ec31b0d4e39cc5da8a031352249c4f284e10dba25fc514871b13ea332459f41e5811a015c31e850719de28a20e7c08d00ae18f47a640fb80ae18f47a240579f120234738849d0e9207945da808d137e03ec4f284df00ae120418d86dd0db227d40e78c4b140633242a88cfd10ba210c25f8d2b076e02cc3158ac50fa61cfc51441cf811a12744df81e501f6279402b8481124e167458381cf0a1916765da894700720c6c31184df0dba1b644bf862b01760afc1db84c5108a212441187b70bda0fda24ecbb5011a251c0f289bf01f6279426f805709020c6c36e8f330e0e2c7c557897f0c560acc49389a9076e02ec5288039108a212453d87b70bd9079604680fb13ca015c4df86df0db6285c0f28f3312fe2c7c49380431b263ecc4a341e5976a39744fa8a1706361d245148751140633240cac55119b503ee02b808d137e0c6c3538b150086)) (q (ReplayFast.packedGroup 6 0xbf417f8837101a1e0c24f835b1f0e0e5c0178cb70aa6145a091c0030c7e33b41d641178fce2a8408b8f3f015d045e00180e90e223cb2031cae710060bec0318c5f0fce29b455087df0f0a1f8c02b8c2f132637f41ac82f1118e24640ad8921049a094c0aa81ff0a461fec2a9839281d3015c4cd89531d26261417d8c4915d62f9a066c3d5004218fc1ed8a5903323ed467681bb03c60d8c692874d0e2a02944d540af931226144878ee3129902964c08d6b03c227dc1e08a04809338cc76540318e2226aa017c41d0f19000e017862d0e22286438a80310eae02bc544812309ea13fc3888b91005e1c5c38980030092136c0528641138218b45f58967132e28443168e5502c61efc5aa89e6809300c405782d10eae2a2438a802f0c86000c164814706220f8439a8b7d059a01246c48a751bae03a406640af806202bc3ab811709761c440ce8b3915d9067638b87570062045c3dc8711015e00bc320862d0c86183c00189d509ea08cc1c6871314222fac4a4819d030e259a0cec9ab12ce265c2788a8d1cd9045e38b80af153e00bc31681170e22395208bc711022d058e37882650f79045e001802f0c8618b4052811702c6093a0b9c91d121205cc567890a82c71d5c0188c41014a1c54017862d0c86183c00182cf15da227c26d84ff0e221c4c1d08e5517222fac0d18a1913ce05861df8cc316a9045e01786411dc900c608b8123005e190c001864100d215cc0184117822e00c405780a50e2a00bc320862d0c86000c7478e5102c2015c4e489ad138a24d44b789c30b660efc69d887510f61efc6f789c70e2e1c4c3628bf10cd505863ab8ba8822f00bc3168116806300bc31681170e22260401787110c8227043888717005e18b400187130c8600c40b041478eae00bc3208003028d05865f5894913ce265c80e8928806300bc316800302461c4438b86410c86183c27a80310875048e0578a9e822f1c4450c40f19b262552057c0a5005e1904321800309321c440788ff5024602bc08b802f0c82190c03487571d1e058c1718d750a123adc12d814304f1048e388802f0c5a02bc08b8717132e2bdc0178643015e1c4438b860f0e2618b424c80570c822dda078c711005e18b40578e6f022e126402b80a500061d5c38b82d90e260c441f08beb0e6a0a342908ae9010e136c25188330f42265c1358980815f045c24c8715005e190c001875715120b440b080490246067418882c905163ba40788ea9015d06760b081170eae2a2426d8499005e19043218003033a00bc38b81170eae2a2424c86410c861ee41b5412382c200bc00181170eae2a2426d84990c82190c0918311062a126408b802f0c86000c09183110e2202943208ff482471d5c017811705a2099c12b81611512126438a86410c5a190c39a837706f60cd436586c3001a0d8409185490872097c2868dcb015d097e0b0811705a21d5c54487110e2a00bc320862d0c863a3c074856f1a3e1194009825e86c3045c3ab802f02c22a2426d871109320294320864300060b247f983159d1e0672133c72d17c1058608b82d1005e1d5c1338ae30e5a1b1c0b042678eae045c54482d1059a13e42ee87110e2a00bc31686430e6a0c5423d836104ae33841a5833504ce15e21a5c2ab05520d2c455436186e20d840af8e6705560aa4121c0d304860d2e00781c6859b168412d41178e22045a13dc3250aad045e017864113821c544fb84990cba198c1cd871700ae0294017862d0c86183c0018757059a045c13d82cf15da367c6e584db09f205ec706817514ea31e4067834b0e262fac5808b510ba61cb4291886f18fa246c49d8a8308ce1a2a13dc117059a126432e866307361c5c01786410c5a190c3ab8c7308d213e44c087090566015c24889491432265c13d892888d31c5c63982cd0932198c1cd8057005e18b4321875708d226ac4a48a19132e24a44c088a504f5045e166865d0cc600bc320862d0c86183c24c89e7129228644948ec31a6a16cc167881f1b3e21a408b42cd89321974331871700ae029438a802f0c5a1d5c5d38e55059a1b145c889e7130228644cb826b0b3d1b163ab86a58a122c5a166c02f0c5a1d5c32e8ba70e2e3c2c16646638006284232ec499014a00bc320864300061d5c32e86630f723fd2331c65d0932029401786410c5a190c307800312ce28444a48a191d123fd458881870b66198a052c715014a1c440f0468393da12244e544ab936212244d6417f9272122449a415b922a122448c4049809a01242a4875e819b0b241f0815b1801029638a80cd0e2202943ab8a8909ea19d2066c757014a310401786410c5a12ac27a8aed04662f3406680cf02fe14f41cf87331b9e1b120bfc4ab005e18b43208757014a310427a8aed04662f34059838d0e120acc38887150c86183c00189c1142227dc4d58949125205fc50284ef02ae00e43d780e289571c543888674814b00bc320864300d2000c25580a50ae715cc688865c8ae71d5c5d3865c814b00bc320862d0006183c321871709561c5434980a50e2213d421dc349076e10ec3f888790ae50d2626884d50692050c6ee84b489571c5401786410c5a190c001875717521a0c349803112aa051e16c8ae906220a34255814680631d5c5d4802f0c8218b400184f517ae00c2349c6eb0dce123c4d88939123225cc6c989ec8d07) (q (ReplayFast.packedGroup 6 0x2c4472642618942098212fc9d5143e097c511426785aa343a12fca051252270450886671291001650f896714462844002894884b70f6c30242578b2a2edc5c642538c46095432d87a70f51093e7bf8fd8849b000c1d942378e9621ca0fbc63918090796075843e80cf24a456489491fea0b14313828114b205ec033419d95923fd20c5c63f1c7d019e50289d513ee24a4033898082b73ee402b83c9093e127448e4147924e274c07489be82470334042c08508b61f2208bc0cd027210fa085c10b12223e84485410b82160b1416189308217253c163892a81d325944a38a9b141d033621f811f00d502de3828b5b0e1102960528837015f249c50183c913a5029642e8071944226a44938a03080e26fa033c263065101264b0859d12b500662398255196a22343e88821172d004631f8fb50032004438980488023004c0088cd309f60f3416a84d109aa050c60d404980422a7c00180210c7e33b47da8ab90062397400c8f8900920df40528a4f00ce1bac0ad848906de12ac4f888b911ae23dc4cf89e9012a11cc30b874b0cfa055c16180710a5a14bc05787b30fca217c6968b9f0b2a02cc0bd854f184a1792057c67d0c2e122437185bb179221e44428b270b0229041de878b063e12340b8842080e3055c3a58473080e2bc442e885f0f622c9c1f780e480cf18fc7da802119da293c55c8003006239747c480a50092015c0388067016e02bc49189190cfa148c08b8fad17363bd42a98e58815f3b8c057899e816f273c4b08d4b12ae254429184730c2e396c24f885f071a2f2461340af82ae3b8c04a82c313e226c4252874b0cfa11cc30b838d0bca17840bd86590d6222343d887e310ee03945cf83ef0dca2eb2033c0710006008431f8ced1f6a2ae40188e5d00323e2402480a50b76293c02b89ff1236268445389b312b202541618617094a0e342f285e102f6196403387e510f22214328841907160edc5d68a050df21d347d6897480e3000c010863f19da3ed455c80311cba3e2402480a50b76072c2e28833107a21fc3f4807113fe246c4d088bb11f227a445389590586019c0bd85e30cb2147c7f28651041a05bc0c587c70216106c3c7406792b22e7c38b806680e32a4442d883d0f6e20e45e4863f1f6a00846768a4f1572000c0188e5d1f120294024807113e222e446b88f7133e24644d889570e9619f4696815708e6185c2038d150b2a11bc593852f08a204c465b40719522216c55080310c7e3ed47c480210006397455c8ced00ae148c72d80711a1a03347d640719572000c018863f1f6a3e24548885b19da148c72d8aa10042397402b80e91f5a3a3474284071dc901264d1891f13da28544e589fb0d0626dc0248523015d006601080030062397455c863f1f6a33b40388019026a1c4c05b89a3123e27b450a89cb0d0625740248523152203a442d8f9f080e26da05bc031003204d403880211cba18fc7da871100ae39bc4c089d513ee24a40f08a1f12ce148c643401980e200840018e5d157218fc7da8ced00ae12ec7d682d50da21d3466984db00321b8c59c89f7125227042918e4910ba20dc77184a312ce021c74b40199f5a1d340188a1900321c4c16a8cd31f5a1d3436880710346000c72e8ab90c7e3ed467684bb167227dc49489c11446287c29186171c922b7c52040718c7e33b40388fad0e9a2812038c63f19da00840188ab913f600640d18fb5026a25d437c871712ea2564131806310b22ab45fd4019804200c472e8ab90c7e3ed467680570e2e01c409a801917e227ec42c89c713d225d437c87df09121e842dd83a280e33ed400182d519a6010c0fb8e0f047606f46ea80528033000c0188e5d157218fc7da8135024601c402980b7003225f44b58973121a252c4b686731dc602be41a840680e3008431f818d016e296200cc63f1f6a2ae4018813500c61c5c0918021000639746768071016e1c4c052801902f62962031cd6b1e62253a00ccbf1003224444a78329133d00665f880af149e1d2c00c80630fce1b8c37c8aa1009102be4f8892306522582031ca4f17e2015c0ce880500321f7c3f38aa1015e0c9473080630b760dbc3d0401997e2015c0a38b9f0031067602b88370fc602bc0a3832518c6006600c8950826b18fc7da8fb305ba3a9a091c021153d045e72e80e98a46008400180cd8e9a261a05bcf9f0e9a0072052c003143615144fe892113de257c76884eb0a463b8c548885b143e165c3a68f9f046d012648f89ed13f638a44ae40318e2e2ae431f8fb519da008400180b70c122b147f78a2d14a619240218713053200c402484d9019a014c52c8e4103c6381438a80a506c50336584805b0e221a8a05bc0cd0c7e0f745e58fb507aa010c0018b5905aa0acc01083db14b206640bd8ced0e262fc407480b7149e246c4d0898b10b233fc4ac89fd012a1f7c3f382fb0f0a2a8417882f303f607fc50289b311b223e445d80570e361d344f48489146e1294294838f01fd02de00180210c7e33b47da83d507b629640bd8199019a0f745e5804316b20acc16a80e917e21c4c02b8fb90246045c77e8147173e25844a8871500332fc45cf894d12960c94239815712ae148c00c85970aaa02dc09a8864828f2434485877d121d00662398bf100ae00640ab8b9f06de23c4465894d1296255c4af85230b2e079442e885b10ca) (ReplayFast.packedGroup 6 0x26a4132809505f619a43f2827c85631424388892700e61a9c2d5811f0e3213e427f840100ae141c26d87510a9e15a450585670e8210a45c9897f056237d2214c6e10dd240dc78f8d85208640bc2148dc31cee25fc6298f73028f0b644d4407387261c640018a1d00e6051c0d4c003142d051e3a8868f0e421d1c3168599019501ce00185ab023e13e427f840100ae141c28484db0ea21c6c2bd86f70b7612f414a877d028e0acc16782d1135225941328ee705f61f7c40e827d035201cc30d89be80e717ac02b806100e626fa0d4c919012a2712039c5bb0dee1e7443c81a90f7a1efc22983f5105a0efc5aa865710ae1574039879a828f17ac08f875109f213fc2848507097a1df40e5800308021e0431c814718f21f4c2a18d9e8f031d44383477d8cba000c4a345fb85aa251a25ec5bb0dee000c200805709b612f43b887bd0dda17ec3df87f50e0625fc3be8909000e24ca3bec0030b563f245c189a9064a3a823b8c5ab17e209ac7c8892c8bf71bdc2f587bd0f7e0bd42a787470cf61c1c30786430f8224ca25ec5bb0dee17ac00185ab0802015c25e85fb035609ac3de879d0f7e21e417a854f0e8e19ec383860f1cc517ee001897e897b16ec37b85eb0802015c159877105b22fc43de879d0dda1efc43c87f505ea153c3a3867b12fe1bdc0d584bd0bf51dc60e585eb06a109ee0d5827a823f13e4605406b8ea21c2467786471fb2047c21f82e100d50ac616b81c3056232823b3c5070c8a33ba3afc4f914d51d5e31a8af8862718b43b182d106260cdc55d82a90696071c3a380d30d8634ba32bc03910ea195a261c48f0aba02e4261473f8aca35e211ac5f7046a17c2399c4f505ae0b3c119473189ea2f5a396c53b17dd017e4e98ba70d4a27942348cc900bd1c8650587468de71d6469e403385aa00ca377c2d119e11b3627d8c6d07aa1d94366804105c2343a375c5092029110620384138cd2217a1e9c6270a060ebc209841707a6110236bc4ff158100de0bd803685d3280428282e88dab403c06a41cf891e073a369c2cf055229d40a08dd08d9f0b3c0e086ce840f3c546ec8725031e081c0bc46cf855229d40a080d28d9712c41c68039137a12cc644808708ce1b1e40080e08d8b13fc67b8d5f137a3224343c43d0ac11a0e3118bdc8ce72ec44384669858e00e43bf8a7b18a23602333c49900ae12946d680e08caf06a432b40b189fa02c20cac5230329198e31c8a6e8cc3105c20984570883110457e465d8e9e35c232bc4e7077e123c37b881f108213142ad80b9086516ae4a28996873b142c1ce459b8ea23f6222cc5050e15016e056805b08b216aa253c56309a10ffe27d8309154e158c3a88dc507fe100c25a85af026e3772134c4fb094e01046368ba50c660f54366859b1b89029e134808f04fd0276053851f0bc20ec41d4809d009d14d62f189d1033602ac25985470a6a1c92158cdd3056102760c8809c8ac302b422b856109a119562d981608bab17542514651940611cc51046498df621b2315c74b1c0117be7398c8281630e8c05842219d3208822f6c5b31f1d0f3637883cc807f37e401f433199f20cc22d4c6f31f310bd625d82f484af139412b41618dee0582226c5b30899043e3a5810e8abf1d2c2af45a38c2e19522d0c5b31edd0dbe377836e8b3f188433040518df201422cec5b51ec1103e377840e8a6714cc512418b8026062a2bcc5bb0d0d15ce3778b888ab31be456e40d98df61562068c74b1969028e0b580d880a7028c029409d813a014a007c00f01a1034e00780d28a9328842a489468a5b24943ff852c8adf0b1c672455f858e17ba2a4cb13137d15162918f5a8a7f25944e989e512fe2d7449345338e921214739452f8aa211cc26785948a5b3ee452789c6899f280c7db89a889571d4c54444a196f62e2c4cc449d8c7a1dd21a8c3511351073e27281ce85eb394417a8eb509862d5405d891288731c6421c448d8a7e195a23dc86100e111be452891112620afc4b5446993ca280c2a889f488cb268c4ce8911126225ac7ea899888a316a438085ac8877139c7b944398cd228a211dc37b04760dda214c013037e37c211dc23b1c150e9e1d3838a849b093451040b181920b5c0348dcb11d602c208ac3bf091e03f637c85bb070e3dda06ac0a905be01a451d80d501f234441d88cc7022a0a3a07cc0fd174d035607c82df0a0a2ecc09b8d871c6e0352210c0c917990f8613185b3056e18545a342e980f60ebc39782e90a3d0f3613181870f750cbe313879f150a3d7c3138c770a0a2c7c65f832f0e450f0628586330e1d0ef63a6870481fb0b7c27e8d7301fa168c5d943b380260f6c31543ad8c6631b457a8cef0e9a17b21d1c2d709fa316451783ad11420e8a1d6c4fd145e0f7462c81451f390e8e71284cf18190e860a28ff887271c44510437d8e3239a21b8c63306b10dbe291839b0c422d3a100c02106c1011e40788150fb21e543b580470402155424b8ca486d702a466e43638a6613fc2af8fb5151e10a21b0c4f5156e1c2c170876880471fac011406380c624344a582c312d50d6e28282e51a1d0d663248af4863f181c0f386d4862b39a4507903713a6249c5108e9913ca25944df834709c2025430e876c85ff0bb450242fd935628144a489e313810b366078a1f132e10044c0826b04f3288c02b90091422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4450e8751002e01cc5448d3d14e230dc03f87191cd226a42da871d0b5625948158b4b137501ce039867080ff005c677863514f101ce61b80170ea201cc67787090c6a24ac1598719002e33bc31a89410b6a29c44a1865b0e3624e446488ef11661d4469e89330c1e1c2414a871d0b561bc403f89370df6123c42387a10f7a321449a88670f8a0e341c883990b9e2efc0c080ff01b60c8c3a3854f0eba12c206dc6fb0dda1f740988e7d12120b8c4984073852a01cc5f28c0b00ff1d4469e801714e21c245538563200207946a6407397ca1c4437d8719186e005c38d8cef14e2183c4fa8e69091e40dc1e6406186720cec0068a0b002e11e41b38bda802f1c4403f80170ea2036c6de87190e3a16ac039832309f213fc20080570a123c1c0a3833700c2273448a896f126a27242da826b057e04c2030c751002e01cc0a383390676003434e80db05b20cdc03f85071b7a13e427f850909b60184043828f0a72047c3064061802e036c04f85070ea236f403f8b350e3213e427f840100ae136c0304147802e036c04f85070ea236f403f871909f213fc200850909b6051c16786cf113a021c59a805713a601867fb8839148a40dc03041478ea2136c27c84ff0a12141c039871d002e036c6de807f04420edc0a3819f1cf60d14579869f0c19067e03980590e06005c3a880db1b7a142427f819f0e86183429c828b051e048447a419f8e86341a0a3c11f0e86181208fc3b7044101fe00b80db013e1c6438e80730a0e13fc27c87511b0a189c38882cf05b208fc73d8ff9074201fc73b813915ae114206dc01700e6141c28484ff09f21d4406d83410686003434e87110eae3f846c282a31795036e06d80170e3a16ac039832309f213fc20080570a12047c347862d204e181c15981a3028e243448b891d1b421bec2ab4147823e000c4bf8073002e047c316868f0c0e090430283b7204e0acc00180db0e3a2fc438c85ab064613e427f840100ae141c28484db0ea21c6c0a38ac918460d140cf8323067e34144f2419f92aa091405d84bc828f067c0a382bf057224aa0a3c4090176015c7638cdf02621fb43f982450b6a17045488ae714da272447d88db127a2e3c18184cd093614a424941318df6290a08fc0db0e3213e427f85070a121c4418a40db802e1c74039832309f213fc28385090ea23614313871101b639ec17380e900fe14fa074c6270d1e0cb456281e31cee179206dc62706722b240a3407f969202b200bc4f918161c44039801706820d0c0068a0b0ea21c6419b871d09f213fc20085070a12136c38d807f01b611e434a8e1b0c1e18e43818beb13a626fc4938a0f01d22a746b383210a9a16b206dc5ab08023d444e98a17135226fc4938a1d14423a544a386f7077e3bfc43e825512ca1f5c7948da280ff3eb416a865d1d9a2fac02b88690e0e183c4e98061868e39aa00bc71d00e60c8c27c84ff0a0e14243a8801700c21fb4420871112fe01fc23e8ea080ff100403f89331212001c49f407f8b5609ac6a482bf124d018633882b1002e1c742d58073064613e427f840100ae141c28487510e3209ac728882d0b76047c490884901761fd414d8061057e12144a040619dee2f7c232847d129d005e27c8e510e3a16ac27f840100ae141c2848017136a281c4bb891d077e09ac52880611081005e03f800312fe15ec26d84f909fe1424283807306461c742d5807f0352005c728840100ae09ac030c7190cd5005e00186a708021fb440f884110ea1c6408f8017122625b477b826b1332337c7e482bf1265005e72883f505ea16cc02b83bf0c26131411a806108a604c43cc84330f1225fc1df826b01fa294400b407f89f2394438e85ab00e60c8c27f840100ae141c2848751045e036c4db89cb123e25e430e839b017609ac0d787ed131e2f7c14d895d057e2abc49f871900fe2fac7348c84835f015c3358713142d036e27c85090a0e13fc02b84010e3a16ac1178e5109b636e42d983ef01b609ac416871d0b561c6c26d84f909fe142428384011ca2015c1178db907de036c13582f50b6601cc19187ed103e21d4030845307e222dc4d689b11226157405d87bd10ae0a8455083c31dca06bc0458ff687e328d438c811e81b716cc4b7896d121a0e6c1df84c50852207c43a83f107ee36ec06d86ab039910a64348bcf0e2625fa1f7c5b309f2394427f80570a0e136c420884510d2208c43c83ef12de25b41cd83bf1b760fc435585cc87df210438e85ab09f213fc200805711e508be7288a1512fa08bc2d9826b1b1908be11789e080e71c74039438799e6242c15f894a828f10dc391411f93722484003897a80e701cc35385ab023e1c6427c84ff0802015c28384db028e0fbc37b87111d2a28744df887510f60e1c1df87bf04ca09ac26289651b0625fa1f7c14705631c4450b414780e61a9c2d5811f0e3213e427f840100ae141c28484db0ea21c444df89d3124e0ac43a3869d085225fc37d826b01763c7c38382b3097a40dc1f78609076e39dc52885e5108221240bd8ae70fea3f3477b814687df1c1c159892712fe02ec37d89d3137e068c301829d0fda1fcc54887bf14a208fc4b28ad1012a0fbc685423f9b7a120411f44bd8df61bb442b87f5076e3082214c4290e0e17fc1544429924e274c2d5805709b60acc38182d5059e0b442fd80e912ca) (ReplayFast.packedGroup 6 0x6ac13189b9077e269445e88ff11be16ac7c182fb088a3b4c3f687f10db616f42df8ae70ff221e46588a5705e239d40288103020208c2022c71913be001c3a880251e1625c400b8cef0c7e24dc54289dd0e120b8c331824d056613dc4f2887d0e2e1fd404c40258ea2005c0038cef0c7a2a1433180250e2212ac38c804500c23aec3a88017008a16bc2338751002e001c3318cef0c7a0114030802509561c4431f8a85023e26fc4f28947142e25fc65d892680c3158c2688fe7087d011638e80250e32005c00384ab0e2233dc677863f0c7a1d443848a8506ca057c030874700d613442698461008901ae5f88a1d137e27944a38a1712fe249c2dd8d9280c3005c003802509561c64388875119de18f454286630a9e158c26340258e32001c00b8cef0c7a1d445428663004a158c38e806101fa1a8409140618ac6001c00b8cef0c7a1d44331873f1b8a033422b88ac804b00940308007002e33bc31f863d0c1e1d4454286630e3601ac4d38999133e267473f89a5122224c433e83bf091e1bdc43d803909ce2f443df8cc10a9e2944233896b115a016435083430e4101ae003801719de18fc53c8c0b000e005c677863d00d61c444df406b80d601fe38e85aa80d70184003801719de18fc31e8751150a047c0358be515da1c441a8406b81b60efc3a88017000e198c677860f0c7a18fc0358a3510fa1f5c43d87b50cfa1bdc1328db70e22249c2a48d6d0072139c13b854f198216dc59d406b802e001c331839280c300942dd80da804b1d4400b8007150a0ac2003c751000e01fc0358a6100c2005c67b869d013e1c4438e85ab0e120b741598aed004a26fc08f8947135227944bf892700721bec27380bb1dee2dd43f9407f80d61d4400b870905ba33bc5768cf700c20094003864700061a345f5871d1ee101ae0308025000e005c3a8871d0e221d04677807f00d61a5c34a86430d7a1b04361800d0b4e16bc0ae815f016e0c7430581c702ee05d41128dd91fc101ae03f8751002e1c2467780070e821c64030859b0c8e1a84170808500d501fe3a880170e1233bc003874100c21a3c34f869d0bfe18d421f800d0c1605740af82e680c3009400b875100c233dc38e871913e612ac5f8871102e62792039c9a912fe285c4a385b300e5018601280070cf630dc00b87510e361c6438e871119de34244f987670b56183c5f5806115da26a44bf8a17128e01ce2ef844480c3279403f8146804b005c2b1807307a2158c00b84d300e61d9c18486330ea2005c00380250e12183c2b18c3700c2003434d871117d637141db84030b5e03ac4568cf9095639e41ff8be512fe3aac50b8947124e29a44e940738ea2005c0038309004a158c039869f0d3a2a9c76c800c80e71d4400b8007061200942b18dc508c201ac030c7190d4100962b186970d2a1b0400685af026e134a003c0170ea21c740038cf714c22bb403080250ac61d1c6e280fd1b16134c04f8f04808b3c0c0224025800e1d4400b8aed0ce2001c00b8cf7004a1c444d440259816001c530811f0ea21c742d5801715da018467b8c3719de1c2416e8073004a027c07e854f0e2205064df843b124d047e38d817e80e717ac0d740618ea21c7400b800719ee2bb4677860f0e120b74684863314c20184728807281e31e8c642888d071a104435a40db8e222872039c711142e251c510897f0e323f0c0d58a1d1dbe1fc2030c751002e158c3a38dc509a6100c0a088ac800f01cc00382b0804b06a43234007833e1d4400b870919de047c06d80730e3a16ac61b871b0b66001c68082e10c8e000c0308e790eaa00944bf8e5113ca16cc34981630f3a1efc43c89bf077e294469d8908804b252c4a8890b01e224aa003cc370b66067c00b8cef023e1c742d58007129625444a780250c8624ac76983b7077e129c4aa4025929e067c4a8811f12961c6c4ab80730ea21c742d580171fb2242c07e854f0ac62554247843a800f30dc0cf8751002e33bc08f80db00e61c7438d80250c86093c07e854f0ac6001c0bfc71103022792003ce510de216cc2d5800712da24344b884e71ab9001e2d986f1000e16cc3a880170e120acc60583250de204c408bc711124d001e4cc896b12221be43de87bf000e267207ec7471cf6045a012cc370de2067c3a880170e120acc677811f01b601cc38e85ab0c8e0b9c001817f035e158c2688719076e00944988999134a03f44b540258de20bec01287ed1f850096573866b0df200920bfc71b0ea21c742d581ed002e1c2415986e30912123c0f285630eaa2a9c2688d8b0646039c1f284b511fa05fc4b7899b0b3e26b20f6c9b112e624e44cf859f088907964d78099133a25c42cf8936835f16cc32380031ee1067e3888719002e33bc32087510e120acc307811f01b601cc0b989e50ac61d1c19184d309a202cc1db8a17144228746f1897e82e71d9c00b8cef0c82183c61b871b028f39a45f58e7902e5047e06d80730ea21c7461b80170e361c643888beb1cf233bc3848a891e16183c16a811f06821d1c2a7856313ca051c3208e6902e705cc0c0c48f13e905ce50b86f70f42219c75585ce828f0b544f289f5091e39e45f58a17151216ac37b81730f7a07b427387bf16a9047e505872106860034456847908ee191a06dc7110e3a16ac03fc26512c901ce38e85ab00e609945f240738e32)) (q (ReplayFast.packedGroup 6 0x13bc311803908e607b61fc8a870aed002e0b9814d008a19ec12d83fd0746205c17282df09fa002c38a8ced077a1c145028967135627044a4825314222b1430383dd0b0e07b402c853907d107b62ba800d14ba031e0df80c2801728a44d480070cf6053440b82e505be05cc022825b07fa280c4df8965128e094c5078ac50c0e0f7404280c70016030a0b9ca1d0e22287a0a6c3fd02e61c440a641df8aa230520e3c6f904f5067e4348a91149a174a0afc7170b5504ae4dd89b1137224cc4da89af172a25b44a8848f0255051e4f4893b13fa27e44ba8959091e196c095c5b50df60f32081c4ef08e61bc43d4886f10e22a0c3f4868b02560c040e3404582061c440224103808a1c543078a23143e05cc31a86270c66252450889c10cb616d4081815f0eb21774494819f13aa07845888ff509da0b3c576876d09f2051a0cfc759178e13fc4d58aed0e2e259c5a585aa82bf040c50f8a2302e6189c50885b50cb618cc4e08635129201a4022871513ee183c502847306de27540af892909de04144f38b39151626ac17e8255063622342908c9e820b1544082415f8a0a2a2c4d5817f04a6259a082ca2308e62524340867f120a230c47480d7007217244d5875b05a203f44b387a9030e0b14437887110c21f5c0ef86af04a206ba07ec30701fa0cd41994103943e288c0b98627142216d432d8633138218d44a480450e2a27dc3078981020a1d24357815f140a3a741b789d501f22ea45c889e70cea24a42718039057e07a442287170efe208c2d5810303be172c5c9415f9446041435681730c6627043138a110c6a252450f80450c1e057c4ea8b110302225c00b886f12522a0c276868a820b260450f8a2302e6189c50885b50cb618cc4e086351292011438a860f020a057c4ea81e11622225c43887d70f06060400b84f912523fd467b84ed0e2e26ac3b685ab1b022244043817b1a65060638b82cc82bf01143ac8981143e288c0b98627142216d432d8633138218d44a487150c1e13fc01281810a7a2c2c4f38675181e0f344b380d51252139c05d86ca820b260450f8a2302e6189c50885b50cb618cc4e0863512921a0433f80450e2a27dc48288c311d2183c502847306de275407c8b9113ce19d460784e3079a259c06a89291ec621144218bc910ba04140d740f9938211cc32d894909ea03e44b387a904a621bc4d58a831d1e24a41a4803909de2d8207cc4f5138211cc4a4806901f224a41a4803909de0edc1fc8821111a32b417e40459ce22874022814d0c4e39a431a85eb02be183c33d89f5141e288481b8947137e28a433f8681000e1c7450186510b560dbc4e98d91124e00e427781a910ba22340f286af03da2794234848f040a067c4bf82bf03d22e4c422877f1046077c2e5868a840b251c4b28eab0f520b1433941ed9b22251c27a8e9f095625947558bf1070e2eac3e781de83cb001c5018d91124e13bc2d58947141e240447288bf020a06bc4f284f51d3e12ac73c89651d562fc41c387a9175621c440f87e90d1604ac0e3c303073220620d7c4ef0aa2044464e41a99b22249c0038a03128e283c43588430f52259474f84f513ca067c0f4897e833f0b643a9833715521b3c142874683031d944c084ff004a2ba433a8c0f079a259a022c045143a0534313863502be28840c08a03030b251c4d48a0f137e094c4b24181829a189c0af86350c1e1a04099ca03128e39cc7348069117e24044fa8a0f206e26fc4d4836f08e61a0c4e9888d112622540bf87d1104221843c19011124e36040388df30afa06142938525026638b20bfc2df0a0a28ec1b5417789de157a0b9cf1b1431057e319814c82bb001c25582d1066e1d4c27d874706960aac02e8570829b285c7c68a20828f1b3c61f41238c4e0eca08cc6270bc1040e23986230d1624a2080c995143a27d44f289650b76123c77340fd862208ec14540ef89ea189c31e823281d70a3c0cd8ad30519036e1d7863d0a061982048c0e101c602440a6802e819b11cc504852e813f150418b809e816f02ac18c8d58813f15040cd82910a82066c2a3851f095e179a04cc92d12da03444b5408589fa2a1439c84d280c311cc12b40258232005c27c80851b8a13542b2802500c237743964025810a37142b280070ebe009400b84f91abe332c6e785b11c8e1582042cab7010a13e4426408589f21c2455b8017000e02141c489031096351c0258e47087a32241b683ce810b13e40038025096101ae00b84f9000e046455b87090d8a2bb416e853b1bb214f4323806110960f6c30084b500a60a1c102820680c313e46e284d50aca01466ee8f03034212d200bc4f9002e046458b4017849a13e400b80510c1e01143ac870900d61d646748061000e26ac50889c112ce25240c389d5010a31bc43887e909e23672042c0070cb6108a035c75909f20e7c29e80ef0b621a1c6af40618eca146a00bc01700a333b402240178232005a022c0071451009629e8a28802f001c28d824d09f23f443138f0b0bd2001c51487131eb1001e3a88017000e198c67787090c7a00940228aa701d60182022c017000e1d445428cef0c7a18fc384802505c63c2c02280510e3a0ac42dd87111dad014602280070ea200947858017150a1c64331824d0d4a1c241718cef0c7e18f4307871b13de2504509895f00a21c5c50e405192f6) (ReplayFast.packedGroup 6 0x56c20782db141d052e08f804907fa002c05781470e2239cc38d8061940626fc4bf8469124e133c030409b81760af437d878f0f161e943ca8c91029609bc04d88c482e7138c297411f8016047c0574147815e1c4433d814d001601240a38757080202bc38d83fd1ce6280c0adc9a9137e2874664894708e627944fa846919f6216c42f880d1792145c3268682828f02bc38889bf015e1c445018045015e1c4408b815b028e249a0adc0491351051e33d814d0eae29e41fe84ef08e60534022867b00720b1c060412b858e00e4311815709de11cc3da8a8310c203943458407020b021c5b940c18c4618140a38606815f0124005814d07fa011450f89ab1d3a270450289e708e6138c057812b1292188c06081171252055c01c82c702b63ccc3b4871513ee2e440828595082628420adc3fd13822524311800b13ce138c2398a1f029a011433d896704a628445628723028f0edc0d181ec822f0b5c22c40c187fa270409589490c4601a40578a050016279c271847300923a744d58a1f029a011433d8981181e045c494850502fe1c144b3876904a61c54508867517222b1439183b70266030425f411787fa2814005847302ae045a095c0af1382281400583fd08e6012474e89ab029a19ec1ad892902ae1d5c4c0811783a6279c33a8b9104ad02be4e08a050016279c27183fd08e6012474e814d0cf627540578a290e2a27dc5c8821119fa103c42e8a1110862b1461c83b7181e32aa057ca0500923a7450f800b07fa074c4e089490c4610044f389f71722084467e885b10be20345e485170c9a0bf2024c00b008a012405789d513ce045c2ed8a28822f01140058049015e28a43fb8180815f1d4c7ca8d2680930534022804915960b846928a28809301140a6808d00160ff433d8049158a181c1db81a3015e0acc16882d9022e1c6c3a981331cee117c3a38323025627644ba891b136624ec4f4848f1da904ae388808d0256249a099c5e502ea314a095c753150a136c38d82d905a20acc33d860703462b141db834f025626bc5f4844f02662542095c753150a136c33d8ac5011a302c38d867b0c0e068c1db812b125a24ac49c81338aa230a2095c4730cf6181c0d183b70c4600e41fc881d104e28f43eb81db02f6179473b845f0e221d1c1918ea0822f270450289291292279c4c08c0f12ce11cc2778623007202ec6c7882507f102be02280ae811b0b8c22c40498092045c4944049811a01241af408d966a002c02289c10e362ac46be812a8093002c0228049011a259c02a8a2881f7279c4c08c0f1e01023638d871d0ea62ac46be85ab0e0a2554122895712b2252c04684db0e22123c73c8b928093012461b8a108093011407d87f71afa012450240fb84ea2cd400583fd01f6012438a87111302303c33a8263000903ee50289d90e36051a024c27500722cd40a683fd08e601242f5867b143a28a481b82050d0219fc38e81a90d5e217444681e4809339c44fa400b808a002c0248ab701f31d4c3ad8a28809303ec0a6800b01f20b8c02286cd00920b8416c825f0e223b2207dc14d001603e4171804505a21b3417082d90092001c36b8a11138224a44ea898112ce38244a440f9808a002c057cd251e95012633d8045029a002c02480af1e8e2ada057c67b008a053400580490c0e3d2c16c85868093181c3ad8d2500aa2adc2c3400b829a0ff4022867b00162afc0248c9915662c7426d84f9015e1c54388801113ee26ac4ea89c1140a24a44a48523088102be0a6800b00922acc27c84db008a2c7433d8c990086361455f83fd0ed21c6c66489f5140626a449389d300e226fc244885d088220dc4a380af05322592024c04500162afc58e87070e1613e427d80490e361d3426d8cc900ae274c12089908093002c022870b09f628a438a84fd09f20ff40228a1f135624a45088a05044213e4022814d00162afc1fe89d514520984502400b845e0534022867b01f6002c2c38606801703ec103800701f21c6c1178cc9001605cc0a6867b02660614112804904823ec44e98e1302b50906548885b00e108963948a38830b002c07c82070e36001c11780fb026605cc0a683fd008a010481e818507aa13ec5fc8a38826721bc55089f5140625944938ee313a503ee103800701f21c6c1178e7300160ff40b9867f0d020534022867b05ba03ec1348b35026503ee16e82cf000e1c6c6648ac518f6181c29c824101f61ce4265870481f7181c0d1871d0b56326416e82cf000e0acc3a38701044a134c05980fa845f011455b8207045e08d639c8a5c845f081c0a680450cf6096c38e85ab0c0e068c40b80f9000e39cc00583fd02e619fc34082b301660a9c1178eb3036a03ec4d48231928e25fc192826b052e1fbc4028df3140503ee48d88ed122222c44638913121a242479b826b04aa188c07d8296845f13d4103814d008a19ec12d88170c0e03e4003871b00160ff45f784b50a42110c2a581a11f16178c0f18927044b26a450189bf128e13bc2204207945203e60058173056605341fe80450cf633b457a8225059e0b7438889ab125228144e082071682284407c825e844b1c4433d8045029a002c57a8ced0e2a05cc15983fd12ce26ac4948a05040e2844110c65b0b6a270480484ef04a6252410089d503c2073604a81cc840f004464c8ac51292181c4e083b70346))) (q (q (ReplayFast.packedGroup 6 0xe7407e40a7859e2524502821103c227dc2da8a230cb6015c48288c311d226ac74e8c11111a2224435881b0b9e153c5c8817b03d6367a03cc94914222814241886f10d22a8444583c912520e744d58e9d1ffd01b63078a050932015c51186270c7e18f450c8a291cba25244e081e1042218a423984e900f2259c7eb808b0eb6146c168892900720b141e48095107220f42ea88230fd205241fd830b047601b41c686770bcd022e50282111382252451189ab0162029a03cc60f0c4e18f472e8629140a08440f089c10c7e25245148a1900ae287c51187170b563a444c0808b135601e4053c1771251022e31f8331195901f624c8a1f1446002c72e8a2913ee07843ac814d135601f4307808b0e2e189c31f863d026228644a48c8f138216ec12a85dd1252056c4a4892900720b1c27682550b56126402b8967043e0bec04a8d2916ae279c3f287e709f22f2455087b50d72128c07284670a4205242d8408b8c1e053424c8a1f1446002c508865b0b6a022c4b380a71382061449485dd002e2604607826304f1061627681cc814f002c511814d0116259c50f865b1356126402b8905118623a43198645143225247eb84830582061c2ee886710e224a443f87e9012a34dc053841f08360622045c60f143e1c5c04589c10c6619147888f5881171c5c2d585b50cb61d6424c8057120a230c47483e7112e0e6c248886710de1db443f8aa114aa34dc24f81fb03fe10bc20f852b0f161dac04586a5125104c630789ab0eb2126450f87170c4e18fc31e85ab143225247ac89c104aa1774494813102b70b3c5768d9f09f205ec4f38da314961f82098c949125200e416384ed0932015c48288c311d2259c10f82fb012a2d5c3f287df0fce1dfc3c28aa10f6a360425184a501ca05f40c18529071e0d4c71c407d893207844fb830519da056c38b85ab093205341828ced1d12279c4e089ab0eb2015c50f8a230e0e1bac1598929030201f44c08c73181e3bdc05d81310fe616ec3df8a19098a0edc30286a3047e116c5ae896680fb24a424c8057120a230c4748f331f5a259c4a482fb107601f478682550c462d5c2958529071e1f942498d5a830316ac1358c67043d056e4f38a1f142216d45118759093207844fb805700162704588900903de3a2444b886710de21fc41f8aa11a6e390c375851112523d8c04a8f3312cd05363ac8499143e288c005815b188a2b0c4f385db1422196c0a689c1030a36fc50c415b8eb2126450f8a230016183c0ad8a110cb606744f381810c6a191450c8dbf1381060650f8a110b6a288c32d894903ca26046078181079a141c67b896683cb287c50885b50bba29ac28381ef1fea021c164419d9422287c51184f919f2146c3af870912ce24a44c082e104c62524414800482b7126402b85db0c4e18fc4f38a1919f21d7c7eb414d988a24a42da86bf0a0e252468c870f0c3e259c1688829079a2602005c00b0136001c4f3814d008a19ec72e8a290cea1bac3ac8d510de606140ad89811e661d5c7fa8ac50e4604cc0e083891b6106164ea80550bb606720adc2950136001c514814d0de6270402287590e0e405426d86eb1252354400589e707fa26ac0ad871705ba16ac16689491dee19a43f8415b8136001c4d5800b13ce01140a68a290dd624a405d86fb0eb21c1c15986f3138235444ea896704c62d9417d815e8137002c0248c0b13cd01d61da8fec80930124005814d07fa011472e807501361c4450e8d7d0e2226a4739903f099e052c44d8df9059e37ec4a3896501b6283c815807e8297280c81f892709ca11a402b89d31992275c66c885d10ca259441b87831016021c63582f90ef6251c1da8e148137397403a8049001605341fe8045140a28a45c8801d0fee40fc4d58e9d1252026c4ea821119b20bb204dc045029a1fdc4d58049003a252481f83fd0082287c44d82cf12ce036c508902b02bd01d6024800b008a01d433a8401091e140c1de89f480eb01d4388809b0092002c0a683fd008a287c5028981181e2e4400e8a11129216d432d861f079a259c02a900f0e2e051e49484e50491026e024800b029a0ff40578711140a2754108801d0bb63a7404d8275003f303c38b801e823f32ac4208a91170d026e00e82ff1e72259a03ac67b029a002c02483e7143a22fc472897f13ea11a437d809b0b8a2b141db80af00ae3fec4e98cc9097e2c644208a91101a2e1c28c8517085a01d420f864f186a09b43d540af8a0638c204dc97f0df60ff450e867f0d02002c23489f5140628a4022814d009239a481b80af1136140c5008753013613944938f2f05be3afa04dca0f12fe1bec04d827504c61bc475f882d1efe21046da409b935228043a4889b0566140c24c8a0f1202239445f8a0312ca403c8108d63124e133c4a3872b03d2073c12b825510822124293852508ce21a43db87f50f06026c20b835d04262152057c9f512fe280c4e98cc9015e25948078ab1124e073c4d440af92fe1bec13a8cd11d7e3dfc4934049801602bc38889e5023e012433d804507fa053400580af028e1c44739871b029626a45018a1d137e25fc4fa84690ca2138c37d815b030a2b141db84bf108a05d441186a91856404a0c2c97f0df6283c75f840f06b6274a0bac9f5140621144218bc910ba1a0c67d894706b633220adc9f5137e280c16f845913a6) (ReplayFast.packedGroup 6 0x2a1450c8a811382287c5118981191e13dc43d8b530f7e24a480d8034803b0b746194005802228a450289d5143e288c0058715000a28642dd801f006e252400e80211382279c33a8b910c2e01f201bca1f143216ec38a8a051446002c30c806713ce19d45c88037138201f61df806d89c62f4201bca1f00160e741f38a230c3216ec4d58e9d04aa01b45088f81006e083a036c5050cb632542d0896713022f5457640678a0a28642dd8a231d1e26ac74e806700da01f4508865b192a259c5ea8ba680fb18f41d78abf01e618c2036ce9d1356288c0bf896701b63fc2033c9ab143218640e58505140a270403482371302108462d8baf1146333a00fca1f000a28642dd8715140a2754511800b1252019c4a4801f00fa2ce404689c100da32b401a408d93aa001450c800b14461c5450f85bb1252019c4a4801f00fa2ce4020808d12ce00d406d89ab1d3a3fc2046ca191446252430c8a05143e002c38b8cad0b5626ac74e8f59058e055c583863d1422196c17586b3100e223417c886b1afe2df203ec00b14461c5450f85bb1252019c020894913ee28143378551091e2704281807d12ce1c5c65685ab001624a450284e51446186450f85bb17a20edc37b89ab1d3a051c1638157160e18f4508865b05d61acc40380f111160bbc775407d8a06288c4a48619143e002c06d8a110cb6120c37888691d82222c5458e9d0d65019e00e80211382279c33a8b911aed007e1238929000a286438a89f7140a275450f8a230396095402089ab00fa259c01a866f091e270428180db15162844378801e806b24a44b382c50eb628644ea89e716722adc545898109ee21d443e83e10fea28446cb8a8101de02cc5e640058e2a27dc50289d5120a230c4748a1f1446002c002860f0c6a18cc313894913822844239865b006a1d6c5d4892909de00e40338883111a295469b86b5083e1074123824b04a201f44b382c50f52061c43788710f6a2a0c3eb809107f2076c05983b702e2022c4f38b3909a9022e05c80b5146501f63ad82d906220dd41bd81391a86059a033c9d50eb62ea44948949140a288c43588430f52259c16c8cad01fa2ce40f48980806b281451180050c6627042398627142218d403489490c1e1c544fb8905118623a450f800b13563a741ca82531116224c4b3888110c21c5c0bf8a551a6e16ac49481fb03fa107403e81af13cd001638a8a05143e288c00580051d3a00d433a8201156e2afc4a4808b00ce2c546b1807d125100d674e89ab140a288c01a801d04020d6c4e0804313ce2e44494847302ae095c4c082d50eae2a8c11e9024806b3a745028a23129200d4045c117125226ac03689c10a0638c45838a111c5e259a036c06d135501f64d58a05144613cc4e0806d8c460e5402ac12b112500d64a48e9d13562814511803500aa2afc0338717162a358c639892909e637cc4e0812b1011019e55f84f5129226ac4b382e71c5e0dc450880690246101403380c301ce12cc39781910a81019e27a8a5d0aea04ec04e80f680ab26044a489ab13ee28144f38b91181e01544b38e2f1422019c44d82e905cd019e4b3826313ce26ac4a482bb04aa241446188e913821c8c311839509c6043c0d1888d0a4e14943e887ef1086075c05f8caf02fa060c32440558e2e1b540a34035956e1c144f38b9109b6141438b8248800b1c543ad8281011a2b245578a01156e1c144c089291292259c4f386751722303c26d82631ec6001442487f50e46068c07d4011893201f4502806d1cba07841088a2900221d2474e8281130200d45648aaf1a4a259c15982e304c60864508813100ce1bf201ac1e100ae286400f82e11a49007e4c08a1f144605344a440118932078402b801f1432004400e808b1422015450f8a230cb628644a48619001626ac01a8c9512ce1c5c05385aa8117004400e8949003e1264502821103c2288c04589e70bb600d46d58929055a057a045c01d1432281424c805709f601544d58035160e36ac4b389291d360f242a7883d0f6e34b403cc0b309a500d638b8c8e8023287c00f8a190b7612640f08a0500ae288c00589c11f4e00d430b8011129201544d5808b046e260202ac75b155e1fdc7eb401f8932281410881e1143e288c00580791422007c4e084e901da004402a8949125211044d5875b155e1fdc4b380678246019a076ca0509d211cc24c821103c227dc02b8905118623a44f38b910bb633f44d5885d10b6217c41b8843101a2f24721880b0a2e14641c68397083a043408c865916f61adc1f68cb7025a130202ac9c109d2126402b8a7d1d1e13f44a489ab150a034444688370e4e127c1c68118803f002c5118a1f09320784502821100f2284400e80550262056c2858dab1132007c64c820b07aa03b4351846309ad007e24c801e82b7281410881e100823a6c1058b908263176c1ce86cd13cd01e65028aab138200744a4805512ce1ea4717886f13562a841ce83c91251015600e827500aa403c17f406d83a6287c03e806d142216d4511865b140a126402b800b13ee07845148131129201e41b78981138218cc50c814d9d22057a098c499140a08440f08a1f144601b4508865b0c1e18d43228a191f4e18a44e0882f0e92339a03cc499140a08440f089f7142216d4511865b0c1e25241b789c10c66286403c89670e2e0b3c2d580a70eb6)) (q (ReplayFast.packedGroup 6 0x136c52c862302f6283454381da808b056c00988dd156613e446c8627163a231c55f88d300ae136c23f88d1004e00a40228139107220f441187b70276232c04a80e105720b144668033119104ee00988dd004e00b400488e10c4611cc4648e3d07e504e6291848900262374771849f11960e340048a9511c2188c4644045802623743138abf11a62acc27c88d90a46122458e88c700ae136c23f802b004e01144668139103e209c54887d71dc6127c465838d152a1794464817b057e076a09cc8d90026237455984db141a057a022c01311ba2acc27c88d909b611fc0228a0d08da2382022c01311ba00cc4648627157e234c55984f911b2148c2448b1d118e015c26d80270052207c4138a910f6e3b8c25180511196021c4678b3111c9004e015802d002623540be88e302721b8437c88e9119a001c3dc88d9118e04ec5fa8fad11a22324277861b03021c1c31c88e1141a20745338719008a17d20c0c8e302fa004c46a813b17ea234409c86f9119a3eb4464861b11d2001c46c87b9118e13bc38d88d7004e00a401682cf05a2232c46780510f5e1ecc54888231dc60fdc469838d01de2ada09dc8e302fa004c46a813911d21be446687b9118e001c46c871b11ae1b9437088db0276232430a818105660b3c46581870b060ca43e788d309ea2eaa0c0c13b1192185447188e9000e236438d88d7002623540be8abd0e12234c27d852311a215cc54981908277238c09c88e9000e236438d88d702fa004c46a86f9119a1ee4371802d1ae20b547d488e1157a14b4468847311a6148c5b6413991c604e409d801311aa238c0be81390c1e2adc469802b004e00a45fa87070e0a234415984db09fa186c46388c91f5a11f446688cb04c63e9209cc1390b76237c38c88e88273238c0be801311aa00ac013877910ea21f443487d70302236c0c1819d119204e42c18e4b058a233c5c088c6833b060c3bc818111b621f43fa887b1506238c0be801311aa067460e819111a1067615982d50fb5064600988d511c605f4013802d0321060e3bc818111b621ec541801311aa238c0be8027005a232c0c18f9f05ba23440c8cabd0e12234c26d85888307238c46587790302236c43a886910fa05f400988d50bd623240c188cd059e2bb40c28abd09f605ec4698a6511a1060e0be801311aa238c5d388c70fea00ac01482bf0321060643e87f50fae004c46a88e302fa17ac015802700520604465847d1192060c0ed817b030a23340c8c29d04d606262d5871d11d106165d382cf157a367a0c1c17d002623544718ba7118e11f446482b3058e0afc3838709119e233431c8330830321f43fa887b0f6a238c0be818111a6060c46687db05660adc60b88c88307238c0be801311aa2fd4468802700521ee47d688c7119202542768ee083031fd43eb88e302fa004c46a802b004e2adc55e86390c7e0acc47088c90fb615dc16888ce82fb238c0b3c16711d1004e47488e30026059e3a688e48027238c0b380130277236c308815e802704ec46b848f0dee00a401688e302ee132442487f50f6e210454888e9000e23640b38013004e1c1426d817d1192186430d88e111a23bb46fb88c711a63b8c02888cb1562233a0bec70705663eb45c187db1195059e0b388e482ef15440a6416791c604ec46b848f002600ac014802d02ee1c4c46f85bb02cd05de3a688e882cf2bfc662415f91c2000c472401391c60534016802b0c1e1bdc00988db0bae21ec3df802902be13242a8815a82bf123c0adc8d702771c6c474401391c6183c37b802b005a18e431e88e111a2004c46c84e302762074533883f0bee1b9c1fa401391c618e447080070025053646c8147800e23a209dc8d109c6283209cc13911b6183c2f5802b004e23243238e4b0b060b1446788c7073a239209cc8db0b66183c01580270c82190c46888c91c96160c1628187119e29943b18c8c819718bc0654131849a27944d4846912fe26fc37d865102ea12fa096c55109ca30a2092ca0313ea26a44bf8927039e2792090cd571c75046e2828c5b175e04ec08d410d859e35a207ec763034903ee4808711120903de2f085e3076206340cb848d009d02a617280a9198e35cc72e84b5024a17e2051c0a30ed236f2078c2e1186503ae25784a901d503b623585530b19039e2f08fd30cf102e62aa8544815b16e413887a0814f141c68c409d928e28844b28a1d147e25fa048c4e50b6618543e8884310ee34e469583c3016a022c00d822c811b360403ec12b0fa9019e05480ea80b73ef4245405182ae0b1c071403782863774582403589ea2f643988232803f13d463284d502860142009c6a70025001651480030e260012009ce1d000900461318c1e800b28a450f8a23003e284432d801113aa0014009896709fe1d64382860f0de214f43848717056606042d584310962021c1c688c110e21fa413e827f05f6061c4d582e11291004e00287590022275427f8b170022275400284ff0eb22bb400f8cf70e2e14f451190150e120b747ac89bd09621bcc644843d015a212c0d0805d08b6004c683401f8022275400284ff14521d6438b8a81150a007c2808aed00863ecc67b8c8e803f00444ea800514521d64540853d09fe1c1400f85dd151610c425885d907621cd4090805b1911007e00889d5000a13fc51487590e0a18fc4a48717043e) (ReplayFast.packedGroup 6 0x27944df89270ab22592045c0bb057e0a7a009c01301f6022a048c01301f60242081c0fb0205011e00980fb008d00be07d8013005d053607d8664828f03ec00984928277004c07d86488273004c21a4129802603ec31540ff802603ec65b40d7802603ec07f401b802603ec00d40d381f6004c648400180260002053c0130edd028e07d80130ff501f6009877280e7004c3b54063802603ec518405b802603ec3cc404581f6004c3ca403f81f61e2a019c0fb18ad00c600980fb169900b60398a0e8057001c002402993ea283c4df892713a612241a384ed16a1009e53a8c790686034a011c7070e1213ec323401391c600a4016803111aa009c41f814711b2004c469848709ba0112009c14711b2009c41f801311ba008c468863300622354014802d11d21c6c46b848f02ee130426484e50df6231c08b88cc804f004c46e802311a218cc01888d5004e00a43d6802b119e00cc35f80a70a0e1b5c62288c911961bbc46988c719e6025427080e0806700ac46788330026237401188d10c662364474871b15621d4c46b88cb1402234c77188c705c60f02015c7ad0046234401888d50026237401580290066233437d814711b200fc463900f1196098c15a829d0fe61efc02d84dd11a6059c500405b805234ac0ad403f804e00a40ab82bd09ca038a019c01311ba008c46886330066141c80a88e4806700cc469834f0f5a004c46e802311a218cc01888d5004e00a446c84dd00b6232c80782cf118e0144464807501461c5c01f405b8066234c3d6802311a2004c46e80291a5a40fc46340338f5a004c46e802311a218cc01888d5004e00a46fc81171192231c0a388d909ca0142011c8e902be008c1f3803111aa004c46e8027005200b438d800711ae2364247817709c61304422884910461edc506861d0c46236c464813b02d22b2c46588c7119e0b0c1f54023829a234c01188db0062235402b803302bd0116260817702b500ce1cd84df090e00a40168473178a207c40e8063152220fc24f857f0981008e01188c70066233c171805a8067057c00988dd0046231c313803311b21bac472403380620d3c01988cb11aa234c26f8045119223a400988dd005a00c446a88d309be11cc0138023118e0cbc3a4806307e60e3408c86590af61a9c24383e70e361d34062813080c7208c42f8bfd02b501161f3802b004e095416080628067004c46e8023118e00c446a88d309be0f9c01580270012312c16f88e111b2016c4678033008a232412a80638c4607745438a0c80b7004c46e86271a4a2392022c01311ba008c4638c4b11b2002447086270062235446984df07ce00ac01380331192095415d8623119a2834086882702f61f5c0ec40338c4e0b6a011c3e70062004c46e80d7008600cc15980230c4e2acc6c2850d0ec21d9446782c70586232414c88ca804700cc15983e701ae010c018801311ba236c02288cb05860b1415c88cf1192233431a81bb00450116469839b00660acc01888d509be121c02b801311ba009c016846d00b500ce01888d511a6137c243805707ce004c46e8027005200b401988cf008a236c1cd8667012a232c16c80fd00b7238430e83f7103e207441f83f50dc2067a022c0d711a600c446a801311ba189c02288cb05b23d3c2868ab280670f9c06b80430062235446984df002623740138029069e00cc46d8627008a232c004829911c2232433487b300a20532022c487004e00a404a80e10cce1ebc3d6838d15ce20fc2f283f502f61b945cf403381ae00c446a88d309be121c1f3801311ba009c014839b0cce02544658033119218d454781470a1900ce469839b0062235426f805707ce004c46e802b004e00b431083f7103e209c54887d71d8a15dc09488e08063004c46e802b004e00a4016803111b6059c63688d10066231c02288cf00b6232431082c700c6234c276839b07ee209c3db87d700a215dc46c8a7311c1018e02288cf0066231c02d88c9058e004c46e816718da234401888db0c4200ac01384f515de2384012857700fa236202dc0450066231c00988dd02ce31b4468803111b600ac01380291b7a18d459288cb156e233403188d304c613b41cd80951a161b8c3334045802623740b38ac90066231c00988dd02ce31b4468803111b6009c01688c90c42011426d84f909ea2364469839b00b60fdc465881f05b211b443488e1112e237c38c871f125e235a022c01311ba059c63688d10062236c3108033118e2ba446582c50b061f3c4348045119a0b4455e88d309da02543bb40458062004c46e816718da234446d86210066231c16285830f9a28f43e78187005600a41318e09053a234c3708baa8067004c46e816718da234401888db0056009c01483a309fa2e9c46688cb04c601144648033056e18842c18187119e1f3c5708ba910d21b8453288d2808b18d47a0403382ce2e9c465801311ba0e8c46682b518da234401888db119218842c187cf15ce13c40c4403182fa00c446c875911c900c6022803105a2233c00988dd0746231c01988c90c4e0d644688027005213bc09c805082fb011401882d1119e0b3c465801311ba0e8c46380331192189c1ac88d100522a1455b84db09f2234c46c8d2d02731ecc334815e80630114159801311ba189c015802711ca000c0188ced11c2232409188d902ce31b45428ab711a2)))) (q (q (q (ReplayFast.packedGroup 6 0x15475c406b88de02d436c806b0fe214c2035c6db0db22f2443c815080cb006400b802100ae13d40028e9f0e3a16ac0018007004a2a1439b8739179629740d180b3144211bc4d48231124d00de1118bcc804b001402b8065157a1d2400180250042005c27a80b50e223a7c4a380371441019602b8003004a008400b80b505b2001438889471442053401bc9bf141e249c09589a88043005c001801900ae13d405a86db0db2008401b8f891aca2a3c00f8025142e0edc03281b10962148400287191d3e002c2f8847b10f5019602b84f517de067c25a403780ae008400b80430006006427a8e790c7e03c401b800706c603dc032806b0e4a3e2c56a81971fa6085c10e81f30752031c5e681a101060d3417b40c7880a06d40dc86bb001a02066e48a5c80d718fc21c80f6806f000c02b802109ea39e4078814d0c7e2adc4df8017124e288405a8a0306c213bc239871b0e321ce44fa800b18ca0edc593885f032226a200bc00300ae13d400b8037004205a40548e78806f006402b80d5006e059c73c403780ae00dc6c88004806f015c00c80d50006005c0b3801500ae13d420c8109150a1da439b8121010a031c5e5401592ca28a438e88528007006402b84f5000600547e080d5019239e200ac00300ae13d400a86431599005600180150032015c27a80eb003e0edc56d802b928e25fc05a86db0db2285c0d585f710fa1fd409f8fc2803f015c27a84d5003e00dc268401980ae13d403586d100d200ac040801901d7015c27a80c983ee0012040c0570236146c16b83688033059c02b84f5003212ac51440198056059c50181670102006451040818e32001200cc06b02ce00ac04085210192015c05a8019137e249c27780eb0c4e11044d440eb89de11cc27a8233071a1a2c411885f00e10066005806b02ce00ac04080c9029a015c27a82cf15da2ad4075876905261ce42238c65076e0062064c05709ea1b444a3408182ce015c27a806b0da2251c01581671406015c27a808115da00ac0b387690e7231941db871900160b3c0358d5f160e176455a814d049a006649389bf016a1b6c36c8473007213bc00c8cc11345020602b8d5f071a2fbc043802b02ce13d403586d1016a251c510810b1406020452e80b3137e11cc493803909de1b1a040c1670056280c02b84f500d61b4451089471abe053405a80050e321ce40058ab70bb226a44df8927003313bc00c406b82ce015c27a8e79059e2c1c5768145019e020403589bf0192191c00287390e7606cc0db83d68193015c27a8e79028a03244938a0f14422bb43a480b5164a251c09589a909560012040c05709ea39e40408aec828b134c53a87d309aa05146e041c5801606be36e86db124e285c4df89e508d235820b0c6dd0db6285c4df89e508d205820d2c053084a37420d0ca771799067e221884b003d06765f78d5f010e20c45e640158ec6015c00a8731006a2adc73c83b107523a8a026c4f5003e1c7426a804d0642003c6ee8d4080cf141416f806683371b6c36c8a1512fa250c2ef8efa8327317c0174099813225f20a7c155029e00ba0c8c473160506260268584830f1b7436d8c4c829b28a40038e728257015c50186510256224c3ea8bdd0b8e3602069c9e5141e251c015892712fe02ec4d489f5117e02d436f86dd0db2280c0928469099e13940f4852704ae21044248467089621a43db87f5082e014414e80d3071a07440a685d08307015c27a89e50a0a13fc28186dd0e362ac40c1405d830e015a02cc05d00b2405a0c3c0af0e450606446903281ff03fc40340b5816a2cca0b5ce170b2902d605a81678e220012084c3db041102d65128109016a183c50b816700ae2b345108617191626fa05aca250212285c0b380570a0613d428289bf0086279476e89270c36185c4a38a211f9226a405a8965058605ac4bf8a29178201fe192807e82d7197451440b5816a3eca0b3c0571cf2283c30886130c2a28844df89470a060b4a084ca2500ae042473c8a0f02ce140c4df86210c3a251c0b58a2082cf39e43078d650e562b345104109944a183c0b3810902e3015c5128965030203c455982b3150a1d240b48a2913522894133897f0e36001c38c89f5099e287420f841b0e3a265417d817116bd060e25d80608303015c0b486dd0a0613fc27a89e5030228842998c1314521c6c5658060830328a4074d0270e9e1a3c074862508ae0c7a084c16712ca183c02b89470302140c27a89bf0e46188c0998a210752060c0848ac48307015c2818505124e13d427f84db076e0f7c02e8183038a30647a981068307068c4f281c112fe30a472e84688303183c566894700ae28843118e31137d059e3078057001228840be89470c4626fc281816682fb06646b282dd152a12b4147417192fe26a44ca8325117e1b7c36c880510061fbc3fc853105e20bcc0fd817101ad02d631d82cb1bcd00ce4df88bf0dba1b6c36c8edd19462074533883f0bee131426180b5006505de1a08cb882cf322c02b407d80fa02de02b809f0a3e02dc02b40ab83fa07fc009407d80ae027c25884b7015627442f3819b03260a2402780530e6a112410486c90806169422b83e2807710b401d407384d62b9202dc07d00b500fe039803e82af186c0ab415f808a00fa0adc0fb128d055e1df81ab0176139c15f8a51198a21243748d0281f7) (ReplayFast.packedGroup 6 0x33244a383e71406259445f88631f0a31dc285814d1352098c15b83ad08d227947fd8d530df601541c68e431e46047c419883d070a170c51e883f0ffa1fa405f8517083632c409d405582661cdc6e6404580f60ebc44380db0a0640ec02080f3088e12e201ec2c303960f9c0038a030e36001402b8cc913a613ac2448cd7012a3b8c23485530aaa175441e8cd3007a1e0c16a878712fe3e1c02240538016288438d8005000e259430789bf0c46185c4a38a17004e010c02b8cc913a612240298a7d0149014e38d8005091226fc0038a0309d228843118947004e14cc30b8a1708d227945cc8d1b10ba249c41b80c518060fb40984043800e280c4df84730d4e053438d80050062010c49384cf09de014c23489e502d6123c1238b8500c1014e003871b156e13d43488b6f046900660cc8635151e0a642f2817d081a006201fc08f012e00fa023c82b05a235f46b7831305520aac3508242800304f40008814807719f44738fe508561acc023813c806f18bc34780cb1c3500ce6af803717dd00c6172845880571c64005401d821a05ec04640198316066400e8019008603d46ca40219b5613f43688069023602c200cc1990c7e0b740fa81f904720a646a28b7d039100165ff8004802f3294653815280072ccc0b38057000612742818e79002e3a7c00240178006005c320863300ae127473c9021029a001438c8fcf059e001438e87190006005c320814d0c66015c24e8e792042140c384873b00320eac6ef828b1b1231e47e7401980ae000c24e80170c82001438c8e690016001c38d814d0c66285c73c90210a0602d436d86d9031212c425983a500a6063c145821502f2068c2f988770301005e0018057093a39e481085030e0a2c1c38582df1ac60b6400b837100560edc26a84d1082a2d1439c8143200a15d46ee851d17dd005e02b8003093a39e4281870b05b2358c16f82b30e0a1d245839021159a288473880d28007001438880190042251c4df8057006236444938039000e280c27787531cf21c6c4fa8003016a27944b282c50066306431c897f002e07a4597868f0e4621141db81a31c3100ce0028711003200844a38057006236444938965058a000c4f28e79000e280c38d89f50e3202d436f86d9001606bc313805d1afa068c2b5897e8063001438880190042251c38c8a1d137e001c501871b13ea1c742d5800300622884005814d117e27944b289a905820d5c068810f1116225429388810f06197c0c94031800a008438880191cf218e402b81f70a0a1d3c38382e7000e059433680310e36000c05a8033035d00c6347803080670064002871112ca015c73c81f70a0a249c38e85ab0e3627d400189e51352022431c8021000e1d3c0b2866d0e0e0b9c26d89470e32287420f85c5083a02d424c867b0062285c01986890076204403140318e9e001c5978dc302b2386a010c0050e22006473c80070e3a16ac38d800300ae1b740b48027004219744bf89e508d205044d44021800a1c4400c8e79000e015c0b4863f0e361c64001800b0041009e1708202804339e405a8171035d006600287190e22001c38d8003016a015c00c850500423e44510800b035e2c9431a8dbd0e92060a010c0050e22000c01089e4804b1d3c59b4021804a0b3c02b80190a0a136c0028711000e1c6c00180b5004211b43a78f330c7205840d18a75004e069444e4021800a1c44003871b000611a400287110032015c2828947124e02d4002871900161c6c00387110032015c28289bf09b6061c13a8a17144227d450e841f0042053401840218006015c00c8505004a1b3c167800508322ac45548da70042189c300830d074e3c4a018ca03016a015c24c9011019a1bd4409803a804b001438889bf000a1c444bf8055004a0b6402b80190a0a136c002871d0b561c6438880070e36000c05a86dd0db61b640328a03128e249c15f80390176055c50b80fd0016288473488bf08d227d450e8b8d10822114424880d11022f243db865316f6038c2c5803080cb001455880570032141438c8711000e1c6c00180b51b36189c0e24055800a1c4400189e4804b015c00c850509b6001438880070e36000c22a4019800a1c6438880070e36000c02b8e9f004a006402a8a0313ca26fc271845480ab1b6c1698f891aca002c0a68a21142e280c4f289bf1cd2168a012c0050e321c44003871b000602d402b8aed0e9e1cdc00580250eae07c40d74025859e0014576873b055631e438c874f00161d245838e9f0e22001c38d8003016a015c034817f004a189c0d74025816a10643238a0313ca28844df89471cd2249c0e0860108e6138c2508f13071622341c6828280431b3c5928537059e106402b8ea5081612b4029838b0da60f640e184751c3e0034705813706e5006628280a901a9005e07d8a168007015c27a80190006005c010802502ce249c4df805504660e344bf89470072288405a86db000a001c38c8a03001613bc23983fb103a299c5ce8a1680ab39e402b84f5156a2a1407c82e6804b005c00c805709ea106401280550e261c5c388809f016e01f45f785350c4e00da02ac00300ae13d402a874915d2053202ac021002e000c00c805709ea02d436c8005000e1c6438e8e9f001616ac0328259033601ac02a8083013206ac4a340839f8e223202ac0b500ae247c49f89b71346)) (q (ReplayFast.packedGroup 6 0x5bc7558ab10e3a0b642d58abd01ae11a44f2803f091e213c5c981a912fe17fc6d34049942e1c640058a1d003a001c50189bf0012249c27780310ca2288438d8005108a214442f80710ea62b2c024869d0d3e3bc4025846913ca163c0f4814912fe0b445dc890706ed012e34f8ab71aae17f46324049942e2b2c4a38753141e18740038a030e36001445f871d035216ac4418a551a6e07fc0fd841b083e107406b803f097613d455e8e9f0566040c4b2403f88d2311c4f2402183d2279200eca21137e00240188a0f000e280c49384ef0e36015c664803f13a5002651089bf000e280c38d800913521d4c6c882e300ae33244e984e9003a285c6c2804a803b1c6c0028009135236444e98489137e001c50184e90ea617ac28d84691d5a211443c87191d29002638c8009142e26fc0038a0314421c6c002874b003a274c0ca89e50c2e0d3c50e800b0b7616740108a0e803b26fc5108009142e185c0038a030e36001438c8a1d001616ec00e846913ca3b74247806c803b002450b8719143a16ec00589bf1442185c1a780070ca2280c00e8021803200844a3823712fd007650e85bb0016001c5018a210e961c6c00288bf141e39a4358888d1116224c4358877110221848188a55000639ac531838d041a357c290801d0a9e355c2c98227029d00762828c6518b20edc4bf86f9175900260038a0314420d3c4df800906b600744a38069141e05fc4b28253084d00260038a0314421d2c4df89d30012251c00c8719141e28740058aaa801326fc0038a0313a613a438d8cc900ae28843a58651000a012467d89e507460024025ca0f007f264441c8a45112e109a004c97f137e001c3288a0314421d2c38d8cc913a613a402b80490b2e05540028cfb13ca02e407686230396122445f862700121c640918965143a002c6d88263025205b444688370fc6128c24f8cb1072e0e3c01f4049937e188c002848910ba217c41b8bc9093e26445ee838d0cb20462018ca210032251c4df800714061c6c49384ef006226a426780490c4e0074664844080930b1c0038a03137e13bc51086230ca21c6c0028a170abe19bc2908cc913ca06746af87b3071a31d2018c927144200644a389bf000e280c38d80050ea600c44b28ab100121c7416c8e9f142e16ac33789e50e322af41988a1d00ae274c4bf84891d2100c63a98007140626fc49384ef0032251c01c8a210c46194438d800504ea00c450b866f13ca1c6450e8049156e2af407782d1071a25fc3458b0d09ed01264a382c504ea1d4c0038a030e36001402b8cc913a612247718095013a20f42ea833705a21edc0a480e106f20ddc059821b061e0aba018c019128e0b1413a8753000e280c38d80050c4e00746be89d30dfa1c740918bf114b205ec194401d8032251c4df8a210c46001c328800912ca189c501871b000a00744f2872309c6068c099838d0062249c01c82c50d162074413883f0fae07a42bb897f008735f44d440318c4e007400c80090e4604cc1d480590346001c50189bf13ca138c38d8005091e11a44a38a210c4619444b288bf1b22116408b89a9029a0acc4bf853904aa1bec2f1865916f204c40ba888d11260ee469587d110c202f40eb811118aa051a00ec00912ca189c00c8007156e13d4202875312c626a41db83db0e3a16ac17d801d010a048406181bf0d3e2f2a00ec947137e28843118a03124e13bc2f740098c4e00644a389bf000e280c38d8ab1001226a451086510062019c493803909de0074163845501821cdc55b4031801228843138ab1135200644a389bf000e280c38d80051992274c2748441124e2c544f2810f0e32026a00cc63f00323ed4493803113a6001c38d8cc9004e26a450180051f122594771883d15221fa442d80710cba1c744bf85ab05f6366200cc71b000a00c44e98489137e001c50184e91992009c4d4846913ca0064756884110862a4442e8ccd14423e443a78f5f1e3900664f280070e3611a4002803113a612244df8a0309d2332402b8027135218fc0748719144214cc00c8a1d009233f44b2885d10b6217c66b8d53106e1fbc4068bc9124e300c28b80c5071a10744bf9013009602fc09c4031804e18fc003804f13ca014c0188a9501d21c6408c9013144201247c5804280631c6c002804f13ca123c0038469140626fc31f8031124e13bc013805d1351014e38d8005009e2794247800708d2280c4df863f0062249c277802713520ea4029805d9d5a212442187f510ba01847d6847d00c5014e027863f00620172027c007140626fc31f8031124e13bc01384cf157e2adc27a82dd0e921d3c32880530b2a01c42a7852114ba357c2598b6f0e323e2c0274053800e18fc55b8abf05ba259416a897f0e92009c01884cf135221943c18b5f15c9013e31f8031124e0ec41d480271352001c64b85e312ca06340cb82c3009e02840328abf156e13d45f782d50e9e014c290897f142e2f3403886f9016621743f7871d16fe16aa032c007140626fc49384ef004e26a438d800508d22794247805d1d5a212442187f510ba01847d6806392fe01fc7504061800e280c38d80050e921d3c0b98a2080bb1c6c00289e5091e009c31f800701d2310c510853303760182029c18d0c7e1c2c38281e318862f2c710873d01020f2a025c0e72026012c02940558e3600144e98489000e) (ReplayFast.packedGroup 6 0x8c0ae8719066e1d4c0038046801b00243198a170c7a283c2d98641144219144a3860f0e3600144d4814d04aa003437f801313ca123c37b8719143a002c734800f0f2622344458889112a21ac43b88810f0629044738fe50346000c63c833d0f42173c19185ab05de069a009c719001a1bfc0048641029a26a43198a170c7a283c2d98a210c8a251c307800714062874734800f0f262234445889510d622043c188e70006173c0bd8b7d051e0be43bd8c09124d003600486410c8a18f400684fb15da004638c800f829a002c7d5400d801220ac0048633142e279437b80071406249c272871b000a123c23489a90c8a251c16384cf0c82288412a814d0c7a283c2d9860f117e1c6438e8a1d001639a42d58bd105d605ac3c98017078a11c44468889015a0242004c00714061c6c00289bf00121d3c006846913ca123c27187190e3a16ac00c89470022183c31c862d141e40dc50b8ead0caa1bdc42487bf034606ac3db816312fe25945768da714ea26a4059800f124e141402f40118032251c38e85ab0e3228740038a03137e00344f284e30e360014247846900121d3c3828707056600443cf8d7d1e66249c28684cf12ca00e41328013142e3ab476e86f70c3616ec420884510921eac40688230f6e000c65180e5020a145a009cd7d0e9e001c3478b2f1b8609741ec8106802300243a7870705661c1400c89470e3a16ac38c8a1d000e280c4df800d13ca138c38d8005091e11a445f897f04d600441718b1f0a0a26a44b280571992274c17d8325022a028c50b868f1645004600689e512fe1bec004874f0e0e0acc00c8007140626fc271871b000a249c22a81e901762ac4009884912ca1a3c30387f50021006638e85ab0e36001400689e5091e001c23480090e9e190c563865d0e0e26a44bf82e50281004e558800d00121d3c50b87071f2e0b8c0ad897e801f00e4028400d8012003c34b8d570d2a003433d801300361d3c003871d0e8616ac00c860f0c8618e401687b9019e29743e98ec8803316ac00480130036285c007868d143a16ec4d4874f137e1c6c00280070031003e00480130036285c4d4874f137e1c6c00280070e321c7450e85ab0b76003c00ccab70a1e1c1438380571992274c26d84fd124e133c00e8947003219741a3897f0ee21be4791401d856600e42ea809512ca0b3c0e3897e801f0024009801b142e1c6450e85bb0e3a1d3c003871b0c1e190c31c801d0e8a003c6c587b9003e3324764802902f6061200fcabd054a297200ec0090c86251c31c860f0026006c50b8719143a16ec38e85ab13521d3c4df80070e8e355c00f897f14b6007200fca0f128e1ee400f89651cf23b2475584f1157a1ccc3f2838d1c4d007e3dc82cf0fa62af40de8382803b15b42a780090c72283c32189470026006c50b8719143a16ec38e85ab13521d3c4df800714061c6c4bf8fc3064a0aec0d58ed30fe21fcc2cf877f10c225945d38927009a007c277803919920d545de400f801218e45078643128e004c00d8a170e3228742dd871d0b5626a43a789bf0e8a05dc4bf8fc31da6167c1db896509a213645f68ba70e06003c7818f1280371d3c003862d0d1e409c594860700de3d9c0f3825c802700243a78013142e18b45778b29165e1a3c77884cb0e8d004e004874f0a3617ac00984f5156e00d40fb84ab033e00ca009c719143a16ec004874f0a36249c38e800714061c6c0028cc913a612240098c191b3625fc4b28bf10df216a2009c71b000a274c2448007199226fc004874f1f92251c30d8719143a16ec2f58a030a36249c277871d0b56283c0148ec902f606144bf86f9022500264df800714061c6c0028009124e00c42778a0f002617ac00d8753003a1c64734802b1992274c244882e80572af455b82e10c8d00760048031141e004c2d98a21137e187400389270e36001423489e5091e00ac6b0401b8e36001c0048031029a26a451089bf141e1874501892709de1944002802b06fa1ac44458893110221840c887192061004e01f8a17003a28844df80090062283c30e80071406249c27786510e36001400989a9029a1c6450e800b1cd21ac44458893110221840c88d368027109c4938acb128e00e43a9800714061c6c00285250a4e2884507861d0ca222fc325865b0016004c52a8883110220840d4888b0d3a1a7c02586b5001a2794128824b0035004e507865b124e2b2c4a380390ea6001c501871b000a1494293861d117e004c69b8883110220840d4888b0d3a1a7c02586b5001a279412882290037049c1dd815e80270124422865b0ea6001c501871b000a149429385210c3a249c27788bf0006107c20e85150a26004c43788691506222c34586b5071a091c12882291abe00bc4f2812701b225fc19b82d1023a2ee2009c65b0b6a22fc3d488c10b9e25941c6817b02de006c38e82d91abe16ac4f281fd04e6004c5b487908093196c2da8753000e280c38d80050a4e148430e892709de22fc5228bc9104622143d48b7b0d6a1a2c52a8d3712ca15fc123825104520e3400185130e3a0b640178d5f0b56049c4f28b9312fe0cdc1998bb8807f285c00e8a21137e00240188a0f0c3a249c0038a030e3228740058e69206e01245228bc9110a2dec52a8d370e9239cc0018ac9141e18740038a0309de1c6c00288bf1182173c1cc8391041a))) (q (q (ReplayFast.packedGroup 5 0x283c50b80171f562c1c2f64011802e000c004850b1dda3dfc382870b00161d4c16f8faa801f0024008900f00361d4c3a780031efe1c6450e800f003a015c02a401d80120044807801b0ea61d3c0038045001d004600d875313521d3c510801700060024003801104d200748108503160e1c7468e401d800e0024001801b0e9e004413489e50ea6133c4d48a21002e1c6c664814b0249004600d8753000e133c49389a90e9e288400b800912ca004427d801d007a0eb200ec3d50e9e001c6328e3509e61cf431b80408023249c003871b13ca0074664801f0d32004200fc009000e1c6c00e8cc90a0600144f2848f12ca249c501801f12fe1bec0f482631c62210473c90371059007e004889b00361d4c3a78003000e01d46fd83d3001d0046004896500361d4c3a78003000e280c38d8005015e181c30281a3076e04b44bf8075002100760038a03124e2794272871b08d2006c3a984cf13521d3c5108017000600242c8812510ba01d40a587d1128e010406d8a0f001e1cac7558699164215ba00dc017000600240038a030e3628046368cc913a611a44f2801b124e00644bf8f3312ca3364021401b98d2002200cc0170006001c501871b000a077c66889a91562259200bc7490006005c4a38b8312ca00247b589d3000e280c38d8cc9000a143c3868927079220f43db84eb012a1c1c7cf8d6f05660b8434240178e92000c00480070e3600644bf8f33002e285c382879f09f6140c49389e500ae332477786f710661c7438c8100802f000c3a4801912fe3ccc0e58009000e1c6c5008c6d19921f0c78e8a9110b635f4003871b0e920024636846914023fec6648017140500660e587490012003450b8c690e92002463689e5000e1c6c2348a011ff6274c66480031406001449381e919a2210c4b2885d1562005e0a684cf1ef600da006c71b000a000c2878009000e280c45f86f903561c1438384db09f6140c28582b308d2279402b8cc913a6249c66881e901762594420884910862ac4548880d0fea21744d484cf064e127c5e1851701160a742c78077025e0e04195826d0896016a001c009000e280c38d80050c6618f43228641142e283c4a38a21001a25fc38c8a1d09ee21d443d88690f7e1ea44b280030e9239cc6ff82d9124e008c01040038c1e002431e86410e3239a43198a17141e16cc3228947144200344bf8a1d09ee21d4434888111ce000c2e7871b000a107c3d48965001629542bc8877111a21f43fa81ab0df222fc2f686b30ea61c7416c81d5004637fc03985ab13ca249c055829c802726a44bf85ab0a620c94596400d801218cc32086450c7a00343a982d11056) (ReplayFast.packedGroup 4 0x4a005c001002e000c004800714061c6c0028dab1afa249c4d484cf001600445d184fb056637ec167896501b633244e9848909d6335c77180950a9e20f43db807901bd0046004800100061dd40038a03001200046d5892713ca13940078a170dee1c6c002848f08d2000c6be84cf1352005c02b8cc913a6275c66b885d12ca20dc42182cf064e31846d2808701663a5c68f400b800635f44d48009000236ac4938017000e280c38d80050e9e37dc5f980250a1e33244e9846919ae2592000c719001e285c50785b3002e000c004800714061c6c00288bf0022249c00084db09f6140c23489e500ae33244e984010dee00644bf8d7d1352133c5d08cd710ba259441b88430f463ccc167832717c63184689855b148e1d3c603809301ba0be40058e690c2203fa000c011124e2874507800f142e005c001800907ce001c501871b000a22fc60287050e1628840058e690ea60acc4d484cf00360b7416a89651cf225fc01e82630932007424a84970002123c4f240018932098c5078a210c2239a450e85b3117e12ec00f886911022eac73588e714aa05bc000401f8df2184443a888b15f606b422680a7078d007637c86110b6620b43ce8db70f7a321443a888b110a08ac1bf87c5035a11342c0803a8037003c00187050ea63014734800b1442)) (q (ReplayFast.packedGroup 2 0x148422e8cc880070004001800909f6322c000800917ea1d4c4d4874f144213ec005800f002e001c0088f2f026a249c267803d12c90046000800917ea1d4c3a7800f0016001c00880139e720052008c00100122fd43a989a90e9e28844a38255001625fc0078a170356001c0018ba305661be400b84cf0e3a) (q (ReplayFast.packedGroup 1 0x2c4bf800308d227942478011001a3cd40138927189e26a2006c71b000e002400780010006004450b800b12fe251c006874f0ea6288400981248023) (ReplayFast.packedGroup 0 0xb3302ce28a438d8007000a280c00480170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866989 : (runProg 6 (evenMask 217) (s1866989,get4 s1866989 0) p1866989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h62 h63 h122 h123 h125
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866989 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3614,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1025 u5 5),(R Z4144 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1830,Z2630⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1295,Z2060,Z2810⟩,⟨⟨Z596,(R Z4011 u62 62),Z596,Z596⟩,Z1486,Z2262,Z3097⟩,⟨⟨Z854,(R Z4076 u63 63),Z854,Z854⟩,(R u1 Z1647 1),Z2439,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3654,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1102 70),(R Z4163 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),Z2663⟩,⟨⟨Z454,Z3841,Z454,Z454⟩,Z1348,Z2139,Z2855⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2329,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z896,Z4094,Z896,Z896⟩,Z1716,Z2474,Z3407⟩⟩,⟨⟨⟨Z188,Z3718,Z188,Z188⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2690⟩,⟨⟨Z495,(R Z3936 u62 62),Z495,Z495⟩,Z1386,Z2192,Z2891⟩,⟨⟨(R u71 Z729 71),Z4043,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,Z2369,(R u125 Z3251 125)⟩,⟨⟨Z939,(R Z4112 u63 63),Z939,Z939⟩,Z1757,(R u57 Z2505 57),Z3469⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3762,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1213,(R u71 Z2003 71),Z2759⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,Z1419,Z2227,(R u57 Z2920 57)⟩,⟨⟨Z781,Z4059,Z781,Z781⟩,Z1616,Z2413,Z3307⟩,⟨⟨Z978,Z4128,Z978,Z978⟩,Z1795,(R (R Z2588 u113 113) u122 122),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,Z4148,Z1057,Z1057⟩,Z1836,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,Z1312,(R u57 Z2070 57),Z2819⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,Z1508,Z2268,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z863,Z4081,Z863,Z863⟩,(R u65 Z1670 65),Z2450,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1113 7),(R (R Z4167 u62 62) u63 63),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),Z2676⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,(R (R Z1370 u89 89) u123 123),Z2154,Z2860⟩,⟨⟨(R u7 Z691 7),(R Z4031 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1537,Z2334,(R u125 Z3187 125)⟩,⟨⟨Z905,(R Z4100 u62 62),Z905,Z905⟩,Z1727,Z2483,Z3422⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1168,Z1952,Z2698⟩,⟨⟨Z510,Z3945,Z510,Z510⟩,Z1402,Z2196,Z2902⟩,⟨⟨Z739,(R Z4047 u63 63),Z739,Z739⟩,Z1583,Z2377,Z3264⟩,⟨⟨Z950,Z4116,Z950,Z950⟩,Z1769,Z2560,Z3500⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3776,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1226 57),Z2016,Z2784⟩,⟨⟨Z557,(R Z3977 u63 63),Z557,Z557⟩,Z1428,Z2234,(R u57 Z2927 57)⟩,⟨⟨Z789,Z4063,Z789,Z789⟩,Z1623,Z2418,Z3314⟩,⟨⟨Z985,Z4132,Z985,Z985⟩,Z1800,(R Z2593 u122 122),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),(R Z4152 u63 63),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2648⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2078 57),Z2838⟩,⟨⟨(R u6 Z648 6),Z4019,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1520,Z2278,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z878,Z4085,Z878,Z878⟩,Z1696,Z2458,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2680⟩,⟨⟨Z472,Z3903,Z472,Z472⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),Z2880⟩,⟨⟨(R u7 Z704 7),Z4035,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1561,(R Z2353 u62 62),Z3199⟩,⟨⟨Z921,Z4104,Z921,Z921⟩,Z1736,Z2487,Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3738,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨Z521,Z3955,Z521,Z521⟩,Z1408,(R (R Z2217 u105 105) u123 123),Z2908⟩,⟨⟨Z751,Z4051,Z751,Z751⟩,Z1595,Z2383,Z3296⟩,⟨⟨Z954,(R Z4120 u60 60),Z954,Z954⟩,Z1777,Z2564,Z3510⟩⟩,⟨⟨⟨Z368,Z3783,Z368,Z368⟩,(R u57 Z1234 57),Z2025,Z2793⟩,⟨⟨Z566,Z3983,Z566,Z566⟩,(R Z1450 u61 61),Z2250,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z804 1),Z4067,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1627,Z2430,Z3320⟩,⟨⟨Z993,Z4136,Z993,Z993⟩,Z1820,Z2615,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3645,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1095 70),(R Z4157 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2654⟩,⟨⟨Z443,Z3835,Z443,Z443⟩,Z1344,Z2117,Z2843⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,(R Z2299 u61 61),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z886,Z4090,Z886,Z886⟩,Z1705,Z2466,Z3385⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2684⟩,⟨⟨Z481,Z3921,Z481,Z481⟩,Z1378,(R Z2169 u122 122),Z2884⟩,⟨⟨(R u71 Z720 71),Z4039,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1569,Z2362,(R u125 Z3240 125)⟩,⟨⟨Z931,Z4108,Z931,Z931⟩,Z1748,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3758,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,(R u71 Z1993 71),Z2753⟩,⟨⟨Z528,Z3963,Z528,Z528⟩,Z1414,(R (R Z2222 u105 105) u123 123),(R u57 Z2914 57)⟩,⟨⟨Z760,Z4055,Z760,Z760⟩,Z1610,Z2389,Z3302⟩,⟨⟨Z974,Z4124,Z974,Z974⟩,Z1784,Z2579,Z3517⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1290,Z2045,Z2803⟩,⟨⟨Z577,Z3999,Z577,Z577⟩,Z1481,Z2255,(R u57 Z3014 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4071,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1638,Z2434,Z3328⟩,⟨⟨Z1003,Z4140,Z1003,Z1003⟩,Z1824,Z2619,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1027 u5 5),(R Z4145 u62 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1831,Z2639⟩,⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1306,Z2061,Z2812⟩,⟨⟨Z599,(R Z4012 u62 62),Z599,Z599⟩,Z1487,Z2263,Z3098⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,(R u1 Z1653 1),Z2440,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3656,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1103 70),(R Z4164 u63 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),Z2666⟩,⟨⟨Z457,Z3847,Z457,Z457⟩,Z1353,Z2140,Z2856⟩,⟨⟨(R u70 Z677 70),Z4028,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2330,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z898,Z4096,Z898,Z898⟩,Z1718,Z2477,Z3408⟩⟩,⟨⟨⟨Z189,Z3719,Z189,Z189⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2691⟩,⟨⟨Z504,(R Z3937 u63 63),Z504,Z504⟩,Z1387,Z2193,Z2892⟩,⟨⟨(R u71 Z730 71),Z4044,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,Z2371,(R u125 Z3252 125)⟩,⟨⟨Z942,Z4113,Z942,Z942⟩,Z1760,(R u57 Z2506 57),Z3472⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1220 57),(R u71 Z2004 71),Z2760⟩,⟨⟨Z552,(R Z3973 u60 60),Z552,Z552⟩,Z1420,Z2228,(R u57 Z2921 57)⟩,⟨⟨Z784,(R Z4060 u60 60),Z784,Z784⟩,Z1617,Z2414,Z3308⟩,⟨⟨Z979,(R Z4129 u60 60),Z979,Z979⟩,Z1796,(R (R Z2589 u113 113) u122 122),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1060 6),Z4149,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,(R Z2645 u123 123)⟩,⟨⟨Z425,Z3827,Z425,Z425⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),Z2833⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1511,Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z868,Z4082,Z868,Z868⟩,(R (R Z1687 u105 105) u113 113),Z2451,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),(R u6 Z1909 6),Z2677⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,(R (R Z1371 u89 89) u123 123),Z2156,Z2862⟩,⟨⟨(R u7 Z695 7),Z4032,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1539,Z2336,(R u125 Z3188 125)⟩,⟨⟨Z907,(R Z4101 u63 63),Z907,Z907⟩,Z1730,Z2484,Z3427⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,(R u7 Z1962 7),Z2700⟩,⟨⟨Z513,Z3947,Z513,Z513⟩,Z1403,Z2201,Z2904⟩,⟨⟨Z745,Z4048,Z745,Z745⟩,Z1584,Z2379,Z3284⟩,⟨⟨Z951,Z4117,Z951,Z951⟩,Z1772,Z2561,Z3505⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3778,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1229 57),Z2019,Z2790⟩,⟨⟨Z559,(R Z3978 u63 63),Z559,Z559⟩,Z1430,Z2236,(R u57 Z2928 57)⟩,⟨⟨Z791,Z4064,Z791,Z791⟩,Z1624,Z2425,Z3317⟩,⟨⟨Z987,Z4133,Z987,Z987⟩,Z1801,Z2594,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1074 6),Z4153,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2650⟩,⟨⟨Z434,Z3831,Z434,Z434⟩,(R Z1321 u122 122),(R u57 Z2080 57),Z2839⟩,⟨⟨(R u6 Z651 6),Z4020,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,Z2281,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z880,Z4086,Z880,Z880⟩,Z1698,Z2459,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R u6 Z1918 6),Z2681⟩,⟨⟨Z474,Z3905,Z474,Z474⟩,Z1375,(R (R Z2166 u105 105) u122 122),Z2881⟩,⟨⟨(R u7 Z706 7),Z4036,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1565,Z2356,Z3200⟩,⟨⟨Z926,Z4105,Z926,Z926⟩,Z1741,(R u57 Z2490 57),Z3436⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3739,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,(R u7 Z1978 7),(R Z2722 u61 61)⟩,⟨⟨Z522,Z3957,Z522,Z522⟩,Z1409,(R (R Z2219 u105 105) u123 123),Z2909⟩,⟨⟨Z752,Z4052,Z752,Z752⟩,Z1597,Z2384,Z3297⟩,⟨⟨Z957,(R Z4121 u62 62),Z957,Z957⟩,Z1778,Z2565,Z3512⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2028,Z2794⟩,⟨⟨Z567,Z3991,Z567,Z567⟩,(R Z1451 u61 61),Z2251,(R u57 Z2956 57)⟩,⟨⟨Z814,Z4068,Z814,Z814⟩,Z1634,Z2431,Z3321⟩,⟨⟨Z1000,(R Z4137 u60 60),Z1000,Z1000⟩,Z1821,Z2616,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3651,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2657⟩,⟨⟨Z446,Z3837,Z446,Z446⟩,Z1345,Z2124,Z2847⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1528,(R Z2300 u61 61),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z889,Z4091,Z889,Z889⟩,Z1707,Z2469,Z3386⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2686⟩,⟨⟨Z484,Z3923,Z484,Z484⟩,Z1380,Z2170,Z2885⟩,⟨⟨(R u71 Z721 71),Z4040,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1570,Z2366,(R u125 Z3241 125)⟩,⟨⟨Z933,Z4109,Z933,Z933⟩,Z1751,(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3759,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,(R u71 Z1994 71),Z2754⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,Z1415,Z2223,(R u57 Z2916 57)⟩,⟨⟨Z769,Z4056,Z769,Z769⟩,Z1612,Z2393,Z3303⟩,⟨⟨Z975,Z4125,Z975,Z975⟩,Z1786,Z2580,Z3519⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3791,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1291,Z2051,Z2806⟩,⟨⟨Z578,Z4001,Z578,Z578⟩,Z1482,Z2257,(R u57 Z3015 57)⟩,⟨⟨Z845,Z4072,Z845,Z845⟩,Z1639,Z2435,Z3331⟩,⟨⟨Z1013,Z4141,Z1013,Z1013⟩,Z1825,Z2620,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R Z4146 u63 63),Z1035,Z1035⟩,Z1834,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3806,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1307,Z2062,Z2813⟩,⟨⟨(R Z602 u5 5),(R Z4013 u63 63),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1492,Z2265,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,(R u1 Z1656 1),Z2443,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3658,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1105,(R (R Z4165 u60 60) u62 62),Z1105,Z1105⟩,Z1879,Z2674⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,Z1354,Z2141,Z2858⟩,⟨⟨(R u70 Z679 70),(R Z4029 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2331,(R u125 Z3155 125)⟩,⟨⟨Z899,Z4097,Z899,Z899⟩,Z1721,Z2478,Z3415⟩⟩,⟨⟨⟨Z190,Z3721,Z190,Z190⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2693⟩,⟨⟨Z506,(R Z3938 u63 63),Z506,Z506⟩,Z1389,Z2194,Z2897⟩,⟨⟨(R u71 Z732 71),(R Z4045 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1581,Z2372,(R u125 Z3253 125)⟩,⟨⟨Z945,Z4114,Z945,Z945⟩,Z1763,Z2541,Z3483⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3764,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1223 57),Z2005,Z2765⟩,⟨⟨Z553,(R Z3975 u62 62),Z553,Z553⟩,Z1421,Z2230,(R u57 Z2922 57)⟩,⟨⟨Z786,(R Z4061 u62 62),Z786,Z786⟩,Z1619,Z2415,Z3309⟩,⟨⟨Z981,(R Z4130 u62 62),Z981,Z981⟩,Z1798,(R (R Z2591 u113 113) u122 122),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1063 6),(R Z4150 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1840,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z427,Z3828,Z427,Z427⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2074 57),Z2834⟩,⟨⟨(R u6 Z638 6),Z4017,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,Z2271,(R Z3103 u123 123)⟩,⟨⟨Z875,Z4083,Z875,Z875⟩,Z1693,Z2456,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2678⟩,⟨⟨Z468,Z3875,Z468,Z468⟩,(R (R Z1372 u89 89) u123 123),Z2158,Z2867⟩,⟨⟨(R u7 Z697 7),Z4033,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1540,Z2340,(R u125 Z3193 125)⟩,⟨⟨Z913,Z4102,Z913,Z913⟩,Z1731,Z2485,Z3432⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1172,(R u7 Z1965 7),Z2703⟩,⟨⟨Z516,Z3949,Z516,Z516⟩,Z1404,Z2205,Z2906⟩,⟨⟨Z746,Z4049,Z746,Z746⟩,Z1585,Z2380,Z3291⟩,⟨⟨Z952,Z4118,Z952,Z952⟩,Z1774,Z2562,Z3508⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3780,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1231 57),Z2022,Z2791⟩,⟨⟨Z561,Z3979,Z561,Z561⟩,Z1431,Z2238,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z792,Z4065,Z792,Z792⟩,Z1625,Z2427,Z3318⟩,⟨⟨Z988,Z4134,Z988,Z988⟩,Z1802,Z2606,Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,Z2651⟩,⟨⟨Z437,Z3832,Z437,Z437⟩,Z1322,(R u57 Z2081 57),Z2840⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2285,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z882,(R Z4088 u62 62),Z882,Z882⟩,Z1701,Z2460,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R u6 Z1920 6),Z2682⟩,⟨⟨Z478,Z3907,Z478,Z478⟩,Z1376,(R (R Z2167 u105 105) u122 122),Z2882⟩,⟨⟨Z709,Z4037,Z709,Z709⟩,Z1566,Z2360,(R Z3210 u122 122)⟩,⟨⟨Z928,Z4106,Z928,Z928⟩,Z1742,(R u57 Z2493 57),Z3437⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3749,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,Z1979,(R Z2726 u61 61)⟩,⟨⟨Z526,Z3959,Z526,Z526⟩,Z1410,(R (R Z2220 u105 105) u123 123),Z2910⟩,⟨⟨Z755,Z4053,Z755,Z755⟩,Z1607,Z2386,Z3298⟩,⟨⟨Z962,(R Z4122 u63 63),Z962,Z962⟩,Z1780,Z2566,Z3514⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,Z2035,Z2796⟩,⟨⟨Z568,Z3995,Z568,Z568⟩,(R Z1453 u61 61),Z2252,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u65 Z821 65),Z4069,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1635,Z2432,Z3323⟩,⟨⟨Z1001,(R Z4138 u62 62),Z1001,Z1001⟩,Z1822,Z2617,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3652,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1099 70),(R Z4160 u62 62),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,Z2659⟩,⟨⟨Z451,Z3839,Z451,Z451⟩,Z1346,Z2137,Z2849⟩,⟨⟨(R u70 Z673 70),Z4025,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1529,(R u125 Z2305 125),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z892,Z4092,Z892,Z892⟩,Z1710,Z2471,Z3388⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2687⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,Z1381,Z2188,Z2886⟩,⟨⟨(R u71 Z723 71),Z4041,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,Z2367,Z3245⟩,⟨⟨Z935,(R Z4110 u60 60),Z935,Z935⟩,Z1752,(R u57 Z2502 57),Z3462⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3760,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,(R u71 Z1997 71),Z2756⟩,⟨⟨Z530,Z3967,Z530,Z530⟩,Z1416,Z2224,(R u57 Z2917 57)⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,Z1613,Z2395,Z3304⟩,⟨⟨Z976,Z4126,Z976,Z976⟩,Z1789,Z2583,Z3542⟩⟩,⟨⟨⟨Z391,Z3792,Z391,Z391⟩,Z1292,Z2054,Z2807⟩,⟨⟨Z579,Z4003,Z579,Z579⟩,Z1483,Z2259,Z3095⟩,⟨⟨Z847,Z4073,Z847,Z847⟩,Z1640,Z2436,Z3333⟩,⟨⟨Z1019,Z4142,Z1019,Z1019⟩,Z1827,Z2626,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z4147,Z1037,Z1037⟩,Z1835,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,Z1309,(R u57 Z2067 57),Z2818⟩,⟨⟨Z607,(R Z4014 u63 63),Z607,Z607⟩,Z1493,Z2266,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z860,Z4080,Z860,Z860⟩,(R u1 Z1659 1),Z2444,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R Z4166 u60 60) u63 63),Z1110,Z1110⟩,Z1890,Z2675⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,Z1356,Z2143,Z2859⟩,⟨⟨Z686,(R Z4030 u62 62),Z686,Z686⟩,Z1536,Z2333,(R u125 Z3186 125)⟩,⟨⟨Z902,Z4098,Z902,Z902⟩,Z1724,Z2482,Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1163,(R u70 Z1951 70),Z2696⟩,⟨⟨Z507,Z3943,Z507,Z507⟩,Z1392,Z2195,Z2898⟩,⟨⟨Z735,(R Z4046 u62 62),Z735,Z735⟩,Z1582,Z2374,(R Z3262 u123 123)⟩,⟨⟨Z947,Z4115,Z947,Z947⟩,Z1768,Z2559,Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3775,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1225 57),Z2011,Z2766⟩,⟨⟨Z556,(R Z3976 u62 62),Z556,Z556⟩,Z1422,Z2232,(R u57 Z2926 57)⟩,⟨⟨Z787,(R Z4062 u63 63),Z787,Z787⟩,Z1620,Z2416,Z3310⟩,⟨⟨Z982,(R Z4131 u63 63),Z982,Z982⟩,Z1799,(R (R Z2592 u113 113) u122 122),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1065 6),(R Z4151 u62 62),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1846,Z2647⟩,⟨⟨Z431,Z3829,Z431,Z431⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2076 57),Z2837⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1519,Z2276,(R Z3104 u122 122)⟩,⟨⟨Z876,Z4084,Z876,Z876⟩,Z1695,Z2457,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3684,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),(R u6 Z1914 6),Z2679⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,(R Z1373 u123 123),Z2161,Z2868⟩,⟨⟨(R u7 Z700 7),Z4034,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1545,Z2342,Z3198⟩,⟨⟨Z916,Z4103,Z916,Z916⟩,Z1733,Z2486,Z3433⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1174,(R u7 Z1971 7),Z2712⟩,⟨⟨Z519,Z3953,Z519,Z519⟩,Z1405,Z2214,Z2907⟩,⟨⟨Z749,Z4050,Z749,Z749⟩,Z1587,Z2382,Z3295⟩,⟨⟨Z953,Z4119,Z953,Z953⟩,Z1775,Z2563,Z3509⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3782,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1232 57),Z2023,Z2792⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,Z1433,Z2241,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z798 1),Z4066,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1626,Z2429,Z3319⟩,⟨⟨Z990,Z4135,Z990,Z990⟩,Z1803,Z2613,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3644,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1093 70),(R Z4156 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,Z2653⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,Z1343,(R u57 Z2083 57),Z2841⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,(R Z2297 u61 61),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z884,(R Z4089 u63 63),Z884,Z884⟩,Z1704,Z2461,Z3384⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,Z1132,Z1926,Z2683⟩,⟨⟨Z480,Z3915,Z480,Z480⟩,Z1377,(R (R Z2168 u105 105) u122 122),Z2883⟩,⟨⟨(R u71 Z717 71),Z4038,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1567,Z2361,(R u125 Z3239 125)⟩,⟨⟨Z929,Z4107,Z929,Z929⟩,Z1746,(R u57 Z2496 57),Z3439⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3756,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,(R u71 Z1991 71),(R u125 Z2734 125)⟩,⟨⟨Z527,Z3961,Z527,Z527⟩,Z1411,(R Z2221 u123 123),Z2911⟩,⟨⟨Z758,Z4054,Z758,Z758⟩,Z1609,Z2387,Z3301⟩,⟨⟨Z973,Z4123,Z973,Z973⟩,Z1783,Z2567,Z3515⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3787,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1289,Z2042,Z2797⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,(R Z1475 u89 89),Z2253,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z830 65),Z4070,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1636,Z2433,Z3327⟩,⟨⟨Z1002,(R Z4139 u63 63),Z1002,Z1002⟩,Z1823,Z2618,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3653,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1100 70),(R Z4161 u63 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,Z2660⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,Z1347,Z2138,Z2850⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1530,(R Z2324 u105 105),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z894,Z4093,Z894,Z894⟩,Z1715,Z2472,Z3390⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2688⟩,⟨⟨Z493,(R Z3935 u62 62),Z493,Z493⟩,Z1383,Z2191,Z2888⟩,⟨⟨(R u71 Z727 71),Z4042,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2368,Z3246⟩,⟨⟨Z937,(R Z4111 u62 62),Z937,Z937⟩,Z1754,(R u57 Z2503 57),Z3467⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3761,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,(R u71 Z2002 71),Z2757⟩,⟨⟨Z550,Z3969,Z550,Z550⟩,Z1417,Z2225,(R u57 Z2918 57)⟩,⟨⟨Z775,Z4058,Z775,Z775⟩,Z1615,Z2409,Z3305⟩,⟨⟨Z977,Z4127,Z977,Z977⟩,Z1794,Z2586,Z3563⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1293,Z2059,Z2809⟩,⟨⟨Z590,Z4005,Z590,Z590⟩,Z1484,Z2261,Z3096⟩,⟨⟨Z849,(R Z4075 u62 62),Z849,Z849⟩,(R u1 Z1644 1),Z2438,Z3335⟩,⟨⟨Z1022,Z4143,Z1022,Z1022⟩,Z1828,Z2627,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866989 ok1866989)
