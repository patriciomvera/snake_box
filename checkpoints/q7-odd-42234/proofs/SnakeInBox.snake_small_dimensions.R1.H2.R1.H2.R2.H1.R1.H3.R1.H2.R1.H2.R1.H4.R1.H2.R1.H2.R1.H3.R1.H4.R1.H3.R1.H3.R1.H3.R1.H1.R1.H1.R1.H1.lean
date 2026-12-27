import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s1095575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11275378728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 110514274869385) (lf 130857723322594)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 5704818709) (lf 9445818464107210014928)) (node (node (lf 14832345243) (lf 12885917760) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 53332555767837) (lf 70926889525313)) (node (lf 1368103) (lf 141300197744817) (lf 15772442819) (lf 3342661))) (node (node (node (lf 73735) (lf 1089660) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 102266661453876) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 999917878962077846) (lf 1024053)) (node (node (lf 10671579287) (lf 15301640276) (lf 10671579287) (lf 10671579287)) (lf 864795044384964764) (lf 69825364418591) (lf 3219847)) (node (lf 127005875364007) (lf 581699) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 9887797121271134814212) (lf 15704580202) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497320592) (lf 14966989007) (lf 69826438291535)) (node (node (lf 84628054252200188107210772) (lf 12214501430) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297257) (lf 48933972287513) (lf 8389500989)) (node (node (lf 123705863954585) (lf 123159932829786) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 9371954918370892693662) (lf 3326223)) (node (lf 8560081976655523119240) (lf 1630279) (lf 1908841) (lf 3539303))) (node (node (node (lf 663569) (lf 98966247473176) (lf 663569) (lf 663569)) (lf 103915996995749) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 50031738707987) (lf 125356808634426) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 1558297154291458074) (lf 140203706269886)) (node (node (lf 12013887651) (lf 131956831289446) (lf 12013887651) (lf 12013887651)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3473719)) (node (lf 129205167022243) (lf 127007486173379) (lf 136904835915977) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 12885991488) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 128106595147913) (lf 130857656139946)) (node (node (lf 99516339626131) (lf 11274977320) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530086) (lf 1540282755513507862) (lf 9445818464106941382832)) (node (node (lf 12684861589) (lf 119860189937736) (lf 12684861589) (lf 12684861589)) (lf 95509714830349899516968988) (lf 123709890977949) (lf 141304358969585)) (node (lf 56628540153895) (lf 141300197728441) (lf 130307766132963) (lf 3457353))) (node (node (node (lf 1122439) (lf 12080021511) (lf 1122439) (lf 1122439)) (lf 91880723694654925561987088) (lf 14027432133) (lf 1080994218401956012)) (node (node (lf 118208171548823) (lf 117659824472116) (lf 118208171548823) (lf 118208171548823)) (lf 31339638497305) (lf 48934106603593) (lf 13724936103171109584948)) (node (node (lf 14966579351) (lf 16643981396) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 123710025195679) (lf 3482023)) (node (lf 8486322024707362447494) (lf 14161600707) (lf 1612349146718330918) (lf 3375457))) (node (node (node (lf 918828892453732484) (lf 1106044) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550840499) (lf 16040845519) (lf 140203907735783)) (node (node (lf 119307280507029) (lf 125356540198966) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184565) (lf 66526426767385) (lf 1720445434923434046)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 106390194929471084095471648) (lf 3490073)) (node (lf 1400875) (lf 56630687899719) (lf 62129454243881) (lf 3375473))) (node (node (node (lf 1712273) (lf 109961363914776) (lf 1712273) (lf 1712273)) (lf 101716973625493) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 102814874558611) (lf 12483264570) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 122610245066907) (lf 70927023841377)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 96718788228421268288241696) (lf 8302034753247350751392) (lf 3309885)) (node (lf 1053944578930204834) (lf 8486430125394151096454) (lf 132506789388457) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 14362386518) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 119310502109321) (lf 62129722712109)) (node (node (lf 810733705035423876) (lf 125355600674856) (lf 810733705035423876) (lf 810733705035423876)) (lf 855784546461073558) (lf 122610110881991) (lf 1728691)) (node (node (lf 2214846491) (lf 128656283091016) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 1826911) (lf 141303956250849)) (node (lf 100616656707747) (lf 7121298999747529801888) (lf 130307766132933) (lf 3391829))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 15906480325) (lf 69826572574827)) (node (node (lf 118209782210711) (lf 128654940913716) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 66526963769431) (lf 141303956185273)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 122610245099727) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 97926681115943859833552900) (lf 131407277777063) (lf 3490145))) (node (node (node (lf 1695879) (lf 12215001142) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 101715631349897) (lf 136351656640566) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184553) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 8265006124671624741008) (lf 15033401440) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 123710025212113) (lf 3424553)) (node (lf 102816082665643) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 8855446076609772716176) (lf 111225898279995991999184976)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 120960977617050) (lf 70927023808577)) (node (node (lf 125905692565667) (lf 136355548954736) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421881) (lf 9445746396616225063072) (lf 3408193)) (node (lf 11879686315) (lf 1646665) (lf 136905372803273) (lf 3359103)))) (node (node (node (node (lf 1122437) (lf 15704563818) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136309) (lf 122609976533143) (lf 991317)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 864795044787683500) (lf 69825498701903) (lf 1157564758855778496)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 1062977070778040516) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 14362402902) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607917) (lf 6376005711) (lf 62129856897071)) (node (node (lf 7896026205551489900678) (lf 139650057355316) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 66526426882073) (lf 140754200363192)) (node (node (lf 53330676293657) (lf 131955757547606) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 140202699612319) (lf 3326221)) (node (lf 92919941079177) (lf 918844288368394372) (lf 1071984270166999206) (lf 3408231))) (node (node (node (lf 927837191354318982) (lf 15033573472) (lf 927837191354318982) (lf 927837191354318982)) (lf 6863008549520194945170) (lf 101553901350691461298487312) (lf 140203773485263)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405433594024) (lf 1117015867454570696) (lf 140754603065566)) (node (node (lf 15235063971) (lf 131956697071716) (lf 15235063971) (lf 15235063971)) (lf 9371810785588751548590) (lf 123710025179297) (lf 3178801)) (node (lf 129205167038635) (lf 118211393167559) (lf 128108608659657) (lf 3408249))) (node (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (lf 1396149973103861798) (lf 14698569923) (lf 111225898279995991730552880)) (node (node (lf 6241394717) (lf 126456722931776) (lf 6241394717) (lf 6241394717)) (lf 855786745484361882) (lf 68725987057755) (lf 70926889590897)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 15369789603) (lf 3522881)) (node (lf 11879686309) (lf 99135754527527676485861384) (lf 9150666052579048063144) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 12080685108) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 119311039013063) (lf 1071986469458690218)) (node (node (lf 29138736029715) (lf 102265856147496) (lf 29138736029715) (lf 29138736029715)) (lf 105015777091735) (lf 12544200349672429617172) (lf 9445818464107210014896)) (node (node (lf 10805813397) (lf 139650862661696) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 68725987057741) (lf 70926889394241)) (node (lf 30239321546787) (lf 141300197744801) (lf 15772442787) (lf 3342663))) (node (node (node (lf 188423) (lf 17046741118) (lf 188423) (lf 188423)) (lf 1450033) (lf 7181393997) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 105565196386356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542185) (lf 999917328870719638) (lf 827477)) (node (node (lf 12819095707) (lf 15435874388) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 123710025195735) (lf 3326211)) (node (lf 6715398561535624495238) (lf 13356277955) (lf 1892455) (lf 3359067))) (node (node (node (lf 1417373) (lf 16107233392) (lf 1417373) (lf 1417373)) (lf 8855301943827497287824) (lf 16040730831) (lf 132507192090855)) (node (node (lf 84628054252196339615170568) (lf 117659958689846) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297241) (lf 66526963769417) (lf 14020102025498287898684)) (node (node (lf 106113677893785) (lf 14630748250) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 1843297) (lf 3162391)) (node (lf 8560118005452542083208) (lf 56629748359235) (lf 62129454243941) (lf 3359083))) (node (node (node (lf 1187977) (lf 100065759117336) (lf 1187977) (lf 1187977)) (lf 99517816152213) (lf 132505178579145) (lf 9372026984762366017710)) (node (node (lf 87421711769747) (lf 126456320278586) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 122610379350227) (lf 2105473)) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (lf 1581121) (lf 141302345474209) (lf 3506487)) (node (lf 837765199746654370) (lf 127008023044291) (lf 136904835915945) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 119311039013061) (lf 1941613)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530070) (lf 1540279456911376406) (lf 9445818463007429755056)) (node (node (lf 14832345237) (lf 123158724870216) (lf 14832345237) (lf 14832345237)) (lf 106115557187765) (lf 123160135155916) (lf 141304358969569)) (node (lf 56628540137507) (lf 141300197728433) (lf 128108474425541) (lf 3490121))) (node (node (node (lf 1237127) (lf 12080701492) (lf 1237127) (lf 1237127)) (lf 91882494649641645491191824) (lf 14832771277) (lf 1080994217999302828)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 66526426882133) (lf 2039929)) (node (node (lf 14966841503) (lf 1015892) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 140202833862871) (lf 3514795)) (node (lf 8486322024707295297670) (lf 15235342531) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170915) (lf 1071978771065200838) (lf 132507192058063)) (node (node (lf 119307817394325) (lf 126456051843126) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 123709622509769) (lf 1720445434923302974)) (node (node (lf 7084274890716363292816) (lf 128657893703776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309471) (lf 106390194929471083827036192) (lf 3522841)) (node (lf 58827831877675) (lf 56630687883331) (lf 66527500755017) (lf 3408241))) (node (node (node (lf 1812127763) (lf 10201235480) (lf 1812127763) (lf 1812127763)) (lf 103915996881045) (lf 8855378520966094717072) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 122060556427474) (lf 70927023841345)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288176160) (lf 9445746397716005191840) (lf 3277119)) (node (lf 1053944579064422562) (lf 8486466154191170060422) (lf 136904835899593) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 15033475168) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 128106595131529) (lf 68726792478821)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 122610110881943) (lf 15168323762)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 53332690034775) (lf 141303956250817)) (node (lf 127004935774371) (lf 9445602264933595545776) (lf 130307766132901) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 15906611405) (lf 62129856929839)) (node (node (lf 6715326495144419672198) (lf 131953475846196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719541) (lf 53332287348761) (lf 141303956054201)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672799) (lf 140202699612375) (lf 3178765)) (node (lf 89464347826474012186542088) (lf 125907571876035) (lf 128108608413863) (lf 3514795))) (node (node (node (lf 1433759) (lf 13422362641) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 12214829110) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 136904298930377) (lf 141304358887615)) (node (node (lf 8265006124671490523280) (lf 139653010145376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833775) (lf 141302345490653) (lf 3457321)) (node (lf 129204361732267) (lf 113812943986883) (lf 62129453998121) (lf 3539313))) (node (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 846776247694688404) (lf 14698602707) (lf 111225898279995991999184944)) (node (node (lf 981886983952621714) (lf 119859653066816) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844221082) (lf 122060489244826) (lf 70927023743073)) (node (node (lf 125906229436579) (lf 16107143280) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421873) (lf 15504023779) (lf 3440961)) (node (lf 11611234469) (lf 99135754527527676485877828) (lf 136905372803241) (lf 3383707)))) (node (node (node (node (lf 1220741) (lf 16107217008) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 8560226109437932765320) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 11275305000) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558569) (lf 999917878962176198) (lf 991285)) (node (node (lf 10805829787) (lf 14362001492) (lf 10805829787) (lf 10805829787)) (lf 864795044787683484) (lf 69825498701855) (lf 1157564758318907584)) (node (lf 100617059360931) (lf 9445602263833815416992) (lf 1062977070778040484) (lf 3424599))) (node (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607913) (lf 647239) (lf 69826572574799)) (node (node (lf 7896026205551422750854) (lf 102266795671606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 53332287332425) (lf 140754200232120)) (node (node (lf 87045020344130017658339344) (lf 136353804124246) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405471) (lf 140202699579599) (lf 3162383)) (node (lf 128105521160359) (lf 1026930679425286276) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 139273) (lf 1015825) (lf 139273) (lf 139273)) (lf 1482805) (lf 123709085573325) (lf 140203773485231)) (node (node (lf 7969822190145161560200) (lf 12482936890) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405299277976) (lf 1008925627905540248) (lf 140754603065534)) (node (node (lf 11476983971) (lf 15301836900) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548574) (lf 141302345490593) (lf 3211569)) (node (lf 102816082649251) (lf 127007486189767) (lf 128108608659625) (lf 3424633))) (node (node (node (lf 12013756563) (lf 10201563160) (lf 12013756563) (lf 12013756563)) (lf 1396149973103861782) (lf 14698569875) (lf 111225898279994892218925104)) (node (node (lf 10805813403) (lf 128655746220096) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 68725718605909) (lf 70926889590881)) (node (node (lf 6641602578041397330052) (lf 17046683772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 15772475619) (lf 3547567)) (node (lf 12685025453) (lf 114912455614661) (lf 8855486620552901755048) (lf 3506559))))) (node (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 114912455614601) (lf 130857723322538)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 12684894365) (lf 13422461000) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 68725987057693) (lf 70926621089889)) (node (lf 56627600613411) (lf 106115557171377) (lf 8634112179769926238370) (lf 3375433))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 7181393987) (lf 1080994218402152652)) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 1777753) (lf 827445)) (node (node (lf 14966579355) (lf 15704342612) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 123710025195727) (lf 3350935)) (node (lf 8486285992611741450374) (lf 14161584323) (lf 61029808136231) (lf 3391835))) (node (node (node (lf 1679517) (lf 16644104312) (lf 1679517) (lf 1679517)) (lf 8855301943827363070096) (lf 14966972615) (lf 140203907735787)) (node (node (lf 84628054252200188107210760) (lf 119858981978166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288703145) (lf 53332287234073) (lf 2089087)) (node (node (lf 123705863938201) (lf 139652607492186) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117039) (lf 106390194929471084095537232) (lf 3375385)) (node (lf 8560118009301034123400) (lf 47834058006599) (lf 57731273498665) (lf 3391851))) (node (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 103916265447589) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 122610379350171) (lf 70927023841401)) (node (node (lf 8338730055520019054755) (lf 15436054630) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356162593) (lf 123709622460577) (lf 3522871)) (node (lf 1053937981860438178) (lf 127008023109831) (lf 136905372803301) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 688133) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 128107132035269) (lf 62129722712165)) (node (node (lf 702645114753925252) (lf 119858042454056) (lf 702645114753925252) (lf 702645114753925252)) (lf 828762948696850582) (lf 12617996333166656798742) (lf 1859795)) (node (node (lf 14832607389) (lf 125357748158536) (lf 14832607389) (lf 14832607389)) (lf 106115557187757) (lf 123160135155868) (lf 141304358969537)) (node (lf 56628540203047) (lf 141300197728417) (lf 128108474425509) (lf 3342673))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 15906513101) (lf 1957999)) (node (node (lf 100615985488019) (lf 125356405981236) (lf 100615985488019) (lf 100615985488019)) (lf 35737953443865) (lf 48934106603545) (lf 13872528070709319761976)) (node (node (lf 8191210140627843104918) (lf 17046683732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 140202833862863) (lf 3547567)) (node (lf 1384489) (lf 1017928977795809475) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 1712209) (lf 132507192058031)) (node (node (lf 119307280490633) (lf 128655075131446) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 136904298930391) (lf 14093889002892771967038)) (node (node (lf 8264866511433774596240) (lf 131956428636256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 106390194929469984315408416) (lf 3277089)) (node (lf 58827831894059) (lf 56630687948871) (lf 57731273269289) (lf 3441009))) (node (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 999920078253867162) (lf 70927023808625)) (node (node (lf 125905424130211) (lf 15704490090) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268019740704) (lf 9445746397716005126304) (lf 3350935)) (node (lf 3288703019) (lf 8486466157489772093574) (lf 136904835899561) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 15301910628) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 119311039013001) (lf 68727060930661)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 119311441649815) (lf 1024121)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 69825498701915) (lf 141303956119745)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 128108474179749) (lf 3473749))) (node (node (node (lf 79790579942186610048679940) (lf 688135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751766697) (lf 1062970472298815684) (lf 69826572574823)) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974313) (lf 66526426882121) (lf 136904835801273)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3195149)) (node (lf 89464347826477860678582280) (lf 125907840311491) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 1695903) (lf 688145) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 139650191573046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 136904298930329) (lf 141304358756543)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 123710025212065) (lf 3506473)) (node (lf 102815948431523) (lf 118210990497987) (lf 132506789404901) (lf 3277173))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 14430134467) (lf 111225344864161882050265136)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 1810525) (lf 70927023743041)) (node (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421857) (lf 15772459235) (lf 3473729)) (node (lf 12684992683) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3408255)))) (node (node (node (node (lf 1351813) (lf 16644087928) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 8560262138234951729288) (lf 130307900350669)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 999917878962176150) (lf 1024101)) (node (node (lf 12819112095) (lf 14630469716) (lf 12819112095) (lf 12819112095)) (lf 864795044787617948) (lf 69825364451415) (lf 3162371)) (node (lf 127005338427555) (lf 1597507) (lf 1044961022799544484) (lf 3473751))) (node (node (node (lf 7379382255801213173892) (lf 15301927012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7084346957107568115856) (lf 7449862223) (lf 69826572574767)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 66526963769429) (lf 136904768684216)) (node (node (lf 88521357631641) (lf 14362312790) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 140202699579551) (lf 3211535)) (node (lf 6789194545579406164104) (lf 1026932878448541828) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 270353) (lf 1187964) (lf 270353) (lf 270353)) (lf 3557072917) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 1117015867454455960) (lf 140754602934462)) (node (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751483038) (lf 123709890961617) (lf 3359031)) (node (lf 129204361715875) (lf 127008023060679) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 981902380672499858) (lf 141303419363565)) (node (node (lf 10537361557) (lf 131954281152576) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 53332555767885) (lf 70926889590849)) (node (lf 8412490009117514285188) (lf 141300197744825) (lf 15504007363) (lf 3178821)) (node (lf 15906250925) (lf 119310502125765) (lf 9150666052579047833768) (lf 3539327))))) (node (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 128107668906183) (lf 129758144512170)) (node (node (lf 99516071190675) (lf 109962437656616) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 1540282755513507910) (lf 9445818464107209818288)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 123709890977997) (lf 70926084087873)) (node (lf 56628003282983) (lf 106115557171361) (lf 1876069) (lf 3424585))) (node (node (node (lf 581639) (lf 11275395112) (lf 581639) (lf 581639)) (lf 62126769446953) (lf 5436448837) (lf 1080994218402152620)) (node (node (lf 100615985504407) (lf 12080283700) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 53332287348821) (lf 696373)) (node (node (lf 12819095703) (lf 16107044948) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 140202833862875) (lf 3449251)) (node (lf 8486322021408760414342) (lf 15235326147) (lf 1612349146718330950) (lf 3318163))) (node (node (node (lf 1679533) (lf 1015815) (lf 1679533) (lf 1679533)) (lf 12282405043) (lf 16040714439) (lf 132507192090799)) (node (node (lf 84628054252200188107194376) (lf 123157516910646) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288703129) (lf 66526963769369) (lf 1720445434923434078)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 106390194929471084095537184) (lf 3424537)) (node (lf 8560118009301034107016) (lf 56630151028807) (lf 62129454243913) (lf 3285391))) (node (node (node (lf 1450129) (lf 105563317338136) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 121510733439131) (lf 70927023841393)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 96718788228421268288241712) (lf 9445746397716005191888) (lf 3391803)) (node (lf 1053944579064430763) (lf 7896134315035445444742) (lf 132506789388489) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 1089620) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 128107668906181) (lf 68727060930667)) (node (node (lf 810733704834072708) (lf 123156577386536) (lf 810733704834072708) (lf 810733704834072708)) (lf 855785096552431766) (lf 119311441748119) (lf 1859763)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 123160135041180) (lf 141304358772929)) (node (lf 96218610196643) (lf 106115288670369) (lf 125909316706469) (lf 3375445))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 106114751783081) (lf 14832738501) (lf 62129856929895)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 53332287348809) (lf 141303956185305)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 140202833862815) (lf 3383707)) (node (lf 31339370061833) (lf 1613893) (lf 1612349146650951718) (lf 3473761))) (node (node (node (lf 1433735) (lf 12080783412) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 136903762043081) (lf 14093889002892771967038)) (node (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 123710025212121) (lf 3375401)) (node (lf 58827831861283) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3457393))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 8855446076609906933904) (lf 62129454063665)) (node (node (lf 120409073868947) (lf 12885590080) (lf 120409073868947) (lf 120409073868947)) (lf 7010609527555859234970) (lf 122060556427418) (lf 70927023808609)) (node (node (lf 99517413499043) (lf 139653681234026) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228420168508112928) (lf 9445746397715736690848) (lf 3375425)) (node (lf 3288703013) (lf 8486466157489704943750) (lf 128108474212521) (lf 3539325)))) (node (node (node (node (lf 73733) (lf 15436128358) (lf 73733) (lf 73733)) (lf 12819226795) (lf 8560262142083443769540) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813353) (lf 122609976631447) (lf 991333)) (node (node (lf 2080595991) (lf 13422788680) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 69825498701911) (lf 141303419248833)) (node (lf 127005338443943) (lf 9445602264933595480224) (lf 130307497435301) (lf 3359063))) (node (node (node (lf 79791760533807327459983364) (lf 1106004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030833321) (lf 1695823) (lf 62129856897103)) (node (node (lf 7896026202252887867526) (lf 12080611380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974297) (lf 48934106505241) (lf 140754200363224)) (node (node (lf 53330676293661) (lf 128657222615126) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 140202699612367) (lf 3293453)) (node (lf 89464347826477860678565896) (lf 125907840344261) (lf 1071984270166999238) (lf 3359079))) (node (node (node (lf 1695919) (lf 1187924) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 7969822186296669536392) (lf 105565599039546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084382990303170461848) (lf 136903761928345) (lf 140203773386943)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 7084410014100092207262) (lf 141302345490649) (lf 3522857)) (node (lf 129204227498147) (lf 127007083520195) (lf 136904835916005) (lf 3375481))) (node (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 14430134419) (lf 111225898279995991998988336)) (node (node (lf 2214830107) (lf 125357211287616) (lf 2214830107) (lf 2214830107)) (lf 846779546229620890) (lf 53332555817045) (lf 70927023611969)) (node (node (lf 125906229469349) (lf 16644014200) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744829) (lf 15369789635) (lf 3506497)) (node (lf 15906218155) (lf 99135754527527676485877768) (lf 9150666052579048063176) (lf 3441023)))) (node (node (node (node (lf 1613957) (lf 1015813) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 8560262142083443769480) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 972895731106496662) (lf 1024085)) (node (node (lf 14966595743) (lf 15033172052) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 69825364418639) (lf 3195139)) (node (lf 127005875298467) (lf 4765294659) (lf 1062975421309026468) (lf 3490135))) (node (node (node (lf 7379454313395251101828) (lf 15436144742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8855234388183685070992) (lf 14027448519) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 109963377180726) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184567) (lf 53332287332377) (lf 1153058409375531192)) (node (node (lf 123705863954589) (lf 139652339056726) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 8265145767599913156766) (lf 3260687)) (node (lf 8560118009301034123428) (lf 1026932878649892996) (lf 1071983720075411622) (lf 3506535))) (node (node (node (lf 401425) (lf 92369177608216) (lf 401425) (lf 401425)) (lf 101716973740197) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 123157785346106) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881812010) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 15235080355) (lf 128658296356966) (lf 15235080355) (lf 15235080355)) (lf 9371810785588483047582) (lf 141302345474265) (lf 3424567)) (node (lf 129205167055019) (lf 118211393151171) (lf 132506789404873) (lf 3473785))) (node (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835849238) (lf 51132995510293) (lf 141303419363561)) (node (node (lf 12684861595) (lf 136352327729216) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 68725987057749) (lf 70926889525345)) (node (lf 8412526040113757855876) (lf 106115691323553) (lf 15504007331) (lf 3260741)) (node (lf 12684992677) (lf 128106595147973) (lf 1630363545496281130) (lf 10201636888))))))
set_option maxRecDepth 524288 in
private def p1095575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95c55c4b118a661b82587c4730d252c3608d80fb02992c2e34d88a6961317cc35c47dd8bda1ae23cdc7dd0f361222542c6710f6f2a143db4b078bea29e23dec7d10c5a1ef42d64b0582ee1d023e5c7e70f95281e1db85988e63012c39d87308c4f188c50346258c4a011c3134b038d3a24aa580c19905111eee3ee87bb0b51173e2e78a6095ff1f8c3648afd864e22f254ec19f05210d6e04e8a9d15f10d661ad805306b12bee54387e294af15fc52b4af9813a12dc2454af795261b2257ac5ad0f761f743fb86c895e70f9c21f84470d092bc6095835c95df115c31785c70c1e19c2576c27104da04240464aeb8682029c1454ae991ca0c0447d499f933e007c2ce4ae7885a11a2572c29b15c70c9413c4ae18be6296256fc6a3114d1ca60c487290b4d27c601689f095bb19441a786da95b7133c4f44ad9824613ca56bc5e50b412b563538ad38d4a2482568c84500b11cee3f0873a959f256c351892a959b22b4353892095970d341484ac98e121ada33dc2270cf51e4e3ee8792958f093c3494ac5878228823a3c7dd0e8d2a4e54987f895871c3435d4ac185ae1af23c3c7dd0f0d1d963bd8764837b05dc0de4abf80f603c255ec5731577091c3494ab980ea0bca55bc18d0f39037e06f85fe94e312bc5384ab58c5a1802559c5d70b712ac62c68692955f1f443e74aad8b8e2852555c3c908ae0fca554c24d0d252a9e2b981770bb61672552c3270d912a8e31a83c9154328843634a9f813a0a74531832b153b29a413d4a9b801e004c23e4a9984f6263c13c4a9787922a56243879d15271f443de85a6952327cc2a347b18f661ec2547c69305d213ca546c13914c6151c545c7970f512a260c4827c950f19c43f8c7f1150b1fcc3e447ab8fce1eaa541c2c301b12a0631785a68e531ef4394876104f129fe2688a1c8e4f1eec39387f70d8d29f62eb866894f70f742f084cf083d29e626786bc94ef04e42a34a75831216a2539c4bb14e3115c2a24a6f8dea0cac4f18a2494db1fdc3afc7dd0ebd29ae3fb885d8fba1eea42bc85d10ad29a63cf87b30ec5299e00780110b09217634f885c94cb089c0da4a63813a1222530c2270ce5297e31886c694bb11ec0784a278dee289a52dc2c10519296616686b894af067c2dd47798ffa0da4396c72d0ef1295631f85a694a7145c3634a51827200cc15680c6949f115c37f867a949b1c1c22b867a8ebb18fc2d44745813a0c9413d47358eba1fcc3a247338e6a012a38ec09d04f90ca6099832906d9109616681c686371ccc02040e188e6274206fc1cb039e138406f80e1084a108c38e43198636010c18c428582aa0a141384a0588ca2812525c0770165292621684290b31291e326819d0b7128d636c86dd068e265a1f2c3e51469291621783b8948711d41f18a430b6e128c326864b01620162521c01307c616dc2dd864d0345290621783bc947f19343444a3d8ae6167251dc3430db928e61ed85b68bbf177c2dc4a3784261a023c4c7d10f1128d632585b69467144c2a34a31865a27ea517c32b0d9128b616786b8945706041464a298c8a2652513c517144b0cac3654a238a2e27ec510c9b1090d287e3ee879a943b0b3c35d4a1b859e1af23cbc7f30f2d286611381b68ed71cfc3e3876a942f116c21a4a158792169a509c5750d251d06124830b04d91c9602587250e8128463db87f30f09283e07784f293d711cc4f54a0d8c821b1a505c2b90d791cbe3978744941303bc17c4a078c4201223abc72d0ead1d463ee8750940b18843454a038c6a169a500c6350b8616a24ffc3c9090d275e19b89d693fb093c1a682f293f7145c36549f98cba1b624fbc3dd0b6d27d636389f393761ea24f8c21b00b127be2ee86b693db0b2435d49eb8a4612723a4c7b30e9127a62f886b693cf0f7425049e58c7e16ba4f1c7f70e4e1d7c13c49e18eba1fcc3b747db8fb61f743b949df8bea26fa4eec4f509d9276e19582788a5714ac36e49d984920bca4dec9bd0d951cbe39787f10d95275e127828a8eeb0ae435d47538ea60d9c394877493ab091c15c828a93a71ca43a949d18a6213ca4e7c5e305a21ae23f3c7e90fcd27362b985d70b6d272e26687150d6d272640f869f101926464c887f0938f175c35e49c585921ae24e1c24705660a2a4d4c4cd1351270612382b505191e463f48790937f0b3435e49bd8fae26ee3f987f0937314cc25149b7857e1ae24dac2bf0d7526ce39587548f17175c35b472b8e561e2a21ec3cd090e10f42d349b18f361f743fb49af85921c4c35c49ad8c7e1b224d5c24705720a324d4c7110d6d269e1ee85e1099e16ec346849e934b1fcc3db49a38e16135435d49a18b3a166c21886230091267e2ce859b08620ee24cbc447132d267632f844700b1266e0f086089333064c2f185ba8f871fcc3e14997843e01624cac7090db1264e0d887b713231fcc3a7498f8142027c0c5418d8fa21ef20c5c18b031a1c7e38f8000931b03bc276498b813a09ea4c4c18904f1261e2bd86928e7b167c2cc85ed02f51cd639e80410e431c8439a49858c5e16a24c1c5810c0d1c7600080410e3a1f8439949818fe61d724bfc24906160bca3f1c32d0d910f4e1e983ac8e3f012c38f87e30e7925f61d38600897b06642dd44b18d32248a255c97d0956246c258891e895712f4255893092fb24a449d84a7129d) (q (ReplayFast.packedGroup 6 0xf3a5bfc63511f12df62f586b696df0b4c5b74b7b899e10825bcc00d001200b25bbc5750c3e167a5bac03307f12dce2b985d50b352dc604e887a96df134435d4b6d88ae13142a243d1873e0f425b5c4570c6219c238fc0ab093906160c381850e3d114e229854496d316742cc820102f52d9e524824496cb02ac145436f844e0dba5b1c1890eb92d864b4845712212d7e2eb85e516a6115c4b04b5d8c6a27d45394b5b96b6247c254890a96b7129c257890496b326c43634b578e5a1ff25aac5e50b350d9e11382a306cd2d4e2eb85eb121d202e16986be8f870cb413d4733888e0f9a112c2250cf10cc6198832f0e651cfe16186ba887704bc1cc43cf8bc21ada157c22710150006000878081bf1cfc3e180de85570b0c35c4027804e10ec1e782a780021e0a150c2a1055e0a9c43f42a1910a0aac451429985320a84155889e853321fc14c888096a32d4449789410a3a24c2497c5150a2e24ba5a8c953127e144c4a241d383a61812220c441088a107a5a7caf30756127a5a6c32506020d9a228c45508a21cca598c219043a0592590c19d0b7d2c1602b8afd8c12204c0f14af3805e00ac24f4aef90ee21cc53c886895d704a405c4a43888a0fba416c98f1059280e193832d1179263e365884515f9212e42288cf14be2332424c12501e120b646b8a251175184e41689690c262562422c32d0d95210e22b803307ed21062248669107f014c2a0483d8b0620ee1258692907301440268540906f04a405a44c994d209f2261c8371072130c26488709073242c2638868906f253c43c84c5122920ce09480ba906315f42db406384961a4c0ac826c807b018c01e482f905e220414e885e905f0ab414d8862905b183c30a8956905702bc145482780ce07f40f88602904b0964015802d051d208e02280f0904300bc01685be903b1804409862a9023055c408481b84e209bc0ff817c9033178435e4817864a0a6c1b348158bd61af2409c60103ee18221b7c139055a0dba408c1f302f5202e192829b031209e4404c9e106cd005e14d8189036a005c2598a62900f15f44c748058dd2294a401c5c31405005640d80149003204441747ff901e20b23f9c80910551fa640288268fc3208441247d590261fca3e3c81d0fd11ece41187e08f4b20643ea47a390161f1a3cfc8030f651dfe3ff87a48edb205c3d14059902a1e7a01fc8010efd00a6403876c80330064014403d803200fa01dc019007500d600c803c802f016c00b402180b600d200bc021002d00d60108034801b003402c400b80160162004c00900b100564218014905f20e400a482d906e0052415c8310029209e4168014904b212400a47f3907600523f4c84500291f8642580148fab210400a47c7906600523d9c82b00291e9641280148f4720fc00a479f907a00523bfc82700291db64178014809f013c00a404d809a0052017c02f002900b60168014805300a400a405180a20052015c02b002901063b6804080031db4000404b8f8e012a3bdc7c70efd1d0e3f087428ecf1fa43d2474b8fd21d9a39fc7f30f451ce63bd874a8e471ecc3cf46a98faa1aa2025c73f0095010639c804080031c8c000499b8b06266a19ac6350669263e0068a428047008c4c7418b804a062a573c02f15e52a7623d8a0e946b00bc51a4a798dfe2bba525c57516610a161288284948f094454e4a4585aa2c8215ec2bd15d526762bf8a46933300bc4ce422b80be08aa09dc05d0275028e01180a287a3009c1e843cf804e0f3a01bc57f1331005e00b8036806b005c01a445980c21162520c5eb14f1265e164874088e30b14582406980d22b9a00fc01f148911be00f8a4088db00ac525446b80d211ba1f7c02f07dd0f9e01783e687d700bc1f543ed805e0fb21f4c02f07d10eee00f83ba807f00a401f446980d211c2122c06908d108fe034846c811b01a4235401b80360232047c01b011d019e033823e847b019c11e424380ce090a0a5c06704890196032814a82a301940a8403b805200ea0a9c06502a500f6014803c829b01940a643b9805e265a059c02b016502d601580b4817300ac05c40b7805602da0d4c02d0351068e01681a2817700ac05d4241803e0ee2048c01b012105fe0338240803b00740bf414f80ca053a0d3c02d034d06ae01681aa834b00b40d243bd803e0ef21dfc01f077d05f600e817c82f700740bd4b0d80ca2c32594c01b16512d2e2f686bc897312e45314b498aea18742cd4b4782720a941b44b45821a143c023832096871a0c221868a968307f41cd4b3f8af619543004b3d8af616fa59dca6310d52ce60c083c10b752cde16887dc966b26ec52f47c58fd21f12599c0fb07292cc630e860096370494179473b8e76012a585c69512550ec61fb83f9073e0ec2390c72112522c6c1628b0a8f4f055c178473780821e9c39b4b2f8a3a121a592c69105e52a1e27c891c8fa31b9c22b8a8714a51f3e11181c68eb71f3c3e887ae8e4324ac59282d1160a1daa114c22900821c843ad4b2d89ae1afa595c5f50d712ca603780fd011d2c6e5818b1b12412c9e0ae815b05e12c6e5828b1b114d2c9635088a696471fc43394b218072135c06c4b1f813a21aa58ec63512452c6e350892a9633135c35e476b9606248231cc18104f90cd631b863900961dac19a4b178c7e1b1a58ac1e105e12c4e1ea849e9573) (ReplayFast.packedGroup 6 0x332e4d889fa9993091c05582b70519331e1238aed1952003c6474cc58bca26ba5b5c5d316d5330e0b3859c97df0c045f74cc1859609c2212c177084905760ae81a29373055c0be450588e626e20c8c191051108a628282288bbf19242ef4cbf94d61b3a5c7c519171d32f61238bbc997711cc56340a3894e028a2e2c29b0b8a06242d487c10eca276a3cdc79b0fed32e623984ea996f1bdc28a8a24996b11dc3494c21943e3082659c2c30d7932c604989d4995f0d7c0ad82f8995b11e4349409b81361484244498d88f6263250cc033055a2862655c32b131512f62ed84bc995309c40368aec994f0eac1f44ca581de0bda067c0cf012112d625a8a96994728b426d4ca18d66071264fca2502722a4264ec3a70779326e07784f098f7171c63d4c998d4a213a64bcb2703453256350884e8843036c06c806d01750fbe20f83ef0841324e30e83b50c02111c1d64c91917623ac5b188e4991f0a34615828a9743042c00f80110035205e192881717420b7a646c1e10c0d3216138826d02123212645c24904da322618883130091321e125857904e209b42cd859d021210c4642c2030091320e12a82570fd1320616682cf007531fe26d803b083531f610f836100aa199a63dc4b7152d31e62bc859e98ef11ec23c87e898eb10cc086804898e7065c2dc4c718a7a31be1a386dc98db197c1a286da98d71c344e7485190a2002c004800d0fd131a62bb85790fd11bc637e89010de225ea37ec6e50dfa240a633c24b04920fe2632c5b90b6e0f5c0cf802e989f01e441b484d909a002c00680090efd13f614a827888ab115427e8c4e826f04dc280854698c71a44144828d024e02d2630c40f003d0186138807315d9000e001806097a7000c5e94bbf80062efa5bcc00316f1013e001804e9073000c41c404d80060132015c00300552096001882480a3000c028402d800600b2579c00315e500be001802e9043000c4104b4f80062d3a313c0030c4d2bb60018aec9343000c4d0473d80061cf2024c0030091317e086810105e931763178a9698b714743634c5983f605fa62bc0ff01e131560f981e298a7042c00d4c51803609ca0dec2c50379300e6018058989f145c2a24c4d80ca15b2625c2bb051d312604e80c0988f134c35b4c458be61afa621c57b0cae2fda620c6530db530fe09080b4987b144c2434c3b87d2128a60ecc1d034930e61078398983b087460e4a2b812628aa61bc51d091130d609c80c0986714743654c318a261222617c4eb08921802616c6590a6e1b8233fc6e10cfe1b72615c21b034930a61e48bce8ee31f9c3b84c2794d2122a612c7f7013a1d7c13f4c23895a298a5e8c5e50d6d0da65e8836898431fdc5134c1f844e19e622b8678983b08543014c1b843e0d7a60cc1df069e0be260bc6310d91305628886d89827178c35e4c118d761adc2f682d6981f1c4c2f886be981b068c2df4c0b842a0792199c333013209ea604c27106e209ca603c76504f9301616989a28f3f1a843cf4c038d3a1f82538c21300cd147e2898a70878b147c1e24c018a4e1b725ffc51317a92ff60ca833f051d2fee3e38bf98d2a1f825fbc1df0c052fd62668bf38e2a27b2527c72b0eed203e2dd864d0345001e0e181c7041e05fa002caaf149d000e00380050006203c3f04bf18ada1abc2b44bef844e205a407c69f101d2fb61e48a8097d712b454f4be993fe2a2c5394be78b7216fc2f083e697cb175c2ce4be3867a1c3436e4be18d3e1f825efc65507f12f76091835697b71d8c3918a6297b3054c0328559023a1b725ebc11f029d2f563838a7097a7187c30e804897a30bec1394bcf89162adc2d54bcd8792173401985ab179728441fb4365831202741e485cd00662be43ce87a113a61ce43b281b5018a0d9413f4bc98be210825d8c3c9096e00cc57c8bb107ed0fbe1d183ee978f0bcc0fa82f8978b0c041574bc382ee166a5e0c11f00c92efe0bb861f0c3a09b413881090091216642c800b00121f525dec2b905112e463db867295fb0b1c3a04aa18e1a2dba429c121016518ee3898b9087f31a3c57e406180160034015405b80c2016c1fc8852878b18ec1e28aa097771c544da4b7d8d8e297c31a895e8c7b1c542698b7c865f0cbc31e86c8973f15cc5cf4bb98bba1af25cec2ad17390f4626283d0974709445d14bb7855a04e41b64b99864e2e625dac3c907e52e060b38b809767082c0da4b8d89ae2052549c59b0b3e17ac1204a0d971a2472320c641078e2a4c506445180c211425d8c7970f092a0e26886bc93ef17844fb481989ae20621b3c0ab09a22a0a17ec2fd06cd2ebe19386ca827704ec2754bad8c361662408c8110c0d2eae23d82530d252ea61938b4785fa2d1a07cc4af08ae29c407c854a974f160c349474d8ba62dd209dc12509e1012e09d804b0e992e960d085be9747066c1444ba18e961dc21e8c03307ee0f441fc4b9f8bb227da5cec32717370c045ccc13906d1213e4278009001a002c3cf4a8789fe2a1a08ac119022a03125cbc00b007d2e563c483f29727002c3e345038f62151a229c50308a52e462f289b6971f113c2a54b8d918221ac48d871f88e6134438f4b8b8d7617ac26d4a218a3e288450640a38a2e1222035c06b01452e262b989cd07c6267a5c3c15b03c52e1626b8b7c9707240c19288d497030ebc2cf43cf899e))) (q (q (ReplayFast.packedGroup 6 0x369e34e869f124117de2fb8da710d612cc48f4da7894e12b443845f79262246c25f886c83771a7c48d416b82d616542bc8537069a095402b85f713f206ec2f78da58352059417584ee837716542bc82550bfa13bc17582e502ca06ec13688ad915a1a84693c97715ab1a6449548ad916a1a6445345f9917e233c46688cb14f2231a2fbc5790a6e0954369869308e616cc1ff840d089516ce2ca857904aa004c120842909de112c17583eb0b6605920b5c53702d60b94277416b8a6e36944fc85f90bee1034207856702d622b2382cd2712e625dc3828950915b2b5445646978d2e25da456c8ad116905ae0b5825519de13bc34682eb04da06ec0b24da58a6e004c36983bd077610a41ff844a8d2f1a5c4ad48ad8d2e22b2205c40b085209026d1c6951725368634e80589a1732246854d9f824e048417c431f808a011c18f40db81b62d2c01e4d9d88f213aa6cdc177058a09d2653c68d0ae6127c24e8445194d35fe0058d7e9b331a1c340820d03e217a411e46fd8dfa23fc37589789b2f194c3704d958d26092c126802e9b271a3c1384d918ae6176c2dc4c758ae631d26c7c89b10f625cc42189509b1b00b41484d8b84a201320cac195052136261a983550019361e1f1802e9b0b2fbc2dd44bd8ae612f26b7c0af1add1be637c89749b0708443434d81875e0eb26bfc009001a1eca6bec0af08ee128a1a0c34113e2091c159833f00060a326bdc6890d0207f411e4d59801a002400588008fb7091c15a8d588ba30c5c0a644c7898e17443ed8d4a9af307140e181f902fd35de12382b5186935d6629801b1ae301140818d709ae70c740228105021a35c604685689adf15fc2be802a82fb2bb400d804302f935b60fc80669ad710fc1f34d6982e609c26b3c1a106a60a226b2c65d0cbe000a6b1c03d01b11f6e3ed86ac9ac3259c44e88b9154e25724fac34d0dc115264fa85489abf093412587b29abb083c03344b58c7e12d26adc08b04dd35660cc828c9aaf0c5c18a80489aab1a343048813170d354e23c847b0ed9354616182c10075353e15a824719092f062b88bc10acd352e3838d4a9a9b05b42ce47278c7e1c9c3ae4d4b844e2eda6a4c16b04d91cce2dc87330b7507760ee800a8a7f14fc3704d478b7e16e42ec83e69a8b197c36d430f861e0c340244c758bb228e20c1c29b0306276a42bc85718e9320642b8c80990b215c6424c8b90ae322a63fc85718fd321e42b8c8697a7215c5e94bbf90ae2efa005c8570015002642b8008801b215c006462790ae189a403c857100d28d642b8a349333215c4cc49a190ae268201dc857007500d642b80348773215c1dc404990ae01226a1c943186625ea6a0c85716f20024006800b005e16f269fc51313fd34f6022801a9727215c0068b9295a3215c29b853915a134ee42b8177178616742188c849a7325d419588fc9a6f231c0c489489a6b089c0da87510ee62ea2699c32b04f52bde31a85c715ed15ae2b5856f08560232698c477016534be3888ada9913215c6444d2d8406080413a4b9790ae00345cb4c7b90ae0a342dd8c7b0b7134ae23984f30a0a13ac694c10119ed349e69386f90df62532693c94f0dfe25c258dc12b1635113e195832d1202265c47443c7878e113c1fb4d258d1e16ec4188cbf843a068a500c635197e2802691c32b0d9d348630386010432078a68fc0b7025900a642b800b001200340144d1d8c0218142c18d1b842e078a378c6f112ed346634f88a69a2f1efc39184af0a2e27fa622c1890b9a16aa55bc2d10e263112246c3c9096e2ff455b848c9a2b02bc1484d1382da2cc2688c65f0dc133de0908cf69a1f17542dc4d0d8bb216e2685c0eb05ed34060958d009a130d541a9884e9a0f05242b74d058c9e1b62281c1390a05340e266849a9a0314944274bc990ae17c423384d3181e159c16982d100762f2420f83a308dd33fe14a82a3110133f6093835699f713cc275810101e133e6021850e99ef01d40784cf590ae1b7463d86d88007215c004800299e7248c678c6a7115d2506543891f09f62502202c401080a10d2677c4f309d60404217850e986b065414442a5810a0a9461a4ced85820be40ad81a499d714ec669c6590db132ae32d86da8e6b087c33240c1852a129c04e80850272262c39a80c09927215c005800d00121f82646c41d083e10a41de4c7b824e0ee25f7c21d16f3215c5bc4185896e06125c4c581192520ae14e8caa8cc7175c5c446618de6334a2e5c2531055143642b80fd0091142e33080570cc50d9628580450a19061614d8364804b00940c244b58b9612d25e6c62f18f52e7625b8bcc97371bdc5ce4b998dee2e6202ec7031735012e02e804a97132e7c5c44ba98e022fba1d0c6f71751009e1d08026960b11245824b4f8d1a2d3a5fec5c717d92c862bf8b20967b160c64642bb8ca62cf208bc2bb17f901ae08b806a970f08545c34c5582ae3152429c07510a533a642b800b001200343b64ce790ae002c004800d0fe528e651c8ce4987f01d461f4ce590ae0024006800b104127c642b89f096f3002c5bc4ce3925625ec051893c99c30b0c5c64cdf801e05cc5764a2b8e8e1d440628a2b036533760d185ba99b70e941204cd984aa1a4a66bc51509f2151266ac4d1143506de01982ad036d334e28b8a5e99a3093c1a68288999f12bc4ff4ccd891a) (ReplayFast.packedGroup 6 0x1ab6649869515a112e62c584ab0b2a0c8c2e08abb06ae08440278687076609d43828dab0bfa0a4c16586ad1b9e1f643ef87d70e962abc0c687970bf2381c46e84b910c9381e1708ae9060223c447688f917fa23f2702c47908f62fea701cdfd1c0324ac6ffc6a7116d37f63508d189bf71a7c46d4df98d3e24b216dc05b05b613ac23c847b1bb201341ab4df780ae0d5a16dcacf0b2a162c02d835509d61a4423c847b005a0064015828d09de22bc078804501fe03ec1208a9304e6103c2f780d505b52e760c48b9c9beb091c1384da39b46324a6f9c531001a00245794df1815e0f7c0174def87fe37b2309c613175d37b61d183e69bd701d405a4de992da18fc4b24da99b5223f4381894c848b103421482449bcf2bcc41c4c0d8bc630326f2c4bb1261378e0158c8e8f8f1b943e34de1831226126efc53709d6377623c847b00a1208e006800910460ef237cc6f912f21b9c4b84dd786fa375a457c06f115d376e4b989010e0e25426d5cdab12ed376623c847b009d375e1bd85709b6f36dc4bd89730de6254245ac05300ae22d424985409bab084410f8d5706ee10a43434dd3808a011c18e4dd192f625cc37a89009b9f245c4b68965127a25cc43d848d11a51be637286f8891b02742464b5789220f9a45ac33f05061c6c35d461396ae2e6a306c6130c1a256a02dc05b116a2b3c2bc85951b9e002c076812b09dd373e12a821b1b9b076c0b24dc7869e0d440054dbb8dce36ca306c96d0c1a25ca4abc89112aa255c46489ad1b6b29ac5b148b580b622d456785eb1b5d0a6614c86ac8b631b2c364816b0c6a16c269bc6a711b533ce10f82170c052f5634884ea8e2f1c5c34348b580260eec12085790b2a011445a8b3f8256048c27748b5801e002c4f880f1042e13c4348816491630d541a9800a915f03f407841e78086079a2d9c5e516be1a8445788a9115622e445988a51a2e1a6a1bac5b312f20dd44bd46fb97fa1edc53c469b915e22a44588bfd11490a8644988e311f20bf445742878d4e22d2140cd37111d035e239849a80b72b3c2ca857900b6015c02a8013001e0a041b0835d04a21a6c6d78a93057e011402380f109de14442988525089218040f3816503020a1c02285eb0bda00f42f2800f0b822d7c6db8db9054209b40478b3f01ae129437d4b3f8bee1bea150cb5f1b6e0a842528db90df71bec34f86fd924a1c9c49146fb9b7624fa378cd57056609b234dc2510b2a15e402b8013167e17640cf824102ca011c0f343758df6254a18fc69512f10a8618f837501b2337a140cacf0b2a15e402d805700aa004c00783230b8214dc37784eb01e21a442398045008603f407f80fb15260904139840f08260ffc20685d90bde179c2b4844b0e0a18b432c81e702ca06040d4828705020d0c06c869b12ee25cc4a8889b120221ec15084c68d3712ac6d5869b0fbe06342d48cf28ddf14dc277435b87920a7c1ad469786fa0de434345b38b66371c4bb45b38dca1bbc4a844b18dfa1bc202dc05b002612c42f885e5077512c602d86970bce175459e8db50b66144429884b08d370a8435644b19b9612c46d68977122e24f425a896c8b67016c34b8db50026179c1208b3d008a17542f485950af2095402b800f0646170465c84ef0b660bac172862d02ca37140d483370302372c34d818d17aa12c26e5c9791b931a544bd4db58bce14dc3278cb90b651a6e3fc8db512ee1a6c45b4db58dfa1b226d3cda71b69371e374894e896312c44b14dc580ae0154136827300362bf415b835e9b8706243934d49859a35225afc91716be25ca6e0c2cd04d936d64ad86a5116d24d64bd893d0a2e25422d8c9490a2e24d20b5c9751272145c4a6405b9b5e05ac00983af159e17ac2ca82410b62011402385310a4a2cf402d4bd58eba16b44888bcd879224da419c96711f2252449a889312be21cc3308b571a95016e28885eb0bda00f42eb857900ae003c2e08bcd1066129435a82e300b6245c5afc97b127a25b44a889651a2e2ff202dc5c10bd6175c1718db500b50b8e6df893880b717ac2f6803d0bae15e412a843700ae003c19185c103762f540b282e304da023c6df8dbb0d961fdc3fc87fb0f0e287c42e8aaf0f62016c24484870126272414680d30bf204bc050809f16be0f241e5818b0eba24425afc5d712922d7c2a54dbf92ea25844b48dbd0c7e2a525eac5ed0bae17ac19185c1030206a419b8db91b761b2c3fb87fb143e1ec42438bd507921c9c4884bd58bae23e44a4892316a613fc5ea4dbb92a62464496896709fe2fa26dcc97512c21c9c4b44bcd84aa003c00d8db904e62f346db8dba979b245c4b9893d12da25945e6887a9b7717dc19181bb1b761b2c3fb87f90ffa287c557872d0912121c6de8dbf066e17e404e887115df2bbc43a4dbf99e60f2448588ed110e352c4344dbd92c20f244894dbb923225d44b78967179a21f26dcc25505c605940d483370502331c1904db79b6a25d4374894c9b6b1b9c6da483380ae01546db835f1066265c169808f01ad36de19b871b0e7d36d637f89529b6725d437588fc9b631a84353892a9b5f349c6d6c6951b571a7c49445b1997216542bc816b04aa16cc59e84ef0a160bac2d881649b4b15fc34946979b4e1a5a0b5c25500ae0d3429b816b159e15e42ca85d70bda3692567cda7159d36a638086ff11e9)) (q (ReplayFast.packedGroup 6 0x1a5c2fe4abd86ba2b3c1be83a300b626f42ca858b085e2b44456812b09c62af41ac81d306c2355c2a08217042208145abc50900912b46095853113e2003410f85be86bb2b3c1be83b30746004c00889bd0256016c27185110b2a162c21785330a4e1b5436b85370d2636244f8800d048a09642df835d0a1e042c08682751c1636ba53ec24b049a2bca4dec05b06fa048e0088479024525c66d98dd08de324944b8892c89631bc425884dc92e326b4491496b8216043413941d380aa074a4b1c2b51be9253e4b68917127a25945fe8972922b355c6cd437d959e16542c5891500b50a1e143892886f70dec1be856e8de3091c37848ff898e1a644a789710e0e23fa263c927123e1c1c47742b18d32249c48f888910d623bc15884c6922b10bc5498dae91331c3c683487984ea380a15bc2b71be91c666ab826e86bb087c6c142db85b6254437b890085b71bac37488f483a7015c1b041bd801a0024649800b1b41048e2798101024603c202dc2db0256074c0de87190b1633cc48a805b11321124006835d10f124560e981bd122a0b6a49dcc8904e5245636b889890471a84459471983a606f402d8b3f0dca1c6441188990dae112400683bb00a22fec468c5f10bc219a244cc6010c0a1a3417584f09047087c4be804e8e3313ac277868d05d6181a1aec5e514f9074e0de81d30b1633cc02d82db02562c1400682990bd604ac44c42e588e637ca16dc05b1b3a1f5c23d84ea85330a6412041d3837a016c59f81d305b637742758b05089232740238d1c85b7208c00684f1077a1a3414cc0471a41074e10f81d31a3906f602d8acf0b2a06f41ae8b3f0b16170414c85e50bae17b437282db05ca12ae1af8375932e380a19fca6b13590b96615824f0d2611e46ee87e1005626ac64a42db8dca0d3419e8ddf19ce21440068c9319d22e5c3d280151bc2089c380862f0c1e2e4214cc05b159e16540de835d167e0c8c2e082db0e320cdc468833f0a220dd43728bfb08f200341da84f10a4a0bac17280eb05d212ac6e28049040a08d46d58dcb137a0a62468c47309d614c444cc00d10f300245fd471985b62cfc38c835e86bb085c1088dd90dca13c402782e501d60ed41ae47198b16093c3ef86928dcb11ec64d433f931a13ac23c8bfa85b72cfc1a782db0a6e2b44006800917f10b6e1a78b3f131a377c6d141bd8e320b6c567859500b6170419f81bd0bca175c2f685eb17aa380c2888b3f06c2376419182c90d2a355c1da804f049a302404384b50a4638222f4c69f1b9d12d66db831f0d961fdc3fc885d155e0ffc2fc869f124a248c5b1888887ff25b4469896516c6226a18fcdf912f50b1e251849b09a2214a0dec8ad00b62b3c16d8719067e2f5459f836100ae376410d821f0b2a0c7c16381bd081e10341db83ff1aae15046eb8694837b3764108821b0b2a17f416281bd0d2a00d46ab83b5009e09340438c0887ff165420783ff07662bcc24f824d00da3022163c5110e322cfc19f836100ae016c6ec821f05b62b3c2ca83230b82179c2f48dd50d2a0b1c34b844d048a148c26e88790dca25b44bd893d12ca12d448b4879922a258c44c88d112762e7443c46e58dca372234ac275115e13c218fc5110b160c8c2ea85d90bb616fc37683a316ae0f9c24c89eb1a4e0c7c36587f9155e1a544b58915113225c44a7860f16d52f5659f8def06c11f1e4718c9111050dd61ba85251afe003400487c719250cfe16d833f0e322cfc567859500b636bc2eb85ed0bd606945ea8deb1be216cc2928d010d42324a6f8c2bf1356091c1368cc71bea0ddc064873e9bd70cfc2988c93068237f25eac5d70bda069415f85eb0b2a13bc4578df5197216cc38a89b509aa37ac5ea828c9617199c67246f9961624b2376c6f912f625dc37689729b7712746f880d698bb0acc6fa88af09dd1c6616d805b068a1f7c38c48b5929a25244a588c71bc2223a38ccb3f09d614dc00680090e0a324a1aec20500910b6e7068511167e0b6c1ae821b06b22b3c2ca83230e3217942eb85eb116a383c7008c5d1b6736cc6dd87011205383e4d582b91bea130c06487750dc63174495897b127a25cc48b896509522a8a62ec69f15a92c2e48c84a9127d2b564968905124e246c49183c915ed293e4b7891912ea24fc62e8966916b086c1ac8523116a26ac7014719915a0b6c02d8719159d25e634c8b0a8e33162c59f835d1bb22aec1ac44dd92f2137456a4687811201fa26ec69512f10a0e25883590646148c66482450e321a1c2618293056a0a0c480895112ee226c43d84c712e5130e1238ca905190a0e1ac8323075e170414182b50986103c1ff849e89871374261849f07821a545274e0d967e0b6c1ae805b1bdf3764275497992f225ac48a893b12c626b41e48a6b14a9363e6c78916949f23fc48a894f113225c443c80331a96293c1fa44b992de183c4ba42db967e2b3c2ca858b00b60b6c28885370dae14cc4f88def0b7e12e42f285eb0fbe1a4c278807b115e212402280ff1526362412c82751c170b3c704cdcf1c0b1a7c7024e0791ae237445d88d911c6220c0c288649c0b249448d88c1120a248c435848d124d1f7e23c87d988f61f5e3f087058d3e1ffa25cc2db159e162c36b8b3f0a6e27c42998def0b7e149c12286d50a22016c702869309e201ec06e88af109203fc25c825906a6) (ReplayFast.packedGroup 6 0xfa612483e90d26241c3ef82e702ca060459889d501261bbc4b2893d1852245a377c9070d3e06ec4918c2912090b9e17381db09de1bbc6284b318352056c59882f909d21b826f9c69f124537be48386e5167a181c3ff87a30eda00543f087d510020b9c27f84ef0a222fa26c1c6e51802376c6c183eb1802142c47f899712e21b94124831f1bd637bc6f2832b089e37c634f88ee9bdf275415c8c4b113137ae18f893b15aa1b2434f87f710ba253a6f2c8c10d3e234a57ac8fb1222257c49b88cd07922bd26e6cdcd0015314629c800a95fb09241858afd18a1376e59e80511baf18045c986689bab312c05a483f80ae20fa6e8c6350b89372e1c6897a976b2fe4647488b83ba2b3a3aecdd304d90fce3c3885d116a0fcc52a875d111636f449c488b90ba1e1c5da8db303120f244454dc991d6259c4ba889d12060abc46a429791d225944b9889b116e234c38b81890c6a1f8c14b89e295eb0cac57a4da3895625ea62ec87f11462b9444f4b7d91f623344af82af11290e36475896712ea22744818bc511a90af62c5869283bb36bc2f585d70bca16542c58da300b62a4c00f81dd008e01142f5801f0b2a372c70185eb1b3217b401e85d70bca16542c585c105923724138812508e611ec00d82bd071a1abc065839900ce083410781651bb10e361648a1d071a108462580d885c713545f942bd859209c44ea82bd0126032462e8bf30a2236dc18f8b5f120e0b8c0dd879b16f9372e0228dd31c0637266cc8da104e611ec0924dc5848e0ae46fa869302b2206a6d9c9111bc2221a6d1cacf00b636bc2f285eb0b16007c2ca8a93008a366434985ed08f6368c7014b5b9b52376a483cb5b120e379448d4dab92e613fc4a64b9d973a25926d1c047008a36846e9870d059227b436d827115da032c53883989b4309cc13682cf0035366634884f102762afa600c70b180129f63488a7c9b1718d45524c9195ca32443b04ae583122b921f4c0d71622111c1f44aab92ca24f44b989511556245a6c1c4730a4613aa15acbaf056a1b1a255c3ff14d612aa69bc2471a4f2d946634d1d96f2000c1474d078c1e2bea5e6c60f0ce5212e4258bcd11c9340623d819a97072e0c4754cfd91d2237c27f88da9937238c19388f8989704a46254c958656235a625c12109dd2f3652f88e694a73664301455194a62a94474855111bd2dfe116820496c300ac0168c4a856b2dfc47e4299848e0ad413641dd84820a6430086071726011400781dd00aa19a21f9c95f12222d845e683f283371a441488b79033600b21b7c86b11120dbc4774bb5917e231c461845717692cce07f8b32992306346224bb5917e2ed4465419b8d22066c1484c619246246c48f8ccf120930ae3488b311bb12a2649188c115122222604cd3711412f565ea88c097f73394590882097f301b40154bd5864a23ba5cec4ff1291077607881dd089213ba5c9c6010432181a5c8cb910c6a233c42288e69723238c42288ca95a3094c6c54abd91ae0cac45d4a53920623c452988f4824b13ac09284f0937b24f44b289ff122d22b619288d283a724dc4a581d313f5226614582890056066c0014805865a2302092c125115d1c5e474832d11a512ae474896512da234c31f87e286fb23a4193890083a7239419388fa80b7016c21781d31b5e0df423c83a70e2e2b3c2ca8ac7100a226445684aa927724ec31a863112bd24ee4b0863f12d122b64568c891c05226644c804891ff1494225480588f2201454748ad842e0844102489982161b5c7014805869e14dc006479f86be1c5e0958ad88ddb14dc32c844a81af14cc06b46d7849224ea2f3c12700050d76124835c85b30764303428783aa2fea122ce0303af092434941d380b610bc567858b0b2a091467981d71526074a0ebc01302462c14095800c83a70a1c1228acf0b1633cc2ca805b085e1b5c00f86010c0e17642f386691bba074c0eb80490a120b6236bc287048a2b3c2c58cf30d2e0d841418e028d2f2aec70145fd8c0211243344551900a237216cc8ad048e0d72143c245159e162c2ca805b085e0b640918a93050d104e4f08d4a881b0a0c1ab837b8e1a27b21acc79f19250b6636b8600850f091456785950b16016c2178123050e1424024801f18c2103416c847b0c0e075c5fd42d999e6380c55d828306ae22646ab837b04da09d4126801a850f016c0918245159e162c679859500b610bc00f8c61082617bc2f3835905b211ec30086590bfa0a1c1a3800b0aa117f61aa88b10aa10b6621782b18a1e0404279428786460b641ab8cfd023a036447f82b1050d15465fc8b9286b30d64348835d92d6143a1acc693107a09345fd42838d2620f4126804c848b2b3c2ca858b00b610bc4de84e302560df41d9835d048a0a0c2a885250a12154c2a7800d0092085c10882051c061dd46ab83588aa3175c095854103a62aec2d9428389c6148c14144dd89ba15444a686f511e9154637986f711f913764a989750e0e240a258c92d0d4e22e2141c50f021604347018abb04ea0b241ac424586ba2b3c1be83b3137a016c2ca842f157a091419185c105061bb426e42838646170414184b111590a0e095835903a60d842a0821f0422154438b4245915a016c567837d085e26f4291850f021a042c0958531001a084410f824513e22af41ae83b309c6165413a8283058a)))) (q (q (ReplayFast.packedGroup 6 0x1b2c36386ef0c6a13625fbc93b0d912dfe48b890509fe242a5abc5371a092d4e1a5834900152cce12b8ca495eb283c6ed4a71875a18042238dd687a70f4c0284a03861a2c9c55549b58d220be243ccc5f0a1d212e1278c828c8f191c5fb48498a0e2d5a420c00d000630ea3accd7d0aa908ae39d875904551f1e0238cf88ae3223c4a58b63118d15560f584a28633276417b821703c90ac60ff83208487283c01741eb8aee15e4015414b829610bc02d81d11b5d077623c800d034f03b4279405b959e36bc2aa81dd08f2069c0a5842f00b607ac60082b083d7052c21781a70b2a15540ee847907460ecc6d785710f8e17b400980110b16016c2e084f3020233dc07880490a1e0154029811b1bae06940f582430e2a15ac35a839503f60e62121c9710486081417d8319135637242558deb0d3e280c46d47c79a06126c28786b50216043443c46fd94062e0a37cc69109ce2f1a34dc04f0cc91a5e48f8457120915562ca858b034e052c2178daf1526004423c84f30202380c2a9cc890492368225ac69109e50efe444818911810ef636b824903e638420d3c14b085e36bc0d381d18bae17841df41a7829610bc6d7857103a2016c0d38c01096a0efc2fa83bc89c71a9c45144b5834e016c0a581d11b5e300421785710bda0ef21f9c6a711550ef62878b5b0086041c0868694834f052c2178daf0ae2074402d8db707e632741df83bd0bea069a1f9cdaf03a2052c21785711b6e016c2c585950bda2a4c0d3c0130dc6153c28485250aaa30344b880491bae142c0d341d19b5e0744110c5eb159d07460e885310a66148c6d7869b0296138c288842f077e162c2ca85d7057a375c11042599112248c46081890df908b644b8961119e06246dc42218bda175c2e0850f021604341108e03157609d416484b484430c7c2e0824f1bde1fdc42e83ff0d422d4a0fac95108ae245a0f4c30f05e90746567814b085e016c6d781d11802143c086810b0a7214dc34d84e30a220ebc2e0858b0b2a175c2f582bd15260044009800d1726257c34b8907111609640f4827483a32b3c34d8daf02961444217805b0b16175c2f581d1108220fc30083f3048107466d785eb0bda175c2c5869b0296138c288842f00b617042a785090a4a14a42a98555048201246eb800d00261be42858def0fee21744a781d1034e380c3ba8deb0d3e2f543e341a7845a26d41cb81a703ea08820e8c5ed16fe074234dcdaf029610bc2b8c5e50be20efa143c8d9110e243c45f8ae511d9052e143847909d6385c14383a7185e36bc02d8af5029615c456746958e1a0e5c53886da8ae314e423c84f10022315c60085330a220e9c00983af0b8216541d985d7057a241c445869704b21a540f4c2cf1c09052e57a8e170a220a1c1d38c2f1b5e016c70e805700a6052c2a08acf08f217042ca83b30bae17b41da8e0303d212d415c8d36896b0c7c6db884b0fee21743e38a03096907a61648d570d29052e5678e1d00ae0e9c23c801300220ecc1da808d029615c44b8414b80ae02342f685230a2217042eb86f91bde1fdc42e894f0ae214446f787f710ba142c2788849008607a40a582210302069c6dc8abb0d421a6a2b8c4f10e2a212459980fb0d6a15c270ec511181a386c2d983f387e62b3a2d9c5310a6a00321f9c0130bda175c0d283b31b6e0fcc65e85b29c3711243334c0d8a4a14a40064af5850e11e457a4b5383ae346257acacf057a257e1248e02912b231c27f88c087e70e9c1d18013181a0c7c6f787f70ff61ec456785c110ba22d41d783b3120e0fcc4b08b5312462e74539482384920c2c1648e1a83a30e9c00985c10766175c1da8ac70a161be40d380491c1e24ec0e887f70ff2088442e8aaf044607ec4a782f10492208c339860f12be2254466818915e9386e178820d07252dfe2ca83b5061e2dfc0244b339666212270cc2db12f6254c38189029c2f384c6d74e158d3a23da709c5e5159d382e363863f1c151c76460871d10d5384664482f09c1f1b2c7058a5f0ddd2dfe0e88b7e9c1b1eb42a34e0b91f628944664c2f88f204ec6178b930019293e45986a7124d1be637c8a4e9c031bfc00a493792be25bc4888937129624ec68b8a149bfb1c2456e42ed8c0e0bb43494b1584aa2c521f4c25507d137be49d86c69b9b233419588fa9b5703b417c4d3984aa3692591ca5f0c622c8a598c445089216fa57ec2550afe37340ce800a955707540b24a1184aa1f7a419c96712c21364419495792ce227448c893f11aa240c0c2887c850f0a1c701488b955628444a747df809e01440268b0a8ddf34e446744d991f20cac465446f837624f2207cdab124d063e348868d031d0fa60f082f885cf232447b832b12ad0a1e445824900b60b9c217846f003e32242ca85eb05e2276413980ef050e1432173c3e9081e0eec17385d71b5d0b9e445824900b60fa420783bb0b162c3c3728241008a165457e8dfd09b2136c2f285ed0d6a36845ad8def04e21a4c06487df13aa1bbc1738b3102c937f61f4840f0776165444586e5049236bc35a84d515d9063e005818f1b990fa61f48ace9bf314e42774d8389d20be2628c0ed185314a427743e99116016c37282490b82162c2ca8daf0bca175c2f685eb1526265c02284291b42360c1f48ddb0e361dd434986ef863e2d6c2398b5f1bd6379434f832b11dd) (q (ReplayFast.packedGroup 6 0x385c2e08145126e137c4bd88e5095636dc5fa897091cb137c4bd8e1712e618d46d78acf0bda226c2f58917125624dc02d85c10572091c38f8e6b10f6337c2c681790066130464780af0fc228344a884571779137e49b8473028a36bc56785ed0bd6385c2e084df119f0c7c49d8bcb17ea340c4b883c1119e23943078a81031a21743fc87cd15fe397a472cae911c92f2e6db893b119e25a46fd860f12761a7c460869715f525a634f8924919f25a444b88cf1b6a33e226fcdaf126e2b3c2f685eb1c2e0ae4123871f1cd6337c0bc8c8f015e283426f831e941b1c7c12382b908e62fd42668dbb1ae635d413744df9b5e2b3c2f589570b82385c6d78acf0bd617b40a282b9126e24ec73f82470e3e337c64780af005639ac2c68277090a016c26f869f123e22245068697006613145dec5a7078211cc1d645a79796169a49bc1451b5e2b3c2f685eb1c2e170449b8973125624f448b897b12da253c5af84a907921efc391848b01262ef44698e6315f20b8c43d4bbd8572091c2d68c8f0dc639dc66f4937828a36bc56785eb1c2e170449b831f1cfe1b9c7434937926e0c7a538c093191d24de4ab816b1cfe1b9c123869f1bd6236c492891b06460c9c2d683c9177a23bc049818117e612945e747d199be323a0b5c31f02d624dc3e889578d3e24123e8c60f12761a7c48f87d1123516b64d589d503020c8c19f898482d7241c49c816b1b7d05166d78acf0bda17ac02d8e170b82317c1c6814518ae25cc49e8917113625ec4698bd30c6a0f240c487170b5a38ac68b887b01b7036c4a8438d8aea11cc7378a7105061a4c2688d9508da128a0a2cdaf1c2e2b3c62f85ed0bd6016c62b861f17a60e344248d9d01b605144ab8d5f059232920a2cdaf0bd6016c62b8bd301b6317c2f681450dce3a225d8c8bd0f1a21de164832d8496337a0a2c8e71272225c4898dbd119e21dc0c4832d1c55036e16784d50116051406d438d959e385c6d7805b18ae164c5e9861d18be17b42f585c11b6e3a244ba893f123222744a988d5071a115c1648d57176209d4045887c9d1336bc62f85eb1d0f1a7c4028ad49d0b217450a891a98bf15d42f6805b0572091c55d8ca508f611e42cf8c5f02e63a0e01589aa9cd70ae473548b1848e0ae445889d5177a22640aa80a7198d3a0638686dd0db219641c84e7f8d3e249a73ec91f0dfe249a33fc0090cfd39ee493888911822f144774a3b8e1a28ea603c7c1053e02746034e798a2e184a715caf9013a0a7c71587a09cef135439f44b7895212dc4354e758292135406c8421024e0e52739c1550059288e1e48a229ce3091c1a088989cdf11cc694849c9cdb0ae441e82471b8a1a4c647858117f1074e0e9863f0aa139ae38f8cc69cd323bc46d8905118232444444805900a236a4f5c4cd08e634a44f54911922218fc48c4e67924a18fc4964e6580aa01142838a5c9cc723a448b889b120239444694e6191de24144608e51111133de36c8cf70db91b7e33286de99ef33dc39a4d2989d634a427947cb860229843e586c29cbf238c47388e50c5e3976473888314c2235a271c4e311dd252e4b088fd119e2b9444b4875929604e443a496382ee258a34dc47b08f2377434d4df780aa37da078c055002203c42794b7d83fe03fc0244ae995d22df272dc447075a0142332c05500a61992387c70f18dd34ae5e985091a55396662a86069caf19643004e21909213aa695c0e709dd33de2238d2a961f36743e386ed9b3a33dc71044698d1e163413641e38aea015c40986090c02078c0b0861d002611a43768b0f07d539560b9804c9c931b7410f8e489ca7047409380d88e330b1438c4391868a0d1c6494235846a0e42728c3c91921393e54e804c9c9b0efc13c88c09c8f248c1df871c9c8b15d4679860318aa167a089c113009519fe005800d00b1101e29984071c8d179e480895111a624f4722887a880f11cc71e840716ae19fc32885e69c97238c46e89ff11b1391e23985331c7a2d5c33f86511c8e2102724c3551925391e2998ad89c8b04e46244e438a4e14240a3856c9c7f266c02741d983b238fa720c68d141d38fe301868f05f138f629986d88dbf0d1c29c86de9b7311e46dc4e3b86a2371c00680090ffd26b63fb875f10551de63bc89ac9c7307645994e3781de014271acd57072138ce0f081649b1725cc4808d8b11d138c6081810504dd2aae12a8aaa9c5f095417b4e2d842e0bca52ec4eb14ba13ba715c76504fd38a60068858872f0c3c19c839694cf299c12b86929c4f1b943ff419184a20642712c8a1175e228a711c30f1371388600985811a41387e2c088129a17092468580489c3b0ab45cc4e1188e603bc12b8a0f01c20be429a81df001138161248c89137137260048b9693730bcc17880eb137136e62c083ac9373076402441f383e626e208dc11b01f703ec0324d7d815e0f540174d37937637ba682cd4f1ba60a6267cc8e70fc6233a62bc57518ad29c62ba8a711b3a33de279810117a52ed6123859f04e215dc2bc8bb4994b164c30e8c84993b164c30e8bd31aae320e045827498bf116430344078946101c24e4c578b3e30ee0bc81731a412ece6a98aa90ed91e3663b8aa90fd1109e392878d084d11660ad8c1c830f061c5d9442787ea0fdc2138458985f091c2398abb0aee15e42c68bb51b25016e2c8805a8ddf) (ReplayFast.packedGroup 6 0x2b3c0148e03036223744b8869f063e3a1c491895711bf134c4ef48dd81b61c4403a8ab103ce00d44088e0711172ac401a88110d3e248c730891a902305dc1668c87038e070c11881aa83cf135416786be8363036c600870b0db22ac410f81b103ce0d5a376c4d5196503ee2b680fb09dd06c606d870b18021b6410f81b106ae15d46958e590b35193e2ba861b1022166a0e9c2d50d7d01d63888c4680532b3c01488e912ca24ac4a8893d1202129c03a8e1912f624d41be8baf14461fdc48b875f143e121c1e583cd0c9e074c469464f8052254403a8965127a25ec70c892b094e0df451189171c062b645674425947613ca0e9c85b108e207c5f58a9910f60a4c5c640759c0600a44b2893d159e036c0e98b5b084a193c73182b9048e137c34685770af213cc3f08075191d193e4b28973122e171c4a88457125624f42538acf01b605dc16686ed12da253c445862f10ba0ebc3e685a10c1619c2212cb5b12e62544495893d094e24044748ad911a6193c018c3250272027414e87450ec61d7c3a48773018a352c1b680311136088c21246ed8aea1bb2327cae910f5074e4ca87090ca2193c72481e7192500a66f98029120e277470c81d31736236c46f8cfd11ba23ac46c88e70a2e2fa20e9ce0313ba00a44838acf01b62df45cd88df11ba23ac28b81d31362392a5cdc02913ba1a7c5cbce19120e247c48d88ef125a24141938a2296fb15d430d8c3b0b35137e1238abb1a7611ec23c84df133d277634f89dc96832b243848ca293bb00a456780db1c0627745588709124e0d1c2ba8abb08f611e43ff8a2982e6267a4eec91f11de1c0c46d80db00ba27741678a290aea255c376c1771a762f0c4cf86910c3e1bb257bcb931cb1277646d805d123624141e48347124e39a438482d50d7100a606d80291c061a7c4ee84d71435277670c892d1236247c46d88ef064e27ec3fd87b10a2e17dc02e886b0572091c4f68139147627742a34029805237ea574c2cf171900a656780291c062b6615c8247171a28ec4f684f2957f37dc3704029959e00a434f86a08ccb19942798a3b157e040427546658cca2b643704865823a0542350c9270d36017416a8b8c80bb2f5446088ef10d60a7402e40c18aea2c3c1414029959e036c4ca8ac90e12194432784d70dba0c8c35088db11be237446b802910ca0d540f388bb01822282350c7090dba265432780db15d22ac43508d0895d31c2436e832301b61ae4149869f00b9079e38486dd01b626543288a2915c206a456c868d0d2211ec23c804d02e626840f3816480bb247c48d88ef118221ac02e89e10e892b7e23984cd093a340c3858cf490171c5426a880a95630ae435c4745853a1d12540c09d03122f3a2b2c23b038a071c0aa81ab043a086c3448565073129764ab8922915f23bc5ea88af1181293623984cf15b22102472c8e511b528ee037826f04e2374c5be4a0d83fe01220e9ce1903a527b6123847b08f2318c7398aec80df01bc07e801a926f0b5435e48e5925624b45ea888910d623bc72689e1173522be14e805c90b324ac4968889123621ac73c88ee90772ca40694809926a26f23aec68d0c0d1cd60578c8e8e0b241c382873511521a9c48d473595460f2428b8af7064e23d2382c9050d4e229237bc92d123e1bdc47746a58d4a2b7a37fc94712a6223c4638dd111e9036e06d86fb9be6259236fc32319611a6e47787011cf513f640484fc81b7036c701456b8e2a13540a482d30ad6015421040598012016233ac793090516264b9863512f50fb6219862a83c715e441d41b18dba1b646fb8734835f24ec317896e828b16342c48bb481b736bc70b85c1159e016c2f585ed028a078c47489731256245c44d80db07da25b449e894f0c5e12a41e487bf0f82217439187650f9a122c04981b111a6398c0c48af90e1a0b2436f89ed10f61b7436c84d506460e444a8827908ae169c0d786750c161a6c346858d09e622bc6c9469b8b3e05cc34d8ddf09e61a4c1adc101157d06c615c82471476323c0b98c790eba321206dc5ed113617ac48b805b0b823a042ba8901044e317c469818915ca0a6c3b08aaf13a606c40da81670066167c43d860b17a6293406d41e3828a36bc567805b1c2e23940f183ed06b6300438586d90e6a19942218df71cca390c1648bf31aae012452e846902f215845a0859e87db36bc73786af19ed0d6e6d785eb1c2e24da1a3c9250df624120f1c8e5028a36bc56785ed0bd6016c2ba81e313d6300438586d90cb619641f68db9068e0d5c69582830b3e11ec72a434798020c8c1b18c050e1e2ec400580091ab22e5c426835b0f45078e567857511ca05146d781e308e639bc587869309a23654141846d0a09078e47281451b5e2b3c2f5805b1c2e39fc0f1865b0cb20fb46dc87050dc636a437f86dd068e2162382c1451c2e2b3c4728daf00b617b438289698d3e255a0f1cdaf0db21ac40f1440d911e231c5e288f483c715d46d785eb00b61b6437081e30d5e39141f68ca51b721a44126824b009e10324abce7b11b51c163868a350dba1b646dc8347068a196400580090e0923960a28daf159e17b42f58e170572091c61788e5126e1c2c4d186d9198e337c34d8ab0926f39fc4b489570d3e1bee48f86fb12352396123805b0aea329455d8bb508f611e426fc1731bc505166d78acf0bda))) (q (q (ReplayFast.packedGroup 6 0x240444d88d310f62f6c572469b8d36000c5bc89aa8d370d4c09445059cc624f226fcdb1114e137c477892d0052144437b8baf0fee24ac282871b124e1dac56c89050bd62ac454c805c8a0b00a458189210bca2df42f2892b0dee247c34d82b90d7a2e5c5c688590a0a05dc2088d0515ad1a6e49588ef125a144437b8baf0fee1d7c02e88c115ca222408f8b9689bf137c49545cf843a1b6a2e1c5c30b9e1edc53a44df805214e429b8a450a22345434e89210d4215d426f892712361a6c68b85ed02ee241c482869718c216741e485c70f3a0ebc5ca46a1924e23bc18085b1123e0d1c4928a530d4218bc1a98d77197a22241b781810b921eec3b944df85722ec462f84df171a162a68bc92700ba1a6c26b89de9a2b246c384812915c20d4c02e8cdf1cc1344e16885f50d7d34362ad8420955b18d45564d0989a6119c55b803b07dd341e6bf86eb19cd1c0e118870280d31a24034868299ef1a7c4744cab868a32aa607c2d309ae303a522c009001a33da094c7090ca21b6a08fc4d7007217d422085410252047c5224d018012003400587a299ff0b543ee4cf780161ffa67ac62f1249337e2f884d71591294e67086a088a311442a547038be61a0a2d8c8ef0e06247a27ec6c50b610b6e16d84fc93db186c529458b88e627b2159c00f056505162c581449423095c50842e58a6a0b9222ac6f308a9335e2e48de0835f19b40d74ccf84a634525f4c6530e161b642bd852d0db604ac6728a23842e182200bcccf002d1f2e38087ca8aa31b1470744fd8d8a154214ac29509f912be2578a228c271ba43094a538aea294a510c29b1a691cd625d8be8879b0f3451042b384a61cd20a2c573028908ae1598e7080bf017c1154a118d1e284218cc2490631280e12a8a029967042c6b84b6b8de62daa5e4c713179111562538454994714a469548238672208a1e9cddd07a50ef602383bc990f11e468042a5897e0a92631c0131a4931763748cd6989f12a44ff4c478cb638fa387c52f0e1d06be2d181ae8eb31a343ac45558d1a1552091c1231b3930ee1258d48985f15cc6864c2b8af2344a604c4af1a7d1bf616e86fc95bf148c56f4beb8d1a30aa5e5c24b1ad1125e24b8c4e90af080c42b4b1f8a2e2c5a1d0c90b11da22941d08868961f1a3423c899e95330b3c56c8b8d120929763538860949b246c477886b0e8a23024f5c4cf093a35f424d42a198121bf457f87f70ffa1d7c39682a112261a9c62e491391de229c67f8e4c81b71a8c4ae40c1963e246a014c02913d6030406d88e58592380a212c91f0dd224b206dc0c10052036c3598e6e871b239448f40db8182380c16682b90052036c35b84cf084a2d6c489838d149a259444b8da2949b380c2128b5b01820b3415c869f14b90e3606082b9005211cc1c68ace92271b6467b86dd19d6196c526442580522b3c06d86b7099e030470182cd05722df407e8e19084a2594467c9171b46173444d442581b6380c06082b900521adc07e82cd059e0a4c6f9838b961e1a7c47240fd8db21b745ab8651149903060148473159e036c35e8a410d72134401a86e31c062e6c06084250e26244c18f88cf12ca25cc48b896d0b8e2a64123838b0b5a39ac39a8495005605e40f580fd07592a6654c8da2919f37cc48988cf161f1a7c48f491380522b3c06d86b9084a1c4c0608e03148211cc5d8838d961e32e400f838c919f03040148acf01b61ae421287131c062e6c35e84d1148200d42528473119e091c1c58c8f112e1cd424a802b03d639fc34f891281fb0ed46ab804904de03f408584ee922721ac482892511121a5c53c87cd0f0e36045ba438b82ee0a641c581c6919f1ae438986bd09a2290401a8a99119e225e48985cd0b8e225a489c9130b92221a54ccb9b02ee071c0e1822f03551de64828927124a230422b85c71a0d10960608e0300522b3c06d86b90dc61af42688a41006a11cc38d8b7d0ef223a4480897b1bd22a943fb875f1532091c2124a9992ca20443e7c8d315ca226a3bcc0db159e00a45208e0301821ae438d8b7d0dc61af426880350ccb1a7c282c8db1246247c477886b125a24947338301064e2a9409c87790ffa0ab4396888906d611b60bb87ce8183380c0148acf01b61af426886b908e61c3438486650aea2ec40608b0f0d2611b46ca85048053036c0148e0315322f1638a89c49677248c48d892d10d62304402890511120efc1e48e2a9533036c5678e0300520b245cd81b1153236dc59d89651256254449e897312f624d42c484a70d8e2a8c3fb8917143e338c0498bcb11a626dc1238bc513a92f2e4958951094e298c5c6887a9677036c56780291c062a6434f89c3859206c46db8b9b1246247c48d892d124e145c31a86c70fee287c56c8905167637944db824719c217dc244809313862f166478bbd86ee05dc14c4b3b971a246c2fb8b3a976315d455d4b9b82e6321a56cc6350b8e3a1254cc0db005223764d78e02870310bc2cc41b18e1a1ae203ac381038900a656780db005223744748965127a240470181b112f601d42c48971154a1fdc3af89dd11a60ae41238ab10dda27b435e8a3b0abe13b24eec74515ca21ec44d84d5137d01d6480893d12ca1c4403a8ab103ce245c01a88d310f620440c2889a83a713540e948dd8052036c70188dd0572091c55886ed0d7a28ec2af84ee91bb) (ReplayFast.packedGroup 6 0x10f2412c8cd1196220445f863f8c7e173454b48098bca05dc40880cd1981163e2cc83b5085e1b945f042b78bca1aac00b824905722e6c35e82810d1a15dc15b84db0f7605dc0bc858f0076323c61f81eb0632283c6448a4308c6106a3ddcc8b0f6f18841db8ad6856f179415c8b9b050215dc3468249056e05dc3dd8c8e856f22a431085e505722e6c15b8ad7010e10bc41c84ea85030ae412488b3158e2eac6478479005505ae27e8e191c061c6c0b58825101220cc25c8281123e23bc4938925111224ac28b860f0b92089c59144b9920625ec4ba896f11aa227425c81af0aa3172466b87b714c10a0638d88251012154447a88c7065620bc1404809859a22aa2a8c5170aa21fdc50f8825101122ae5c586b89013145c2fb8de51012298c4558866904b1c6c167882516be1a7c4918347124d05ae55885c10bd605aa27ece030d56005c12488a50fb10a064a9828110e2309427e49338d3e2402454c2cf115117f62ba861d1726375c2fe8b8915e922ce2f682cd1a7522ae2538517151a1a7c43d48a984923224645826f02f2022c02448258bd62cb2404c4a70e362e7427f89010b1224d441287f7143e308c404887b0bd60b3c59647d99426137c3ec48a583c22cf430f861d1a1519e62e386789117241c67085f690972de4006800310a2212c5654859978e0792421c24f051120de4698ce1122d20964bd89351a451ef61e488428f7702940f5409f8bca027a382c92b0c16183c49285750d36395c2e88705148914066fe870916ae174452285390db904d628081350a8d1dae1278a5a8e6318bc22b8bfd0b8e2a1234dc69b04ae03bc60c470581da0fa437d4059869e371c1a8800d00b11bee029853903ba393a37bc34f06a2339a350c4d70bea24da34dc65b03be311c31bc5810c1117461a78e3a8b9f1f1c1f6450593360142145c24f051633b414844df8b0232b21c8c5f116310d1626985eb0d7d0ad616487151776091c1a082890ab230e468e41bb8376028a142c29b13b506ee7018acf0df606ec01485270a220a144b882b50fee287c42e83450572062c1c8843d189e137a21ec69f122d0e4648d8927155a24121a2c285005214440dd852712e20ad43fb875f068a0e4426f43cb8bda2f0a1c8c971056a1fdc50f875f189e1a7c6f28901122e17ac4ee4345925629344ab84d5051f17b44df42858052149438885e503ce2ac4142888b006a204428242858e22134c23386bf19020fba0ddc0290a4e0c7a0c5c4d31029047e0bb8b9b0315005e00b811f12ed062e0e381c3041e06aa08fc0171b59027e2ba8bac802f027c00b40a18dbe1b2a04fc6fb1c06028c1a283291b6e00a4288809f014225444bd89730b121b1c3fb8a1f10ba338c04989d513560c8c0c08a010b52256c2e4828f177a226a050c69f0ed60a144e1409f868a0ca46db80290a2206ec49e892b12a2207c42d897b12e616244698717094e1b1c25783cd0fee245c50f885d19c6298c24380a1013e21ec1e5818b023e16a42e4889a837706ec1a28329159e1a7c6db891f125a249c46089c3146217ac3fb8ad912090d1601485110a6e14e4194843d059206c41bd83450722137e34f893c87231704252870d159e1f742f5869f0722234c44d89bd122e1b6c0c4879d07921ef221ec70d05920d0c65e85cf1a390d16386837b059229144958927068a1b6c32d8213068e0e641c984d70ba10ca66628ace851f2ac4142c5c10bd6317c0b5c16b16bd005e00b86fa84a71a7c4b24017802e028e67b88da802f00a42888db109be1a6c00b883f09ba2bc419480a3115224fc4788939197a2ebc31a81810fee21742d485c10e362ac2051c029002e20fc578869b09ba144421e80a304a632f44ea81a5001e0a1441b80c90e361dd2129c8b91156228c43f83271c4a1c146d387fd19c21cb46a5886081471a6c00b8029107e2bc421e84dd0a220b040518cbd13aa0604049825312a623d41938baf14021fdc4a38a1f1696129424442538126137428884a70912287c3fb82b503731a7c4bd40a3907e2bc416081910a2222e445588a3064e389425784a70fee1fec4528a1f0f62047c2fa80a3090e218404983c102720a3c145854b03021a3c129844d1402209456683b3083606e42ce443d89ba22cc47e894d12ea275419389fb01261fdc50f80a2865336c426f869b002e00a4288871b1c061a8437b82cf09ae088435f4133859a2caa018ca6314d21d1200bc0290a7214dc34d8511002e1a7c49e8951116e324c4b984a705720d4c5d18d77197a27546ec889b0302024c2e484890f3a06344c2896d00432ec4736401796b61a7c49e895110b6211c48088b7192625cc46984a7040e005c44d8031137a245c3ce87a1143e0f2422b85c70f121d943d68a9507ee152c3a28637004204cc398403192a224f425389730bea277c26b8acf006221ea00bc5c9044e2b9414d87610ec61d7c4e9818d0e461dcc21e801706521cc234dc0290d3620fc5788e191c061eec4ea80930d3e24f44a8897b06fa332c67147bb9c32144435086f7023e1a7c4bd890111a6226c4c78a6d15c91bde37e8e190d3e24f44a8897b095e245a350c5f70d3e24f44bd890111a62a7c43d469b805214e429b8e030d361a8c350870915c22d042f288f7126622444648e5112191a8601485370a721a6c3848ae10a22337c2fb869f127a)) (q (ReplayFast.packedGroup 6 0xe843538c1f10fd0da646c8c1f110508b64e081b993e22752048c4dd002e11cc0dc8369094a1344267831f159e02442c68e0304921a4c14087d90a221bbc3fb87f90ff6217455787b110a60ffc2fc86ab116a0c7c42983ff0bf208b457786ff0272248c49286970e61214e44b89611126174c48746ff845a0ffc27f86fe8fb3005c2398a0e8b1b2b3c38d87dd059a380a057c1e505e90246127801706d2133c26884a50e3606e42398cbb0aee15e43ec80ef015e01fc2168c8f05721b940858090885b0b043ee4369959e23ec0dc871b09ba005c23986b70d7617042f585ed05260c7c4298511085a1fdc3fc87fd10ba2abc39683ff116a17e4355832b1c0609240f18a1d0d262bbc2bb858d194e04e45fc836890a7005c35b805b08e6127465c87c709e603ac0778853009207ac50e84330d26095439e48fb8e3623363ba8e02916316cc2c248ab80de0bca3b5c32b10110a46298853509262de43b5415f969e057c1484837883a0e9c64642e58a6214d400582e49067093c1a48c3490130cfc52a47d989ba1e943ea80150f661fcc3b68051009e01343bf87a3108204e422b85110e63152c4f98b168e3f03bc239839d015e0d2403f82f302120242152c89f117a231c1528862885b10b426c842d162e373237fca731b66243a355c8f9110a370c47d469588e6127442984f28373005c2398e03049220f4509869309be300c70880ef1c82038429a86950012306c0ef8b33062206e4302469586920d2c0de41ff83fe0072286c257015e0d241a58b7905190f361018320873b093c38f80ab05862d942988b53191d02e6015802d0519005e00b846e8047278c3644017959e02e47018cc50172380c16486ab002e0924185826f132e05e423880230e1a0dec19e8695019622aa011c0b91c060b24355801704920c2c137899702f205cc2388db70a1a0c6403780231246247c493892511120d1c49685c919c2145c1df8726804702e435580171c0611c44cb817302f20b24124830b04de143418c80ef00de1a7c6db89651256254440f897b126a216c4b9896d11361f842538aa3079a1bfc2e4839d106e008c393450d861609242fe89b90092143419d833902161cc43cdcc930d3e2912398cddd09e11bfe3cd8b168bfb1bfc2ba861d0bfa37746eb470585a62e3237fc61d167902e605c846e8bd305dc6e045518e122b8225cc4b912cd09ae13582f68a03252437f894c85cf25544ac895d11221724173442d92761b3a205c6a300b1090e70c86c683870d2c05689d4817302e456741b987da13c20b5cbab09be00b474140b98d56005c701824902d602e42f285011bfa1c245a08b570372070c2bb857904a6002412142538a72393a121c5790aee2f820e1c2490b1e06fc231804902e6002c4b580eb1bf106fe3108a0683731c242f28ac909be027c322840b13d902e60b586ab002e380c5ad81b90486094c3468579017206fc2f585ed068e0a043988b5b05021a346c98087141e14442f440b984861aac00b8e0302d606e45ad81770172248c4778927124a230438288890c5e15420dfc5790d1a1aac00b8e0316b6070c0df842d0e630b3c419442d8aee1a3435580171b26322c35e808709b6283c1db8a430b4210b463f41bf81de092416687dd141e14dc29c86d500120be41068215037d070e2bc8577003200b414082cd038502e612985790d1a090c35580171c0605ac0dc8b5b02ee0a0405c8824850315e42bb8c69002a1e943f0803f0fe60a043b640b9894e05e43558017049203bc50783190a2214e4135807f012602e42448ae90f3a063434f894e84a7090c35580171c0605ac0dc8b5b049222cc349847b087a05cc2c585eb00b631e43058253068d13f602284fc84a72d6c41282530d3e25cc48b873112d9162e2cd859d0862154c27ec0430c5110f623d8479002a1e9463b87e1007e2ecc3f982818c5e183c2a842438d56005c701816b0372092415c834d19a2275412185770af207ac5fc80ef077a302c17c42439c061aac00b816b069a275404982b919a2060444581b916b609244598ac717560a0423c858b1ce622c45cd8ce10a6e170402d89f5176a18b43058243087a0d1e4918927068e24aa121c949048623d221ec253048623f447d873111d9090e2d487bf10ba1c8c3e6848b1b7a0f245308886837309242ba869b116606e40d48243056f15d412481731c65090e12487d8837315d415c8c5f17360a020b5c6ab002e380c70c84fd02d6179415b81b90bee090c21e868d0af22024419c2670f8e1b92404c5790aee31a43d9877f0fc21f543f985170ffe1eee27f8a8c84cf092450780ef15d60c64133807e887b09242c7843d02e62684022896b062603ac68589d903b62cfc1af443d8b1e10f4231458f808605e44d04463991201240758318848706e470184fd02d6179435580171736202421e868d0aee1af426d87bb076e118c0bb8c7f1486090a21ec6210b32163c21e480984923224645826f02f201bc18c458f8c42163a0dcce0309fa05ac15b85e50d56005c16788a9173618840dc8923123e23bc49689251182289c3fb885d087a16840bb8ae9077e24141e489e4887b0ed42178e26837306e40b586ab002e380c2f282cf09fa0adc70c82490d7a2ba42528809087a209634f8950887b145c41282530a2e10f447d88850c7e23b221ec32b095e) (ReplayFast.packedGroup 6 0xbb40488acf002e1c4c5b78cb90bca02ca176c01719721f1c135823b08e62b3c0b182e502f615dc54e829082f711cc0b18693049205ec2cd805b0e790b962198628852300bc01584a284d72b3c00b847312be284a11dc0211c0611c456741e385a21c4c58440b3802e11cc0b18a9d02b202cc25184f3005e03ac20e83a30a1e0646219859882b3015402981dd0099024600b809104d6380a048c01700420afc4eb80b1066e172c4218473052220cc0c88b7916c20f7c27984eb01d6143c215842f0866112c6dc850b0e2608ec2f9868a8043024401485110042005c70181e302b22b3c2f2822d19aa0b944a488f912ce224c43988e30c262592172ce1905ca0a4c1c5897b054a29b441642e58076179470c8a410cca233a152c8e90f9e2402116c5e516f905660f180211c06005c2f989bf02b20b342678035023e2b3a0f1c0211c06005c04880290a6a14c40f18acf048e0ae42f28b9b0d7a124c64741e38be626fc249822c82b317cc1f94091804205642f88017099e11cc35e80911c06092434981e3159d0a1e1248da101d6057a0f1c2cf0492133c23981e30aee1a546f385310a6a03bc004815f191209943db41638af233620afce2d05ed024600b8159099e00842f886bd012211cc1278cbb057235441528287106e299c1ec83d5005e2d4c0b182f102be2d1424c84ea850f093c26784730aee15e4579828713d50a961278017099e11cc17684df13d6379c143c71f05c9056618f8021050e103400b80911c0609ac23982490d26386419f841302b2144415287f70ff621743d88e1507420e720acc01708e6299c13582490d2632e434a87c7083a16140ac816315da342c35986b5086610ac3458681042608f220ec3ab058d0e761ce890c88270cfc2bb8579083e144415287f70ff621743d8841311f222f447688850b9a1aaa209c4130743114420e8923124a22241d088c088a3252444785cd0ae1107615184ff083a151c09c887510e60e84431441f8af215dc00b87d9005e1552209c7a3082614443ec433f92ca240444d89171bd225b446985cd14ea0cac19f4287802e00841438ace883b220464f885e8827242c5bf88bf10d20a8c64f440d802e380c01084d1059e384c35e439d921e244444385c5117d09ae23982490d260e7415c82b3198e056405c85771b8a07cc037826a881315dc2bc87fe874317345b1438d8162000a17fcaf301662c4a163c473058e13ca048c091159d0bb612a8ba685230b0441982e5058220cc1484091802e024426789df1c050a9670584d90d950a8e1508905097e21a2150c4bb098a21aa143c4730aea027c30d864705da13cc27885b3003d04de412891e8123008400b80910be60fcc01a88111c05036e27f8900812311cc12782c1197615dc2bc80b901de172c4e8850c80430244010813701b60a1c28082a111d62e0c4b3890312ea235444e887d08262b92150c13700420a1c06d80910052144426e858d0fee1ff43af872d08120bfc1504287826e008404884dd1b9604dc0108017012200a428884dd0b1a1fdc3af8409050e133c2f582a2852f107c20e8429047d0a1e048813701b613740148511004216343fe872d05420a5c14986350fee1d7c1438853002e1fe45578531071a0a9430583a10d3e12aa1d0c5751bad0a9672e867108ae10344a842a38e361ada150c94911f2326c4498d4b10e50a5e06d80170122008409b84dd005214442c687f70ebe1fe45578297065a214c23986350542016c38d86bb09220a8c4b484aa854715d46dc8c570d261e34305824d1cba00fc57287f285431c6c35c429789ba293c1518cf10c6a0a8206dc297054a12c44968ae901b50a9614b801709a204dc01080910052144426e858d0fee1d7c1528da7059e1af41d084099296239a1d0c58d0ffa1cb43fb875f08e6102417fc63505fe114435183a088a3201449083bf1401102647c8c9b1126232c471829b044e1f0c1b68093025e127c20480d8874323dc4648ae511210bfe46b888311c2171445d42a5852e1c6c5c24297826e008404884dd1b96005c26882970e36287214bc021012204dc26e80290a2216343fb875f050e1fec3d88a4f07420a8c53984ff052d0a8e4918805122504de01080910052144426e801708e60a8c26785f513be138c52784b10b1a1fdc3fe87470ebe217439683a1026e2b3415282930d7904de0488021002e0a8c26789df09c612c401485350a6214445208293026d0a9617f8cf110060f0424f8093054a09ec3e18c94826f0e8426e858d0ffa1cb43fd87b10fee293c09b82ff900a23bc43588a7168e236a09bc137097e297209bc75f13921a9c41488a111462184427889f0d9e04dc09c820706660bfc228458d97221632367c8a1173221822c6c98f157a1b3a271c5f507e70b5454142a380420a8c01a8acf06d3021470142a38e3633fc56741b991de21ac14e88c0810b17b4166811e8043005c38d8021099e2332010c1b9012200a4288801711f613442498021159e021412382b90fa1008600b81b908e6008470141b98e3610b456741af837226aa042c85309ba0da44b3892d1206254c4ba889d10fa246445c81af006604e425f8085183e1f4c39c82a3018d0da6271836907430fcc48f436989ba293c1b48923124a21ac34b89050272131439843699276214c26e8def0ff21ff4557872d06d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12942168ab10c9e39dc336854300ea0c8c1a48b53001a00243d28d7f19d234046e485cd1ab20f240158d07101101d654e8117016a321a01fc00d0012002c6ac8d0119d2372431f87a4805724f44b2885b108e245c4b68de91926226c43d83c9040e17340198a550b4e2a543df84390a421cac2134003802e000c01481bb0a4a14a470182b5159e005c0dd8e0305921c5401485290a4a14440468035065a02140158dcf0d3e2cea015c575005600fc03a821119e60e6c0a38bd280eb15d41ca8393028e084c1068bd30c0500fe1b08669104e0e4a015c5751aae0c5430e8d2080072b3c00b80030e2a00ac2928529007e01d404680a51046380a052c5290a4a14446068009001635646808ce910a2213400a848d0f49023640582d30292135421085ed007901d600b80030e2a17f41878e030492265c1648471104605e46b6826f0092040c1cd40638e2a0b4c73a403f8e2a2eec19b82bf0ab20e64421820f1a39000e5678017000600ac28384e50a521494701817b049232240af800880072b3c00b802b0a521444001803f1c1217f47018249114a38145098dd906bd00fe001801712e200ac2948525007e018c23c847b092e321c1918b530281018e372824f0d2615dc0b1816b022d00fe2ba803e8007005c015852909aa023401e80031c0628741678d0c8007135429485250e7e0b0c2ad80d9014a07ac0018ac706922e8c6ec403f802e00ac2948525049e2b1c5d584df09d203f2015cacf002e00ac42485090a0e2a7409f402b802e01d438a8b3710a600f44c6802b066e15ac275803f10ee380a015c01700ea1c5459b80630a1600ac2758017131a00f42b58853007e13bc0378e0305922f2a01fc4791aa631dc3ff87a3100200fc3bf83c909522a02015c98d049e0afc08b802b1086275c23c804d02b6367a031c063159d05ee00b85070a12212409fce0301af05e42a94075959e25c403180d7002e01d4424806312e22a7437c8163022e04fc2bb824480eb018c4b880d709d611e41f58691131a018c2858075002e25c4015813f09de03ac0bd82f103aa076c024800b08b623fa0bdc4790d1a05ec19082b1079a011c549417b8d221a34459831f12e20cfc6f889711bca0cac6f5402b88f20fac348898d002e13bc075802b02f623fc22d8049048207540b882f1040631e20bdc6911132066c1618c3e805711e46ee802a82d70c8c0a0c7a50f4600543b688010f660f242e38808827f1e943d180150eda20043f987b30fd20f242e3876a822f058c1278ac70aee07ac6c64063802e15d40318575131a367427780eb17a6376a07ec69101fa2d4c1a4816b06b103f61f4802b8056066a070c59d0402166203ac075159d023e49d8a2e80eb005c0108971011e01d407080d701da2a7405b812d0ac23142070c09101c2013423d8257142503864528e02816702440768a9d07d20132048c05300aa077203ac017011e25c403a80910166035e1918dea816700840768a9d050202dc09680b30d222f1c067c84918a102ce27686930ac60924608409181da17b4628884902ea2c3c279407580aa014c33480ed0bfa01d409f811d17a60764024408f80aa005c26a8141011a00f40488e53024e0b3c06a8cb3153a023a048c017028203b409684f30d222f1c4248c4a811b0b545a5407580aa15d42fe808d0ad2018e284884917a60b62010c0ed00a6093c1a5828b178e2a7405388491ba9005e00b8473004214cc0148063099e035c1ea8a9d0522058c5674063802e0084299802917c6018c384840701fa1ada031cacf002e0084299802908e6058c5ad806319721f1c03a8091019e02cc37d8840819f005c0108533005232e43e382e5083e05ea059c473142630b417480e0812314cc34d8a9d05ca0a040bd4075802e0084299802900c611cc0b185ed07e61a5401a80750122015c0d58d790d6638f422382c6812314cc2398841069e2c4436e8bef0426328203ac16300aa1bea031c47302c614cc5638a9d0eb215dc0174021959e008400b80b3159e00840318cc51c05018e56780630122005c0148511004236dc18f807504b20b445a584d1006a0214067893b1246247c495877911b5033e6ff86a71a3101d6010801700c600a429a853108e60afc03a82b31c0608ac0d785770926126435e805b075901d615f8b4b166e17b42688493006a045c68e8b7900e9024600b802101222b3c059c8e5148102465678063004202440f1822d0bca193a048c01708e600840318e030592024402d8c5717a6164c18b827502160492048c0170042018c01484730aea1a4c7018091049a20f416485310d7a1244059804f1b72375c1da85971aae09d45d08124816714d4298879a81230b24541805b193a315a03fc03506d1018e00b80b30a6a14c4031809100422b3c26784731482058c38285eb05fe1adc12b80ef00120e240af40638042024411d826b0166144412c8713002e11cc03f80cf04920c2c16488230d26018c45840cf9b4e01fe00b8021012208ec13580b30a2209643898b6f0a6a14c423981630bca331435c86b7092601fc17685b30aee0ce41198b6916ce1a241da8219072e2c340f4407f84ae03bc004807f02be042406742ed8f661e8c01f87a50fc21db43f487d50dd217346e142599b6e214c18f8def0fee1fe43fd885d155e1ec445a83ff0bf21bfc12c40b38042) (q (ReplayFast.packedGroup 6 0x66e54e80b318860034005802f030901d603a8ace832300340bd41478b7616dc10e8666807f005c50887df07761a4c06c8667007e051c5f580eb05e210d4506418f9336195c00541859b0a2fea0bdc3e717f6195c3cd416f8d3e324a0b1c68d09d503ee2dc819d02b636ac6a040d98b7e2fec0ad8daa81a315fc2be8c02806f16ec5f785b6803f178c1f38037003d01d600b857300ea11cc65d81630d26095c6c382c680eb005c2eb85730e362a7435c807500aa015c08b80d107b62e1406c8a39006e067c0aa86550b160b5a068c0170bae1ae43c584db02920b3c67f82ab168a325a03ac0170bae1c6c35c8a9d0ae603445c280fb00ea0b5c124869308f205d4702816f076e06420bac5d70ae6162c0b987de82df38141db861d149210d203aca9d0bae15cc03a8c6500a602cc33340fb8e36005c54e80d10bae15cc09980fb0f8e2d140b782e50b3616640b683b30fbd05be54e80b3162a1e6c02783d7076636e207dc4ef01da03ec3cd40d1802e175c35c878b0ae6136c1678cff055600a4009847916d21a4c1da80d0805315cc1f38029133d05264c684eb08f239cc58741178b72111c2dd40fb82ea13aa068c2411bda318a014ce730b75007e1f3802d0b75005e00180170a4e00a460083510e161b641dc862d17c6007c26986b70d7617ac2fa85f101f6117432c85670ade1894284814b00ca034420c40fb86a20d3c6e386f71096003433f800919d2324c6e480150c2a1c042e140d78d4619fa00fcacf002e000c293802918021c2c06b801f16ae052206bc003002e149c0148c0106a20d341a78be30e161b6456f805b006a021408b844301f605042838509109211ec06b405b859e268a00fc0170006149c0148c0106a22f8c38586d900b613540a48659088603ec42481410d2211e46ee84e7003e05c40ea8c79027e0bda0a0c4f301de0ba40a0869282930d441a7884f0d4e174202dc52718020d341a78be30e161b6435b85ed00b606a40a484430ace21240b7868d1bba05c4555416f82c613cc07781411cb505261a8834f0646213c6e386f7109600340048ce91926372400a8307044e06243808294819f1c442f981d2814b141c2754003802e000c291802908e6340c70182490d260eac00b8523005209242398d031972141c284884909e632240778da102de00ba001c017000602940dd8e030e2a0b241a28ace814b005c00180a5019e303c2f88d090a4a18f45e440cf802e029438a800309a6344c7018249132e0c2c16488231ada0d141cd826f03e6052403782f6814b005c00184d3014a1c444f440a59c0605ec0c2818f014a033c4b8808f0d3a0b9a067ce03030a063c052817b0006005c0d784fd019e322431480d703ee2cca067c0170006380c0bd8185031e02940cd808f12e217ac19184d308c20edc20b83c1019d06be4b885eb049206bc346857905022ba40c580ef04ce0c440af879e833725c425c40cf92762fdc3fb885d0d3e248c1df85ae814b005c0cd80cf0382322431580431c7202920e0c50718a21b9460d835f1336085c31b8c02819f066c06785830b02300c72085250a5206f460d82170c09066e2ba85fd019e187c4248d0b03be31441af40cf99e60b64067835e831f2b3c0c2817b1c06000c4b8818f033506be2cd859902e605e41db846283571724530419b8bd6092400b8ae90316066c007847b01de2f1c133419b84920a04349843d02e6162a047c97112ca25ec4b989011136234c4b6808f14d6335a0c7c5fd1c09061670180170006134c15c8815159d05ee701801711be000a0bac05300ae37640b6818e82d723c445e8c2310cd05062bb857900a104fe27e83cc81b30f4c1d9805080c7095c50440218c6a008a001c017000600840dd83291c05008600b80030e2200847018249132e0c2c164826f027e0cdc6628063006a01bc17b81f30be60362031c80b00c617cc01e413f861625fc1ca814900dd03f63888239109215b41c786b881b31c441688565156d00860108ace814b08042a9408d993219fa03fc23d03e207ec178403f828e26d4276402b8aba30a2010c01700061c442f2802100561494294803f00fe045c06c808d1836084410b8a050d06188c685408d811a03ac0378627077a01242328a371409023612489d905f232241068a0480ff005c0468002807f000c00b80210e2217940e9807e8057008400185e5002e1c44015803f00ae117c1af8a9d027e023407e85070a12212406b80a4827f117c2f2871103a603f428488490c4e08dc5a140fd8ada046c03284ed020a2c9201fc017000600ac010803f011a03f408b813f0a0e14244248a9d01ad04fe388898d027e0a1c0b98140828f26340ed81419b3a013a09fcc8906261194626411799ce35646808ce910a221340c28dc881fb023406cc5e50e22029616b86b8811b179438884d50d6d00fe00b85e50e22074c01a879b0462281401f850901d613ba01fc2310bca189c024870302ea2fbc0e0402b8bca005c388805500a61adc0158c510cd614242ae86270d0100ae04f80910166007c59f40218006179400b87111cee10b455886b70c9e129401085110a4a14a42a7802b069200fc24b8c86807f1b9408b402b807e35fa010c01700061c4473b85e5004200ac22f80fb0a0e142442486270d1607e456b89a1074e0902015c017000600842f287110d6e) (ReplayFast.packedGroup 6 0x16603a80170e16149c60089f90ba201642eb840a80b301d460080170a4e1c2c4fc834f1926371c0068009005a15cc34e805881672d143724075802e007400b801f00ea177446e4075801e01d409580ed003e25fc7014075803e003c00b8075048a11e423d8473016620e40bd8540816713a423984790d22005c2928715016603f44e785d71bb202344cb830b03e60bda059c525031e149406880b280eb005c0b1800f002e0414585810d005609143488d82803f003c00b801f0bba041403a801304aa2674005853501da04ac58d82f902b616ec1f38e03191206fc567412d830a04b208dc487118501d600b8075003d041622284490b6d029621881d0803f007c0078017048a1a4423c847309d2029407e805302560be41f4815b0cce2f9a07ec00b03b60be4086821f0bc20f9c59040d990b20be2068c65703be1822059c529181a002401640918426083c2dc402b842a08642dc401f801e005c02b8b31088a11242db85e3003e1a4c563815c803f015c02a86911bba13a40cf8cae801f005c007801d8ae62b3a007c01d002e007c00785dd0e22192c22f86890d0207f4424856d0ace13bc26a80fd0235003e00b801d003e00ac05280b3001e058c38a82550026005c08b86b90d6e05540ad84d3161e0eec31280d106e20de410282f710920242068c11702aa280c4248148801f005c0b1800e812303ac50b8048801f0294009800f002e007400f802b00ae015408b819f02aa0d7c5938acf02ea04fc2cd407f8e3a246a015c17b0caa204c6ee8e20803f007400b807f0bba1c44048800f002609544ce800b01da13cc23986b90d6e134c26a802b003e0f9c2dd8a5702b60bdc17c8371023a0b5c2b685071911024600b807f00eb177403a407f803a005c04880a5002602cc23980d10e2a273c08285d70bc20f9c06c800b15fa208c0ff807e81b30954009800f00a60cec33380d8820b051c35b84d307cd01fe12a815502ae01fc2df40d1802e058c05282550122005c068810515fa014c076866705ee056c2dc410584aa05540ab85b900ff01fc17840d18166005c23980a5002602440a383e7159e00742698013001e005c0ba813f0b3616640b882b107f621240828568816706bc052c01702c60342048c01702c600740488acf002e02940868ca316790296059818e8123005c0b1801d002e054c0528e2102b20244507804c82b3043454e819b005a187c00686571039034600b807582a6091200ec017003a2a7403a401d802e03442ee801d02b2003c0098255133a069c02a864b07ca045c51c85b70326067c0aa815b1ad600f41af80bb132e1c4c344837f06f20dcc35f82f71076136a0d3c01701a217740ac8013003a043407681a708e6380c0e983e7159e06fc277817306b9074e12a85dd0b7605540ad82f7062626845674185830a24aa0ddcb4509dd06164a884a71279056600b80d10bba054c0ac864b0b6e13cc1f08e3682b3034400e80170bba069c08640d1802e03440dd80d1002e05640c28163002e045c0aa837483830b4c40c41af84aa369400b418582b2034402b8055003a005c1af819f02c6045a0bdc6551335056600e80d11bba2a3a068c159153a03420acc01702b2058e2eb8ace82b300740ac8013002e043419d871b034e11cc35b816300fe051c2dc83e707fa055451e8ace82c7005c08680ed04aa078417b8b3f10ae181a0acc01702b2058c0bd847908f61f7a0bdca8f0039058e0b1847908f611cc026818482c7005c2f085d7003a13cc07680ef05d6058c6ce85cf1305058e148817a82b3007400b810d034e054e23c847b0059043601b89f1077216e203fc21f0ccd007600b801d0bba2a7403f847303820f9469c816280ff007454e80170bba01d4086805500ae192c08b8a390b6e0f8421f805104aa064c0ad8b2705f203ac03f87130d120e1435c407f8bba01fc5738627159d04b649a8951127a24044698c21090d043654e80170bba0434389812d04aa267400580ed05e626dc35c82d3070e347a096c713153a005c2ee802d02b200dc00683d704661934034410d953a005c2ee8163002609544ce800b01da2f1c17982f902ae056c2dd83e7025a0434277412d864232f40d782cf016f02dc0a9812c835f0e445764163953a005c2ee802d08f213ac0ee84f30c9a03ac2dc850f041e10cc2158684805b00b401785ba807f2d1417a401d953a034400e84730489007600b8a9d01a2007401f8163159d06461f083ac82c7015c3e385d7022e058c172859b0b32055421781e510f1058e32a899b139a0f8441040d1802e01d62b980d0807f00fc00b8075153a00743e382e5159e175c2cd8599028e0e8c2178a11005e0c3c3d3403f803a005c03a8a9d016600fc2e7819b188617840c8403f8bae066c30e8bd31c4603ac25a401d80ea005c4c68163003a06bc6ce87df007e2b3a0a4c117164e0c3c21a8443087e16da01fcd9d131a005c2eb81171ce62c9c0a4859d076e0c3a00ec075131a005c275869108f2074c3ef81d50c4a00fc2f0814701f616d4333821317d60864178830b061e0c34202801d05a2071201fc1d303aa18942758479131a11ac1f3803e83ab005c2758479131a074c0ba8e0283a713ac4c680170166063c0c2c479002e37640178821030a23440bd41c18afa15fc14841bb8afa15fc54e8050835f263432a8d9d0a09))) (q (q (ReplayFast.packedGroup 6 0x5c1ed80d081b71a7c03d404d9b5e2b3c00b85d70052194c00a857b0b720074026815d1aaa261a026cdaf002e00a43298acf002a00bc6cb8123003a1b6438683570af6175c2dc8193009a054c5548e02805300bc6d78017020a00545678573005211cc34984eb09e6039c1ad40299b5e005c56785d7005e04142b9801d0052036c5d58c650cba069c073835502a6067c65e8e0281b700a46d78017159e15cc2eb8015005e041400e813f034e03ac073869102a605b40c8814911de036c47a41498292380c34f8ae900f506466d78017005e041456785d70052007409f81a701ce15cc0a981910c16166c0b98e02832300bc6d78017003a2b3c014813f034e03ac0c88daf002e00bc0828acf0bae00a400e813f034e039c348857302a605b400a818f0d3e05264b98149007e380a0c7c92b11b62304493888906022ea43b886c282db15cc0c9816d031e166c0b2843103ee18a20d3c5730bae28e44cc803680532b3c0178daf002e041401480d1802e15cc2eb80d1022e04fc4cf8bab1ce500a66d78017159e15cc2eb801d016e039c23c847b0051039e6d78017159e175c2b9802f09d613cc3e382e501ce0e04024413f802a005c07d870d027d02de00680b6833b178c52c414991d222b40a44191926623ba0c2c91b11b623040608c27149905ee2b985d50b6d05061d784828253365c329857b06aa339205cc3551b12002405c410d93f21b741aa8a44820318cc11240a58332364203bc17b10d500766d7802f00ee11cc00b80530cbe005468886d900ae34a424e86af003a043203bc0571b5e005c32f802f1a22086c0298015014a01dc56740d78ae6343a052c01100b101de2b98d46805f14dc29c8077148a0404004800b005e029400b80d7006f175c2b98036814b01dc29c85370d5901de29980771b5e067409480a50d3e0612094c01702823104094857b0cb61a6c29b853303422e942dc85d70bc21ac41f38d671c3e06445c983ed1b3102960ce869f00ee36bc00b81590282310438681290af6196c34d85330a2225cc49e890111d2234c44d83250536089c0a480a50782121c3d087650e5a09e413d82fd06da060404988b7025e16e401f82cf0d5e358a052c0170af6196c29c8537139a2c8401b8da71bb202945548db917f5067603b8daf002e15ec32d819d034206ec2dc88a70bae2b4a0cecdaf002e01dc0a08c410e1a23bc094892702b22224113869b11b624ac180857b0cb6230440b81c90c1105662bd85e301b1050600b857b0cb6288a03bc0771b5e005c3868c6c80ef14dc03b86511b5e005c09487090bba086c10880d593de16f40348403147d01ee0d788da80ef36bc56780170cbe14dc29985d70ae627340a085b90342065c0ce8b691bb237b420083fd0d2605641db89c700ee01ec03882d709e20354083850e8283005c32f80150a7214dc29985d70ae6069c4e681411bda11e42cc80e10d2613f41728d9883770ae41238d66835f017449541a78ae630bc2ec819d006e37641eb8d9483371a5c49341959236249c4828bed12450646022881c831f17bc6a6417d86a606520bdc139053a31220bac5730d2505c61068c5482df00f4069416b859634ea068c57d01a105264a888d3127a226c474887b044e1d144f08bb6828314dc29c80b6827f197455f41058c922652080c5370a72003207ec00919f503ee29b89f881e32a1450a40ef896617243de40ed879203b200cc5dd003103b66228189180d03ae386853918dd036632b8c72816f0f9c01b40b383320b0463d8b00815f3794526869f120224f43a2887a814b005c052814a80c705f440d405988f233ea028c16b11dd013e30585990c1900ae27984eb020203c200ac01700ea005402a853906a203b45f18d9718022a7401580130afe09546d282f305f211cc0dd815b062632f405b803f07ce058c2dd402b81da0d4429c805304a6036423c824909da06ec3e380ae802b01d400b80150bba1c246fe8b57003319246a0401580ea005c00c8059002a09dc127834d009e00ac0778a9d05e614dc4258d67057202ca027c34d0afe291c0cf8d6519a216e435886da805701d400c8015069a093c13b80170056014429b884b1ace1ac46a2402b8032005413b8075002e03f429b884b0cbe013c0d0857d0b71006603a80170e1a0cf45f18d450a6e1e6a00ac01702c601d40a08537002e006400a8009069e018c00e802a807f0b3c40c40198afe09540058dc70cbe03ea00ac075028214dc00b80150ae600b40a9803703ae00344cc83a30b72065c5b4401580b201d40a08533002a02ec29b8017037a197c1a78dd9009e1b6c2be85b90056075c0cb803d007e0064082403f807e13c200cc0eb165204fc5eb8148802b01d40a085370a66144402c801702b200347148ce7002a1c1c00c41598cbe013c1eb883080333564006884b1c5229146738c93094e1eec016802f0032213426b8836828301d400b8159153a058c0a0414f9c62053a028c0170bae2a7403a815902e215f43ff805102dd05c602c8a9d002e01d40ac81bd002e37740288cef032105661a78d108283005c07e857f00ea002c32e81170dc228e40aa8acf161e05020abc91f06de249a0a4c6b301a504fe0758b29029e0352082c4db158103f603a801701fa15f42b987ff009e014406b40fd805a03440868d110019034632e83e10b6d) (ReplayFast.packedGroup 6 0x18e01981390e8e1d7c3c380c503060fdc5ba83d1012a0e7c153405990f62404469892b12f6250c09c84bf0a2a2a4465b405789fe22bc435405180122b3a00fc8c1123624b4060891d186e26c40064011860224aa007cb830dfa2af2006c6c90da2147404840098bba15cc004801302e62dcc007817b0cfa1adc00684d3133d0036007817b0c9217740048b9b057215cc009817316e619f400886b7094a18b431089a1059e0a4c125896b116626bc09b8e19001a007c040806f00ae014428884ef125d014612187f70e8e287c028869f118201dc48d40579c32234c22789350e5e179a00fc2730dae0bec03d81490ffa1cb434f812c80232b6c4cf400f87820044388800e802315cc2ee800902e6167400986b707fa267a007c00902e62dcc31085dd17360b3c15c85731342092c4ce8013135e1b8c384867d01ae056c33185730b3a0ebc4cf8c75001a04dc2fb800f003e1b5c07280fd16a2020409583230d961fdc3fd87930e8e287c3d884830236014403b8160801f01ec05180af0ebe1fdc34f8935105900362fb897b12a6235449f887d00ae036a004c5730bba0024008815d0e22003c50582b9048e02cc00689cd01ae31941f183a307c2068426d803d0b3202dc09e8626801b057438880090cfa0032007c00901760f8c00480bb07462a9c0ae85730bba166433e80d70346014c0c08627147a1c241e0816f0e22161c4d7825b0b4601645dc8293059e0994134883f02a2034400780a701b6234c031893c81a3241c1b2831f021e037407140bb8ae617740bd816d01a101660ae87110bba00240b784db0d66241c38486e3002215cc4d78aa70b3200f431386210cfa022c45480d70346014c41f80bb01a604bc02c80fd16a204dc2a387a9137620b418f416f87660f5c55380d082c321b44988a7711e105762b980090bba296455880d107521ae41d18a3d04be1a4a071c46f01c6231444688f3121221bc1958e2a81c7147424387990f42287c3b387650fee1384071815d118213ec469415d8656289413f86eb16e1038e48084fb11dd029e48c8d6111aa24fc43e8b831c55024649e86eb11e1018e48b887b11360df471540378dfa09e2004c5730bba00b412688b3032600dc55886b701a2018c269800880c735ac1f380910346045a004c5dd0ae600b412688b3006e2ac406883c10d720a4c35b84a5145a064c2c789af09b606fc02483fd07b6100c04f8a3d04ca024400481a31af6038c2ef862d00c6029c049812715720c7c6f282db0fee1d7c3e180a280c7386423d831900c502460488a3e81a315cc407817a806f064c2b985dd005a0934459858f135e1c44349807300f200dc31380490b320edc21480d102ba192c32683e719b903461268a0b0572136c137816103860c7201bc7110bba15cc016824d0d2611ec07e81930e122d4403c80730dc622cc4d7804501a205ec2dd8137006e18b4326867d0346166415c81c313aa222c120826f06462ba417d831f0d9a1fec3fe87b10e5a151c096869f11de04e4435412d90f6226c4808e1d11d1034638885dd0ae600b4126869308f60d940c9870900fa01e403986e3116626bc1e080d1032e16d40b081510bee043c189812d04e20ae40314161859e00fc0a7816e825b0d942b981510bee043c13289c709b628e40d0806380f604b44bd890312a6235449f806310f904b634f812c81a30f0438885dd0ae600b4126869308f603f40c9870916a201f403c80730dc622cc02a805307ce2ba42fb81610346282c15c89d507fa09bc19180d105f6182c18f86cb0fee1fd450f87e7090e1b0c49e41618e222ba42fb80fd06ca1c245a886e30ae617744d785b9135619f45b9859907fa05845dc8265021e04bc6f285470f5a1ea450f89bb00a2289418f41978b72045c3268008806f05ec3258036832717742b9802d08ee2aa20c8c3010d8504ae18982ee814f09340718686801b15cc2ee85990c9a192c5e1858f07460ecc1da800d0b7600f402481a314160ae41238e31014e064440380b102562752053c0a7032504f6053813d0327022c06941918766136a0b6cae10cfa2f0a0b0c6b70e22282c46386bd059e21c44988ac912a60b2447a832b05261b8c31686c90fee1d7c4c5415d8b721a1404881a282932bfc55e86c8827f02742598c3082530d9c1c18b6482471e143cb8c08821b05e402441058d2211d4739826c81fb25044a1895109ee24aa07dca610fe22bfa075c3d70766106a073c92b127a250c27b8a3281c3355c11a804881ab065c11781c481a315cc2ec8598811b0a6c0c4899314e9018e2a18485128a2d4427c8a8c80af240c2a18485002a24b44a28b5109ee3864546402f87822be200ec00b0c1205841fc8d1b00ae014c29f401991de1c04493400b801636bc00c85270e161b6400b80fb003a0344724869f0219002e6d780190a4e1c2c00b80fb003a00540758a35005e002400580370d2231ac602808d0592018a068c0191b5e3004293870b002e007400a8bdd02c62b3c3c5857309de134c2798507109211e412080e0809b176c5e1402f8032149c07e4029948a1c3c477401d8cbe1b6200cc01d0dc636bc00b80fb0052006429c80eb020a2d6a00cc009001a002c71480191c02324a014c6e318da351432f821b04222d6c2ee80d4803b00bc00e8daf002e00a43298acf139a0344094804c81a3)) (q (ReplayFast.packedGroup 6 0x2b3c2ba8e0310d60184444818f077e0a7c477870d125a18d4402802280c317b408f8b4b0b3a104401a404b9c062b3c493805d11b6015c136824b04ea01c43eb82470d2224ac73e85750052175c2cd8a3d0c3e2f4c1d1804b0116038c06e812502d9017648f8acf1c0600a400a89971152322c12486d701fa23bc435806f05260ae416682f302be05ac46088890646068c6a587730eee1d7c3d8827b1312046c04980c11246010e4d38904803724ac73e8927159e380c014805704ea09b435c80710496010c2e085eb0bae1f5c0248bd3003624140cd892316ee29fc4be891b0c5a03c202bc2b90592015a021c043159e380c02e82c9166e09d4081839507360844033405d9c06091c16e892b1cfa247c56788ef00ae1f7435c818f0bae005c5434057925623bc18088c105ba39f4493891f059a0b3c444818f02ae01741578a870ee6248c00580568097380c27a810b12d609d412382c9059a063c477404780ea236a022c0131a4100a6567861d0aea00a41db85eb0b3100a65678e030aea18741e588891256055400b891d1246011c0228835120a17340148b490b3e17941da89270356247c07e819b1cfa018449686350a2a1b1c32085490fee1fd43fc87fb10ba1d9c55787b10b52138460f867916da082407b81110095018649185750796222400b86071726180422c86590f360a0c3488061059e09b413880730fae11f415b812306390186482886b0546018414982c9017623ba0d5cacf02aa380c2ba861d079600a45a485e5124e167c214842f076a241402281ab125a016c3858151172618045e08bd90cb22fc4297879a8357248c44485cd1256380c00b891d0c6a1b9c03e891b17ea13344778a7d033e1b243fb885d0b5206041df82b91992331a0cfce0306460cac6f282b91a4d00a656785750c3a2ad4014408d8e46302448f407d942a29ac62d4029959e01f42f289271c06055430e8905125605cc0b389230aea0f2c44485cd002e247457b8b930c02075c0d4891b142a1efc3e0818d0e461d5c3fc8c09123e00a449686e718b500a632c802900b62864435407d959e380c0b9816702aa248c2ba861d0796222448285cd002e24742cc83b50fae09345258af7033e1a4c60e807d0c5a0c2c48d8079135623bc0d588c1011a24b41138645124d06de3d8817a83570f2428e8a95094a286c25b407d9c062b3c0b9861d0aea16641da87d7049a055449183cb111217345258af7033e1a4c60e862d123601f403c807313560f24179826f11820c8c149872882ab15ec7018acf0c3a175c1e585990b360edc1da81730fae292c57b8b93033e19543cd8733038605520b8c68302e218120d4c47708ea1f5a0d3c7a10eca1e7455782270ce618b431c8ab2834b060453241658af205940d485d7138e166c16783cc823b089c2e9867b0c1604720c9c193123d06662898198833f095c65a4199920a247448f891b120e2ffc54589fe82371c1c22b811a82f724b448f891d03363172093c2b9173605dc0298247191e282c05a817b0fad014e12382b9191e014c09381a5197903265cd82471bea065c64780c91951065e2b98a3d0b3610c4642418389a21ad419685d7048e05141598cc7191e1f5c2ca817b891e12541d6414d9c6205320b5c1e11c5d0186348806081bb15ec32980dd057505660c1857b058a05ec0ac81d7049211c43a0826f040201cc69e862a82b3056430e8ace82b3060c0bd8c3b0276178c4e286e30e2a1c340ac82c502d605b41368bbf040218aa0b6c08101fa178c35e84a502b2182c123824d07f2098c3eb801b0c5a010c3158aa707660ebc01a81c7044605b4241878f0f2a26ec557831f19f21a7c0fa867682db1294493891d125624b40cd891f18ba1d6c33b413b8bc6271438681590af601d40a98aa90d2605b409d843318a605aa0bdc31702f5064e0cd8544830705bc0bdcbd3159d05be0228043062e022c6cd862a828f361c2db8e5b028d05b65ef879a82d70b1469689150e3218ac3218c66806f2d344f0803682c31c344db415582aa068a06ecb870c1100b616580390bde05dc0b58b9b023e28f412683b30059029605280dd033212f41dc8127051a0f8c568415d8a7a14ec3cd41518e1e1c2c655879b0a5a334a0a7c5d313a61e245328b3907e904f616487150d7d04de38586b6825f33d4493412d88820a5a095c5931905048e3868cab19d631c43cd411d836e2e045ba411b827213142a641178c5e06aa083cc370a3a2d62053c5131519024628e8a6e80f738644a880fd00b101de70c807680c7132c4f340578b4633f403d87870e8e12140488e190bae380c0288cd50e360f3c0ce8b7f0546015c20784571256029c43d889b08fe1d3202bc2a309fe203441a88ef124e015c0dc886b0eee04e40cd88890f622e3c2e9806281df091c69d40e5859e091c1b38b65023a053a059c5e3048e1f6c6b780b281c715cc4e68cbf0b75037625e83e30332176c2b98117014a333c0168251148e30ac1c6406587de015422085670ade041c03240db948232045bd40d785822d2a068c12301dd02ee11385c708ae00cc09c854d0f5a1ebc3a88787155e29941fb85a50cf102de28e8aa2815f25ec28a894280ef21ec480807711a5029e43d889b12a224045288916814728ec2774091912a234a03bc97b126a01da03dc97b09fe24b203bc9ad1449) (ReplayFast.packedGroup 6 0x179438881710095003e0148e03159e15d400d8d571912236c00e88890bd623bc17d892b15d221ac007891f0042290435c891b0bee00b40048709002e24b45a88612805b21ac477891f027224ac2d881570e361ddc00587b1123a03f451940218052380c00d8c8911b62b3c2ba82650096166c3058056801f380c014801b1aae23bc56785751912236c00e888915d221ac15685eb1256134c09b8a0b0d6e24b400788c10dc61c4449382271752008401b401d859a0f2c0bb8d4f005a2c1c0c581ae80372b3c701801b008a0074269828f1112006c5678045003a17ac26981370092236c00a891d1c0604f44778a0b118224b4195892b0dd606e443585750d6e075c38889270042248c02e8181056e2acc0d4862d123626b4364405d8656008c048862d13ee246a010c8c1077e0082024c01b008a00742698e03159e17ac09e88ef12560c0450582dd118206e42ba892d0dd61adc3888927055e089c5d48037924600dc3b7818113762acc3168148808b006c567892b1c0600a402d82cf1152236c0228067021a09b2022c4d5059e271c49182470d760b8c5a588c1077e1b8c38888ef1112249c113829b006d0076482801b159e15d4701886b006a007449380450492091c46d80490bae017416683cb02ee056406c81c70c3e05fa02ecbe9125a2b3c2eb8e03049609343eb824911b6091c2ba888918c602241d18cc2809323044938905159e24ac7018923010a225c1df8889006603b4510891b17ea23ba022ce03159e17a4444801b003a249c43589050aea24ac022801503ae2474024892d0dce01740b381730352246c25b80b71246175c05d851d096e174c7018a19153e1d3c6f289bb057230cc13783231155017600d801d124e24ac4828045009224b43738e03159e15d40eb826d04e6265c15c806f00e623bc460816b0fae0cac0d480f117ca2b52024ce03159e15d40eb85e9111221ac00d8be902a2248c477804904da09cc15c806f118205ac07681a9123501264358889055a248c2e98acf1c06059c0b98a1903521d3c48d89810f2e0f2425b8e4709160ae453840459c062b3c2f488890036007449385751256236c024892d00162fa438581510d26248c477801906020abc6f282b915621dd4663826f0b2613340bc8073008a11f2024c01b003a249c4828e03159e17a444485d310d600a4044816700ba0122044c92b0dce2b3c70180890bae022c05dcbc511dd022e37385d3055a089c18083270ea62862044c5d3002e248c48e863500fa246c5fa88ef14322644552404992561b9c7018acf0bd222242ba826d0b3e167415c82c90c16175c4778b1d01f500765678e030052027c2f287110096090435c83a504be284a00dcacf0aea380c014801b02f205cc00e861b013e02ec024805d81e20902024ce0300522b3c00d8179009215d40b9801d0c36027c05d80670012005c48e892302ee247c1d987d7011209bc14982b9077e03cc0d48a12803b006c5678e030116097c126801d0bd62ba4075401d959e380c00d817301160934131825f048e09244958e7d005205e40248177123e15d401e805d0bae271c07186b9094a0f046c3891b09b6030438d8653003903060d88143125a034c40285170126333202ecacf1c06006c0bb803d0116098c126825f048e092402e892b1cfa222401481790092059c00b892306ca03f41df818f11de030448e8927120a174c460891f125621ac151829f006603cc0d98123036e1d52045c0291c062b3c00d8179009205cc0bb806710d603442f585d7011503467018029159e006c0bc804900ce21ac02e817302ee034446d805704de0224075808b138e136c0d48986811722244938905123e2b3c2ba80171246022c48e40eb959e380c0b987d702ee00ec4358889123e15d401483b301d6290400b8923024e2474074c3bf11820a7c07940d1959e380c00d8177005205e40248067007621ac493888902e6247c2ba8015123a0d9407487d701e203440758923024e0efc460829f01e603d60d481d681e72304435891b00fe29a409f40eb81d60f5c11f844313990346435891f159e15d470180d10d2611d41d484db1416038a068c905002a24744448acf0aea380c49180d103ae11d448d40f181e62b3a02ec0291c062b3c00d8179009205cc2ba860b00ba166405d80f1002a0d9407487d701e70e9450940e980ce0224074826f13b2043c164886481e315d457b40bb8492348202ec8551256249c30b880d0052380c567801b02f2012407a861900821e043608e7d02ee22240b98167123e15d434e85c10bd6175c0cd803d002e248c1b280bb0492091c12f824d04c6236c46083bf055e017447780c18286043c069812101e502ee48e8905124e247c033886b0117034448d807183521a4a033c2cf1ab50176482880d10d60a8c14f8033036626cc1d8401b923e2b3c2ba892b0052012c4938e7d0036017430586c111b6166c2cf8a930b8217ac2eb814b074a2414491891d057a380c567857507962224123897d11820efc31682af0b5223bc3df818d0e461fe460487e31236048c496404b8aea186c5aa401b959e15d44958e030052249c73e805d11b6015c00d827504da01c4123824b0fae23040258017124603f40338ae9011624140cd804917a6171c5bb83cb0b3625f40c786af0c5a23bc1bd8afb1259019e49188c1124e)))) (q (q (ReplayFast.packedGroup 6 0x26ac0498106800324a400f8023123e006c00b891d001e2414000892712462494371870d125624b453c85151a6e1f22000c9291246005c48e800d0036249c007812f003e008c48f8697000222242e489250d721aec2fd8025130a06541df81831c050096494801b001a248c00b891d124e003c097801f0046247c34b80010d7217ec2c386bb094a241444485c9124a203442a88350f721efc3e0885d0e961d2439587230eae1d943e68423181229e448d8b6f10d600cc5ba85a7078e0ec41cf877d0f021dec3a186a9055200a401b803901860314041825d026200940d9403984ee203442a809300d6275c46d82e1060a0c0c0204037830e045439240299112248c42a883511822a244c48099030e1cea000c905111217240078925101a20d414982d305920afc43582a30d4a229c46083bf0066169c66b83c30f7e1f0439587570eca108c0d9827d076205a404a80008047248c00688890036249c2e4800f025e005c48e8023125a1c54701892b159e0b245fa86e7068a246c03e890480471c54491800d1112006c49385c9001e2494602886b1c062b3c1648bf317ea0d142528029123624143df80ed07921c8c6f2848b068632c200fc9290036249c00688891246003c49288ef004623041df8cd705361f0442e87650f9a007c13c892d064600dc385852b00fe016c7014037924e23bc11389230b9204bc49284c7006d008e494800d1112006c49388ef044e248c2e4800f025e005c49280230072131c701892b01fa0ae43078bcd0f961f3446d885d19a206044c240398036249c01c80458e0224aa01cc70b12460034444801b124e172400789250072045c3e6885d0052233201cc01b124e003c492860f1255008e00688890036249c477822712461724007812f124a24b437a80230f9a00de5e6892a8047006c49388ef125a1bd40068889044e248c2e4800f124a21744c28181004500a626984cd0329008e491800d1112006c49385c9001e04bc4928e03125632f45e683230f9226ec378401b801a005c48e8923001e249400d86e30e121c4c3888e03159e24b473388ef123e03f42f28515162e1fdc3fd875f0f62007c50582b9048e12945cd8547191e04e4049886b020e335448d401f911223041df828480370034491800f0036007c46083bf1c0624ac56785e50d7e2b2414982c9125a399c477832b0dd6008a00fc77517a2369a00dc01d003e133448f84d110d600344448923003624142e684a5002e003c49288c1053e00a45b18a75125a18b4701892b159e03f466288ef0b6204e401b876313120c8c36d40378f6230542a34029801a222400f84d110d6230414f8923077e006c4828033099a247c2e684a50cda20d43df87c10e561d5c3b283c7036a06cc4c4827d041607bc191811900be0c944ed88db125a37f4010c15d0db9007e00d8905001a222400b891d1246246c1e4801d118203b4622886b0f7e1354046401d9c062b3c2f28ab08037003400b891d1246134c26b84cf0be2247c00c8ab11c05006643580e9111100365678017123a248c0078925101a215441a85ed001a10b406b86e30032249c097801d123e006c390816111b6380c49580fd125a05dc30785150532037c17d87e50d85007625286e309a61c2c2668905125a02dc48d401b91de247c00c8927001a035c252842d0dc60b042f68923002e003c4928e03125603f40bb896301de183c14c840905f6021c03686c310d6130c4ea87eb0fda1fbc09c8181064621743d8872d130a1534337836a8033003406b84a5085a1b8c16085ed002e2474491800f124a1c2438987111c0603f449688ef123e258c077851508122c5c04387fb0a0621aa006ce03118217b4166811f001a0b340bb85ed023e230400b8b070072246c030868f0bd20bec495803910d605dc16685ed123a2d2c52c818b08221b8c48f80fd0b4204fc30587990fce1b0a006c5ed006a335448d8905002e2474491800f124a24ac00680cf0aa2247c212892d181226c458f400d99aa246c4828017123a248c0078925124e04bc1a38bfd00b6202c0c6892d11de1fe4195800c801f00a47018acf0aea006c6448d5711de003c00c82cd079622cc0bb85ed1a9e2d2c52c88570406186c5e986910b3a267c49380ff074613c448e801d1246018426a84d1123e03f40cc891a803b129446d8bd501ba273438d862d099a135400f4019801e24140148e030036322446d8d57159e15d4444801d0bae002401080191bca0ae4558819702ce00dc55d86531aaa16e201bc92711de24ac496871b01161bb443540199c0600a400d8d5712562b3c00e80090032249c44488ef1912236c2ba829b17521dcc3b7875f13762b8c0c08ab30c5a194c552892c8043175c1238261049628f44cf83a301c500764448e030052006c6ab88ef1912236c17d8acf1256248c00e824704c22304025892700320aba00ec92311122b3c2ba801d0d26003c70180290036355c4778c8911b60bec567892b19b606a404f817318f2249c00c8c85055e0ae46f2401d801e241444489230b9a005c48e8e030052006c6ab88ef1912236c567857512360f246488de50572007455d8a9b191e014c03c87d7016a0e9402d809f123e03f40cc8926803b246c00b891d1246003c4828e030052006c6ab88ef1912236c567892b125a1bac193807d095e2b54316891f0c36) (q (ReplayFast.packedGroup 6 0x2174480808f0f9a016c00c8950804f0b3c2348027049209b40b980f4805f29fc37180ab0b59009e167846914fe1b8c2f685d70b82009c01682b31992041455d402d80021a7c4b6889b12ca00246f284ab19ae0c7c3e08aa10eca0a92013c2cf08d21344013802d02562f4a016caf70b3d009e23485910b2a09b4348824b14fa2e4c1d1849f093602a4582879a800f05dc0034025825a0a5c24d84a100aa34c2011c4cf0bd629ec1ee8b9f08860a5a007c573001d004e0098579145100860298c8f016a01e4349401d8c5a273200ac481018500464c88a188013000434f800912e5003e5548d8701c5002656780010d3e1a644bb8e030012179400780110e2234bc1a2846709a6079c1648c8100c90046000869f1c061a644bb85e5135e00446f280010d3e25440078e030d3225dc00480171286259448080150e12337c2a88adb10f620bc44d893d03120274264813e802b000434f8011001e380c34c89770012005c574807a8023000434f8951001e380c34c89770012005c4a185e50c76282c5588ce11202129426786e30e1221ec49e8935063e04e407387ad0f52287c4dd80a1186d003e000869f1c061a644bb800912ca005c2f28917001e1b8c38887130e12254407e831f097602bc0088247002a22cc0bb829912c615d4040810912da189c58b8ad70fee0ebc33a401585722e6c1238a0b1202259444d85cd0192059c6478093002a24f4268887b027200cc1568a2b1c1900561e484af179e0c8c1be81811085004618f80010d3e2404701869912ee379402c832b19aa12bc49e400f80021a7c48b8e030d3225dc0048965002e179400e8de5145a21ec01a8085113600cc2e680ed053e24f44d48cc500f6003c3b082a513122b741918020801f06244e9818d036a29d4111862d00d214ec4ca400192f20002006c611039617fa002c31b0e6e0cc439d8769039a0c2416f400192520004002892700a2380a002c00d11de01147018acf125200040128015125a00143858a591112016c435813709a6241401985d30d720a4c55884cd094a00344778573001e236c0c28a4d07821d842dd89d30349003e0008573125200140128015125a04dc266891b00b621ac3858ab11182027452c888909a624142e986b90526002c00688ef001e24940eb892b1536183c0d3802f01c500160128015125a002c48e800d11de0004494800f124a247c00888db049224ac56780fd0c1e15cc4598889044e008c66a803f123624145ff85d3000a1eba011c9290022236c5678249000215cc4598015125a05d400580fd123e009448e800d11de19b4435803b004e246c2fb80230a262a3455888c0804f15cc0d484751452133c5cf83dd0cba0a5a011c86b001603f4124891f123a23bc48d85f70a262a3401688c105f60ae44fe806f04dd004648f8025002a24b4005891d001a23bc33680011252003c492802710d604e4008890512562b3c07e860f0322015c3f68a410f62246c2fb8a32802323bc48f886b0016247401180110eee1ec4014c0fd0235004643588ef005202cc008836e805322bc4954023923e0a841f8886b1236136c2898a0b0045009e48f8025002a24b4005891d001a23bc4948001001e249466a803f1236241449580fd0c1e2ffc3d58190804b00040b18928804700c4460401b8572130a00cc5d3183d005600a87f9155e1fdc3af800d11de1bd4494800f124a18c433680011c0624ac567860f0ae6175c00c891b0036007c435882b11820ae4077818b111224142e98a60803f0b3c26a89c68037246c36288ef0e3628b4558886b1056230200cc92900022b3c2eb800f124a24ac3078e03002a1fe455786c5001a19b400c84cd099e247c38d890516d6296444440199c0624a40008acf0bae335400789251256183c00a87f9155e1fdc3af800d11de1bd431889bf1416222446081b914c20cac13d89db0ba6024c0c08042802b003447786f51252003c492863100022a9452f86c911b60cac00a88c1123a147428a891b123e13347018acf0bae282a006c9290002003c4928019125a006c48d8acf0bae007c330891f0e2a003200fc92900022b3c2eb801b123619b400c892d06c6003c49287fb0f62008c0e0880b120e247c495851702f6007c02340239c0621ac3fa87c50fee287c4948001159e175c00d891b001e249400c892d0c62168c40682c9138a271c38a84a51256247c26d860f0a2e0fc42ff848714c612246f28093012e275c01381cf11b5006e56784851252003c4928019125a18c41b180010b46215441a85d71396247c3798e0312560b2466a860f148221ac01a82a3120a1a5c00d807511b6007c28d851900461f343e4878713761f8c1978de50e4a02943c188890ba60f42011c6f30c622dac33b846d1111007e34b89050c1e247c37986310cda203442a8a5f0fea1fe43fd87c5155e1ec42ff8b6b0cee064c22981cd03da08a200dc92d123e1bcc336891d02f6145459a87a880332b3c00089290e1a175c006c9c51c050006494801712462474006801f0046247c000801b125a009426784d7003208840b040258e1a0dec35b85eb1b4d006e011891f12460034444801b124e172400b891d001e249437985150e4e0efc15f802514822b3a012c00f1246006c0978925001a22244938023123e1bcc2e48017123a145439383bf0302246c5678e031116) (ReplayFast.packedGroup 6 0x122404d813508aa0f040498c8f13aa275c4e6834111d218b421b865512da00340024013800e17ac00480010d3e27ec33086c7064625b43168635197a27542ba8965034231940568a3880230004256869f108e216c004809d14c60a7c3d08a1f0eca1fdc3e18333131609f43638335030218b46178964801f001c2f5800900021a7c166817702661a845a5818b14820cb4371887b094a254449e800f036211c418f89350022122450f87f713f6198438b896d0aea03ba008c093013a379414c837713a9003e000869f127a254425286a110f604cc37182cd001219b4480871b0272002c073894301fa1eb42898a1f151a121c6188de50782024c123829913aa05f462c86d30daa02e40e384150895001e004866d0032001c007857300220674166817718260134553899f08620e8c4188013003e0054017871b019a194c6968628802b15cc4598249009a2a9c21882cd01de304c0d88159122a05bc63e80cb01c1004e0ce803509b61c540174011801e000434f8007127a006400989170022006c0058075004221ec00a82b9048e282c26d855f0aae1c54051402180021a7c48b800900221b8c003893d0952006c005831f078a01d44748019001e15cc00981531136211c33680bd003e254438d893506c600844b68bb11bca038c56288448043115c2e984a90cc21fdc3fc87fb143e2abc3d884890202152c07c811280370044371800f00021a7c48b8007127a12a400c80130012250c00d801f12a203f4289851f0f5a1ea450f89bb090e30c41e0809301c627344ea83230da6350a00dc0010d3e250c00886e3122e002444d85d3001e001c49e84a90032004c43d80150572282c06484db02ce1c2c38a831f120228643a789bb0f2e350c36f8c36802b000434f889b006600242e984a91bca038c04e829f0782122c3ce87a10f121ce400a83f48023000434f889b001e15cc48b8007127a12a400c801300122ac435c8a2d138a3794071829310f624041e0809d15f200cc3ce87a1029e1ce400a400f80021a7c003893d0032245c4b2800f15623794516887b006a03b4042889a801f000434f80171286259425480090dc602dc18f870b12a203f42898734800f0064000869f122e00243368cd5006a0084480800f0022226c1668177023e071c00381fb0531004600480010d3e25942e3801719aa21ec0d6801b00221d5401687b100522542007c02100021a7c00c8cd5006a004c004866d005e226c015800b004e0ae4007402f8ae60b340bb804d038e07f4003402b8ae6000434f80211202245c00c8cd510f61304004866d005600b44a88b5b01fa115c08d87ad0f5e1d443c38aaf023900b626681368057000434f80211202006466a887b122e00242e981ad0ae6004c0d4866d063e25c401382b91bca038c03d832b07c6133453e899f02ce28643a789bb182e284c4b640278d7a1ae4266871a8043000434f89170032335443d84c1001219b41648bf5036225446db831f0042259401380fd015e2db43d687a90f0e26ec363862d139a198c1e081771b1e174c44d402780021a7c48b8bf500320b240d8802112ca0024336802b1136174c013402b859206c403a857319aa00d400981a902ee013406a813b133e198c70d802b0ccd009e00c82c90362000434f891717ea00844b285730012254422b831f0cda36dc35e8cd510f6130400981a9035a003c12380c9176205e44b68631004e1b2419189d50b960a2405881470fae35740a683b51c69009e33687f70ff21e1c5578b750ce20ebc027400f835a06a400740218b46005c016401980021a7c48b80090b82175c2f689651136006443d80210022009c1648bf50e1a2b0c4a8818308ae37940c4802f19ae048c4b6402f853e00cc26087bf0f821d2439587570eca2dd40da82790902088c191843b018d009e000869f0bda226c2eb89650b82240400d874f134a1704000869f0bae25942f6889b1202006c3a78981004e0ae41238145065a01c2013c0010d3e226c0048de5054a335c53a824912da18b4509899b0351006e000869f10f60ab40198009143229940b381810312006c6f2401180021a7c43d889b002e2594004866d063e16240168bf5120225c401385a914ea06046f28cbd0572331c191816700221b22013c0090cda000434f8965002e00b45fa8971063e06343fc80270492362a016c31f001219b4000869f12a203f46db8030804f06343fc87c10eae000434f8965001219b42c4831f113624044b88a190d92059c0cf402180021a7c48b801910f617b444d85d712ca24f40768de50572091c0a2832d00410066000869f0bae005c4a185ed113625942e08917001219b400c893d09520f24013879d143e06343d68a150b5631142c481811bca016c65e895101fa0d0c5ff8900804f000434f801712862cbc61e831f00b6254200cc5ed007a175c00b80010d3e25942e08917001229fc3718027003200b46f2802f17ea2a844a880fd063e00c60578b5c805f15d417d8a7f0dc6134416785ed1136175c4b28901055e23a41248313142632940d4817303c20adc0b2821d0c0500b62688a7f059e17b42eb824706ce02ac6648129194a323c0ad80e50ab61d7424e401994fe0b3c000869f12ca00244b68019048e04a401780e50e160c7a00cc0010d3e2594004896d0c5e29fc371889b0cda37940168cd70616))) (q (q (ReplayFast.packedGroup 3 0x1a7c43d800f1136001c2f580090cda24f425680051202000c4a88b5b02720034558871b0016250c07385130f5a1ed450f872d09121b7c6a5400d801219b45ad80010d3e2544480887b127a12b46f280770016250c07e80a68007000434f8901095a001c2f580090cda134c50581371bca0c7c4b8809d065620ac54f87630ebe147439187f71286122c364800307820072002c0010d3e21ec00382c9065a001438a8344800b001c2f582c90362000434f893d001219b44a88db7126a001c2f582c903620c7c1b18001095a1a7c007889b108e216c40f80090d4e00446f2824700261fdc3fa87fb143e1d2c3e287b1090e) (ReplayFast.packedGroup 2 0x1d7c3fb86cb0d92144431a806312c9002e19589db131206044d38964800b001c2f58003099e1adc3718a4105723794000869f05922404149800f007621ec44d80090cda25440118025097e04e44b28017078217240c480fd0b561ee43df87c10f221ec43ab87650a9a299413e844d017e050406d40038002)) (q (ReplayFast.packedGroup 1 0x17ac00480031482133c14982c905721adc4808de50dc60014016831f0656002c0498d330ebe1fdc364862d0c6a2e7c4b2400b86560024000869f0016) (ReplayFast.packedGroup 0 0xdaf159e380c0038ae900021a7c007889b000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  intro h37 h58 h106 h123 h125 h126
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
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
  have good : Claims4 f s1095575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),Z1829,(R (R Z2747 u101 101) u125 125)⟩,⟨⟨Z421,Z4033,Z421,Z421⟩,Z1353,(R u58 Z2137 58),Z2906⟩,⟨⟨(R u70 Z668 70),(R Z4100 u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2342,Z3279⟩,⟨Z898,Z1622,(R u121 Z2531 121),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3936 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,Z1851,Z2791⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,Z1384,(R Z2221 u123 123),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z723 71),(R Z4116 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1533 u126 126),Z2401,Z3320⟩,⟨Z942,(R u37 (R u1 Z1653 1) 37),(R Z2593 u122 122),Z3724⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3970,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1213,(R u71 Z1993 71),Z2823⟩,⟨⟨Z550,(R Z4066 u106 106),Z550,Z550⟩,Z1410,Z2238,(R u58 Z3176 58)⟩,⟨⟨Z772,Z4132,Z772,Z772⟩,Z1566,Z2433,Z3390⟩,⟨Z1000,Z1746,Z2647,Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4016,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1300,Z2048,Z2853⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2299 u41 41) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4154,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1586,Z2474,Z3577⟩,⟨Z1048,Z1784,Z2681,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),Z1835,(R (R Z2752 u101 101) u125 125)⟩,⟨⟨Z453,(R Z4037 u106 106),Z453,Z453⟩,(R Z1370 u123 123),(R (R Z2193 u41 41) u59 59),Z2910⟩,⟨⟨(R u70 Z676 70),Z4104,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1507,Z2359,Z3295⟩,⟨Z907,Z1626,Z2568,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1184,(R u70 Z1944 70),(R Z2803 u126 126)⟩,⟨⟨Z507,Z4053,Z507,Z507⟩,Z1389,Z2225,(R u58 Z2972 58)⟩,⟨⟨(R u71 Z730 71),(R Z4120 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2412,Z3335⟩,⟨Z949,(R u65 Z1681 65),(R (R Z2616 u49 49) u59 59),Z3758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3976 u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1249 121),(R u71 Z2004 71),Z2837⟩,⟨⟨Z557,Z4070,Z557,Z557⟩,Z1414,Z2243,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z784,Z4141,Z784,Z784⟩,Z1571,Z2459,Z3437⟩,⟨Z1004,Z1754,Z2654,Z3826⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4020,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1309,Z2059,Z2857⟩,⟨⟨Z612,(R Z4088 u126 126),Z612,Z612⟩,Z1466,Z2315,Z3267⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,Z1610,Z2483,Z3603⟩,⟨(R Z1055 u69 69),Z1795,Z2686,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),Z1840,Z2757⟩,⟨⟨(R Z473 u106 106),Z4041,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1374 u123 123),Z2201,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z688 7),Z4108,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,Z2382,Z3307⟩,⟨Z926,Z1634,Z2579,Z3708⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1196,(R u70 Z1950 70),Z2808⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,Z1394,Z2229,Z3096⟩,⟨⟨Z746,Z4124,Z746,Z746⟩,Z1550,Z2419,Z3351⟩,⟨Z973,Z1718,Z2627,Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3986,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1257 121),Z2019,Z2841⟩,⟨⟨Z570,Z4074,Z570,Z570⟩,Z1419,Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z790,(R Z4145 u126 126),Z790,Z790⟩,Z1576,Z2463,Z3510⟩,⟨Z1032,Z1772,Z2665,Z3830⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4024,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1319 u122 122),Z2063,Z2880⟩,⟨⟨(R Z627 u69 69),Z4092,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),(R (R Z2327 u101 101) u125 125),Z3271⟩,⟨⟨Z878,Z4162,Z878,Z878⟩,Z1614,Z2487,Z3615⟩,⟨(R u70 Z1086 70),Z1799,Z2690,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3930,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),Z1847,Z2768⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1379,Z2214,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1529 u126 126),Z2390,(R Z3313 u126 126)⟩,⟨Z933,Z1638,(R Z2588 u122 122),Z3718⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,Z1204,(R u7 Z1967 7),Z2813⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,Z1405,Z2233,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1562,Z2424,Z3380⟩,⟨Z980,(R Z1741 u106 106),(R Z2642 u123 123),Z3786⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4000,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1263,Z2035,Z2846⟩,⟨⟨Z578,Z4078,Z578,Z578⟩,Z1423,(R Z2270 u106 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4149,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1582,Z2468,Z3545⟩,⟨Z1039,Z1777,Z2676,Z3859⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4029,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2107 121),Z2884⟩,⟨⟨(R u6 Z648 6),Z4096,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1480 u125 125),Z2332,Z3275⟩,⟨⟨Z889,Z4166,Z889,Z889⟩,Z1618,(R u121 Z2523 121),Z3619⟩,⟨(R u70 Z1095 70),Z1825,Z2695,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),Z1830,(R Z2748 u125 125)⟩,⟨⟨Z424,Z4034,Z424,Z424⟩,Z1354,(R Z2139 u41 41),Z2907⟩,⟨⟨(R u70 Z670 70),Z4101,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2343,Z3280⟩,⟨Z900,Z1623,(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u37 Z1860 37),Z2792⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,Z1386,(R Z2222 u123 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z726 71),(R Z4117 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2409,Z3327⟩,⟨Z945,(R u65 Z1670 65),Z2594,Z3733⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3972,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1214,(R u71 Z1994 71),Z2833⟩,⟨⟨Z551,Z4067,Z551,Z551⟩,Z1411,Z2240,(R Z3182 u61 61)⟩,⟨⟨Z777,(R Z4138 u126 126),Z777,Z777⟩,Z1567,Z2435,Z3422⟩,⟨Z1001,Z1749,Z2648,Z3801⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4017,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1303,Z2049,Z2854⟩,⟨⟨Z607,Z4084,Z607,Z607⟩,Z1456,Z2303,Z3264⟩,⟨⟨(R u65 Z837 65),Z4155,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1587,Z2477,Z3578⟩,⟨(R Z1051 u69 69),Z1786,Z2682,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),Z1836,Z2753⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,(R Z1371 u123 123),(R (R Z2194 u41 41) u59 59),Z2911⟩,⟨⟨(R u70 Z677 70),Z4105,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1508,(R (R Z2376 u106 106) u126 126),Z3296⟩,⟨Z913,Z1628,Z2570,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1187,(R u70 Z1946 70),(R Z2805 u126 126)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,Z1390,Z2226,Z3052⟩,⟨⟨(R u71 Z732 71),(R (R Z4121 u106 106) u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2414,Z3337⟩,⟨Z950,(R u65 Z1682 65),(R (R Z2618 u49 49) u59 59),Z3759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3978,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1251 121),(R Z2005 u101 101),Z2838⟩,⟨⟨Z566,Z4071,Z566,Z566⟩,Z1415,Z2254,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z786,Z4142,Z786,Z786⟩,Z1572,Z2460,Z3439⟩,⟨Z1013,Z1760,Z2655,Z3827⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4021 u106 106),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1312,Z2060,Z2858⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1468,(R (R Z2323 u101 101) u125 125),Z3268⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1611,Z2484,Z3610⟩,⟨(R Z1056 u69 69),Z1796,Z2687,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3924,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),Z1841,Z2758⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,Z1375,Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4109,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2383,Z3308⟩,⟨Z928,Z1635,Z2580,Z3710⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,Z1198,(R u70 Z1951 70),Z2810⟩,⟨⟨Z521,Z4059,Z521,Z521⟩,Z1402,Z2230,Z3097⟩,⟨⟨Z749,Z4125,Z749,Z749⟩,Z1553,Z2420,Z3372⟩,⟨Z975,Z1722,Z2630,Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3991,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),Z2022,Z2843⟩,⟨⟨Z574,(R Z4075 u126 126),Z574,Z574⟩,Z1420,Z2266,Z3246⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,Z1578,Z2464,Z3512⟩,⟨Z1034,Z1773,Z2666,Z3832⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4026,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1320 u122 122),(R u121 Z2102 121),Z2881⟩,⟨⟨(R Z632 u69 69),Z4093,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1477 u125 125),(R (R Z2328 u101 101) u125 125),Z3272⟩,⟨⟨Z880,(R Z4163 u126 126),Z880,Z880⟩,Z1615,(R u121 Z2516 121),Z3616⟩,⟨(R u70 Z1089 70),Z1820,Z2691,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3932,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z1848,Z2780⟩,⟨⟨Z481,(R Z4046 u126 126),Z481,Z481⟩,Z1380,(R Z2217 u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z714 71),(R Z4113 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u126 126),Z2392,(R Z3314 u126 126)⟩,⟨Z935,Z1639,(R Z2589 u122 122),Z3719⟩⟩,⟨⟨⟨Z188,Z3964,Z188,Z188⟩,Z1207,(R u37 (R u7 Z1971 7) 37),Z2814⟩,⟨⟨Z526,Z4063,Z526,Z526⟩,Z1406,Z2234,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z760,Z4129,Z760,Z760⟩,Z1563,Z2425,Z3382⟩,⟨Z986,(R Z1743 u106 106),(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4011 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,Z2039,Z2847⟩,⟨⟨Z579,(R Z4079 u106 106),Z579,Z579⟩,Z1427,(R Z2271 u106 106),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4151 u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1583,Z2471,Z3546⟩,⟨Z1041,Z1778,Z2677,Z3860⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4030 u126 126),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2109 121),Z2885⟩,⟨⟨(R u70 Z661 70),Z4097,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2335,Z3276⟩,⟨⟨Z892,(R Z4167 u126 126),Z892,Z892⟩,Z1619,(R u121 Z2525 121),Z3620⟩,⟨(R u70 Z1097 70),Z1826,Z2696,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,Z1832,(R (R Z2750 u101 101) u125 125)⟩,⟨⟨Z437,Z4035,Z437,Z437⟩,Z1356,Z2170,Z2908⟩,⟨⟨(R u70 Z673 70),(R Z4102 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2345,Z3281⟩,⟨Z902,Z1624,Z2537,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1170,(R u37 Z1869 37),(R Z2800 u126 126)⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,Z1387,Z2223,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z727 71),(R Z4118 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1535,Z2410,Z3328⟩,⟨Z947,(R u65 Z1675 65),Z2613,Z3735⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3974,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1215,(R u71 Z2002 71),Z2834⟩,⟨⟨Z552,Z4068,Z552,Z552⟩,Z1412,Z2241,Z3211⟩,⟨⟨Z778,Z4139,Z778,Z778⟩,Z1569,Z2456,Z3432⟩,⟨Z1002,Z1751,Z2651,Z3803⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1306,Z2051,Z2855⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1457,Z2306,Z3265⟩,⟨⟨Z840,(R Z4156 u126 126),Z840,Z840⟩,Z1595,Z2479,Z3579⟩,⟨(R Z1053 u69 69),Z1789,Z2684,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3917 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1139 71),Z1837,Z2754⟩,⟨⟨(R Z469 u106 106),Z4039,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1372 u123 123),(R Z2195 u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z679 70),Z4106,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1509,(R (R Z2378 u106 106) u126 126),Z3297⟩,⟨Z916,Z1629,Z2571,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,(R u70 Z1947 70),Z2806⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1392,Z2227,(R Z3077 u59 59)⟩,⟨⟨Z735,(R Z4122 u106 106),Z735,Z735⟩,Z1547,Z2416,Z3339⟩,⟨Z951,(R Z1687 u101 101),(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1252 121),Z2011,Z2839⟩,⟨⟨Z568,Z4072,Z568,Z568⟩,Z1416,Z2255,(R Z3235 u61 61)⟩,⟨⟨Z787,Z4143,Z787,Z787⟩,Z1573,Z2461,Z3472⟩,⟨Z1019,Z1763,Z2657,Z3828⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4022,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1317 u122 122),Z2061,Z2859⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1471,(R Z2325 u125 125),Z3269⟩,⟨⟨Z875,(R Z4160 u126 126),Z875,Z875⟩,Z1612,Z2485,Z3613⟩,⟨(R u6 Z1060 6),Z1797,Z2688,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1148 71),Z1843,Z2764⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,Z1376,Z2205,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u7 Z694 7),Z4110,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1518,Z2385,Z3309⟩,⟨Z929,Z1636,Z2583,Z3712⟩⟩,⟨⟨⟨Z162,(R Z3957 u106 106),Z162,Z162⟩,Z1200,(R Z1952 u101 101),Z2811⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1403,Z2231,Z3098⟩,⟨⟨Z752,Z4126,Z752,Z752⟩,Z1558,Z2421,Z3373⟩,⟨Z976,Z1725,Z2639,Z3764⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3993 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),Z2025,Z2844⟩,⟨⟨Z575,Z4076,Z575,Z575⟩,Z1421,Z2268,Z3247⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1579,Z2465,Z3514⟩,⟨Z1035,Z1774,Z2674,Z3847⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),(R u121 Z2104 121),Z2882⟩,⟨⟨Z633,Z4094,Z633,Z633⟩,(R Z1478 u125 125),Z2329,Z3273⟩,⟨⟨Z884,Z4164,Z884,Z884⟩,Z1616,(R u121 Z2519 121),Z3617⟩,⟨(R u70 Z1091 70),Z1823,Z2693,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3934,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z1849,Z2785⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1381,(R Z2219 u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z720 71),(R Z4114 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1531 u126 126),Z2394,Z3317⟩,⟨Z937,Z1640,(R Z2591 u122 122),Z3721⟩⟩,⟨⟨⟨Z189,Z3966,Z189,Z189⟩,Z1210,(R u7 Z1978 7),Z2815⟩,⟨⟨Z527,Z4064,Z527,Z527⟩,Z1407,Z2235,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z766,(R Z4130 u126 126),Z766,Z766⟩,Z1564,Z2427,Z3384⟩,⟨Z998,(R Z1744 u106 106),(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4012 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u58 Z1289 58),Z2042,Z2849⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,Z1428,(R Z2275 u106 106),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4152,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1584,Z2472,Z3572⟩,⟨Z1043,Z1780,Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4031,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1346 u25 25) u59 59),(R Z2112 u106 106),Z2887⟩,⟨⟨(R u70 Z664 70),Z4098,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2340,Z3277⟩,⟨Z894,Z1620,(R u121 Z2528 121),Z3632⟩,⟨(R u70 Z1099 70),Z1827,Z2698,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,Z1833,(R (R Z2751 u101 101) u125 125)⟩,⟨⟨Z450,Z4036,Z450,Z450⟩,Z1365,(R (R Z2191 u41 41) u59 59),Z2909⟩,⟨⟨(R u70 Z674 70),Z4103,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,Z2357,Z3284⟩,⟨Z905,Z1625,Z2541,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1181,(R u6 Z1918 6),(R Z2801 u126 126)⟩,⟨⟨Z506,(R Z4052 u106 106),Z506,Z506⟩,Z1388,Z2224,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z729 71),(R Z4119 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1538,Z2411,Z3333⟩,⟨Z948,(R u65 Z1676 65),(R (R Z2615 u49 49) u59 59),Z3756⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3975 u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1246 121),(R u71 Z2003 71),Z2836⟩,⟨⟨Z553,Z4069,Z553,Z553⟩,Z1413,Z2242,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z781,Z4140,Z781,Z781⟩,Z1570,Z2458,Z3434⟩,⟨Z1003,Z1752,Z2653,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4019,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,Z2054,Z2856⟩,⟨⟨Z610,Z4086,Z610,Z610⟩,Z1462,Z2309,Z3266⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1609,Z2482,Z3591⟩,⟨(R Z1054 u69 69),Z1794,Z2685,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3918 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),Z1839,Z2755⟩,⟨⟨(R Z472 u106 106),Z4040,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1373 u123 123),Z2200,(R u121 Z2943 121)⟩,⟨⟨Z682,Z4107,Z682,Z682⟩,Z1510,(R (R Z2381 u106 106) u126 126),Z3300⟩,⟨Z925,Z1630,Z2577,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1194,(R u70 Z1949 70),Z2807⟩,⟨⟨Z516,Z4057,Z516,Z516⟩,Z1393,Z2228,Z3095⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,Z1549,Z2418,Z3341⟩,⟨Z968,Z1693,(R (R Z2620 u49 49) u59 59),Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3984,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1255 121),Z2016,Z2840⟩,⟨⟨Z569,Z4073,Z569,Z569⟩,Z1417,Z2257,(R Z3236 u59 59)⟩,⟨⟨Z789,Z4144,Z789,Z789⟩,Z1575,Z2462,Z3508⟩,⟨Z1022,Z1769,Z2660,Z3829⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1318 u122 122),Z2062,Z2878⟩,⟨⟨Z625,(R Z4091 u106 106),Z625,Z625⟩,Z1475,(R (R Z2326 u101 101) u125 125),Z3270⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,Z1613,Z2486,Z3614⟩,⟨(R u6 Z1069 6),Z1798,Z2689,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3928,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),Z1846,Z2767⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1377,Z2209,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u7 Z697 7),(R Z4111 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2388,Z3310⟩,⟨Z931,Z1637,Z2586,Z3716⟩⟩,⟨⟨⟨Z163,(R Z3958 u106 106),Z163,Z163⟩,Z1202,Z1958,Z2812⟩,⟨⟨Z524,(R Z4061 u126 126),Z524,Z524⟩,Z1404,Z2232,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z755,Z4127,Z755,Z755⟩,Z1561,Z2422,Z3378⟩,⟨Z977,Z1731,(R Z2641 u123 123),Z3784⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3994 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),Z2028,Z2845⟩,⟨⟨Z577,Z4077,Z577,Z577⟩,Z1422,Z2269,Z3257⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1581,Z2467,Z3515⟩,⟨Z1037,Z1775,Z2675,Z3858⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4028,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1322,(R u121 Z2106 121),Z2883⟩,⟨⟨(R u6 Z635 6),Z4095,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1479 u125 125),Z2330,Z3274⟩,⟨⟨Z886,(R Z4165 u126 126),Z886,Z886⟩,Z1617,(R u121 Z2522 121),Z3618⟩,⟨(R u70 Z1093 70),Z1824,Z2694,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3935 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),Z1850,Z2786⟩,⟨⟨Z490,Z4048,Z490,Z490⟩,Z1383,(R Z2220 u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z721 71),(R Z4115 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1532 u126 126),Z2399,Z3319⟩,⟨Z939,(R u1 Z1644 1),(R Z2592 u122 122),Z3722⟩⟩,⟨⟨⟨Z190,Z3968,Z190,Z190⟩,Z1212,(R u71 Z1991 71),Z2817⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,Z1408,Z2236,(R Z3104 u122 122)⟩,⟨⟨Z769,Z4131,Z769,Z769⟩,Z1565,Z2430,Z3386⟩,⟨Z999,(R Z1745 u106 106),(R Z2646 u123 123),Z3791⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4015,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1297,Z2045,Z2850⟩,⟨⟨Z590,Z4082,Z590,Z590⟩,(R (R Z1450 u25 25) u61 61),Z2276,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z834 65),Z4153,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1585,Z2473,Z3575⟩,⟨Z1045,Z1783,Z2679,Z3862⟩⟩,⟨⟨⟨Z417,Z4032,Z417,Z417⟩,(R Z1347 u59 59),Z2135,Z2890⟩,⟨⟨(R u70 Z667 70),Z4099,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,Z2341,Z3278⟩,⟨Z897,Z1621,(R u121 Z2529 121),Z3637⟩,⟨(R u70 Z1100 70),Z1828,(R (R Z2722 u49 49) u61 61),Z3904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095575 ok1095575)
