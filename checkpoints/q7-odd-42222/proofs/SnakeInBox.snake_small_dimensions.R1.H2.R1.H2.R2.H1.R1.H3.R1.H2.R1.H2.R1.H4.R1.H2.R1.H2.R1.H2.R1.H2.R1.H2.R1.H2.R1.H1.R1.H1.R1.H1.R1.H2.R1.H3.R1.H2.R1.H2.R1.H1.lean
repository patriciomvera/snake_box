import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2182849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13892812828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 98531217785703672605851654) (lf 1007667)) (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 1351139265060642858) (lf 123709085556937) (lf 3326223)) (node (lf 1237015) (lf 2523186) (lf 14765744282) (lf 3490121)) (node (lf 981886983952621714) (lf 11732412989545260630046) (lf 23891558468) (lf 3375485))) (node (node (node (lf 4630683653) (lf 13892911144) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 128107668906181) (lf 16712016057)) (node (node (lf 5435957257) (lf 14362894422) (lf 5435957257) (lf 5435957257)) (lf 3154468903) (lf 1531274456545771540) (lf 3178785)) (node (lf 118209782145171) (lf 855785096552431766) (lf 68725718556701) (lf 3473751)) (node (lf 8117414155484147122316) (lf 140200551833759) (lf 130857387475110) (lf 12214919222))) (node (node (node (lf 1237127) (lf 136350985551916) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 119860593524930) (lf 2089198)) (node (node (lf 1543675923) (lf 17047289928) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 118761685827734) (lf 3178801)) (node (lf 88520954929289) (lf 1531963) (lf 139103053717709) (lf 3375461)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 1024109) (lf 15033171975))) (node (node (node (lf 110511187435657) (lf 17047142454) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 14832738445) (lf 3482023)) (node (node (lf 46730922074117) (lf 17047388244) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 136903762026649) (lf 3350935)) (node (lf 32437539397651) (lf 139100906021021) (lf 12986944728738600452128) (lf 3441009)) (node (lf 87046200935750735069642768) (lf 5704851525) (lf 13503516619794991923246) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 8486430125394151096454) (lf 1666398938913718322)) (node (node (lf 1187975) (lf 117660629778496) (lf 1187975) (lf 1187975)) (lf 103915460059301) (lf 941365585509941392) (lf 3211543)) (node (lf 30238650343447) (lf 2523156) (lf 53332555816989) (lf 3260747)) (node (lf 10478164982626875818004) (lf 140200686117051) (lf 61029808136231) (lf 3473789))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 8560226109437932765320) (lf 8389615675)) (node (node (lf 9731940489) (lf 16643981379) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 990910679573102740) (lf 3309863)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 123709890978005) (lf 3277149)) (node (lf 2214846487) (lf 1581121) (lf 136904835670185) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 162730942472230) (lf 7315497029) (lf 17114710206)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 3288719401) (lf 119311441764505) (lf 3473717)) (node (lf 88520954912905) (lf 105016045559963) (lf 9298167940976811344076) (lf 3506533)) (node (lf 53328528793629) (lf 869299194036617376) (lf 8389500973) (lf 16644104312))) (node (node (node (lf 24740957888517) (lf 109963645616186) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 647239) (lf 3211529)) (node (node (lf 5704491029) (lf 138552827412566) (lf 5704491029) (lf 5704491029)) (lf 97318390276241) (lf 136903761928345) (lf 3473729)) (node (lf 10404368998033204142098) (lf 139100905906333) (lf 123709823844560) (lf 3359091)) (node (lf 123705863954589) (lf 5704818693) (lf 139654017433774) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 94569274638376) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 40136939708425) (lf 16913465556)) (node (node (lf 1433735) (lf 138551351017536) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 5704933395) (lf 3424537)) (node (lf 84022336846697872777953286) (lf 1396149973036711958) (lf 53332555767885) (lf 3375445)) (node (lf 121506840682651) (lf 140200686117039) (lf 1612349146650951718) (lf 10200743943))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 647245) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 2080835) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 1540282755446358038) (lf 3424553)) (node (lf 18143619768329) (lf 106115288604825) (lf 121510733455517) (lf 3342687)) (node (lf 4228112407) (lf 175926223028256) (lf 136355079848104) (lf 13422362631))) (node (node (node (lf 79791760533807327459983364) (lf 12214460470) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824421) (lf 7315496973) (lf 3227907)) (node (node (lf 46730922074131) (lf 16913129596) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 136903762043081) (lf 3408183)) (node (lf 6789122479188201341064) (lf 855787295844155546) (lf 52232909938719) (lf 3457383)) (node (lf 53328528777241) (lf 581699) (lf 7315497005) (lf 2080903))) (node (node (node (lf 95117487743109) (lf 117660227125306) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 1695943) (lf 3178765)) (node (node (lf 117108257235091) (lf 138553498501216) (lf 117108257235091) (lf 117108257235091)) (lf 864788446912512144) (lf 1794139) (lf 3178821)) (node (lf 102815008792731) (lf 1564735) (lf 1013430876934635680) (lf 3408249)) (node (lf 88521223381137) (lf 117111747289221) (lf 202317522370640) (lf 17046896664)))) (node (node (node (node (lf 872488965) (lf 11274838056) (lf 872488965) (lf 872488965)) (lf 92370051022980) (lf 1477224663142137864) (lf 3080313)) (node (node (lf 1140957193) (lf 1597519) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 51132995624981) (lf 3277083)) (node (lf 100615985504407) (lf 855785096552431766) (lf 53332555702301) (lf 3490133)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 130857454854342) (lf 11274616839))) (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 12175328519692063703106) (lf 208915598770268)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 119311441649815) (lf 3391789)) (node (lf 1261025489527668744) (lf 864792845495894168) (lf 123709890928797) (lf 3473761)) (node (lf 10805829783) (lf 106115691421881) (lf 8389501035) (lf 14227767303))) (node (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 14027432077) (lf 3326211)) (node (node (lf 15944596496389) (lf 123159530176596) (lf 15944596496389) (lf 15944596496389)) (lf 4362477609) (lf 136904298930389) (lf 3391803)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 53332690051153) (lf 3309935)) (node (lf 35736342700049) (lf 1630403) (lf 15906472108) (lf 100065759117336))) (node (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 102266259734699) (lf 6510223433) (lf 3211535)) (node (node (lf 117108257235077) (lf 17047535718) (lf 117108257235077) (lf 117108257235077)) (lf 417811) (lf 6376087579) (lf 3342663)) (node (lf 120409073885339) (lf 35738356211759) (lf 7181492323) (lf 3506553)) (node (lf 123705863938193) (lf 954875284410613892) (lf 202317522141232) (lf 10469531676))))) (node (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 98531217821735768159698950) (lf 811091)) (node (node (lf 647199) (lf 12885549120) (lf 647199) (lf 647199)) (lf 1351139265060642828) (lf 114912724066449) (lf 3358995)) (node (lf 17044108140563) (lf 20669939732) (lf 1810525) (lf 3162443)) (node (lf 1286173) (lf 106115691405495) (lf 195720318304324) (lf 3391869))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 56627600613411) (lf 128107668971721) (lf 136904768684216)) (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 1531270608053633044) (lf 3277089)) (node (lf 118209782210711) (lf 104465886920854) (lf 68725718491165) (lf 3490135)) (node (lf 8117414157133615890572) (lf 7084410014100092207262) (lf 136904835915977) (lf 12482723847))) (node (node (node (lf 1368199) (lf 138550008840236) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 1679437) (lf 17114710206)) (node (node (lf 82814444134824463330082835) (lf 14227767375) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622125) (lf 14430027926) (lf 3375413)) (node (lf 119307817394327) (lf 11585104751532957909034) (lf 121510330736797) (lf 3391845)) (node (lf 1318945) (lf 869299194305118384) (lf 893005) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 105565599039546) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 15906480269) (lf 3514795)) (node (node (lf 5704458261) (lf 123159664394326) (lf 5704458261) (lf 5704458261)) (lf 106114751783085) (lf 136904298930377) (lf 3375425)) (node (lf 50031738724379) (lf 106115557073053) (lf 1585320401457348640) (lf 3457393)) (node (lf 87046201075363972919820304) (lf 46734143692805) (lf 140203773452463) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 8486466157489704943750) (lf 2072825)) (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 1008921229322190992) (lf 3277079)) (node (lf 47832447000599) (lf 1499191) (lf 68725718605909) (lf 3293515)) (node (lf 10478164982626875768844) (lf 106115691372719) (lf 1612349146651181126) (lf 3506557))) (node (node (node (lf 13221601413) (lf 136350717116456) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 8560262138234951729288) (lf 8255266875)) (node (node (lf 10805715085) (lf 16644595832) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 1761367) (lf 3326247)) (node (lf 1253401) (lf 101717107875993) (lf 139103322218715) (lf 3211615)) (node (lf 4228128799) (lf 35738356162593) (lf 136355080093896) (lf 1597447))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 162730472685576) (lf 5167947789) (lf 3162371)) (node (node (lf 84672462880915) (lf 16643981391) (lf 84672462880915) (lf 84672462880915)) (lf 4362477615) (lf 123709622509769) (lf 3506485)) (node (lf 101715094446217) (lf 105015911211163) (lf 53332690034775) (lf 3539301)) (node (lf 35736342749209) (lf 869298094524989600) (lf 7315497005) (lf 16912449543))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 778319) (lf 3227913)) (node (node (lf 5704425477) (lf 17047404630) (lf 5704425477) (lf 5704425477)) (lf 106114751766673) (lf 9150593986187843240136) (lf 3506497)) (node (lf 10404369013426501156891) (lf 1135012671898730668) (lf 123709823844512) (lf 3539315)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 7449976913) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 93469629776035) (lf 1477224663142154308) (lf 2039929)) (node (node (lf 1433759) (lf 17047224384) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 6107619411) (lf 3490073)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 68725987057749) (lf 3391829)) (node (lf 121506572230805) (lf 140200686117023) (lf 131407277777095) (lf 10201653272))) (node (node (node (lf 7231862348606289805445) (lf 102266124582956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 745551) (lf 208915598884972)) (node (node (lf 11879456905) (lf 2080963) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 1540278906820018198) (lf 3457321)) (node (lf 1261025489527685140) (lf 136902151184553) (lf 139103053766813) (lf 3375457)) (node (lf 6375596055) (lf 1441187619047604256) (lf 7181459499) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 13893025846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 92919941079177) (lf 14027432133) (lf 3252619)) (node (node (lf 1946329107) (lf 2080847) (lf 1946329107) (lf 1946329107)) (lf 35737416605713) (lf 119311441666201) (lf 3506487)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 12913153249393756454942) (lf 3539303)) (node (lf 35736342732817) (lf 680003) (lf 68726792233005) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 1958095) (lf 3195149)) (node (node (lf 117108525670547) (lf 17047486560) (lf 117108525670547) (lf 117108525670547)) (lf 450611) (lf 6376104027) (lf 3227973)) (node (lf 120407194837147) (lf 35738356244535) (lf 843875) (lf 3424633)) (node (lf 106113677893785) (lf 954875284611965122) (lf 202317522370608) (lf 100066027552796)))) (node (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 94569074278532) (lf 128107668906183) (lf 3080313)) (node (node (lf 2214731789) (lf 14227767363) (lf 2214731789) (lf 2214731789)) (lf 3288719399) (lf 46734814781461) (lf 3440925)) (node (lf 118208171548823) (lf 104465954168998) (lf 68725987057693) (lf 3539285)) (node (lf 8117288054694580748428) (lf 140200551866543) (lf 130857454854310) (lf 11275395112))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 1679555) (lf 16980484317)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 14497276102) (lf 3440941)) (node (lf 84122774184073) (lf 1116998273120780456) (lf 139103322218701) (lf 3490145)) (node (lf 12819112095) (lf 106115691421873) (lf 8389501035) (lf 14228185172))) (node (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 101716168319113) (lf 14832738501) (lf 3350935)) (node (node (lf 1946361877) (lf 126458065109076) (lf 1946361877) (lf 1946361877)) (lf 3288670225) (lf 123709622493337) (lf 3440955)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 53332690051105) (lf 3342703)) (node (lf 53328528744465) (lf 1613893) (lf 1957999) (lf 102264782405656))) (node (node (node (lf 139271) (lf 17047175226) (lf 139271) (lf 139271)) (lf 102266259726498) (lf 53331750363153) (lf 3244303)) (node (node (lf 117108525670533) (lf 138555109113976) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 6107586587) (lf 3375433)) (node (lf 102815008776339) (lf 35738356211743) (lf 6913024035) (lf 3539321)) (node (lf 123708011454621) (lf 1630279) (lf 202317387923504) (lf 13087506460))))) (node (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 127008023060679) (lf 811059)) (node (node (lf 647215) (lf 13893107776) (lf 647215) (lf 647215)) (lf 97318390292645) (lf 123709085556881) (lf 3490067)) (node (lf 30238247673875) (lf 20669939732) (lf 53332555817045) (lf 3195211)) (node (lf 15944730714125) (lf 106115691405487) (lf 23891640388) (lf 3416479))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 8560262142083443769540) (lf 8389615723)) (node (node (lf 5436088337) (lf 15033983072) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 12544200348022960848916) (lf 3211559)) (node (lf 6715326495144419672198) (lf 106115288719529) (lf 105180088500219139439820828) (lf 3539287)) (node (lf 1302559) (lf 9371810785588751483038) (lf 136904835915945) (lf 12483354682))) (node (node (node (lf 1630343) (lf 17047060524) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 5436448837) (lf 2089150)) (node (node (lf 10134659219) (lf 14228774996) (lf 10134659219) (lf 10134659219)) (lf 3288719405) (lf 123709622509781) (lf 3391797)) (node (lf 101715094462601) (lf 11585104751532957909018) (lf 139103053717661) (lf 3424613)) (node (lf 18144022470681) (lf 869299194305118368) (lf 892973) (lf 15436144742))) (node (node (node (lf 1155085) (lf 12482797626) (lf 1155085) (lf 1155085)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 3547567)) (node (node (lf 1946329093) (lf 126458199326806) (lf 1946329093) (lf 1946329093)) (lf 106114751783081) (lf 123709622395033) (lf 3408193)) (node (lf 32437673615379) (lf 139101174472877) (lf 1585320401457250336) (lf 3482023)) (node (lf 88521357631641) (lf 4899512325) (lf 139654017630414) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 6644129827) (lf 1646665) (lf 2040021)) (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 130304007577765) (lf 5839167571) (lf 3375385)) (node (lf 47832446984211) (lf 34638307581975) (lf 51133398294557) (lf 3342667)) (node (lf 88521223397525) (lf 106115691372703) (lf 1612349146651181094) (lf 3539325))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 8560262142083443769480) (lf 8255135803)) (node (node (lf 11879456909) (lf 16912449603) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 52232641372183) (lf 3375401)) (node (lf 18143619768341) (lf 136901614297257) (lf 123709890977949) (lf 3277151)) (node (lf 4228112411) (lf 1441187619047604256) (lf 136355080093864) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 1333091880732508168) (lf 7315628109) (lf 3187075)) (node (node (lf 1220629) (lf 16644694136) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 136904298930391) (lf 3522869)) (node (lf 119309428007061) (lf 104466222637226) (lf 53332690034719) (lf 3359079)) (node (lf 53330676293663) (lf 1597507) (lf 8389501005) (lf 16912539772))) (node (node (node (lf 9887797112474236461060) (lf 13893058618) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438613270563) (lf 909391) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751733905) (lf 9150562459341049888920) (lf 3522881)) (node (lf 10404369013426501148690) (lf 1135011022429847708) (lf 123709823778976) (lf 3252619)) (node (lf 123705863954585) (lf 117111747322053) (lf 7449976881) (lf 136349643374616)))) (node (node (node (node (lf 873787397950718084) (lf 102265856147496) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1477220814650114056) (lf 3080313)) (node (node (lf 927837191354318982) (lf 13422362691) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 5839151123) (lf 3522841)) (node (lf 100615582834835) (lf 105015777091735) (lf 53332555767837) (lf 3424597)) (node (lf 121506840682637) (lf 105015911309487) (lf 131407277777063) (lf 10469212167))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 876623) (lf 208915598884956)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1540282755446259734) (lf 3522857)) (node (lf 1261021641035644936) (lf 136902151184537) (lf 123709890928845) (lf 3408225)) (node (lf 6375858207) (lf 1441187619047604256) (lf 1941613) (lf 1105999))) (node (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (lf 128104447402149) (lf 14832771277) (lf 3285391)) (node (node (lf 46731190509587) (lf 2080975) (lf 46731190509587) (lf 46731190509587)) (lf 4362477613) (lf 136903762043033) (lf 3522871)) (node (lf 7969822190145161576596) (lf 104466155389082) (lf 12913148743045081579550) (lf 3211631)) (node (lf 53328528777233) (lf 811075) (lf 139104127393965) (lf 92369177608216))) (node (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 1712209) (lf 3244301)) (node (node (lf 86321931657349) (lf 136354877866086) (lf 86321931657349) (lf 86321931657349)) (lf 483379) (lf 6241869851) (lf 3211591)) (node (lf 102814874558611) (lf 35738356244527) (lf 876643) (lf 3449251)) (node (lf 123705863938201) (lf 918844288368394372) (lf 1657385143260282928) (lf 102265050841116)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 128107132035269) (lf 3080313)) (node (node (lf 2214731785) (lf 14228676692) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 51132995510293) (lf 3490077)) (node (lf 118209782161559) (lf 104465954168982) (lf 68725718556749) (lf 3359063)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 127558852591782) (lf 11543085063))) (node (node (node (lf 581639) (lf 117659287601196) (lf 581639) (lf 581639)) (lf 127005338427555) (lf 1794253) (lf 16980484285)) (node (node (lf 7674638256168252833928) (lf 136352864600136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 14497276054) (lf 3457325)) (node (lf 101715094462613) (lf 1116994424628641944) (lf 123709890863261) (lf 3514795)) (node (lf 10671579287) (lf 106115691421857) (lf 7315742765) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 136351656640566) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 15906480325) (lf 3416479)) (node (node (lf 46731190542357) (lf 136353669906516) (lf 46731190542357) (lf 46731190542357)) (lf 4362477585) (lf 136903762026697) (lf 3522875)) (node (lf 1269787) (lf 103916399599773) (lf 53332689952801) (lf 3375473)) (node (lf 53330676293657) (lf 46734412161093) (lf 7449960551) (lf 105563317338136))) (node (node (node (lf 253969) (lf 12885450816) (lf 253969) (lf 253969)) (lf 1417261) (lf 6510223377) (lf 3260687)) (node (node (lf 954846693886673028) (lf 17047683192) (lf 954846693886673028) (lf 954846693886673028)) (lf 3691405347) (lf 104576584825608357357961242) (lf 3408201)) (node (lf 981871590655615122) (lf 34638576148527) (lf 195720318304324) (lf 3187075)) (node (lf 106113677861009) (lf 56630687899719) (lf 1007715) (lf 109961632350236))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 7896134315035445444742) (lf 679987)) (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292621) (lf 123709085524113) (lf 3178773)) (node (lf 47830433718291) (lf 20669939732) (lf 68725987057755) (lf 3244363)) (node (lf 51129237069845) (lf 106115691405471) (lf 1892455) (lf 3441021))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 7969930299079227113608) (lf 8389615707)) (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 1531274456545656852) (lf 3227943)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 105181121531399715726917660) (lf 3359067)) (node (lf 2214846491) (lf 9371810785588483047582) (lf 128108608430249) (lf 12885426183))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 1333091880732508168) (lf 6241755205) (lf 17114710206)) (node (node (lf 10403094675) (lf 14362001487) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 136903762043093) (lf 3424565)) (node (lf 119307280507017) (lf 11585104749883086422042) (lf 139103053652125) (lf 3457381)) (node (lf 35736342749213) (lf 869299194305052832) (lf 8389501005) (lf 16643981319))) (node (node (node (lf 24740957921293) (lf 13087752250) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034107016) (lf 663631) (lf 3178761)) (node (node (lf 46731190509573) (lf 136353804124246) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 136904298930329) (lf 3440961)) (node (lf 50031738740763) (lf 139101174472861) (lf 1585320401323032608) (lf 3539313)) (node (lf 106113677910173) (lf 5704884293) (lf 131407076245678) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 17046929436) (lf 1335443) (lf 1335443)) (lf 11208532131) (lf 44535120453701) (lf 2072789)) (node (node (lf 1302663) (lf 136352327729216) (lf 1302663) (lf 1302663)) (lf 130304007577741) (lf 6107603027) (lf 3408153)) (node (lf 47832447049751) (lf 1396149973036711974) (lf 68725718605853) (lf 3244369)) (node (lf 88521223397517) (lf 140200686117047) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 13221666949) (lf 17047027752) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 2072701)) (node (node (lf 14026940557) (lf 16913031292) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 1540282755446358086) (lf 3408169)) (node (lf 13745439023113) (lf 136901614297241) (lf 139103053766869) (lf 3318163)) (node (lf 6375596059) (lf 175926223028272) (lf 128108541313192) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (lf 162730942472200) (lf 6241755149) (lf 3195139)) (node (node (lf 1677893651) (lf 16912449615) (lf 1677893651) (lf 1677893651)) (lf 26941055115281) (lf 123709622509721) (lf 3359031)) (node (lf 119309428072601) (lf 104466222637210) (lf 53332690001951) (lf 3408231)) (node (lf 35736342732825) (lf 565315) (lf 8389500973) (lf 2080775))) (node (node (node (lf 9887797121270329483268) (lf 116560715481146) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831877675) (lf 1712335) (lf 3326217)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 9150593986187708924056) (lf 3547567)) (node (lf 87421711769747) (lf 1135012671898615964) (lf 123709555343520) (lf 3375481)) (node (lf 123708011454623) (lf 117111478853765) (lf 7315529777) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 1477224663142154248) (lf 3080313)) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 1744981) (lf 3195163)) (node (lf 118207768879251) (lf 105015642742935) (lf 68725987057741) (lf 3473749)) (node (lf 121508719730837) (lf 105015911309471) (lf 128108608413863) (lf 10470088732))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 876635) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 12617996332616565440534) (lf 3309867)) (node (lf 1261025489527685128) (lf 136901614182553) (lf 139103322218709) (lf 3440993)) (node (lf 10805829787) (lf 175926222913568) (lf 893035) (lf 1695879))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824393) (lf 15906513101) (lf 3293443)) (node (node (lf 5704425491) (lf 117661971955796) (lf 5704425491) (lf 5704425491)) (lf 35737416572945) (lf 123709622493385) (lf 3359035)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 1843297) (lf 3285391)) (node (lf 53330676293661) (lf 1614019) (lf 16913375436) (lf 94568200896536))) (node (node (node (lf 112710479093893) (lf 136351925076026) (lf 112710479093893) (lf 112710479093893)) (lf 95669055742114) (lf 6510223437) (lf 3162383)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 417827) (lf 8255168603) (lf 3227975)) (node (lf 120407060603027) (lf 35738356244511) (lf 811043) (lf 3473785)) (node (lf 106113677893777) (lf 954873085387358340) (lf 1657385143260282928) (lf 105563585773596)))) (node (node (node (node (lf 1409392645) (lf 11274936360) (lf 1409392645) (lf 1409392645)) (lf 25841275035683) (lf 114912455598217) (lf 16712016089)) (node (node (lf 3288473609) (lf 14362001475) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 1531274456545771588) (lf 3522845)) (node (lf 100615985488019) (lf 101167352037526) (lf 51132995575837) (lf 3408215)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 1071984270166769830) (lf 12214255623))) (node (node (node (lf 1122439) (lf 123156845821996) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 1794243) (lf 139104060407996)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 118761685827734) (lf 3522861)) (node (lf 119307280507029) (lf 1116998273120665752) (lf 139103322218653) (lf 3539297)) (node (lf 12819095707) (lf 106115691389089) (lf 68726792478765) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 15906611405) (lf 3449251)) (node (node (lf 1677893637) (lf 138552693194836) (lf 1677893637) (lf 1677893637)) (lf 91880723694654925561987088) (lf 119311307448473) (lf 3277119)) (node (lf 32437673631771) (lf 139100906021037) (lf 1585320401457348688) (lf 3408241)) (node (lf 53330676293649) (lf 5167980613) (lf 7449927727) (lf 10201096216))) (node (node (node (lf 385041) (lf 13087801408) (lf 385041) (lf 385041)) (lf 1351106279510458380) (lf 101553310987325458780586000) (lf 3293455)) (node (node (lf 954848892909928580) (lf 17047715964) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691405331) (lf 14832853147) (lf 3457353)) (node (lf 981886983952629915) (lf 34638576148511) (lf 23891640418) (lf 3219847)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 1007699) (lf 10469629980))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x158a480c2d5075d 0x159a481c5090a96 0x163228cc4770a32 0x127a482c22d0bbe) (w 0x241e434886f07c2 0x24260fc81e90129 0x242e1ae834b0525 0x1b0633b877d0d81)) (q (w 0x1dc4486c7850d89 0x24463c28770921f 0x18cc489c6170f06 0x245e3148632922b) (w 0x1c1a48cc65f0d8d 0x421c86510eda 0x24763c287129237 0xc0a48fc6650dd9))) (q (q (w 0xbd4180492185e6 0x24963b287469247 0x24a62bf89278d92 0x194600086530ca1) (w 0x1bc0b086538cea 0x19e2495c18b0312 0x4043864f0efe 0x24be3ba86e6925b)) (q (w 0x24c630d83b10ee6 0x1b8c367c78f0d9d 0x24d63c7874c9267 0x1b3c3b749378e82) (w 0x24ee3c287829273 0xec431a893d8dca 0x250649e83b0927f 0x2f249fc1dd127d)))) (q (q (q (w 0xbd41814943808e 0x251e3318718928b 0xc0c4a4c9190f0d 0x22e24a5c2f50c6e) (w 0xf6c251494d89aa 0x186c332877a929f 0x2524a9c6cd12a3 0x1a024aac1ef0406)) (q (w 0xa5a32dc0870cb6 0x140c318468180e6 0x19dc3be866692af 0x18224acc08700a6) (w 0x251c36547698ed2 0x25763c7878092b7 0x1a3a4afc38f0c89 0x4d44b0c6c50f0a))) (q (q (w 0x259633286cc92c7 0x4924b3c1bf0a01 0x1dba4b4c1bd0192 0x1dd43b9496b926a) (w 0x14540eb856292db 0x1b5633286d492df 0xeda4b8c93b0ebd 0x1e1439a49738dca)) (q (w 0x1cee39e873a92eb 0x24f41db49778dd6 0x25ee1b8864492f3 0x10e433c877f0e09) (w 0x1e3c3ae497d810e 0x25fe36786ac8ebb 0x260627484d311cd 0x219e43387a50029))))) (q (q (q (q (w 0x2524c1c7750e89 0x223a4c2c7bb118a 0x23724c3c3370662 0x524c4c4e909be) (w 0x24743b8489d913a 0x137c07881569317 0x263e48686e4931b 0x264632e87710c35)) (q (w 0x1b941d649938e86 0x186a4cac7430cba 0x25d438949979316 0x1dd435d49758ace) (w 0x1e1435c49998d8e 0x1a5e3bf86968d73 0x18da4cdc4050b39 0x140c31f499d8a42))) (q (q (w 0x1bb64a886ec933f 0x148431c4951876a 0x268e24684a29343 0x10b4215845307f1) (w 0x269e1c48644934b 0x99c132820f0435 0x26ae28a89749353 0x1d7c4d6c7850e85)) (q (w 0x2524d8c585135f 0x24443a149b385ca 0x1af63b286bc9223 0x199434f49b58f12) (w 0x11bc238842c8d3f 0x26e633086c8936f 0x26ee172823704c9 0x2524dec233063d)))) (q (q (q (w 0x270615789bf8376 0xc824e1c73d0f15 0x1c5a4e2c2370716 0x2524e3c7470eca) (w 0xbcc18749c9870e 0x198c36583089397 0x273e25189cd8e32 0xc144e8c9270b01)) (q (w 0xf5c1ec842a93a7 0x274a4ebc01513ab 0xe3c32149d98ae6 0x1984364830693b7) (w 0x139c0ac49dd8e8e 0x15cc2c049df8402 0x10ac1f6848a93c3 0x264c4f049e3885a))) (q (q (w 0x279e3b2878893cb 0x26d614189b50c65 0x188a4f1c9e31349 0x17fc31a49e989d2) (w 0x18a431a49eb894a 0x27be37683b693db 0x27c63bb892513c1 0xeb24f9c405097d)) (q (w 0x19744b949f586e6 0x25ce33087768cbb 0x1b124cbc9970945 0x27de184865d8cba) (w 0xc724fcc64511e5 0x243c49049fb8742 0x1b2418449fd8c2e 0x16044ffc7470cc2)))))) (q (q (q (q (q (w 0xad615a80949403 0xd3a501c95b060d 0x256c2514a0586e2 0x13a42d48622940f) (w 0x282e11b80949413 0x1d32506c3830639 0x83c133474d8eba 0xe4c04a475d84ca)) (q (w 0x12042b84a0f8722 0x284e1b883b29423 0x282250ac5cf0c71 0xe5418c4a09866e) (w 0xe6c1a64a17846e 0x286e1cc831c9433 0x25245dc5731175 0x6ec15a4a1d85c2))) (q (q (w 0xd3215ac34f06a6 0x272250fc273070a 0xe5c18e49c9870a 0x288e13a83529443) (w 0x972512c17106a5 0xe7404a4a27842a 0x6ec4fc4a298736 0x198c34e41bb83da)) (q (w 0x1a761ca834c83db 0x17ea382c7050871 0x5d406549f9935e 0x28b620284c29457) (w 0xd3a34ec2730d39 0x254517c171072e 0x180431a4a318d3a 0x28d62da82929467)))) (q (q (q (w 0x289a51bc2750699 0x1c644f54a3985ce 0x1b2c32f86630f0e 0x1dd438a46638d8e) (w 0x222a51dc78713d7 0xc0251ec1f303ea 0x29062c08a3f924e 0x128a521c5fd0c02)) (q (w 0x291607183030c0e 0xd32523c48d0961 0x29262f482bd056e 0x292e18389490c65) (w 0x169c2034a4d85ea 0x1dfc3274a4f8816 0x294e2b9857e94a3 0x193632687030871))) (q (q (w 0x1c0e05b82b10129 0x12f252ac4050975 0x8ec2ce4a57823a 0x25764ae86d694b3) (w 0x25252dc1c30761 0x46c25e4a5d8232 0x192c3be868694bf 0x252076c00101da)) (q (w 0x170448a4687816e 0x19f43ab86de94c3 0xf22531c0870702 0x29960fe82ed0662) (w 0x299e06384ff02f9 0x1c72534c383069d 0x38c1844a6b8f1e 0x29be487830094db))))) (q (q (q (q (w 0x25e43194a718c3a 0x8a41254a7383ba 0x29de114824894eb 0x29e62bf85fd0c65) (w 0xc4a53dc7430f06 0xeba53ec0390076 0x18a41b98633127a 0x18544878302927b)) (q (w 0x2a06114830e94ff 0x15fa541c11d063d 0x1e1c3a386370bfa 0x1b1c364865f0cc2) (w 0xeb449786908cbf 0x1a4a363c3710266 0x6f40c04a858e7a 0xacc108827a950f))) (q (q (w 0x8941be830e9513 0x10e432a87089517 0xc6a384c7290cab 0x50412e4a8d8466) (w 0x18fc23181a2951f 0x248a231c36703e6 0x38c25149d193a2 0x2a4e06681a29523)) (q (w 0x47454ac32b0639 0x18744878922952f 0x7440278138921f 0x2a6e1b8831a9533) (w 0x129a54ec32f0635 0xf844d14a9f87c2 0x2a8e16c83b69543 0x2a962c086030945)))) (q (q (q (w 0x3a4553c515153d 0x2a1e0648a869553 0x4ca555c3e10b09 0x47425f4aad8ab6) (w 0x2ac62b9857c955f 0x1614559c9ad0d5d 0x1c4c3a18aa4956b 0x1c1e3838438956f)) (q (w 0x2ada55cc121063d 0x11e42b34ab79322 0x24be49786b09577 0x1ac255ec9770acd) (w 0x24bc12746b18eea 0x186c4c584a0925f 0x75c4f74abf891a 0x2b0e11d831a9583))) (q (q (w 0x186a562c76f0c35 0x19843594ac79272 0x25ce4b986b28cc3 0x21a564c2d51581) (w 0xb544f74acb8cf2 0x19963328694959b 0x18ca348c7750d21 0x1cdc55d46958b82)) (q (w 0x1d1e4f38746959f 0x21a4f3c6330afa 0x25216fc2df0d82 0x163a360c2eb05c6) (w 0x7dc4e44ad187fa 0x2b56085831095a7 0x18cc56bc9710bf5 0x18dc51d84a095b3))))))) (q (q (q (q (q (q (w 0x1ace4dc86b295b7 0xc144dcc6070941 0x1b1456fc71315bb 0x106623c84188d8b) (w 0x24b2558c3e11561 0xc02570c109020a 0x17fc2504ae385e6 0x2b9e271862295cb)) (q (w 0x1282574c93315a9 0x15ec48d4aeb8a26 0x18c2154aed8af2 0x15f2577c4e90b52) (w 0x12341f084a3138e 0x1d1e3a3857e95e3 0x2bce30086050c6e 0x110257ac0e30271))) (q (q (w 0x22cc46a85430a62 0x2be616c89ee95ef 0x2bee5758a3b0c69 0x26fa57ec62914c1) (w 0x26fe18f831d0572 0xc0a57fc60f11c1 0x1b2c1814b0181b6 0xc4a349c6930e7a)) (q (w 0x1a4c09c4b0385e6 0x2c1630588fc8d27 0x29ea583c4d113e5 0x2acc2bf4a7b8f0a) (w 0x188a559c57314ee 0x2b9431a43398672 0x1a4e07186929613 0xc72585c9330761)))) (q (q (q (w 0x1c3421c4b0d8652 0x18a428d86348e1b 0x3a44dc8a7e961f 0x18643b887850e26) (w 0x26e64ad84a08e27 0x133425e4b118606 0x2c5617383c29627 0x127a4e2c3251389)) (q (w 0x1904449498b9316 0x1e0c31c4b178bb6 0x18c2174b198a26 0x19aa58dc4e90b52) (w 0x1804182466b8eda 0x1dcc3ba8760963b 0x18c1324b1f8bf2 0x2c8e58b85f09643))) (q (q (w 0x170458c87850ebe 0x2c960e185669633 0x18344438b191115 0x1dd43b08b229633) (w 0x2c6444786190ee6 0x153c0434b198b82 0x1dfc1fd8679095e 0x42d1864f084a)) (q (w 0xb242b98577111a 0x282440b85f30afe 0x3ac1ed87dd09d2 0x2bac24f80e301ae) (w 0x1c743af87150e8a 0x1e1c3c787850eea 0x21f43d387810f06 0x144c24685c11106))))) (q (q (q (q (w 0x11d42e08b170c72 0x144c23c888108fa 0x18e2212c60d110e 0x1e1c2e086798a26) (w 0x1c5630c87730eea 0x2379c76d0de5 0x29e2325c77d0c96 0x1dd43c287870e86)) (q (w 0x1c7630c87730ee2 0x170458c8425111e 0x7c40d144259116 0x152c257474380e6) (w 0x9d410947458926 0x85413a82908ee7 0x1e0e1f08ab68eeb 0x191258bc1010979))) (q (q (w 0x244c5194b198732 0x252593ca7f1647 0x8ec1904b298f4a 0x2c8e5918a709657) (w 0x2cb611c85e30b35 0x18e2597c48d0965 0x17fc24f4b319226 0x270c31c4b338c6a)) (q (w 0x17c05e47198e32 0x2cd6535876e9387 0x283e2438a0f0c89 0x56259bc0cd0605) (w 0x121c2b74b39823a 0xe7c1d080949677 0x2cfe18b825c967b 0xf124d9c2ed1365)))) (q (q (q (w 0x257c3ee4b4192aa 0x2bcc32f83009687 0x283e507856e95e7 0x2d161c6838b0129) (w 0x3fa5a3c1010641 0x4645054b49805a 0x1282505c31d0636 0x45c25e4b4b891a)) (q (w 0x180c24d8580969b 0x185c1798a6e8937 0x9225a8c849169f 0x18625a9c3050d66) (w 0xf2a4c5c48d1316 0x132c5074b558662 0x2d5e1b883c6941f 0x6621fcc3d707f1))) (q (q (w 0x13fc1a74b5980e6 0x2d761798a8096b7 0x19f25afc0e313f9 0x2d3c418467d8eae) (w 0xb9c19e83c48eaf 0xe2446a89c896c3 0x1ebc3db844096c7 0x1e9450788708f5f)) (q (w 0x19dc3be86a08f6f 0x176c32446a1810e 0x127a5b2c5f9141f 0x3a4593449b8936) (w 0x2da61c4864696cf 0x28c25b5c0e913f9 0x26443624a3186ba 0x140c59146c581c6)))))) (q (q (q (q (q (w 0x2db60718a7e9323 0x56a489c9130c61 0x21b45944b6f80c6 0x1f4446a8b449653) (w 0x10c18c4b71871e 0x118414943198082 0x1b3456f446188be 0x1dec3b886ef0f0a)) (q (w 0x48e091831c95bf 0x2b8a5b9c2730699 0x1da25bac6ef0d9a 0x1b3449047698f1e) (w 0x5d41a746cd8dde 0x2de6174809496ef 0x29fa5b3c52116cd 0x18142bf4b7b85ea))) (q (q (w 0x270605b89c096fb 0x1b5a5bfc513164d 0x1bbc36e46d78f1e 0x1ddc49285848dbb) (w 0x2e0e0a580bc9703 0x25c2c05704b9 0x2944344464f8c9e 0x19f40434a518002)) (q (w 0x123408584b08cfb 0x2e261c783c8970f 0x25a25c5c5730b19 0x64c53349698082) (w 0x10261ec84088327 0x102a203c3d9080d 0x11cc2f4440b87b2 0x179623985e48bd3)))) (q (q (q (w 0xfd21fbc3d707ed 0xf5c1f943f587ae 0x179e23985e687e7 0x492121c0430485) (w 0x10409441258082 0x49e02081268253 0x1222245c46f0915 0x11cc381446f88de)) (q (w 0x1c0e1cc86488913 0xffa23fc46708fd 0xf420043ff807a 0x100e01e84028803) (w 0x14a028c03700a1 0xf3c1f54053806e 0x154e235855287d7 0x17822aac46b0aa9))) (q (q (w 0xe408845e188da 0x8be01d822e8223 0x277a118c03b0461 0xc944dd49df866a) (w 0x293e1ec8a4e9377 0x2562231c54708c5 0x27544d24959806e 0x29262398a48934b)) (q (w 0x2b82533c3d515d9 0xcac5054ae18072 0x27564ea89e29417 0x232cc6590001) (w 0x19ec04340018cae 0x19de33b80868caf 0x30a043c67f010d 0x1a0c061467b8d0a))))) (q (q (q (q (w 0x10e638584388187 0x182227ec72709f9 0x1e3c06146098ed6 0x13f63c784fc8187) (w 0x1d4233fc7650dfd 0x1d943b146838eca 0x1bfe39e87008d0b 0x19ea380c73d0e45)) (q (w 0x1e1436c467b8e7a 0x1afe37786be8db3 0x19da35ac6ef0d69 0x1dfc33946778efa) (w 0x193e3bf864e8ce7 0x1bda377c77f0e09 0x1db435346f78eda 0x19b6397866c8d4f))) (q (q (w 0x21a000c72f0001 0x1cbc21c40878e5e 0x19be370866e8873 0x1962355c6e10d55) (w 0xf5c00a46598dc2 0x10ee21d801487af 0x521e6c3cd0029 0x10fc00a43d987b2)) (q (w 0x1b863d58014887f 0x52382c8990029 0x206c00a470b912e 0x1c9e45980148e47) (w 0x52397c7fb0029 0x21fc00a473d9142 0x1d8e42680148ea3 0x523b2c8ab0029)))) (q (q (q (w 0x22bc00a476b8fc2 0x5645280148edb 0x1102008c0110881 0x4c22040098012) (w 0xffe1e883fe8027 0x100a200c3d10801 0x11a41ff440387a2 0x1006234840087ff)) (q (w 0x1022201c4690805 0x11c4203440988e2 0x102e238840a880f 0xf621e6c7ad0799) (w 0xd437043d9808a 0x11063da8704806b 0x1c2a238c471149d 0x1e6c39146e18f66))) (q (q (w 0x1c2e3e887268e0b 0x1cf2391c7970e5d 0x1eec44e47278f7e 0x1cf63d487508e5f) (w 0x1d923a8c7a10ec5 0x1e4c3b547638f92 0x1dae3e6876c8ecb 0x293200ac7c30029)) (q (w 0x21b43db476d8c52 0x1dfe1ae8b5a8efb 0x221413a80110e79 0x1cba3c2c8850012) (w 0x9d4004878f8022 0xbcc1884797918a 0x2540b883508f57 0x5ec06547ad9392)))))))) (q (q (q (q (q (q (q (w 0x15dc3b441138226 0x1ed62ba876882f7 0xd5c17182eb0f59 0x1eee02b80bc8f6f) (w 0xd423e1c3990699 0x19423f0c171072e 0x1b423fdc2f705f2 0x2136181881b921a)) (q (w 0xa5a436c2f30f56 0xc7243fc0310bae 0xc9c1e086c10232 0x25244bc38306ae) (w 0x44c0a88a1700be 0x972089c0f1022a 0xe5404a805f05d2 0x8cc18f831b0232))) (q (q (w 0x196c3984899842a 0x22861ae8680913b 0x229616585b912f9 0x22ae1ae80730521) (w 0x22be0de80c90251 0x22fa177c08b05dd 0x17ea459c8bd0c16 0xb442fd49e385aa)) (q (w 0x293e1108ae0949b 0x1d8a576c10b1111 0x2b525adc0130022 0x8945274b8d92f6) (w 0x1e3e009878e949f 0x2e3e00980110e45 0x22fa5c8c405084d 0xb341d74b9389a2)))) (q (q (q (w 0x2e5e23b897c972b 0xeba5ccc5c51555 0x38c1814b9b85b2 0x44004873c973b) (w 0x12442504b9f8026 0x2e8e266856a9743 0x2e9616780670505 0x93a5d3c0490495)) (q (w 0x76c09c4ba9809e 0x1940d141db8096 0x2eb62da863e9757 0x166a5adc00916b5) (w 0x11d42fd4baf8b46 0x2ece1f08aa49763 0x251c5c38aad0941 0x1b0c3658a6b150a))) (q (q (w 0x1002556c10b091a 0x12c5dac6570dee 0xdfc1be8229009e 0x2b5418984b3026a) (w 0x1b2c3678a6b150a 0x2ede08582fb0d86 0x17ca5dcc5a30c45 0x14443864bbb8bb6)) (q (w 0xf842c04bbd8a0a 0x35c075891a977f 0x2f0e1ed85809783 0x2f1606e85150941) (w 0x1d42346ca6b0d19 0x214c00980090022 0x2f1e492857e90a7 0x1b225e4c9ad0df9))))) (q (q (q (q (w 0x19744a24bcb8d06 0x2eee5dd86428cbb 0x2f3601c80370269 0x2e7a5c7c009171d) (w 0x12e418f4885910a 0x168c2b988748973 0xf141c686c0973f 0x19343384bcf8796)) (q (w 0xa0c140806d04de 0xc143038a9097a3 0x1d2c3a48965128e 0xdc45074bd38b02) (w 0x1e3e004878e941f 0x166a5eac98f0601 0x12825ebc249043a 0x15fa5ecc48f0a0a))) (q (q (w 0x2f762db8bdb8aea 0x23f25efc0c701f9 0x2f8e42e8be192be 0x2e725f2c6a70461) (w 0x82c1a34be785ea 0x2f3e1b28bce97d3 0x2400980110e09 0x2fb62e1870697d7)) (q (w 0x20aa410c82117d5 0x2fbe4168beb8c16 0x2f742c283e70ddd 0xf4c1ea876897e3) (w 0x78e35081e297e7 0x2fd624784f30941 0x2fde1638375075d 0x2fe61e983cf0945)))) (q (q (q (w 0x58c2868bf509f9 0x1ca429344fd891e 0x111c25145278caa 0x14442af47298942) (w 0x1ca43774bfb88ee 0x119c235856497fb 0x3006152824897ff 0xb644a84c038592)) (q (w 0x119c23685f8980b 0x30262a68562980f 0x1284605c7290a4d 0x75c1d84c0d97ea) (w 0x30463fd8706981f 0x304e16882d91069 0x18743bd896517cd 0x305e10e858c982b))) (q (q (w 0x27ba167c2cf049d 0x25945364c19839e 0x307630e877b1837 0xec23c7c8c50f1d) (w 0x443b548c583ba 0x307e46880130012 0x1782610c38f0639 0x170c3774c238eaa)) (q (w 0xc425f8cbdd17e2 0x1d4019437f86fe 0x18b4394870c984b 0x93a613c5ff0c56) (w 0x11440364c298092 0x163a228c28104fe 0x76432b4c2b87fe 0xc3c5278310985b)))))) (q (q (q (q (q (w 0x30be1108248949f 0x253a618c5dd0b15 0x2fe44be494f819a 0x15dc2bf4c33979a) (w 0x29f653e879e986b 0x30de1e983cf093d 0x30e6233846b0abd 0x30ee28e85c70c61)) (q (w 0xeda292c7090a49 0x30f616b870983b2 0x30fe3e788b112f9 0x26b448e83e91549) (w 0x72c154897c9883 0xebc31286270a3a 0x30f43198639076e 0x310e11f859a987b))) (q (q (w 0x25f2622c5b90e0d 0x19423cac7950ff2 0x163a3fcc7070aee 0x4241bf4c478c06) (w 0xbec545437f85f6 0x2d5e1608b569517 0x27b2624c1a70689 0xa7c1244c4b9276)) (q (w 0x31241d84c4d854e 0x6cc2b14c4986ee 0x1dec30e4c4f8352 0x314e24884a298a3) (w 0x30f616c8c3d0be5 0x127a340c2eb0d01 0x129a62ac78713d6 0x24fa62bc78713d6)))) (q (q (q (w 0x315c318493f8a26 0x1c043694c578a26 0x315662a863498b3 0x127a62dc48f0a16) (w 0x15fa62ec57d0c06 0x25244f64c5f8b9e 0x318e24d8a9e98c3 0x1e1c4c189eb07c2)) (q (w 0xc02632c5130c6a 0x319e2e086331292 0x18ca634c9710be1 0x173c635c9250f12) (w 0x1e1c61e4c6d98be 0x243448c86850dca 0x30f62e08a6d0d92 0x18e2637c9710be5))) (q (q (w 0xbfc327497992f2 0x171455942fd85fa 0x154432b42ff85a2 0x12d424a86510e0e) (w 0x16f45ed45518966 0xc741208a5c8b7b 0x29761938b450636 0x36602480d90271)) (q (w 0x2a7a5edc38f11fd 0x1c1a4bac47912ea 0xc145ee87fb1206 0x12f4474490388ee) (w 0x3642b381011206 0x199449287370266 0x1c6c38b89eb12ca 0x74446788ad0f96))))) (q (q (q (q (w 0x2a1458b813281b3 0x181c47483050d96 0x37406c8bc51696 0x23c430f851503a2) (w 0x16a44ba88be81b3 0x74406e80d9105a 0xc2206cc8f10a2a 0x374500490392ca)) (q (w 0x1a745a049758ae6 0x23fa500c38306ae 0xf244aa82bb13b6 0xc6c10e8b530582) (w 0xbd45ed88d10f9a 0x17144218a0110f2 0xc2436489250afe 0xaee2b988d10f9a))) (q (q (w 0x9241d6821d1535 0x1b2448c86610dce 0x22440e782d914da 0x2b2a15dc0dd0576) (w 0x62c0d6806f0ce6 0x6c4619406f8312 0x1714037850d0266 0x15fc1d6804b044e)) (q (w 0x1b9c127824917ba 0x7b44a38661124a 0x1b2c3648919150a 0x22440e782d914da) (w 0x233c3e582bb0652 0xf9c1f4857301ba 0xbcc5a941ad92ea 0x1b3636687528577)))) (q (q (q (w 0xaec49085ed1251 0x217c11486cd0b1a 0x36406e8573035a 0x180c5038304835b) (w 0xf8415dcbd30c0a 0x6b447b85a3117e 0x133426041ad81ba 0x243448e8a448bdb)) (q (w 0x162c2f584128d9b 0x1c4438b89350cfe 0x15cc1fe8af11346 0x133425d48d187c2) (w 0x102446888e912eb 0x16a42d288bf11ee 0x37406c81ad105a 0x131c25d40d98f9a))) (q (q (w 0x9de1088276835b 0x131e56a8c59170d 0x27da13bc2b304ed 0x271c2c249db81be) (w 0x2f9a500c3e1153e 0x1ba2522c3b1131e 0x70c0ad4b178d0a 0x2f4e0e683b09683)) (q (w 0x18a442f4bdb86f6 0x24bc1db4c33908e 0x31660e88132925f 0x31c6258868d0265) (w 0xaea639c7690d85 0x2e7c43442bb81c6 0x1f6a5cfcaab0afe 0x11d4097856909ce))))))) (q (q (q (q (q (q (w 0x1bfc2598413082a 0x15f43a0874914d6 0x12342b983e115e2 0x271c24f4c7587fa) (w 0xf84281857d18ef 0x31d62b9848d18ea 0x179a63cc0e310d9 0x31ee3228641057a)) (q (w 0x248263ec2d11751 0x12d263fc0e3155a 0x257c43d4c818aba 0x321617683ca9907) (w 0x161c2d74c8783ee 0x1d363a6858a9913 0x1282645c2a914c5 0x17142f94c8d923a))) (q (q (w 0xedc4c78302991f 0x17e2648c1d701d2 0x14445e04c9388f2 0x24d42c54c958a0a) (w 0x2e5e23e8b96992f 0x12ba5f6c5b717d9 0x3140944c99891a 0x19c40364c9b82b6)) (q (w 0x159264ec6770ce3 0x15742fc497792ee 0x328623c8564993f 0x21ba641cc8310c5) (w 0x284a651c60d0cf2 0x140c2b886430386 0x176c23a887b0c72 0x1e1c3b085f30bf6)))) (q (q (q (w 0x260c2bf4a138dce 0x138c2b982d91426 0x109c1ed857c9427 0x4040e18158994b) (w 0x32a62a78a62994f 0x442489c5fd1225 0x323439a4cab8182 0x12340718aea991b)) (q (w 0x12342898afa95d7 0x32b6312863295f7 0x32be16588a512fa 0xc222dcc5b91959) (w 0x290c6354cad819a 0x31d443a4cb18b0a 0x31d62d485a510d2 0x109a60bc5db182d))) (q (q (w 0x12ec4384cb38172 0x1e1c651887318ea 0x21a42048ab11306 0x21d431187a50b52) (w 0x1e9630588790b82 0x21cc4c187871945 0x20542d78a13173e 0x182c43c85c10f4a)) (q (w 0x16be43a8c830c46 0x1e962e083e11961 0x188c2d785a310d2 0x1f6a2d7c60b10f2) (w 0xcbc40a8863187a 0x21ac2d7832d0652 0x182c43c87a310ca 0x21d61f082ba8b5f))))) (q (q (q (q (w 0x18d45ce85ff1371 0x2b724dcc0e31466 0x1e343c3896513d6 0x18c24dcc0e31372) (w 0x1e1c509c57d0bfa 0x241c38b89eb124a 0x10342e084970a26 0x169452c490787c2)) (q (w 0x139c43a87da973f 0x21c4246890710e6 0x31d630588790b5e 0x38c48385ff18ad) (w 0x135426687db10e6 0x17042d783e118ea 0x1c62483c60b10f2 0x1f6c4398aeb0a26))) (q (q (w 0x134427484e310e2 0x21e42e0890710d2 0x18e22d7c5af0c16 0x1704529490795ae) (w 0x2bae5be830095af 0x93c357890d135a 0x14e42b54c578b82 0xc0406f87fa98eb)) (q (w 0x18344374c838612 0x146c48345af8b5e 0x17f42be490788f2 0x1a0e34187169947) (w 0x32d62a7854b12f9 0xeda65bc1c302a1 0x1d2a65cc2d703be 0x17042c24cbb96ea)))) (q (q (q (w 0xde40ef897c997b 0x32fe1d783b717b6 0x31961f08a4318c9 0x127a660c2d90491) (w 0x189c31a4cc3923a 0x21e2663c507198b 0x32ba664c60b0b82 0x2f242094ccb8a2e)) (q (w 0x13543114bc98afa 0x1b242fe8bc6999b 0x2f1e1798ae318ce 0x16bc423860b10f2) (w 0x180431945af9992 0x333e1b883ae9993 0x193a668c5db0c8e 0x2b2a669c0d101c2))) (q (q (w 0x138c19c42fd85fa 0x77428985628673 0x894110892c99ab 0x335e4b18920925b) (w 0x188a66cc72b0aa5 0x171c4524cdb8666 0x2e7266ec2dd114b 0x42c17980e312c6)) (q (w 0x337e28989b892c7 0x31d2670c1fb0795 0x7741db4c7589b2 0x18e431388a499c7) (w 0x16fc31948a58c6a 0x141c66545bf8c4a 0xec4452c37b114a 0x28404e85649997)))))) (q (q (q (q (q (w 0x16bc30e887699cb 0x33a6651863299cf 0x2525c6c2f31719 0x2a82675c1f703ce) (w 0x18142c04ced81d2 0x29bc6734cef8602 0x25b430b4a6f8c0a 0x33c6307886e92db)) (q (w 0x1632679c60514e1 0x195a14fc29f0536 0x28cc43c46a78d4e 0x136c25485030a6e) (w 0xf6c43787db19eb 0x160406680e901b6 0x26b449d83010612 0x339c3bd877112ca))) (q (q (w 0x21dc5378ac110e6 0x6d432b4ac18b5e 0xa742b38563014e 0x14245ee870699ef) (w 0x21cc0eb83b119ee 0x1e8c432886b19ea 0x24ec4d6877b123e 0x339c3bc873b0ee2)) (q (w 0xf7c328886f0fb6 0x3a406d80e507b6 0x160417b82f9019a 0x25944d683010612) (w 0x2194673877b0ee2 0x2b044348a6f0f46 0x24343b88ce69583 0x33d61ed8cf499f3)))) (q (q (q (w 0x16042bf844907d5 0x21dc30b8771135a 0x192c37884970b5e 0xc2417b82f901ca) (w 0x29bc3d188650602 0x55a537cac1081a 0x5620dcc15b0372 0x298a560c32b0232)) (q (w 0x33e45374cfb813e 0x33f610e826094df 0x74c67fc2dd076d 0x1c4e28a87129a03) (w 0x3a467cccf90611 0x1dea537ca6f10de 0x3a4481c6171206 0x1df63be887a9a07))) (q (q (w 0x29bc43182010ad5 0x341e488857e9a0b 0xc02682c4e51a09 0x1dc44b2893b1466) (w 0x1df2684cce70ef6 0x14dc43780e9157e 0x34142818d0910f2 0x218c10085af10ee)) (q (w 0x146c684477d94de 0x192c37883ea94df 0x25940748adc8de3 0x34163b8891d0ef6) (w 0x39417b84490de1 0xc042bf858101a6 0x26b46828cf30612 0x21943bd877112ca))))) (q (q (q (q (w 0x16bc43b840d0f46 0xf6c65684a88f47 0x21bc26f8cf30b02 0x25944d685030a2a) (w 0x339c3bd87710f46 0x1df443985af10ee 0x1e8e07487828efb 0x25ce12489730c35)) (q (w 0x1df443487a319e1 0x33d2678c5af10ee 0xc041848581019a 0x21cc4b289ad1276) (w 0x29bc679877b0ee2 0x21bc678887919ce 0x21dc3be88690f46 0x36c67c477d8b5e))) (q (q (w 0x267a3bec77d0fb6 0x332418047a38b6a 0x148c622499f8b9e 0x28cc32886330a1e) (w 0x34c072860105ee 0x3312537c3090602 0x36c5934c458a1e 0x13242604b278a36)) (q (w 0x4544c64cc5823a 0x33c608c832099cf 0xbb41728b45012a 0x15d43fc4cf58662) (w 0x33e609f831e8ff3 0x1814682cd070c35 0x3426301857c9a0f 0x341c5384d0b8946)))) (q (q (q (w 0xbe406783049a1b 0x343e5728630819f 0x167a688c0e9157d 0x1a1a2cfc5a7080a) (w 0x20045c741b7836e 0x24744d68aa48d0f 0x20061f085f90ebe 0x1f9a5bcc2af16f1)) (q (w 0x8625c7c0e901b6 0x224210cc005001e 0x1022212c889084a 0x8c0ac45978b2e) (w 0x6f40934d1382aa 0x3d403b819a824f 0x5a43158344837b 0x1a6633e869912fa))) (q (q (w 0xf0a646cc8d0ac5 0xafc6754d158706 0x1e1c6874d178782 0xb5441d4d0f928e) (w 0xb5441e4d19910e 0x11741fc4d1b9112 0x148438c84a09a3b 0x138c66d471981ba)) (q (w 0x14546464d1f8b52 0x3240934c8d83ae 0x49e11d831e8193 0x99a623cc470965) (w 0xba402b8d21842e 0x97c01282649a47 0x17046358ad684bf 0x8dc1cf831a98d7))))))))) (q (q (q (q (q (q (q (q (w 0x104021831e9a4b 0x34a61f880329a4f 0x2cce48e893b1665 0x19123a6c74d0be1) (w 0x179c3214d2b967a 0x17144ee8a529a5b 0x34be2f3864093bb 0x2b6a698c7010e91)) (q (w 0x34ce246852101ba 0x8ec02284b9080d 0x70418d44b9973e 0xf9448d4b9f863e) (w 0x15cc5684d3587be 0xd740ba81a09a6f 0x34ee09084c29a73 0xf0c1e282e519d5))) (q (q (w 0x2c561b28b149a7b 0x18fa69fc5c514a5 0xe5418d4d418a8e 0x1142034d43846e) (w 0x34f46438b44880f 0x8ec2d3899a968b 0x130c20d84bc9337 0x2e1610b8b848837)) (q (w 0x128a643c3830635 0x3ec3b14d3d87c2 0x34ee69d87629a8b 0x28e05280a30bed) (w 0x2f4232819102f9 0xa24142828b069e 0x1c40028031004a 0xa262e08cb082fb)))) (q (q (q (w 0x235400980110e15 0x351e1f285808517 0x22c02f812902b1 0x2c2e58589ca9a93) (w 0x31626a5c4790825 0xdcc4364d4d8216 0x354600d80ec9a9f 0x1bf2520c2f31481)) (q (w 0x3340ab4cc39986 0x10542518101008e 0x29ac37f89470966 0xf842c087410e92) (w 0x10561fe848d0ae6 0x2d061db80471681 0xf842c786830945 0x1a0e2b9848d07fa))) (q (q (w 0x1822359c6b30601 0xc4a304cad50daa 0x213617980e3109a 0xbf6025804905f9) (w 0x1be438683ff1861 0x196624784910cb2 0xa2e46a80090515 0x67403a81750e15)) (q (w 0x21da386c35d0346 0x11420448778b5e 0x102e022840a8813 0x165a238c04508e1) (w 0x23345ad45978086 0x1a061b18680919b 0x2c025adc2e91709 0x189c62d4b0185ea))))) (q (q (q (q (w 0x26fe69389be970b 0x22623d6c3590f59 0x1ffc3ca48998656 0x30c64698c3e8f2b) (w 0x2d12378c3cf0de1 0x26dc4ea4b45864a 0x44e1958112936f 0x24b227ec62d09f9)) (q (w 0x11ac65a492d8076 0x2e5e2338b9693ab 0x34d261fc46b1951 0xdc17e4c5b879e) (w 0x21fe015887e85fb 0x3032654cbff19ed 0xb746574c0d88d6 0x22660068898995f))) (q (q (w 0x21fa089c00b0225 0x2fe460643f187e2 0x303604685e690ff 0x32d6198805f02a1) (w 0x2c4267bc1790a01 0x34d628a80e9091a 0x163a6a9c1790341 0x15cc11489211796)) (q (w 0x355636a874a9797 0x22fa3b9c2150ee5 0x1a840f04d5790ea 0x3566193831c8d43) (w 0x18e2682c5731a09 0xd3a6adc5cd0a2e 0x18a44a54d5d82f2 0x2b726afc5cf1297)))) (q (q (q (w 0x1d414b4add923a 0x358e13686509ac3 0x357a6b2c179033d 0xf846854d678a26) (w 0x35ae1c283509ad3 0xc126b6c3890699 0x5e45114d6f9a0e 0x25841844a2386ba)) (q (w 0x2a6606d8a991ae3 0xc0a6b9c0e50ff5 0x35d6486893b1466 0xebc6bbc98f15c5) (w 0x135427484069af3 0x36c0e789f69af7 0x8f445587ac9afb 0x2ea211ec20f0422))) (q (q (w 0x224440b85c1156a 0x32f255ac7dd1102 0xd7451b49ff93fe 0x36062a180129aff) (w 0x2a021d3c7b7074d 0xe9a540c2f31aaa 0xb6455943a7855e 0x360e2ea80129aab)) (q (w 0x4a6c2c04f18ad 0x1e40094d879446 0x288c1ae87751b13 0x36265118d889b17) (w 0x68a6c6c2f315a9 0x36040cf4d8f9b02 0x363a6c0ca2306ba 0xb644134d91819a)))))) (q (q (q (q (q (w 0x217c55988f69b27 0x26b456b4ab3905a 0x102a6cacb9b0dca 0x10be21784270b46) (w 0x2ace44882d91565 0x2a064248a8115ad 0x22326cbcb17075d 0x301447d4d999502)) (q (w 0x365447c4d9b9122 0x20bc1b888ff1126 0x1b3c5ae885c9b3b 0xb641d786e3180a) (w 0x2232540cd9b1502 0x2a0654088f5180a 0x20ac6cdcb4f1025 0xdc46ce83991502))) (q (q (w 0x27046c58ad30386 0x23da540c00d0c1a 0x140c47e8b311a0a 0xf2c19e80f70e86) (w 0x183c1c18d6d1392 0x36544494ad386ba 0x36563768b9a9b17 0x23f447f8d8b111a)) (q (w 0x2acc4164d9d905e 0x2acc6ca8d989567 0x2acc68288289567 0x20ac6aa885c9567) (w 0xe64559888f11ea 0x2b4a47ac3711b3a 0x23d630788f50d82 0x1192559c5c111f5)))) (q (q (q (w 0x16041ed80130a86 0x185c2b98771135a 0x25405d85c111ee 0x16d414981bf055e) (w 0x36245408d811566 0xd740068a2304ea 0x9d430688f50c1a 0x2a046c081bf001a)) (q (w 0xeba47acd890c1e 0x2de43ba4ad38dda 0x2a046c081bf11ea 0x36241ae800d0c1e) (w 0xa4c2da857e91eb 0x1dd41748a1c9503 0x23d451b4a1d801a 0xdc456948f586ba))) (q (q (w 0x1edc40b834d15a7 0x366a5bcc35d0582 0xd7413a882f0f86 0x1dca6aac60d1056) (w 0x35e44474d9b846a 0xb043db897310ba 0x874107823f0522 0x18341ae800d04ea)) (q (w 0x23d46cd8d891aaa 0x27f26cecd7f06e2 0xd74511885f1b22 0x23ec6bf8d891382) (w 0x3646307800d0c1a 0xd746c887c311fd 0x27fa6c8c2750c1e 0x64c009846507b6))))) (q (q (q (q (w 0x64e6c781bf019a 0x27fe5cd8a7b0dc9 0x25405d81931b21 0x27041578d81037e) (w 0xd740068a23051a 0x36741098d7f1b12 0x140c0d1419384ea 0x35b447e4a7b819a)) (q (w 0x36061b889ff111e 0x7dc5988a7b13f9 0x35b41c189c910c2 0x36464ff88929b1f) (w 0x3040108a4f01d9 0x1b3c4d687ab0b0a 0x27f430b876f0ee2 0x220c43e884905e6))) (q (q (w 0x28a404b89ff0f4e 0x60c6c78d910f86 0x36041b884970412 0x35fc0c982930b6a) (w 0x341ae82750c1a 0x23d46cd8d891aaa 0x36066b688fe8327 0x93c060812d1aa1)) (q (w 0x1dec36786b50f56 0x18644fe89510ede 0x1f0c448885f05b2 0x23fc45687cb1ada) (w 0x35fc1b8819311f6 0x183c47a8d9b1aaa 0x8240c184970c1a 0x23fa0c9c35d04ea)))) (q (q (q (w 0x354614988f59b06 0x288c13a8d890f6e 0xa526aac35d001a 0x288c13a8d8911ea) (w 0xf6c55b48f586ba 0x151c0d18465019a 0x29465288caa9b1f 0xbc405d8d8f0025)) (q (w 0x23fc1a689c1055e 0x23d414682151aaa 0x3451182751b12 0x35440c988e106ba) (w 0xd7451182751b12 0x93c23a894291eb 0x250e14985b50bf6 0x3546124821d0425))) (q (q (w 0x35564488d951059 0xa4c1608ad316a1 0x35b45118d551b06 0xe7450e83710f86) (w 0x9d41ae834d1b12 0x25fc5ae48f591ea 0x38c3f6497f94ee 0x30dc06b864e95a7)) (q (w 0x35561978a8296a3 0x4a5c8c4d11721 0xd7431f8a230a8e 0x1f7443a88809b1f) (w 0x36562f485a09b23 0x36763e18d55080e 0x1d7c48e89ad0935 0x19042ed8c931002))))))) (q (q (q (q (q (q (w 0x4c29e88f108f2 0xbc40458d9d074e 0x23ec160820f055e 0xf8414987b711ea) (w 0x237c45f88750fde 0x8540068a230326 0xd746c48275052a 0x17a21d3c5031b1e)) (q (w 0xe9c51b449b8562 0x119400943a786ba 0x288c0c983f7074e 0x28da1d3cd89000e) (w 0xe9c05d82f1055e 0x85400682930f6e 0xd746c48275052a 0x1fbc63f88f0874f))) (q (q (w 0x248219cc85f0672 0xf6c25183f792b6 0x13a40a9842f019a 0x1f0c42f88af0672) (w 0x2ec24683530936 0xbc447480b70166 0x166c2ce82b1080a 0x1edc10783a70b46)) (q (w 0x340c988df0526 0x8546c788f511f6 0xd746c48275052a 0x217c1b8897e8673) (w 0x23dc47f87c3069a 0x363c416833906a7 0xa5414982150582 0xce61ae82751b12)))) (q (q (q (w 0x217a1d3c371146d 0x84c10e823f1396 0x1b3c4d68a5311ee 0xe9c6a886ad0d5e) (w 0x181418744a384ea 0xb041ae84a29003 0x25fe22f819e8947 0x128c4168a251439)) (q (w 0xce46c185b5051a 0xd7451182751b12 0x198434289428947 0x28a442f89210d92) (w 0x224416c88ff0f86 0x68c066834d105a 0x3451183391b06 0x9d46c484a30eea))) (q (q (w 0x35543f7494386ba 0x168c45f840710ea 0x4a512c59b0b42 0x128c4a18d5188c2) (w 0x250e1ae82751446 0x168c45f89951555 0x20b444882d90b36 0x23a24cac1c306e2)) (q (w 0x1fbc6ab8c7f1722 0x115c0f880b111e2 0x178c0098a291212 0x16d442f89951492) (w 0x347447a88fb11be 0xa4410787750326 0xce46c18d890946 0xd3400680071446))))) (q (q (q (q (w 0x250e1ae82751286 0x250c3e18a491449 0x23d447d819311be 0x36242518291041e) (w 0xce46c1827506ba 0x224416c83531446 0x36242518775105a 0xce46c1827506ba)) (q (w 0xca464343539446 0x360c6c083528947 0xd7451182750672 0x21245e089208673) (w 0x221c3d3888310fa 0xdc43a589ff12ca 0x189c312834d0afe 0x68a1a9c5c10bfa))) (q (q (w 0x1e1c49080cd12ae 0x17043a5898312ca 0x2e4429e842491eb 0x2aac1ed888108ca) (w 0x2cc05d88f5197a 0x27fc17888871092 0xd341b889c1055e 0xd4c2e082150c5e)) (q (w 0x362414987b70886 0x9d40c98339001a 0xabe6c3820906ba 0x221c44083e11569) (w 0x10961d389fe85e3 0x168c2038d5505e2 0x18bc24d8c430b42 0xa4c2e082c1042a)))) (q (q (q (w 0x1edc15782750f86 0x9d46c483390526 0xabe0c9835d001a 0xbc62d18a490b35) (w 0x110e2128d91110d 0xc6c20383951b29 0xbc4221832f1aaa 0x9d41ae87c30946)) (q (w 0x258409944438b6a 0x33ac1c28a3688cb 0x152247ac35d001a 0x2e0c4e4494388c2) (w 0x115c4abc3c70796 0x68c07e82931b0e 0x288c19c862f1286 0x9d41ae8d890f6e))) (q (q (w 0x340c98007001e 0x35440d1494391ea 0x288c3db88f5019a 0x9d46c4835d001a) (w 0x265643a884e92c3 0x338452486210b35 0x1edc4a1823d1ada 0x8f613a835d001a)) (q (w 0x8f443089fd11f9 0x258413a835d1ada 0x3f423081a2847b 0x23d411e88970026) (w 0x288c1ae800f0f6e 0x362413a800d000e 0xbc4308423d8326 0x1f0c19c862f0326)))))) (q (q (q (q (q (w 0xbc61ae8275047e 0x8fc1498443105d 0x366c1ae82750f86 0x16c45248c428887) (w 0x64c6c482f10886 0xd743e18d9b0672 0x126c62142f184ea 0xbc43e18d9b0b62)) (q (w 0x20ba221c35d04ea 0xa343e18d9b055e 0x9d4178823f0426 0x1842221c44306ba) (w 0x84c178828d055e 0x18bc0c98275047e 0x126c5d7428d8672 0x110c1468b791056))) (q (q (w 0x9d43e1823f05e2 0xa366cd835d001a 0x14743d581a912f9 0x18e42dc82cb0c4e) (w 0x1e1c1d783b10c66 0x1b0c48c86cf0dce 0xdc451480970602 0x342e0882f069a)) (q (w 0x1e6440c881f04ea 0x205c40982f31b36 0x64c1ae83391046 0x6a611e8d9b051a) (w 0x193c5ee8c4d1845 0xd4c31942f18be6 0x2bcc4b684470f0e 0x319a221c2890b82)))) (q (q (q (w 0xa2417983e706a6 0xd4e221885d11ba 0xd7414a820f055d 0x29e2157cd8904ea) (w 0x1b2448c89250f0e 0xc2424e88548887 0x2bcc658844315c6 0x6a41a982af0b6a)) (q (w 0x64c19c823d051a 0x6a6104835d04ea 0xc0211ec3e91979 0x2594635828d8c02) (w 0xabe4148ad70e96 0xc041848a7b1465 0x2e6c372890d1276 0x28dc1b889c11b32))) (q (q (w 0xd740068d890672 0x126e1d38d9886a7 0x8a417986b31981 0x16d4212849a8c43) (w 0x362419c83530526 0xaba1a9c35d04ea 0x263c49044258eea 0xce41a982ae8937)) (q (w 0xa540b8897e855f 0x27041578215143a 0x36241a98d7f084a 0xce41ae800d04ea) (w 0x52c07e42959b0e 0x1eb467580bd0346 0x1c0078d17057e 0xa4c22b84610326))))) (q (q (q (q (w 0x1edc148820f1b0e 0x9d41ae8d89001a 0x68c4ab80fc855f 0x179415789c903ee) (w 0x35b4149846108ae 0x362400782950f6e 0xd74006800704ea 0x223207ecd870326)) (q (w 0xe0c15741939b16 0x20bc4ff8192852b 0x70c1da41938b82 0x179414a8192855f) (w 0x1f8450e87c30672 0xd746c4827501fa 0x64e0d8813281fb 0x3f61ae83a701f9))) (q (q (w 0x144c4bc41a98352 0x2e7c6a18094852b 0xce61cc88fe857f 0xd4e1798a3f1a7d) (w 0xe9e239864111a9 0x34fa212c47913f1 0x87464344739326 0x1ace51f8a528bcb)) (q (w 0xa023bac9271245 0x259449147ad859a 0xf845c0861a8fc3 0x223614d824a9053) (w 0x130a44bc2171ac1 0x77c32d48d5823a 0x250e3fd830091eb 0x195a4abc4c50975)))) (q (q (q (w 0x18fa4b0c0510cd6 0xc7a4bfc53f06c2 0xf8462a49c9822a 0x1a9e353823093f3) (w 0x14250ecd730611 0x192c23c847d0cce 0x288e61785fb049e 0x30a512c5c90c65)) (q (w 0x148c31c41038206 0x1d40d04a338b8e 0x171e2e386389493 0x12ba53dc4f519b9) (w 0x42c63c4ab587fa 0x2e060ef8cfe96f3 0x2e0e55889af0be1 0x188a548c3e11521))) (q (q (w 0x237a25cc32d0972 0x15043434b918c1a 0x307a2a2c5450a5e 0x237c40685430a62) (w 0x235a5e0c52f175f 0x33da611c8b910ea 0x168c40e4c2f8a5a 0x2ec1324c438b4a)) (q (w 0x256c5484c55816a 0x9e01383f49963 0xa44230802d0345 0x13fc0c04cc180f2) (w 0xc0227fc1990346 0xe9c48449299252 0x2561d380949213 0xad2518c3a71461)))))))) (q (q (q (q (q (q (q (w 0xe9c4aa42b5874e 0x26fe1d389be92ab 0x28a2505c3a71415 0xe9c59e4a29874e) (w 0x27061d389c0967b 0x1eda009c3a70025 0xe9c44c47b7874e 0x1b061d386c09133)) (q (w 0x42089c3a70225 0xe9c0044011874e 0x2f3e1d38bce8013 0x33aa52ec3a714b9) (w 0xe9c5a24ce1874e 0x33ae1d38d2a968b 0x6da67ac3a719e9 0xe9c4d941b7874e))) (q (q (w 0x3f61d380fc9367 0xafa0d4c3a70351 0x32a41d842bf874e 0x2e046658ce2874f) (w 0x7744bb83b09997 0x33fe009872692ef 0xeb2668ccd10bf1 0xf6c2174d1792f6)) (q (w 0x19046068b3c9a3b 0x2f9433a4d2b8c8a 0x354616a8ce297cb 0x1e3a6aac0c9069d) (w 0x14fc4074d578a66 0x271c5484d6191e6 0x16a44174d6d9562 0x21d446f4d739182)))) (q (q (q (w 0x3606484856a9aff 0x12fa667cccf0635 0x361e0208d83808a 0x1b826c4c32d0c45) (w 0xfbc2544d8b8026 0x151c29988cc9b1f 0x355a6cac80b1b23 0x29526abc8030a8e)) (q (w 0x110c1804a558996 0x2400980149b33 0x4467f4d9d8022 0xd841a74cff8012) (w 0x368630788fa9b3f 0x368e2a185310021 0x2eba6d2c2370129 0xc8a2a2c4970a8a))) (q (q (w 0x15046ce4da78732 0x36a630788f08a83 0x2242493c9270b05 0x176c3814dab8c1e) (w 0x36be2ea88cc9b5b 0x35126d8c3671689 0x11c42cd4d4581e6 0x1d0c518459b8b42)) (q (w 0x106e20d84088b43 0x36226d9c0ef0e79 0x16a42044d898b4a 0x13043118db58b4a) (w 0xb412e44c1823a 0x16c68981571382 0x49e19581269b6f 0x18ca6dcc2d91925))))) (q (q (q (q (w 0x18404a4c6f98de 0x36f602a815a9b77 0x2cf45054dbf81ea 0x283c2fc4dc19a4e) (w 0x25459e8122941f 0x16861ae85a08247 0x23326e1cb1910ed 0x289c3b145358a6a)) (q (w 0x3702513cb5b05d2 0x4740934dc18656 0x3d40778762824f 0x371e0f881511b8b) (w 0x1284567c9eb159d 0x75c07485151b93 0x178400087589b97 0x1dfe3bf8cf68003))) (q (q (w 0x333267bc60d1045 0x7c404a4ccd866e 0xde416583ae9b9b 0x46c02f80949b9f) (w 0x24026e8c15502b6 0x443b24dd392f6 0x375e1b883b09bab 0x252506c11d1419)) (q (w 0xc6a6ecc1fd03d6 0x18ca6edc763047e 0x1ac14147478e8e 0x26bc2fa406b8b96) (w 0x377630788dc8b97 0x2caa6efc11913f5 0x11d42094b2b8656 0x378e0f881529bc3)))) (q (q (q (w 0x378a353c03b0d4d 0x151c4424de581ea 0x37526f3c7f70a66 0x10626eac0090026) (w 0x29946e0441987c2 0x10245574de9871e 0x9401884289bd7 0x37be09084bc9bdb)) (q (w 0x53c6f8c1f1137d 0x9041ca8322829f 0x37ce16689f68483 0x28aa6fac4d511f9) (w 0x3d43974a2b822a 0x3d43934df781de 0x3d43b54df981de 0x319447f4dfb81de))) (q (q (w 0x23044708dfd8c16 0x37fe27084e911e6 0x23f24e7c3e1139d 0x24746314dff9bfe) (w 0x3252631c3e1135a 0x318c5d985750aee 0x1dc0d14c958b02 0x8744b940778a8e)) (q (w 0x26b448e8c9492e7 0x18643b88c9587c2 0x1f3c45888d31182 0x37de07b8df69c03) (w 0x2be2701c0750e5d 0x28741804e0583ae 0xf459787bc943b 0x11a45da4e078072)))))) (q (q (q (q (q (w 0x199c0288246976b 0x298c075864b054a 0xebc18482f705f2 0x192e49182cd0602) (w 0xd045cd8c0314c5 0x300e46987cf0616 0x300c704c92310f5 0x20bc57c81cd03be)) (q (w 0x1dec35a8965123e 0x29fa57ccdff0c32 0x195a601c2f901a6 0x23ca705c1c703a6) (w 0x181c1804af995f2 0x18643bd89651c1b 0x2be657c88929c1f 0x1c2a708c2170e5d))) (q (q (w 0xb046674e1396b6 0x8ec03185a704ca 0x1dcc7094ccf8656 0xafc1b88901108a) (w 0xcac11d8a2b0636 0x13ac70480f70fa2 0x247c4b28ccf024e 0x2be430986190ef6)) (q (w 0x2f744ea47739bfe 0x14646508b810596 0x23ac46081d7076e 0x333c3e788b1101e) (w 0x247c4d6873b024e 0x18643bd87710ef2 0x23cc57c87731bfe 0x14540748b4a824f)))) (q (q (q (w 0x49e09388928a33 0x90a3b9c2cd076d 0x90e191834d0566 0xace27f81bf0331) (w 0xd32515c5330339 0x252108c3230422 0x2d66005817516b2 0x12d26ddc03f1b75)) (q (w 0x90a6ffc039007a 0x151c14542118422 0x89c53142438a66 0x1dcc12481cd03be) (w 0x384e1668923172a 0x1a8270aca311c11 0x7940cc4e17813a 0x2b764868adc9c33))) (q (q (w 0x2bea5eac2f517a9 0x2bee0748d350c02 0x130a70dc5331b39 0x387608e84d30812) (w 0x15cc1f08c770b01 0xc646d2832098ef 0x2cd659a86188633 0x7946e64da5948e)) (q (w 0x17c0f881509b9b 0x2a541cb80949c3f 0xcac07b8e1f142e 0x38860f28094952b) (w 0x16c07a8e1f02a2 0x389610e8d369c47 0x8ba713c73b0ef1 0x3882117c64f0d4a))))) (q (q (q (q (w 0x8dc12e4e299c3e 0x14545678aa89c57 0xcac0a78150959f 0x375e6eb8318829f) (w 0x38b60a880930386 0x5440e181e51bad 0x30926ebc32b1c3e 0x108469f8845042e)) (q (w 0x25411b8262984b 0x34fc4228d23042e 0x18c3e8832b184a 0xb841d24c258232) (w 0xcac10a889904ba 0x240442243a58466 0x1c2c5468371074a 0x46408a832b184a))) (q (q (w 0xe9644980631bae 0x252612cd3f1089 0x9746ebc2e105d2 0x26f43854e2f842a) (w 0x38c609f80f501de 0x1c4c275880f074a 0x387447c832b092e 0x1dec48f812715f2)) (q (w 0x23f430c8771135a 0x2a5470443a591e6 0x294254ac8e10fa2 0x12bc25980e50a9e) (w 0x1814301857b0606 0xdc4190821d0b1e 0x203c0eb8c030762 0xcac185812b152a)))) (q (q (q (w 0x247c49a88b10f9e 0x29ac1fe877b12ca 0x12ca2bdc6190ede 0x2a560808a519c1e) (w 0x238426f88c107fa 0x18643b78a6b11f2 0x137c460857b11fa 0x23ac47c83a511c2)) (q (w 0x23f40938af91c3a 0x32a1d2c89311e6 0x8dc04a816f82de 0x53c02d870b063e) (w 0xcac4de87d11c3e 0x15ee2468dca829f 0x1c8433f83e11a95 0x23840a78101165e))) (q (q (w 0x13a446083fd09c2 0x23842bd880f1c62 0x224c27488c109c2 0x1454407414f8656) (w 0x23ac0a783a48af7 0x2be447988f91c3a 0xb341234127824e 0x1a24111864e829f)) (q (w 0x2546dd8de2848f 0x195a1d2c397072a 0x360c1d2468985ae 0x8461ae8deb0422) (w 0x26fa390c4490de1 0x4740ab81550162 0x317e2b98c5e95f3 0x27ba6a5c1711c31))))))) (q (q (q (q (q (q (w 0x12c26c1c2d703be 0x11d468e4dcb8362 0x18042fe89289a3b 0x26f407a83d89253) (w 0xcac08e8af9155e 0x37ae07c87629bc7 0x378a707c03f02ad 0x378e1958af901de)) (q (w 0x2cac4de8db707b1 0xcac08e8aaf1572 0x3e439e4ab98476 0x263407c83d89657) (w 0x130619584c09b6f 0x2692567c1d7159d 0x8cc7174e19805e 0x19fe33f87769c3b))) (q (q (w 0x38c64a280fd10f5 0x1dec4b280fd1c11 0x3f6389880f0c32 0x1c2c07a82111c11) (w 0x384c422811d01fa 0x234c35a891f11f2 0x1c4c407830b0f9e 0x23cc30c877b12ca)) (q (w 0x104a07ecdef105e 0x163a108c98b0ab2 0x4465338111048e 0x44417c80d714fd) (w 0x153c10883dd07c6 0xff43a284af165e 0x1dbc49a8a6b1162 0x234c30c87790dfe)))) (q (q (q (w 0x10aa088c48d0f9e 0x26b44f083db0b5a 0x230420586190ee2 0x20bc47c88eb0222) (w 0x846095830b11fa 0x21ec10e83a50645 0x52c0a289230496 0x4444608211008e)) (q (w 0x49c09580fd11d6 0x23e4389880f0fa2 0x18643bd89650d6a 0x23f4449882f11e6) (w 0x38c438540fd8616 0x2be46f780cd01ea 0xc6c1ca8dba828b 0x92c43d821d173e))) (q (q (w 0x44402388c11246 0x3f40a288eb0422 0x1c4c40781270256 0x247c47c8e13108a) (w 0x18643bd89650d6a 0x20bc47987cf11a6 0x3f618588fd1126 0x54c1208de51c41)) (q (w 0x2fc437a411181ea 0x291c259854b0802 0x29ac46988b10202 0x161c3b889ad0ede) (w 0xd3a0a2c40d091a 0x1c2c0778175074a 0x6a41ae81450222 0x1f44422892310f6))))) (q (q (q (q (w 0x203c30c877b12ca 0x73432541118e26 0x103408887731b06 0x1f3c185812b1c02) (w 0x259448f88d31162 0x23ac30c877b0d6a 0xc8c0a583a48223 0x21ec10e8145063e)) (q (w 0x1f4409389230496 0x18643bd86b512ca 0x23f44798713101e 0x23ac0888e01008e) (w 0x20bc09380fd14ae 0x3f644988f311fa 0x103c23a84271181 0x70c259856707f6))) (q (q (w 0xf6c0ab815b0202 0x5163e88e148223 0xcac0ad81f1184a 0x1dc44d6877b12ca) (w 0x1dec4b28cad0c32 0x1c4c40788f90c32 0x49c07e88fd11e6 0x38a414c867c8297)) (q (w 0x33465581550d16 0x4042ac847b0942 0x12bc59784170a9e 0x11c03188c107fa) (w 0x378c475848d0296 0x49c185812b11f2 0xcac3e888d30f9e 0x29ac389880f01fa)))) (q (q (q (w 0x1bfc3b8891d0ede 0x23cc47e86190ef2 0x51456688448297 0xcac0ad81c303e2) (w 0x23f430c877b12ca 0x23020a2c1271126 0x5140668aa1199e 0x1dec48f8713101e)) (q (w 0x23f430c8771123a 0x2ae4475889311e6 0x49c07e87d10296 0x18c20c88c0828b) (w 0x1de437f8145008e 0x3f447e88f30c32 0x4746f8815881fb 0x1ccc55d4145865e))) (q (q (w 0x52e1fe8b2f14d6 0x24942c285b7172d 0x159c088849f0e2e 0x70c24688b10f9e) (w 0x291c2a5854f02b6 0x17e2088c1570202 0x11d416c82490b12 0x1a1424f83db085e)) (q (w 0x1cd439c86b5123a 0x123425981110e7e 0x4460ab810111d6 0x1ccc24f8d1d0acd) (w 0x44438f8a6b123a 0x2540a582991182 0x6e408081c303e2 0x12343e8815702b6)))))) (q (q (q (q (q (w 0x2734250411191d6 0x23ac2468111019a 0x144c30588fe8223 0x23e447981450222) (w 0x1552088c32f105e 0xbd469a8b11091e 0x6d432d8a630e62 0xec44b782d7058e)) (q (w 0x2b743728735076e 0x203c28a80e903ae 0x49c1858111028b 0x3f447988d30f9e) (w 0x446470882f1126 0x3f44798dfd1181 0x4440a5cbb911c2 0x49c47080fd065e))) (q (q (w 0x23e420a88c08223 0x28c44224153865e 0x26b44918d3f10f6 0xb6412786af121a) (w 0x11c0a980610fa2 0x224c09380fd11f2 0x295c4758145105e 0x238446987cf0616)) (q (w 0x20bc09388f31126 0xcbc0a541118222 0x49c47080fd0222 0x23e419784148223) (w 0x3f46c484c111d6 0x51647081270222 0x9140a28d730c45 0x238407e8111065e)))) (q (q (q (w 0xbe407640fd824e 0xc246a3811185ee 0x4ac4608cf314e2 0x60c24b88b10f9e) (w 0x1dc44d6877b12ca 0x51607e88fd0c32 0xbdc17c80210e41 0x29c418485810afe)) (q (w 0x26b40a2840d19e6 0x18643bd877112ca 0x23f407e84970f9e 0x52e70288f2828b) (w 0x23f40a58145101d 0x3f4306882f1126 0x40470684b28297 0xdc4712831a82a7))) (q (q (w 0x1dec49a891f0762 0x331430a88eb0ede 0x75c19588c10812 0x26f46db421191f2) (w 0xcac08e8cc515f2 0x1c2a123c0630483 0x34fc1f788451c3a 0x45410280b9084e)) (q (w 0x1f440ab815b0372 0x26b465680630656 0x18643bd877112ca 0x23e410882470816) (w 0x51440788f311fa 0x224c09380fd0296 0x247c54d83b0824f 0x49c11d86190ef6))))) (q (q (q (q (w 0x23f40a2880f03ae 0x52c195889311e6 0x27c207ec0fd0c1a 0x142093c61707c2) (w 0x16020a2c66b07d2 0x5e4515414b87d2 0x8462268584840b 0x23d2123c0f51b65)) (q (w 0x3a449043a5839a 0xf8e297854087bb 0x1c12207c0f51491 0xc4215441781ea) (w 0x126c1d84419934a 0x8a45c5444d81d2 0x13062488b1088f7 0x104a297c0d71741))) (q (q (w 0x2caa2a0c3e11986 0x10945cc458981e2 0x812212c5c505aa 0x35c629420586c2) (w 0x192e07583048b6f 0x129a260c0d70981 0x3ac1f4864b12b6 0xfa4503864a8d17)) (q (w 0x14cc207473381d6 0x11e44f1440f82f2 0x287432b47398b8a 0x85411a82608e7f) (w 0x1d160e3873e84c3 0x1a2247ac6f50801 0x247c4b283b7143a 0x3f45a788608d13)))) (q (q (q (w 0x2cba4f0c8fd139b 0x280c2db48f591ea 0x182c4f049e381ae 0x27c61638c3093c3) (w 0x281e18085cf0cbd 0x28ae1a781790515 0x56a4f8c2d713e1 0x2c6c0318475164a)) (q (w 0x13a44f8882f066e 0xf6c1f0873b1182 0x3345718a430d96 0x189c2e68b11197e) (w 0x16e431a86390bfe 0x144c46988b10f9e 0x1e324f8cbdb05e6 0x27c64f88a4396ea))) (q (q (w 0x27c2524c90d15c5 0x224c07e88611aee 0x238447989cd11fa 0x23f430689e111fe) (w 0x111c10840fd939a 0x111e17c84c08423 0x130628884770acd 0x35924e6c3e7094d)) (q (w 0x169425c49e18a66 0xc0c2858c108973 0x1a3a4f8c90d1aea 0xfa43fd4a579aea) (w 0x2a6e2ea888494cf 0x2ae61ea83cf0b05 0xed255dc0191939 0x2af616e847d157a)))))))))) (q (q (q (q (q (q (w 0x227c44a8b07114d 0x229e6058ae4912b 0x5b2572c2fb10ed 0x18d227dc4fb0922) (w 0x123455a4b078a16 0x2cae2728b3a964b 0x56a59dc2d5191d 0x46c0ac4b9780be)) (q (w 0x2e8668484a48237 0x1e1c4f589831a15 0x2ee62e083e10c66 0x27c208fc11f02dd) (w 0x420b7c93b0b72 0xad24f8c52d0a7a 0x307a605c19d00e6 0x27c40ce4c119aba))) (q (q (w 0x24240cf4c5382ea 0x263e4c78a6c9957 0x72c6164cc39736 0x333e1a58198985b) (w 0x342669c80790021 0x362a68ec5d510a5 0x176269cc0110012 0xb2c3a245d984fa)) (q (w 0x25941d783b105ba 0xbcc5ce4745923e 0x34407087f89acb 0x3461f08d0b0afa) (w 0x35d6490895b1541 0x385a6c1c0750ec5 0x17fc4534d89806e 0x362e0808b2e914f)))) (q (q (q (w 0x24c260dcc1b0f19 0x74c1db4931839e 0x1e6416c824c9b67 0xc0a126c0370076) (w 0x12926dbc0d705f2 0x17c12e4de38c06 0x2f0624b8bc09bcb 0x32d21f1c53707c5)) (q (w 0xc9c506453783fa 0x2ed601e8bb4941b 0x2caa4f0c36113c1 0x347174b2b83fe) (w 0x37be0018e22996b 0x103a4f1c2f913c5 0xd74629440f86ba 0x1c360d4870c98a7))) (q (q (w 0x2d6215fcd27057d 0xf543fc4b5986ba 0x2aee04c8aba8ff3 0x18fa0bec08b02f9) (w 0x2aea6f8c45508ae 0x77c55e4abb806e 0x2d460758b50957b 0x19620bec43d02f9)) (q (w 0x170c5d04659891a 0x14740684ba187ce 0x1022068c5c113f2 0x132c4f94dfd8996) (w 0xf3c1ea858093e7 0x381611d83229c03 0x3836474811d0fdd 0x3752355c6ab0eb5))))) (q (q (q (q (w 0x12ea709c35d1aba 0x139c07e4e159b6a 0x36f607c8dbc9c2f 0x3876571881b16b9) (w 0xf5a710cd771201 0x3e46c74e238062 0x37ae0788dea9b1f 0x68a294c5290a69)) (q (w 0x36c436453581f6 0x15e62bc858a9c53 0x333e0398ccf1155 0x360a655c0791955) (w 0x6a41ae81a318a6 0x38be4b485009b07 0x2b526bec2d51af9 0x35146c14e3185f6))) (q (q (w 0x12346588be69a8b 0x360e17b864e9963 0x1d8a5e1cbc30855 0x18142c14e338466) (w 0x325e64b876e9c6b 0x38de00580030ec9 0xc2271cc0e90611 0x38f64a18e3b81d6)) (q (w 0x2512418c1a91061 0x225a639c2f518e6 0x6826ebc0031bae 0x1fe42c04c0b9816) (w 0x2c1e3138b069c7f 0x171a720c2dd13dd 0x17042be45c78a3a 0x189422486549c87)))) (q (q (q (w 0x18d431c8b33186e 0x112649d8b07123a 0x32ba31ac8951151 0x18e244acb070b8e) (w 0xaa42f945d38ba6 0x1ae43af85f29667 0x1ae615182a90502 0x32622e9c51d0ba5)) (q (w 0x32bc3844b35966a 0x16e42e3870992fa 0x11a464c88c69c8b 0x39262e789149c8f) (w 0x392e3618a6b170d 0x38c6b2810b08c9 0xedc0b786e488cb 0x38c0ec82dd13b6))) (q (q (w 0x31c24edc9b90a3a 0x1c22638c1ab0362 0x23ba312c6270c4a 0x337c42c470999be) (w 0x393e2d48ae69c9b 0x32ba0c9c1ab0325 0x1e1c7224e518f0e 0x394e5838e458dce)) (q (w 0x35b66b685ff1771 0xcb472788b90b82 0x393c25c4e5581c6 0x24645f34e57865a) (w 0x31c2722ca631c8a 0xcfc50d4c71836a 0x172435c4e059c0a 0x142c4ed8e448d73)))))) (q (q (w 0x1a345e64e459372 0x391a346c4ab1c0e 0x1e1c7294e5988d6 0x359472dc9191ca7) (w 0x1f3c430837906f6 0x39764bd88b111a6 0x1a3c2c681931915 0x1c2c00b816f0e9e)) (q (w 0x23e4090821d0ae6 0x2a34561831d0636 0x234c3e78371065a 0x147418580e31162) (w 0x30f441741219372 0x1f3c72e89db0242 0x307447e88b111a6 0x4864bd88eb12f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251609940123707495251472887627780),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(19,112163609419913),(26,89070240825351),(40,9740205143287027277828),(41,9740205152083120300036),(53,1351122222630412317),(55,25942680003083386629978382538154258800297690316804),(59,76472122102460217629507717),(67,14942214005766452543494),(74,95668115996806),(81,1657385143259897873),(97,124824616366432827151122451),(100,117658147291287),(103,20669734931),(104,3969995450129125506469523830563831782079406086),(108,76171514163677233965932569),(118,1703885825068828578298268649308164),(126,139653010686105),(129,1022563257273840240219490779155),(136,207993875757661537067925028868),(137,64382199801014222205427859),(141,65289927187891973579284616),(143,824246153520513171),(144,37782105085779546435174425),(145,77076953929147253422948486),(146,819742003801809042),(147,66527366389833),(148,963870386419851410),(162,119989023867541584145940489),(165,195719647109125),(167,10920765250353597038600),(169,1540400407485538374),(189,1860053721816645667),(190,4219248810406530747288944932692101),(201,1261042532360593428),(212,102815948365981),(214,136903627808966),(219,797232802361991302),(220,7969822189595405746312),(221,88521357598816),(222,66498483964537087903080581),(237,10330613552982870097937),(241,1947304459941199242945950717706246),(246,3514653),(258,9335038892430503157908),(264,23891517517),(268,11275640979),(279,1338772745269375909803418336673796),(280,10847144912193109418018),(286,195721459048453),(288,534855084593306864616589172872),(289,139654957080733),(291,7084279393766033498176),(294,162738995732487),(303,8560118009301034123397),(304,70126220726139199461548168),(315,11544125607),(324,1024068),(325,17047437516),(326,2523259),(330,37782916796572980434305056),(335,1612345298024538159),(343,1441240395807178800),(345,472949921383446610264605212812),(346,6936818033366131671174),(349,5704810521),(351,6899911046515465175184),(359,1333090231464894472),(367,1582186420220897410657437207363590),(375,797232803100295327),(376,4103821727803756671253342746768243703093968900),(382,1582191373794627758048966672064521),(383,56628540186665),(396,57430765657765662059315344),(412,1135012122008674428),(425,6912663597),(447,1396148323769114649),(466,123616244075262640916799494),(467,8032705809551363047484177256808454),(486,89070240825411),(491,887298196832829572),(492,109412279795844),(494,169330495381533),(497,139103053717600),(501,11953868503918762827780),(504,76170185836009530773053573),(505,116561924391109),(506,112163609419908),(507,22884573204),(508,116561924366468),(511,179226167279687),(512,179227241021511),(513,179227241136199),(515,14362935495),(516,15436677319),(517,15436792007),(519,76472638606797828695203973),(522,65288783350116474224812105),(523,50780861876043571369492520),(524,70125667485961969869299848),(525,1049465171444555926),(530,436895897998598189),(535,75263602228335191608819848),(540,14942340130748496445506),(541,923326993851793540),(543,986377388634980484),(544,89070240825423),(545,20737663084),(547,6174711827),(548,15386390569649993064526),(550,3136239260594954567709),(552,742845023372232461245151838212),(560,8154384221869138354346),(561,9334975845334053494932),(562,391859900516663321),(567,114912656949392),(568,128107467563177),(569,8121016365),(573,1612349146650828841),(575,12396644407632368042000),(580,1076457628526428294),(581,123159329734800),(589,21542395924),(593,1121502422638190758),(604,1121523314231533737),(608,1585320400853245984),(611,28412966877252667945926681),(637,10404346509174138716187),(638,124834135071054884078067732),(639,465521675725584822268471689356),(652,1531277205459083293),(658,2150173130585465956269840052797468),(659,2515281263158786803703400460992540),(660,1117016417478811768),(663,186923151433747),(666,66498779238544706290942085),(667,7121204404911619604625),(672,3394583760616230035526),(674,121510330073116),(680,31240779555874797202712214339394358102521114836996),(681,1576312652513886238),(682,1576312102422495262),(700,1612349146919657542),(701,1144000073769394261),(708,7859177755599434850368),(715,128106528039079),(717,1071983719269867686),(719,8781690628810659405990),(720,544750141319921844904694808710),(727,16711630906),(731,186922681532435),(732,25502392427),(734,23891632173),(735,208915598762029),(739,208915598581837),(741,1607845547359207472),(745,1711436583582408749),(748,15906471981),(752,1648378493627318318),(754,869297544769232935),(755,16040902830),(756,17047609518),(758,1121520016703406230),(772,302086991478316143573624832025),(784,56629211357225),(786,4237577169922159561787197415239810013039108102),(794,5534563710149014913091),(805,169330495340549),(806,14352044320389790793794),(807,14499438098204019703812),(808,14647012050793696116740),(809,9924645567924050903044),(810,14794766178158820032578),(811,14610172612439680614406),(812,3991973603156920127684993695284996168216526852),(813,15089787958356128956422),(814,292766414593589268),(815,169882935984220),(816,3481897),(817,11400650838089163898900),(818,3547417),(821,3252489),(822,3318025),(823,3350793),(824,14315015690164528848900),(825,3219725),(827,14351918195407746891782),(828,1711436585126076501),(829,129660319644891343849947155),(830,14794640053176776130566),(831,3088713),(832,8707732492637753811089),(833,3800421139085892304916),(834,3481969),(835,119860458913820),(836,71946047463235388378735678994247819270),(837,50583239540741),(838,391859898503299079),(840,3449113),(841,382833458264875016),(842,25502392442),(843,3219739),(844,234970917046957106232311787439121556788302328103043078),(846,846779546565206189),(847,3547421),(848,1947304454500553425822304321011718),(851,252563344060155608334577418256),(853,3006759),(856,3449129),(857,7248601138),(858,3547433),(860,562984591259197485),(862,3481901),(863,3547437),(864,869292046472691846),(866,66526628192281),(867,57728606179518501311660052),(870,229253879201817),(871,3383607),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(880,900808995714924616),(886,2629753),(887,14499618272979467206722),(888,207996898847158477818741964804),(889,3252549),(891,3252551),(895,3514697),(896,3514711),(897,140203705983159),(898,756693807639068712),(899,14610298737421724516418),(900,9150593935603999088665),(901,139648849559684),(902,76774906955189633609343124),(905,66526963736605),(906,68727597703253),(908,4612172453921891262489),(910,8389599340),(912,269896318663066720822047588356),(913,729668911339962396),(915,963859390498111574),(916,1531270608053706772),(919,954852191243370580),(921,46734747516933),(924,1657377994085769261),(925,3514721),(926,864780198695960640),(927,762594640688454134413907853318),(929,66497856833785376866992273),(930,130869097962632420547338246),(931,68727664902242),(934,4058770141607283523654),(936,819744202422255670),(939,100067101843500),(942,8560118009301034098824),(945,1116981777828708472),(946,729666712316706840),(948,1860053722890649650),(949,1134996176338190460),(950,68726724976660),(953,1441187617906696224),(954,2924603),(958,12482723869),(959,986392784549552285),(961,66526158331924),(962,65893984305373307922112576),(967,119860996178004),(970,386269332112014665571836854288),(971,65894279507321682803384404),(977,139100838273117),(978,8389304393),(981,170428463505430),(982,11068532868722635128873),(983,14631403655),(986,1860053723494629426),(987,58337570675921678262050950),(989,62870636635070970534658181),(993,1148521271623344298),(1008,3547195),(1020,29924234800717893378031620),(1021,1787965339372404740),(1024,1396170314471628838),(1037,2548021),(1040,119860459012136),(1044,66527701934153),(1048,6899902028320287932460),(1062,382836207446597654),(1065,119860459126838),(1075,837758600931737658),(1078,34088551628820),(1082,5704851481),(1083,12483231802),(1087,6896326306411387140988765131210772),(1090,119860459208768),(1094,1333092430890999816),(1098,7707625160090007762328361745235974),(1099,71333560125763489614766213),(1100,6899906537418279641241),(1102,12949965645805820968966),(1104,71333523232275341860118673),(1106,517249968874847473924858459855352206852102),(1107,462804624541409830061243905413651257065492),(1109,56523776100114064710279313),(1111,117659959255191),(1113,109959485259848),(1117,126457259778120),(1122,1441205211435089945),(1126,136354073247864),(1128,463918596079820820),(1130,118210789040281),(1146,118487348354595072906952726),(1152,175926223028269),(1153,991252),(1154,1612345298024587311),(1155,4612172460518357205021),(1156,1013405584475791494),(1157,584365431650461100515561529484),(1158,3416373),(1159,991291),(1160,3088741),(1161,563016481123360860),(1162,68727665008748),(1163,208915598770235),(1164,3449141),(1165,2150158270771006118228631549427716),(1166,3416405),(1167,3547457),(1168,20669980692),(1169,2523195),(1170,3481957),(1171,169881795051588),(1172,1007724),(1173,25942680000359466078481550488527759928556655788036),(1174,1582191373794258791636246970105860),(1175,292760366809874440),(1176,544971293200719897),(1177,2629943),(1178,3383655),(1179,2941285),(1180,3088695),(1181,3416445),(1182,4612172442925231693872),(1183,37783433305407044301864985),(1184,209461327675424),(1185,1788098381285998596),(1186,20670013460),(1187,3514709),(1188,3121461),(1189,563009333223710740),(1190,9187455939787927240776),(1191,1531332185201221714),(1192,544971293200875552),(1193,2531449),(1194,1013416030708703366),(1195,123709488275654),(1196,193140408490553001469529890820),(1197,2793781),(1198,3121467),(1199,17114341559),(1200,1582206226354241226135316910358532),(1201,391859900516605960),(1202,3547445),(1203,120960977461407),(1204,100065961246871),(1205,3088743),(1206,3448953),(1207,12986944728738130567197),(1208,3121521),(1209,91817341485097),(1210,136904298913990),(1211,3579091732649453535257),(1212,4612172457769041264672),(1213,2089023),(1214,2150158270771006118235229424582662),(1215,1139540463197839517),(1216,977391630326628438),(1217,3449189),(1218,954858789118541908),(1219,833258850064728128),(1220,977391630326628436),(1221,544986138285875268),(1222,64382716314343088936083592),(1223,21542641689),(1224,14832083065),(1225,2924665),(1226,900819986736922649),(1227,544982289659494420),(1228,2531629),(1229,1040449724912951465),(1230,14020088513050138288157),(1231,208927879831597),(1232,1711436585125978141),(1233,1531271707766587412),(1234,70125667485961969869062276),(1235,17114341563),(1236,70124486732195721007661188),(1237,12581116354168382291997),(1238,3416421),(1239,3023205),(1240,24764055620),(1241,869292046204256390),(1242,4612235516958776598540),(1243,574471886044213639015920894084),(1244,68725651447833),(1245,8560158545546373832840),(1246,828762948092846230),(1247,828762947555868816),(1248,105015240040582),(1249,62870636635070971071570060),(1250,869295345141883030),(1251,2924885),(1252,828762947891437715),(1253,170428463505446),(1254,1531274456545730580),(1255,46734747705364),(1256,6577225787),(1257,53880633573396),(1258,2150175607069896720337866078683142),(1259,574469467638996418572978274436),(1260,56629412642836),(1262,56628204642324),(1263,9187491964736656031880),(1264,9335038892430503157900),(1265,5704810515),(1266,8121016388),(1267,563017030879166532),(1268,1121523864054464665),(1269,3449173),(1270,208915598639163),(1271,66524815949856),(1272,123709890470035),(1273,1040455223410761878),(1274,11806208973589176516640),(1275,35737349390356),(1276,4612235508165166907465),(1277,1148519072331456662),(1278,8120623124),(1279,563009331411796009),(1280,486439342995742740),(1281,22884532244),(1282,103366643630143),(1283,68725651161133),(1284,136902687924377),(1285,7010586999660439797894),(1286,968380035307593881),(1287,1657464855974109232),(1288,8302025743848334500000),(1289,14021128846213328371780),(1290,208915598639149),(1291,6899911046515867852950),(1292,1148521271623278762),(1293,1148520721666203798),(1294,1788098381286187014),(1295,869298094726308013),(1296,842274297670262934),(1297,4103740028798614549435940980697005221845450756),(1298,208915598884909),(1299,5030493195932348730587519055364216),(1300,1148522920890466438),(1301,9371864828234658439325),(1302,127008023060630),(1303,846779546565075101),(1304,6899906537417474179206),(1305,208915598516253),(1306,6936768500368374071405),(1307,855787295844180131),(1308,58337459977440638203617416),(1309,3121493),(1310,725165861937872960),(1311,2924594),(1312,6577225783),(1313,3121207),(1314,3136239260595223003161),(1315,1540282755446382614),(1316,3416119),(1317,563017030878773268),(1318,1657384041869320233),(1319,51509167028041400470556865141441429508),(1320,1540297598853234710),(1321,23891640423),(1322,127008694264009),(1323,154489773064212),(1324,1044962120432017577),(1325,175932665503806),(1326,8523265057397478129798),(1327,118761685508249),(1328,8389607545),(1329,193137688850243785514731831302),(1330,869299193029795985),(1331,14647097638431291236358),(1332,869298094726373530),(1333,3383639),(1334,20670226457),(1335,114859316620732015485100038),(1336,991282),(1337,37783433354953237272592409),(1338,1333122118241820680),(1339,1333122118241878057),(1340,208931101057132),(1341,20771398447066532342024390612902699014),(1342,170436516528135),(1343,8120582164),(1344,107601334714202364922921058),(1345,968375087236694169),(1346,3514649),(1347,119859250946199),(1348,12483649703),(1349,1396148323769245737),(1350,855785096552456355),(1351,455615133428830169469295992983),(1352,1531270608053674009),(1353,8117414157133615824917),(1354,1540314093809492038),(1355,968378385771602073),(1356,436889298781052953),(1357,9335119974268373672000),(1358,1121500773102174361),(1359,1531274456545697812),(1360,1531271707766628372),(1361,175926222856224),(1362,1603468390025429012),(1363,12544222866020493402132),(1364,1531277205324767261),(1365,195720318197833),(1366,93393098625440303915671572),(1367,972895730301067417),(1368,1603340847884705865),(1369,138555109081197),(1370,12618036868861838114889),(1371,66526158290964),(1372,23891640387),(1373,23576857594766550171230217),(1374,436899745752399889),(1375,544986138285875220),(1376,65288746528717261757423752),(1377,1040435979876753577),(1378,3375225),(1379,2547833),(1380,544988885588221981),(1381,14462598659850004201478),(1382,66524815925280),(1383,436895897998598173),(1384,13208332681419566948390),(1385,1116976278525354005),(1386,11437373172956055093273),(1387,23891779687),(1388,563017030879019056),(1389,37783433354950489835978772),(1390,229254349103124),(1391,207264116547604),(1392,1582191373794443236556237485244420),(1393,2523191),(1394,102262634897459),(1395,1121523865665216696),(1396,11843201542577665228825),(1397,23893278828),(1398,7896071189864206508055),(1399,9187383881097264046233),(1400,3984938120519206117396),(1401,8389492828),(1402,1261054627055607816),(1403,139652809531549),(1404,7969961814929762885780),(1405,563003285574426653),(1406,8389599291),(1407,17047724116),(1408,169328750338073),(1409,170427993604118),(1410,17047724152),(1411,208915598630997),(1412,14021056788618216644628),(1413,292768064330842144),(1414,1121502422839517334),(1415,1711436584387567645),(1416,414377900465602580),(1417,136904298913942),(1418,9334921800491069710505),(1419,3023169),(1420,17114292407),(1421,9187415407943923081369),(1422,20670537748),(1423,207265324466224),(1424,70125113957525223174881433),(1425,8389599324),(1426,12618036868861838139465),(1427,563016480384589849),(1428,837765198806908986),(1429,123708548259985),(1430,1148545463831879849),(1431,1540278907021344790),(1432,68727597793372),(1433,1657384040728494127),(1434,544987237797503046),(1435,20670750770),(1436,65289927187904618030112904),(1437,202317522018349),(1438,1148522920622030982),(1439,472948712347018595385354674312),(1440,792346913925993517147199242249),(1441,1148518520494489624),(1442,7121289989798489202822),(1443,855785096552431639),(1444,954853841182040210),(1445,1531274456680013844),(1446,118761685459091),(1447,991287),(1448,118789505977485336154120198),(1449,225206372399366164),(1450,7121289985950198530201),(1451,869298092913451057),(1452,463042169349179571497212215443),(1453,6789181034780523896965),(1454,1396172513494884393),(1455,66526158184473),(1456,5030515483991691649144080542466200),(1457,869299743993495686),(1458,1657464863356223536),(1459,68727597604893),(1460,140203706032315),(1461,66526158184477),(1462,66526158143513),(1463,65289410679062857581273236),(1464,106115691372688),(1465,855787295844196525),(1466,3547191),(1467,855787295844049043),(1468,391859900986613785),(1469,8120655892),(1470,23891640371),(1471,563016480385048596),(1472,175928370536465),(1473,4058770141606411108425),(1474,68725584339012),(1475,12617996332616766644249),(1476,9408708773487305949344),(1477,196819964190758),(1478,1396256078056316953),(1479,116558433329173),(1480,138555176222804),(1481,9298280528768270303304),(1482,1441187619047579689),(1483,65288783422205408773832849),(1484,195718774595629),(1485,175926223028265),(1486,169330495340569),(1487,101167352037535),(1488,13135613054937746481172),(1489,1121520017039089824),(1490,11068532857727250309137),(1491,1333088032240377861),(1492,1333105625097642009),(1493,8117414157133615890445),(1494,139102986403949),(1495,1135028610454421532),(1496,202324166148144),(1497,1603468390025469972),(1498,3763460089245669244944),(1499,51343196109873635959484802685452058630),(1500,563017029335457812),(1501,1657464863356452912),(1502,123314344747336099095494722),(1503,195719647109193),(1504,995415928467324956),(1505,107602958207840231500087394),(1506,12544222866021097381913),(1507,8389492791),(1508,3984938116670110089284),(1509,463909248217456660),(1510,153933305774087),(1511,76471679362600695548346502),(1512,3345258796717500485362797743522003450299809796),(1513,1441205211435089951),(1514,2629691),(1515,10921544475906220097577),(1516,1531277205727518740),(1517,1441205211435032607),(1518,2916459),(1519,954848343355465860),(1520,136352395354232),(1521,136352394838070),(1522,9924807708507631837218),(1523,169330495414297),(1524,94905178111042243768115226),(1525,139099496185896),(1526,1783485381862867010),(1527,92367299215400),(1528,14500744172886779609154),(1529,227057338966066),(1530,1531276106215890964),(1531,1441187618846269481),(1532,186922681524244),(1533,1585320401457291341),(1534,7971828805501675551770195547144212),(1535,193520556695584),(1536,1333100127539552297),(1537,8120410131),(1538,544971293200818208),(1539,24696709168),(1540,12986944727639021322271),(1541,544750443698950701151732007046),(1542,16040902801),(1543,1441205211435089949),(1544,76169853763091007347597436),(1545,105564659392553),(1546,66526158217241),(1547,1612420069446180962),(1548,544971292261195801),(1549,25569173529),(1550,8120868889),(1551,138553096503420),(1552,1148524020201087126),(1553,963886881912307737),(1554,195730116804711),(1555,1010261835289819438783794733076),(1556,1333091880732401669),(1557,108210888596570013224730662),(1558,119686534126683053747281926),(1559,123709756498077),(1560,76770700660638330011238416),(1561,1135009372893569078),(1562,23891640355),(1563,186923151433795),(1564,193520556802127),(1565,1711436586065502285),(1566,309510702373001228405719638022),(1567,1967628966458137380985054450286598),(1568,229253878808581),(1569,1121524415822626856),(1570,208915598630941),(1571,108211478892374323542409238),(1572,96725650673923516201844767),(1573,229256563753019),(1574,162735170379817),(1575,1585320401322631191),(1576,3539065),(1577,68008977214817165452148883),(1578,8560230603689764896913),(1579,68722698297352),(1580,10330613546385800347668),(1581,262470492037462823641966329862),(1582,13135613063734309331012),(1583,195721459195949),(1584,169882935853115),(1585,229254349103177),(1586,68725986992201),(1587,8389607474),(1588,209464347951184),(1589,8389607527),(1590,68727664820269),(1591,563017031013466160),(1592,3210102798631603216404),(1593,549493036112371732),(1594,1121520016568877213),(1595,463921344858964041),(1596,382840056878145558),(1597,2089190),(1598,1333105624896315417),(1599,436896998315450393),(1600,103366736637258796590440470),(1601,1788098381286154246),(1602,7121289990348245041297),(1603,869297544769233062),(1604,128106527785063),(1606,29319919496391667547873300),(1607,202317521879085),(1608,3579051192005463244829),(1609,1657385142522028080),(1610,126034095746024245295595526),(1611,1697917539571220550),(1612,1540282755446382662),(1613,4381530368342877992108847482986632),(1614,1582216129874555527191914881269764),(1615,13577299087541930426401),(1616,1585320401457192992),(1617,195721325019204),(1618,881478597640200812752664363106),(1619,7969822186295729070103),(1620,980554900165229981190756499462),(1621,4564086916403296427452000604733574),(1622,2523285),(1623,63140865323836744350787136037151031302),(1624,391859901724844057),(1625,65289410742128095838478472),(1626,55616971036922052972101768),(1627,6789090952341407989793),(1628,1441205211434917905),(1629,2924599),(1630,23891779652),(1631,435579043897361967706576557386363226685446),(1632,507612242114560930430376452229),(1633,382841706615480345),(1634,968391031162069145),(1635,208915598680155),(1636,208915598770227),(1637,517282369375199245499814467812648800165894),(1638,1121523864993865881),(1639,31739131955413126791725489957255676049),(1640,13578244930324090331184),(1641,118780098020886115820675078),(1642,106390084249006641368277017),(1643,247711724877283336),(1644,1765463836863447070),(1645,1121523865061171369),(1646,2535571098588731946571302363709446),(1647,68725986992153),(1648,869290396399935622),(1649,1441205211434975257),(1650,1585320401456734217),(1651,64382716314359581811826824),(1652,1711563579860025412),(1653,140200014643334),(1654,1531271707766628381),(1655,23893278788),(1656,7010591510957521100953),(1657,991331),(1658,58337423101966889293914246),(1659,136900472635432),(1660,8006715690937836839061),(1661,1582183947061197104456279076708358),(1662,8560081976655388672039),(1663,119861130395734),(1664,175926222757905),(1665,8120868893),(1666,8121057383),(1667,8121057331),(1668,66498963701488990584733843),(1669,13135613063733839429652),(1670,991340),(1671,129672789981700228234518548),(1672,544986138285875229),(1673,7969822190145161576581),(1674,7121289991998519304368),(1675,1441292072853569568),(1676,954868685662224433),(1677,963875884916981809),(1678,9335119974267702583350),(1679,1121520015763841193),(1680,70124486732196270763475077),(1681,8560118007651766509701),(1682,1148519072331587753),(1683,12349530247),(1684,64382863798220936614838405),(1685,140203169079430),(1686,140203169136814),(1687,17114644654),(1688,2924887),(1689,37783433354947741056475161),(1690,436896998315409437),(1691,1612345297286537254),(1692,119860459274312),(1693,74961333807872046344994936),(1694,1531270608053674004),(1695,23891599405),(1696,1139540461855670429),(1697,842274297670394025),(1698,41210631956251213171186702333485752440),(1699,195719647010821),(1700,4381530368342878032642343640907921),(1701,56826413320329801267052684),(1702,84628386433217747979804692),(1703,292766415063269396),(1704,1441205211434950681),(1705,66499000599488434212601996),(1706,7896062250843532099735),(1707,1139532215987372060),(1708,869299193969320086),(1709,208915598680141),(1710,986392784616775837),(1711,563000534915981332),(1712,1144053408404865052),(1713,982944340645534065972954054660),(1714,169330495381529),(1715,4612122914324446814228),(1716,13135613063733839470612),(1717,7121289991997915218074),(1718,37782916823594578735210516),(1719,169332911734804),(1720,2301972),(1721,1144051210186719272),(1722,391859901724811284),(1723,2629687),(1724,35738289102896),(1725,136903761911961),(1726,35737148039193),(1727,1135023662652006425),(1728,8302025743846253764742),(1729,14499438107549868539908),(1730,562990088817287193),(1731,14497276039),(1732,237708063293524588113074257929),(1733,1540314091527774278),(1734,1396163717401862169),(1735,8117540287063193231493),(1736,1139547059998924920),(1737,1008898681950707761),(1738,1139547059998621724),(1739,202864257908784),(1740,8389492786),(1741,1040434329870999715),(1742,123159933714528),(1743,1139515171880018074),(1744,136353737048184),(1745,121510330343571),(1746,544987237797502998),(1747,1148520721598955670),(1748,123159597514848),(1749,117110874275904),(1750,140200283398255),(1751,9335169524311380041848),(1752,9334921796641772249222),(1753,1441187618107924497),(1754,136904835653801),(1755,20670226451),(1756,13577299087540454170665),(1757,905319193217540233),(1758,65289853400915678338359429),(1759,65288783381671362860032133),(1760,1148518521636069520),(1761,140200014446650),(1762,9150314730021503279224),(1763,5030493192607359946244923663122552),(1764,29319845709415373246562324),(1765,12617996332616565383199),(1766,783714856385847430),(1767,175926222970927),(1768,4381532844222661455497714086346886),(1769,175938973737005),(1770,119860458881048),(1771,71333560112250490971201669),(1772,869290396399902854),(1773,614088081962222872140983599224),(1774,139104864895060),(1775,1148519072331456665),(1776,1477295581642145860),(1777,12544231877068844466196),(1778,55617081717386495296479377),(1779,1139532214645030940),(1780,1148524020133863577),(1781,9150544416351278243960),(1782,8560226109437932511365),(1783,55617007930405251917725829),(1784,139102248345788),(1785,292758717542432788),(1786,1144033616793378936),(1787,729669461565677652),(1788,7895936133009253769302),(1789,9297888682611179692156),(1790,1035951623917723847),(1791,188022797295623),(1792,2916419),(1793,64079451742694310860136532),(1794,5172628537013211994978784170410134),(1795,188030850342919),(1796,20671611066),(1797,119686534126683053747314694),(1798,9297983254902872915992),(1799,7969822186296669536391),(1800,64079451774223907372023892),(1801,61662227405362346151051288),(1802,1121524414817165481),(1803,1144051209113960601),(1804,574469468045000457171451945096),(1805,9335061429123290472544),(1806,56629010030633),(1807,55616823408919120069165201),(1808,35738289102893),(1809,887299847174111366),(1810,1612380482732482633),(1811,3088737),(1812,279253415413096470),(1813,55617340003333672759754888),(1814,435592005614818573862963113779566822359105),(1815,990912326759809175),(1816,11437373172956323569689),(1817,74960153085638142573183096),(1818,195720318058547),(1819,89070643503128),(1820,20670226461),(1821,20670226437),(1822,1788098382561558534),(1823,881440511680166471339580899332),(1824,66524815818769),(1825,195721459155012),(1826,170155308090115823280221971640754020491270),(1827,1540348726613811279),(1828,68727665008685),(1829,11400511223751936237593),(1830,8264961068879241986073),(1831,1121520015763767465),(1832,69787005302761323715306171338552754182),(1833,69787005290381922953512973069107535878),(1834,41376785440859979575929013322203701273),(1835,1121523315909255337),(1836,188030850342991),(1837,51343966848866215216972650107717754886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2182849,get4 s2182849 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2182849 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc2a981d91139 0x142c5358a85170e 0x42c58886c30d96 0x1f3c1bc82f31aca) (w 0x12346388cdf11a6 0x1ae20b7c97b01c6 0x12142b646b9853a 0x28c41ae8d5d0516)) (q (w 0x203c48486b9108a 0x391428185210532 0x31c40b788611372 0x234c3e78121091a) (w 0x23cc07188b10fa2 0x25ec1b8887b19be 0xddc72d8be68243 0x234c458812106ea))) (q (q (w 0x1862090c97b0f9e 0x14540c4416f9c4e 0x203429e88f0890b 0x227624784a08d73) (w 0x179a4edc1d91c81 0xdcc42f4b87856e 0x390623e85669917 0x2bd2702ce051a59)) (q (w 0xa74332819319f6 0x2e3257ac77b05ea 0x22fa5c6c6c30d9e 0xcb472788f711a2) (w 0x2bd41db48f79cae 0x38c30c8a7f0dda 0x369c11b8e0495eb 0x33ee0958a1b067e)))) (q (q (q (w 0x2bd4234846b1669 0x381623280e30d1a 0x39163058b5f11f9 0x25ec09088ff10c2) (w 0x39765bd887a9cb7 0x2bd272fc1cf15e9 0x25fc72e4e6183ba 0x38c090897b11fe)) (q (w 0x397e72f880e92ff 0xc2c46987cf12fe 0x25ec479897b11fa 0x234c3e78e6092ff) (w 0x1f3c57a4e6192f6 0x28aa57ac97b11a6 0x230443d84cb1422 0x70c53f878305ea))) (q (q (w 0x23cc071837115ea 0x18ec72f897b1cc2 0x1f3c730897f0c7a 0x182c47e830b11a6) (w 0x396c4bd812111fe 0x3812508c97b11d6 0xbd45884a2b839e 0x48472288fe95eb)) (q (w 0x175413b4b1192f6 0xd34064828b0646 0x203c72e8d5d069e 0x284425583710256) (w 0x23f4588886101c6 0x25ec47f863d0c16 0x23f45088a2b0242 0x25ec09088ff0c16))))) (q (q (q (q (w 0x2c444308e6112fe 0x25ec47f860b11fa 0x4242aa40c98242 0x1cec188872d19aa) (w 0x1b9437586cf0892 0xec430086270dc6 0x3240ee8513127e 0xebc0e588948243)) (q (w 0x180457444498762 0x3240ee893f0762 0x1cac6698bfc8c7b 0x6bc2d9820d0aa6) (w 0x250431941af89f2 0x84e13c82128aa7 0xd0c1a28e07035d 0xf5436c891d0e02))) (q (q (w 0x182436886d308d6 0x42c17d8311098e 0x6be314848d0956 0x25da13cc3990635) (w 0x324090846708d6 0x131e3a585848243 0x21722d9cb7910b5 0x18f4090460996f2)) (q (w 0x18f66e78e528243 0x18f2369cc1b195d 0x359408489190dce 0x23243e0870198f2) (w 0x32472681211146 0x232c60d88948243 0xebc071868d0396 0x216e45480c90762)))) (q (q (q (w 0x142c28e81cb0da5 0x263c4dc83b1075e 0x32446588a90f8e 0x22563148c728da7) (w 0x21da49fc3991a59 0x3241d88a450dda 0x182630488e68ddb 0x250617982f5108d)) (q (w 0x353a4bbc2bd0745 0x14444e6497f8202 0x238e5bc88e2939b 0x229e315862d114d) (w 0x1bb643981dd0dd9 0x1dc4462861911dd 0x2f9c48c890d0dce 0x23ba376c0c90dda))) (q (q (w 0x12f2508c85913fa 0x106c2614a2b9bfa 0x130e51584c28837 0x992488c9111561) (w 0x2392515c9c10162 0x238c42c45b38b66 0x29162e0897891c7 0x1a524b5c96b0c35)) (q (w 0x1e1c2244ae98c02 0x3243a58983123e 0x1a5451d80d08893 0x2e142be85fd0c06) (w 0x328c5dc40d187c2 0x213c22485c107c2 0x21b4425879f10a2 0x164c311831501c6)))))) (q (q (q (q (q (w 0xaf404a8c0d14aa 0x70402286410202 0x19144ba84cd1626 0x23b218ac0c90da6) (w 0x266c25c46d395ae 0x27fc22488270da6 0x337c45188c90f82 0xc5438485c10242)) (q (w 0x184c30841218192 0x48624b862f0242 0xc5642e860b10bd 0x130c4f98bb31179) (w 0x4044a389251626 0x359463c86cb0d92 0x34aa308c0e3062a 0x22fa261c4c30082))) (q (q (w 0x249455248ed9afe 0x2f9c36586c9128e 0xe6445e887707c2 0x295447686450c16) (w 0x32424b86110986 0x23c2261c12101c6 0x23144774611918a 0xc52308c6110c16)) (q (w 0x24346b28be71b86 0x32426186110dca 0x216a090cc1d0242 0x130e09088e7131e) (w 0x1ef4463889f0e01 0x16ca380c0c910ae 0x1a34428844915ae 0x1c045bc884b01c6)))) (q (q (q (w 0x2ee22d9c0c90242 0x216e2e08af10bfa 0x16a46c08b2d0b65 0x140c42d884f09c6) (w 0x26e43d088130fe6 0x1c042468b790e32 0x48406485c113fe 0x23922d9c4c301c6)) (q (w 0x30f44128e551cae 0x1c063de88c7113e 0x16bc65888bb1129 0xcb472786450732) (w 0x30f238cc48d01c6 0x2e7245dc81d116a 0x2316361878115d2 0x138c3e28d811011))) (q (q (w 0x22ec2b985030a42 0x32c444a8af517e6 0xe642d7862905ea 0x1c644628645073e) (w 0x484380868d091a 0x38c42d471981c6 0x1bdc2008b2e8f8b 0x14743fc8707020e)) (q (w 0x2fcc39985750a16 0x18a417a889515ea 0x1f1432283990b5e 0x161c4628a6b1cb2) (w 0x1c04246868d0e32 0x38c09084c30b66 0x16ce66f86d28987 0x2b0c1cc876d0b5d))))) (q (q (q (q (w 0x30f4413832d0b66 0x23243e084490b82 0x130c47187091146 0x38c09080c919be) (w 0x2de430588e88987 0x14a2d9c3150c12 0x73c09c83ad05b2 0x32461388a70cde)) (q (w 0x1b4e43f8a468c13 0x13d448d810702c2 0x1da41a285770aea 0x251c37387290c12) (w 0x1ccc36b8a6b150a 0x2bd436186cb1232 0x25c5f382f51962 0x19141cc8b3d10ee))) (q (q (w 0x3242d980e30aae 0x22a446587c90f8e 0x484473848d0986 0x4cc0808cfa8aeb) (w 0x1b9c0ee83990d22 0x15d430888ef0dda 0x130c2d980e30752 0x1b4a2bac0c90242)) (q (w 0x2f741d68131039e 0x198449286e7049e 0x1b2448c8a6b128e 0xb6418486c30d96) (w 0x38c2ab88f7105a 0x23a424680c90b66 0x130c09085750c16 0x1b9448683088243)))) (q (q (q (w 0x38c26181210c22 0x179a090cc1d0192 0x337c47f41318b0e 0x1f3c31e44c38c16) (w 0x42409088b111a6 0x246437380c918f2 0x32466145759aca 0x3462e080d08193)) (q (w 0x3444608d7315cd 0x1124430882f065a 0x23fc47985750192 0x1f3c47e860b0986) (w 0x307409088b111a6 0x15c10b80328193 0x441cd8caa80af 0x3460ba89f116ee))) (q (q (w 0x2ae0d080ab0339 0x25448482e9199d 0x186c49c8ad48243 0x141424e8e3e8343) (w 0x151c70d44498a22 0x8dc1cf83228987 0x239c26284bc8aeb 0x16ce46e81010216)) (q (w 0xec4304c9330f55 0x18f66bb83b68c23 0x2174420869185aa 0xea468c863c8da7) (w 0x25ec308463d8192 0x183431e46118216 0x1bb630688548c7b 0x18f636980c90c7a))))))) (q (q (q (q (q (q (w 0x250c1d782c31859 0x182448046d38dc6 0x3242d9897b0c13 0x16ce42e88ef1082) (w 0x1b3c06f890d0da5 0x42c6c6886d0da2 0x2e8c2818a068da7 0x226c17986d311ae)) (q (w 0x70c06488c30f72 0xa0a369c97b0c1a 0x18e43198625089e 0x1af437387870b92) (w 0xeac57186c91232 0x232445181cb06f2 0x4b424d43ab8f82 0x1b4c1d586091202))) (q (q (w 0x20ec63a883e8757 0x1bb406481c30756 0xeae0648b910192 0x16ca24dc60d1075) (w 0x22921d5c63d0756 0x338a2d9c2d31486 0x35dc1d846099aee 0x23ec30485b30c4b)) (q (w 0x232c454884110ba 0x16ce1d581dd0f8e 0x1892304c6291449 0xeac312c97b03ba) (w 0x18f606486ec8757 0x1b94539890d0519 0xa362e78d5105aa 0xeae2d983ab0c79)))) (q (q (q (w 0xeac2d9c0c91bb9 0x1e321d5c3ab0c16 0x18a42e486330fc2 0x2c64369c8770c7b) (w 0x183c1d5884111f6 0x31aa376c0c911ba 0x1c0672b88db1252 0x324380828d11b1)) (q (w 0x32446f83ab0dda 0xeae58b8738851b 0x1714376860d0519 0xa340648cf6851b) (w 0x126c376428d8dda 0x34fa146c28d0192 0x182c146449b8eea 0x182c416428d8dda))) (q (q (w 0x27b44a489448ddb 0x202c6be88408e03 0x35f441d4709851a 0x183414680c91006) (w 0x36c490428d8e12 0x21745598bc68e13 0x6a46a2471991f6 0x16cc38c47c58a72)) (q (w 0x1c665ea83b08b67 0x246428b85071ca1 0x20264a287010cba 0x22541a3820d04e1) (w 0x1adc66e849309ea 0x1e1c04385b90c66 0x1b0c48c82dd0dae 0x18a44a287010cba))))) (q (q (q (q (w 0x21e1ba837705ea 0x16cc4bd87191b85 0xebc53d8632841b 0x1b5c3738787068a) (w 0x251438086c31232 0x248a27ac2f50c52 0x33aa32ec6db1232 0xd140ae819b00e6)) (q (w 0xbd427a80cd0cba 0x14e43e288770c52 0x72c0ee880b11de 0x25ec10681c3039e) (w 0x1f243e3828d11f6 0x32446e88a91196 0x32446e860f0b66 0x21b40808b12841b))) (q (q (w 0x13d642a88d912f6 0x230c27a81dd1995 0x1e1c373889b0f72 0x32442a89211232) (w 0x2e3449044f5841a 0x237c42a84f511ae 0x393c20444f58192 0x16ce1968e5712ea)) (q (w 0x21dc38c83771011 0x226c3dc88c31632 0x208c2d988d903ba 0x1c622d9c0c9041a) (w 0x2c6443b8087810e 0x226c3dc88c304fa 0x3242d988d7051a 0x286c1ae8d548cbb)))) (q (q (q (w 0x5a45f447018732 0xa9c56586970c9e 0x249469b858b1a8e 0x125424986d7126a) (w 0x251444a86c30d92 0x1c0443b862905ea 0x73c0e581d91006 0x22dc1fe85730cba)) (q (w 0x236472b8e4f11b6 0x226c3dc88c30256 0x834411832d051a 0x5a606485b311ae) (w 0x200c099851b14ad 0x21dc50d87010202 0x235c0b481dd010e 0x4ac27a832d0b66))) (q (q (w 0x230c106828d04fa 0x237c411889b0f72 0x34470840878192 0x30bc1cd839d0242) (w 0x6a44ba8645008a 0x11743cb40d186ba 0xba445080571156 0x34431288d882d3)) (q (w 0x4ac0668b8f1006 0x85c0b440d18192 0x34442a416980ea 0x140c62540d18192) (w 0x23641888ba30da2 0x1c640e181dd025a 0xbcc068887706e6 0x237c411820d051a)))))) (q (q (q (q (q (w 0x3460648855010e 0x4b6064861111ad 0x1cbc00182170241 0x1914629839b073a) (w 0x4b40e181dd11b2 0x48606481a906ba 0x3634096ca490da1 0x48443b83730397)) (q (w 0x34446b8b8f1006 0x208c146812b10aa 0x34604380cd0192 0x48c5bb81690e5d) (w 0x6a41ae8d271aba 0x4861cc8d430e02 0x48e17a862918cd 0xcb4401812110ee))) (q (q (w 0xa341068823171e 0x34406480cd0256 0x183406488df010e 0xfc40194087841a) (w 0x354a068c35d00ea 0x2b0c49f41218a62 0x21a0b4c3991a86 0x12ca0ecc20d0c16)) (q (w 0xad2106c3d107a6 0x376407e428d8156 0x6cc3d543d383fe 0x124e0208e0e87e3) (w 0x318a24ac5cf14f1 0x35c07589ad0892 0xf8430d8ab70ee2 0x13d609485368967)))) (q (q (q (w 0x1cf22c5c2331969 0x9222d9c0fb01e6 0x43c5da461185a2 0x2a82257c4b1095e) (w 0x110c58e4625938e 0x1c72221c5c118d6 0x7643f6465d8b82 0x1c660eb83b68e03)) (q (w 0xd7467082731ad5 0xec40e38cae8e3b 0x15e23e2cc45075e 0x145c38345798bba) (w 0xb7416586a08a2f 0xd345c386428d43 0x20262c38c7a9007 0x216e48e893b1611))) (q (q (w 0x25f2387c6f30e1d 0x160216dc2db0592 0x15cc5e58a750822 0x248436489250cc2) (w 0x21fe491886290db 0x17d2450c0db1a99 0x47450d48a58bb6 0x18143a348a7865e)) (q (w 0x16123a3cd991252 0x112e2e882830896 0x15aa2e8ca9b1069 0x135c3e489550a52) (w 0x20aa294c60d0722 0x23ec4478ab313fe 0x22ae29483710c1a 0x1d1462486a10761))))) (q (q (q (q (w 0x1e043c686d7123e 0xbcc314893d0d2a 0x21dc5958a288d2b 0x2acc04387010d2a) (w 0x22a43e388cb10ba 0x183447d888f0f92 0x91429483710aae 0x21e322860f1156)) (q (w 0x36ca294c39b0c89 0x3114519897d195e 0x5e460546958b72 0x34dc49b8a528e03) (w 0xf0c0fe8b628f03 0x4546ac48ab8796 0x146c50a48bb871e 0x45e08b84be918b))) (q (q (w 0xb4418389990505 0xfde07183f69193 0x1c1a083c10711e9 0x16fe2df85d3160e) (w 0x90603184c90481 0x174e03185a704c5 0x1d1c2e7835d1069 0x1d40ba873c91b7)) (q (w 0x238e0d481a3033a 0x91e0d482471322 0x3f2472c5b50b09 0x91c0fa8dcd0a52) (w 0x267c41a88db0f52 0x259443f87711276 0x3f644886170ef6 0x222c2628aed0461)))) (q (q (q (w 0x12a412581370536 0x1a940278ba90a0e 0x193c37887f907b6 0x30d42bf8d050b0a) (w 0x220c43e82110b82 0x26b435a86650f4e 0x5c60e8887019e 0x185c3b8877b12ca)) (q (w 0x91e489857e826f 0x15fc2fe81370c61 0x1dc449d89ad0b82 0xa3209bc1c30c2e) (w 0x1ea409b873d02ea 0x267c41a81a911b6 0x1dc449d877b12ca 0x270451a41378c2e))) (q (q (w 0x14c43c28351048e 0x140c0ca81910a86 0x236c4d687a9026e 0x6a460e88870b66) (w 0x1dec4b2899f106a 0x4de30b87711276 0x238c28185c1048d 0x307444385b3026e)) (q (w 0x236c0d480fd0fba 0x24ec4cf887f106a 0x1dec3b88965135a 0x390a07ec8910c2e) (w 0x27c4f741378c06 0x36c0e7873f0272 0x24ec4d68494832b 0x6ac1528d88848f)))))))) (q (q (q (q (q (q (q (w 0x247c1d78249049e 0x18c0dc428d8d6a 0x67a283c4e9066e 0x14d2298c35d0e3a) (w 0x2574319453580ea 0x387c6e045b3868a 0x3702318c32b022a 0x18ce19582331bca)) (q (w 0x26ca378cc7b11f1 0x1e161e583c5071a 0x4ca312c6251731 0x2f20e2c109038a) (w 0xb446144025804a 0x238e2e48a4c91b7 0x1c74139818f0525 0xcc4455418f99c2))) (q (q (w 0x23b60b88d9e8527 0x338a47acb63012a 0xbac5b148f785b2 0x1c7247cc3cb078a) (w 0x134c59c418d831a 0x244e15485f89213 0x24ce031833104cd 0x271249bc2d90e31)) (q (w 0x25f20a1cdd90286 0xe0c1a6493997ba 0xc042e28b7c927f 0x24244e28dd89293) (w 0x652484c063023a 0x1dec63889650cca 0x1864498829d0c0e 0x65606d8c1914fe)))) (q (q (q (w 0xeda4aac9ad1291 0x185c3bd891f051a 0x1aae35585e092bb 0x22ac1e282ed16c5) (w 0x1f424bac33106b6 0x10c0208b291b4e 0x1e84048808f0112 0x26661c787d0931f)) (q (w 0xc7a4cdc90f131d 0x1044cd87c9065e 0x26124cdc7a10086 0x38dc06489b98c1a) (w 0x224048808f1336 0x243c3e4499b801a 0xc8a4c7c99b131e 0x1e8402180411332))) (q (q (w 0x1c2a191c98f0f52 0x182c3e447a192be 0x26665a78322931f 0x11ba4cdc48b084d) (w 0x142c44e445988b2 0x271e5b083c6913b 0x1ebe295853b0f5d 0x1f2402280410bd9)) (q (w 0x290419145ed9332 0x22443a89b893db 0x26643e48091011e 0x266430687c893e3) (w 0x1f242688d8693e7 0x31fc00a49ff9332 0x34001800b140f 0x27c43d989ff0f7e))))) (q (q (q (q (w 0xf6c15d4a158646 0x28542718481085e 0x26643e4803f13fe 0x2244dc89f10f66) (w 0x26643e48091011e 0x144c31489f89373 0x182c3e649f1891a 0x19141c4886713e2)) (q (w 0x2c00a860d0e5e 0x277c3df800d0006 0x26643e48041007e 0x124c0f980fe93e3) (w 0xc020800b02b2 0x1f2419a860d007e 0x27c43d949f99332 0x1e4c4fc84e909aa))) (q (q (w 0x26643e487d11372 0xc404870a9373 0x1c2a4f8c00d0016 0x34001800b0c82) (w 0x26644c749f98bce 0x2c3d2872e931f 0x18343d9800d0006 0x26643e4898f0f9a)) (q (w 0x77436386488f4b 0x542f3810b019a 0x12042d187bf0952 0x109c21584bf08aa) (w 0x3244c283ed09ba 0x224022803f0082 0x1c2c1918091011e 0x1f2400680030016)))) (q (q (q (w 0x168c4fc43ed9332 0x224022803f136e 0xfb43c984e90122 0x2c001873d05b2) (w 0x12fe4cc87c9001a 0xf6c378857313d9 0x21c4d2842f0b46 0x13a425f85ed0902)) (q (w 0x1c2c3d283ed0f26 0x2c4dc873d05b2 0x11401f800d0006 0x26643e483230616) (w 0x124c0fa80fe87db 0x3243c9833702b2 0x26643e4803f0082 0x3400580030e5e))) (q (q (w 0x1bc407188d08927 0x336c71b87b30b4a 0x124c3d489df1a3e 0x26643e4803f0082) (w 0x3400580030e5e 0x10c2d2859c8927 0x34bc4cc87c9008a 0xfb43cd80910fa2)) (q (w 0x1efc4f984928087 0x161c20443ed9b0e 0x124e2c385aa8813 0x102a25fc5870b59) (w 0x1664378440b8b0e 0x16662ce86f089bb 0x1bc22cec5a30de1 0x169437845a38b4e)))))) (q (q (q (q (q (w 0x164e2c986f08b4b 0x1bc211dc23b0de1 0x165437845a78bc6 0x101620286f08b2b) (w 0x1bc211fc23f0de1 0x8e43784235846a 0x16ae52c86f08473 0x1bc22d6cbd70de1)) (q (w 0x167c37845e394ba 0x179e6cd86f08b3f 0x1bc2324ca2d0de1 0x310c37844b98972) (w 0x166e2cd86f08d8f 0x1bc23c9cddb0de1 0x984378479b94aa 0x1e9656186f084c3))) (q (q (w 0x1bc220dc5870835 0x161c40145d38ba6 0x161e2c38b868de3 0x1f323d4c9990f91) (w 0x29143b547b3931e 0x15bc28187af0386 0x10c044846f0ad2 0xc39e82d9081a)) (q (w 0x26923d7c00d0016 0x1b844f8859d0c1a 0x1ea4022803f0f5e 0xc006800b0e0a) (w 0x2134114859c8f5f 0x21c0858985134a 0x22402285ed0e4e 0xc2c4cc8091011e)))) (q (q (q (w 0x277c3b287050646 0x1ea4020803f0f5e 0x1c2c006800b0006 0x21e001800d0016) (w 0x36c25485390e45 0x1c9c0858cd7019a 0xfd443a8985035a 0x2440478089008a)) (q (w 0x1b8402783230086 0x277c3b28705010e 0x1ea4020803f0f5e 0xfb4006800b0006) (w 0x21e1fb8a908083 0x1334393848d0646 0x13644c284e30dc2 0x1d940448091011e))) (q (q (w 0x2c001804109ce 0x266a020c7a9001a 0x10c0448045007e 0x104503403f8082) (w 0x24404789850646 0x34001800b0112 0x1ea4268803e8083 0x11443a86e0808b)) (q (w 0x23c4c2804307f2 0x2c00180890122 0x2c0208727001a 0xfa020c003001a) (w 0x10c00184e907f2 0xa243d9403f8f52 0x261401f86e107c2 0x1d940448091011e))))) (q (q (q (q (w 0x3400580030082 0x183c3b5400393e6 0x18043038ada8017 0x1b2c48c8d0e801b) (w 0x1484074800d060e 0x29fc3008a60801b 0x1cbc307876b019a 0x183446687650192)) (q (w 0x324397843b087e 0xfe09580030eca 0x14941ef85cd19d1 0x135c39386e1032a) (w 0xf341ec801512ae 0x12a44d68441006a 0x140c01f85b907ae 0x1dc449d80c90e5e))) (q (q (w 0x110428b80030c32 0x320c3b8893b0b72 0xd430c877b12ca 0x189c5304015879a) (w 0x18343b14015802a 0x5401ac0c90e5e 0x545918034802b 0x2e064872f0016)) (q (w 0x1fca00ac0db18b1 0x25201ac8471062 0xa5c485827302fa 0x5c40c886c11982) (w 0xd7422a845f00ea 0xc04a403f8006 0x10e0018b628083 0xad2022c0031461)))) (q (q (q (w 0xc24440898006 0x2460018a0a811f 0x2cf204ac0031451 0xc4e041918006) (w 0x6b6001843a832b 0x275a144c0030f6d 0xc21f42b58006 0xf3600183d68647)) (q (w 0x2f3a1ebc0030d81 0xc2f143df8006 0x10ee0018ce087db 0x33d221fc0031689) (w 0xc0db44898006 0x135e00189b2836f 0x376228bc0031ba1 0xc2d045258006))) (q (q (w 0x178e0018c0a8b43 0x22aa2f6c0031455 0xc71146278006 0x1ea60018dcc8d83) (w 0x1c0238ec0030e39 0xc1e947018006 0x14c6001853087a7 0xa4a0c7c003031d)) (q (w 0xc47a42938006 0x1ece00188f88f5f 0x50a0c6c0030319 0xc48441438006) (w 0x1efe00189748f6f 0x1e123e4c0031b61 0x7ac1eb40038006 0x196a3c2c7b30c4e))))))) (q (q (q (q (q (q (w 0x1be414f824b0096 0x1b241ff89350cc2 0x2d4c08581090d86 0x38c42689211796) (w 0x1f36114857305e6 0x92c14e809f12c1 0xc4c5ae81b114ee 0x311a3e8c22905e6)) (q (w 0x2ac2401ca6b126a 0x20c61fe8b2f1a62 0x22ae2db80eb0ff1 0x102468c60b11e1) (w 0x23e66f788f58232 0x174a484c92310e5 0x1e922e9c32b0476 0x8146ce490b8656))) (q (q (w 0x3a44038a3d08c6 0x257c42c8921019a 0x31444b289090752 0x23c447987eb11b2) (w 0x1f42102c8d111de 0x2dc41e4446387d2 0xa4e1ad829290b3 0xc68a82ab036d)) (q (w 0xd6c1c1834d14d2 0xaae021834e836f 0x23bc1028c1d11b1 0x240c477420591a2) (w 0x130c31f490991a2 0xbc24abc3610987 0x1ad44d68685186a 0x34143bd87710eee)))) (q (q (q (w 0x1f044518d930c2e 0x23bc4ab85b5048a 0x201c48788731116 0x242407580e901ae) (w 0x81446c88d111de 0x16d468642f191e2 0x34323e0c8d111de 0x23bc41f88a38b8a)) (q (w 0x20fc1b484c2907f 0x23c407488070f82 0x21ca261c8d911a2 0x284417a832b02d2) (w 0xbc441384c314fe 0x222c06487eb11e6 0x234447788d9040a 0xddc0e383b082d3))) (q (q (w 0x5a66d48168840b 0x1cfc1ba829f075d 0x24d448f8965040a 0x15cc30b876f0ef6) (w 0x9042048cc4853f 0xbc629281588483 0x149405480b51385 0x12241c58b710eba)) (q (w 0x2a61988233151a 0x29fa05ac325036d 0xde41da41b7819a 0x101408b44c38596) (w 0xa1c0b88530822f 0x2c823e0c28907ae 0x7cc1e447eb8662 0x17243a348078662))))) (q (q (q (q (w 0x20fe0fe8b96904f 0x12ea439c6291c91 0x1c3c23f488b880a 0x370223fc44507d6) (w 0x69c350470f80be 0x18a449e85b30aa6 0x154e08a8a1a834f 0x17043a346a18656)) (q (w 0x1bc20b4c1690e8f 0x2240ce46f18732 0x256c4a240898156 0x3a41f084a70157) (w 0x4dc25248d18a42 0x2a3c4e2413787c2 0x216246cc525046e 0xb8402048ef80be))) (q (q (w 0x2dc41e148f185d2 0x242624689ce91e7 0x24f62b983e11481 0x15cc49e84631481) (w 0x1b2433086c30d9e 0xa14144446395c6 0xa26197815a850b 0x255e29a8b730875)) (q (w 0x29ba3c2c3570f09 0x1dc449d877b12ca 0x25d60648afe92c3 0x21e24c2c74711fd) (w 0x7745ff498f9246 0x202640488d29333 0x230a469c33513d1 0x1d1c467499b9cb2)))) (q (q (q (w 0x138c0b449b38c16 0x26de268888a89c7 0x233a33fc67f0c35 0x19fc20949b98c1e) (w 0x232c234846707c2 0x17044dc467f9366 0x18543bb86850be2 0x26cc465846d08ce)) (q (w 0x1d8233fc67f1186 0x20243cd49b992da 0x231a3cdc67f116a 0x11ac234879b166a) (w 0x183c46189b31196 0x1e6e202859888d3 0x17c2463c60f1185 0x11b4233855f0f46))) (q (q (w 0x1a143bc873b08d6 0x243c46547a38eee 0xb0414949c19366 0x185c3bb8685180e) (w 0x68c0638530939f 0x225c2f380730882 0x1ffc41c8a1f0f5e 0x70c0e885b50b8a)) (q (w 0x157c5ff85f10a06 0x1de43bb873b0d0a 0x11ac23684670c2e 0x26cc465835b1012) (w 0x185a220c46902d2 0x1f9422082c1163e 0x119c4e0886b139e 0x11064d988cb08da)))))) (q (q (q (q (q (w 0x17e20b7c16f1331 0x179e23684670582 0x230c4d284051c8d 0x1ffc1b0860f112e) (w 0x168c2358bff03ae 0x25242f888390b6a 0x26b439d86850bce 0x1de43bb8a6b12ca)) (q (w 0x119c3b7877b0ee2 0x1f94031880908da 0x5a4220888302de 0x22d44d988cb08d2) (w 0x26cc46586170cfe 0x5bc487886a82df 0x266a0b7c9b31196 0x1e8a220c4df09a6))) (q (q (w 0x2ffc0e887ff06ce 0x11043f289991106 0x22d40b7876f14d6 0x1cec23481690cfe) (w 0x185c465416f8ef2 0x30e20b7c16f1366 0x17e2220c6191c4e 0x185c3bb868505b2)) (q (w 0x5bc40f846d08ce 0x7ee0fd816888d3 0x5a2235c4d902d1 0x139c0b444cd899a) (w 0x136e26d816889b3 0x5a2273c53f02d1 0x7d40b441f983f2 0x14e629c816883eb)))) (q (q (q (w 0x5a2240c48102d1 0x14f40b4453b8a76 0x121e24381688a7b 0x5a2272c4e502d1) (w 0x133c0b444cb8996 0x13162628168899f 0x5a2100c20102d1 0x14b40b4452b8a56)) (q (w 0x7be0f781688a5b 0x5a20f4c1e902d1 0x7fc0b442038406 0x14fe2b8816883ff) (w 0x5a22b4c56902d1 0x15b40b4456b8ad6 0x5a62b781688adb 0x1522245c5570915))) (q (q (w 0x155c10345498aae 0x13be2ab84ee840f 0x363a275c55709d5 0x2341e9455789be) (w 0xe192800287a7 0x45a2b7c3270f6d 0xcc441f411789a6 0x179e1948b888ae3)) (q (w 0x8ba3d1c33111b1 0x19fc64a422f8076 0x12ce33f84b28f5f 0x2cca2d9c6290b65) (w 0xc9c428467f853a 0x80407483cb1242 0x1b1427387e50f2a 0xd9431f85030882))))) (q (q (q (q (w 0x16d416082d11072 0x259434285f10bf2 0x119c30b877b0eee 0x214041808108da) (w 0x231c21a84330862 0x26cc465816f103e 0x11a430588ca8103 0x4c2040c0811106)) (q (w 0x2e42b44083857a 0x17042f840858ad6 0x204467846d08ce 0x2064d988cb1372) (w 0x5be243820302d1 0x17e2218c1310c8d 0x358a219c5df058a 0x13e41a380e701aa))) (q (q (w 0x1cc42aa84f717b2 0x1574219865b0cae 0x75604081d50392 0xd1e3eb80c91069) (w 0xf141e5838d07ad 0x10d603980428867 0xbba220c487084d 0x2b4c46e40938126)) (q (w 0x119e040895885df 0x2b82234c08114c5 0x20432b446d8102 0x15a6040870689f3) (w 0x19da2fcc081176d 0x20456546478102 0x19de040867c8caf 0x1bba32dc0810cb5)))) (q (q (q (w 0x20432a467d8102 0x1936040864c8cab 0x2f4221cc0810871 0x2045f846ef8102) (w 0x1cc6040897c8e0f 0x78a3cac081149d 0x20403741e38102 0x1546040855080df)) (q (w 0x32723dbc081197d 0x20449647d78102 0x1a6604086988fcb 0x29ba3ffc0811779) (w 0x20462d48098102 0xb7e04082de903f 0x196217ec08105f9 0x20470546598102))) (q (q (w 0xe9604083a49073 0x1a223fcc0810ff1 0x20455d46898102 0x1cfe040873e907f) (w 0x246a3a2c0810e89 0x20422448518102 0x149e04085268893 0x1a523e2c0810f89)) (q (w 0x20416d46958102 0x21ae0408bec85b7 0x1a9a2dfc0810b7d 0x2044ae46a78102) (w 0x22d604089389107 0x1f32146c0810519 0x2043e847cd8102 0x22ae04088aa8fa3))))))))) (q (q (q (q (q (q (q (q (w 0x69a14fc081053d 0x20423141a78102 0x206040896088c7 0x78a461c53b1109) (w 0x258c1be81e3813a 0xdfc5568ad508ca 0xbd418186c30d9e 0x231e32884f888cb)) (q (w 0x232e1f586f30ad1 0x1c2a467cd8b063d 0x7fc4df48d981e2 0x2260bc80889237) (w 0x6740d181751c05 0x117414b492d8352 0x2e4058817d0066 0x9cc3cb834b0082))) (q (q (w 0xf0c101804288bb 0xd123cbc3570f66 0x2641bb86ef02ce 0x112c00e826b107e) (w 0x93c14082830b0a 0x1b5c33086bd124a 0x248c17a86c30d92 0x1364311401d9252)) (q (w 0x1ece04a864482cf 0x2f4a49cc1310c81 0x644322437786ee 0x5840b1885092b3) (w 0x257626b83c882c3 0x188a4b0c2a908d1 0x25f62d4896389c6 0x2666295853b0f1d)))) (q (q (q (w 0x11e4462897111c5 0x7e402048e3916e 0x266e487886e92e3 0x26ce30d83fd192d) (w 0x128e3818c170945 0xeba4e0c4cd0975 0x32e427c82c706f2 0x3bc38549cf97b6)) (q (w 0x8418449d781ea 0x387c08f804093bf 0x1ce208fc11501de 0x31724f4c7770d0a) (w 0x32924f6c91d135a 0x35ca2f5c4750bd6 0x148442d49f198ca 0x27ce4c888fe90b7))) (q (q (w 0x151c4f949f993c2 0x224c29889f90516 0x1c2c660828a93e7 0x27cc1a5817502f2) (w 0x10ec1c383d706ae 0x224c0218073070a 0x2ddc38543878352 0x27ce0d4829700ea)) (q (w 0x6a40ba803f0e15 0xa140c783c6807f 0xfc145428586ae 0x2a7c460403f82f2) (w 0x23ac28184bd09a2 0x1b2c36789471b1a 0x3143f889210d86 0x334016870b01de))))) (q (q (q (q (w 0x23f403988610332 0xdc41c380430706 0x6a41ab83a9050a 0xfc38e8af711c2) (w 0xe1e66f853c850b 0x1fc41c3877f0515 0xd44143819913ae 0xa14340804313e6)) (q (w 0x90c47f81a906ae 0xfc38e8af711c2 0x275c66f87f08087 0x238412188ff0352) (w 0x117c145852d15ee 0x10d40cc42438086 0x117c14582430efe 0xd5c01f871d0086))) (q (q (w 0x10e66f88e0807f 0xa2c2ea88ff12ae 0x5d40bc83850e16 0x7ec0c7843b0fe2) (w 0xd5c38681f30e3a 0x63e01f87c10352 0x9cc22b80bd0081 0xb46608023052e)) (q (w 0x67c0ba81710e16 0xaaa011c1a900f2 0xa2c0bc853100e6 0x1f040c7818d0046) (w 0x2b8a011c357007e 0x378c0a5403f8cbe 0x17d2073c0e707d2 0x37c490418d8bc2)))) (q (q (q (w 0xc9411d8c8681bf 0x12341fe8540831f 0xa162ce88d28487 0x4d609981e30269) (w 0x13602682d7049d 0x56a052c0a50abd 0x158a0f1c06309be 0xb9429240a5814a)) (q (w 0x3f607e87f6850f 0x15aa145c4e516dd 0x8d43cd42ab89b6 0xe740f88b58846b) (w 0x3bc5bb80950736 0xb0c27c42d786ba 0x121c29f42c385a6 0x7fc243816885cb))) (q (q (w 0x24ec71e85be86a3 0x1dec4b2880886af 0x6ec02043858c2e 0x131425d438783fe) (w 0x9743d188ee8737 0x136c46e44358656 0x115e2f4859a8877 0x202c25dc0e90c49)) (q (w 0x22f447388dd1082 0xfb404684568a63 0xcac541890b071e 0x1e8c1e443ed8476) (w 0x150602f8b710656 0x95e2a082570911 0x1daa244c77d0fe9 0x23722a0c8df01f2)))))) (q (q (q (q (q (w 0x146440745e99bd6 0xff44018ac48cbf 0x1c7656084d68d03 0xf223bfcde911f9) (w 0x1e8a38ec32b0e3a 0x197c47047a3850e 0x18543b8891d13ae 0xbb41dd80908cbf)) (q (w 0x23623e0c7a30006 0x1dfc29b865f01f2 0xf241198b71062e 0x37a419587c1086a) (w 0x1f2440745378f46 0x319412188ff0a2a 0x282447088c108f2 0x37a41f685370c1a))) (q (q (w 0xc5c53280408487 0xeec67845378232 0xc195843509ae 0x8dc29b43bb8f46) (w 0x13940ac44358776 0x177c618453780c6 0x164427e87290366 0x24d448e8ab50af2)) (q (w 0x1a043b7877114d6 0x203c1fe848d0c2a 0x87446089d710f6 0x25c1c180cd0466) (w 0xeec0a8831d16e2 0x14dc12b83ed1bd2 0xcac3d184350486 0x56412184d911fa)))) (q (q (q (w 0xcac3d18de9086a 0x90c26d88e104ae 0x1e8c6f4843502b2 0x21120d9c2570656) (w 0xf7c2af856703aa 0x1b5c48e873b0d0a 0x1dc43bc877711fe 0x2dfc28a82f50ede)) (q (w 0x238443d84790c2e 0x90450684cf1182 0x22c44eb880f0ade 0x8cc6f488eb0f9e) (w 0x54406681590776 0x1e8c21a832b04ae 0x1c9a0eac3ed0366 0x22f2121c0f101f2))) (q (q (w 0x37d21ddc981129a 0x95c0ac81d51bd2 0x23ac19584350f46 0x23aa0d9cde90366) (w 0x75606683ed0d06 0x238212bc38f1619 0xcac18f821d03aa 0x1494195815104ae)) (q (w 0x2dc419041d5938a 0x6cc195825300be 0x94c27081d484a7 0x75461088fc83ab) (w 0x149412981590656 0x3fa0eac32b138a 0x75408a80ff8c1a 0x238212bc1b3005a))))) (q (q (q (q (w 0x95c07b88eb082a 0x46426b83ed0bce 0x95e195815b03aa 0x10d63b184930eb9) (w 0x45420683ed04ae 0xb40ea811909ae 0x95e0d9832b02b6 0x17c27ecb710121)) (q (w 0x95c0fe84fc8af3 0x179c47542578af2 0x50c0ea811909ae 0x15cc5df44fd84ae) (w 0xff45978d310b23 0x138408084fd11c2 0x50c1f684d70bce 0x13f60ea811904ae))) (q (q (w 0x171412f821d0f01 0xcac10b88410926 0x46426b840d07da 0x13f40ea81b311ce) (w 0x95c0a384fd086a 0x75408a811909ae 0x51e20683ed0656 0x54426a802d1a75)) (q (w 0x94c4de852502b2 0x10240a3811d138a 0x6cc1f6832b081a 0x27142928150828f) (w 0x249469f41d58656 0x106212bc5190e2e 0x16a430684e90816 0x6cc1f680630ade)))) (q (q (q (w 0xf0c251836c84bf 0x230449a838f100e 0x15cc1958d3f0e82 0x97c0a3883707da) (w 0x46426b860b0efe 0x6cc016821703aa 0x1c4428c44358efe 0x51c45d88c08947)) (q (w 0x35ca26ac77f04be 0x1b8454680a9071e 0xcac122843509aa 0x2a63bf825f028e) (w 0x2a20a3c9c505e1 0x184c24940a98af2 0x75212fc0a907da 0x56a178c11501e2))) (q (q (w 0x238221ac20109b6 0x122a26ac1151842 0x10d42b8842708aa 0x20ea245c4df0aae) (w 0xb410b848b08e6 0x2382018c40b0062 0xbd44ee448b92be 0x51e195814689fb)) (q (w 0x8542abc9931849 0x1c2c05481b307da 0xc42458ce712be 0x6cc195825f0ade) (w 0x2992018c3ed0152 0x135c0208265062e 0xbc617887a084bf 0x135c1c6c38d19e1))))))) (q (q (q (q (q (q (w 0x6cc195820f0eba 0x75408c825e841f 0xcac178825f805a 0xbc610789bb0366) (w 0x26ec0d9832b04bd 0xcac1e4425f8062 0x1354397456f84a2 0xc410782f104be)) (q (w 0x14942b740318656 0x2a2107c1b3046e 0xe0c1c780cd1cba 0x1eea0eac1d5041e) (w 0xc5c1e4420f8052 0x8dc128852503aa 0x124a0eac1b30656 0x1e8442c820f0846))) (q (q (w 0x2a41f686130366 0xcac1c684d704ca 0x13f20a1c14303aa 0x21c4402883d01d2) (w 0x2a341c78556841f 0x85419580a907da 0x27240a142518366 0x50e0ea832b04a2)) (q (w 0xc5b8819705c9 0xcac100815b0e3a 0x45401884971692 0x50c100815b028e) (w 0xfb4249832b0366 0x135c13280a90c26 0xe0ea832b071a 0x1de439d857b0acd)))) (q (q (q (w 0x109c23a895f0c2a 0x135c13286130926 0xfb420581d5071a 0x1b0405480310006) (w 0x6cc0a3811504a2 0xcac0ad81f30386 0xb43d040038286 0x51c08a82510006)) (q (w 0x75454181b30286 0x50447740038656 0xc12c832b04a6 0x16c69040038366) (w 0x50623988368063 0x85c0a04143842a 0x20da0a0c1430dc2 0x377c47841439a7e))) (q (q (w 0x18543b889ad0286 0x184c195849304ce 0x5060a088c10e1e 0x1ff20a1c2e11c55) (w 0x51e06680e90c62 0x154c0a3894510d1 0x51e45b88c10656 0x6ce1b88a5b02a1)) (q (w 0x23046e0831d00be 0x247c4b2814701e2 0x45419586170ef6 0x5060a080031102) (w 0x33407789450911 0xcac0d9831c828f 0x25940a381b3822a 0x154c30b877b123e))))) (q (q (q (q (w 0x23820a3c05f0656 0x54406680f10f06 0x454195814707a6 0x1020a3c14100be) (w 0x25947048a171442 0x51c6e086170ef6 0x1eea0a3c32b022a 0x104478841308ea)) (q (w 0x50c6a583db0f52 0x16c10b80750066 0x22641ae870b13ae 0xcac422890f10f6) (w 0x203c30b87790dfe 0x54c70f41d587fa 0x54c0a842518656 0x30fc25a41538656))) (q (q (w 0xa6450b82d30202 0x1ea40fa89ef0762 0x94e195830b0386 0x16c3858233057d) (w 0x2594195825102a6 0x1dec48f887b04a6 0x1f3c30b876f14d6 0x2b44153822e82a7)) (q (w 0x2594656422f9366 0x94e30b877b04a3 0x754129892302a5 0x185c3bd896507fa) (w 0x387c7164153901e 0x1c2c4eb805b1bde 0x54c475811d137a 0x1dec48f832b101e)))) (q (q (q (w 0x246c68941538c2e 0x26f4389870b099e 0xcac120811d11c2 0xcac712832083ab) (w 0x70c1d88371152a 0x247c3b7893514d6 0x9061fe86170ef6 0x8ba12cca6b14a1)) (q (w 0x33453f860505ee 0x90412c810102a2 0xc2c122801700b6 0x1dbc49a88b10656) (w 0x8be60183fd0c2e 0x962120c32b1379 0x8bc38582410202 0x54c0ea88eb07fa))) (q (q (w 0x1dba0a9c6170ede 0x7561fe861b04b2 0x8746d6896b0b19 0x2cfc322422f84f2) (w 0x96619588f88483 0x159212fcdf90c61 0x1c1c32d83a50a9a 0x177c1ff86f50df2)) (q (w 0x26b439d858d0b1e 0x1dbc3b88779126a 0x315430b88d7043a 0x239c26f84e508ea) (w 0x15cc577842b0852 0x103444f87bd0816 0x20f214cc09700c6 0x2c6c17488e71146)))))) (q (q (q (q (q (w 0xa6411d8c5504ca 0x18c00188890656 0x16aa14cc8eb1b82 0x31940b342d3880e) (w 0x182c30688e911ae 0xbc64f4861685c3 0x136c30b891111ad 0x94c17881ff02b6)) (q (w 0x94e2e282e111ce 0xbc613c849b10e1 0xc444832b04a5 0x370441e805f1172) (w 0xb84473425391d6 0x94e12982d285c3 0x348c393814705c1 0x17c16982530b16))) (q (q (w 0xa6445c8dc10116 0x23ac00188890656 0x56463281fe8533 0xb4e305861f11d2) (w 0x235a12fc25f11d5 0x45416988e70c1a 0x239c45c832b0e4e 0x17045c142e180be)) (q (w 0x190c47484750bb6 0x7fc18b860b0f76 0x235c4028acf05a6 0x1c401982431bf2) (w 0xba41708b5b042e 0xc444832b0b16 0x2bbc45c85a511d6 0x17c04588e708e2)))) (q (q (q (w 0x235c378820e85a7 0x60c305860d06de 0x334664830685c3 0x1364305815b11d2) (w 0x25943c387610e72 0x7c4529874b1306 0x20f42e282e1100a 0x2224195805f05a6)) (q (w 0x22e42d288eb0006 0xa64473847115de 0x1ce44d78d3e85a7 0x23ac1698dc0863b) (w 0x109c2438dc085a7 0x18c23888eb09ca 0xb4c14c86130926 0x235c389880486df))) (q (q (w 0x15a121c2431bf2 0x90c0d9872700e2 0xdbc6e0808b0b16 0xcac30b877b123e) (w 0x18c001888911d6 0xa6416986130926 0x2d6c2c587268367 0x27243878dc1173e)) (q (w 0x8ec121c8eb0656 0x365c59d41b38366 0xdbe1b8859b0bb6 0x20f4444823b1216) (w 0xe0e00181b31a36 0xe0c0d982f11079 0x3022178c32b11d6 0x196c1d288d70a0a))))) (q (q (q (q (w 0x1be426f84e50cfa 0xffc2f584450dea 0x15f42fd85dd0bbe 0x1cec3428b8b0b1e) (w 0x1de43bb8935135a 0x227c3de876f0ee2 0x87430b840d0ae6 0x18c6e082f1012e)) (q (w 0x346c2e283830926 0xc44481b3107a 0x184c14c847111d6 0x74c4f741b385a6) (w 0x239c14f82dd053e 0x222444f87bd0c16 0x18a44f342998006 0x23a2169c5730b82))) (q (q (w 0xf6c43882d30532 0x2e2a14cc23b0366 0x1d04169c9351b5a 0xd7c47485c10afa) (w 0x6cc1ed82990de2 0x23ac11d8573043a 0x13841f94299907a 0x108405e849308a6)) (q (w 0x9640ad82e91a46 0x8ec14c88050f52 0xac017832b0286 0x20f4475870f0366) (w 0x23c40c88cf08057 0xf34015825d16b6 0x23ac195870f0d82 0xfe2015c83d0366)))) (q (q (q (w 0xa6600283f519ce 0x21c411d857313a1 0xcac01585531392 0xae0d983db11d6) (w 0x235a065c0f10195 0x10f40bf80cb041e 0x37044fd805f0532 0xcac08a855304be)) (q (w 0xac13e81b311d6 0x279447340cb8476 0x8ec1ed88e90c16 0x1bdc61540f18366) (w 0x24d43c380f10b7e 0x17142be87411306 0x227c20683ef11ae 0x15cc10e802b07b6))) (q (q (w 0x6cc06583cd0476 0x1ea426c815a81e3 0x124c1708805063a 0x5fe45c827d1112) (w 0xc19580f104a6 0x8ec11b802b04fa 0xf3401788eb0e1e 0xc6a065c1b30196)) (q (w 0x974210815b032a 0xbc38786c104c6 0x23ac06589c9079a 0x5fa078c1b30656) (w 0xac00180f11a4a 0x1b041e6802f04c6 0x32c4e4870f0366 0xc6a078c32b11d6)))))))) (q (q (q (q (q (q (w 0x97416080f106de 0x32c4e4870f0d82 0xc444832b0056 0xdba015c1b311d6) (w 0x282425c40cb85aa 0xc065888881e3 0x90c41e832b151a 0x20f2065c02b0466)) (q (w 0x9e443882430936 0xcac475802b0466 0x1024557402b8196 0xaa0bfc23b0197) (w 0x32dc2b141b3952e 0x17c0ff8158841f 0x26fc29b80ca8487 0x133c541823b0486))) (q (q (w 0x32e015811d0656 0x564031817f1505 0x5fe015811d0656 0x654016841b04cd) (w 0x47457c81490366 0xcac541823b02fe 0x2d341ec41498056 0xac195811d137a)) (q (w 0x4760158aaf0292 0x2a0a0a4c8d50055 0x134c0a484090476 0xae195802b023a) (w 0x47630285fd0689 0x5260b1815f0e61 0x2fd40afc67d19b1 0x26e459d417f8e52)))) (q (q (q (w 0x2f42438492832b 0x10c20d9cd2300e2 0x1b844608b5b062e 0xcac045858b011a) (w 0x16a42164253822a 0x176c3a6425f890e 0x11d446f86430b82 0x238418b80bd0c16)) (q (w 0x3fc07c8b5b00e2 0xba42b984151bee 0xff408a808b0b16 0x12ac205825f04a6) (w 0xac195824302b6 0x6ce17481b281ff 0x1d8c22081d50281 0x102c07f81b3079a))) (q (q (w 0x22c2c5802b0956 0xcac12181150202 0x2dec13c886681ff 0x6b419185a5119a) (w 0x8ec5ad826508ae 0x23401584ab01fe 0x454045858b05d2 0xcac0ad80cd0486)) (q (w 0x2f41ed8de081ff 0x4fc3b1807100ae 0x22c2c582e9022a 0x334341413f8656) (w 0x4544e48151043a 0x162c01581b30ec6 0x136c46e832b0116 0x75626c84e5117a))))) (q (q (q (q (w 0x75411d89c9144d 0x1d0a0eac4d90656 0x140c3b5872306d2 0x262c2e080cd01d2) (w 0x1cbc1f08829156e 0x8ec4e48b5b0dc2 0xcac045858b0056 0x51c093872e8487)) (q (w 0xcac045858b16b6 0x2cdc0a841278282 0x163c40186050202 0x25940938253843a) (w 0xff43b7877b126a 0x75412181410c36 0xcac07f84db09ca 0xcac12940ff8056))) (q (q (w 0x24d4015814107fa 0x186c3bd89650ede 0x3704470412789ca 0x2cbc0c88b4683ab) (w 0x49c0a381d502a6 0x186c1fe876f14d6 0x3fc015832b0282 0x3822093c4e509b6)) (q (w 0x186c3bd89651b82 0xcac093823b057e 0x2dec433412781fe 0x8dc0a18217057e) (w 0x45406680410b16 0x49c0ac815b1582 0x1c2a093c0ff0656 0x162c0a182171b82)))) (q (q (q (w 0xcac08a81190082 0x51e4ac88fc8283 0x49c0a0815909b2 0x1c2a07fc32b01fe) (w 0x50418c81911392 0x50c10b82370b16 0x7fc0dd832b0082 0x6d41d840ff81fe)) (q (w 0x5641fd8d8a824f 0x1046dd81ff0882 0x54e1fd88ce8283 0x3c1198a271b81) (w 0x17a44d5851883ab 0x11d420e81d700ae 0x1c469189c30366 0x16c054888f05d2))) (q (q (w 0xac10b85d30656 0x1bea0d9c8fd1b82 0x544080813f1006 0xcac02d8dbd1bd6) (w 0x202a09fc02b07fa 0x4046e288030946 0x2374275815902b6 0x370402d80ff027e)) (q (w 0xcac054888f11fa 0x22f401583fd0956 0x3704513821d0476 0x1d8c02d88fd0656) (w 0x15c2108d22827f 0x371403a825902b6 0x50c09f81b31016 0xcac3b1805b042e)))))) (q (q (q (q (q (w 0xcac38781d480af 0x2ac28c413f91fa 0x202c06685e901fe 0x21dc02f8dc702a2) (w 0x15c08a86a11b82 0x223c47e802b0656 0x1cc202bc13f0152 0x163431584c10bbe)) (q (w 0x1da439b854f0a96 0x1c444f58c8d126a 0x123417a851901d2 0x1f1c45485730157) (w 0x8ec04b821d0386 0x237401588771392 0x7fc195805f131a 0x4542ba87a91016))) (q (q (w 0x23f43508dc100ae 0x3fe41580a9111e 0x14540ab80cd1b91 0x70c46e84eb091a) (w 0x15d43d4880b00be 0x37040ff88bd022a 0x12ac19588fd00ae 0x24ec58741b38056)) (q (w 0x34dc307874f11f6 0x202c07f88bd0366 0x87411d87a903fe 0x27242ba8dc110ee) (w 0xcac01581150d42 0x3fe415805711fa 0x97401884930475 0x6ce195805b042e)))) (q (q (q (w 0x23f40d982e91b81 0x1c4416988768367 0x1f1c45485190156 0x2ae10e857311fa) (w 0x23f46e08097144e 0x202c0e180a9111e 0xcac02d81430f52 0x85c0d985d300ae)) (q (w 0x2374015813f0ec6 0xcc038804083ab 0x137c6f583ef0372 0x50c0d9838703aa) (w 0x3fc3b1805b042e 0x20ac195813f00ae 0xfbc6598dbc80af 0x2ac12e40ff89be))) (q (q (w 0x70c0f880b71016 0x223c02d832b0056 0x17ea055c0970152 0x1d84258849f0ab2) (w 0x260c0808a6b128e 0x15f40a887410e92 0x4fe24683db005e 0x54401980ad0481)) (q (w 0x2ac02d88fd0656 0x371412b880a8367 0x2374055813f0366 0xcac2e2857301fe) (w 0x16c003884105aa 0xac25585d30816 0x23f46e080a9111e 0xbe017815a8157))))) (q (q (q (q (w 0x13946e081ff0882 0xcac2e9840b0156 0x16c47e802b0956 0x4fe281856a8157) (w 0x6ce046893911f9 0x20ac0548425111d 0x6f20eac0571082 0x125c0ea85310a7a)) (q (w 0x16c12e80b7117a 0x12ac02b80ab0012 0x8ec13c81810056 0x20ac19588fd0366) (w 0x34a20dec0050116 0x240de88dd0bd2 0x8ec12e80ad000e 0x20ac02d832b0366))) (q (q (w 0xf6c4d88738837b 0x17a46de803309b6 0x2a4447832b11ba 0x7562e2805b000e) (w 0xfcc01980cd0c49 0x6f421e81d5092e 0x8ec12e80b7015a 0x16c420832b0366)) (q (w 0xac02b80ab117a 0x136a055c1471056 0x339c0ab88bd063a 0x8ec3b185e9022a) (w 0x17c420832b0466 0x2a444788fd1b82 0x84c3b1414791ba 0x51c4e482790367)))) (q (w 0x51e47e832b1a4a 0x1bbc1f3844f093d 0x1da407580e90c5a 0x25c45482f509fa) (w 0x1d244a387410ae6 0x34fc3a586bf0506 0x1bd8b8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2251609940123707495251472887627780),(1,106115154387097),(4,14631403653),(5,729663412841750553),(6,68726725189661),(8,14631403667),(9,14631403683),(10,1261061223924047894),(14,267414998160008249111149355036),(17,1144020420774961309),(18,62870636617056572025176197),(19,112163609419913),(21,100616656592982),(23,65289263105105319632633989),(24,70124486732196270763614341),(26,6715348961458999623708),(31,68726725247031),(32,11678236816),(33,1144030861974052889),(34,842273747243344016),(38,1333105626238492689),(40,9740205143287027277828),(41,9740205152083120300036),(43,9150409314409770844200),(53,1351122222630412317),(55,3166831054731319257118140343387460288481640452),(59,76472122102460217629507717),(64,1697925783424835590),(65,16040583271),(66,120960775757920),(67,382851053202628633),(68,8117553784117240504468),(71,131403519107230),(72,855784545856987280),(73,97318323159199),(74,140200551866512),(81,1657385143259897873),(82,1585320401457348625),(84,869295344739098744),(85,74960153063112446982422568),(90,1139516821147672745),(97,124824616366432827151122451),(100,5704785945),(101,824251650809790550),(103,20669734931),(104,41875002483513201614377615823303934085),(108,76171514163677233965932569),(111,169328481869829),(115,13135613054937746087941),(118,1703885825068828578298268649308164),(120,1121496923871846502),(126,9298023770802817933340),(127,527423212563747031865845940357),(129,1022563257273840240219490779155),(131,970648357720842837253756755987),(136,207993875757661537067925028868),(137,64382199801014222205427859),(139,968384431072108646),(141,65289927187891973579284616),(142,1414184712981143578),(143,55617339994323174164734099),(144,66196547783655892404306060),(145,1024059),(146,819742003801809042),(147,1441204111923216415),(148,963870386419851410),(150,2547767),(152,16040444007),(154,46524927122264234894378948426043916294),(155,107606942294672655704989716),(159,118757994004573),(160,465542171180979669192858370901897615433813),(161,55617339998828973620756616),(162,119989023867541584145940489),(163,5030490719750038695919960126849108),(164,2150123604822501389363800002658310),(165,195719647109125),(167,10920765250353597038600),(169,103370500209955078729818197),(175,32040076422541273087885342),(176,2150123604822501335320604474130436),(179,1121523862913359968),(180,118761215754336),(183,972888033383817312),(189,1860053721816645667),(190,4219248810406530747288944932692101),(191,6896281737547621379736501791997972),(198,911234489611508778457467584558),(199,869297544702009446),(200,140200551833744),(201,1261042532360593428),(202,66527835988013),(208,4464503913093844582425),(211,170159129985684600992166132798790010339334),(212,102815948365981),(214,112710814679172),(215,309514027251132128707582812185),(217,5030498147994848007486613874573432),(219,10000212018),(220,7969822189595405746312),(221,88521357598816),(222,5030396620588582025987750736822317),(226,10330424396301230874644),(229,47832917008409),(236,1148483880039546905),(237,10330613552982870097937),(241,64382716314351885700243604),(244,88521357631584),(246,3514653),(247,106113677910112),(250,88521223381088),(252,88521223315552),(253,106113677893728),(255,88520954880096),(256,106113677860960),(257,106113677795424),(258,1441187618846138397),(259,7084274890716094791777),(262,188022327369750),(263,7139863788666792299259792280240220),(264,23891517517),(268,11275640979),(279,77075920911479122130952290),(280,10847144912193109418018),(282,8560257634633377931366),(284,96218610196582),(285,100616656707686),(286,195721459048453),(287,100616522457190),(291,27985420333),(294,162738995732487),(296,3547285),(300,55314776475501594624000133),(304,70124191570778093102628966),(315,11544125607),(316,1148520721666203814),(322,1121506821087109222),(323,869292046204280985),(324,75263602088697211659649160),(325,60755311598650549368684640),(326,1072085090639102994069393211416),(329,9334921798841265365145),(330,37782916796572980434305056),(335,299612621782180087369815949318),(341,990909026748538976),(343,1441240395807178800),(345,472949921383446610264605212812),(346,70125667436400930001584260),(349,5704810521),(353,14610114067294798987270),(359,1333090231464894472),(363,9408681745840482754707),(365,262470491963644311155090112518),(367,158471136067117589551607054342),(370,8117540280463371935840),(375,1117009266021957653),(382,163424709797464981081071755273),(383,56628540186665),(394,100063880609846),(398,463924092832587821),(401,120407396073604),(412,1135012122008674428),(419,864785696656367660),(424,972888030699462752),(425,6912663597),(427,126041880452171183641960454),(443,1441205211435065375),(447,1396148323769114649),(450,14020088512497563443206),(451,95668317397088),(461,118211795796064),(467,8032705809551363047484177256808454),(469,1445708811599355949),(477,977365239832690760),(491,106114751766686),(494,169330495381533),(495,9334921797192467718304),(497,139103053717600),(501,11953868503918762827780),(504,1396168115448373279),(505,116561924391109),(507,187472437239833),(512,179227241021511),(513,179227241136199),(514,118210990497894),(515,14362935495),(517,14362927207),(519,76472638606797828695203973),(522,65288783350116474224812105),(523,50780861876043571369492520),(524,70125667485961969869299848),(530,436895897998598189),(535,75263602228335191608819848),(537,7121289990349184671904),(538,64382421166437909448949856),(540,1824016129241743426),(541,9150562425799770374228),(543,869298094457823389),(544,65289410742128094764662880),(545,8389451796),(547,6174711827),(548,881442627853793625710046265348),(549,1603446399255838765),(550,3136239260594954567709),(552,742845023372232461245151838212),(556,114912388055181),(558,163146333745545303700749309941261730683139600147325012),(560,8154384221869138354346),(561,3800412115391815548934),(562,1764780104669363918878282581442566),(563,21762362033678585266511876),(564,19042721724462630468452358),(565,136903762026592),(566,163424709612943488351884935172),(567,114912656949392),(569,8121016365),(573,1612349146650828841),(575,29017319088586640263872516),(576,114912724066400),(578,85837312243812533516058644),(579,114912455172192),(581,116561186054228),(585,136355079848039),(586,208931101057069),(589,6912696365),(599,6936836652629852366313405983080464),(601,544988886930628614),(604,1121506270660337766),(605,391859901724729373),(607,136355079585895),(609,1441187618577834016),(610,119311441764448),(611,28991914052),(613,119311441666144),(614,136903762042976),(615,119311441272928),(619,106114751733918),(620,136903761535072),(621,119311307055200),(622,130857454583910),(625,136903761928288),(626,119310501748832),(627,139103053258848),(631,9150562458240732561505),(634,4340913555048982131126227812106385),(636,1783450743219552262),(637,10404346509174138716187),(638,56628808622100),(639,465521675725584822268471689356),(643,9187383865151862284436),(651,534855083523274103454310801556),(652,1531277205459083293),(658,106114550341785),(659,307041169819187842248815951900),(660,17114292399),(661,139103053766752),(662,121510732996704),(663,186923151433747),(664,74961296977443640229199992),(666,66498779238551853317988485),(667,60755311598650549368701024),(668,121510330343520),(669,139103053652064),(670,121509793472608),(671,990910679237263456),(672,76168304069934186304077908),(674,121510330073116),(676,9298154428528259072097),(680,3813571723129207125733508413468011790461878276),(681,9408681751889541537939),(682,1576312102422495262),(692,1783483732595408962),(693,120960775880800),(694,120960239009888),(707,16040419431),(708,7859177755599434850368),(709,55617339989819574940057736),(712,195719982653513),(713,131407277514854),(714,131407277252710),(715,128106528039079),(716,127556637737062),(717,1071974370401108070),(718,136904835670118),(719,8781618563517892575334),(720,66497819985342022083092628),(721,128106594902118),(722,136904835407974),(723,140203772993638),(726,10921544475897563054121),(727,16711630906),(729,4612172441275964211226),(731,186922681532435),(732,25502392427),(734,23891632173),(739,208915598581837),(741,1607845547359207472),(744,9335119974268372779052),(748,15906471981),(752,1648378493627318318),(753,66497856896844568011686036),(754,869297544769232935),(756,9150314727822211350612),(758,70124745022639900491784337),(764,6267479993880358082788650075193350),(772,208915598368813),(776,162730741145638),(784,56629211357225),(787,7121289991998519247001),(793,77075773301490041740353689),(794,5534563710149014913091),(798,8389091373),(803,1751925545827958790),(804,118210990096486),(805,169330495340549),(806,1751958535203815490),(807,14499438098204019703812),(808,14647012050793696116740),(809,9924645567924050903044),(810,1806001730732261442),(811,1765436344710070278),(812,487301465229116226523973276949975228530692),(813,1841997538375368710),(814,1024121),(816,3481897),(817,11400650838089163898900),(818,3547417),(821,3252489),(822,3318025),(823,3350793),(824,14315015690164528848900),(825,3219725),(827,1805968741356404742),(828,1711436585126076501),(829,129660319644891343849947155),(830,1769972933713297474),(831,202317387784239),(834,3481969),(835,119860458913820),(836,8782446786113100817623130780704774),(837,50583239540741),(838,391859898503299079),(840,35737819258912),(841,382833458264875016),(842,7708107968794144530410048858595334),(843,3219739),(844,28682973269609710580374689862505882422717125361670),(846,846779546565206189),(847,3547421),(848,9408681751338846199955),(851,30829600855720030204313616),(853,1328622920084013102),(856,3449129),(857,7248601138),(858,3547433),(860,9298154421375527026716),(862,3481901),(863,3547437),(864,108312969625746),(866,66526628192281),(867,1121524407165583400),(870,229253879201817),(871,3383607),(873,102262970974253),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(880,900808995714924616),(886,136900472963112),(887,408356786708674303684408401910075035353092),(888,1148521271623344231),(889,3252549),(891,3252551),(895,3514697),(896,66499000599488435286417556),(897,140203705983159),(898,756693807639068712),(899,1770110372666843202),(900,169328481902617),(901,139648849559684),(902,76774906955189633609343124),(903,1148518521636069513),(905,66526963736605),(906,68727597703253),(908,1441205211434975261),(912,269896318663066720822047588356),(919,954852191243370580),(920,262470491963644309505084358662),(921,46734747516933),(924,1657377994085769261),(925,3514721),(926,864780198695960640),(927,93089723287726253592936454),(929,66497856833785376866992273),(930,15975177641146167042054),(931,125),(936,819744202422255670),(939,100067101843500),(942,8560118009301034098824),(945,1116981777828708472),(946,729666712316706840),(948,1860053722890649650),(949,1134996176338190460),(950,68726724976660),(953,1441187617906696224),(954,2924603),(958,12482723869),(960,486445390443913254),(961,66526158331924),(962,869297544769151129),(967,119860996178004),(969,614075690251206369365896134758),(970,6287710403957583072697317876432900),(971,7121285486749087539296),(973,1044953324540182630),(978,855785096552456294),(980,95668317429913),(981,170428463505430),(982,11068532868722635128873),(983,15385021453371764654086),(985,17114292368),(986,1860053723494629426),(987,53171270007002193249724695823788670982),(989,62870636635070970534658181),(991,9334921798840795529369),(993,1148521271623344298),(994,7708107968794513469805570184945670),(996,1139516820879122589),(998,31132976125858644364566534),(1000,6288279868767771210490224708730884),(1003,188180789725234124029280960516),(1008,3547195),(1010,163424709428498568361369796612),(1013,70125113998057619821215897),(1020,3652860692343604428804),(1021,1787965339372404740),(1023,15053020599040051159106),(1024,1396170314471628838),(1025,15237474523479162535958),(1037,2548021),(1039,32039854962521649080057862),(1040,119860459012136),(1043,1024045),(1044,66527701934153),(1048,3984960638517342969878),(1052,14610114065644726231046),(1055,2804112281281264459785),(1062,382836207446597654),(1064,262470491963644302907209203716),(1065,119860459126838),(1069,1878069769794723860),(1077,217710617903170),(1078,463910897484898324),(1081,68727597391917),(1082,5704851481),(1083,12483231802),(1087,169337677103168),(1089,36573548110965051578613784),(1090,119860459208768),(1093,118761685852262),(1094,1333092430890999816),(1098,563003834994483220),(1099,71333560125763489614766213),(1100,6899906537418279641241),(1102,1531292598890307604),(1104,10330613578273650876441),(1105,991277),(1106,1657456061760274480),(1107,9408960992109137420441),(1109,841829150948890830025529663494),(1111,117659959255191),(1113,109959485259848),(1114,881440511606334446954646470662),(1121,9335047916674335113280),(1122,1711436584387452957),(1123,163421989087109479419942584324),(1124,3984721924644394926092),(1125,262470492258837264976979705860),(1126,136354073247864),(1128,562996687564922909),(1133,1333090231464960005),(1137,524947027560104881789715423261),(1138,23892697156),(1142,1139515171880034461),(1144,97318390276254),(1145,7121289990349184696464),(1146,824254399589310608),(1147,1441205211434917913),(1152,175926223028269),(1153,991252),(1154,1612345298024587311),(1155,4612172460518357205021),(1156,47834460659732),(1157,855784545856987238),(1158,3416373),(1159,991291),(1161,1657368647565705263),(1162,68727665008748),(1163,208915598770235),(1164,3449141),(1166,3416405),(1167,3547457),(1168,20669980692),(1169,2523195),(1170,3481957),(1171,169881795051588),(1172,1007724),(1173,25942680000359466078481550488527759928556655788036),(1174,4462655056206437877886798097711188),(1175,292760366809874440),(1176,544971293200719897),(1177,70125113998057619821199513),(1178,3383655),(1179,1441205211434917917),(1181,3416445),(1182,56630553681975),(1183,869298094726373546),(1184,12483739699),(1185,1788098381285998596),(1186,20670013460),(1187,3514709),(1188,23893278765),(1189,563009333223710740),(1191,1531332185201221714),(1192,544971293200875552),(1193,2531449),(1194,27986919469),(1197,2793781),(1198,7121298997547499782302),(1199,17114341559),(1200,33550016045297714216435718),(1201,1121523864054464608),(1202,3547445),(1203,120960977461407),(1204,100065961246871),(1206,3448953),(1207,12986944728738130567197),(1208,783714856452989024),(1209,91817341485097),(1210,139654955802649),(1211,8818408463377465000094),(1212,4612172457769041264672),(1213,2089023),(1214,1121506820483260512),(1215,680079281820721172),(1217,3449189),(1218,2081020),(1219,833258850064728128),(1220,977391630326628436),(1223,169341703635068),(1224,14832083065),(1226,900819986736922649),(1227,544982289659494420),(1228,1139532215987470420),(1229,116560715784276),(1230,14020088513050138288157),(1231,208927879831597),(1232,1711436585125978141),(1233,1531271707766587412),(1234,70125667485961969869062276),(1235,17114341563),(1236,70124486732195721007661188),(1238,3416421),(1242,4612235516958776598540),(1243,136903627710566),(1246,828762948092846230),(1248,136903627685984),(1251,614076597166954547014389727384),(1252,828762947891437715),(1253,170428463505446),(1254,1531277205324800020),(1255,119695462494940364083109894),(1257,53880633573396),(1258,2150175607069896720337866078683142),(1259,1144003376331301013),(1260,56629412642836),(1261,66524815761425),(1263,20670095365),(1264,9335038892430503157900),(1265,5704810515),(1269,3449173),(1270,1878060424416108612),(1271,66524815949856),(1272,76775977073485099114864680),(1274,11806208973589176516640),(1275,35737349390356),(1278,8120623124),(1280,486439342995742740),(1281,22884532244),(1282,103366643630143),(1284,136902687924377),(1287,1657464855974109232),(1289,14021128846213328371780),(1292,1148521271623278762),(1293,1148520721666203798),(1294,1788098381286187014),(1297,4103740028798614549435940980697005221845450756),(1303,846779546565075101),(1305,208915598516253),(1307,855787295844180131),(1308,58337459977440638203617416),(1311,2924594),(1312,6577225783),(1315,1540282755446382614),(1317,563017030878773268),(1318,1657384041869320233),(1321,23891640423),(1327,118761685508249),(1328,8389607545),(1331,14647097638431291236358),(1332,869298094726373530),(1333,3383639),(1334,20670226457),(1336,991282),(1342,170436516528135),(1343,8120582164),(1344,107601334714202364922921058),(1346,3514649),(1347,119859250946199),(1348,12483649703),(1349,1396148323769245737),(1350,855785096552456355),(1352,1531270608053674009),(1353,8117414157133615824917),(1356,436889298781052953),(1358,1121500773102174361),(1360,1531271707766628372),(1361,175926222856224),(1362,1603468390025429012),(1363,12544222866020493402132),(1364,1531277205324767261),(1365,195720318197833),(1366,93393098625440303915671572),(1369,138555109081197),(1372,23891640387),(1374,436899745752399889),(1375,544986138285875220),(1376,65288746528717261757423752),(1379,2547833),(1380,544988885588221981),(1382,66524815925280),(1383,436895897998598173),(1386,11437373172956055093273),(1387,23891779687),(1388,563017030879019056),(1390,229254349103124),(1391,207264116547604),(1393,2523191),(1394,102262634897459),(1397,23893278828),(1399,9187383881097264046233),(1400,3984938120519206117396),(1401,8389492828),(1402,414377900465676308),(1405,563003285574426653),(1406,8389599291),(1407,17047724116),(1408,169328750338073),(1409,170427993604118),(1410,17047724152),(1411,208915598630997),(1413,292768064330842144),(1414,1121502422839517334),(1418,9334921800491069710505),(1420,17114292407),(1425,8389599324),(1426,12618036868861838139465),(1427,563016480384589849),(1431,1540278907021344790),(1432,68727597793372),(1434,544987237797503046),(1440,792346913925993517147199242249),(1441,1148518520494489624),(1444,954853841182040210),(1445,1531274456680013844),(1447,991287),(1448,118789505977485336154120198),(1450,7121289985950198530201),(1451,869298092913451057),(1452,463042169349179571497212215443),(1453,6789181034780523896965),(1455,66526158184473),(1458,1657464863356223536),(1459,68727597604893),(1460,140203706032315),(1461,66526158184477),(1462,66526158143513),(1466,3547191),(1467,855787295844049043),(1468,391859900986613785),(1469,8120655892),(1470,23891640371),(1472,175928370536465),(1477,196819964190758),(1479,116558433329173),(1480,138555176222804),(1481,9298280528768270303304),(1482,1441187619047579689),(1483,65288783422205408773832849),(1484,195718774595629),(1485,175926223028265),(1487,101167352037535),(1488,13135613054937746481172),(1490,11068532857727250309137),(1491,1333088032240377861),(1492,1333105625097642009),(1493,8117414157133615890445),(1494,139102986403949),(1495,1135028610454421532),(1496,202324166148144),(1501,1657464863356452912),(1504,995415928467324956),(1505,107602958207840231500087394),(1506,12544222866021097381913),(1508,3984938116670110089284),(1509,463909248217456660),(1510,153933305774087),(1516,1531277205727518740),(1517,1441205211435032607),(1518,2916459),(1519,954848343355465860),(1520,136352395354232),(1521,136352394838070),(1522,9924807708507631837218),(1523,169330495414297),(1525,139099496185896),(1527,92367299215400),(1529,227057338966066),(1531,1441187618846269481),(1532,186922681524244),(1533,1585320401457291341),(1536,1333100127539552297),(1538,544971293200818208),(1543,1441205211435089949),(1544,76169853763091007347597436),(1545,105564659392553),(1546,66526158217241),(1550,8120868889),(1551,138553096503420),(1553,963886881912307737),(1556,1333091880732401669),(1561,1135009372893569078),(1562,23891640355),(1563,186923151433795),(1565,1711436586065502285),(1568,229253878808581),(1574,162735170379817),(1575,1585320401322631191),(1578,8560230603689764896913),(1579,68722698297352),(1583,195721459195949),(1584,169882935853115),(1586,68725986992201),(1588,209464347951184),(1589,8389607527),(1590,68727664820269),(1591,563017031013466160),(1595,463921344858964041),(1596,382840056878145558),(1598,1333105624896315417),(1599,436896998315450393),(1600,103366736637258796590440470),(1602,7121289990348245041297),(1604,128106527785063),(1605,9297978736455878959163),(1606,29319919496391667547873300),(1607,202317521879085),(1608,3579051192005463244829),(1609,1657385142522028080),(1612,1540282755446382662),(1613,4381530368342877992108847482986632),(1615,13577299087541930426401),(1616,1585320401457192992),(1617,195721325019204),(1619,7969822186295729070103),(1620,980554900165229981190756499462),(1628,1441205211434917905),(1629,2924599),(1630,23891779652),(1635,208915598680155),(1638,1121523864993865881),(1640,13578244930324090331184),(1647,68725986992153),(1650,1585320401456734217),(1654,1531271707766628381),(1655,23893278788),(1657,991331),(1659,136900472635432),(1660,8006715690937836839061),(1662,8560081976655388672039),(1663,119861130395734),(1664,175926222757905),(1665,8120868893),(1666,8121057383),(1667,8121057331),(1668,66498963701488990584733843),(1669,13135613063733839429652),(1672,544986138285875229),(1675,1441292072853569568),(1678,9335119974267702583350),(1681,8560118007651766509701),(1682,1148519072331587753),(1689,37783433354947741056475161),(1690,436896998315409437),(1692,119860459274312),(1694,1531270608053674004),(1695,23891599405),(1696,1139540461855670429),(1697,842274297670394025),(1699,195719647010821),(1700,4381530368342878032642343640907921),(1701,56826413320329801267052684),(1703,292766415063269396),(1707,1139532215987372060),(1708,869299193969320086),(1709,208915598680141),(1710,986392784616775837),(1711,563000534915981332),(1712,1144053408404865052),(1714,169330495381529),(1715,4612122914324446814228),(1716,13135613063733839470612),(1718,37782916823594578735210516),(1719,169332911734804),(1720,2301972),(1721,1144051210186719272),(1722,391859901724811284),(1723,2629687),(1724,35738289102896),(1725,136903761911961),(1727,1135023662652006425),(1729,14499438107549868539908),(1730,562990088817287193),(1734,1396163717401862169),(1736,1139547059998924920),(1738,1139547059998621724),(1744,136353737048184),(1745,121510330343571),(1746,544987237797502998),(1749,117110874275904),(1751,9335169524311380041848),(1754,136904835653801),(1755,20670226451),(1756,13577299087540454170665),(1759,65288783381671362860032133),(1760,1148518521636069520),(1765,12617996332616565383199),(1767,175926222970927),(1769,175938973737005),(1770,119860458881048),(1771,71333560112250490971201669),(1774,139104864895060),(1779,1139532214645030940),(1782,8560226109437932511365),(1784,139102248345788),(1785,292758717542432788),(1787,729669461565677652),(1789,9297888682611179692156),(1791,188022797295623),(1792,2916419),(1796,20671611066),(1798,9297983254902872915992),(1801,61662227405362346151051288),(1802,1121524414817165481),(1803,1144051209113960601),(1804,574469468045000457171451945096),(1806,56629010030633),(1808,35738289102893),(1812,279253415413096470),(1815,990912326759809175),(1816,11437373172956323569689),(1817,74960153085638142573183096),(1818,195720318058547),(1820,20670226461),(1821,20670226437),(1822,1788098382561558534),(1824,1585320401322639377),(1829,11400511223751936237593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2182849 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac2a98e3304f1 0xb540de41d591fa 0x51c24688fd1b82 0x2a444781d510ee) (w 0x6ca0a3c02b1082 0x7540a3823b1392 0x23f419580ab1a4a 0x14c2055c0571056)) (q (w 0x18a463741478c1e 0x11d42e58aaa8367 0x139c307856d11ba 0x171444782d503fe) (w 0x51e0a388bd1082 0x23ec0a384251bb9 0x21dc16a88bd0366 0x51e42085c5111e))) (q (q (w 0xa2c183895b0a31 0x183c46e8b4901d2 0x6ce43b82f51016 0x1b9c2fb8c810765) (w 0x1b2448c8a6b0d0a 0xf9c2c142138d86 0x1afc4d6811d0dde 0x13c4392871f0dba)) (q (w 0x57454380eb02a6 0x3340f1819b11ba 0x36442b68213060e 0xb5445481b30306) (w 0x171443b82f5012e 0x26f408083711082 0x99405685ed18aa 0x168c2cc83fb00be)))) (q (q (q (w 0x176c1958a8d028e 0xac2558dc10b36 0x2a444788fd0466 0x61427f880a823b) (w 0x1db42d989b5019a 0x47447d836b0c52 0x168c13285ed015a 0x12ac2cd85db028e)) (q (w 0x17c04582d50056 0x171443b82f51b82 0x2a341b882331082 0x2a444788fd0656) (w 0x20c418e843a815b 0x12340de411d8b8a 0xb5408e88bd1312 0x474157815a823b))) (q (q (w 0x13f43a580cd123e 0xdc408080ad14a6 0xcac0158a8d137a 0x370402f887705aa) (w 0x1714054888f11fa 0x3fc46e40ad9082 0x13f418e80e9117a 0x7c440581ff0816)) (q (w 0xecc1d588bc81ff 0x242c2f683710b46 0x70c0ff80ff0476 0xb5401584ab0656) (w 0x223c47e8dc100be 0x9ac3eb40ff8152 0xa0414181d7039a 0x1afc4d683b30896))))) (q (q (q (q (w 0x1ce43b3875f123e 0x231a0a3c5c505aa 0x73406b826b04da 0x1afc1d983070502) (w 0x54c392891f12ca 0x168c4c48c550852 0x1f1c4548147117a 0x25c16a802b0656)) (q (w 0x223c47e8dc100be 0x8ec2e282f50152 0x149a0a3c90b06e2 0x127c279826f089e) (w 0x18bc52382810506 0xdac53586bf128e 0xacc3a0874b0e92 0x123455583e10306))) (q (q (w 0x136c45e88dd0a62 0x47448581470516 0x3fc0a8815b0202 0x1b0400b8029005a) (w 0x22a42e280ad0ec6 0xb5401584ab0656 0x15c42088770156 0x223c47e8dc100be)) (q (w 0x86a00bc82b0152 0x2ac00b800f000a 0x2ec46f6400f80ae 0x260c3c08761117a) (w 0x9542058d3f0b8a 0x9e40ea821d0476 0xcac16a80ab001e 0x223c47e802b0956)))) (q (q (q (w 0x15c420882b0152 0x5e0ec88fc801f 0x1b244a389251a15 0x5c44740298d96) (w 0x3e00787ed17c2 0x5e295853b1199 0x24da016c7471085 0xb202bc9190dce)) (q (w 0xd42016c8410c16 0x9e442240ab89ca 0x3fe2d18234815b 0x20ca08ec3750e7d) (w 0x2b20a3c02d121e 0x8bc0a340ad8476 0x20442b9802d0656 0xbe44ef872082a7))) (q (q (w 0xc046778aeb05ee 0x2b40a98844830b 0x2b6408832b028e 0x210a0a3c65d0059) (w 0xd1c41d81470c1e 0xa9423440ad815a 0x2a8c5cd81ab013a 0x248c609824f0492)) (q (w 0x1dec48f89650d6a 0xb4185879d0c2e 0x2b64af80ad106a 0x2112053c0a705bd) (w 0x253c0ad40ad815a 0x139404680610282 0x29c2f84141891a 0x6c12540a78be6)))))) (q (q (q (q (q (w 0xb40568756828f 0x2b671784bc805b 0x5440808ac70f55 0x25944d6818482a7) (w 0x1cfa0d9c77b0ee2 0x1d146808dcf06f6 0x39020dec965123e 0xdec18841d583be)) (q (w 0x8b41bc880083b3 0x7fe49a86cf120a 0x12ba109cb511241 0x26b4651421b93aa) (w 0x185c2e08771122a 0x1394100815a845b 0x8d611c87ea845f 0xc4a11cc2870f7d))) (q (q (w 0x131425e42418fca 0x94e5ec88508487 0x2c0a12ac00f10b9 0x122c42a4257843a) (w 0x97e057856c84bb 0x230a0f4c1e912e1 0x123c42842638a56 0x127a133c49f0922)) (q (w 0x77c32b42878a0a 0x36c184428b839a 0x1dc430d8b048533 0x1fc406d8303121a) (w 0x1f2440782f50006 0xabe05a895f10f6 0x31aa159cb010ef9 0xd9401642bf8c52)))) (q (q (q (w 0xb7e305880c85a7 0xb86487880b0246 0xba178c1d712f1 0x10b44d2842b0172) (w 0xbc628d82f0805f 0x7fe6e781ff0dc5 0x372a17cc3df0059 0xf8c2b543038a9e)) (q (w 0x307c27386868627 0xc5c29d86b8862f 0x6b41918548862f 0xc7617a8d348633) (w 0xd1e45080db1ae1 0x15aa1a8cc611245 0x14b418b436589ca 0xdf411589ca86df))) (q (q (w 0xdd63ba8b988457 0x4721bec0291289 0x257c3f8411d840a 0x7a40398a92840b) (w 0x1f4c5bd836909ce 0xe7c1cc87450fb6 0x1e443ef83710322 0x26b44a4802d0fe2)) (q (w 0x185c3bd89650ee2 0x1fc4322860b0fda 0x1fb2102c2050fba 0x13b21c1c60b169e) (w 0xe0c3ec438d890e 0x25cc13c4205840a 0x184c3ea833f05b2 0x17546eb87f10752))))) (q (q (q (q (w 0x28bc5bb8e130eca 0x28dc3f387130fa6 0xb43f8839906be 0x26b43bd89651292) (w 0x183c10286170ee2 0x1fc45a1890f0fb6 0xcfe2e28a4c84f3 0x14432b888d049d)) (q (w 0x3ac62043838cd2 0xeae1688c8e874b 0x1fb21d9c7070cad 0x9e613c83cd8c16) (w 0x1f4200ec5c50039 0x1b5435a8921028e 0x8a423d875312ca 0x564062815a828f))) (q (q (w 0x21240158816818b 0xf4e3c2802c8453 0xfc2148c2910059 0xaa44e543d9836a) (w 0x8e414943df854e 0x9ce139802c8473 0x5a42b5845508dd 0x11642b6416989b2)) (q (w 0x254c580425f84be 0xb3e02582ce8527 0xdaa1f6c5330111 0xd74016436b84fa) (w 0xd8e1b1802c86bb 0xb2175c2eb0059 0x85401642e985d2 0x85e10b802c842b)))) (q (q (q (w 0xdb21afc35f0059 0xa5c016436d84fa 0xfbe2ea802c852f 0xb203cc0790059) (w 0xda401642e785ce 0x9d613a802c86d3 0xb203ac0750059 0xa3c01642e385c6)) (q (w 0x1c6038802c851f 0x26a2039c0730059 0x11401643f184fa 0xfd651c802c808b) (w 0xb21fcc69d0059 0x118401643ff8e86 0x106e44c802c8813 0x9da1ebc3d70059))) (q (q (w 0x2c54016427784fa 0x108e691802c8843 0xb2213cb5b0059 0x28dc016417d82fa) (w 0x10ae386802c8853 0xb2216ca810059 0x168401641a98352 0x10ee5ac802c8863)) (q (w 0xb2207c40f0059 0x178c016443d912e 0x115e6d7802c888b 0xb2068c0d10059) (w 0x1c0401644618b16 0x11c629a802c88df 0xb2243c9c70059 0x10cc016426184c2))))))) (q (q (q (q (q (q (w 0x1226478802c8867 0xb2049c27d0125 0x24b4016427d9a12 0x128e3cb802c8917) (w 0xb216bc2d70059 0x3474016445d88ba 0x8e011802c895f 0xb20a1c1430059)) (q (w 0x22413e402d8062 0x2400587648063 0x38455240098022 0x15dc133400b87d2) (w 0x2a942c085c30892 0x2072008cbdd0b0a 0x3243ec408998ca 0x1282070c84910aa))) (q (q (w 0x2206ac49101aa 0xf43e640098026 0x21a009c0e31796 0x156463b4087891a) (w 0x123459284d90826 0x29ac1f083fd082a 0x16443a486ff0e82 0x1fbc06488de84cf)) (q (w 0xcbc70b86228943 0x76608781d88963 0x894127809d0cad 0x1b0c36789cb075a) (w 0x246437386c90cc2 0x1474509409d95c6 0x217a1d6c5cd07ce 0x12d63f788e9010e)))) (q (q (q (w 0xc1a232c0e308c9 0x1c5c4b289251c6a 0xc1a260c5cf0e36 0x2a443038603124e) (w 0x173c1f080e30982 0x135629583168983 0x38c29083f7094d 0xd746ae8008894f)) (q (w 0x139e7258d6489bf 0x2032275c513007d 0x24344aa44ed8e8e 0x13fe15e838689e7) (w 0x258a276c62f09d9 0x13b416f45278b3a 0xe2c17183c285bf 0xc9c16982f90a4a))) (q (q (w 0x29ac0a0804085c7 0x5063b8891d0ede 0x202a17cc2f714e1 0x135216fc2df169e) (w 0x18ac3da438b8c5e 0xb8617087f489ab 0x13b61658c9f0985 0x203a298cc4f0fc9)) (q (w 0xb7c3f982e11632 0x3fc08b82b485bf 0x33e207fc5a300c6 0xa744e541178656) (w 0xa6e1ef85f30536 0x1df2164c2c90461 0x38c443c42e19246 0x8c229ac7ef11d2))))) (q (q (q (q (w 0x31342de8c350d56 0x1dc435a89ad0c22 0x17cc30e85c50ef6 0xb444b68d050ec2) (w 0x7ec16f45538b8a 0x155e4ba889283f7 0x1f3c040c0810c39 0xb44035456f9162)) (q (w 0xc240748afe80d7 0x1dec4b2856f11fe 0x75c6f9456f8c2e 0x15bc58289848ae3) (w 0x15d630589848adf 0x154c0118c1510f5 0xb7c47e860f11c2 0x224c2ba874711fe))) (q (q (w 0x224a011c7f10ade 0x179443d455385c6 0xc9c2a989230c22 0x1dec4b286b50046) (w 0x23f43a388ff0c2e 0x8e43088930aea 0x9241528d830515 0xedc1808db71c76)) (q (w 0x247c4b286b51736 0x183c4c24553859a 0xbdc32783828aeb 0x1ebc65c81cd0296) (w 0xa344d683011b6e 0x1dc448f89650d6a 0x185c67989ef0ef6 0x15d44708b0505b2)))) (q (q (q (w 0x261409588b10f9e 0x56a146c56f0046 0x23822b7c32f1c2e 0xa343f880c90aea) (w 0x38c6b640238046 0x238446084b90b82 0x2184196860d12fa 0x292a146c023105e)) (q (w 0x23fa2bac6070bfe 0x3e42b7428d851a 0xe1c089870b00b6 0x21ec4708d430836) (w 0x209c2b9889515e2 0x184c05485a51ae6 0xcb42e085750196 0x188c011882f10c2))) (q (q (w 0x8c417832d09b2 0x169431140a990c2 0x23d207cc4d9065a 0xe1c0ad815500be) (w 0x350c15f887a8227 0x3e405480cd0226 0xcb414687f109b2 0x23fc011882f10c2)) (q (w 0x3e629c82de8153 0x23f40aac65d11fd 0xa3630580a98152 0xafe14688a311f9) (w 0x3a416f8d610855 0x2b040a0441b819a 0x2a8446084e500c6 0x18643b8891d0836)))))) (q (q (q (q (q (w 0x1fc419580cb070e 0x224c14688fd0192 0xfe4011882f016a 0xafc054886106be) (w 0x238430780a8816b 0x3a05ace09016a 0x24343b886170c16 0x2a40118861016a)) (q (w 0x2d614e84688153 0x8c41782af10c1 0x1c2c31d843c8197 0x275c244811f07fe) (w 0x6a45178d43008a 0x26b44a483690656 0x18643bd89650ee2 0x183c470871305be))) (q (q (w 0x182c47e80a910c2 0x25947048023105e 0x182c47e86190ef6 0x47c2ab87f0823f) (w 0x267c1b140cb8196 0xb7c4b2893b087e 0x1864593877b0ee2 0x20bc00187f111fa)) (q (w 0x23fc054802310c2 0x1834021411f8196 0x218441780030fe2 0x32c47f80a90046) (w 0x18340074043823e 0x47c0658154823f 0x12c208fc02310c2 0x32c47f80a913e2)))) (q (q (q (w 0x47c47080c90fe2 0x8c43080431126 0x8c38a88fc8047 0x32c47f811f11c2) (w 0x2f6c27c40238152 0x24742db80108087 0x25943258771135a 0x2a617986170ef6)) (q (w 0x3fa011cb4f0045 0x6a416f40cb89a6 0x23fc0118b0481ff 0x47e271856a8047) (w 0x8a014c3e10051 0xd8c16f40238e8e 0x34607d80d082ab 0x28cc34a837b0f89))) (q (q (w 0xa3637387871b9e 0x2e4207bc0f705bd 0xb4c1e542af8c16 0x3146a442bf85ce) (w 0x1464474441b80be 0x10ae074891d10b6 0xf4a0fac1f505bd 0x10e435b43d3866a)) (q (w 0x180c4a38d3c887f 0xf8418389d30d96 0x6460c880228963 0x200a2abca1b0045) (w 0x368c01843fd87fa 0x3f607e88168063 0x22641680891045 0x20b207ec0fd111d))))) (q (q (q (q (w 0x1ecc011456f95ae 0x122410b82908aeb 0x15e632180228523 0x20b22bdc6450045) (w 0x60c1b74583849e 0x4a6269812886df 0x17821abc90d06ad 0x1fc051838106a6)) (q (w 0x1a8c36f875903c2 0x268432a84390a26 0x18e430485c7160e 0x6ac3af85c90b72) (w 0xd5c37283af076e 0x28e16a87910fbe 0xedc2e4809b0505 0x1afc16a83570dca))) (q (q (w 0x28c3c687df0f22 0x26c33f84f88137 0xedc0d5875f0b92 0xb541ab86e5075e) (w 0x38ec3ef87911286 0x1fbc051878d12ca 0x14ac29d8cfe8137 0x6ae4cd88dc8147)) (q (w 0x26640518d111199 0x18bc281852b062e 0xd1413581488147 0x8045aa41498686) (w 0xc5e2678a5e83c3 0x145a1abc94114e1 0x10fa1c0c387099e 0xd0c1a2827102c6)))) (q (q (q (w 0x69c3a2878c82c7 0x69e1798373122e 0x2572138c00d0fcd 0x128444844398666) (w 0x12864bd8022887f 0xb7a269c5a70045 0x14cc16f436f86de 0xb7c1b1819c8a2f)) (q (w 0x8be193822e86c7 0x162e3db82c70e61 0x8a2c6c1a305bd 0x2eec011458f8732) (w 0x357416f45918ebe 0x169e339806c8b43 0x16ae28c8aa90775 0x8a00ec2d90039))) (q (q (w 0x269c01145b396d2 0x10f6244843c8b6f 0x122e437835d0915 0x16fe31482f517e5) (w 0x11a22e3c3ef1a81 0x1dec4b289db15c6 0x17261a087b90c3a 0x1e40d680b708b9)) (q (w 0xfb4020848b16ee 0x140c16f834f09be 0x33406d87c307f2 0x6d40c988550ac6) (w 0xd0409581a506f6 0x8c1b8842903ba 0x10f439740b786be 0x28bc41185b516ee)))))))) (q (q (q (q (q (q (q (w 0x215412485f305be 0x130c15282a90e32 0x10a405b85c90596 0x247c0ee835f06e2) (w 0x1a143bd86b50cca 0x18743bc873b0eee 0x1dec48f81dd0762 0x2de46f899b0c3a)) (q (w 0x7e403989e10f1d 0x2543a282df0b8e 0x185c3bd857b06e2 0x1ee44cd835f016e) (w 0x197446f80231136 0x23743a382ae816f 0x8a05bc0b703f3 0x118439743f98c82))) (q (q (w 0x2724045805f084e 0x109e195823b1b82 0x109c214cb4f10a9 0x2dc3f381f90046) (w 0x8c35081aa884f 0x124a214c4290c26 0xba421187bb083a 0x50c01982590f52)) (q (w 0x37dc02d821700ea 0x12220a1c32b0e5e 0x8541198633173e 0xd7c37842158656) (w 0x237c680829f10de 0x1dc448f893b070a 0x226c3dc86170ef6 0x8540a182df0046)))) (q (q (q (w 0x184c0118b4f10aa 0x1f9c0fc84270852 0x4441804143816e 0x300423441118612) (w 0x74c0e386b50e8a 0x185c5a789ef0ef6 0xb6444d87b90682 0x208c0fc86130356)) (q (w 0x9cc50c41438286 0x1ea403b878e8357 0x1cbc6fb83ed0356 0xda44cd82d70352) (w 0x237a03bc7e70046 0x50c16f80770e8e 0x228c03bc0b703f2 0x1dc41388de816f))) (q (q (w 0x1de05b88dd0c16 0x8a05bc35d05bd 0xac12641439632 0x1c5403b41c7965e) (w 0x10404a88ec83a7 0x8560d5802283f3 0x12240388217052d 0x283c60242598116)) (q (w 0x1e7c489846884e7 0x2e040da855d169e 0x247c4808acd05aa 0x18643bb86850ef6) (w 0x36fc094884e853f 0x15419d87af02a2 0x1ea46a584af04b2 0x3d403a840f03f2))))) (q (q (q (q (w 0xd416b87510356 0x212c42380e10f3e 0x13b201ac2df06d2 0x43433d412987be) (w 0x35c282855502d6 0x1a5c109872d0922 0x13e432b86770ca2 0x1274490416b85e6)) (q (w 0x192c094816b03aa 0x259448f87130152 0x1cec3b8891d0ef6 0xf643bb86850ef2) (w 0xbcc30c876f0d9e 0xffc0fc40a980ee 0x219406685030356 0x2a43ef8bf9186e))) (q (q (w 0xda401a82f314fa 0x3241d482f9053e 0x1dbc367871305be 0x243c30c8771123a) (w 0x2a603b86130046 0x219406685030861 0x1c12094cbf9186e 0x2d942c382d91216)) (q (w 0xe6438182d701ea 0x5ae21887c30352 0xed20fcc2d904e5 0xb7445a4213941e) (w 0xac2a782130596 0x15640b581f9102a 0x140c28285110ab6 0x1a144d6877b123e)))) (q (q (q (w 0x9e409483690eee 0x1dc448e80230192 0x1dc38982df0c32 0xb2c71e84f882d7) (w 0x123c27b817a83f3 0x5ee32b87310c9e 0x159c0e681f919a1 0x1a143bd8965123e)) (q (w 0x1c4c16f81290eee 0x24743bc873b03aa 0x5ea0fcc6190ee2 0x49a0bdc8b5086e) (w 0x49e30c877b123e 0x49c0bd82cb1a2d 0x259448f876f0c96 0x75409489ad0ef6))) (q (q (w 0x247429787790e76 0x11dc2ae86190ee2 0x1c4c16f816b03f2 0x8c05480c904f2) (w 0x27ba093c077121e 0x127c1f487fb074e 0x7e42ae81270c0e 0x1de439d877b123e)) (q (w 0x8c06482790252 0xb7c30c8771123a 0x2a40b580770e26 0xf40e34127921e) (w 0xaa464f416b8072 0xb545c081b508d2 0x5ac0938901159a 0x1ad448f876f14d6)))))) (q (q (q (q (q (w 0x18643bb86850ef6 0x2a413c830b121e 0xcea054c0770192 0x6640a9834b0522) (w 0x1ea403a805510be 0xdc404a839d0732 0x19140d58dfb0ed6 0x184c1ae81a905ae)) (q (w 0x21e40118dd3012b 0xea448780a90fde 0x1c4c16f81d30192 0x1dc30c877b123e) (w 0x286c0808da48153 0x154c416832b0056 0x2d3c491885f10f2 0x1fbc30c877b12ca))) (q (q (w 0x49e45687cb0192 0xb7c4c780950045 0x18643bd89650e26 0x8c09380c90fde) (w 0x1dc0e980a90752 0xe5c3d4843a812b 0x49e1ae8b77072a 0x77c14582a308a1)) (q (w 0x19d416189ef075e 0xc0417b87fb0c9e 0x1afc48f871302a7 0x1dec4b28db71c76) (w 0x2eac13f417b8c32 0x70c43282a306c2 0xb344918cb908d2 0xac40c8b950ee6)))) (q (q (q (w 0x30dc59a80cd0a06 0xb7c0bd83d117f2 0x1afc4b2891f0e26 0x18643b8891d0ef6) (w 0x5ee06482790616 0x37fc015814f0f31 0x2b320a7c0370076 0x53c0bd81ab839a)) (q (w 0x1dec35a876f14d6 0x1dc06482790c32 0xb5c20b8430829f 0x294a0bdc8150352) (w 0xc0c20089510bde 0x1dbc535848d1932 0x32842b28771135a 0x73430c87790e76))) (q (q (w 0x93c1d28050838f 0x71c015817b05b2 0x380438386f50cd2 0x1dec35a89651246) (w 0x32413c8771135a 0x140c650850500fa 0x8c38982df0ac6 0x18643bc873b029e)) (q (w 0x2d4203ec1cd00ee 0x191c3ff8bd9043e 0xe0c333866f0e0e 0x93c67283a500a2) (w 0x247406482d90492 0x15a20e3c9ad17ba 0x2f641828aa514ce 0x35c224820e83a7))))) (q (q (q (q (w 0x18c0e980cd01d6 0x36940808a1b10d2 0x71c0bd832b0056 0x2fec0b58bdd0966) (w 0x26b435a876f14d6 0x4a403e87790e76 0x9e43bd89651246 0x24740a780230192)) (q (w 0x1c4c16f86190ee2 0x1c3c0a8417b80ee 0xcac0158da50202 0x193c10f864682a3) (w 0x93c02886690cce 0x5ac23c82d90492 0x1ad43b78a6b0192 0x54441086190ef6))) (q (q (w 0x2b740e180cd01d6 0x158c052855f0a5e 0x5ec28185470a66 0x53c03e89230252) (w 0x1c4c16f80c904f2 0x1dc448e877b12ca 0x2a430c87790e76 0x1f603b80950046)) (q (w 0x212c3cf81ab02a5 0x1c4c71d8db715c6 0x1dec35f8965123e 0x2b8c01a40a58c32) (w 0x1c4c1d48923014a 0x18643b8877b12ca 0x1dc30980950046 0x2c0c3cf403580fa)))) (q (q (q (w 0x240201cc0390076 0x46a03ecd770942 0x261c49984d703d6 0x12ac20680630776) (w 0x3740e8818a814b 0x46e4af80228153 0x6240c5806902c1 0x39406988508253)) (q (w 0x356c663858a829f 0x3ec079876a82a3 0x307c0be80d082a7 0x1dac03a81210696) (w 0xc60d481530062 0x11540be845b0065 0x1f0c1cc80551822 0x1d401180450862))) (q (q (w 0x6a46fd81270ed6 0x12b4201404585be 0x81401a87ec80ab 0xc8a068c0770192) (w 0x6a423780f301f6 0x2f3404f846881e7 0x1dec33281390326 0x186414e82f505e6)) (q (w 0x73c06d893114fe 0x3243078076813f 0x73c04f89ee8243 0x2c4018834c813f) (w 0x5c40d182070172 0x2ebc26f844500f2 0x21e4184835d019a 0x32403b812b0752))))))) (q (q (q (q (q (q (w 0x14a40f4403185be 0x54c13e876b08e2 0x21e41ae81a901e6 0x32403b8539121e) (w 0x8c090809f05be 0x197401840b18cba 0xdc44b282c10242 0x18643bd891f0762)) (q (w 0x259449181dd13de 0x27c05886190ef6 0x183447d40319146 0xc40648077013f) (w 0x16e45ed81508063 0x4843a380308163 0x10e6e780428063 0x246433183cf0519))) (q (q (w 0x2e629080e907ba 0x221a051c3e30145 0x2bc22c407780ee 0x486453802281e7) (w 0x4a093c48f050d 0xf3c465401390ea 0x44e19581128273 0x118a054c5150151)) (q (w 0x18401741518192 0x1860648464805f 0x5fa09acbcd0269 0x180c32c415397f2) (w 0x5061c3814082d7 0x8a0bdc20d0aa1 0xe24011417d871e 0x62e1d0802282ff)))) (q (q (q (w 0x8a0d1c39f0045 0xe4c01141a98722 0x8e1ce80228357 0xb7a0bac17505bd) (w 0x5c416f417782ee 0x5ce0b982de82e3 0xb7a0bcc17905bd 0x150c16f41c78a8e)) (q (w 0x1e603c82de839f 0xb7a077c0ef05bd 0xd6416f41d586ce 0x77e1b082de83bb) (w 0xb7a0f4c1f305bd 0x7dc16f41eb83e2 0x65e0cb82de83e3 0xb7a07dc0fb05bd))) (q (q (w 0x1d416f40f581ea 0x1ce03982de80eb 0xb7a0f3c1e705bd 0x14b416f41e583ca) (w 0x7de29e82de83e7 0xb7a0fcc36905bd 0x66c16f419d833a 0x67e0cf82de8337)) (q (w 0xdb20ccc19905bd 0x176c1fc41838306 0x15ea106c5f1040f 0x68c020420f8316) (w 0x3bc39e42138122 0x20c2bd421f81ea 0x128456a408387f2 0x9e60f5804084e7))))) (q (q (q (q (w 0x133413ece150c45 0xa1e305889084ff 0x4d2146cdb51381 0x64e23687ab0326) (w 0x15fc38381070ff1 0x251c492889d14a6 0x1b0c36586c914d6 0x56a083c87501c6)) (q (w 0x15e202ec05d01ea 0xa7670e85db06e2 0x21fa143c747050d 0x183403b429f83be) (w 0xb0e30780768547 0xd3216bc58f0af1 0xb7e2c782d70b0e 0xba607b80f90951))) (q (q (w 0x192217cca3f0b09 0x1cc0cf43238202 0x46409d8460833f 0x218c4398daa8277) (w 0x8cc195831b0b1e 0xd06143888f0b12 0x8cc1a0813b063d 0x60209dc32b0b12)) (q (w 0x6060cc82970432 0x86619881e90795 0x3a4119ca03154d 0x260048884863f) (w 0xd060d581a90081 0x25941a5c98315d5 0xd2a1acc78d0f0e 0x63c42f434b9232)))) (q (q (q (w 0x63e17a82f310f2 0x14921aec4c911d1 0x5f41e44235846a 0xd9e4a982e086c3) (w 0x16602c84830179 0x35fc07d85450b19 0x1dac60f8059117e 0x3fc534817502f2)) (q (w 0x5f41e083270fde 0xa5a02cc07305d6 0x1c422f8455004a 0x1c60d28124804b) (w 0x291a07dcc8b10f1 0x7ac10941258a96 0x15e21b4c15b0372 0x1cc020436d82fa))) (q (q (w 0x2dc0b8834e8707 0x9dc18d40238046 0x9de0d1831a82e3 0x32121c2c2ed0681) (w 0xbac1a043898406 0x23ca1c8c3cb071f 0x10cc0f381f107ae 0x12c17e82408727)) (q (w 0x73c03c858c8483 0x4be097824080f3 0x21da0e7c3f71695 0xd042bd42418b6e) (w 0x3342c6807305fb 0xd041e34395957e 0x16340a684bc872f 0xf5c03981010796)))))) (q (q (q (q (q (w 0xdc44b383410f56 0x288a0a6c1e90af6 0x38c0e7439985a2 0x1c13d8290839f) (w 0x9ee0bf85a0800f 0xe7628089690c91 0xe7e2c680cd16f5 0x242a1d0c60f0069)) (q (w 0x7d41b241318262 0x18b439843a78716 0xed607c856a875f 0x2e5c04843c188d6) (w 0xe3c1e243d18656 0x5540f483350796 0x9413a8318871f 0x5e40ba85490812))) (q (q (w 0x96039858d0332 0x6660aa83290725 0x79402080b70429 0x7741a6427583d6) (w 0x7741e2431982fe 0x15aa0eec1fb02fe 0x68c1e843df89b2 0x7d407b84db0226)) (q (w 0x40410e83fc87a3 0xf8e2c785570636 0x322429f8197045d 0x1042ca80bb0166) (w 0x24c1e2831b0562 0x7a41b0817d06da 0x2702059c4d90c46 0x59c64483f90b26)))) (q (q (q (w 0x5bc17e422f866a 0xac62c7831a82df 0xed217ec33312f9 0xe0a1dac4d903ea) (w 0xe0e2c682150046 0xfb610a80230081 0xf846b488ab0af9 0xff6143888e87ef)) (q (w 0x104039836f0b19 0x2dc10a8023019a 0xbd44b288770612 0xf8455582f90e96) (w 0x18fc1ef88fa87ff 0x22cc1ff85b506de 0xdbc2b543df83ea 0x7e447d84d907ff))) (q (q (w 0xffa1efc1f507be 0xf7e0fa83df09ca 0xf7c03b83b51b41 0x2a7442f43b58e8e) (w 0x66c0ef834911f6 0x33443b821d0b1a 0x2b8c18489230c22 0x22ca0cdc9650d6a)) (q (w 0x1940cd874b1732 0x17141a586bb0506 0x1960fa836f059a 0x217c06680470511) (w 0x1ad45718309049e 0x15aa0cdc2cd12ca 0xd261b7828983ea 0x131a032c06509ca))))) (q (q (q (q (w 0x183c47d819b0b8a 0x1dc26d82e907b6 0x1d1c1da81f500ca 0x1963a38bef07fa) (w 0x15ac41484e51101 0x18fc30785b500ee 0x7d4448838b03f2 0xdbe16c88828337)) (q (w 0x1d1c032819b0256 0x1394079839e8337 0x5e42b5856d102a 0x18fc1f788210a02) (w 0x66c416838b03f2 0x66e032874703ea 0x1960cd88a300c9 0x10fa0cac2070329))) (q (q (w 0x1d1c3f7419b8e8e 0x8121cfc3fd0062 0x1941fe839f0062 0xed6448865d073f) (w 0x1dc1efcd0716d9 0x7e431f860f0b6a 0x1943ee83b50716 0x8140cd43b5873e)) (q (w 0xdba0cdc4970192 0x8143f7436f8062 0xe7c1b783b48813 0x1f521b7c39f1146) (w 0x1941b788170062 0x21f43d3808080cb 0x13fc2bd408187fa 0x13941b7c3f90ad6)))) (q (q (q (w 0xff407487831102 0x20444882c304c6 0x81406d890284c7 0xff4040889104c6) (w 0x1fc050818c8103 0x1fe334875500a2 0xd52040c08100c9 0x24220b8c58f02e2)) (q (w 0x63647388bd01d2 0x98e474860b11cd 0x15ec38383710139 0xbcc0ec8c1f09e2) (w 0x182c16c803910be 0xf6c1e7842f0902 0x1b2c4a380e9094a 0x249436186cf091a))) (q (q (w 0x198416c824f008e 0x12da1aace390d92 0x2740af8401061a 0x54417981d90dea) (w 0x1234456885f0e0e 0x182c5ee82d90072 0x1b3c1aa850d0a3e 0x2a8449286c314d6)) (q (w 0x924365894701d2 0x38e4364866105b2 0x22bc50287aa813b 0x8541c381590202) (w 0x329c4fa415186be 0xcec0a8877d1a9e 0x11c04e88fb10ba 0x246437382d9049e))))))))) (q (q (q (q (q (q (q (q (w 0x2a8436186cf1166 0x1b2c4a380e904c6 0x54671c86c90cc2 0xf6c0d184410081) (w 0x8742c0831b173e 0x9242b9840b008e 0x188c16c859d049e 0x62c020415f865e)) (q (w 0xfe42bd80ab09a6 0x102c25f8bc28317 0x93c023818b0ae6 0x544459815f05b2) (w 0x198449282631542 0x1b2c4a380e90d92 0x54604080651c72 0xbe45d2814509f1))) (q (q (w 0x171417981d9044a 0x1b3c064884f028b 0x3a455086bd0d86 0xdc12486cb128e) (w 0x1b2433082cd049e 0x51442e415f9c72 0x1b3c064815f013a 0x3a455086bd0d86)) (q (w 0xdc12486cb128e 0x1b2433082cd049e 0x19b4028409d9c72 0x8c41f486a9028b) (w 0x2e9461a85850542 0xc2c69f85c50f5a 0xb341278249013a 0x2a8435e80c902a2)))) (q (q (q (w 0x1b24330892504c6 0x38e4365894701d2 0x63204ec08100ca 0x19404e84d909ca) (w 0x2746818076813b 0x27603b80650e8e 0x180c252850306dd 0x3a426783e10b02)) (q (w 0x1b2449286cb128e 0x14ac69c41519c72 0x54445f836f0a76 0xc5c0204151899e) (w 0x2ac1fc857b057a 0x2743a3806502a2 0x5c172409d80ee 0x139426983870082))) (q (q (w 0x57e00b836e82a3 0x66a0c5c8bd09ca 0x2760408077013a 0x27a0c6c0d30185) (w 0x2743a3819b8c1e 0x27bc1528838842b 0x22b43a28a1d0492 0x1dec35a896505b2)) (q (w 0x1ad4126860f0c2e 0x27403286170ef6 0x20610a80810e8e 0x1bb404ec5c10019) (w 0x856151808100ca 0x1dec126c4a10e89 0x1e6440c80650c2e 0x20410a882b102e))))) (q (q (q (q (w 0x206306882a80cb 0x9da10ac65d07f9 0x8ec08b4237846e 0x139407983a30b1a) (w 0x15b40bc81bf09a6 0x20c1fc857b0ad6 0x7d431f85d10a02 0xff2079c1f90716)) (q (w 0x194079811796d6 0x5020dfc2151122 0x2361958213011a 0x18c04681bb1581) (w 0x186c1f0888109ca 0x2124114848d132e 0x91407980e9037e 0x85444883fd00ca))) (q (q (w 0x18fc2da8d6e81e7 0x38c1fe81f90716 0x50c08b80e08283 0x1dec4b281410566) (w 0x1dc07987dd0c36 0x183c10a889107fa 0x642070c2151122 0x3ce440857b0156)) (q (w 0x14da08bcb4f07f9 0x45c42441418382 0x171441480f28323 0x1dc07083fd0322) (w 0x166c15c83a281e7 0xe2c14441bf8af2 0x44c0d1857a8383 0x3cc26d81910276)))) (q (q (q (w 0x209c44840f380ca 0xf7a09dc60f01c2 0x3841fe80770b8a 0x38609d80f30fba) (w 0x188c45982670b49 0x23ec19b84d91412 0x59a079c74711d2 0x1d1c47d413b866e)) (q (w 0x64605b83ec82cf 0x19740d1cb4f10bd 0x110c25c40f381e6 0x8dc08980cd1412) (w 0x91400784d90656 0x8dc20a88b2846f 0x3c26c8a090972 0xac1958245046f))) (q (q (w 0x33ba13bc65d04c7 0x1dc44d688bf07c2 0xa2630c877b12ca 0x2b0406284610ed5) (w 0xcac272806300ba 0xa26131828903ea 0x1dec45687cb0499 0x9dc14482630c32)) (q (w 0x1022079c07701e6 0x3cc03b80c90e8e 0x9de146813a81e7 0xa260fa89910ad5) (w 0x133c14485211661 0x9dc0b380770b82 0x6f41a4428981e6 0x1f2c26786190ef6)))))) (q (q (q (q (q (w 0x12ac015885f115a 0x3cc13b81670512 0x3752144c06501c2 0x15d404281f303ee) (w 0x1f640d380b910ee 0x1fb426687910fbe 0x1dc06484090b82 0x2e4196827c8173)) (q (w 0x1dc06487ed099a 0x2e432e84088173 0x1dc064806501e6 0x213a05cc28901c2) (w 0x16941a9885704ce 0x59c19b8a090276 0x139464d853681e7 0x3cc03241a780c6))) (q (q (w 0xcac11b802a81e7 0x228c032824501e6 0x19413b816681e7 0x228c03b80b901e6) (w 0x32405c809b0172 0x15ea05cc0e100ee 0x5e40b983f912ee 0xfbc30588cd0a02)) (q (w 0x3ce0fc838b0c7e 0x3a44738d750315 0x98c079860b10ba 0x57a079c0c9040a) (w 0x182c079815f899e 0x215a079c0c9040a 0x97c2c64179969e 0x3340fc81f50716)))) (q (q (q (w 0x62e4278aa119da 0x62c272824d0381 0xe40bc8b4f1096 0x1dec3b886cf123a) (w 0x32410286170ede 0x28e29d80a282f3 0x1dc05c817901e5 0x1d120bcc06501c2)) (q (w 0x27f43bd879f1096 0xdc41c580e90c2e 0x5e4267857b06de 0x1dc07980c9040a) (w 0x5e603280b901c2 0x33407a87830dc1 0x67c230858d018e 0x84c046805f00e6))) (q (q (w 0x7e40fa838b041e 0x23601586190656 0x350c2c7813105ad 0x2340748b7b0efa) (w 0x81407981790656 0x2e407080770192 0xe9c102408d80ca 0x82c08688c6818f)) (q (w 0xdc418783110542 0x31c03480670af6 0xa041418b99117a 0x1b3c35e892503b2) (w 0x2b8c17986c30d92 0x22a416a85c50192 0x3c42e88e70f8e 0x1dc3058245011a))))) (q (q (q (q (w 0x31e05c806501c2 0xfe40a881bb0281 0x31a079c60b0af6 0x324102860b02be) (w 0x2e605c80e100ee 0x2e4046819501c1 0x2343068166811b 0x2d3c05cc08d0c1e)) (q (w 0x140c0db84a8818f 0x298459183db0c02 0x23426d80b9045a 0x44c08a85408263) (w 0x47443c8d430aae 0x1d146808371151a 0x185c3bd891f12ca 0xf4419588ad0f96))) (q (q (w 0x136c24b813110be 0x19406380b9011a 0x19743f7406581c2 0x38401880b900ca) (w 0x22f2032c08d0c1e 0xbe428183e106ca 0x23ec1798ab315e6 0x1940fd838f11ba)) (q (w 0xf8408f87e2811b 0x170457982f90a06 0x2343f787ed0fce 0x23603281fb05e6) (w 0x217405cc3270725 0x1f62063c155071e 0x23406387ed0332 0x1a34030408d80ca)))) (q (q (q (w 0x361441140e181c6 0xf1c16080e1116e 0x44e61181cb06e2 0x2f7409a810510a1) (w 0x2a2c1bf823d186a 0x14743678a85124a 0x209444f87bd0a16 0x252c36186cb0d92)) (q (w 0x17040718be701c2 0x41609f803e81c3 0x44c07088dd09c6 0x5542db88770752) (w 0x3862e0806503f6 0x133468583e11179 0x140c4a389250ad6 0x2f9c4a586cb0d92))) (q (q (w 0x1334082411381c6 0x5ba089c11311ba 0x384089811d8996 0x7ec2db88770b82) (w 0x2a2c09a40e180ca 0x1b3c542810b06fe 0x26dc36186cb11d2 0x35fc07188bf1242)) (q (w 0x20b447d88df0026 0xea42db887701c2 0x22f2070c08d00ca 0x44e4ca819910ea) (w 0x47e42a819911b9 0x26dc098c10710ad 0x147417c86b307d2 0x21dc4a089231296))))))) (q (q (q (q (q (q (w 0x1e7c42585b70b82 0x2f8c08980e30332 0x19404680e1023e 0x23ec0cc885e811b) (w 0x194070808d0227 0x1940fd83c0811b 0x1940fd82aa81c3 0xe44243411f81f2)) (q (w 0x554070811f067a 0x23408d806503f6 0xf8417c408d80ca 0xbcc3f387e301c3) (w 0x13642e78104823f 0x173c03281fb023e 0x15cc65d857e823f 0x4d62e78065050a))) (q (q (w 0x249438385bd00fd 0x142c62b83e90ec2 0xbfc17c834b0d92 0x1f9c571803f05a2) (w 0x103409a87d50fbe 0x47e17985cf023e 0xa1443b8375117d 0x102419a82ff03ba)) (q (w 0x19408f882d11be 0x19c4464411f811a 0xfa440e864d059e 0x198407184c10a16) (w 0x2bcc10885bd0b0a 0xc0436489250b9e 0x208c63e88b6826b 0x249455c8661026a)))) (q (q (q (w 0x4d62e783010d92 0x30d416782250325 0x1b3c2e7861111b6 0x19843658a850d86) (w 0xbcc18086c9124a 0xf640a9413f81c6 0x9cc41241418b7a 0xea409f856f136e)) (q (w 0x2ae436186cf00ca 0xbcc18086c9124a 0x229209fc08d0b9e 0x161416785ad08fe) (w 0x1acc16888db0b3a 0x4d4206813f1046 0x1b2433089250d0a 0xbcc04685cf0602))) (q (q (w 0x138c1ff413f823e 0x47c09f8d7f117e 0x22f208fc06503f6 0x1c1c03f40e181c2) (w 0xfc2de8c570a16 0x173c35982d1047a 0x1b24342892505e6 0x4fe20688a915c6)) (q (w 0x4fc27380e30281 0x38408e88e7091a 0x1b243678947124a 0x2b8c2e786c30d96) (w 0x47c41588fb11ba 0x47e046806505e6 0x1441ba831910ed 0x9a403686750cd6))))) (q (q (q (q (w 0xa0c14080990032 0xd2c4948c3b0d76 0xb442e7835918ae 0x1da403d88aa8033) (w 0x3ac24c850b0dde 0x1e1c4a28c3b0c6e 0x16fc4b286bf128e 0x1d043a587491306)) (q (w 0xb442e783e11732 0x2ca03dc62905ea 0x102442f80b3864e 0x2cc42a413f80ca) (w 0x204a0a0c0650fce 0x6403287d50166 0x234032813f0282 0x2df409a4019823e))) (q (q (w 0x8f409840b38b9e 0x188c194879f136e 0xeb405984e30b3a 0x24943c38ab918be) (w 0x173c53686c91232 0x21dc24d859c8167 0xca427181dd0c46 0x21d4059885f117e)) (q (w 0x6408f808d00ca 0x22dc24d85268167 0x315c0ee804f10ee 0x237c42a82d10652) (w 0x47c04680650166 0x13f436340b38032 0x77427188770c46 0x38c2608329103a)))) (q (q (q (w 0x2cc41688231026 0x47c04680650032 0x21dc03d88bc8033 0x1ee032832703ba) (w 0x10425f840b005d 0x46408a82ad0f26 0x139402e8d590636 0xc9c1b0807b023a)) (q (w 0x5f446e882b03f6 0xfa4083404180ca 0x1e1c47383ad1346 0x246408e8947124a) (w 0x29b445e86cb0d92 0x1043f682ef10ea 0x23ec46e885d0b9e 0x19400c88a90f8e))) (q (q (w 0xf0400cc11f011a 0x1fb2020c06503f6 0xa0a03dc0f90556 0xb3c46d82110fae) (w 0x2a2c1bf863705a2 0xcf40ee88770c52 0x24943c3807b0256 0x246436786610d7a)) (q (w 0xc2c57186c30d92 0x1f1c415806503f6 0x107c013407b8b9e 0xba429f843508a6) (w 0x7ec26d80f7064e 0xfac17c402781f2 0x1b433a86f30ff6 0x13c0248283089e)))))) (q (q (q (q (q (w 0xd2c62b86bb0096 0x1fb42e782d115e6 0x23ec03d885d004e 0x10441588a90f8e) (w 0x6424b808d00ca 0x58408680c28033 0x53c1f2881f11ae 0x143c43b88b7045e)) (q (w 0x16dc13882850c06 0x2f7461a8211001a 0x15fc57982f91572 0xbcc03285c115ae) (w 0x1b3c01c86c9124a 0x9e1858ae30d86 0x195c16d804b18ad 0x21dc33e8a8b06fe))) (q (q (w 0x2f7410885b70a1e 0x24942e08af31572 0x1b0c36780390d92 0x194013830b15c6) (w 0x1064a58240804f 0x208c2e0852101d2 0x972013c065004e 0x46c4094049813a)) (q (w 0x19401380488097 0x8bc6ba88e8804f 0x1f42024c065117e 0x103414285730296) (w 0x1f2c03287ef0092 0x249433086c30d9e 0x6407489210d92 0x12342fc4049905a)))) (q (q (q (w 0x22fc43b89b711d2 0x12400988750b6e 0x1f2c41680651242 0x217a024c01901d2) (w 0x237c024807b8236 0x9e00c8065004e 0x9c47d809d11b9 0x12630680278032)) (q (w 0x207c2cc810d04ad 0x1f1c45e85b1080e 0x804082408d91ce 0x136c55980650fda) (w 0x12447d80270fda 0x2ce024806517c6 0x90c16d80bf00e1 0x22f40468ba9103e))) (q (q (w 0xc2c09587c71152 0xdfc43b40719056 0x30a416082db0946 0x148c038840d0272) (w 0x2f7401f8c350a1e 0x22a424b8065197a 0x4ac185833d0f8e 0x249433086c30d9e)) (q (w 0xbcc35987090d92 0x9c00c8ab31056 0xfe02480b311f6 0x404085824311cd) (w 0x2ea4164824a80e3 0xb24614404f809e 0x1a940278139174e 0x161461a8bdd0cfa))))) (q (q (q (q (w 0x148c3648661124a 0x36c57983090a1e 0x2494529882b1152 0x2acc06d83090d92) (w 0x125c00c80b3007e 0x6602488fb004e 0xdc40bf8ae515a9 0x23ec4138018804f)) (q (w 0xfe5a780198092 0xd0c035826f0291 0xd2c49486db0d76 0x197400c40498b8a) (w 0xf5c08c8d58809f 0x8040be83270792 0x194027840910be 0x30cc530408d807e))) (q (q (w 0xfc032817f02fa 0x91c2c840b38032 0x23405985cf05a2 0x1ec01f80650096) (w 0x237a01fc065007e 0xc4400581010486 0x1b3c48e89ad0f2a 0x6843b7877111d2)) (q (w 0x21e404b82fb0c36 0x22b41b8817f0682 0x20b4032885f0af6 0x46c01f8019009e) (w 0x140c1b1400b80ca 0x18dc066815d030e 0x1b6449d8945068a 0x22f200cc629121a)))) (q (q (q (w 0x136c26c88dd11a2 0x106a01fc1a70836 0x129c0aa404f8662 0x235c1c488b907c2) (w 0x215c306833305fa 0x2b5442a407b91ce 0x250400c8d330da2 0xccc2e0838902aa)) (q (w 0xd0410183710c1a 0x660bf88770c52 0x2360d78375109d 0x23442a812d004d) (w 0x21dc1b8860d05fa 0xdd43f1402782fe 0x126c2d2813b0fce 0x1f62046c2fd02aa))) (q (q (w 0x1fa43f387e31aea 0x1834046803f171e 0x80c0d5827f05fa 0x21dc19983410712) (w 0x130445c408d82fe 0x18340aa802711ae 0xd041c4827f05fa 0x1ea013c08d0666)) (q (w 0xd04199827f0032 0xe240138183011a 0x660bf83330682 0x9e10184d9009d) (w 0x6608d80190af5 0xe6c0c1859707e9 0x4dc2f488dd0eba 0x18dc3c389eb1306)))))))) (q (q (q (q (q (q (w 0x3345598503032e 0x6a42678381010a 0xcc40bf88770c52 0x6ac26b81e100be) (w 0x641a080ab117a 0x55203dc0650016 0x1940bf887706ea 0x136c46e803f117a)) (q (w 0x784055807b009e 0x6400787ed0662 0x2c0d584d7048a 0x5fc43b83410406) (w 0xa8434c403f80ca 0xc3c1a1889d1876 0x1b4436b89470f0e 0x1b0c36589190212))) (q (q (w 0x2f9c63c86cd13c6 0x22a446e82ef07c2 0x4ac17d86290f8e 0x131407c8084809f) (w 0x25c08e88bd009e 0xa842dd8162809f 0x267461d8d5f0416 0x1e1c290830f0686)) (q (w 0x246446e86cf0dae 0x38a438480710d86 0x18a4454804f01b6 0x64122825505f6) (w 0x206c491404f90ee 0xfc02788e71b1a 0xdc40bf834110ee 0x914032801904aa)))) (q (q (q (w 0x23a00cc57b0016 0xfe1e283c303de 0x832027cafd0ef9 0x175c14b407188ea) (w 0x15b405e81f704b6 0x1ddc342807100e6 0x80c26b85c10c2e 0x6ac1a081550712)) (q (w 0x209c032800b0032 0x5fc027801880e3 0x662bd807100ca 0x5f41a080270969) (w 0xbf445f860d11be 0x9e47d833304fe 0xb9c1e482010969 0x13e17e88bf0666))) (q (q (w 0x22c0b480610fdd 0x7ec0ee843910ee 0x183446f82fd0f96 0x23ec199827f11d2) (w 0x237c42f804f0976 0x23a417e88bf0c1a 0x9c47d833304fe 0x2c00c81a30236)) (q (w 0x2e032811b00ca 0x2ac07080171759 0x182c42e88dd05f6 0x21dc1dc860f0682) (w 0x66032800b02fe 0x2c00c860b0679 0x15b46f885d88033 0x640bf8356804f))))) (q (q (q (q (w 0x19408d857b00ca 0x2141c6856c8033 0x21740e788dc809f 0xccc051406191ce) (w 0xccc1a083bf009e 0x13e2bd860f0662 0xe2c3be8293002d 0x5fc19882050666)) (q (w 0x2f7c2c640718af6 0xa41ee407b833e 0xa4c42e88dd117a 0x1c03d877d01b6) (w 0x15b42da84cb015e 0xefc038863f010a 0x5fc0d583410352 0xb4c307804f0af6))) (q (q (w 0xcc410283250666 0xa600580650032 0x19400c80710015 0x21745bc88dc8033) (w 0x18fa027c8a311ce 0xa41df8019004e 0x662bd80650016 0x19400c83b90af5)) (q (w 0x9e305800a8033 0x122014c38b0ad9 0x20ac45487c71282 0xdc41ab80718efa) (w 0xbac013809702fa 0x641e580bb0052 0x2c0bf83410406 0xfc2bc402980ca)))) (q (q (q (w 0x640328029007f 0xb4c01380708053 0x2c014835b03aa 0xd0404b817d06e2) (w 0x228c169402780ca 0x2c0328029004e 0xd0401f40278af6 0x3cc45e40298712)) (q (w 0x13f436489251732 0xfe30580e9128a 0xfc46e84db0625 0x1df410082bf0c16) (w 0x81411c802903aa 0x80445182be807f 0x64013803f040a 0x15aa01fc00b00ca))) (q (q (w 0xdd400b88bd0996 0xb4c305804f11ba 0xdc40ea835b0efa 0xa416988a30052) (w 0x9c08d803f0af6 0x183c032800b0032 0xef42bd400b8016 0x6401380290016)) (q (w 0x35e442f400b80ca 0x20b200bc74705b2 0x5e25080170e8e 0x20b42e084eb1025) (w 0x5e00b82868033 0x9e07e871307f9 0x1b9c3c38cb90161 0x22a43e38ae31232)))))) (q (q (q (q (w 0x25447d882b10ba 0x1dc0058017004e 0xa1c5b380fc802f 0x9e1fe80771122) (w 0x2bac3fd854b10d5 0x26b41d28a470602 0x1ab43578a6b121a 0x23a4080821d0492)) (q (w 0xce409085570636 0x23ec19788ad0f96 0x4040928e0c8053 0xdc432b83210e0e) (w 0x2e045fb8377043a 0x249437382491736 0x1b2448c8a6b0cc2 0xa42d7898f0d86))) (q (q (w 0x22b447d832f05b2 0x2c3a3843f0f96 0xd400b802700ee 0x1c12014c0270016) (w 0x45457d805d01fe 0xcbc0908557104a 0x174382403f89d2 0x45471c8d3f047e)) (q (w 0x163c2ab803f0636 0x25944c18923102a 0x13a431c878d0f0e 0x144c19780890b82) (w 0x3a01fc00b105a 0xa43ea803f006a 0x5c01380770016 0x2c00c8076802f)))) (q (q (q (w 0x6d44b782748033 0xb54165881508d2 0x25e44918b810762 0xc2c28987990386) (w 0x1cec3c68965123e 0x2c2e086790f16 0x205c3ea8019105a 0x5e03b80170052)) (q (w 0x66a00cc2151121 0x2b8c48687710c2a 0x2dc022402790be 0x1b9c5a0824e8053) (w 0x263c36489190cc2 0xcbc27080f70052 0x5ea014c8fb05b2 0x10440268c93054e))) (q (w 0x170c0808e0d05ee 0x33bc0c28bdd0492 0xd2c34281570602 0x29ac48689ad0d62) (w 0x1ba4066801b008e 0x24bc37186e50dce 0x1f2c0eb871913ee 0xdc2d90fde)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2251609940123707495251472887627780),(1,106115154387097),(3,465521676242143196477459046444),(4,119860459208856),(5,96),(6,68726725189661),(7,136351723749416),(8,7221379647446296107940500725612548),(9,463917494554664985),(10,1261061223924047894),(11,1135023667216187416),(12,16913006656),(13,343040518744608654506215269010666890174488),(14,2435262984144053149724),(17,102815007866908),(18,343039854211750319701560014862951997866012),(19,138552760778876),(20,41875002473602728168652661314701041692),(21,100616656592982),(22,70124486732194070666453036),(23,574469468045000457170579562641),(24,532505),(26,116556353511489),(28,20805238791),(32,7121006228383254413332),(33,119695462494940364082905094),(36,1338792556239382351542282524688390),(37,106114146811944),(38,1333105626238492689),(40,9740205143287027277828),(41,9740205152083120300036),(42,1468229559991722007),(43,1391665615533842461),(44,41874596837800333574460698135307321372),(48,74961296977433741134364697),(53,1351122222429052957),(55,3166831054731319257118140343387460288481640452),(57,79724055724060),(58,77524495597596),(59,14228652116),(60,64382863906313925277614108),(62,4362526765),(63,65139635987622110370324562193359642628),(64,117109263630376),(65,103),(67,391859901724811289),(68,9298113886233054421032),(71,131403519107230),(72,855784545856987280),(73,97318054649901),(74,1135023662450876481),(77,9297843607026580955160),(78,8389304349),(79,138552760303736),(82,4706051403019723891920044085411904),(83,7464199113595816019699263619710982),(84,10478187529762070798348),(86,8117553799512282546328),(90,19042721724464279735894022),(91,103916398542876),(92,7121289989797414535196),(98,7969822190145161552008),(99,7121132329169196515356),(100,5704785945),(101,7933005268139209949286),(103,20669734931),(104,1139547059394904129),(106,1531274456545337363),(108,76171514163677233965932569),(111,169328481869829),(115,13135613054937746087941),(118,1703885825068828578298268649308164),(119,84122639949852),(120,1121496923871846502),(122,84122639835164),(123,117108257234972),(125,9297996782744185086015),(126,9298276011421592977436),(127,102815276302364),(129,1022563257273840240219490779155),(136,93090387460583799836950532),(137,76169447637446418009260060),(139,12885426231),(141,1581239),(144,1121514517266096281),(145,1024059),(147,1531277205727518788),(148,3166850113202586542088909032765238270226497542),(151,421961102228575351327588666221937813430276),(156,32039855012065095822385156),(161,1532087),(162,14942186972073120833540),(163,33249260392970898964152326),(166,51512047509061017533606612003266592796),(170,106115556016156),(176,2150123604822501335320604474130436),(177,3501383071578177821898116451357112008846884893),(181,59485042110039056128000077465842139140),(184,842274297670221869),(185,120407194820636),(186,102814740275228),(187,120406926319644),(190,12953575607),(191,12953575611),(192,2631784690891199453978831659315932156179873820),(194,1603450797772308486),(198,124824616366434476687015955),(199,9298028300794751402035),(200,102814001233948),(205,14295203960),(206,8117414157133414563868),(209,138550679928953),(213,12953575583),(214,112710814679172),(217,207263579570182),(220,7969822189595405746312),(222,15975177641145697280006),(223,589324143315577887414889463910),(226,10330424396301230874644),(227,139103053651996),(231,414379000178597913),(233,59157542594297102225228791312753524742),(234,139101174472732),(237,10330613552982870097937),(239,139100906020892),(241,64382716314351885700243604),(242,88521357598748),(243,106113677910044),(244,106113677860892),(245,88520954880028),(246,3514653),(248,106113677795356),(252,139100904849436),(255,56629211357231),(259,111),(267,92919806599212),(268,7121289985950198472732),(269,31240779576294896357594730546780128741950580981766),(271,7084279391566741110812),(276,7084238822330750910504),(277,1396148323769245731),(280,10847144912193109418018),(281,3579051196403509600276),(282,574464933872088021575065084006),(284,1139516821147558041),(285,100616656707686),(288,12952993850),(296,3547285),(297,462801633251024664778421683349437343121412),(298,136347495350312),(300,8707709972439318437932),(304,70124191552760394246045740),(307,75262421361937164916138057),(314,842261651272335388),(316,783714856452956188),(317,986394433884217372),(322,1121506821087109222),(323,16711680064),(325,14462684238689358585862),(327,130304007315500),(328,56825786176067840299278380),(330,37782916796572980434305056),(332,20669767705),(333,1657495094422855727),(334,61029808005161),(335,11364333865676608897052),(343,16711123028),(344,102816686727334),(346,70125667436400930001584260),(349,5704810521),(351,9334921797191528087596),(353,16980115540),(359,1333090231464960017),(367,103366643867751),(368,20671053853),(369,1139516820878991404),(371,106114751733804),(373,106114751537196),(375,1117009266021957653),(376,4612172460517820334109),(380,7248314418),(385,12618009843415447494687),(394,100063880609846),(398,436896998315483165),(399,436895897998475293),(401,118210989703191),(412,1135012122008674428),(415,202315508588585),(416,12953575568),(419,436896996301971481),(421,3448940),(424,8389361723),(428,3121260),(430,9298136411377010442326),(435,12483239965),(436,534845714311256075135752405020),(437,1135012671898730541),(438,15973490871),(442,46734143610925),(446,486435493564080148),(447,1396148323769114649),(449,66497856896837420581224476),(450,106115691323561),(455,1121502420355350556),(458,36557684854652507545860529344156631068),(459,869298093987987600),(460,4103740028798614549435940870016540779588141060),(462,66499000721093322410754150),(464,139096341880897),(466,27985092613),(469,202317521854505),(471,2494998847509509771397143298441222),(473,881440511938375840281418399750),(477,977365239832690760),(486,139098422444056),(489,1121502422637944876),(491,106114751643692),(494,169330495381533),(497,124828490786256973323755593),(503,139104127393836),(504,70124486732194069525594157),(505,116561924391109),(507,881516070650760089830098018310),(508,238),(510,12885884992),(513,179227241136199),(514,118210990497894),(517,14362927207),(524,70125667485961969869299848),(528,9334921800491069677612),(530,436895897998598189),(533,15385719582234117840925),(534,107601334714200713641869356),(547,6174711827),(548,881442627853793625710046265348),(549,1603446399255838765),(550,3136239260594954567709),(555,9335169524311379607596),(563,21762362033678585266511876),(564,19042721724462630468452358),(569,8121016365),(573,1612349146650828841),(578,85837312243812533516058644),(580,97318121750572),(586,208931101057069),(589,6912696365),(592,63),(600,46734143537172),(601,544988886930628614),(617,16040452198),(618,1860045475479511090),(619,106114751733918),(622,130857454583910),(631,9150562458240732561505),(633,3416109),(634,4340913555048982131126227812106385),(636,1783450743219552262),(637,10404346509174138716187),(643,9187383865151862284436),(651,139103053766684),(652,1531277205459083293),(664,479133691380275356906772583492195738320900),(666,767598994579615708725048229943),(674,121510330073116),(682,1576312102422495262),(696,3578961109017195421716),(700,1949886),(701,190),(705,10921607491109450547208),(707,16040419431),(710,8117414157133011845148),(711,12819325111),(716,127556637737062),(719,8781618563517892575334),(720,986392784616775708),(721,128106594902118),(722,136904835407974),(723,14499483130901624365060),(725,102766701243288189991034909),(729,15973490875),(731,1581243),(734,23891632173),(744,9335119974268372779052),(752,1648378493627318318),(776,162730741145638),(784,56629211357225),(787,7121289991998519247001),(794,5534563710149014913091),(798,8389091373),(804,118210990096486),(807,14499438098204019703812),(809,9924645567924050903044),(811,1765436344710070278),(813,1841997538375368710),(814,1024121),(816,3481897),(821,3252489),(828,1711436585126076501),(834,3481969),(836,8782446786113100817623130780704774),(837,50583239540741),(840,35737819258912),(841,382833458264875016),(843,3219739),(847,3547421),(851,30829600855720030204313616),(856,3449129),(858,3547433),(862,3481901),(866,66526628192281),(871,3383607),(873,102262970974253),(875,3383611),(887,408356786708674303684408401910075035353092),(891,3252551),(899,1770110372666843202),(900,169328481902617),(905,66526963736605),(908,1441205211434975261),(920,262470491963644309505084358662),(921,46734747516933),(925,3514721),(930,15975177641146167042054),(931,125),(942,8560118009301034098824),(945,1116981777828708472),(949,1134996176338190460),(950,68726724976660),(954,2924603),(958,12482723869),(967,119860996178004),(973,1044953324540182630),(978,855785096552456294),(981,170428463505430),(983,15385021453371764654086),(1000,6288279868767771210490224708730884),(1008,3547195),(1020,3652860692343604428804),(1021,1787965339372404740),(1040,119860459012136),(1043,1024045),(1055,2804112281281264459785),(1062,382836207446597654),(1064,262470491963644302907209203716),(1065,119860459126838),(1078,463910897484898324),(1082,5704851481),(1083,12483231802),(1093,118761685852262),(1105,991277),(1122,1711436584387452957),(1133,1333090231464960005),(1137,524947027560104881789715423261),(1138,23892697156),(1147,1441205211434917913),(1153,991252),(1155,4612172460518357205021),(1158,3416373),(1159,991291),(1164,3449141),(1166,3416405),(1167,3547457),(1168,20669980692),(1169,2523195),(1170,3481957),(1172,1007724),(1173,25942680000359466078481550488527759928556655788036),(1175,292760366809874440),(1178,3383655),(1179,1441205211434917917),(1182,56630553681975),(1183,869298094726373546),(1186,20670013460),(1187,3514709),(1189,563009333223710740),(1200,33550016045297714216435718),(1202,3547445),(1215,680079281820721172),(1217,3449189),(1220,977391630326628436),(1223,169341703635068),(1238,3416421),(1242,4612235516958776598540),(1243,136903627710566),(1253,170428463505446),(1254,1531277205324800020),(1255,119695462494940364083109894),(1260,56629412642836),(1265,5704810515),(1270,1878060424416108612),(1275,35737349390356),(1278,8120623124),(1280,486439342995742740),(1284,136902687924377),(1312,6577225783),(1333,3383639),(1334,20670226457),(1336,991282),(1346,3514649),(1348,12483649703),(1349,1396148323769245737),(1356,436889298781052953),(1364,1531277205324767261),(1365,195720318197833),(1366,93393098625440303915671572),(1374,436899745752399889),(1380,544988885588221981),(1383,436895897998598173),(1388,563017030879019056),(1390,229254349103124),(1391,207264116547604),(1393,2523191),(1399,9187383881097264046233),(1401,8389492828),(1402,414377900465676308),(1413,292768064330842144),(1414,1121502422839517334),(1427,563016480384589849),(1447,991287),(1451,869298092913451057),(1455,66526158184473),(1466,3547191),(1472,175928370536465),(1477,196819964190758),(1479,116558433329173),(1481,9298280528768270303304),(1482,1441187619047579689),(1485,175926223028265),(1488,13135613054937746481172),(1490,11068532857727250309137),(1504,995415928467324956),(1506,12544222866021097381913),(1508,3984938116670110089284),(1509,463909248217456660),(1516,1531277205727518740),(1518,2916459),(1521,136352394838070),(1522,9924807708507631837218),(1523,169330495414297),(1525,139099496185896),(1527,92367299215400),(1529,227057338966066),(1543,1441205211435089949),(1550,8120868889),(1551,138553096503420),(1562,23891640355),(1586,68725986992201),(1588,209464347951184),(1590,68727664820269),(1599,436896998315450393),(1606,29319919496391667547873300),(1608,3579051192005463244829),(1609,1657385142522028080),(1616,1585320401457192992),(1620,980554900165229981190756499462),(1628,1441205211434917905),(1638,1121523864993865881),(1647,68725986992153),(1655,23893278788),(1657,991331),(1659,136900472635432),(1662,8560081976655388672039),(1690,436896998315409437),(1699,195719647010821),(1703,292766415063269396),(1707,1139532215987372060),(1715,4612122914324446814228),(1719,169332911734804),(1724,35738289102896),(1725,136903761911961),(1727,1135023662652006425),(1738,1139547059998621724),(1756,13577299087540454170665),(1770,119860458881048),(1774,139104864895060),(1779,1139532214645030940),(1804,574469468045000457171451945096),(1808,35738289102893),(1820,20670226461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2182849 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xedc1d581cd12c1 0x1b9c3b08cb91736 0xa42e2801d0696 0x138419782d90036) (w 0x22b43e5849711f6 0x2c013830b0fde 0xc0c1ae84a88037 0xb1c65486890a06)) (q (w 0xf6c0eb8719181e 0x44430387fb019a 0x351c180830919de 0x247c4b289ad0e76) (w 0x1dc43bc81b314d6 0x33cc30a876f0ef6 0x1f2c24b800b0036 0x5c3a387ef115a))) (q (q (w 0x5c040801b8032 0x5e00d882d0cba 0xa1c07e8b2707f9 0x5c01880170016) (w 0x5c01888908037 0x9d41c140178036 0x3fc10f8de70037 0x243c1fe401d83f2)) (q (w 0x9c00e8862804f 0x9e00b87dd003b 0xa643e87a70731 0xa42da8de70c7d) (w 0x1ad442489fd01ae 0xa7c3bb8685074a 0x185c3b8877b12ca 0x248c431814307fa)))) (q (q (q (w 0xff430b877b12ca 0x5c00580270586 0x2c38982c2804f 0x9e013801707fa) (w 0x1784649873300a1 0x19ac383875b091e 0x32e44e786570cb6 0x1a14373824f17ba)) (q (w 0xde41bd8661124a 0x2b8c6bc86c91232 0x22a43e3885d05e6 0x182c16c8497006a) (w 0xa431083148053 0xa624b80350c5e 0xa2c23487750e0d 0xedc2f982a9039a))) (q (q (w 0x1b9c3b08b811736 0x16d422b834b09e2 0xd43e388a905b2 0x365431f403f892e) (w 0x1682023c1f9008b 0xfc023404f8b1e 0x2c24b80350c16 0x9c00b80290616)) (q (w 0x15c71c40298016 0xa6013800b0052 0x3284153854d09f1 0x1fec428804d1b72) (w 0x9242e183cf05ee 0x33bc1808bdd030a 0x1ac41a586850e76 0x39401b890d135a))))) (q (q (q (q (w 0x1b9c37486eb01a6 0x24dc4fb892f0dca 0xb0a01bc1d705b2 0x1aba014c0170052) (w 0xaa441f824f09e6 0xeac14181cd08ee 0x1aec5ca83b7067e 0x17141a586e70ec2)) (q (w 0x9c014800b059a 0xdc0748570807f 0x9c014803f0016 0xa61fe8031004f) (w 0x38c5ee851103a5 0x24743bd89650d8a 0x1dc30e8771135a 0x9c01487a710fa))) (q (q (w 0x23dc00b860f0016 0xa430e877b123e 0x2082013c0270016 0x2fac00b402987de) (w 0x71c4104037804e 0xd4005403f8a2e 0x183c01b8027102e 0x9640d64017802e)) (q (w 0x940c8402782ea 0x2dc3b580ef04ea 0x1bdc02a402581fe 0x10c3d584130abe) (w 0x1b9436886fd0e6a 0x11e41f089ed157a 0x3140e18b0a806f 0x9415a821d01f6)))) (q (q (q (w 0xc2c016875d04ca 0x25fc43b402580c6 0x79401180cd02b2 0x13a401284890a0e) (w 0x8e47d833700c6 0x1d2c25880eb0021 0x278c5ba83e10e36 0x169401188bf07c2)) (q (w 0xbcc47d88ad0f96 0x22fc2d480228023 0x23ec3f78011127a 0x32c1f489d88023) (w 0x16a40f6802d00de 0xb0416582dd1742 0x1d2c45f86cb11d2 0x34d4648844d0e36))) (q (q (w 0x6f456780e907ba 0xbcc00881d70a2a 0x1fbc19b88ad0f96 0x38641b4401191f6) (w 0x18c2d484e915de 0x3c42058267117e 0x12ac03b88fb066e 0x5c3a387ef0056)) (q (w 0x2e0405a87188047 0x1c6c372854f0e8a 0x146418e842b191a 0x12ac246802301d2) (w 0x22b43e5885f0056 0x1d1c00580170fde 0x1dc00880770032 0x643a380170016)))))) (q (q (q (q (q (w 0x463a388fb0c1a 0x2c00880950031 0x8ec158898e8047 0x18643bd89650656) (w 0xf8c3f08878804b 0x1f2c012818510be 0x25943b7832b092e 0x18643b889ad0ef6)) (q (w 0x1fbc5a7885f0056 0x5c3a380110046 0x72008c0190062 0x247408b82290a32) (w 0x9143ee86150ee2 0x2c1fe8011002e 0x174401380088033 0x163c0278191069e))) (q (q (w 0x218a004c1f901fe 0x2594095800917ce 0x2d7c42486170ef6 0x1454362400987fa) (w 0x5c00c83fd0012 0x44161800b0022 0x6606d89fc8013 0x7645e888b11cd)) (q (w 0x8e07a80ef0ec5 0x7e407f8d950036 0xadc2cf83f28037 0xa4400380331512) (w 0x1e03a805b042e 0x1bd43fc84031791 0xf8407580d70c9e 0x11e401b851106fa)))) (q (q (q (w 0x1d8c45e820907c2 0xdcc3e388a90196 0x3d4003402591ce 0x14040bb8173004a) (w 0x13c443b800b11ce 0x12242d18cfc800f 0x70c0f283f31616 0x16c10b858d0066)) (q (w 0x2142012c0f500ea 0x1fe4520402789aa 0xf8401b89e30a22 0xae179873306e6) (w 0x794016c1730339 0x67426982788067 0x9843b18177037e 0x6c0fc80330912))) (q (q (w 0x168c0318d9508ae 0x43428880268067 0x353c57a82090d86 0x22a40668023128a) (w 0xbcc24687330f8e 0xcc01588bc8047 0x12ac24680250046 0x115c6ca84f1000e)) (q (w 0xc2c00585b507de 0xdcc3e3807703f2 0x5c305801b10ee 0x182c02280090022) (w 0x342003c01103f2 0x4400480070c16 0x27b428883f6800f 0x24741f08127135a))))) (q (q (q (q (w 0x2c01a80068047 0x20c008860f0012 0x2aa42d5801c800f 0x1c6c161860b0a32) (w 0x182c45487c7037a 0x2400580070022 0xfa427d84a4803b 0x2e8432b806f0d2e)) (q (w 0x251c4928039090a 0x1b2416e86cf03da 0xdcc1bd86c30d96 0x3a422683dd1922) (w 0xbcc0eb830b0a2a 0x4400e81ff0586 0x1e004800b000e 0x183c03b80c90799))) (q (q (w 0xe840048011000e 0x1e004800b0022 0x91400ec60b04a9 0x5c00580070742) (w 0xff2003c0090022 0x7ac0ad400980fa 0xce4048806309d2 0x27dc42f88bf019a)) (q (w 0x91412a8337052a 0x1e34128815a8023 0x213c33c806309d2 0xcdc21285c510be) (w 0x163c16f87a4804b 0x171400881c3004a 0x95419b842505aa 0x3c442f4027848a)))) (q (q (q (w 0x9c43b849b0c7a 0xc404d824504aa 0x1c004807707fa 0xba013c0170016) (w 0x209c45f85a909d2 0x163c3d280910816 0x440e180250242 0xcdc21282d50b8a)) (q (w 0xff401880770136 0x914005800904aa 0x1c013836b002e 0x91400482550c1a) (w 0x1a004c007002e 0x2600480119146 0x77c14082690699 0xdcc36488770d7a))) (q (q (w 0x247108ae306e2 0xff400382d50b8a 0x5c1228009003a 0x1a4412a40098022) (w 0x460eb82450c16 0xb540eb80e913ed 0x76003800b0012 0xb542e282f1013d)) (q (w 0x2c008801d00ee 0x2b240048007002e 0x2600480070016 0x4645e890711f5) (w 0x14c2aa80a10ac1 0xff200bc6690e56 0x1e00480071146 0x7541e283850431))))))) (q (q (q (q (q (q (w 0xf12004c1e90662 0x245f5401d83aa 0x319442a4025800e 0x954427885f0c1a) (w 0x9541778920804f 0xbe57182548057 0x1c2db849b10ed 0x354129403188e6)) (q (w 0xd02019c51501ba 0xd61e183cb03e2 0xde19883351055 0x168c20284190149) (w 0x22f447383bb00c6 0x2c24b831f1a6a 0x10e01880070752 0x2fbc17a860b1bba))) (q (q (w 0x23a012c0250c5e 0x189c2d983c50126 0x21dc0bf823906b6 0x960038037004a) (w 0x1e6c10e83231099 0x239c55588bd0b46 0xac3648aad124a 0x1714005849701c6)) (q (w 0x95401287ed0062 0xccc6ee80070666 0x79c00e4045800e 0xbb426b801d8682) (w 0x1c0ea8045006a 0x8ac0b6404597d6 0x5c23386970c9e 0x1a2c0e28bd900ce)))) (q (q (q (w 0x2a42428693088e 0x36c0e88515063e 0x1b0c367834705e6 0x1cec4a381ed150a) (w 0x9546ee82990d96 0x2c45487c70fda 0x5e3058045004a 0x1c199882711f5)) (q (w 0x1e1c24a4025802e 0xbc3648919124a 0x13d2017c01711f6 0x17c1f8800501ea) (w 0xc0d5834109ae 0x1694666857b000e 0x144c1a840058062 0x2e4c29a40458fde))) (q (q (w 0xdc40be885f06ea 0x359c36186cf0af6 0x188c02280e3060e 0xaba022c2f50b4a) (w 0x21dc00280450c7a 0x2c012802f0b6e 0x1600b8031000e 0xcd43ea8cdf19ed)) (q (w 0x222022c00b000e 0x1c005860d050a 0x20b42db86d2808f 0x1600b8007000a) (w 0x78c0dc84d70469 0x13603185a31312 0xb142f885770001 0x4423c8bdd0afe))))) (q (q (q (q (w 0x394069804d117a 0x260c3428307019a 0x1e343c3878912ca 0xbcc02188dd118a) (w 0x1f1c47d82550b9e 0xc4003800b1152 0xc7c00688be8003 0x231423c8c688023)) (q (w 0x176c00882af116e 0x9c6bd82f309ba 0x183450486230b8a 0x2c00180010b4a) (w 0x23a2000c031000e 0x63c0088d3509a2 0x146c0204003801a 0x18345c78003055e))) (q (q (w 0xbc2d286230b8a 0x1c00580250002 0x600280170062 0x21dc409815d02e1) (w 0x1a7c4a587090312 0x1e340e880db12ca 0x146c46287d5008a 0x20ac41680470b8a)) (q (w 0x2c00b80050002 0x169c03f40018062 0xa0c12785bd0132 0xf9c1f48661124a) (w 0xbe436487610d76 0x171449183750696 0xbd4095800385a2 0x76c5ec86ee800b)))) (q (q (q (w 0xf9c1f48a85128e 0xd2c17c86cb0d76 0x143f682ef14da 0x125c2db887705ea) (w 0x22a42e282d11bba 0x1c01880010016 0x48c47d40058c16 0x360038241000a)) (q (w 0xbd4095800311bd 0x1b406b86528007 0x11f423b87b1116e 0xf542bb801f08f2) (w 0x1db463689b515b2 0x171416880030c52 0x183414285b710ee 0xc4003800b001a))) (q (q (w 0x2f92001c0050002 0x9ac41f806d06fe 0x160c30888db059e 0x30d414182810896) (w 0x1aec3678661124a 0x248c1a586c30d92 0xb442e282450fde 0x400280030246)) (q (w 0xe00382410062 0x1aec5d284a10091 0x162e282f30696 0x1c0bf835b0699) (w 0x1aa423c8144801b 0x93c2ed82310bea 0xdc433085790c22 0x9ac02480050d92)))))) (q (q (q (q (q (w 0x1df417082f504da 0xa040348269001a 0x1d8435d8ba50506 0x22a4001800b0696) (w 0xc416885c50f8e 0x4a2008c12b0002 0x2f143be81390a12 0x16f41348603001a)) (q (w 0x236c61a857f0b0a 0x1984492828100d6 0x1b2434d86bb128e 0x36c14c834b0d96) (w 0x443f681d11532 0x400585c505a2 0x463e388a90006 0x2c28d85cf15e5))) (q (q (w 0x46001801111f6 0x6c4352818d0c9d 0x1240b086a70462 0x15fc01d8603000a) (w 0x2fcc33089250c22 0x9bc13586c30d92 0x1df417082f504da 0xa040348269001a)) (q (w 0x1aec0358ba50506 0x1714168834b1252 0x1600180010062 0x22fa006c8e311bd) (w 0x27428a80e91402 0x183414285c5001a 0x3601880070016 0x237c61a85bd0065)))) (q (q (q (w 0x1b243068947124a 0xa0c14c80690d96 0x1f2c45687ef00d6 0xd641a588c50d76) (w 0x1400682d10b8a 0x2c00080030022 0x2441540019146 0xccc01a4003871e)) (q (w 0x55441688fb05ce 0x239c556802a800b 0x365431f8457073a 0xbbc3f688dd04aa) (w 0x115a006c60b001e 0x239c6ca863f015a 0x3445e84ef010e 0x95400788dd0fda))) (q (q (w 0x1400180830c16 0x1c00081550016 0x51c3d7874e8007 0x1f1c46e829d08f6) (w 0x4ac1c780c71152 0x1600080070016 0x21440b581650205 0x2f7411382230e62)) (q (w 0x24945c581db17b2 0x1b2449a8a85128e 0xbd418286c30d96 0x176c2c3893f10ee) (w 0xaec1b683e907ce 0xbbc009887510ba 0x22a43e388dd0fda 0x55400580050c16))))) (q (q (q (q (w 0x86a002c001000e 0x123454589cd17ba 0x1b3c5358947124a 0x1b0c36586c911ce) (w 0x33409e89210c92 0x25c03980350b1a 0x15ec0d5834107ae 0x1f1c45481e902aa)) (q (w 0xe3c00d8877018e 0x361c78d95081a 0x8744e58b570491 0x1bf420983fb0b32) (w 0x1ebc1f086d10d5e 0x3445e85b108f2 0x31c45487c711ba 0x554005838f03d2))) (q (q (w 0x1c00282450002 0x76c5ec83b2800b 0x249443b8a8b06fe 0x16dc3678a85128e) (w 0x248436186cb0d92 0x2f8c3f687c71152 0x1430588dd05de 0x23a2002c0070016)) (q (w 0x31fc45f800d936e 0xe3c3f788750026 0x1447d88df0226 0x4003800b0006) (w 0x144426a821a8007 0xd041ca848d012e 0x53440a857b104a 0x16d4014829b04f6)))) (q (q (q (w 0x1b3c0f481550c7e 0xbcc259876f14d6 0x1ddc34282e31026 0x243cc88190c2e) (w 0x244118083007e 0x1600380010016 0x161c1a080730859 0x15cc0aa83f90af6)) (q (w 0xb9c30d8771135a 0x1f545af804a8013 0x1c00080091046 0x43c3d54009800a) (w 0x15ec2ed8371014e 0xe743f4829b07f2 0x1e446ea80230fc6 0xfbc2da86850752))) (q (q (w 0x1ddc5af81550c7e 0x186c3b8876f0d9e 0x1f640718d6e801f 0x55431f85b5001e) (w 0x3e30d877b12ca 0x71c28b8b5f1ba9 0x71c429811b001e 0x3e08d800f0a2e)) (q (w 0x21bc1bf8207014d 0xfbc14d878f04f6 0x5541d4863f0b6a 0x1f9c42a8d570f72) (w 0x1ddc3678685001e 0x2408d861b0ede 0x1c000800b000a 0xf5c0398180800b)))))))) (q (q (q (q (q (w 0x5540bf81ab0682 0xe5a004c001000e 0x18fc2c68073051e 0x18ec004400f82aa) (w 0x1c000800f0a2e 0x91448180cd0af6 0x3e002800703d2 0xd4175801d07ad)) (q (w 0x46c19e401182aa 0x14122800f0022 0x163098001000e 0x3e0aa82e70431) (w 0x14c2008c1550171 0xd044e587ab012e 0x1dbc367857b06e2 0x112430b87790e76))) (q (q (w 0x27f44d683a501ae 0x4430b885f0ee2 0x22b43e5800f105a 0x5c60e87ee802f) (w 0x2c001800511be 0xd02001c001000e 0x2fac15f842103fa 0x160008007006e)) (q (w 0x198449280e70fa1 0x1b2401e86cf128e 0x21b45e586c30d96 0xc5200bc0e91242) (w 0x6e003800105c6 0x237200ec515002d 0x6c00e801f8c16 0x6e002812b0016)))) (q (q (q (w 0x24ac0b181c9075d 0x88411281010c6a 0x272c3d58877012e 0x3a41b8817f0682) (w 0x2f742bd82f30a2a 0x2aa428c80e71742 0x7b44a389250072 0x1b2c36486cf0dae)) (q (w 0x3a417189210d86 0x7c17183150a2a 0xc00580050036 0xd9a002c0070002) (w 0x14003801b8b6e 0x192445e40058006 0x251c0998aa90202 0x248456e86cb0d1e))) (q (q (w 0x1fb4030851503a2 0x182c42e8515171e 0x2c041811b003e 0x7600280070006) (w 0x145430d8b8f15bd 0x6442a401f8016 0x1c00f87e70236 0x1600e8003000a)) (q (w 0x3a450484b1117d 0x5c42f401985ea 0x2aa445f82850236 0x20b44a286cb128e) (w 0x23ec1e988770032 0x1c4c095851501d2 0x134411988be802f 0x217c17981cf11d2))))) (q (q (q (q (w 0x1fbc47d851501d2 0x36419986230236 0x3200cc7ef11f6 0x1fbc42f8013039e) (w 0x5f4586400d905a 0x1a3c00a8101001a 0x646bf8add117e 0x1454074800711f6)) (q (w 0x1c4c46f800b0fde 0xc00288df002e 0xe00080070016 0xb41eb40058336) (w 0x1e41e38545183e 0x2e07b815503d2 0x2f0401088e50011 0x884060858d01da))) (q (q (w 0xd044e587ab00e6 0x1b3c4d6800b06e2 0x185c4fe876f0ee2 0x1f2c24b801110be) (w 0x7a40958155115a 0x1407b800f105a 0xc30780070002 0xd419281a28013)) (q (w 0x20b400282e702aa 0x1c00080030c1e 0x694545812e8017 0xb041eb8879049e) (w 0x55445680350b6e 0xc2c4fe80df067a 0x1dbc36782450c26 0x1dec4b280cf0d6a)))) (q (w 0x162006c7ef0c2a 0xbd443c819103e2 0x3442f8a7102aa 0x400380090016) (w 0x6c00280030c1e 0x3a38007000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h44 h50 h52 h56 h58 h59 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2182849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3970,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,Z1788,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1098 u18 18) u30 30),Z2048,Z3390⟩,⟨Z493,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3658⟩,⟨(R Z651 u69 69),(R Z1579 u63 63),(R (R (R u50 (R Z2565 u18 18) 50) u52 52) u58 58),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z1858,(R u122 Z3093 122)⟩,⟨⟨(R u7 Z341 7),Z4088,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1141 7),(R (R Z2140 u44 44) u58 58),Z3469⟩,⟨Z535,(R Z1392 u123 123),Z2348,Z3721⟩,⟨Z703,Z1598,(R (R Z2646 u113 113) u123 123),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4113 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R (R Z2221 u111 111) u123 123),Z3545⟩,⟨Z577,Z1447,Z2372,Z3775⟩,⟨(R u71 Z748 71),Z1653,(R u56 (R u50 Z2764 50) 56),Z3925⟩⟩,⟨⟨⟨Z185,(R Z4049 u63 63),Z185,Z185⟩,Z1019,(R u101 Z1940 101),Z3335⟩,⟨⟨Z455,(R Z4139 u63 63),Z455,Z455⟩,Z1209,Z2265,Z3613⟩,⟨Z605,Z1536,(R Z2457 u44 44),Z3828⟩,⟨Z780,(R u50 Z1726 50),(R Z2832 u63 63),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,Z1814,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1107,(R Z2060 u120 120),Z3424⟩,⟨Z499,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2333,Z3666⟩,⟨(R Z675 u30 30),Z1583,Z2613,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,Z1867,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),Z4097,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R Z2165 u105 105),Z3505⟩,⟨Z545,Z1427,Z2356,Z3746⟩,⟨(R u7 Z710 7),Z1606,Z2693,Z3910⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R (R (R Z992 u18 18) u28 28) u52 52),(R u37 Z1911 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1189 56),Z2253,Z3568⟩,⟨Z583,Z1476,Z2376,Z3782⟩,⟨Z762,(R Z1657 u128 128),(R u56 Z2768 56),Z3934⟩⟩,⟨⟨⟨Z264,Z4053,Z264,Z264⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z3352⟩,⟨⟨(R u26 Z459 26),Z4145,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1220,Z2269,Z3617⟩,⟨(R Z621 u5 5),Z1546,(R (R Z2482 u111 111) u128 128),Z3833⟩,⟨Z788,(R u50 Z1732 50),(R (R Z2856 u117 117) u120 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),Z1822,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨(R u71 Z328 71),Z4077,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,(R u57 Z2074 57),Z3434⟩,⟨Z514,(R (R Z1364 u28 28) u59 59),Z2340,Z3707⟩,⟨Z682,Z1588,(R (R Z2619 u52 52) u59 59),Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4101 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u59 59),Z3510⟩,⟨Z551,Z1437,Z2362,Z3757⟩,⟨(R u7 Z722 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2699 u114 114) u120 120),Z3915⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,Z997,(R u37 Z1915 37),Z3321⟩,⟨⟨Z444,Z4129,Z444,Z444⟩,(R u56 Z1195 56),Z2257,Z3574⟩,⟨Z593,(R Z1497 u125 125),Z2395,Z3789⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u50 Z2772 50),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z285,Z4057,Z285,Z285⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z3372⟩,⟨⟨Z470,Z4151,Z470,Z470⟩,(R Z1233 u120 120),Z2276,Z3632⟩,⟨Z628,Z1553,(R Z2487 u128 128),Z3859⟩,⟨Z795,Z1756,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3985,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z914 u90 90) u114 114),(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4083,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,Z2124,Z3446⟩,⟨Z525,(R Z1388 u89 89),Z2344,Z3713⟩,⟨Z699,Z1592,(R (R Z2641 u113 113) u123 123),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),Z2205,Z3528⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1441 u90 90),Z2368,Z3761⟩,⟨(R u71 Z736 71),Z1633,(R u56 Z2755 56),Z3921⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,Z1008,(R u101 Z1935 101),Z3327⟩,⟨⟨Z451,Z4133,Z451,Z451⟩,(R u56 Z1200 56),Z2261,Z3591⟩,⟨Z597,Z1529,Z2437,Z3824⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3943⟩⟩,⟨⟨⟨Z293,Z4063,Z293,Z293⟩,(R (R Z1073 u69 69) u117 117),(R u56 Z2028 56),Z3384⟩,⟨⟨Z481,(R Z4161 u63 63),Z481,Z481⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2291 37),Z3651⟩,⟨Z635,Z1558,(R u57 Z2499 57),Z3863⟩,⟨Z799,(R Z1763 u114 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1791,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1102 u18 18) u30 30),Z2050,Z3401⟩,⟨Z494,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2329,Z3661⟩,⟨Z652,Z1580,(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1861,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),(R (R Z2141 u44 44) u58 58),Z3472⟩,⟨Z538,(R (R Z1393 u89 89) u123 123),Z2349,Z3722⟩,⟨Z704,Z1600,Z2681,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,Z1905,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4114,Z410,Z410⟩,Z1184,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3563⟩,⟨Z579,(R Z1469 u30 30),Z2373,Z3776⟩,⟨Z758,(R Z1654 u128 128),(R u56 (R u50 Z2765 50) 56),Z3926⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,Z1020,(R u101 Z1941 101),Z3337⟩,⟨⟨(R u26 Z456 26),Z4140,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1210,Z2266,Z3614⟩,⟨Z609,Z1540,(R (R Z2458 u44 44) u64 64),Z3829⟩,⟨Z782,Z1727,Z2850,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),Z1817,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,(R Z2061 u120 120),Z3427⟩,⟨Z503,Z1341,Z2335,Z3668⟩,⟨(R Z678 u30 30),Z1584,(R (R Z2615 u52 52) u59 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z1868,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z362 71),Z4098,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2170,Z3506⟩,⟨Z546,Z1428,Z2358,Z3752⟩,⟨(R u7 Z713 7),Z1614,(R (R Z2694 u114 114) u120 120),Z3912⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R (R (R Z994 u18 18) u28 28) u52 52),(R u37 Z1912 37),Z3317⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4126,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u56 Z1191 56),Z2254,Z3569⟩,⟨Z586,Z1487,Z2383,Z3783⟩,⟨Z764,(R Z1658 u128 128),(R u56 Z2769 56),Z3935⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z3353⟩,⟨⟨(R u26 Z460 26),(R Z4146 u63 63),(R u26 Z460 26),(R u26 Z460 26)⟩,Z1222,Z2270,Z3618⟩,⟨(R Z623 u5 5),(R Z1548 u90 90),(R (R Z2484 u111 111) u128 128),Z3841⟩,⟨Z790,Z1734,(R u56 Z2862 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1839 u44 44) u52 52),Z3052⟩,⟨⟨(R u71 Z330 71),(R Z4078 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,(R u57 Z2076 57),Z3437⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),Z2341,Z3708⟩,⟨Z685,Z1589,Z2626,Z3896⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,Z945,(R u37 Z1879 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4102 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨(R (R Z569 u28 28) u44 44),Z1438,Z2365,Z3758⟩,⟨(R u7 Z723 7),(R (R Z1630 u30 30) u64 64),(R u37 Z2719 37),Z3916⟩⟩,⟨⟨⟨Z164,Z4040,Z164,Z164⟩,Z999,(R u101 Z1932 101),Z3322⟩,⟨⟨(R u26 Z446 26),(R Z4130 u63 63),(R u26 Z446 26),(R u26 Z446 26)⟩,Z1196,Z2258,Z3578⟩,⟨Z594,(R (R Z1498 u89 89) u125 125),(R Z2406 u63 63),Z3792⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),Z2773,Z3939⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z3373⟩,⟨⟨Z473,(R Z4152 u63 63),Z473,Z473⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2278 37),Z3635⟩,⟨Z629,Z1554,(R u57 (R u50 Z2490 50) 57),Z3860⟩,⟨Z796,(R Z1759 u114 114),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z915 u90 90) u114 114),Z1852,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z336 7),Z4085,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1135 7),Z2126,Z3454⟩,⟨Z526,(R (R Z1389 u89 89) u123 123),Z2345,Z3715⟩,⟨Z700,Z1594,(R (R Z2642 u113 113) u123 123),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u101 Z1890 101),(R u122 Z3201 122)⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3530⟩,⟨Z574,(R Z1442 u90 90),Z2369,Z3762⟩,⟨(R u71 Z739 71),Z1634,(R u50 Z2758 50),Z3922⟩⟩,⟨⟨⟨Z181,Z4045,Z181,Z181⟩,Z1010,(R u101 Z1936 101),Z3328⟩,⟨⟨(R u26 Z452 26),Z4135,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1201 56),Z2262,Z3593⟩,⟨Z598,Z1530,Z2439,Z3825⟩,⟨Z776,Z1712,Z2806,Z3944⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4064 u63 63),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1075 u69 69) u117 117),Z2029,Z3385⟩,⟨⟨Z484,Z4165,Z484,Z484⟩,(R u57 Z1248 57),(R u37 Z2294 37),Z3652⟩,⟨Z637,Z1559,(R u57 Z2503 57),Z3864⟩,⟨Z800,Z1765,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1799,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z316 7),Z4069,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1103,Z2052,Z3408⟩,⟨Z496,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2330,Z3663⟩,⟨Z657,Z1581,(R (R (R u50 (R Z2567 u18 18) 50) u52 52) u58 58),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,Z1865,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z343 7),Z4090,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),(R Z2142 u58 58),Z3500⟩,⟨Z540,Z1425,Z2351,Z3724⟩,⟨Z705,Z1603,Z2682,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u37 Z1906 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4115,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u56 Z1186 56),Z2250,Z3564⟩,⟨Z580,(R Z1470 u30 30),Z2374,Z3778⟩,⟨Z759,(R Z1655 u128 128),(R u56 (R u50 Z2766 50) 56),Z3930⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,Z1021,Z1957,Z3339⟩,⟨⟨(R u26 Z457 26),Z4142,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1213,Z2267,Z3615⟩,⟨Z611,Z1541,(R (R Z2460 u44 44) u64 64),Z3830⟩,⟨Z785,(R u50 Z1728 50),(R (R Z2853 u117 117) u120 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z830 1),Z1818,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1115,(R u57 Z2067 57),Z3432⟩,⟨Z509,Z1358,Z2336,Z3670⟩,⟨Z679,Z1585,(R (R Z2616 u52 52) u59 59),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,Z1869,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2188,Z3508⟩,⟨Z547,Z1429,Z2359,Z3754⟩,⟨(R u7 Z719 7),(R (R Z1627 u28 28) u30 30),(R (R Z2695 u114 114) u120 120),Z3913⟩⟩,⟨⟨⟨Z160,Z4037,Z160,Z160⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1913 37),Z3318⟩,⟨⟨Z440,Z4127,Z440,Z440⟩,Z1193,Z2255,Z3570⟩,⟨Z588,(R (R Z1495 u89 89) u125 125),Z2386,Z3784⟩,⟨Z768,Z1659,(R u50 Z2770 50),Z3936⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4055,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z3357⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,Z1225,Z2273,Z3619⟩,⟨(R Z625 u5 5),(R Z1551 u90 90),(R (R Z2485 u111 111) u128 128),Z3854⟩,⟨Z791,Z1749,(R u56 Z2863 56),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R (R Z1842 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4079,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,(R u57 Z2080 57),Z3439⟩,⟨Z522,Z1373,Z2342,Z3710⟩,⟨Z693,Z1590,Z2627,Z3897⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z947,(R u37 Z1880 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨(R (R Z570 u28 28) u44 44),Z1439,Z2366,Z3759⟩,⟨(R u7 Z725 7),(R (R Z1631 u28 28) u64 64),Z2753,Z3919⟩⟩,⟨⟨⟨Z178,Z4041,Z178,Z178⟩,Z1000,(R u101 Z1933 101),Z3324⟩,⟨⟨Z447,(R Z4131 u63 63),Z447,Z447⟩,(R u56 Z1197 56),Z2259,Z3579⟩,⟨Z595,(R (R Z1499 u89 89) u125 125),(R Z2408 u63 63),Z3820⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),Z2799,Z3940⟩⟩,⟨⟨⟨Z290,Z4060,Z290,Z290⟩,Z1054,Z2011,Z3375⟩,⟨⟨Z477,Z4159,Z477,Z477⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2285 37),Z3644⟩,⟨Z631,Z1555,(R u57 (R u50 Z2493 50) 57),Z3861⟩,⟨Z797,(R Z1761 u114 114),(R u56 (R Z2882 u52 52) 56),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z1856,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2135,Z3456⟩,⟨Z529,(R (R Z1390 u89 89) u123 123),Z2346,Z3716⟩,⟨Z701,Z1595,(R (R Z2644 u113 113) u123 123),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z956,(R u101 Z1891 101),(R u122 Z3202 122)⟩,⟨⟨Z386,Z4111,Z386,Z386⟩,(R u71 Z1175 71),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3531⟩,⟨Z575,(R Z1444 u90 90),Z2370,Z3763⟩,⟨(R u71 Z742 71),Z1635,(R u50 Z2760 50),Z3923⟩⟩,⟨⟨⟨Z182,Z4047,Z182,Z182⟩,Z1017,(R u101 Z1937 101),Z3331⟩,⟨⟨Z453,Z4137,Z453,Z453⟩,(R u56 Z1202 56),Z2263,Z3596⟩,⟨Z599,Z1534,Z2444,Z3826⟩,⟨Z777,Z1723,(R u56 Z2807 56),Z3945⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4065,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R u56 Z2031 56),Z3386⟩,⟨⟨(R Z490 u90 90),(R Z4166 u63 63),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z1250 57),Z2299,Z3653⟩,⟨(R Z647 u69 69),Z1564,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3866⟩,⟨Z801,Z1773,(R u57 Z2923 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,Z1813,(R u57 Z2928 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1105,Z2055,Z3412⟩,⟨Z497,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2332,Z3665⟩,⟨Z659,Z1582,Z2594,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1866,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R (R Z2143 u44 44) u58 58),Z3501⟩,⟨Z541,Z1426,Z2353,Z3733⟩,⟨(R u7 Z707 7),Z1604,Z2683,Z3909⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R (R Z991 u18 18) u28 28),(R u37 Z1910 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4116,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1187,Z2252,Z3566⟩,⟨Z581,(R Z1472 u30 30),Z2375,Z3780⟩,⟨Z761,(R Z1656 u128 128),(R u56 Z2767 56),Z3933⟩⟩,⟨⟨⟨Z261,Z4052,Z261,Z261⟩,Z1022,(R u37 (R u7 Z1962 7) 37),Z3351⟩,⟨⟨Z458,Z4144,Z458,Z458⟩,Z1219,Z2268,Z3616⟩,⟨Z615,Z1542,(R (R Z2461 u44 44) u64 64),Z3832⟩,⟨Z787,(R u50 Z1729 50),(R (R Z2855 u117 117) u120 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3979 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z840 65),Z1819,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z327 71),Z4076,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1118,(R u57 Z2070 57),Z3433⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),Z2339,Z3691⟩,⟨Z680,Z1586,(R (R Z2618 u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z938,Z1870,Z3158⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R (R Z2191 u44 44) u59 59),Z3509⟩,⟨Z548,Z1430,Z2361,Z3756⟩,⟨(R u7 Z720 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2696 u114 114) u120 120),Z3914⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R (R (R Z996 u18 18) u28 28) u52 52),(R u37 Z1914 37),Z3319⟩,⟨⟨(R u26 Z443 26),Z4128,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1194,Z2256,Z3572⟩,⟨Z591,(R (R Z1496 u89 89) u125 125),Z2389,Z3786⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R u50 Z2771 50),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z3359⟩,⟨⟨Z467,Z4150,Z467,Z467⟩,(R Z1231 u120 120),Z2275,Z3620⟩,⟨Z626,(R Z1552 u90 90),(R (R Z2486 u111 111) u128 128),Z3858⟩,⟨Z794,Z1753,(R u56 Z2875 56),Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,Z902,(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,Z1128,Z2117,Z3443⟩,⟨Z523,Z1384,Z2343,Z3712⟩,⟨Z697,Z1591,Z2630,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u37 Z1885 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R Z2196 u59 59),Z3524⟩,⟨(R (R Z571 u28 28) u44 44),Z1440,Z2367,Z3760⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 (R u50 Z2754 50) 56),Z3920⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,Z1002,(R u101 Z1934 101),Z3325⟩,⟨⟨(R u26 Z450 26),Z4132,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1199,Z2260,Z3589⟩,⟨Z596,Z1528,Z2435,Z3823⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3941⟩⟩,⟨⟨⟨Z291,Z4062,Z291,Z291⟩,(R (R Z1072 u69 69) u117 117),(R u56 Z2025 56),Z3382⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2290 37),Z3645⟩,⟨Z632,Z1556,(R u57 (R u50 Z2497 50) 57),Z3862⟩,⟨Z798,(R Z1762 u114 114),(R (R u56 Z2883 56) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3988,(R u1 Z40 1),(R u1 Z40 1)⟩,Z918,Z1857,(R u122 Z3092 122)⟩,⟨⟨(R u7 Z340 7),Z4087,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R (R Z2138 u44 44) u58 58),Z3458⟩,⟨Z531,(R (R Z1391 u89 89) u123 123),Z2347,Z3718⟩,⟨Z702,Z1597,(R Z2645 u123 123),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u101 Z1898 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,Z1177,(R (R Z2220 u105 105) u123 123),Z3534⟩,⟨Z576,(R Z1446 u90 90),Z2371,Z3764⟩,⟨(R u71 Z745 71),Z1638,Z2762,Z3924⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1018,(R u101 Z1939 101),Z3333⟩,⟨⟨(R u26 Z454 26),Z4138,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1203,Z2264,Z3610⟩,⟨Z602,Z1535,(R (R Z2456 u44 44) u64 64),Z3827⟩,⟨Z778,(R u50 Z1724 50),(R u56 Z2813 56),Z3946⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4066,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1097 u18 18) u30 30),Z2033,Z3388⟩,⟨⟨(R Z491 u90 90),(R Z4167 u63 63),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3656⟩,⟨(R Z649 u69 69),Z1565,(R (R (R u50 (R Z2563 u18 18) 50) u52 52) u58 58),Z3868⟩,⟨Z802,Z1787,(R u57 Z2924 57),Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
