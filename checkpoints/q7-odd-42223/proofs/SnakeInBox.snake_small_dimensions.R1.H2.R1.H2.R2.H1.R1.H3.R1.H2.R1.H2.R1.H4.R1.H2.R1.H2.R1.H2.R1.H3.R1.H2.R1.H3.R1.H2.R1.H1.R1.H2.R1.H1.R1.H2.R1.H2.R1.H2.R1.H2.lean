import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2481176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 1026919682362613922) (lf 630851) (lf 1639370194860933196)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14698586323) (lf 2023607)) (node (lf 100615582834835) (lf 1107989974287310998) (lf 999920078253867162) (lf 3277079)) (node (lf 1318945) (lf 869299194036617376) (lf 8634112179769926238370) (lf 13422362631))) (node (node (node (lf 872488965) (lf 12885450816) (lf 872488965) (lf 872488965)) (lf 100616656707747) (lf 1925315) (lf 17114718439)) (node (lf 1695919) (lf 16040583343) (lf 120960776315090) (lf 572024230805094462)) (node (lf 119307817394327) (lf 864792845361676440) (lf 121510330736797) (lf 3178821)) (node (lf 106113677893785) (lf 46734412161093) (lf 4353900032388126785574) (lf 92369177608216))) (node (node (node (lf 73735) (lf 15033172035) (lf 73735) (lf 73735)) (lf 468396903785332744) (lf 15906480325) (lf 1153052362330144944)) (node (lf 10805715081) (lf 864788446912512144) (lf 6510288981) (lf 2105569)) (node (lf 10537361555) (lf 11732696719620923834398) (lf 17114587295) (lf 3293523)) (node (lf 3615787041520735256611) (lf 125907840311429) (lf 7047274537) (lf 12215091254))) (node (node (node (lf 79791760533807327459983364) (lf 14228774996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15771984035) (lf 53331750395921) (lf 2023651)) (node (lf 46732801122323) (lf 12349513892) (lf 123709622493337) (lf 3227913)) (node (lf 6375596059) (lf 140200551833775) (lf 9445746397716005126304) (lf 3219847)) (node (lf 6778331173) (lf 57729796874249) (lf 1049465172316979368) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 876623) (lf 1941733)) (node (lf 385055) (lf 4228243499) (lf 14698569875) (lf 17248919773)) (node (lf 12282175639) (lf 101717107974313) (lf 1567305453124927564) (lf 3277089)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 468429893160960036) (lf 1695879))) (node (node (node (lf 1409392645) (lf 13893107776) (lf 1409392645) (lf 1409392645)) (lf 127005875314855) (lf 6241787981) (lf 140203773452463)) (node (lf 5435957261) (lf 35737416622121) (lf 14967054547) (lf 141304358887647)) (node (lf 101715631349897) (lf 1392794) (lf 1826911) (lf 3227975)) (node (lf 106113677861009) (lf 55530236715013) (lf 131407143297191) (lf 10201096216))) (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 101716168335525) (lf 15906480269) (lf 1153051262549885104)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 5973385241) (lf 3162371)) (node (lf 121506840682651) (lf 12953575583) (lf 53332690051105) (lf 3277151)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 57731139051561) (lf 13423050824))) (node (node (node (lf 110511187370117) (lf 15302516836) (lf 110511187370117) (lf 110511187370117)) (lf 4093992997) (lf 15101206733) (lf 2023543)) (node (lf 46732801122309) (lf 30239992635415) (lf 1794139) (lf 3244301)) (node (lf 3468267126628559306774) (lf 35738356260913) (lf 6913040483) (lf 1278087)) (node (lf 3557072901) (lf 3837319128084159954952) (lf 7449960547) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1957999)) (node (lf 1187975) (lf 11879702699) (lf 51132995510293) (lf 1933532)) (node (lf 1253401) (lf 101717107875993) (lf 14832853205) (lf 3309863)) (node (lf 10625612834976808763408) (lf 581699) (lf 1062977070778040516) (lf 15033491552))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 7315497029) (lf 17248936169)) (node (lf 3288604689) (lf 35737416572945) (lf 1108007568621060294) (lf 1153061708313116862)) (node (lf 972865490711134344) (lf 1564735) (lf 12913153249393756454942) (lf 3162443)) (node (lf 8265006124671624773776) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 13892780056))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 778319) (lf 974899)) (node (lf 5570207763) (lf 29140480991253) (lf 5973286937) (lf 3252619)) (node (lf 990879889489084556) (lf 140200686117047) (lf 436900847076114464) (lf 3211631)) (node (lf 2751766563) (lf 12027736546106338197510) (lf 128108608659625) (lf 15033663584))) (node (node (node (lf 110512261177481) (lf 17047347326) (lf 110512261177481) (lf 110512261177481)) (lf 4093943821) (lf 14027399313) (lf 8523800679)) (node (lf 1237015) (lf 531458844581576726) (lf 6376087635) (lf 3260687)) (node (lf 14966595743) (lf 35738289143856) (lf 6913024035) (lf 12080701492)) (node (lf 99517145063587) (lf 128106595147913) (lf 16040960235) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1925325) (lf 13503516619794991923246)) (node (lf 1302663) (lf 12819226795) (lf 414377900465750036) (lf 69827243663423)) (node (lf 396334361072549908) (lf 106115288604825) (lf 123709890928797) (lf 3309875)) (node (lf 106113677910169) (lf 1630403) (lf 1892455) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 1695811) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 14027432133) (lf 17248919761)) (node (lf 9731940489) (lf 106114751733905) (lf 1108007568620961942) (lf 17249067201)) (node (lf 972878685320454280) (lf 69823350956079) (lf 17114603743) (lf 3342667)) (node (lf 2886000675) (lf 125908377215173) (lf 7047274597) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 125357748158536) (lf 22541666230281) (lf 22541666230281)) (lf 7181000739) (lf 1827023) (lf 811091)) (node (lf 10403111059) (lf 29140413874196) (lf 15101272265) (lf 3326211)) (node (lf 2214846487) (lf 12819292319) (lf 123710025212065) (lf 3342703)) (node (lf 6778298403) (lf 44535120453701) (lf 15638241481) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (lf 486415150853947404) (lf 5704933395) (lf 2089207)) (node (lf 30238650327059) (lf 105015777091735) (lf 14832853203) (lf 3195157)) (node (lf 12819095703) (lf 35738154827808) (lf 15369789603) (lf 12886007872)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 13087703092))))) (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (lf 1026913085091496068) (lf 745549) (lf 15906726117)) (node (node (lf 112159850864772) (lf 139653278580836) (lf 112159850864772) (lf 112159850864772)) (lf 3288719399) (lf 14295916691) (lf 8523833451)) (node (lf 10268893331) (lf 1107986675685179542) (lf 1810525) (lf 3326231)) (node (lf 35736342749209) (lf 1153027620231119024) (lf 1876069) (lf 13422878792))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 1925339) (lf 16040911023)) (node (lf 927837191354318982) (lf 1450033) (lf 118761551708356) (lf 572024230804963390)) (node (lf 101715094462601) (lf 12819194011) (lf 14832803997) (lf 3195205)) (node (lf 123705863938201) (lf 55530505183301) (lf 4353927054535982366758) (lf 98966247473176))) (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 468400752277372936) (lf 13758931085) (lf 1071986469257216176)) (node (lf 14026940553) (lf 3691421747) (lf 53332287332377) (lf 2105537)) (node (lf 14698127515) (lf 11732696719070564040734) (lf 9371954918371161129118) (lf 3195229)) (node (lf 11208532131) (lf 125908377182341) (lf 57731273269289) (lf 12886179904))) (node (node (node (lf 79791760605864921497911300) (lf 15033172047) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128654538793122) (lf 53331750363153) (lf 2023635)) (node (lf 29138736029701) (lf 1482916) (lf 119311307448473) (lf 3326217)) (node (lf 4228112407) (lf 140200551833759) (lf 9445746397715736690848) (lf 10200743943)) (node (lf 29139809902597) (lf 3837319128084159971396) (lf 1925227) (lf 109962437656616)))) (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 745539) (lf 15906676941)) (node (lf 647199) (lf 4228243495) (lf 1744981) (lf 17181802716)) (node (lf 12282159251) (lf 101717107974297) (lf 1567303803656110156) (lf 3211559)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 486444291670442020) (lf 14227767303))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 100617059360931) (lf 7315529805) (lf 9372022478413690945710)) (node (lf 2214731785) (lf 4362477609) (lf 14564352199) (lf 1153061708850118878)) (node (lf 119309428072601) (lf 12752076954) (lf 69825498701915) (lf 3260743)) (node (lf 123705863905425) (lf 55531042086981) (lf 9076870068535266394310) (lf 13087473688))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 1695823) (lf 1007735)) (node (lf 1204243) (lf 3691405331) (lf 6510288969) (lf 3187075)) (node (lf 121506572230797) (lf 17114341567) (lf 53332689952801) (lf 3318163)) (node (lf 15235113123) (lf 8412670172895966150788) (lf 7047028777) (lf 1278031))) (node (node (node (lf 110512261111941) (lf 15435874383) (lf 110512261111941) (lf 110512261111941)) (lf 4094042149) (lf 14027432081) (lf 1040503)) (node (lf 10182836929063844724740) (lf 34638307581975) (lf 6376104027) (lf 3162383)) (node (lf 10805829787) (lf 35738356260897) (lf 7181475939) (lf 11274616839)) (node (lf 6778429477) (lf 119310502125765) (lf 8255299691) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1695949) (lf 69826438324327)) (node (lf 1302673) (lf 11879702695) (lf 414379549934633028) (lf 17181802716)) (node (lf 18143619768341) (lf 106115288703145) (lf 121510733455517) (lf 3326247)) (node (lf 10625756950164884619280) (lf 680003) (lf 1062977070778040484) (lf 15301640199))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 7315628109) (lf 17248936113)) (node (lf 5436088337) (lf 106114751783081) (lf 999917878626533526) (lf 1148553160883421374)) (node (lf 972878685320454294) (lf 35738356211759) (lf 12913288357382577569822) (lf 3195211)) (node (lf 8265006124671624741008) (lf 117111747322053) (lf 9076870068535266164902) (lf 116558433779736))) (node (node (node (lf 22541666164741) (lf 13893173320) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 909391) (lf 1007715)) (node (lf 3422740499) (lf 33538661720085) (lf 15101272277) (lf 3260675)) (node (lf 120956816408716) (lf 140200686117039) (lf 436900846807679008) (lf 3244399)) (node (lf 29139809902627) (lf 15503794375) (lf 15638257865) (lf 15302099044))) (node (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 7315365925) (lf 8265082710607389065360) (lf 8523800631)) (node (lf 17044108140563) (lf 531454995955236886) (lf 8255168603) (lf 3293455)) (node (lf 10671579287) (lf 35738289143840) (lf 7181459491) (lf 12214255623)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 15906726059) (lf 100067638165556)))) (node (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 1794255) (lf 13503584176538449985582)) (node (lf 1433735) (lf 16040452267) (lf 414379549934518292) (lf 69827243532351)) (node (lf 396330512580509704) (lf 864792845495992488) (lf 15101305037) (lf 3277117)) (node (lf 123705863954585) (lf 1728707) (lf 61029808136231) (lf 17046683655))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 14832771277) (lf 17248886993)) (node (lf 10805715085) (lf 12953460905) (lf 1108007568218308758) (lf 17249067233)) (node (lf 1269787) (lf 69823350956063) (lf 15101321375) (lf 3178833)) (node (lf 3422871587) (lf 117111478853765) (lf 57731273498697) (lf 139648178307096))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 1342130966160039970) (lf 1958095) (lf 811059)) (node (lf 115459056910483) (lf 32988905898004) (lf 15101272217) (lf 3350935)) (node (lf 4228128799) (lf 17114325175) (lf 141302345441441) (lf 3252619)) (node (lf 55528894275619) (lf 40136939708425) (lf 15638241449) (lf 100066832859176))) (node (node (node (lf 1207006482650996740) (lf 125359358771296) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 486421748326416396) (lf 6107586579) (lf 17114783927)) (node (lf 10256524826167014998022) (lf 105015642742935) (lf 14832853147) (lf 3277077)) (node (lf 14966579351) (lf 106115691389105) (lf 15772475619) (lf 1597447)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 1941613) (lf 109963242962996))))) (node (node (node (node (node (lf 286739) (lf 125356405981236) (lf 286739) (lf 286739)) (lf 1026919682161262724) (lf 876621) (lf 1941739)) (node (node (lf 253969) (lf 139653412798566) (lf 253969) (lf 253969)) (lf 4228259887) (lf 1794259) (lf 8523833435)) (node (lf 100615985504407) (lf 1107989974220062870) (lf 53332555817045) (lf 3326235)) (node (lf 53328528793625) (lf 1153027620231119008) (lf 486445941139456068) (lf 1695751))) (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1053962173398220994) (lf 17114718383)) (node (lf 1187857) (lf 3288719401) (lf 120960574963908) (lf 572024230268092478)) (node (lf 119307280507017) (lf 1556650) (lf 14832738461) (lf 3227973)) (node (lf 106113677893777) (lf 55531042054213) (lf 4353927053985891008550) (lf 100065759117336))) (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 468400752277356552) (lf 15906611405) (lf 1153052362329948336)) (node (lf 11879587985) (lf 3557187619) (lf 5973385289) (lf 17248821441)) (node (lf 14698111123) (lf 12953575607) (lf 1843297) (lf 3277149)) (node (lf 11476967587) (lf 8412670172896167502018) (lf 7047258185) (lf 1278019))) (node (node (node (lf 84122371432581) (lf 15034081376) (lf 84122371432581) (lf 84122371432581)) (lf 3288686629) (lf 12396576851988690042896) (lf 1859795)) (node (lf 46730922074117) (lf 1499191) (lf 123709622395033) (lf 3178765)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 55528894308389) (lf 3837319124235667931144) (lf 7449976939) (lf 11274936360)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 876611) (lf 1941709)) (node (lf 647215) (lf 7449468967) (lf 51132995624981) (lf 2097388)) (node (lf 12282224791) (lf 106115288719529) (lf 123709890978005) (lf 3227943)) (node (lf 53330676293657) (lf 1597507) (lf 486445941139210276) (lf 14228185172))) (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 127005875298467) (lf 5436448781) (lf 17248936173)) (node (lf 3288473609) (lf 3288670225) (lf 14967005335) (lf 1153061708850118846)) (node (lf 119309428007049) (lf 4362575925) (lf 53332690034719) (lf 3293511)) (node (lf 123708011454617) (lf 55531042021381) (lf 9076870068535266394278) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 17046683715) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 663631) (lf 974947)) (node (lf 1543675923) (lf 11289650596080848748562) (lf 53332287234073) (lf 3195139)) (node (lf 87971467575436) (lf 106115691372719) (lf 436900847076180048) (lf 3342687)) (node (lf 1017906985415508131) (lf 1630279) (lf 15638257893) (lf 1695900))) (node (node (node (lf 92919001391241) (lf 15436734566) (lf 92919001391241) (lf 92919001391241)) (lf 7315267621) (lf 15101206729) (lf 974951)) (node (lf 10182981044251920580612) (lf 279253416822489110) (lf 6241869907) (lf 3211535)) (node (lf 10805829783) (lf 35738356162593) (lf 6778806307) (lf 11275395112)) (node (lf 6778298373) (lf 114912455614601) (lf 7449960491) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 1679555) (lf 69826438324271)) (node (lf 1433745) (lf 12819243183) (lf 414379549934632980) (lf 2089087)) (node (lf 18143619768329) (lf 106115288703129) (lf 14832853149) (lf 3195179)) (node (lf 88521357631641) (lf 811075) (lf 1044961022799544484) (lf 15301927012))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 6241755149) (lf 16040730801)) (node (lf 5436219409) (lf 11879702697) (lf 1108007568621060246) (lf 2105599)) (node (lf 972878684850667656) (lf 35738356211743) (lf 15101321435) (lf 3244363)) (node (lf 1335331) (lf 125907840344261) (lf 9076870067985174806694) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 116561655005256) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 1712335) (lf 1007699)) (node (lf 5570224147) (lf 32988906012708) (lf 14564368585) (lf 3285391)) (node (lf 120957017759884) (lf 140200686117023) (lf 436899747296051232) (lf 3285391)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 15638257833) (lf 15436316774))) (node (node (node (lf 6198790635083801870468) (lf 125358553464916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 270242368740163596) (lf 1728595) (lf 7986798647)) (node (lf 30238247673875) (lf 531458844581478422) (lf 4501428942933745877018) (lf 3326223)) (node (lf 12819095707) (lf 292768064666468384) (lf 15504023779) (lf 12214919222)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 16040943787) (lf 105565196386356)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952419553286) (lf 1925327) (lf 16040943847)) (node (lf 1433759) (lf 12819226791) (lf 121510330785989) (lf 69826438225983)) (node (lf 396334361072549896) (lf 833265998702641304) (lf 15101304989) (lf 3277119)) (node (lf 123708011454623) (lf 1859779) (lf 4353927054535982596166) (lf 17046757502))) (node (node (node (lf 882795696314450053) (lf 14227767363) (lf 882795696314450053) (lf 882795696314450053)) (lf 216195324652584968) (lf 15906513101) (lf 17248886961)) (node (lf 11879456909) (lf 11879653521) (lf 1777753) (lf 17249067201)) (node (lf 155037179535378) (lf 69823216672815) (lf 140202833862815) (lf 3211601)) (node (lf 6644097059) (lf 125907571875973) (lf 57731273498665) (lf 11275567144))) (node (node (node (lf 40134926016521) (lf 139651399532616) (lf 40134926016521) (lf 40134926016521)) (lf 11745452195) (lf 1712209) (lf 679987)) (node (lf 29138736029715) (lf 12349513892) (lf 14564270233) (lf 3178761)) (node (lf 6375612447) (lf 17114325167) (lf 9445746397716005191888) (lf 3187075)) (node (lf 3557105701) (lf 44535120453641) (lf 128108474212521) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 486421747923714060) (lf 12470404363979179180050) (lf 2023655)) (node (lf 10256632912558071889926) (lf 855785096552431766) (lf 14967070931) (lf 3211543)) (node (lf 14966841503) (lf 141300197744825) (lf 15504007331) (lf 1105987)) (node (lf 125906229436549) (lf 8560262142083443753096) (lf 7315742821) (lf 12080242740))))) (node (node (node (node (node (lf 548899) (lf 126455917625396) (lf 548899) (lf 548899)) (lf 1026919682362613892) (lf 745551) (lf 15906726117)) (node (lf 647185) (lf 7449485359) (lf 1728659) (lf 1702429936633856090)) (node (lf 10671562903) (lf 106115288719541) (lf 53332555767885) (lf 3178785)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 486445941139456036) (lf 1105999))) (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 5436448837) (lf 140203773485287)) (node (lf 1140957193) (lf 4362477615) (lf 120960776315076) (lf 572022031244836926)) (node (lf 119309428007063) (lf 1556634) (lf 8265136760400524181660) (lf 3211591)) (node (lf 123708011454621) (lf 46734143692805) (lf 128108608643271) (lf 105563317338136))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 14832738445) (lf 1153052362061512880)) (node (lf 14027202705) (lf 3557187603) (lf 48933972287513) (lf 17248821441)) (node (lf 981871590655615122) (lf 12953575599) (lf 53332690051153) (lf 3211615)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 7047258153) (lf 1597596))) (node (node (node (lf 92919001325701) (lf 15301640271) (lf 92919001325701) (lf 92919001325701)) (lf 4094042155) (lf 14027432137) (lf 16510632146)) (node (lf 46732801155093) (lf 34638307680279) (lf 1008925627771322520) (lf 3195149)) (node (lf 6375858207) (lf 1581121) (lf 1859683) (lf 1277959)) (node (lf 55528088969221) (lf 3837319128084159971336) (lf 7315742763) (lf 13892911144)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 876635) (lf 15906676941)) (node (lf 9961593105864873607174) (lf 7449600047) (lf 46734814781461) (lf 2097372)) (node (lf 6715326495144419672198) (lf 106115288719513) (lf 15101305051) (lf 3260711)) (node (lf 53330676293649) (lf 565315) (lf 130307497435301) (lf 15033171975))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 6241755205) (lf 16040960209)) (node (lf 5435957257) (lf 4362477585) (lf 14161600663) (lf 1153061708849987774)) (node (lf 828750302635278472) (lf 173727132655668) (lf 69825498701855) (lf 3342663)) (node (lf 123708011454609) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 10201194520))) (node (node (node (lf 1630343) (lf 17047249022) (lf 1630343) (lf 1630343)) (lf 128105521160357) (lf 647239) (lf 974931)) (node (lf 3422724115) (lf 1482805) (lf 6510288921) (lf 3227907)) (node (lf 120957017759898) (lf 106115691372703) (lf 436900847076180000) (lf 3309933)) (node (lf 1351717) (lf 12027628456416746422278) (lf 128108608659657) (lf 14228357204))) (node (node (node (lf 110511187435657) (lf 17046683727) (lf 110511187435657) (lf 110511187435657)) (lf 7315365937) (lf 123709085524113) (lf 974903)) (node (lf 10182981059645083369476) (lf 531458844581576742) (lf 8255152219) (lf 3244303)) (node (lf 12819112095) (lf 35738221944865) (lf 7181492323) (lf 12080021511)) (node (lf 55528894275589) (lf 119310502125705) (lf 4501501009324950700074) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 1794253) (lf 69826438291503)) (node (lf 1695889) (lf 11745452199) (lf 396363501956268052) (lf 69827243663455)) (node (lf 18143619751945) (lf 101716973658265) (lf 15101305045) (lf 3309867)) (node (lf 106113677910173) (lf 1614019) (lf 1062975421309026468) (lf 15435874311))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 7315496973) (lf 17248919785)) (node (lf 2951695242168969035784) (lf 12953460911) (lf 1108004269683425430) (lf 17249067233)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 140202833862875) (lf 3260747)) (node (lf 2617548835) (lf 112713432342661) (lf 1908841) (lf 125354526933016))) (node (node (node (lf 40134925950981) (lf 123158724870216) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 1695943) (lf 1007667)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 14564368537) (lf 3293443)) (node (lf 1302559) (lf 12819292335) (lf 141302345490653) (lf 3309935)) (node (lf 3557072931) (lf 1646665) (lf 128108608430249) (lf 17046929534))) (node (node (node (lf 7379454313395251101828) (lf 126458065109076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 486421748326416420) (lf 6107603027) (lf 17114783975)) (node (lf 30238650343447) (lf 105015777091751) (lf 14967087323) (lf 3178773)) (node (lf 14966579355) (lf 35738289045536) (lf 15772459235) (lf 12885426183)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 15772442795) (lf 12080144436)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 1794243) (lf 17114718443)) (node (lf 1695903) (lf 16040452263) (lf 990910679573217476) (lf 572024230805094494)) (node (lf 396334361072533512) (lf 864792845495894168) (lf 14832804045) (lf 3350935)) (node (lf 88521223381137) (lf 1613893) (lf 4353927054535982596134) (lf 10470227992))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 468400752277372964) (lf 14832738501) (lf 1153052362330144976)) (node (lf 14026940557) (lf 12953460881) (lf 53332287332425) (lf 141304358772929)) (node (lf 10671595675) (lf 69823216672799) (lf 17114587355) (lf 3342673)) (node (lf 3422904355) (lf 125908377247941) (lf 7047274569) (lf 12080873524))) (node (node (node (lf 40134926082057) (lf 14227767375) (lf 40134926082057) (lf 40134926082057)) (lf 15772016811) (lf 53331750395977) (lf 549504032302579762)) (node (lf 46730922074131) (lf 1507509) (lf 123709622493385) (lf 3211529)) (node (lf 2080595991) (lf 17114325151) (lf 9445746397716005191840) (lf 3195259)) (node (lf 2751766533) (lf 44535120437257) (lf 15638012073) (lf 11274838056))) (node (node (node (lf 112710479126669) (lf 139653010145376) (lf 112710479126669) (lf 112710479126669)) (lf 486421748326367244) (lf 1745107) (lf 16577781943)) (node (lf 10256632915856606773254) (lf 1107989974287311014) (lf 14967070875) (lf 3227927)) (node (lf 8191210140627843104918) (lf 141300197695649) (lf 15772442787) (lf 1597575)) (node (lf 810740302977712260) (lf 647245) (lf 7315693645) (lf 13893009460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba443c3b9093d 0x2226109859f0cb6 0x98c210c4210039 0x8a412a488b838a) (w 0xd7c051488d8baa 0x2436d86d8911f 0x1b3c3ad87348db3 0xeac448c0090822)) (q (w 0x143c28d84249127 0x225e16182d6912b 0x1b3a44cc4850975 0x1bb2367c0090da2) (w 0x2404786cd0ec2 0x226e0f085868da3 0x1224333489d8ad2 0x22860c68372913f))) (q (q (w 0x1aba451c1e505a9 0x19d444448a586b6 0x229e1cf84969113 0x28a454c21305dd) (w 0xb520cec19d035e 0x77416a48ab83d6 0x23c36d86f4915b 0x53237ac72f0db7)) (q (w 0x196c17948af8646 0x1b72458c6750b3e 0x23c03186eb0eba 0x22d62e0885a9167) (w 0xb8245bc1ab0145 0x120c25042e183f2 0x22ee23f84b09173 0x1a4245ec2130b3d)))) (q (q (q (w 0x36408748bf8a46 0x11fc25b40d982e6 0x230e19b83709183 0x1a3a462c5170941) (w 0x146425048c78a46 0x1bb43b087329193 0x1c3a465c08f0822 0x1764402470f8eaa)) (q (w 0x233e2368564919b 0x23463c688610145 0x1fd241fc83f0039 0x1c52469c3170632) (w 0x1b1c32447158ec2 0x199425148d588da 0xfe421c83ca91af 0xc5c16f48d987f6))) (q (q (w 0x23760b780a291b7 0xb6246fc3490145 0xe641fc48e18586 0x239600e88e3872e) (w 0x239e2b485b90b11 0x23a61e9867d096d 0x1ab2395c7550e55 0x10fc34548eb8c42)) (q (w 0x18242c948ed8882 0x19b41e987ee91df 0x23ce2ba859091e3 0x23d623f8679096d) (w 0xc0247bc2990145 0xd5405148f9868a 0x13942b248fb86a6 0x23f628e81a308da))))) (q (q (q (q (w 0x9d413f85e704b5 0x8941ab82fc8bcf 0x24061ad830091ff 0x23da481c5670b11) (w 0x23de193832902de 0xd1c46f490582d6 0x4fc1ac8326868f 0x148c23f84a091bf)) (q (w 0x24261988326920f 0x242e29c86790d5d 0x223a486c609105d 0xaec1c5488f86ba) (w 0x24462ef8254921f 0x164a489c7330821 0x14743cf49158af2 0xf4c25d49178d1e))) (q (q (w 0x246e36088729233 0x247632886570d45 0x1a96353864b0d49 0x1a9e0bb84ff0a85) (w 0x247e2f285e90b09 0xf4c47486650b61 0x248e3b086cc9243 0x1042492c5690b0d)) (q (w 0x28a365c6cb0e62 0xadc051473188e2 0x15dc2c842b7857e 0x28a494c603124f) (w 0x1214258492b856a 0x181431f492d8a6a 0x24c6304868a925f 0x24ce0fd83c30b29)))) (q (q (q (w 0x15d41dc85cf0b29 0x24de24084a4926b 0x3b4364875d0ded 0x31405140ed8012) (w 0x1bc43aa871c818b 0xd0e04783430e3b 0x24e622285f30849 0x806100800f040d)) (q (w 0xb6a103c345064d 0x144449b493b81ce 0x84c2e18240926f 0x24fe19688c2927b) (w 0x25062de8213047d 0x250e021804505e5 0x16c2454c6751151 0x15d433e83d30b9e))) (q (q (w 0x251e0848132928b 0x16520cdc19b116d 0x225434548b7877a 0x1b0443f48958aee) (w 0x104436a87369293 0x1cde0ef82448dab 0x19224a5c22105fd 0xa8c1c0494d8bbe)) (q (w 0x254607382d8929f 0x164a4a9c0e7092d 0xc4418049558ba2 0x19b444249578212) (w 0x12fc1d2849a92b3 0x162432c849692b7 0x130c0c6811892bb 0x2586104823e92bf)))))) (q (q (q (q (q (w 0x16124b1c109096d 0x1cd420849658ad2 0x259e337881e8e6b 0x9124b4c5cd0b25) (w 0xc4c16e496b8556 0xed42ec859092db 0x25c6155837892df 0x23a4b9c5690b39)) (q (w 0x197424a46ed8dda 0x25924bbc2d912eb 0x7944704965874a 0x3dc07a86d092f3) (w 0x25f632a849492f7 0x47a4bfc07307f1 0xfbc25d498181ce 0x17d432143ef896a))) (q (q (w 0xc0414e88dc9307 0x137c25348dd8606 0x135425049858a32 0x148c250498788fe) (w 0x262e26a89069313 0x1a424c6c2c305e5 0x824182498f8bf6 0x1ce639c84109323)) (q (w 0x148c4c9c47f0949 0x12e42428542932b 0x18343454997896e 0x1a3427c89389333) (w 0x199a27cc39b0d1e 0x266e33b89398afa 0x267633b86210b55 0x124a370c75b0dc1)))) (q (q (q (w 0x1cc12a499f873e 0x268e07381909343 0x22392c75b0e49 0x53a364c75d0d92) (w 0x7ec2c949a58282 0x26a62fa8262934f 0xb5a4d5c6810ccd 0x15d44ce497592ea)) (q (w 0x26be31086aa935b 0xe2a4d8c65105ad 0x18a42d649b38572 0x19542494227844e) (w 0x26d61a583868c53 0x26de22d84550c8d 0x164a487c319121d 0x176c4dcc6030aee))) (q (q (w 0xd841b180a29377 0xd8e16182d486c3 0x26f63b685cb0f05 0xfca45ac8b50fc5) (w 0x1fba4dfc3970732 0x22d645a85cb0b7e 0x1fb24e0c66f1039 0x28a4e1c1eb03ba)) (q (w 0x25624e2c34f069a 0x17c421249598cd6 0x271e3238649088a 0xe124e4c101025d) (w 0x16224e5c30f068a 0xb62247c659091e 0x189435849cd83ca 0x15640d7819d11f6))))) (q (q (q (q (w 0x6be0c08386833b 0x15662e986210c8d 0xe1a1e5c3970795 0x26fc4e346b1868e) (w 0x271e16182ee937f 0x22a24e7c4fb064d 0x73c12949d18586 0x130426487b493a7)) (q (w 0x259e335896693ab 0x23a378c7550de1 0x4c21a0c3410e3a 0xf4c25c471d80a2) (w 0x198c25c49d78cfa 0x11542b144b38966 0x1d7438344b988b2 0x23c0c887078dd6))) (q (q (w 0x276630885b48323 0x276e2ba867d0b69 0x23a4eec5290965 0x17342c847078e0e) (w 0x4fc19349df8aea 0x278e1a582b713c3 0x1f9a4f2c48f0925 0x278c4da49e78bb6)) (q (w 0x278e2f98324936b 0x4624f4c0e712ed 0x7943db49eb81ce 0x13417e49ed8f42) (w 0x19ec18249ef8096 0x27c6025804d0f3a 0x1aba4f4c4c913d1 0x43418049f389ee)))) (q (q (q (w 0x1d843a849f58d02 0x104620886190e66 0x1572399c5290d45 0x27de29c846d09b2) (w 0x161c4fcc65b05b1 0x27f632d858693f7 0x16324ffc0e705ad 0xe941f14a01874a)) (q (w 0x281610982409407 0x1aca366c6cd0011 0x248c37e4a078cf6 0x1bc404749238012) (w 0x25fa504c7010de3 0xf4c2d5497f87a6 0x15a42cf4a0b8cfa 0x11be23780a2941b))) (q (q (w 0x1a9a06cc04b01b1 0xa6c4d446a788b2 0xf561cc83d49353 0x1602315c45b0c55) (w 0xe5c1e44581873a 0xf161cb83c48793 0x8c22a1c4590a85 0x1341194231809a)) (q (w 0x43e025810e8467 0x1d2239c45508e5 0x12403b40758092 0xf1e1cb83c680ef) (w 0x3ea503c35b140d 0x10c07e40fb8086 0x3fe02180fe81fb 0xf421e7c047079d))))))) (q (q (q (q (q (q (w 0x10403043d1808e 0x18e020806280c3 0x14c21d7c38f075d 0x1144299453188a2) (w 0x186622986188a67 0x11921d8c38f0761 0x114c30d4465889a 0x11f61c9847c8c37)) (q (w 0x86a10ec0450439 0x11410c421b808a 0x87e022821e8433 0x89a492c5b91249) (w 0x19f449042278cee 0x22561ce88949243 0x22ca4c0c4c91301 0x16f444e48b38082))) (q (q (w 0x236647188d8913b 0x1042471c09f1209 0x1b1c0ce441188a6 0x2416021897a833b) (w 0x224bdc9b7137d 0x1b5c00446d38da6 0x1b5e377808e8013 0x23a375c6eb011d)) (q (w 0x1c64166408f8de6 0x11f63a0847c859b 0x1baa343c75f0d0d 0x1d8437346eb8eba) (w 0x1bbe3b086f88dcf 0x1d0a379c7610e45 0x1d8436646f98ec2 0x1c663b089128d9b)))) (q (q (q (w 0x1ca2343c7610d0d 0x1d6c37f47238eb6 0x1c363ad870c8dff 0x1cb2369c7550da5) (w 0x1d2c00447298e96 0x23e3a5808e8013 0x1b8a23ec74b08f9 0x1c7c38146e38e3e)) (q (w 0x1c1638f87048e07 0x72389c71f0e25 0xe5c00e439d873a 0x105620a801c872f) (w 0x721cdc39b0039 0xe6400e438d871a 0x107e20f801c8733 0x7238fc77b0039))) (q (q (w 0x20dc00e472d9076 0x1d0e3f0801c8e83 0x723a5c84f0039 0x1f1c00e4755908e) (w 0x1d76425801c8eb7 0x723afc7f90039 0x203c00e47619046 0x1eae3d5801c8ef7)) (q (w 0x109200ec8430039 0x4421240198032 0x6e00d84248023 0xf3a212c77f0849) (w 0xe441e843cf8722 0xf3e22783ce87a3 0xf521e8c44f07a1 0x1df41c643d588ae))))) (q (q (q (q (w 0xe660278398871b 0x1cb238fc03f0e3d 0x1e24212472d8f0e 0x1d063c18740884b) (w 0x1d2a3a1c76d0e85 0x1e543aa474b8f3a 0x1d6e3b4875a8eab 0x20fa3aec7990eb9)) (q (w 0x1dc43af47698f1a 0x1d863bc87608ebf 0x1eaa3bdc7750ef5 0x1e4400e47658eca) (w 0x1dfe04c88e2803b 0x12923c4c6bd1369 0x643b4478d872e 0x1f1e0a2841e8f57))) (q (q (w 0x16be2d786610b65 0x1f4a3f0c2c305e1 0x197a3fcc7bd03ca 0xd6c192480f8ad6) (w 0x1f1e3e383269047 0x20de22284410949 0x20ee16282c70d9d 0x20fe03784710191)) (q (w 0x12cc25a867d07a9 0x133c26587ac9087 0x1ed42688856908f 0x134442e4847908e) (w 0x133c43f484b8f76 0xd242a1484f8f76 0x1cb436843498696 0x15ec2fc438d871a)))) (q (q (q (w 0x1e3c36848e38c4e 0x1b42489c84110c6 0x1faa4dac7e50fbe 0x16aa4dfc87b0b8e) (w 0x912313c6770c4e 0x1bd41e84a0f83c2 0x7441204a11889e 0x82c4824a138416)) (q (w 0x6c3d54a15841e 0x6c00c875a8f57 0x9fe03c827e942f 0x12ca50cc6650961) (w 0x19942d54a1b879a 0x23c3ab8618943b 0x12dc3548a1c943f 0x443b046a98966))) (q (q (w 0x1d7a50ec01b0032 0x288600d80190022 0x1d52511c4790929 0x3d406b4a258032) (w 0x62c08f40d788f2 0x14bc4654a2780b2 0x1e40aa4a298a56 0x17241d2895c9457)) (q (w 0x28be2b485a0945b 0x28c633a82130b7a 0x28ce231845f1451 0x28d628285070e71) (w 0xe942c44a378db2 0x38407488909473 0x28f61cf85889477 0x12c251fc29d0465)))))) (q (q (q (q (q (w 0x1dea520c10d0a86 0x205400d80110032 0x29160c687d09487 0x226a510c7ff1441) (w 0x181c5104a478bf6 0x1b2c39d4a498c1e 0x16f42c34a4b88ca 0xcec36b4a4d8ad2)) (q (w 0x14bc07f4a4f8672 0x290652084b694a3 0x294e02180410235 0x285a234c4690c91) (w 0x20a450e4a178022 0x1eae00887aa943b 0x16b252ac6070d21 0x161c11f85670412))) (q (q (w 0xed42e7859094af 0x11dc2828494876b 0x296e386821e94b3 0x1d0a1a7c34f056d) (w 0x2976008801b0032 0x29724ecc20913b1 0xe7c01e4a5d8fce 0x114c228869e94bf)) (q (w 0x56c0ae86a294c3 0x125c21783b094c7 0x1c843668479092a 0x3fa532c6eb0dda) (w 0x299e23c89239246 0x11dc282852b09e9 0x11dc275849494d3 0x1b0c35a883294d7)))) (q (q (q (w 0x29be360886294db 0x125a538c2a3047d 0x14c2539c393071e 0x14c653586f10e92) (w 0x142636a87450a11 0x10be24a842f092d 0x11442a94a758e32 0xe743334a77889a)) (q (w 0x14c08f4a798736 0x29f635a886e94f7 0x29fe21484270935 0xb7a4a4c6b51291) (w 0x10408e4a81860e 0x15c42d04a838086 0x2a1e282854e950b 0x2a2611f80250485))) (q (q (w 0x1254217c42f0a11 0x62408f450994d6 0x1b3c5274a6b80b2 0x264619889909517) (w 0xb72546c1630231 0x7542c34a8f860e 0x2a4e41d87349523 0x1bb254ac1e513f5)) (q (w 0x1fca54bc33f067a 0x6341bc4a998cde 0x2a7630487d29537 0x289254fc6091009) (w 0x21a4306801b0022 0x2a863068a1c944b 0x2892551c2ad0489 0x21843d54a258c12))))) (q (q (q (q (w 0x37c07981188f57 0x6dc12140f38992 0x10dc03d4aa5848a 0xf1a553c27704ea) (w 0x62436b4aa98bb2 0xbbc50a82f09557 0x744105823e955b 0x1cde0298736955f)) (q (w 0xe12558caaf0d9e 0xd3e183838b069e 0x199a48cc67d1231 0x1e4c4654ab3890a) (w 0x232a55ac867108a 0x164a529ca5314e6 0x2a4255bc5750b9e 0x250c3b94a918ada))) (q (q (w 0xe4c1c784929287 0x1134228854c9573 0x2af602f83e69577 0x1a8255fc4d110a9) (w 0x2c408f46158c2a 0xeb40f3895c9583 0x15f411685ac9587 0xce41b84ac58cfe)) (q (w 0xaac54d42a98552 0x2b261758242958f 0x232a565c539135d 0x1b3a566c7670f8a) (w 0x8fa567c7350ada 0x153a568c28d050e 0x226a569c15902ca 0xf4c42b4ad58ad6)))) (q (q (q (w 0x2b66041815495af 0x23a256dc5e90cbd 0x124a56ec10b090e 0x8c256fc5850cb2) (w 0xe84465429f853e 0x2b8625f849b14b2 0x2b8e19b86730d45 0x1652572c2130485)) (q (w 0x250246bc3b911ae 0xb2c3664ae783c2 0x9840e64ae98592 0x2bb6185830295d7) (w 0x1a8256ac5fd15a9 0x14f42374aef8cae 0xff2237c55f0aca 0x1bd41e7453d88da))) (q (q (w 0x157e2cf859d0422 0x1cd22b2c1e50b11 0x159237ac3cf0e46 0xbc22b2c1e513f2) (w 0x24aa4fcc2c3066e 0x724131492b857a 0x2bce0a0832695e3 0x2bc257ac1ef05b1)) (q (w 0x1c9c1e74af1852e 0x1c0407d4af78d9a 0xbcc17786d302c6 0x2bee0c3837295f3) (w 0x176c4774afd866a 0x2c06304868c95ff 0x2b9a2b2c0e70ac9 0x6944d94ae78556)))))))) (q (q (q (q (q (q (q (w 0x2c0e0c683769367 0x28ea582c03b078d 0x293251dc5050a0e 0x14442504a4d83ca) (w 0x2c262bd8666960f 0xf8a585c0f10965 0x1a144654b0d8746 0x127e23f849e961f)) (q (w 0x1ea587c683161d 0x1642588c6eb0dca 0x5f44fa4b05960a 0xb8a4fac4b3132e) (w 0x18dc3484b13839e 0x8b41824b158d1e 0x19844b14b178cfe 0xcec4654b198cca))) (q (q (w 0xee42534b1b8672 0x2c7e1d28564963b 0xb5a590c9fd05a9 0x1b5c366883b01ba) (w 0x38c41d4b238dda 0xde2592c2db05aa 0x2ca61588b27831e 0x2bf4199818f1195)) (q (w 0xb52595c37106f2 0xb0c1b882ef046e 0xcdc33989c6846f 0x2b26564811c965b) (w 0x2cbe06f80e50d99 0x1aa2598cae90dd9 0x82c36846a987a6 0x75c5914b33841e)))) (q (q (q (w 0x2bc0558552966b 0x1aac0be86ac966f 0x1aaa59cc6210cee 0x2cf629c8b3b8d76) (w 0x1cc24d6c5cd1359 0x20a398c5591672 0x111e0a7814d088e 0x16b259fc1970145)) (q (w 0x282a5a0c61d0af6 0x2cfa5a1c61d0af6 0x18343484b3f834a 0x1b3a5a3c525168b) (w 0x196c2c44b4983b6 0x196c4514b4b85aa 0x1ad433b88ea9147 0x19fc18882fe969b))) (q (q (w 0x59c36b4b4f8452 0xa142aa854f016a 0x4e40b6813496a3 0x1b2439083ae96a7) (w 0xadc1a9873096ab 0x1cc659c867711d6 0x23ae1d284c512b9 0x2d5e2fd85030d25)) (q (w 0x42434084d71181 0x2b3e2b58ace96b3 0x2d6e24b86590b09 0x79416380dd05b1) (w 0x2d7e18a82de96bb 0x2d8614c829d0399 0x133602f84cd023d 0x19f42eb83d30b65))))) (q (q (q (q (w 0x3160b580c48b67 0x2d8e118867f0465 0x16c23e6c7cd142d 0x15d40fd81f30732) (w 0x2c7e2e48b1e942f 0x16d25b2c00f0465 0x23125b3c57b0c3a 0x63426648c589a6)) (q (w 0xe4c1c7849896d3 0x116c22c86aa8933 0x1bb429786a296d7 0x1ab25b6c673152e) (w 0x98a5b7c3530c4a 0xd141c14b718be6 0x2dd614c826296e7 0xe025bbc3d307f1))) (q (q (w 0x11041e54b79967e 0x2df6281868e96f7 0x1aca477c1f911dd 0x7dc3a54b7f9352) (w 0x185c3504b8183e2 0x81a338c6710672 0x2de415c80a302e6 0xd1418082ff044a)) (q (w 0xae60eb86ce82e7 0x2de6025804d0605 0x128c250843f0791 0x7c40fb839a9707) (w 0x2e1e1ad86ac970b 0x12ea5c4c6a70975 0x5e417f4b8b82fa 0xea44484b8d8606)))) (q (q (q (w 0x118c2a94b8f8746 0x118c0c785549723 0x121c08584ba9727 0x28be2dd8a2e972b) (w 0xe0c1c282b3167d 0x2e662928692972f 0x2e6e112835705fd 0x159c32c88a70b29)) (q (w 0x2e76303868c914f 0x26ce5cb89b31389 0x1bd2493c5dd124d 0xd1417f46f58a56) (w 0x27d423f84e6972f 0x2dd41944b9f8976 0x5c00684230f8e 0x7141314145828a))) (q (q (w 0x5f427e85428f8f 0x15a42dd858689fb 0x6c00c874a96eb 0xee42514ba190e2) (w 0x2e9601180ec9747 0x28e62b485bb1471 0x2cc25d3c6db1469 0x8ca598c05900a6)) (q (w 0x445d04ba98392 0xa842fc4ba190e2 0x19863308bab8532 0x189a1eac04f07a9) (w 0x18244ef46278af6 0x2d0e2e98b4293bf 0x1dfa5cac6811729 0x11c508477f8126)))))) (q (q (q (q (q (w 0x182e305896e9423 0x29a21dac5750769 0x15d44b4496f8d0a 0x258e340896292d3) (w 0x2dba534c6791679 0x16ec4b24b3d8d7a 0x35e16580d68b77 0x285a4b2c6c30d1d)) (q (w 0x2de446e4a178ba2 0x26d63b589b491bb 0x2b32520c6811481 0x10c5334acd8f96) (w 0x1cc635a873094cf 0x2d52354c6770d51 0xc344d94b55871e 0x5ce18681729367))) (q (q (w 0x28a237ac4510de9 0x1c7c1c64a2988a2 0x11be25c846e871b 0x28ca25cc0451665) (w 0xe3c5c74a3388a2 0x2cc60208b309667 0x14225a8ca7716a1 0x1144298450988a2)) (q (w 0x126624c8ae08a63 0x16ba532ca7314c9 0x16ba570c45708b6 0x2baa5b7c04d009e) (w 0x11fc4624aeb8afe 0x5160098144918b 0x299a06bc0df01ad 0xe4437a4a678726)))) (q (q (q (w 0x142653985088deb 0x17ec539c1eb0b0d 0x14060a18500971f 0x27e25d6c14302a5) (w 0x172450749f98ce6 0x2ebe48e88a8941f 0x1b3a0c9c7070325 0x206a383c1e303a6)) (q (w 0x26925d8c883066e 0x181434649a58346 0x2ed63028a429767 0x14543474bb78a2a) (w 0x2eee066811c9773 0x2eda5dec143064d 0x2ede361868d088a 0x2aa25dfc6030b2d))) (q (q (w 0x2aa62cb8593087e 0x4723abc08f0ead 0x1a7a5e0c18b00b2 0x1a4a5e1c6a3051e) (w 0x4fc0a74bc58c0a 0x50c5214bc7976e 0xadc36186b09793 0x1ac63ba8815178e)) (q (w 0xb6a5e3c1f505c5 0x50c0a84bcb83d6 0x2f3630f864482a3 0x53c3618bc51791) (w 0x1ac45db815500fe 0x2f2616f87f28d63 0x19025e7c6c30705 0x1a3a5e8c647087a))))) (q (q (q (q (w 0x2f3c3588bb706fe 0x20543ba8197056e 0x1bd42ce437f8d62 0x6941a3837e976f) (w 0xdfe3ba88150d62 0xc92358c51d0d1d 0x183c5214bcf8696 0x288a5e9ca550d22)) (q (w 0x3945614bd581be 0x2f66073849497af 0x53c0a980bb0105 0x1a34222868e97b7) (w 0x2f760e78586888b 0x1b3252dca5b149d 0xbba5efcab901c2 0x21d25f0c65b0c9a))) (q (q (w 0x16d25f1c7e90b8e 0xbb25f2c5f107a6 0x201a176c2f50ca2 0x6a17ac88103ca) (w 0x1ffa5f3c5250a2a 0x3d41794be985c6 0xaec4db4beb8596 0x77413b4bed8bb6)) (q (w 0x7ac5f44bef8556 0x24925f4c5fb124a 0x17545704bf183d6 0x2fa65f4886d17e7) (w 0xe9443088c70f99 0x104c2e988530b1a 0x16dc0f0841b083a 0x2fde492886c97eb)))) (q (q (q (w 0x7842fd863717ea 0x2b845fb4bf58fce 0x2fa43f381e117ea 0x98c57881c50bf6) (w 0x106c050841d144a 0x2fd634a836497d3 0x29cc3ff8bdd05c5 0xb7a539c5690b72)) (q (w 0x17ec5394bdd8626 0x2fe618482dc94e7 0x73c0f58bfb8ffe 0x2ffe18482de97fb) (w 0x28925b5c6b516d5 0x21b420d841d14e6 0x91c16e4bf397e6 0x29cc4364247936e))) (q (q (w 0x91c600c5d514e7 0x2054151893e848f 0x21b42ea8229136e 0x29ca49fc1eb124a) (w 0x29ce4388b6b0cee 0x92e126824b136d 0x29cc123893f0ffd 0x1074512824b0bf6)) (q (w 0x21a2123cbf30836 0xaec5f686471802 0x115422d82471052 0x27c1b28324848f) (w 0x2ff45fb424b8142 0x289435a824b0452 0x2fa42fd841b083a 0x1f9c5f982470d86))))))) (q (q (q (q (q (q (w 0x92e06682f2848f 0x21b4126c96115c1 0x17ec0f082ab124a 0x182441488690b8e) (w 0x171c126493f848e 0xa8c0f08bf710d2 0x17ec22a845b0c8e 0x182449f86c310d2)) (q (w 0x3c4176424d848e 0x19f40f08bf6927f 0x11fc07884ba92c3 0x16d4430820905e6) (w 0x214c2b3865b074a 0x21b42e9889b0b1a 0x115c22c845b124a 0x258433781e10b6e))) (q (q (w 0x1ec24b0c869102a 0x824120805f16b2 0x116c44d85670b6a 0x2804430867f08ae) (w 0x21b42e981e110a6 0x91c2fd8961113a 0x91e434824d0b6e 0x19a43358b6b10e1)) (q (w 0x91e3048246849b 0x1a3222bc10911f1 0x218641486c3048e 0xbb2436c30b05bd) (w 0xaac1b849618426 0x1f1e3e38324936f 0x36a539c18f0db5 0xbe60a08af305f2)))) (q (q (q (w 0x228250cca190b69 0x279c4344ae18662 0xb0c1b188ad03d6 0x20ec36b49e7865a) (w 0x63c0c3828b00ae 0x25c41b8823f048a 0x214c0ee88ad0556 0x112c2ed85d90fce)) (q (w 0xcb42db88390f0a 0x2c9e1578b2690a7 0x14ac3518b59949e 0xc4438883b0e6a) (w 0x16242ff85fd140e 0xb6c32b865b13fa 0x214c43481eb05aa 0x116c19689e7102a))) (q (q (w 0x20e43c2844b08b2 0x1f1a225c8650b6e 0xb7c171830b06ca 0x1166050809f083a) (w 0xc9413181c505c5 0x1f9a3c2c0a1083a 0xd941bb82ab17fe 0x1ec40c687850662)) (q (w 0x1ffc34686b508b2 0x91c050809f0896 0x2184126886506ce 0x9362818690813f) (w 0x1a4a225c6b50d19 0x104c3e687858a3a 0x91c360841b083a 0x1a044a5409f813e))))) (q (q (q (q (w 0x107416082630622 0xc9440a80a1012e 0xa8c1b88331066e 0x21c436188290c86) (w 0x1154123863f0d6a 0x11643ff441388b6 0x1ad42098829065a 0x115422d863f0d86)) (q (w 0x7145fd4413848e 0x10741608263065a 0xc9441480a1012e 0xddc1988337102a) (w 0x104c3d8818d06f2 0x219443888290546 0x18fc36186b50d82 0x91c22a845b0c86))) (q (q (w 0x77416d4097813e 0x2860fc8afe813f 0x128a123c4830735 0x17ec13c42c188fe) (w 0x106e281898e8827 0x107636986fb01dd 0x1b4222ac39f0b19 0x1c8c1e741b7836e)) (q (w 0x116e340895688b3 0x254a368c3a10925 0x121c17c47b1874a 0x144428f87cc85f3) (w 0x148c3c547c78a46 0x153c21485528fcf 0x174c23683f28853 0xef61de83968fff)))) (q (q (q (w 0x20564408b1f10b5 0x20a60f2865112a1 0x221a280c4850a01 0x263c2c2483989aa) (w 0x193c2638bd890a7 0x2196073895e90c3 0x64008842514f1 0x12d2434c097139e)) (q (w 0xedc5bb48718d4e 0x25c051406b80d6 0xd1e04b83468147 0x66a47bc09711ed) (w 0x25c44a419b812e 0xade04b82b6912b 0x265a27cc09709f1 0x25c46e494b812e))) (q (q (w 0x1e2604b878891bb 0x23ea0cec0970339 0x25c44748fb812e 0xd8604b8360911f) (w 0x6a4abc0971389 0x25c00c401b812e 0x4604b80108033 0x24aa1a7c097069d)) (q (w 0x25c398492b812e 0x265e04b8b3e8e63 0x26ca4e2c09713e9 0x25c0b949b3812e) (w 0x31604b80c482e7 0x2f9a4f3c097173d 0x11fc41c4097812e 0x27d60f48b349073)))))) (q (q (q (q (q (w 0x281e2aa84eb0a65 0x297259ac74d0a65 0x63408e4b3f8902 0x2dde28184a696d7) (w 0x16b2263c4c70f61 0x70c1184b9f8c42 0x226629f889897cf 0x4725f4c2851645)) (q (w 0x14543d54bed82c6 0x21fc28e87d697e7 0x21cc28e87ce97ef 0x21cc263887a97f7) (w 0x2c7c43c4bfd8c9e 0x21e258fc7f11106 0x26c2430c66b10c2 0x2c7c42e49b181ce))) (q (q (w 0x150431280a2963f 0xd861b086af0d5a 0x3006025804f096d 0x22ec52084f70941) (w 0xf4c4b3866908fe 0x27ac43c4c0392b2 0xf4c4e280f11806 0x213c4ac89670cd2)) (q (w 0x20cc43f818d0222 0x241c3eb49c58cd6 0x217402f898110f2 0x20cc43f818d138a) (w 0x2acc5d049c58cd6 0x27ae5a185750c16 0x220a4e6c6511399 0x21e407389cd13d6)))) (q (q (q (w 0x19ac4ac866909aa 0x13a40ab85429807 0x1c0c2a7850b01fe 0x1c9c39785290df2) (w 0x117c1e683d113ce 0x26541cf83e907ca 0x3743eb80f10916 0x172c02f8b69023a)) (q (w 0x2714601885d09ce 0x19a443f884f031a 0x19b441989670222 0x2e8206ec66b0cde) (w 0xf4c5a187ff0766 0xf4c26c892d09b2 0x213e334866b12b2 0xe7c44185c70ac9))) (q (q (w 0xf4c33487ff13d6 0x21e433584d912b2 0x3722b2c66b109e 0x252458047ff918a) (w 0x15943ff8b1f0cd6 0x19ac3f880dd0a8a 0x37608882cf0642 0x159626a847f1745)) (q (w 0x128c3e987f91479 0x1ffe23f864d120e 0x2d3431082fb0b5d 0xbee2db85c71036) (w 0x1ffa427c5230fa1 0xf4c474856505f6 0x19bc06e84d508fe 0x265629187d485f7))))) (q (q (q (q (w 0x135433682fb0942 0x119c31f42fb88fe 0x297435a86210c1a 0x15943ff85b70c4e) (w 0x11fc26a84b10a7e 0xbec33688f10fde 0x24c217dc0dd0cd2 0x2df42a745658d6a)) (q (w 0x1ad431086ab0a52 0x4444238669031a 0x211e3028aa08fff 0x1a2c478c5230f85) (w 0x1884355853f108e 0x19ac33487ff14da 0x231a17dc0dd05f6 0xbec3e887ff8d6a))) (q (q (w 0x231c3ea42fb81ba 0xbec33689c58d6a 0xcb44b842fb81ba 0x28f650883e493cf) (w 0x279a550c01b0e81 0x174c4ce4b1f831a 0x2da61ad8b4c933b 0x19b443b88291101)) (q (w 0x1fbc5b487da9053 0x19bc33680dd163e 0x19440ee82d8963f 0xe7c4ef4ba381ce) (w 0x20ac5d187dc9807 0x27fa58fc2fb163e 0x20b44398651065a 0x18fa17dc2fb163e)))) (q (q (q (w 0x1a3a58fc6210ba6 0x188443b4ba38a2e 0x19a429c86ab1746 0xbec06e86bb0cda) (w 0x157428e87d49747 0x19a4355846d0c42 0x136406e85390cda 0x37417d86bb05f6)) (q (w 0x301e35d8b00980b 0x301c35586211029 0x19a435d8c050a72 0xbec5d1866d01ba) (w 0x2c7e2368b1e902b 0x1fbc33486b7135d 0xbec06e85390cda 0x188453440dd902a))) (q (q (w 0xf4c5838a4085f7 0x1f5a40ac47f09aa 0x19ac36189af918e 0x2906335887901ba) (w 0x1d72534c6b9118d 0x2e8e00c801b0022 0x1f04602c3511699 0x19b43ea8c0781ba)) (q (w 0x290406e8a690cde 0x6400d83969813 0xf0c1df84251817 0x303e232854c981b) (w 0x302443b8c05102d 0x2904337866d01ba 0x172c2e388589483 0x19ac33489ea9813))))))))) (q (q (q (q (q (q (q (q (w 0x140c43049eb92b2 0x27ac42e8a6d0d1e 0x19ac24580dd06ce 0x273444148619482) (w 0x2904073866b10c2 0x37435c8b0090c3 0x122c41449cd90c2 0x19bc602837e9053)) (q (w 0x290443089cd1052 0x6c00e482981ba 0x301a4e6c0190022 0x20a43ea88610cde) (w 0x1ac43eb48298cda 0x158e26c856290c3 0x1f6c3368c050fdd 0x20a43f880dd0cde))) (q (q (w 0x121c33340dd8cd6 0x15d457f8a171053 0x25644b382290cd2 0x14445d049eb81ba) (w 0x2d043488a178a3e 0x8a432685d5171e 0x259c40a885d0b8a 0x374335866912b2)) (q (w 0x205633589eb1106 0x1a42520c0f110c9 0x5f42a187d70a2a 0x18b45208919060a) (w 0xf4c2d886650b66 0x175433489670452 0x20cc43f881510f2 0x2e3e335895901ba)))) (q (q (q (w 0x5f42a18bb90fad 0x2e3c5208919060a 0x19a41e985b10cca 0x21e42ea89670452) (w 0x374419887f102a 0x2172520c66b12b2 0x205443c8a41098e 0x19ac32789eb1106)) (q (w 0x19a41868b96898f 0x131c06e89590452 0x2ec0d944c792ce 0x193e0a7815302da) (w 0x28a2cacc0d0b29 0xd6c1824225844a 0x27ae28f89cc902b 0x94a520c6b50d1d))) (q (q (w 0x2f440618011040a 0x1aac15e853f0c8e 0x15d4102c6b506c2 0x8a45628b410b5a) (w 0x18845b782cf0cd2 0xd8606e84c70baa 0xd8440c8ae11699 0x2b86263832d0cde)) (q (w 0x22025c7c66d1329 0x1ad45c789311156 0x131c328832d15c2 0x15d433348ab8cda) (w 0x2dbc562820495c3 0x2b842ea86211682 0x20c4405847f0452 0x37416786691156))))) (q (q (q (q (w 0x816337866d098e 0x30141bfc37f0f81 0x19bc10284c71157 0x5cc0268b96958b) (w 0xaec1c14173861a 0x20741a8830d0d7a 0x814562866d0cde 0x290a102c4c701ba)) (q (w 0x131a521c5150a4a 0xcb44054ac5969a 0x20c21b0c66f06c2 0xd863368361065a) (w 0x20aa5b7c1670685 0xcc41b082051142 0xd8432889ff158a 0x2b144d88876958b))) (q (q (w 0xd86336820506c2 0x16b442b857517f9 0x8a42ea86210b66 0x19a41b0887d1032) (w 0x19b410284c701ba 0x131c45582058cde 0x5cc3ea43618cde 0x19bc1028361103a)) (q (w 0x5ce06e86690cda 0x2b2a102c32d1065 0x19a410283618d6e 0x1f02263c1730cd6) (w 0xd6c48545ad8d62 0x131c4ac81730d6e 0x22ac33689c09157 0x23140b944c7898e)))) (q (q (q (w 0x22ac4ff88789157 0xd8433584c70ca2 0x2afa455c1730cd2 0xa8c12849b18992) (w 0x27fc43b4251839e 0x1574286897a9383 0x1aec2ef846d1256 0x300425a83d5021a)) (q (w 0x19a4269847f1176 0x5cc4ac853901ba 0x22ac336866f103a 0x131c455866d1382) (w 0xd4435744c78ca2 0x1e744d987d68a1b 0x131c4b381730d8e 0xd8206ec66b01ba))) (q (q (w 0xd860b980dd0cd2 0xd8440e85390a19 0x19b433780dd0d7e 0x3763348173098e) (w 0x19341d285c90b11 0xdc44c8823c82e7 0xc44114830286c3 0x143603780a2898f)) (q (w 0x129a326c22d0b61 0x24ac44646bf8a46 0x6400d87548d8f 0x67c051488d8022) (w 0x25ee00c87649157 0xef24c8c4d7120d 0x1aa41fc82230206 0x13741e98073128a)))))) (q (q (q (q (q (w 0x31c23943bd8ba2 0x282c31f864111da 0x31e2ba85cd13be 0x5ca31fc53f0d55) (w 0x66405146a983ca 0xafc32449c18352 0x2b162a080a2957f 0xf9a565c4710ab1)) (q (w 0x20a43a54b8f9422 0x18244ef89690076 0xcb44564bfd8aea 0x20cc603c6511803) (w 0x19a426387f10cd6 0x3743dd89670212 0xcb416a44c78cd6 0x199c25585b09823))) (q (q (w 0x15d42e68bfd045a 0x131c18788f897fb 0x1eec4b381090cd2 0x2da4263c66b01ba) (w 0x37433787a511f3 0x31e30480c692cf 0x4c25b4c9070f81 0x30560328c13833e)) (q (w 0x2c0260bc503133d 0x3066603866b14da 0x304260dc5250021 0x2c644ce4c1d83ca) (w 0x206a60fc4c707a6 0x19bc32888f9183a 0x241c3e14c1d9832 0x19bc60f880a9843)))) (q (q (q (w 0x20924b3cc1d12ce 0x3084415896702e6 0x306460e882f03ca 0x3064354882e82e7) (w 0x137441284d71056 0x301c0b980dd0f4e 0x4400d897a82e7 0x5cc60284c68d53)) (q (w 0x5cc337837e92cf 0x147c354417392ce 0x18fc5da864092cf 0x1ad459c892b17a2) (w 0x18fe3ba86210baa 0x1f6a4bdcac50d5d 0x19bc33488f90c7e 0x36a0b9c173098e))) (q (q (w 0x182422544c78282 0x23e60b989590c7f 0x1fbc47c82f51821 0x5cc41882cf0ca2) (w 0xc4448042f58cda 0x207417a89590212 0x19a406e87b90cde 0x115a17ac1730cda)) (q (w 0x1ee433482f5061e 0x19b4337881d01ba 0xec1fb40dd82e6 0x15f43264173806a) (w 0x42c43880da85eb 0x1a9c5ca4457890e 0x42e243810b01b6 0x4ac326c19f11b9))))) (q (q (q (q (w 0x19a604b814e8ca3 0x8bc438c3570609 0x14941e248f98cfe 0x19403e8155007a) (w 0x23e446f80a2878b 0xf160cf83c492b3 0x2c5c57583230cd1 0x124a0e6c22d039a)) (q (w 0x11d4032807d14be 0x297e33f866712b2 0x33c16280e91515 0x2a2e0a0814c819f) (w 0x1b1a326c1210c99 0x29e2092cb8d024a 0x28c03280b91516 0x4bc117822d06b2))) (q (q (w 0x2de432683030602 0xec4b440b98cfe 0x8be4ef8609078e 0x2a4a05cc1090171) (w 0x73c24982d50742 0x15ec5848a5f08ea 0x4ec52e896f0bc6 0x53428185150a4a)) (q (w 0x7c4ac807d02aa 0x1dac3f187430016 0x19fc3ec87e50fbe 0x2a2e0c3854e8d8f) (w 0x124c1d08a291196 0x25bc2f18b0908ea 0x1454292813b0022 0x1f40aa814d0a06)))) (q (q (q (w 0x1d7c0058959014a 0x1dbc3fb87fd0ff6 0xe9c2494a938cfe 0x61c2a4838d074f) (w 0xdc41b9891d0162 0x1d0402683050662 0x9023a0c65d14f2 0x1c3441d821f0082)) (q (w 0xb142e583a10e6a 0x14bc0c381688743 0x1bf43768a4f01fa 0xe843c086cd1076) (w 0x444b782d10bc6 0x4ec55c89750926 0x53428185150a4a 0x2564052807d02aa))) (q (q (w 0x29843a0800b003e 0x195c32e82c5058e 0x1b1c1548a93115a 0x19fc2cc82e50222) (w 0xec4ef820081fb 0x1494008857b14be 0x1f40aa85030a2a 0x256a168c00b12b2)) (q (w 0x28ea1d0c3a513ca 0xe84516856b0ada 0x1b1e0f283a50b12 0xb4407e832d0ebd) (w 0x12ac2e682f481fb 0x15f40e686670402 0x19fc25e82f901fa 0x2e605c812b0212))))))) (q (q (q (q (q (q (w 0x18243488525045d 0x7362e685b081fb 0x1b1c441867f17f9 0x21bc3f8885d0b96) (w 0x2e4404879b109a 0x1f9c58840b9897a 0x1e421b802902aa 0xc9412b8bef04ea)) (q (w 0x61c0c7833114c2 0xdc416d86570302 0xaac0ee88ad06f2 0x1fa2014c32d0552) (w 0x2002014c02909ae 0xa605c802909ae 0x18b43048a571105 0x2c5415581dd0bf6))) (q (q (w 0x148c3f8867f0d22 0x21742e58879118e 0x2e401488090fe2 0x63c14583428053) (w 0x25c41b8823f030e 0x63c52d40b983ba 0xaa41b8823f058a 0xaac0ee88ad12e2)) (q (w 0x1d9c3e585cb065a 0x1d062cc87c90f7a 0x1f5a3f3c2ab047d 0x10fc11747418e82) (w 0x1d043df495993be 0x1cd2014c02905ca 0xcec57d47418d06 0x1b74030823c93cb)))) (q (q (q (w 0xd0c07486c90516 0xdc416d82c5058e 0x63c15581dd115a 0x141438c4a3b830e) (w 0xa252dc54f0852 0xcb4401402989ba 0x384383875294bf 0x1a0c16b82d50c32)) (q (w 0x57453186a5123a 0x1c42549c2a90676 0xf9c10f83d10e52 0x1740598aa50486) (w 0xaa454981930562 0x137442b89710b96 0x210443182e50222 0x12f440187eb0f1e))) (q (q (w 0x87e43f8a5f0b32 0xaac0ee85fb04fd 0x604291869102aa 0x293a13fc7eb12e2) (w 0x9fc3e843d18562 0x200c10f8873065a 0x15d40e640298052 0x8b4168839a839b)) (q (w 0x121c25581cd009a 0x19442ba84bd0cce 0x1b1c417867f0212 0x1fd44108777104e) (w 0x20b43ee88250b96 0x87e26e8029097a 0x8b63488143108d 0x194213fc523029e))))) (q (q (q (q (w 0x20ac33f827f0242 0xa43e18029043e 0xc0c5bc81248053 0xa418882290cfe) (w 0x73c3f3402990da 0x7d40fe87608243 0x87e31885f8824b 0x9fe303868d0b22)) (q (w 0x12ec00886650402 0x1a9c0a183230a4a 0xdc01d814d02aa 0xc9414b823285a3) (w 0xb440ff43e7860a 0x164c10f868c83ff 0x12ec00886650c0e 0x1a9c0a183230782))) (q (q (w 0xf1403e814d007a 0x87e1ea800b0146 0x1d7c1e0c32d136d 0xcc41ab81ff043e) (w 0x42c34088df07ce 0x14540a743c587aa 0x4ac26b83c48e53 0xf1601484dd025a)) (q (w 0x297e19883c10f7d 0xa41e2868107ce 0x25c1e3827e878b 0x6a1e3c00f0a4a) (w 0x55452a8a9380fe 0x7143338485078e 0x5521e3c201038e 0x19a404b81431526)))) (q (q (q (w 0xd5c05183c715d6 0x237c00a868105ee 0xc140e4832485ef 0xf1e34082f70393) (w 0xf1409584dd09ae 0x1a0452f81c894ab 0xf161e28a5514bf 0xf9c1ab82d1043d)) (q (w 0x1d0c1ea868111be 0xf54085812d0256 0xf1426e87bd0052 0xf143de83c709ae) (w 0x87e09584dd09ae 0x144168c2ab0485 0x19341818209025e 0xa426e88b50d02))) (q (q (w 0x28d436843c5843e 0x1b6c00d85e30e72 0xdc423a82a7168e 0x2944b784bb13ca) (w 0x4ec3538143065a 0x1a0446f83290146 0x1f8c3b587df0fca 0x135c1e287d90fd2)) (q (w 0x2de425e84dd07aa 0xa741198ba90662 0x87c18180290602 0x297c3de43c58d02) (w 0xc0414e8233078a 0x87c01486810606 0x18242ec8592843f 0xf1e3068a20878b)))))) (q (q (q (q (q (w 0x292a286c0490a19 0xddc21485530562 0x295615783788da3 0x6a52fc32d100d) (w 0xc940a18261168e 0x7241f34a93864e 0x63c1088342954b 0x7744b8823f030e)) (q (w 0x170419682ab0782 0x2bae2928ba0958b 0x1fc40148ac51109 0x2024172879b10de) (w 0x2a4c1f3421f843e 0x2bee0558192958b 0x25c4154833b048a 0xcb415583c103ba))) (q (q (w 0x17043c788630222 0x200c3f5887d0553 0x424014821f10fe 0x25c628a8c1a843f) (w 0xf9a59cc6090d21 0x165c13f826103fe 0x124c50e839f0c0e 0x12ec3328475090a)) (q (w 0x140c1ea882b0d02 0x150a0ffcb390a4a 0x194459c81ff0a2a 0x42434084bd11be) (w 0x5320ffc4d709ba 0x7fc417427f832a 0x137441588250d8e 0x209c3fa84bd09ae)))) (q (q (q (w 0x20b43ee87771042 0x1f7401488310b82 0x7fe10f87c3043e 0x64210fcb0f0cbd) (w 0xa5c5d443e78166 0x273217fc32505fe 0x111430285978a2a 0x7fa5c6c68f0ca3)) (q (w 0x28fc57641ff90da 0xe6c5c580a2947f 0xa74097806700da 0xc0c326810b0442) (w 0x1a041888b790602 0xdca14ec3d50212 0x4bc0c087bf065a 0x42c14e875b00ce))) (q (q (w 0x884198802907aa 0x42434083010606 0x167a014c1ff0622 0x28a2033c6530d2e) (w 0x88635086710c26 0x11d432a87330975 0x27bc11282fc853b 0x19360cf812e844b)) (q (w 0x22aa014c4dd0051 0x1b43264733832a 0x1e361cd878c8c9b 0xc4432688df0449) (w 0x22ae0c78b90844b 0x23fc11283590145 0x1de40ff83110c9a 0x42401487c30052))))) (q (q (q (q (w 0x7dc3b0402990da 0xa9c0c941ff83e2 0x8961b983710162 0x7247fc1c50649) (w 0x1da4f7c1f103ee 0x13f4098830516ca 0x12cc04e8093032a 0x1a041ea89631296)) (q (w 0xcc456240778212 0x2d962ec820095db 0x16641968aed06e5 0x21c2576c6810302) (w 0x4c2438c3990456 0x2bb6014810915da 0x13f41828ba90655 0x252c259809d0d4e))) (q (q (w 0x42457683f112c6 0xa42cc80770d02 0x10f4301801096f3 0x199424282010b22) (w 0x11742a98529096a 0xff6340803b07fa 0x13c051868110e2 0x6040ca819f1296)) (q (w 0x115c084830b0262 0x10f62cc80770d02 0xa44a588710a19 0x180e03481090d02) (w 0xe6c27e81c30609 0x42434089630966 0x70c1ac830490e3 0x1a430188710732)))) (q (q (q (w 0x115c084843d0092 0xa42cc80770d02 0x150c27b814e887b 0x19941f788718d4e) (w 0xe64115830516c2 0x115c084894b0a1a 0x1a4094843d0d02 0xa42cc807715da)) (q (w 0xaac0ee823c8253 0xc14549823287df 0x1a04084809d06b2 0x4a65bc81290b32) (w 0xa44a5860307a9 0x10f62cc81090d02 0x10f4098818113cd 0x1a0401484570f7a))) (q (q (w 0x724119443d8212 0x10f41ac809d060a 0x42434085990252 0x10f62958a868253) (w 0x1d7a301c05112d5 0xd5c1fe83050456 0x67c5b280a30d02 0x73c30181310302)) (q (w 0x13c2cc807708ae 0x1f642e086811296 0xff618580290212 0x190c306868915b1) (w 0xc1414a82a10c8e 0xfb4034875f0456 0x4c403783f10a1a 0x233445b8804852b)))))))) (q (q (q (q (q (q (q (w 0x16841cc85670ad2 0xd5c18282090456 0xff414a819f0146 0x115c4a583cd009e) (w 0x4243ec85c10d02 0xa42cc80770616 0xc1410482d08457 0x654098805106b2)) (q (w 0x1f642e086810456 0xa418581090252 0x4a618581290f7e 0xd5c051850d1825) (w 0x1304094422b86b2 0xa411580768253 0xa563e187790b32 0xa543e186811589))) (q (q (w 0x4a608481290b32 0x8aa14ac5031671 0x1dc4a58ac5009e 0x1c7203bc8df0d02) (w 0x279c1b0822b8302 0x912168c2ab03ba 0x7744f3822b8456 0xd5e01485c10556)) (q (w 0x2e921b0c7c70f9d 0xb6c16282c70082 0xaac0ee88ad048a 0xd5e084835687db) (w 0x12843028441167d 0xa435f85230d22 0x1ef409483570fd2 0x15fc510435786ae)))) (q (q (q (w 0x13dc28f83bb072e 0xf5425a84a10946 0x230423f8667009e 0x1664014868108ae) (w 0xc2c1ab81291002 0x10c45aa43578212 0x17ec526882e87e3 0x1f0c29186911672)) (q (w 0xc2c3fa81291056 0x2372094c3570fba 0x42409a81330182 0xa409480c18d02) (w 0x4ce01480c08253 0x1efa04fc32d013d 0x21b44014357865a 0x4a441687eb0552))) (q (q (w 0xe6417b8b168253 0x28c0cf813100ca 0x252c47c804f07a6 0x42422b8077120e) (w 0x9fa03bc8df0d02 0x1dc060427f827e 0xc9a154c02900ef 0xd8425042f789fa)) (q (w 0xff6245847f1612 0x19fc084832d05a1 0xa415487d50f7e 0x1ef2094c86d0252) (w 0x21b4094802900ee 0x4a61e0880680ef 0xe942818b391009 0x1f0a168c497092a))))) (q (q (q (q (w 0x1de43680770552 0x302154c47107f5 0xc4409940c18622 0x4d203bc0770267) (w 0x17741fc44318092 0x2e227ec0730772 0x21742e582ab065a 0x2e6437879b05ca)) (q (w 0xf5c1968a3b13cd 0x1e6c17281110172 0x21fc3f8886f109a 0x202205cc0771066) (w 0x4cc03b80b910da 0x4ce37786fc8173 0x2e603b80b910f1 0x2134088820507d9))) (q (q (w 0x21742e588330916 0x2c721f6c0770172 0xc41f8450d8a46 0x16242c382c5058e) (w 0x79445182d505b6 0xf5c28688830b8e 0x1e6c014820507da 0x1f5c03b80b90916)) (q (w 0x1dc40480770fe2 0x7ac5a5407790da 0xa406080768173 0x2e0c01d84a28053) (w 0x7d4579877a80ef 0xcc419b82e303fa 0xfb624384c68183 0xb8c0fe81f50e86)))) (q (q (q (w 0x121c5c480da8a1b 0x1afe10987e68c07 0x7f40fa86030ef6 0x14342e182e3039e) (w 0xe9458988e68e3b 0x228e40b881b0fcf 0x233637882b11511 0x3ec37e870115d2)) (q (w 0x114c30b83910a5e 0x1684165891d0086 0x22a44b0888917c2 0x170c45188dd8426) (w 0x228a47cc0290222 0x228e01488f9066e 0xa742dd841b0925 0x1fa43f68337074a))) (q (q (w 0xa438e88a30fb6 0x1dea38ec3d707aa 0x170c46e84c7898e 0x30428681fd03ea) (w 0x205c51c881a8183 0x205a286c5c311ba 0x228e19b8bb11472 0x14343f48a390fd9)) (q (w 0xb8c0e780c11146 0xa4088871d0cc6 0x49609282e28183 0xfb409287e7105d) (w 0x1dea060c0c11056 0x7d43a1450d83fa 0x12f4060466383fa 0x306014831b024e)))))) (q (q (q (q (q (w 0x1f8c19b88b511b9 0xcdc46e471d9022 0x137438e47e78b82 0x1374412471d8222) (w 0x30601480c10e3a 0x7f40fa83ed0eb9 0x106c1d0471d85c6 0xb8c0e788a39402)) (q (w 0x216c45a871d1102 0x12f4060887709ba 0x306014831b024e 0x104238ec59b0d49) (w 0x121c3bd48f9841e 0xb8c0fe81f5098e 0x194c5898588898f 0xac4376494b8d46))) (q (q (w 0x1a8438c837715a2 0x194c2b585070a92 0x14ac1d285890742 0x25ae58989638a5e) (w 0x204c40687731296 0x131c40d83a50b96 0x12f440b84dd1022 0x12ac4ed44c7824e)) (q (w 0xbbc30886670412 0x19f42ba891d0d4a 0x82425581cc9477 0x15d432b82ef0cce) (w 0x1341cd4a4d8cfa 0x19f430184bb13b6 0x55422189de93b7 0x12ac3334a878a4a)))) (q (q (q (w 0x2934350861113b6 0x28ec294867d0aea 0xb8c0fe81f5024e 0x28ee01484c713b7) (w 0xaac11f820916cd 0x14940088b090956 0x53427d8c090cfa 0xb8c0e7803702aa)) (q (w 0x199c25585b4949b 0x2b1633e86a50c22 0x11e417880cd0929 0x2bb655c86cd15d2) (w 0x8c013895d10b1 0x15243768aed00ae 0x1141078ac508a2 0x8fc1228187031e))) (q (q (w 0x15f40e182ab06ee 0x12f46048203036a 0x15e1718a4d039e 0x2b14514854b1619) (w 0x149450887ab0af6 0x8fc0c38209041e 0xaac56a8b9306ee 0x5540a6850309f6)) (q (w 0x73c25e8599006e 0x293641e878b05c6 0x83c4658a111619 0x174295852f0a96) (w 0x2b545628377047e 0x15f40e182ab141e 0x73c25e85990406 0x21d442f883d0f16))))) (q (q (q (q (w 0x15c42a8875149a 0xe8202bcc0905c6 0x152c2a383770476 0x29361d283e307ca) (w 0x131c09584dd00ad 0x1840118ac280af 0x63c10786d70dc2 0xddc11f8245030e)) (q (w 0xeb42c444c78b8e 0x2b0e15584c68dc3 0x114c50f4ac5839e 0x247435286831286) (w 0x28ec02b4b0d95c6 0x15e06080290636 0xb8c0fe81f514f1 0x2e9a51dc3370eea))) (q (q (w 0x2b5450783a100ba 0x28ec5d882ab03c2 0x137433e88110b96 0x2034409881707da) (w 0xcdc19d83390ee6 0xc6c09384bd00ae 0x20a02bc0c10052 0x28ee0aa86910892)) (q (w 0xcdc06089db0635 0x276e02b80290fb6 0x1a84146870d0435 0x15ac2b68be10e6a) (w 0x162421985050ca6 0x2c5e1d2858d0742 0xcdc3f685c51626 0x16643f287df0fd2)))) (q (q (q (w 0x1f6c06084bd13b6 0x13743f180290636 0x23e4350405780ae 0x141c282865317c2) (w 0x78456a83a10b12 0x78445140c1874a 0x12f41f68125105e 0x137441285cb1056)) (q (w 0xc6c02b87dd024e 0x233436640578052 0x185c07d86fd0e02 0x222416482cb02ca) (w 0x84c4548baf12c2 0x140c58a48a3866e 0x199a466c29d0926 0xe9446684ab0b4e))) (q (q (w 0x19f419b85cd10f6 0x12f42e588a310fa 0x218c420878f105a 0x169e3f5887310ae) (w 0x1a42466ca87045d 0x12ec33285ab0c5a 0x124c281814f0d4e 0x21cc466887b074a)) (q (w 0x124a466c67d10ae 0x2c0443d83a516fa 0xa7442b8873119a 0x73c2c4429d8cfa) (w 0x233633382e30ace 0x21ea4edc5cb074a 0x215c43989db15c2 0xcdc2d3829d0956))))))) (q (q (q (q (q (q (w 0x172c451887d0cfa 0x1fac41684bd10ae 0xa7643188410f1e 0x16c42d581c3053d) (w 0x12ae0a18728853f 0x49c18d84dd0539 0xa440c81110256 0xf043f9405780ae)) (q (w 0x1bfc00080fa824f 0x2b4c37686d715da 0x237409440019726 0xa40938111053b) (w 0x109c24945a7916a 0x1b6c5878a350a9a 0x13742d34729831e 0x3aa45ac0fd0b4f))) (q (q (w 0x11e437dc6d30df6 0x256c24981d503ce 0x201246ec3a50742 0x256e1e087f70182) (w 0x169c0938599116a 0x1fea45ac029097a 0xd9245ac8b50782 0x3f4604416f82de)) (q (w 0x3ea2d3c5a7116a 0x1a8a45ac50315a6 0x117c1bb8b0f0a96 0x28441f283e30472) (w 0x20024edcb9315a6 0x169e2d38a118782 0x169a543c18f1619 0x1bf445a45a789ba)))) (q (q (q (w 0x38407486cd1672 0x1ddc41081dd11c2 0x271c10587e1116b 0x20942e586c7105e) (w 0x208441387771056 0x1fd426e84bd15db 0xa408885a71016 0xfb608183ec8b4f)) (q (w 0x169e02b82df0b4d 0x20741b4820d047d 0x20ec5ef822f05aa 0x126407080e90e0e) (w 0x2e4c2f18a4f0dda 0x2ce42818a430a4a 0x20442e586c71036 0x20343b983390676))) (q (q (w 0x126619b88171026 0x2f2401484bd09ba 0x15c01485a7066e 0x15c413381c08b4f) (w 0x77445688b5047e 0xbcc45ac2130586 0x149411788310426 0x1b1c41782c31672)) (q (w 0x20ac3bb88250b96 0x444586c821104e 0x2c7625e80291016 0xf9e2a783e70a99) (w 0x1fd258ec4dd1639 0x169c58e8b3f85be 0x85c00045a780ae 0x149411787ef042a))))) (q (q (q (q (w 0x1dac3f28b390a06 0x2c763f187e90fba 0x270c5aac32d06c5 0x12f40888b1d16c3) (w 0x1f643f089c70fba 0x1f6c19b80290fb6 0xa42d387dd09ba 0x2d964738b168b4f)) (q (w 0x169a5b3c5c5074a 0x33a2d3c05705be 0x279c16a82db031e 0xcdc1e040cf865a) (w 0x20b4014881916f3 0x1fac02b82df1006 0xe41e440578b4e 0x1094008839a8b4f))) (q (q (w 0x12945bec0190036 0x112430285a7126e 0x4ac34881551672 0x15a5c1c52309c6) (w 0x7d4286405789ae 0x2e2601487c08a1b 0x199c23a8c030925 0x1f4c59c85750a06)) (q (w 0x1f3c3e283370182 0x2e245c5c7d50cfa 0x13743e485cb097a 0x1f143e485cb1146) (w 0x2e2408887670f96 0x1141764b8989ba 0x18a43504b918086 0x2e2602b8b888c53)))) (q (q (q (w 0x2b8c34186850da1 0x61c5394b95866e 0x15c5c487bc94e7 0xbbc22f88f89713) (w 0x1a942a686830d0a 0x23e63518baf123a 0x1f4402b8b890f85 0x27aa02bc4d700ae)) (q (w 0x49c3ed49eb8a22 0x1b440c38728824f 0x195434186850c2e 0x49a368c6a30d4a) (w 0xe944a541278052 0xfb4171850d1036 0xfb428682e28e53 0x14344b5881a8a1b))) (q (q (w 0x1dcc40885cb0e52 0x205c2608813101a 0xaac1bb47298052 0x16841088a7312d7) (w 0x290c2f186f50e72 0x239c2fd83ab0d22 0x1dcc17181cf124a 0x14ac2e08813101a)) (q (w 0x1b44286881b0ad2 0x1304409880d0ee6 0xf1237ac3d70052 0x19f42e78575053e) (w 0x2b442084b8987a6 0xb8c4a581cf0756 0x1a8c35286830d0a 0xa7a4a5c5c7101a)))))) (q (q (q (q (q (w 0x12c417186650ba6 0x206c4a58529174b 0x207433e83d31712 0x15c09387290dea) (w 0x49e01488170fb6 0x15dc1e281cf019d 0x20343b98b391486 0x79406746f59026)) (q (w 0x1fcc24c86f51036 0x1304409880d0ee6 0x33e01488170fb6 0x140c53980af0aa9) (w 0x17fc34887391196 0x29c58844998bf6 0x12642c682790756 0x7c1558ad5048a))) (q (q (w 0x7142e3896f0ef6 0x206c0e7813b04ae 0x14341718327064a 0xcec19c83ed019e) (w 0x20343b981270662 0x1f6c26087c11026 0xa72067c029102e 0x49e19b85cb045e)) (q (w 0x2ce207ec0fd10b5 0x3f4093829d8a4a 0x2e2409440fd8fce 0x1f9c19b802901fa) (w 0xcdc4ad40fd8222 0x14bc5ca41279812 0x3a4158836f0972 0x7944bc84c701c2)))) (q (q (q (w 0x1fec42c8237138e 0xcdc5c8883510a2 0x3f408887e7024e 0xcdc50840fd819e) (w 0x3f606780fd024f 0xbda094c3370251 0x8de4eb88e90d4e 0x1a8429486111431)) (q (w 0xbc41048657123a 0xbba17bc67d05da 0x199448e86a513b2 0x3c44eb88e90a52) (w 0x4a433e83d305ee 0x15c08887e701fa 0x49a07ec0cf066e 0x3f606780fd0982))) (q (q (w 0x2f7c093c6fd01f5 0x73c47080e101d2 0x297410a8577078a 0x149428a87ef15a6) (w 0x2ce458e89450a06 0x8243f484c10ed6 0x1f644fc8b61138e 0x33c19b811101fa)) (q (w 0xcdc14a88f881fb 0x7f43ae41298982 0x1436171836f83ea 0x4a429484b30206) (w 0x1f9c42483d510b6 0x1340e641298222 0x7d40fe83990736 0x19f41f6866705c6))))) (q (q (q (q (w 0x19741d341cd8aea 0x437682f115d2 0x2e3a1d3cb911726 0x151c1bb82b10472) (w 0x73409442398a92 0x2e241f6850c8253 0x4443f380570252 0x211420841298052)) (q (w 0x141c34885fb0b0e 0x2b4410580010a06 0x1a1417782f108a6 0x247435286530d06) (w 0x2e443f384c115c6 0x83c1d34001866e 0x2abc1bb823f0a92 0xcdc26084510556))) (q (q (w 0x82e29781cf1812 0x82c1c88a4d1089 0x44417181cf0002 0x660484c1066e) (w 0x13040888ac505c5 0x2e44000885910a2 0x61c5434001866e 0x3c411b8849172a)) (q (w 0xbbc1788453041e 0x1f9c260891d0d4a 0x2202105c3d7066e 0xf560e784c11586) (w 0x8dc286c0f105ed 0x82c22883d507a6 0x2e4408887e705c6 0x275a105c3d7066e)))) (q (q (q (w 0x21eac3d30a1a 0x3f402b81290416 0x21da000c029019e 0x140c47c41298fce) (w 0x17ec42a86910996 0x194c0788587046e 0x20f448e86a305e2 0x28a4587880e8417)) (q (w 0x83c11c89db0746 0x151e297833705de 0x1a842c485e51665 0x196c16482cb13fa) (w 0x11d42a345e58cae 0x8e40788b93096a 0x179417782f1041e 0x14bc2958529066e))) (q (w 0x14a41ea88550996 0xcdc17181cf0416 0x166442f883d0f16 0x7345f188750cfa) (w 0x4088812900ae 0xc0fd019e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2832499568442586826777780340530240891960959017),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(20,9371954901326381654134),(43,628941247809623310370184618102),(48,9740205143287027277828),(49,9740205152083120300036),(51,38387933203288546393972774),(53,70126220906300778889945221),(58,756688309946753156),(59,8412688192243150422181),(71,14942214005766452543494),(75,128657692844189),(79,35737685008404),(80,125909249466537),(81,95668115996806),(92,468429891147628597),(96,11601985131855169564827314381151326358918088024105),(98,797232802361991302),(99,1153052361994576096),(103,345764107475901712252999323173753721462838),(107,382836206641291283),(108,100065961246871),(110,974901),(118,207993875130454222513822023684),(121,382823562593116179),(125,1252017190694215698),(126,2832499568442586856491665977074358848970301505),(127,1252030385236402194),(133,1144037463943471251),(135,819742003801809042),(144,743151117483188262),(146,1031429879932010560),(147,1765427548214452242),(153,2285845),(162,1794195),(168,990912325283455116),(183,9371810785588483047585),(185,8560226109437932511365),(200,193137990638882247014325813254),(201,237708063293524588112805756934),(205,1013405584475758726),(206,9408852909017017884806),(215,1153027620231053345),(219,12961311711839042777250506621497425924),(228,1107989974220038294),(230,1040457420151955609),(255,7084364968756828586048),(256,125356406538405),(258,1144019866924589109),(259,12953510042),(268,10846928735012546469922),(269,10847144907794660253730),(270,10847144912193109426215),(271,1416257949668587551536609857461702753658208262),(272,1416263397509954253663455898288411655410941958),(274,237708063994631483796039598086),(275,9408884439714182324393),(277,534836343918376161187497017377),(278,990897481675137088),(279,1040457422232715464),(280,819750800968704162),(281,1035923583082487970),(283,9371986444118174277782),(291,959382729979379844),(293,4353679326865300561939),(294,1933405),(296,8560118005452541141029),(319,87421711753356),(330,1876061),(334,15369609373),(335,609136625549358428175966994597),(340,8560262138234951311496),(347,106114751643782),(348,119988322805680797674160132),(352,14497259716),(358,14905212434527920865298),(360,54404908892466338945466388),(368,125906430894249),(374,34088551759894),(378,9076843046385531412643),(379,571993587449587552195835256854),(380,101717107777683),(381,17114652897),(383,9076834016645348778152),(416,311984466314865308045613858822),(417,311984466277931287501548421126),(419,106115691053190),(420,1008928926708801727),(423,9445602261084834889862),(427,98966516015165),(432,128657692786772),(433,32989040255012),(439,8486533697737938059366),(447,12953501750),(454,3286111874179291240596150509764612),(459,887298196832829572),(460,109412279795844),(461,950348591616016516),(462,1022406185653944452),(464,257522057127387096415266742308),(467,723410487710631706258062798565202622268559465041931517976),(471,11953868503918762827780),(472,11953940561512800755716),(474,1062976521022054601),(478,636378257737113090788779303046),(480,35738289086505),(482,125909249630372),(483,1067481769178464308),(484,1026932878649892996),(485,1026937276964839556),(487,21878079559),(488,980486897386778786308777385990),(490,571995401502733032117127069751),(499,16118796223202414690500335236425121798),(502,10537345171),(503,292763115588993032),(504,269896318663066720822047588356),(510,1108012516423409820),(520,33551602663466231138893870),(521,1067379502784741388),(522,923326993851793540),(525,893021),(526,207993875794582045163639586820),(527,986377388634980484),(528,1058434982672908420),(530,128657491853447),(532,436900846807654432),(535,17614218285756137261368010798925365268),(536,972878684850667655),(542,4685909893919766388768),(546,2097357),(547,720662262378004612),(549,2089196),(554,887268507200036900),(555,9372053998112584687763),(556,26642808903),(557,104465886945433),(562,1513254010118275088),(564,9445795942809799860400),(567,5192928275965058066074050271379590),(569,1008921229187940496),(574,1824007332746125330),(583,3837377677628765667349),(588,9957661981302493204431901012163739043506103066630),(591,120960776315076),(597,14698152093),(601,122060287819926),(604,1582191373794258791636246970105860),(611,75586034004680468006624550559210089085457916697444358),(614,3578997135614587117588),(636,17181597867),(638,69218973125754597615673497),(640,122060556427421),(644,32040076422540174180368404),(646,571993587449695643538452627511),(664,1947346557157528768147616300138502),(665,1576329145188302878),(670,8560302678878136598664),(673,1144037465621479582),(684,9445881510651823202480),(687,160631556181250641397392351397645446676486),(689,9445746397715199762592),(690,17114636508),(704,1053968771944571042),(714,70730720768154582065520804),(715,8634085154322327511136),(723,1026932878649893005),(726,140752589340726),(727,1071984270166769830),(729,1071983718397452454),(733,486445391383535689),(754,1416257950665893943868931807945012135483179014),(755,90067187386776791959224332),(769,9372053998111376457875),(773,125909249663177),(778,4686022498755132506159),(780,1648378493627318318),(781,1648386740300103726),(787,1148547113166889158),(788,314472437348863297151067258942),(789,1144045712696983726),(799,2089189),(806,6789163013784072274065),(807,67707963330589116440182935),(808,9445800442011111891040),(816,1112518866104737967),(817,8449424029661579591720),(820,1053931933741064346),(824,572024229798092847),(835,1769983931044413530),(850,69826371108926),(851,139653010940059),(852,1053962173263577112),(856,17181712541),(863,3837386673831025123364),(867,141574248110168820057337192992446127349766),(868,14351864145614343290884),(869,14352044320389790793794),(870,14499438098204019703812),(871,14647012050793696116740),(872,95043462189000369665204583642364392289043709836992518),(873,14794586003383372529668),(874,14794766178158820032578),(875,14610172612439680614406),(876,15089733908562725355524),(877,15089787958356128956422),(880,3837377684775725465605),(881,3350793),(883,3219725),(885,14351918195407746891782),(886,14462598659850004201478),(887,3219733),(888,14794640053176776130566),(889,3219781),(892,3219805),(893,163423802475811881415342080004),(895,3252503),(897,3350807),(898,3350811),(899,119988322805682997972582406),(902,3252519),(903,3285287),(905,3350823),(906,3219755),(908,14499618272979467206722),(910,4685936917165657014311),(911,89070240825351),(913,3252551),(914,3252549),(917,3285319),(918,89070240825423),(920,1148544912062947462),(921,783714856385847430),(922,14610298737421724516418),(923,468400752277266437),(924,15053020595190753755202),(928,119688342168835247946956866),(929,756693807639068712),(933,1144003375592931454),(938,1026909785281298532),(939,13540261456164526620678),(941,89070912028804),(942,1035916984536039526),(943,810737003167514676),(944,864780198695960640),(946,729666712316706840),(948,954852191243370580),(957,819744202422255670),(959,1319071),(962,140753327890589),(964,1148524018590261382),(966,8117526748223073468548),(981,1053962173800874068),(984,30528623955077412745027609),(995,15705284821),(998,128657491853468),(1008,531458844581601302),(1011,314472437090631385470873182232),(1020,1026913084486623269),(1023,17114505373),(1034,1148553157191975062),(1041,17114259626),(1044,16510632083),(1051,130306423800013),(1052,125908847075529),(1053,14647012061241271173124),(1055,7416383839136856023180),(1057,8191327261708696862854),(1059,130306759196736),(1061,1144024266716463193),(1063,123160135114848),(1065,990849099404951620),(1072,140754535850110),(1074,3579051192005664382998),(1076,9076852048087630725282),(1078,12282405017),(1080,9371954918367268421789),(1091,8449599696438547857609),(1092,4058752127206357917737),(1093,6420237143906712600708),(1094,1053967671761666148),(1095,140200551514246),(1096,2150158270771006118228631549427716),(1097,144296506903552030783294527340900364894212),(1098,1153051262348714209),(1099,32989040254996),(1100,1148553159608156310),(1101,486445941139456041),(1102,59380540940329),(1103,135255098613907),(1104,436884902144081945),(1105,21103604058723543837605831438971895814),(1106,1153061708849987767),(1107,70126146885079021728210964),(1108,463904850171019305),(1109,3579091737048036941841),(1110,32988906012713),(1111,860281547810644108),(1112,4058752127205888016406),(1113,193140408490553001469529890820),(1114,20919883197412187373779592882994803999736514936855),(1115,8560320698774203957381),(1116,120960776315027),(1117,1108007568621084870),(1118,35667370430758769427669033),(1119,15839436957),(1120,1108004269884752022),(1121,571992890830938160),(1122,1843413),(1123,17181614237),(1124,1013428677710069917),(1125,2150158270771006118235229424582662),(1126,9076743939699629662276),(1127,9445746396616225005728),(1128,954858789118541908),(1129,833258850064269364),(1130,8707908161613006905520),(1131,8560320693277451428004),(1132,574473094970082794893887996036),(1133,12148088985),(1134,1159776240518584110977876747572421164949241862),(1135,12282224797),(1136,30240126828564),(1137,1148547663124029610),(1138,574469467638996418572978274436),(1139,56631627382820),(1140,1040450275272892566),(1141,3837377677628094578708),(1142,17181548741),(1143,1044961022799421609),(1144,121510330630208),(1145,1062977070912282820),(1146,1148536666531086486),(1147,88521021980806),(1149,1148524020670529670),(1150,1153045213155139737),(1151,12752036003),(1152,1148553157259223190),(1153,1022374296796299300),(1154,1582191373794443236556237485244420),(1155,14497259677),(1156,1261631),(1157,140754602959038),(1158,130305013612608),(1159,1153027618821636249),(1160,7416419876731041923208),(1161,554626153516774707917492453380),(1162,1062977070777532579),(1163,140752589094936),(1164,1040453573807775894),(1165,141301472034900),(1166,69825297104947),(1167,499958389490360388),(1168,8560329700475900575894),(1169,163424406938748711427205283844),(1170,59380540940324),(1171,8707921674610912297129),(1172,129208187396292),(1173,97318121750662),(1174,1108009218089877702),(1175,1153052362263036112),(1176,17181745372),(1177,8560320698775009304709),(1178,1040457422299799716),(1179,14698586308),(1180,135255434084515),(1181,382838957232390169),(1182,3800358072196287201288),(1183,83017289097254),(1184,3800484172986323378212),(1185,100063477383175),(1186,127008962584742),(1187,972878686864015513),(1188,17248010336),(1190,9445795929614049476777),(1191,869299194036486193),(1192,382835108740366361),(1193,3247009808025748152345),(1194,8707903660214080315556),(1195,869299743725060230),(1196,1040457422836760776),(1198,31435797948646748888268820),(1199,3579051192003785310228),(1200,463904850170945558),(1201,6378258778879422350995341158354105329372693436100248005279750),(1202,1802433),(1203,8634071641874781896728),(1204,129757876101284),(1205,35738288988192),(1206,106115020169380),(1207,572010485097603098),(1208,128657692795013),(1209,4353927054535982620742),(1210,3394597273063037247508),(1211,3394597273062567346196),(1212,454893802491289620),(1213,77380661402803832668422278),(1214,553993337607725076),(1215,70126220906298579531145369),(1216,382835107532316680),(1217,8707921676260649337003),(1218,1013427027637207197),(1219,14765695177),(1220,118761551708317),(1221,14295834781),(1222,531454996156563478),(1223,1802349),(1224,14295474329),(1225,14765695172),(1226,126458669998182),(1227,869290396399935622),(1228,17181671629),(1229,140203236409507),(1230,1148544913740734662),(1231,887259710033141842),(1232,70125113957525223174881433),(1233,713079154663467799570886598672),(1234,1013430872974762131),(1235,8707908163813707686021),(1236,16040419490),(1237,15168323767),(1238,140203236565190),(1239,140754535751806),(1240,116561655046169),(1241,9445602261084029558918),(1242,415961757322706005379592093700),(1243,35738289143849),(1244,129208187396260),(1245,129207985578148),(1246,109962438172777),(1247,1026943871617933408),(1248,869290396399902854),(1249,125355600289829),(1250,140203169325158),(1251,531458844581601318),(1252,6789226065828122878088),(1253,1153027619761160345),(1254,1053965472738410592),(1255,14832853182),(1256,463904850171043881),(1257,8560081976655522889765),(1258,123155503587413),(1259,1040453574210429078),(1262,118760544583775),(1263,15504023748),(1264,12751986845),(1265,15906726078),(1266,572010483352567839),(1267,35737685008416),(1268,414377898519330841),(1269,1053965472939810912),(1270,8412471985915394564120),(1271,8264956589474239889504),(1272,104465886666878),(1273,9445881518899032973502),(1274,12961311746505595449682730642621726726),(1275,1153061707440685257),(1276,571992890495377430),(1277,3984965149811403948052),(1278,486445941139071012),(1279,382838957232504857),(1280,3984965149813551734820),(1281,31435797948646749693878342),(1282,3837386668332527419400),(1283,866596112242180293896524005406),(1284,10293634499191645536262),(1285,1071984270166999241),(1286,4353927054535982620710),(1287,454903697760395272),(1289,468404600568045576),(1290,1582191373794258791633498526580740),(1291,1144042963045359742),(1293,122060287426631),(1294,1053962173263904832),(1295,274854729019061305799199555590),(1296,1053962173263806516),(1297,414379549934125075),(1298,130307833151588),(1299,3579064689608527872017),(1300,2576128492272046993798200480104454),(1301,120957017759757),(1302,30528623955072462795079700),(1303,4353895527687310065702),(1304,463926291654434857),(1305,2576128492272047016320048250077190),(1306,123314344747336099095494722),(1307,17614238568164229386743440200291106820),(1308,463926292661215268),(1309,990879889489002628),(1310,2109623165146849504093262435188744),(1311,4990042272649342409390900605296790),(1312,2089180),(1313,1053963821054664758),(1314,1008892082800304153),(1315,1067410293070250025),(1316,1067479020399394868),(1317,262470492148165809933201719312),(1319,119688341966159519812812806),(1320,84025030373112844149514258),(1321,144294679174493007316924108101138809782288),(1322,35738154696721),(1323,40878588658345829868817308748528033828),(1324,436899197540278292),(1325,7971249446843354487133664939884576),(1326,1053962173263708200),(1327,1035926877187350589),(1328,69827176611919),(1329,572024230804463647),(1330,1115157053444316988857010559924295777032126468),(1331,25692736069540179337207812),(1332,140202028310685),(1333,3246919713490326421521),(1334,17248010304),(1335,17247764559),(1336,797194311400996900),(1337,123616244075262640916799494),(1338,7971249444727512928366731219976212),(1339,53332220174368),(1340,1107974578573983876),(1341,3246811622151467204613),(1342,17248010319),(1343,396363501889232916),(1344,12953510069),(1345,48380659310599),(1346,4353900032386247475235),(1348,468400752277372933),(1349,3579091739248066830367),(1350,3246910701343672049684),(1351,106115154485412),(1352,486445941138989091),(1353,12752019613),(1354,3984965149811403989012),(1355,118479416146543790589607942),(1356,100067638698036),(1357,436884902009765913),(1358,15906078820),(1359,130304208306228),(1360,70730204146716229030150216),(1361,468396903650959368),(1362,9076834016645281546390),(1363,81000243739664874125524996),(1364,71335072983983906331328644),(1365,980472087565787576298069237766),(1366,19607695129203419520865495694713159684),(1368,8052374124127189899089050991738886),(1369,16510632155),(1370,564532698138107373520033136656),(1371,1062976521022021796),(1372,50583441154115),(1373,53332488683599),(1374,31435318297265438485454873),(1375,9445795942808658911377),(1376,3246847647099859902472),(1379,436884902009708569),(1380,2109588495269298967992738181750792),(1381,9445881510651353235601),(1382,47152018080079915230937104),(1383,2048768509300306193827614299308036),(1384,499956736397221924),(1385,436899747295649815),(1386,58830852235305),(1387,1040454672580345928),(1388,8117486214727653785732),(1389,4501537039771236974642),(1390,1040450274668765331),(1391,32644834507276465109377092),(1392,135255434240210),(1393,572024229194113079),(1394,3837386668332997222408),(1395,463926291318890537),(1396,14499438109751106387972),(1397,9371999953267922804862),(1398,2364151248841648267131735034245856980703191064),(1399,572022031244574771),(1400,15704875175),(1401,12751970451),(1402,454892702778163205),(1403,21763284487978060213174276),(1404,19607451713049867431821832945911513092),(1405,237708063293524588112805699590),(1406,436884902009823263),(1407,125909249368228),(1408,2097381),(1409,436884902143983641),(1410,584377824689863854081204355237),(1411,120411020501202),(1412,135255702692050),(1413,122060287819799),(1414,2364151248842439333102480067925218122222870552),(1415,2576170576490284032236265043787782),(1416,193141617416327572405648146436),(1417,1482789),(1418,1908956),(1419,778596042343690642022935424289930035455796109915833303076),(1420,1022435875957956761),(1421,21103644591356310488466182758950109190),(1423,9445881513402145972425),(1424,3984965149811873849380),(1425,106179065827373837923690248959914928029700),(1426,119988322837214792366891014),(1427,53330676514833),(1428,436884902009708561),(1429,144295842289536806560234485352461299482630),(1430,571992890495377446),(1431,118780098020886115820675078),(1432,1582191373794627758048966672064521),(1434,1837537923575791646),(1435,436900846807162889),(1436,1876188),(1437,1148553160883445982),(1438,140204242903215),(1439,105565464821812),(1440,1108014716520554662),(1441,15772475593),(1442,1802445),(1443,1679517),(1444,982954919004746136508650536964),(1445,3837377668281373466660),(1446,17114652862),(1447,1040435979809530009),(1448,980477830959744093445263982598),(1449,972878685253345416),(1450,35737819324452),(1451,17180762205),(1452,980486898087813609005347471366),(1453,32644834507274265884655636),(1454,454892702174224403),(1455,12953493657),(1457,1112484776747786402),(1458,778596042343679486204322845883524338978900729170068045860),(1459,11601985127770950130577648815998399130673497833508),(1460,118761551478838),(1461,3579064702802667421704),(1462,7951019038277249810684646955024390),(1463,311989604766107508682594058246),(1464,130303806234786),(1465,1153027619828457648),(1466,486445391383437348),(1467,118761551593565),(1468,571992890495377449),(1469,1067478470241067140),(1470,128657491910860),(1471,9408947485158747234466),(1472,9371761233896812986494),(1473,977398229544181913),(1474,7785341243557791547526),(1475,1153061708850118839),(1476,1040457421494337704),(1477,2364091348345092733545117020937704026971496489),(1478,1153051811768410208),(1480,4161200135),(1481,3579082729848782200849),(1483,1107991623554752678),(1484,140753327726749),(1485,1107986675685253289),(1486,17181794533),(1487,9408947490659057287334),(1488,1144042962843959422),(1489,1053968771273293926),(1490,4990044757899813657362177902157992),(1493,1062978719843868847),(1494,120960977182860),(1495,4685936917165052977193),(1496,9371972910221762240575),(1497,2097387),(1498,1067472972145934390),(1499,172883050740102098074403659647592524513352),(1500,17181663389),(1501,3246771085906261729288),(1502,14698397853),(1503,1058471821681655972),(1504,3579064689608527888401),(1505,572024230804963375),(1506,17181794524),(1507,15369412771),(1509,55529364168724),(1510,9445881513402414268592),(1511,17114341546),(1513,1031445275578122294),(1514,414379549934166035),(1515,31435797948646747076239365),(1516,3394597273064513642521),(1517,990904078744895620),(1518,12953493673),(1519,7971214781801839203305697019215876),(1520,54429986775078),(1521,1026937274548166740),(1522,74357682721463553765220518),(1523,819750800968704165),(1524,869818907756448972893133702926872613063016452),(1525,531454995149824019),(1526,3246910701343672049672),(1528,59380540940341),(1529,8634071638575643074644),(1530,7084410011900531949695),(1531,139652808818784),(1532,100617462030500),(1533,121510262734932),(1535,12282405033),(1536,35737685082153),(1540,125357748199465),(1541,8634058123378244501636),(1542,1053968221517553861),(1543,831925026319303464896424378384),(1546,7969700589106730508421),(1547,995403825450491986),(1552,118761551560768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481176,get4 s2481176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1682094c1e70dc1 0x258407884b3079a 0x79e2b485bd0426 0x82e1f6866305c5) (w 0x1ce42818a730a9d 0x24942fd85ff0d22 0x171458b42398982 0x1fbc11b84b58fc6)) (q (w 0x3c417181cf0472 0x1a1417882ef051a 0x1a8c48e86a50d06 0x1dac3ef87e5066e) (w 0x1a5c5db45478982 0xabc1bb46978d06 0x1a5c11086e1831e 0x16e447383a50756))) (q (q (w 0xf5425a46978ad2 0xb8c0e786970fde 0x82c3f685470a52 0x1f7c3f2833700ae) (w 0x43f484c10ed6 0x532000c0fd019e 0xd940b780930106 0x1f242e58b8a81fb)) (q (w 0x1f5426080291712 0x33c3de87cf0fce 0x1f220b7c0010222 0x3c411b820b8182) (w 0x1f1419b891d05e2 0x12d62e387d50982 0x12d429483d50415 0x1f540b787d30b8e)))) (q (q (q (w 0x1f1419b81110fce 0x43de87cf0982 0xbba000c057019e 0x2b4c1f340cf95de) (w 0xbc41078b390a06 0x1ddc413891d05de 0x20c41ea8aec82df 0x14a441584c113a2)) (q (w 0x12d609287f48417 0x202c1f681110416 0x202c088816f0052 0x1f0c41580290982) (w 0x306060882482df 0x20c42e38821046e 0x247417880f1175e 0x302105c82b0982))) (q (q (w 0x14a40f3883107aa 0x5bc41785c70416 0xa4260880b1042 0x22d445840c19056) (w 0x2e2441882130b82 0x13044058111161a 0x12d441580290fba 0xa541f3869d07da)) (q (w 0x13043bb88270222 0xcf419f87c31056 0x202c02b87dd0182 0xc9a0b7c0010052) (w 0x2b3a0f3c503045a 0x123c249865f0756 0x7944bc80e101d2 0x84c506420b8586))))) (q (q (q (q (w 0x19f41e98ba4845b 0x2374412822d1062 0x1a7434d820b0fea 0x79c1f385290a56) (w 0xcf40b7882f0b8e 0x1f0c0608331067e 0x208441380570222 0x1f74260880b0eee)) (q (w 0x6000882b0052 0x168c45883cd1615 0x2882060c2130b82 0x18143d5416f8c0a) (w 0x1114346851503cf 0x12fc363420b8d1e 0x151e0ba8146896b 0x3ea363c0e11445))) (q (q (w 0x2c3c35046f588f2 0x203e2918b388e53 0x241c3ea867d07f9 0x20d62888c0c87fb) (w 0xff245ac09506c9 0xa40888b690fce 0x241c3de800100ae 0x14321fec00100ae)) (q (w 0x1b6a286c8e907a6 0x1864208875908c2 0xc942a383288c33 0x1d6642386908a8f) (w 0x262424087e78a46 0x1f0c1fe800100ae 0x2de4416400187fa 0x401488190fd6)))) (q (q (q (w 0x228e2e088a287fb 0xbda0e6c1cd0fa1 0xdda17bc0f1095e 0xbdc15581e10456) (w 0x73443d89bf066e 0x20b4451887d00ae 0x1e3c01488190fd6 0x200c08888631082)) (q (w 0x1622115c00107fa 0xe94333856703c2 0xcdc286867d10ae 0x73443d89bf105a) (w 0x15c11583fd1006 0x20b443988a310fa 0x1e3c01488190fd6 0x408888631082))) (q (q (w 0x8ae30289cc839b 0x148c2408691168e 0x73402b87d11312 0x75c16a40018002) (w 0x3a45ef80579076 0x2c3c35141cd92ea 0x1bb40e685070a92 0xdcc15382af0dae)) (q (w 0x73619689e506e2 0x2bfc4d381f30ef5 0x290c2bb86070bb6 0x2c9c37642f79672) (w 0xb1c07483fd8d9a 0x7ac16a82db058a 0xce457982f71762 0x1f044f281cd0662)))))) (q (q (q (q (q (w 0x204c4068773065a 0x1fca17bc4c11016 0xbdc00044af91b6 0x205c00084af0052) (w 0x17145b242f78052 0x82415189d28a1b 0xcdc596837106c6 0x4b6196812d0bb6)) (q (w 0xdc41b1820904a1 0xcb42ed8337165a 0x2114366412d825a 0x3ec0eb81eb0dfa) (w 0x3845c889f906c6 0xdcc16b818701d2 0x94619683370586 0x1d82096c111025a))) (q (q (w 0x176c57f89a703e6 0x149450e85770c0e 0x1f0c1f68b390a2a 0x7ac5b3477b8002) (w 0x411a877b105e 0x2b3a451c821104e 0x3a407085ff0a0a 0x238450085890742)) (q (w 0x20bc0f585c5074a 0x209c26e88250ef6 0x4b425e87771042 0x3b2096c2f70002) (w 0xd8c06681d703d2 0xcb447cc2d713f2 0x4b4415878b107a 0x4b617b82c30222)))) (q (q (q (w 0x252e22984510d49 0x2b4c5b686831469 0x1c0407d8089010a 0x1b4e36c86d30d9a) (w 0x1d7a4adc1810955 0x7ec0f9897987da 0x236c3fd49a783f2 0x2ce42818ab9074e)) (q (w 0x1a84297828d0222 0xbc432b82c9123a 0xcdc4a5800105da 0xa340188628939b) (w 0x1c0437786f101d6 0x252c06680fb0dfa 0x1c0414686f08c53 0x125432a86f50d42))) (q (q (w 0x1b4a314c94b0c52 0xb2c24984950062 0x18a4177865d0592 0x2e4455c8ad30dc2) (w 0x273414a83371296 0xc5c17046ef8222 0x20142e285e485c3 0x9b459545e58ff6)) (q (w 0x161448f850704e6 0x17942e283a7074a 0x2e443fb87fb100a 0x14ac164865b1296) (w 0x1a84146891d0a5e 0xcdc17682f10cae 0x125a1d3c11111b6 0x7b43698479019a))))) (q (q (q (q (w 0x20141d2850d03b2 0x252c5c887f70ff6 0x8d408883a711b6 0x236c3df43a7866e) (w 0x437783a68a1b 0x4b425e84dd074f 0x234c59f45e585ee 0x4b400085e50ddf)) (q (w 0x1bd646d88008bcb 0x4b6000812d0bca 0x252c5c88ab90399 0x94414a83370982) (w 0x17960748af484a3 0x94617b811104a1 0x63c1bb80b50aa9 0x141c20886a491a7))) (q (q (w 0xa9c50480fa923f 0x27361b88afd055e 0x28824e8c52f1515 0x2bfc5a385150aee) (w 0x1efc00089a71672 0x124c1d686fa934f 0x1bee32e82c9092a 0x18a6177862905e1)) (q (w 0xb2c37d89a71009 0x1dbc08889d10c52 0xcdc26086e10fee 0x14a41ea8806934f) (w 0xcdc32b891d0442 0x239a1eac7f70ede 0x85436983ad03da 0x1fdc3b78237100e)))) (q (q (q (w 0x274e07884c10ffa 0x27662b48217043d 0x276440385d712fd 0x11e407c8497073e) (w 0xbbc17889d3019a 0x141c14a880507aa 0x408883a7134e 0x1b843fe87f70ede)) (q (w 0x18a207cc3370982 0x3e21d3c8d313a2 0x3e617b812d04a2 0xcdc2608b91074d) (w 0xe9e46d800084a3 0x8dc41840f981f2 0x238407086d3042a 0x209441781eb0bca))) (q (q (w 0x209c08888a30ef6 0x271c16187771042 0x8de26087e101e2 0xf5626085c50741) (w 0x20c4314c5b912e5 0x1b4e25989d7079a 0x19f41e984750961 0x8540de88310cbe)) (q (w 0xf3c314821a837b 0x1b64366872f0e16 0x7ac1ea8825037a 0xb0c3bb88210bca) (w 0x1b4a0dec4c10d8e 0xf54179882501e2 0x14a434e869b037a 0xb0c3bb882707ce))))))) (q (q (q (q (q (q (w 0x7ac19e833f0982 0x2b3c4c7858a837b 0x124428185070a0a 0x7ac47081bd01c2) (w 0x4443bd882f0bca 0x20844138001046a 0x4b411b82c30eee 0x23ba096c0f905ee)) (q (w 0x4b437741bd8aea 0xb5a07cc00101f2 0x27e419689cd019a 0x1e2c08888010586) (w 0x20ac46d833710be 0x3e600082f701f2 0x3e45b4812d89ae 0x1f1447c421b8052))) (q (q (w 0x122c08882c30ece 0x4b4483832d0436 0x7ac1b1421b81f2 0x6f62ea81bc846f) (w 0x5ba17bc4ab1441 0x148c2408691168e 0x86c07c812d1312 0x4b61d3821b0f7e)) (q (w 0x4b407c84d71841 0x4b62408b0681f3 0xa0c05881590325 0x2efa0b7c37106e6) (w 0x11142cb421b8aee 0x2cb4196816e874f 0x1e3c43181110fc2 0x3e440c882d066e)))) (q (q (q (w 0xcb411b416f8052 0x5bc46d8802846f 0x8aa000c0f90002 0xb0c60040f98c1a) (w 0x2c414181b682df 0x6de1b88373138e 0xccc141c1d707f9 0xd8c07480e1036e)) (q (w 0xff616b8afd07cf 0x21bc426879b040a 0x21fc014881f0586 0x4b2102c0011066) (w 0x18343028ba109ae 0x81443c85230d22 0x81600087d70002 0x2214109812105c5))) (q (q (w 0x4861eb85cb045e 0x7d40fe83ed0e95 0x15dc090885d078a 0x1f5c28a8b471742) (w 0x2802090c8331672 0x140c34885fb03c2 0x21343cd811111ba 0x171c43f84c1040a)) (q (w 0x2d0c5d044ab8002 0x250448488850286 0x1e6c15581e1098e 0x12ac42e84c110de) (w 0xa440f8111168e 0x1f5c000883310fe 0x81440481211106 0x443c8029103e))))) (q (q (q (q (w 0x4863028ba08053 0x2e0c0968691168e 0xa43eb852305be 0x410288090fe2) (w 0x4102880911b6 0x1f8406681b68003 0x3843d94029805e 0x161c0188acf16ba)) (q (w 0x171c0f289fb0b1a 0x8160c68554836f 0x12ae26789d50f65 0x10c3c588650ec5) (w 0x20f44a987a8898f 0x3fa2cbc393071e 0x1b7c37e8063010a 0x1ec44a983ad0d9a))) (q (q (w 0x179632e82c5058e 0xec41ef8a510aa5 0x1b3436486fd0e42 0xb141638953004e) (w 0x2d640e646298cba 0x3a416a883b039b 0x25d426385971576 0x1a6e19680010956)) (q (w 0x75c0e6c6cf0399 0x25d436380e90d36 0x165c2638abb065a 0x2c9234dc0010956) (w 0xce45a880b513ea 0x63445083790aaa 0xcb44f2869b0f66 0x12ac2cb84c71576)))) (q (q (q (w 0x3a40e6469b8002 0xb5416d82c5058e 0x1edc0f580010f5e 0x73628180011672) (w 0xcdc11d85e50c51 0x27fc49d886506f2 0x7340c689811142 0x3fc08e41cd8a0e)) (q (w 0x293c36680ad0dfa 0x2c9416282c701c6 0xcdc0c682d505b6 0x2ce40f588748477) (w 0x63445083790476 0x140c0e687b310be 0x165c19689e50d36 0x73600084ab098e))) (q (q (w 0x8ee32a86830a11 0x140c59c81eb10f5 0x275419682db12ea 0x7343da887301ce) (w 0x74c53241cd8002 0x39c0f2805900be 0x181435444c7804a 0x149428a86a88a13)) (q (w 0x17960a186a88b2f 0x542314c9cf0a4d 0x111431441518a2a 0x256449846298d1e) (w 0x299400280fe8d37 0x2cdc08e40058986 0x46401389228d8f 0x254c29785491302)))))) (q (q (q (q (q (w 0x197416282c7123a 0x20844f482d911c2 0x20b426180e70eee 0x73441580010f4e) (w 0x149428a8a1c8a93 0x20bc0ed88928da7 0x208441385e30436 0xcc1cf81cf0eee)) (q (w 0x1b7e0f5882e83b7 0x1b7a0edc1db0da5 0x1cfa0edc1db1672 0xf7c23280630dc6) (w 0x155408f80af14fe 0x1f0a371c4c30936 0x296424d8bd503b6 0x76e41684c301ce))) (q (q (w 0x1b7a377c0010f4e 0x152437786df852a 0x1cd22a4c1cd1056 0xb1409486cf0bfa) (w 0x2d740db85c70cb6 0x141414a882f05b2 0x208441389e90a0e 0x20ac3d380e70eee)) (q (w 0x4a600081cd105a 0x17bc23386110c85 0x177c2f185fd143a 0x211c41d88250e6a) (w 0x50c49583ad074a 0xc9c46f882f04ae 0x202c4a98295064a 0x238432b865b0cba)))) (q (q (q (w 0x141c28287c305b2 0x1ddc410882713d2 0x1e9c26180e70ef2 0x4a43ee8001105a) (w 0x152419881cd1056 0x6de145859e8253 0x4a43d386df03b5 0x4a60e6882b0002)) (q (w 0x1b6c514873f181d 0x76e17187a2839b 0xa563d187a103f2 0x111427d89e30d51) (w 0xcc4193868d0d1e 0xb7c17c831e8a93 0x7d40fe87650f3e 0xbe6000823505c6))) (q (q (w 0x1e7a368c6970da1 0x119c2aa86a912b6 0x1d9236fc17308ba 0x42e33e82f50216) (w 0x42c377c31f05bd 0x2d0c1e986df0ef7 0x1eb436887b90ba6 0x1d8c3d487af0742)) (q (w 0x8d43da82e313aa 0x417c87b70b8e 0x162432986a28dbf 0x6ca3d8c3a512c6) (w 0x54c0aa847102d6 0xf4c3bd803702e6 0x1eb436887b90ba6 0x1b7c281879f0f62))))) (q (q (q (q (w 0xb8c17c87b70b8e 0x27543b187a90f5e 0x5ae11a80010f6a 0x7f43b2868108ad) (w 0x139c3d683d50f6e 0xbe619b87a50f6a 0x7f43b28af30f3d 0x2b5424c824488af)) (q (w 0x1ebc3dc89250556 0x12662e387630f52 0x119c31c88690d21 0xf4c5a1810b02e6) (w 0xbe434084990ba6 0x152419c833b13aa 0x1edc193813b12de 0xb8c19281c508ae))) (q (q (w 0x1ed419883370f4a 0x181430685e48217 0x42c28186910f3e 0x1e8c0b58331064e) (w 0x942085c0010252 0xb7c18487a50df6 0x7c40fb87650196 0x1e8c14a81db0f6e)) (q (w 0x5ae3d087630f52 0x193a0b9c98f1249 0x19f41e9860301b2 0xc243d28b670f5a) (w 0x27543d487af05be 0x36600087a10f6a 0xb8c0f881f70ec9 0x1edc0b987b901b2)))) (q (q (q (w 0x5ac281879f1672 0x1e843da89d50f46 0x2ffc3d240d98002 0x1e843d180d9066e) (w 0x366094810b0002 0x2c0a085c5251331 0x17c3fd416b8556 0x3c4510811d1686)) (q (w 0xc045a382ff0286 0xcdc3f98681064e 0x1efc11a816b0662 0x8d419084c3031a) (w 0x4a440180d90002 0xc0414b8b6283b7 0x1fcc17e8a93064a 0x1ca2128c331066e))) (q (q (w 0x176c3218611054e 0x117422f8805153e 0x27442aa83d51726 0x200c3fe87f70ede) (w 0x37c51b42958546 0x25742b6856b01ca 0x20141d285c50b12 0xa5417cc5031672)) (q (w 0x1ff43fb876f06ee 0xa56401818d0986 0x1a0404b8b4710d1 0x28cc40285e31672) (w 0x200c2a7855507aa 0x1fcc17c87f70ede 0xa5419883370672 0x130c3fe87f70ede)))))))) (q (q (q (q (q (q (q (w 0x267a14ac803031a 0x288435089270caa 0x190c29285150c22 0xbe62ef86091672) (w 0x288217fc5150a01 0x2d0c22bc2ff168e 0xbe44028697100e 0x153c2aa852908ba)) (q (w 0xa8c3ec87f70ede 0xca217cc80306ee 0x28842d9814315e2 0x2d1c40386050c5a) (w 0x20140b9868f0d22 0x1fec17c85031672 0x18144c142f98fb2 0xa6e14d862a88cf))) (q (q (w 0x155422e846708ad 0x1dc446f892b0bbe 0x115c30286908933 0xc9c35384990a06) (w 0xcc419b87f3064a 0x130c14a87fb05f2 0x3640ed87d9031a 0x4a43df81291006)) (q (w 0xa562618a8283b7 0x283a0b5c16b01b1 0x1a0c30a42f98556 0x1cf439d87190dd6) (w 0x296c39e450188ca 0x154c35184650d06 0x17241d0454994ee 0x178c5a38a5c8bcb)))) (q (q (q (w 0xa9c519860385fe 0x1dac2a785550a52 0x1fb230ac3770fbe 0x1a0c2088b390472) (w 0x1f9435286a3050e 0x141c28187df0ed6 0xa9c30188ca8c9f 0x14a429786e10c07)) (q (w 0x1f9430a85070c9e 0x10f41bb87df0ed6 0x3640c684c302d6 0x18242ec86428c2b) (w 0x1a842c586110fda 0x10ac24986550cb2 0x234c22e8501084e 0x1dac3f289d10aaa))) (q (q (w 0xddc151843d0fbe 0x1f9430146978fc6 0x14bc37087df0ed6 0x1a5c283864f0a52) (w 0x5ac1bb843d0c2a 0x5ae06c818d0986 0x180e30485db0c85 0x185617f8b471119)) (q (w 0x178c35086110c06 0xa8c1538a33161e 0x252c1ea83771572 0x153c2948b9313a2) (w 0x130c2aa845f08ba 0x3640c6829502d6 0x70410a80fe8c07 0x99c37f86cf023a))))) (q (q (q (q (w 0xa1c36b86191166 0x197432a86590d42 0x109c53f849301ca 0x2f5455c8501080a) (w 0x15544e8843d1296 0x234c0c683771142 0xa5411a82678986 0x3640b58603031a)) (q (w 0xc243408302850f 0x3c414c836515e2 0x50c0b483270652 0x1c1444680f3027a) (w 0x232c51a823902ae 0x1414283818d0822 0x1a8c34186a51296 0xe3c2c5884481e7))) (q (q (w 0x1a4430280f3027b 0x2ce43518653168e 0x4f458740f38a06 0x17142c241578ca6) (w 0x178c2f48615074a 0x14bc294894b1196 0xe5409e42398d42 0x14bc0ab82390607)) (q (w 0x1b8413782a701e6 0x2ce42828507052a 0x76c0b582870a06 0x6341bb894b06e6) (w 0x194c09e40f381b2 0x47a09ec6a30a92 0x162c24883ad1166 0x178c2f486150473)))) (q (q (q (w 0x10141818a28880b 0x14a429781570d42 0x1b8413782a7027a 0xdcc4a5837701e6) (w 0x63414a82350986 0x140c59c850701b2 0x1f52079c16b050e 0x1f4c58781bd0442)) (q (w 0x155413383d508be 0x63426189d10a9e 0x4f63de87c51296 0x55e2838a29123d) (w 0x161c29785c50471 0x55c341856b0d46 0x140c59c87d302e6 0xabc15587c5027a))) (q (q (w 0x3cc0ed826f054e 0xddc4a5829506e6 0x3640c684c3087a 0x197410e81c081e7) (w 0xf84249813d8b3a 0x119402f83df07ba 0x2ae451482590ae6 0x95c19241578986)) (q (w 0x55c216842b04f2 0x1c3434e85550662 0x2cbc08e86db0e7e 0x293c37f80ff12be) (w 0x2ae45ea854f066e 0x29dc19d83390dda 0x4f20abc18d0986 0xf8424982590ae6)))))) (q (q (q (q (q (w 0x22cc1ef8a3307ba 0x39459781570556 0x1c3407f895f023a 0xcdc52786ed0dfe) (w 0x2f5455c83390676 0x153c34e855514ee 0x190a09ec4c3031a 0xc944d482630522)) (q (w 0x167410e41578b6e 0x19740e08157048a 0x17ec2fe83b10926 0x15cc0da83cf04f2) (w 0x1c3c39585e304b2 0x1c043798719165e 0x47407280ff0dfa 0xabc05780a9023e))) (q (q (w 0x117409e8b9308c2 0x10f42a785550d3a 0x130c55c8bd514ee 0xce419d83370662) (w 0x364079818d052a 0x1a4412b84128153 0x39403d80ff864a 0x1bac37285030662)) (q (w 0x2c4209ec33b0672 0x47c07f81578042 0xce419d8331027a 0x63453b85070a06) (w 0x1a04182413d8986 0x2740d981550f82 0x474578826301e2 0x1e405389e3038a)))) (q (q (q (w 0x3fc192869105c6 0xcdc198818d014a 0x1e628184c3027a 0x1a4412b85fb04f9) (w 0x39403d80a7864a 0x55c053411d8662 0x1bac372811d023e 0x29dc03c8369055e)) (q (w 0xcec198818d0986 0x2a428385030672 0x6340ed8001052a 0x14c203cc0f301b2) (w 0x29e1228ad1022e 0x91414685c1143d 0x10bc4be40a9847a 0x1a0c34280a9022e))) (q (q (w 0x2a635186a50caa 0x19fc2ba8ad70b61 0x26fc2e585c110fa 0x8f412282090b6e) (w 0x2b5c2d540f38fd6 0x16dc4df867f0aea 0x19c430880a710fa 0x17c298823b0d42)) (q (w 0x60c05480f3022e 0x1fac15583770312 0x27543c7884110c6 0x17fc10f40a78002) (w 0x244c548856d0376 0x8fc122848f00b2 0x740fe887b137e 0x39406f82e3038a))))) (q (q (q (q (w 0x1fac3c7884110c6 0x13d428180fe8153 0x2c3c5298b1108ee 0x26fc56a895d0756) (w 0x7417181fd10f6 0x218c08f80531526 0x4ec5ff87eb1082 0x14c43e883270282)) (q (w 0xb424d40f38f1e 0x10dc3488b110a06 0xdac13b82750bf6 0x95c0548a6b01e6) (w 0xce41938141064a 0x29c15583310676 0x1e3c4318bff0fd6 0xb63e8800113aa))) (q (q (w 0x2bcc194829901f9 0x27bc053c1f70282 0x1bbc3e88b4705c6 0x36400081db005a) (w 0x172c122402d80f2 0x39453d407980be 0xd9c245802c8153 0x3ce58980d98d2a)) (q (w 0x293c37f81e10009 0xcdc266895f144e 0x130c054833b0672 0x130c0c68a77031a) (w 0x3f60c686e2800b 0x634450826b06ed 0x293c0e886ce81ff 0x94406f80f11782)))) (q (q (q (w 0x1fdc3b780d9000a 0x8d419080a90ffa 0x1e8c261818d0f7e 0x122c09480f30002) (w 0x36407f869506ce 0x122c09480f30f46 0x161b386950002 0x1fec51985e308ad)) (q (w 0x1dbc2a785550932 0xce4261818d0fee 0xcc419b87f3064a 0x1d0432f40a98fb2) (w 0x2b3c3678009059a 0x123459c880503b2 0x39405485030a0e 0x63421e87f701be))) (q (q (w 0x130c19387bf0d4e 0x43d1876f0ffa 0x3640028331066e 0x1a541b3848b0252) (w 0x177c129400981e6 0x29405182b5052e 0x299c16887fb1166 0x140c59c880503b2)) (q (w 0x47c028802501fa 0x1efc46f80090232 0xce419d87f3064a 0x3640e78331066e) (w 0x130c0c687fd0ee2 0x143ec80010f46 0x1a541b3848b0252 0x3cc3d180ff01e6))))))) (q (q (q (q (q (q (w 0x122c094800101b2 0x2452002c69506ce 0x2c4c016400983ea 0x1a5424581291006) (w 0x198a002c00506ce 0x23fc3a1402d83f2 0xe441ca859c8153 0x3ce0e3839c81b3)) (q (w 0x176c30488950b21 0x42409a40fd8d82 0xf2a07fc4e500e6 0x564014411d91da) (w 0x4f602f8242826b 0x64a0abc1831555 0x194064415d82ba 0x5ae28787cc8193))) (q (q (w 0x1114302850f1119 0x1efa0c1c68d0d1e 0x4455041898d62 0x10457d41938032) (w 0x225c09a8362836b 0xbc209ac9f906e6 0xb1c16b41bd95d2 0x292434841c181c2)) (q (w 0x71e22185a6838b 0x24020edc67f05e9 0x19ec40a421d8cf6 0x88628b89ea843f) (w 0x271a11cc5450955 0x3743f0423b81ba 0x94633d8666847b 0x263212bc6bb163d)))) (q (q (q (w 0x175c035425981ba 0x8b62de822c80d7 0x82a033c64b00cd 0x19fc5704267918e) (w 0x9f61ca8ace84f3 0x60a143c6c1122d 0x172425a41838d82 0xa5602084c68523)) (q (w 0xa0a0e6cabb0399 0x1b0c5804283865a 0x8b633a822c852f 0xe82166c5c51401) (w 0x19d406042d1897e 0xbd62bd8be48183 0xa0a014c2d30051 0x2c40ae428383d2))) (q (q (w 0x251a0aec37306e2 0x2474178430389b6 0x28ea0afc16102be 0x53c01b813f116a) (w 0xbc20b0c15505c6 0xc860ac8a630cae 0x55417180370151 0x68c3ec8161134a)) (q (w 0x6c53c40a98a3a 0x72c2c041618022 0x1142d041cb8bee 0x6d412243a1808e) (w 0xec619c833b06f2 0x76c1e5c03b072d 0x15d42e689690b22 0x1016360893087c3))))) (q (q (q (q (w 0x4a2208c5dd11ad 0x7e45fc412981ba 0x10b630687aa8827 0x235a217c5f30651) (w 0xfcc0618075006a 0x241201ac3b907f2 0xbbc1788217042a 0x216c5a787e28187)) (q (w 0x8562dc85c70b8a 0xd9c00080050f65 0x2f1221bc66b0d2a 0x2ef430686a90a3a) (w 0x10dc3cf86c10f0a 0x2f141e3443d8662 0x1b0428e8785177a 0x1e143e444578f7e))) (q (q (w 0x2d2c4fe83a50bf6 0x10dc36081eb05aa 0x10dc22b832d042a 0x20ec1e842158662) (w 0x1e143de87670762 0xe3c4fe8a610bf6 0xb545a580e90cae 0xec6335854505b6)) (q (w 0xec21e8c6c111f9 0xf443de85c7065a 0x115c360845b1386 0xcc421e886d042a) (w 0x2f145124215886e 0x1b0428e8bbd0f0a 0x10dc19882150fa6 0xec636085ac842b)))) (q (q (q (w 0x85619b8437042a 0x246c5e2842d0f09 0x8545fd87cf177a 0x85621b85450662) (w 0x10b6009800b0ec9 0xdcc16a865714c5 0x10da21ec1eb044a 0x18140b54287850e)) (q (w 0x1a34222868f08af 0x2f1430682f688bf 0x1efc0d1851d0d26 0x2d6a17bc6c110da) (w 0x13142e282cd05a6 0xb4c2474461874a 0x1a4c281849b0926 0xe9405c84610bf6))) (q (q (w 0x2e636085c5098a 0x26d43c0831101fd 0xb1448e8a6302ba 0xb6c16a80e90cae) (w 0x252c2a281eb054e 0xdc41b980b10382 0xf0405c832d0cd6 0xa1c10a843705ee)) (q (w 0x21b41e0880481ff 0x1f4c0d1830282bb 0x3fc0ae87ed0622 0x3fe10a8437050e) (w 0x6d20aec2df0f45 0xddc122820f0642 0x19ac0f082ab047e 0xec40d1c94b0b8e)))))) (q (q (q (q (q (w 0x12ba0dac4370a8a 0x1f041e888110172 0x6d414384370fb6 0x89205cc21501fe) (w 0x252c33583730642 0x85421b85451722 0x2a43de40b98172 0x2a446d81888153)) (q (w 0x6d41b3832d0d82 0x1a5407f8215050e 0x10da054c0b9086e 0x205a054c0a90306) (w 0xf040d1880110da 0x1ecc10a84370a8a 0x10f205cc0a910ea 0x85421b85450cd6))) (q (q (w 0x200443a878b10be 0x1ecc05c87e911b6 0x236c400832d0152 0x2a43d980b90fd2) (w 0x3a40f482da8173 0x60e287840481ff 0x62630486c10d19 0x164a0d1c0b9086e)) (q (w 0x7a623481b5960a 0x1bba107c6c10d61 0x83c00242158222 0x18143e6420f8cd6) (w 0x83c360845e844b 0x115a107c66b000a 0x1a3434784450d62 0x55c52a42f78d82)))) (q (q (q (w 0x9f42c44157949e 0xc0e2fa8af084fb 0x9ec13b802b00f5 0x1ee0fe82e28057) (w 0x2a3213bc18d14ed 0x1aec48543b182b6 0x21a404b8526880b 0x1a3c222853f0c3e)) (q (w 0x122c35a86af0d5a 0xcc420286790662 0x109400c8160880b 0x11145da868c887b) (w 0x1a342f8843c88af 0x1a3c4f9845f888a 0x19ec35a84618d5a 0x11de2ad815488d3))) (q (q (w 0x2182246c9e31741 0x1a32247c20f080a 0x18a40a18445091a 0x122c198848f064e) (w 0xc7a246c20f080a 0x2bcc17182df1702 0xcc41b381110fae 0x1a42247c405041e)) (q (w 0x83c4a4449997ee 0x2b1c3f8448d891a 0x123c107840517fe 0xa2c5b7448d891a) (w 0x220c2e3823f0a9e 0x28c0e7807b014a 0x98412f82e30e96 0xcc41928af311be))))) (q (q (q (q (w 0x140c3ce886f0f36 0x2d1c28a8ba105ca 0x1fc41b583690fae 0x1014261848f17fe) (w 0x123424c8691041e 0x25d2246c20f080a 0x202407384c9049a 0xcb4202820f091a)) (q (w 0x1014107848d1012 0x278c3068ba0891b 0x1f5c198848f977a 0x1016202820f091a) (w 0x111434685150241 0xcb440441218d1e 0x126620288a0891b 0x158a255ca4506e5))) (q (q (w 0x12d635d846d0a72 0xfda263c6bb13ed 0x146c0b5407180e2 0x5ac35b868e82d7) (w 0x5ae35b86b11766 0x8aa266c6051449 0x111434684051142 0x5ac35a868f0a2a)) (q (w 0x5ae202816b0956 0x1ac2255c4711299 0x21fc3eb84f59292 0x5ae107816b0932) (w 0x12660a980bb029d 0x141c282849104f9 0x249433b875c8a03 0x1814512843d0032)))) (q (q (q (w 0x42c28a868d0bf6 0x7dc0f88a410d6a 0x44437782e3039e 0x194434641f186ce) (w 0x18141968a208a63 0x1ad408585150d1a 0x42e0f8816b1482 0x1f220f8c02500c5)) (q (w 0xf5422e87d50ab2 0x140c54e8555124a 0x1f4435a8a410d1a 0xddc151826b04de) (w 0x42c264816b080a 0xbdc522454985ee 0x11a2085c10b0a92 0x42e085846986b6))) (q (q (w 0x13d6107854509e9 0x2d1c17180a71701 0x6341bb82ab0fe2 0x10141b384f510fe) (w 0x21fa053c10b041e 0x101415584f51606 0x42c0538bff0fe2 0x42c10787d7041e)) (q (w 0x7be0f78b48814f 0x42c0b580a70919 0x7ac5ba40a7841e 0x5ae2898bac8217) (w 0x101622987570c35 0x2fb213dc43504f5 0x2704000443582b6 0x59411e41ab8356))))))))) (q (q (q (q (q (q (q (q (w 0x199c2fb882282cb 0x148423f8513087a 0x16e43aa423d8cf6 0xec079448d8eba) (w 0xb8c1288af313e2 0x8f4252869506b6 0x8f601d82e281e7 0xe6a079c47f01e5)) (q (w 0x1f72128c1fd03ea 0x10c227ac82f03c2 0x140416844318096 0x17144ae80e101d2) (w 0x127a168c3a5097e 0x19dc5cf44bf89a6 0x1566291879e8a93 0x259a2adc5371675))) (q (q (w 0x203c3cf45638a22 0x7ac3db8545086e 0x4d221bcb130f46 0x15641434135866e) (w 0xe7c4c7858c8ab3 0x2ce43db85c51326 0xa1c3d687b5086e 0x262c3cf44378ab2)) (q (w 0x91a21bc437050e 0x24d4443893303e6 0x11c432342478aea 0x15b609488328ab3) (w 0x15ce3e186050da5 0x140209ec5c30279 0x2f5c2f28a2d01be 0x18845c345818b92)))) (q (q (q (w 0x16b65be84a08b4f 0xcb45e545bd825a 0x24cc0f983988b93 0x104620885dd09fa) (w 0xece1dd83b31815 0x13f600781f51551 0xbcc177816301f5 0xe0c0d483468bcb)) (q (w 0x40c25b41a98716 0x14fc0004103890e 0x37424284b1125a 0x17c62ba89548bd3) (w 0x1642aa80b50489 0x3944ae40b58316 0x2d1c30281608c07 0x148c0a081430d22))) (q (q (w 0x21dc3cc8681064e 0x4d440e8331014e 0x212443587d501ba 0x9b41bc46158f2e) (w 0x40451f83008c33 0x1f5200bc30b002e 0x29c43b810181e6 0x20c443688850f72)) (q (w 0x278c5a38ba28c53 0x2c0c1988bbd0d22 0x21dc3ea85230556 0x19ac00087b9000a) (w 0x20c431486950a8a 0x1152314cbff0fde 0x1a444c284558bf6 0x220403c85c710b6))))) (q (q (q (q (w 0x73c1b787ef0556 0x145c3ea82e317fe 0x191e418862910fa 0x191c327c86d0f71) (w 0xc2c1b782dc8c8f 0x21dc05387b90152 0x2a644288310c8e 0x1a4a1b7c8c90fa9)) (q (w 0xf240e3844108ee 0x137c3ea8519094a 0x120c053887706de 0x3432780a710ee) (w 0x20c4314887d0152 0x216c589807886df 0x145c25084df0556 0x1fbc241862910fa))) (q (q (w 0x21dc054836f0826 0x404418864f014e 0x21dc053864e8153 0x2a654088310152) (w 0x2e8a080c6790d59 0x674263436f8c0a 0x14541b7419d896a 0x1a3c34684450faa)) (q (w 0x2ecc5d144778d86 0x1ad425ac5250a2a 0x21dc00288850faa 0xbdc054881d0cde) (w 0x221452084771062 0x20743378877000a 0x11dc41882f70152 0x50c01b8bda898f)))) (q (q (q (w 0xdbc28cc41702d6 0x131c3ea869105c6 0x2e14095831e86df 0x20dc0aa84a70906) (w 0xb7c1b784490882 0x1e6434887d505c6 0x265426384770152 0xf9c16b40a9898e)) (q (w 0x37443588490f2e 0x2a44038afd0586 0xdbc4e2887686df 0x1e5c09a436f910a) (w 0x201c06e886b1092 0x2fa209ac36f0152 0xde40b180ad004a 0x63408c811f06e6))) (q (q (w 0xdbe16b82c505b6 0x4d444284691039 0x1ee430a88a0826b 0x37409a86950002) (w 0x2a440383670a8a 0x4d40548a5e826b 0x11fc26b84a08153 0x2a43618830826b)) (q (w 0x19e447d897a8153 0x2a425a868e87cf 0x112618c81a88153 0x2f6a054c0a90fa9) (w 0xd1419244698286 0x225446a81e888ef 0x2d5c4fd41e98c12 0x18aa25ac5c712ee)))))) (q (q (q (q (q (w 0xaec1c344c78542 0x2a417b887c8c2b 0x18bc0cd85608153 0x143c29b855b0c4a) (w 0x18ec31c85928ab7 0x164e4f184248ac3 0x189645f8b47177a 0x1dd22c9c9cf0b25)) (q (w 0x4c3ad46298d02 0x2315c0150016 0xc141a2866b05ee 0x12c026821f0f3a) (w 0x20c0a8875a8c73 0x12ec0d98543082e 0x2344460847f09a6 0x13c31c842d014e))) (q (q (w 0x1d8404d80990122 0x4c0058305068a 0x12c026821f002a 0x68e05381a2860b) (w 0xc163ba86290609 0x1e52314c1a10eb5 0xa5c3ca463983de 0x193e291875a8c8f)) (q (w 0x194600a800b0026 0x1e54246856910a5 0x144424f8839073e 0x23a433c85430152) (w 0x1e0c23f88c10966 0x12c009801d0996 0x26402780150016 0x1e42246c8c5097a)))) (q (q (q (w 0x12343b484c105ee 0x123600a800b0026 0x19e42a184f70269 0x13c02588c10966) (w 0x17cc348449f8132 0xc9c192814904c6 0x1db415583770662 0x6040d88431062e)) (q (w 0x1d8404d80990122 0x4c400a800b0026 0x153a0a4c0490096 0x1234027804b13ba) (w 0xc5431481368863 0x2c024804b0292 0x225a0a4c0150026 0x5243b885f3865a))) (q (q (w 0x23643c14629860a 0x7ac13e82d10b6e 0x1243c3803f0f2a 0x1da407480e1009e) (w 0x159400a80130016 0x1d8400086290922 0x141c282875b0342 0x1da400e866f0a06)) (q (w 0x54009800b093e 0x10c418281490ee2 0x4c005801d0302 0x1240258131002a) (w 0x4c6281896481d3 0x3a404c80910366 0x52451d862a8293 0x52600585030122))))) (q (q (q (q (w 0x10c634786b90e95 0xfd425c89bd0481 0xe7c01881170eda 0x124c24a8313039e) (w 0x11d45ea82df05c6 0x19e446084b70ed2 0x1243be878710e2 0x6140c581810132)) (q (w 0x6343bc854d08ba 0x12cc294854f0eb6 0x12340a4804f0096 0x74074842d060a) (w 0x12460058013002a 0x12dc3b4847517b1 0x2c02580131182 0x21c224fc04f002a))) (q (q (w 0x12443b8849f0cf2 0x14a42a781810eb6 0x264027804b0966 0x10b40058013003a) (w 0x524246801501d2 0x2494019858481d3 0x12460c586c68293 0x46c470829503e1)) (q (w 0x1bc438483051346 0x1e1c01f86eb0dba 0xe0415185e683e3 0xc4c00180250042) (w 0x12e2001c76d00c6 0xc143be800300a6 0x23c38b86eb0dba 0x1db2001c787007e)))) (q (q (q (w 0x39416f84b90626 0x4ec06b80030236 0x7c43b8832f064e 0x1df41eb84d50ed2) (w 0x604182848d01d2 0x1c6c198818d0ef2 0xfc0c2828b0de2 0x4c00e842d0316)) (q (w 0xe3c380150016 0x21c431086bd0201 0x84c3cc867d0976 0x13c0258bdd0eda) (w 0x1de40c083050132 0x5400e875b031a 0x8623f800b0026 0x1e1c01f86950681))) (q (q (w 0xc31284e6804b 0x3a417882f30662 0x543ad83050cde 0x21c2001c00b0026) (w 0x1d2a012c099004a 0x4c012833d14d2 0xc1400a87790016 0x1e1c0f18a14804b)) (q (w 0x1e62031c3050efa 0x1e5457a80c30baa 0xc143be87870bb6 0x4ee15d825281af) (w 0x8ec031876d01ae 0x6040268049004a 0x6343bc81850316 0x2c009801d0eb6))))))) (q (q (q (q (q (q (w 0xc08988e1039e 0xc143378015085a 0xf942a5871c804b 0x8ec061803307d2) (w 0x62c182877d0f0e 0x30c19886248187 0x19e4054879d0b7e 0x1e0c01284bb0cfa)) (q (w 0x13c025847f09aa 0x4c00e875b01d2 0x44c47081150016 0x123400a842d0006) (w 0x229a012c3050cde 0x1db43ca85a10bba 0x1cbc38381ef079e 0x1e7419e86db0dae))) (q (q (w 0xc143be8787007e 0x1852061c3d7039e 0x253c12140d78d7a 0xc14172876d063a) (w 0x1b5c4a2863883c7 0x1e74061833d0f32 0x1e1c01f81e301ae 0x2384167804d0efa)) (q (w 0xcc4182866f091a 0x1c1c09d876c8187 0x134024877d007e 0x1e6206bc5b7039e) (w 0xc720f1c795128a 0x1af41c383850576 0x35c36b833d0e96 0x4c19882eb0186)))) (q (q (q (w 0xb943c3803f0016 0x10b447082cf01ea 0x4ea061c305002a 0x1db402680490bbe) (w 0x30c11d806301af 0x73c012876909ce 0x60418280e911c2 0x6343bc81850316)) (q (w 0x44c0058013003a 0x542168003022a 0xc4c15d8910804b 0x1e52031c04d0092) (w 0x28543cc8bd7128a 0x1df43c382410426 0x78a061c305009a 0x4ee02685c70b82))) (q (q (w 0x168432c856f14e9 0x1b6c376872f079e 0x22a41098243050a 0xc143be8787007e) (w 0x2414142824283c7 0x2f5c0ea84b9155a 0x78c3cc89450f2a 0x18c3b6813b0186)) (q (w 0xf5c26a876914b2 0x3a4026877d0f0e 0x6140c5866f091a 0x4c00e818d0ef2) (w 0x44c18280f50016 0x542168003022a 0x264a031c0250ee2 0x30e29081550886))))) (q (q (q (q (w 0x8433e83490975 0x73c49e82410f32 0x1e0c027804b05c6 0x2f744de876d08fe) (w 0x1de407484e7060a 0x2c009801d031a 0x2b62010c015085a 0x139c06180210a26)) (q (w 0x454012877100c6 0x2440c0875b0006 0x10b4074800b0026 0xb43ca4003802a) (w 0x4c2e585c50043 0x18e02f8a04804b 0x9418980f58eda 0xb8c16f80a9039e))) (q (q (w 0x153c29484bb0cfa 0x11fc027804b0a06 0x10b407484d50f06 0x4c00e8305091a) (w 0x1e52089c0150016 0x2a4031802d02e6 0x73c18280130cfa 0x239c010402d804a)) (q (w 0x73c182801300c6 0x240c3ca4021804a 0x1e6431089ad0b6a 0x150c4c9839f0042) (w 0x73c012802d0976 0x264027804d0096 0x3a426a878308fe 0xb60898015085a)))) (q (q (q (w 0x5544c984430105 0x2c00986510eb6 0x26404881b3002a 0x4c3278690809b) (w 0x24da089c0150016 0x183430484250792 0x135400581130c0a 0xc4c101411381d2)) (q (w 0x109430382df05c6 0x1a3400a800b090a 0x2f743b64115888a 0x164c18283311152) (w 0x111408a89190152 0x1b0c025868f0d1a 0x139c001854f0a52 0x1da4053877901d2))) (q (q (w 0x74216848d0226 0x4c400a800b0026 0x44c3b480a70ef2 0x540058013085a) (w 0x2c00984308007 0x77406b4115802a 0x23840538779039e 0xc3b8830501ce)) (q (w 0x4c089876909ce 0x5421680e90016 0x123409884948007 0x109206bc0a70ef2) (w 0x178c3ca82ff053a 0x1e1c01f8a350a02 0x2b4435041318efa 0x4c405a838d152e)))))) (q (q (q (q (q (w 0x73c189876d0276 0x2cbc17182df0db2 0x1de43ad80d701ca 0xfc24580a709ce) (w 0x10b4074877d0f0e 0x197432b866f091a 0xb0c3b882cb0592 0x7429783050006)) (q (w 0x14a400a800b0026 0x1df401f841c816b 0xc1416582c90586 0xc401082e281af) (w 0x1dc421680d70263 0x5418280030586 0x11fc25d867d0152 0x1e0c02785290096))) (q (q (w 0x26405a88d109aa 0x35e07480910136 0x16c35086170719 0x46408f82e700aa) (w 0x195c00a800b0026 0x16e18282cb0592 0xb8c5ee81cf01e9 0x35c02d818d0ef2)) (q (w 0x1e0c33e80a90b7e 0x234423f84d50976 0x12c294852f016a 0x2c009801d009e) (w 0x123400a842d01d2 0xc16187710cde 0x264048809b060a 0x125c26a88d080b7)))) (q (q (q (w 0x46c02a80270f06 0x15604d80990122 0x1e0c01280211479 0xc446884d505c6) (w 0xe3402a80e50046 0x1a8c19f82e70922 0x4c00e805b1786 0x5421680e90016)) (q (w 0x197432b866f091a 0xb0c3b882cb0592 0x24404d83050006 0x16243ca40218132) (w 0x1e641718575004a 0x107401780310262 0x139c245847f0cce 0x3a43be803f0f06))) (q (q (w 0xb2c164865b085a 0x1d2c33c82c30ee2 0x5400580130042 0x98a012c3050006) (w 0x5404d86670bee 0x1542548b7e80ab 0x29c3bc8bcf0696 0x3a401284d50ed2)) (q (w 0x843a58679085a 0x9600a800b0026 0x12543bc85030229 0x1344684055814e) (w 0x1974010802500aa 0xc2468015085a 0x13604c80910136 0x17dc0c080c30849))))) (q (q (q (q (w 0xb8c0268bcf005a 0x12ec333853f0eb6 0x9402a88d108fe 0x1dc4010874b0cf2) (w 0x10b4001865d0586 0x264048804f0096 0x4c24683050136 0x902001c0150016)) (q (w 0x4ba010c23f015a 0x1240258771062a 0x12c09740258342 0xb600181a10092) (w 0xc643b682910c8d 0xfc012801d005a 0x44c3b4877d0f0e 0x1e0c00a80130016))) (q (q (w 0x1d6c00180e909ba 0x960058013002a 0x145421286070895 0x80c14e808302aa) (w 0xb600a800b0122 0xb418b8b550ee1 0x4c3b08001039e 0xc1433780150016)) (q (w 0xc024804b025e 0xb0c19683fc805b 0x1e1c01f83170ee2 0x1d8408987690efa) (w 0x540058013003a 0x12c09783050cde 0xc6a026c0030092 0x4bc016804d05c6)))) (q (q (q (w 0xb9400180490096 0x236c3b6402d860a 0xddc19682ab0ee2 0xa0c16a404986e6) (w 0x1dc4161832d0382 0x124199833505be 0xfc01681810256 0xc074877d0f0e)) (q (w 0x1d843ad81130ed2 0x540058013003a 0xe17b8305004a 0x2a2005c15906e5) (w 0x15d405440138b9a 0x762bd80a8802b 0x2a2012c6210151 0x16c4054402d8b56))) (q (q (w 0x1262d780a8807f 0x8ca025c5b50151 0x174c054404d8b32 0x1562e780a8809f) (w 0x178202dc67f0151 0x175c05440918b32 0x26e2e880a88133 0x2a2056c5d50151)) (q (w 0x19dc05440b58cfa 0x35e11480a88187 0x2a2072c57d0151 0x188c05440e98c3a) (w 0x44e1e980a881eb 0x2a208ac2230151 0x23a405441198b52 0x4ae4a280a88237)))))))) (q (q (q (q (q (q (w 0x2a2098c9210151 0x266c054413b926a 0x61611380a882e7 0x2a20c5c6270151) (w 0x295c05441b391c6 0x78e55b80a883ab 0x2a20f7c3b50151 0x1cc405441f195ba)) (q (w 0x89e4ef80a88447 0x2a2114cb4d0151 0x2d04054423392d2 0xa465a180a88517) (w 0x2a214ac8f30151 0x16cc05442c99416 0xbae17a80a885cf 0x2a2035c06b0151))) (q (q (w 0xbec05441db83b6 0xbde4ce80a885eb 0x2a213cc2790151 0x2b2c054425784ae) (w 0x31e06380a885f7 0x2a2182c3bd0151 0x8bc054431b9612 0xc765c480a8845f)) (q (w 0x2a9214fc29f0151 0x1a6c05443418b32 0xd2e49c80a88693 0x2a21c0c3e10151) (w 0x17c4054438d8a92 0xef62d380a8876b 0x72a054c2470151 0x166400b41cb8b32)))) (q (q (q (w 0x91e2cc829a802f 0xe2a14dc599098d 0x35c01f438b8626 0x1c21e9c0ad00b6) (w 0x1e32038c5df08e2 0x1da400184210f8e 0x8842d643e1814e 0x2e2110c54509c2)) (q (w 0x107c21082210312 0x19ac34a8001082a 0xc1b383e10eca 0x8862e086be8313) (w 0x153a1f2c4d50961 0x202a1f4c52f14c6 0xf3c542437f86fe 0x107628b84be87fb))) (q (q (w 0x222a212c1e10599 0xc051442d8006 0xd1e00183468147 0x66a218c00311ed) (w 0xc15b419b8006 0x110e0018788856f 0x255a246c003111d 0xc42144918006)) (q (w 0x10560018414892b 0x10821cdc0030735 0xc47244218006 0x107e001841e892f) (w 0xe5a1cec0030739 0xc1a743978006 0x127e0018a78869f 0x11ba259c0031255))))) (q (q (q (q (w 0xc111446f8006 0x12e600189968447 0x2e1225fc0031365 0xc06244c78006) (w 0x139e00189c0818b 0xe02182c0030609 0xc0b043818006 0x6a600181a882c3)) (q (w 0x1cca1e5c0030795 0xc1d945218006 0x94600182508767 0x6aa054c0030151) (w 0xc0ce41ab8006 0xf9e00183e6833b 0x156a224c0030891 0x2d433340038006))) (q (q (w 0x2c014454988fe 0xa62548c148017 0x21cc06e80051291 0x12a4361882c8953) (w 0x152e2fd868c8953 0x272c1c1834d09cd 0x5e40b68386869b 0x94063410f821e)) (q (w 0x5b61d3868e818f 0x1a343e884a91719 0xeec0e343a78952 0x12a60c4893702d6) (w 0x252425480b50695 0x120430488c7028a 0x8ae3e8860d0456 0xe9c115884f0d21)))) (q (q (q (w 0x18245f8887a8457 0x8ac3e888bf0bf6 0x16c333422b874e 0x181407486408697) (w 0x12a605686c30576 0x139e00e80e90bf1 0x156e36188c70fa1 0x81c1c282b30189)) (q (w 0x3161868b73068a 0x81e303809b0529 0xe9c115855b1059 0x8ac5ee88028457) (w 0x8ac16f88028567 0xe9e2bc80a0868b 0xb8c0e7826f0b19 0xdcc1bb822b1006))) (q (q (w 0x171419b81550302 0x21fc1cf81c710f6 0x29042528b3910ae 0xc2440c85231316) (w 0x29c439847f068a 0x200c159882d0f6a 0x135408d42b38456 0x236c15987d0868b)) (q (w 0x1bba159c22b1006 0x17ec225455b86ce 0x109417588568aeb 0x1a341ae887317ce) (w 0x252423088c702da 0xb8c34a87eb0186 0xb942ad80010aea 0x200c1b3866f0566)))))) (q (q (w 0x78415589410456 0x1aaa0b6c2b30fd6 0x5b43e842eb804a 0x22fc28c80f882db) (w 0x21cc3e882e30a46 0x200c43f866b000a 0x29c43940058456 0x200c43680f30f6a)) (q (w 0x14079c7d10456 0x8ca07cc16d1032 0x1ad4063416d8c12 0x3e607c887b018f) (w 0x882119c5030ac9 0x3cc40c84619626 0x200c15987eb01f2 0xf38456))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,77380661402829674614841497),(2,139653009899585),(4,1062977070777671843),(5,1315850145779235573523702049059669615103352838),(8,128657491853445),(9,15638241382),(10,15369789542),(11,74355690229874573739974759),(12,128657491853459),(13,128657491853475),(14,15772442726),(16,468396903785332753),(18,17114718310),(20,67405399676663946124861573),(21,81002014753206636219023376),(22,9076870068534930620518),(26,574473397201542202150809305240),(31,9076843043636752203878),(36,1071984267951915110),(37,9076870065234516426854),(38,783718705347706983),(39,15638012006),(42,128108474212454),(43,119988322837214792299626500),(45,16577388646),(48,9740205143287027277828),(49,31435871668052554829561881),(51,4686026994657910317094),(53,7969916788278398328934),(56,905332389907341457),(58,756688309946753156),(59,8412688192243150422181),(60,328789163828871193),(61,15369412741),(71,14942214005766452543494),(72,1049464070926041191),(75,128657692844189),(76,128106594902118),(77,128108473950310),(79,35737685008404),(80,125909249466537),(81,11678236816),(83,5704785945),(84,574473397349129672136638931046),(86,15637749862),(90,2023526),(92,1026937271796375576),(96,8191327206726605135913),(97,17114783846),(98,140750441865385),(99,140203102306406),(100,62870636594534725597626501),(103,4686004479955556556838),(107,100616656707686),(108,531485236149411907),(110,974901),(114,15235047526),(116,16040943718),(118,207993875130454222513822023684),(121,140202765713473),(122,16040452198),(125,1252017190694215698),(126,125909182480553),(127,46733271146501),(128,140754603065534),(129,1108004268877750419),(133,486445391383437365),(135,77378373718300618474578066),(137,13490511974),(138,92919941062758),(140,131404995551334),(141,972892981723054182),(142,1153046863161106564),(144,140754535293054),(146,1031429879932010560),(147,1765427548214452242),(148,9371954912322101698613),(149,125907571621990),(150,14698610901),(152,8560262138232803868774),(153,2285845),(154,14765695129),(157,1031441426146426982),(158,3800358068347996520473),(162,1794195),(164,3984965150914137309189),(168,120407261945996),(171,8032148663392491817447551995682822),(174,101165270728728),(175,4686004453566807531547),(176,1108014165824995474),(178,427876053152079903),(181,120410818715788),(182,15369273446),(183,35737819324457),(185,140201826738278),(193,15369773275),(194,9408884436961980653670),(196,729663412842258497),(197,1148547113166618726),(200,193137990638882247014325813254),(201,1053962173263970376),(205,123706736386201),(206,140202833682625),(209,116556756066369),(212,1153027619828400281),(213,9371729704300569567350),(215,1153027620231053345),(217,1148547663123529830),(218,71335183677961896250147016),(219,35667370430758769427734575),(222,973056536625236998775969464324),(224,46733271146515),(226,1031445275578105908),(227,125357748953229),(228,1107989974220038294),(229,125359560679527),(230,1416241615949024695872086655212401595296907270),(234,40878588658308655252281199112474664996),(237,1044943977483362406),(241,1062975419631042662),(243,1067472972682985556),(244,77379812776034492367773872),(247,1062975419899781222),(248,972888032712745062),(255,7084364968756828586048),(256,125356406538405),(258,3579082729849251962905),(259,1058471819668168806),(261,140751716720724),(263,8523522113),(266,864791196161343513),(268,10846928735012546469922),(269,129207985799332),(270,140200082071702),(271,140200014823574),(272,463906499438387236),(273,140201223004262),(274,130306759295132),(275,15369535590),(276,17114316902),(278,495452590638030889),(279,1031440876592234598),(280,819750800968704162),(281,17114636381),(283,55529699729461),(284,116558433886297),(285,34088551882790),(286,13221929093),(291,1144045712696500327),(293,4353679326865300561939),(294,1933405),(296,1031440325292630162),(299,1148547662452695142),(300,30240126844950),(307,17181155412),(315,436897547668693017),(316,125908175741030),(317,3984915597021833199658),(318,17282012691426659095524608977703845892),(319,87421711753356),(321,16118471640268921975052720241322901510),(323,954846692409614360),(325,1108014716520022118),(328,15772229734),(330,1062977070777794662),(331,1876161),(333,1144045712696664167),(334,15369609373),(335,609136625364764877852272533606),(340,8560262138234951311496),(347,12953460894),(348,119988322805680797674160132),(352,14497259716),(356,1071984269831250022),(358,486444290798067748),(360,250093207523070283724399869958),(368,125906229469337),(371,1071967223575527526),(373,1153061708849987686),(374,34088551759894),(378,17114603622),(379,1148542163283918950),(380,454903698901245960),(381,9445881494157000843366),(383,14899962013),(385,16040419495),(386,77682892781152343275282534),(397,135255702519910),(398,1031434827801624678),(400,4686004453566807547935),(416,9076653868810889248871),(417,311984466277931287501548421126),(418,959382182840942694),(419,12953575568),(420,1153047412916944998),(421,124258908299366),(422,9445602261634725052569),(423,1153027619761332384),(427,98966516015165),(432,128657692786772),(433,32989040255012),(439,16118674494075822108845906928278339590),(447,12214337590),(448,8707894635969509474406),(453,9445602259984987791520),(454,1148545463496261734),(459,108312768168068),(460,109412279795844),(461,116009349562500),(462,124805442584708),(464,531481937547378695),(467,125906229469347),(471,11953868503918762827780),(472,396351403905458196),(473,1053962173867958469),(474,1062975417483559014),(478,1153061708849668198),(480,35738289086505),(482,125909249630372),(483,1067481769178464308),(484,1026932878649892996),(485,108312969625746),(487,21878079559),(488,123708548292761),(489,1017922379719188582),(490,3726679202636424093732),(496,729663412841750553),(498,9076798000494458511558),(499,1153061705292824720),(500,38387896309796549945917471),(502,10537345171),(503,292763115588993032),(504,269896318663066720822047588356),(510,98531808198624664120246307),(514,38085258972452033805811718),(520,567044850271465209527587250322),(521,125906363785385),(522,112710814679172),(525,893021),(526,15101239492),(527,120407396073604),(528,129203489095812),(530,486444290798067753),(532,436900846807654432),(534,783720354480799876),(535,15906726042),(536,10805788816),(538,396351403905458184),(539,1008889887938060312),(542,135255635476684),(545,140200685863069),(546,2097357),(547,720662262378004612),(548,1153027619291472025),(549,2089196),(554,1067461420562292772),(555,140752119578678),(556,26642808903),(557,104465886945433),(559,140753999093978),(560,815208161765417001),(562,1513254010118275088),(563,1058473469740974251),(564,990912328236245124),(567,633902377437140877206304964768),(569,1008921229187940496),(571,12953510058),(574,1824007332746125330),(582,17114325136),(583,1144044610231967870),(584,106115691372688),(586,999917878626549910),(587,70125667436400930001584260),(588,120956816408721),(591,135250803048580),(596,129205569658982),(597,9445795925764081000593),(599,819748051182075956),(601,11879653534),(602,633855828738069762216030404628),(604,106114550341789),(607,1153027619761234077),(611,950359038520238226),(614,15906586724),(627,129758144053350),(634,1026926279431553061),(636,17181597867),(638,71335072983983906331467939),(640,141574248110181199457729880137267545161732),(644,1067472972145688600),(646,92919202783284),(652,990912328840290461),(656,95668317429913),(664,1153044664741503072),(665,1576329145188302878),(670,8560302678878136598664),(673,1144037465621479582),(675,119858177212562),(676,15168348262),(677,2097261),(684,9445804950007443751057),(687,160631556181250641397392351397645446676486),(688,1157551013483913380),(689,1053963823134998552),(690,17114636508),(694,9371954912322101182517),(697,130306960523328),(698,2089069),(704,16783471058419256573356287085515055110),(714,70730720768154582065520804),(715,1053963819376902168),(733,486445391383535689),(734,1053963273581011148),(740,55529699713044),(754,84024698142543592942665746),(755,90067187386776791959224332),(756,74357018553090363077369909),(761,35737819324436),(769,257522056795314166892698214405),(773,125909249663177),(780,490928097538121760),(781,1648386740300103726),(799,2089189),(806,6789163013784072274065),(816,1112518866104737967),(820,1053931933741064346),(835,1769983931044413530),(852,1053962173263577112),(868,14351864145614343290884),(869,14352044320389790793794),(870,14499438098204019703812),(871,14647012050793696116740),(873,1053963821725753408),(874,14794766178158820032578),(875,14610172612439680614406),(877,15089787958356128956422),(883,3219725),(885,14351918195407746891782),(886,14462598659850004201478),(888,14794640053176776130566),(890,954856040003436596),(892,3219805),(895,3252503),(897,3350807),(902,3252519),(905,3350823),(906,3219755),(908,14499618272979467206722),(911,89070240825351),(913,3252551),(914,3252549),(917,3285319),(918,89070240825423),(922,14610298737421724516418),(923,468400752277266437),(924,15053020595190753755202),(933,1144003375592931454),(938,1026909785281298532),(940,120960910360640),(941,89070912028804),(943,810737003167514676),(944,864780198695960640),(946,729666712316706840),(948,954852191243370580),(959,1319071),(981,1053962173800874068),(995,15705284821),(998,128657491853468),(1011,981901829641314368),(1020,1026913084486623269),(1023,17114505373),(1041,17114259626),(1044,16510632083),(1050,1053968221718880453),(1051,130306423800013),(1053,14647012061241271173124),(1055,7416383839136856023180),(1059,130306759196736),(1061,1144024266716463193),(1078,12282405017),(1092,4058752127206357917737),(1094,1053967671761666148),(1096,2150158270771006118228631549427716),(1099,32989040254996),(1100,1148553159608156310),(1101,486445941139456041),(1102,59380540940329),(1103,135255098613907),(1104,436884902144081945),(1106,1153061708849987767),(1108,463904850171019305),(1109,3579091737048036941841),(1110,32988906012713),(1111,860281547810644108),(1112,4058752127205888016406),(1113,193140408490553001469529890820),(1115,8560320698774203957381),(1116,120960776315027),(1117,1108007568621084870),(1118,35667370430758769427669033),(1119,15839436957),(1120,1108004269884752022),(1121,571992890830938160),(1122,1843413),(1123,17181614237),(1125,2150158270771006118235229424582662),(1126,9076743939699629662276),(1127,9445746396616225005728),(1133,12148088985),(1136,30240126828564),(1139,56631627382820),(1141,3837377677628094578708),(1144,121510330630208),(1146,1148536666531086486),(1154,1582191373794443236556237485244420),(1158,130305013612608),(1159,1153027618821636249),(1165,141301472034900),(1170,59380540940324),(1172,129208187396292),(1174,1108009218089877702),(1175,1153052362263036112),(1176,17181745372),(1177,8560320698775009304709),(1179,14698586308),(1183,83017289097254),(1185,100063477383175),(1189,8523472958),(1192,382835108740366361),(1200,463904850170945558),(1202,1802433),(1205,35738288988192),(1206,106115020169380),(1208,128657692795013),(1212,6641557535997004120116),(1219,14765695177),(1220,118761551708317),(1221,14295834781),(1223,1802349),(1224,14295474329),(1232,70125113957525223174881433),(1236,16040419490),(1237,15168323767),(1239,140754535751806),(1240,116561655046169),(1243,35738289143849),(1244,129208187396260),(1245,129207985578148),(1249,125355600289829),(1252,6789226065828122878088),(1253,1153027619761160345),(1255,14832853182),(1256,4685909894469522038815),(1264,12751986845),(1265,15906726078),(1266,572010483352567839),(1267,35737685008416),(1268,414377898519330841),(1270,8412471985915394564120),(1278,486445941139071012),(1281,31435797948646749693878342),(1283,866596112242180293896524005406),(1287,454903697760395272),(1289,468404600568045576),(1291,1144042963045359742),(1293,122060287426631),(1294,1053962173263904832),(1296,1053962173263806516),(1298,130307833151588),(1299,3579064689608527872017),(1300,2576128492272046993798200480104454),(1301,120957017759757),(1303,4353895527687310065702),(1304,463926291654434857),(1305,2576128492272047016320048250077190),(1308,463926292661215268),(1312,2089180),(1315,1067410293070250025),(1316,1067479020399394868),(1317,262470492148165809933201719312),(1319,119688341966159519812812806),(1324,436899197540278292),(1326,1053962173263708200),(1328,69827176611919),(1334,17248010304),(1335,17247764559),(1336,797194311400996900),(1337,123616244075262640916799494),(1339,53332220174368),(1342,17248010319),(1344,12953510069),(1345,48380659310599),(1348,468400752277372933),(1351,106115154485412),(1352,486445941138989091),(1354,3984965149811403989012),(1356,100067638698036),(1357,436884902009765913),(1358,15906078820),(1361,468396903650959368),(1363,81000243739664874125524996),(1364,71335072983983906331328644),(1368,8052374124127189899089050991738886),(1369,16510632155),(1370,564532698138107373520033136656),(1372,50583441154115),(1373,53332488683599),(1374,31435318297265438485454873),(1375,9445795942808658911377),(1376,3246847647099859902472),(1380,2109588495269298967992738181750792),(1382,47152018080079915230937104),(1384,499956736397221924),(1385,436899747295649815),(1386,58830852235305),(1389,4501537039771236974642),(1391,32644834507276465109377092),(1393,572024229194113079),(1394,3837386668332997222408),(1395,463926291318890537),(1396,14499438109751106387972),(1397,9371999953267922804862),(1401,12751970451),(1403,21763284487978060213174276),(1404,19607451713049867431821832945911513092),(1406,436884902009823263),(1408,2097381),(1409,436884902143983641),(1416,193141617416327572405648146436),(1417,1482789),(1418,1908956),(1420,1022435875957956761),(1421,21103644591356310488466182758950109190),(1424,3984965149811873849380),(1425,106179065827373837923690248959914928029700),(1428,436884902009708561),(1432,1582191373794627758048966672064521),(1434,1837537923575791646),(1435,436900846807162889),(1436,1876188),(1438,140204242903215),(1442,1802445),(1443,1679517),(1445,3837377668281373466660),(1449,972878685253345416),(1450,35737819324452),(1455,12953493657),(1461,3579064702802667421704),(1464,130303806234786),(1465,1153027619828457648),(1467,118761551593565),(1469,1067478470241067140),(1472,9371761233896812986494),(1481,3579082729848782200849),(1483,1107991623554752678),(1484,140753327726749),(1485,1107986675685253289),(1486,17181794533),(1488,1144042962843959422),(1493,1062978719843868847),(1496,9371972910221762240575),(1497,2097387),(1500,17181663389),(1501,3246771085906261729288),(1502,14698397853),(1507,15369412771),(1510,9445881513402414268592),(1513,1031445275578122294),(1514,414379549934166035),(1518,12953493673),(1520,54429986775078),(1521,1026937274548166740),(1523,819750800968704165),(1525,531454995149824019),(1529,8634071638575643074644),(1530,7084410011900531949695),(1532,100617462030500),(1533,121510262734932),(1535,12282405033),(1536,35737685082153),(1540,125357748199465),(1542,1053968221517553861),(1547,995403825450491986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a07cc25105c5 0x3cc00240178cf6 0x3ce0898102800b 0x8ae00289651059) (w 0xd340ccc199056d 0x8ac29887d08567 0x16002882d0d86 0xe32115c0150ccd)) (q (w 0x26821a6c013002a 0x97c05143198632 0x137458c82f6871b 0xa4c5f345318226) (w 0x90c02c86d68527 0x16c5cb455b9562 0xb5c00582f08af7 0x2e16180dd06c6))) (q (q (w 0x53e24c8431029d 0x1eea16bcb3d07cd 0xf9e06e8001086e 0xdbc07180571645) (w 0xde41578a771506 0x15e0c684cf065a 0x142c2d2869d0a9d 0xe54200840b0432)) (q (w 0x1be402b8391000e 0xabc0ab86ed0e1a 0x22841bc8285066e 0x29c19689e713ca) (w 0x63406e8a771506 0x1e00283e7099e 0x2d1c18d8bbd0879 0x15c406847f0d02)))) (q (q (q (w 0xcc4142833702ae 0xcb44f288a106f2 0x29dc5418129000e 0x141f384cf031a) (w 0xcc42478690800f 0x140c6832d06e6 0x29c00388790a46 0x15c0ab400787ce)) (q (w 0xa144f28a771506 0x63426783791142 0x1f1400283e700af 0x1c1678357000e) (w 0x5aa003c0070fae 0x211c49b84690072 0x15b4348860d0f86 0x1c2b688f1000e))) (q (q (w 0x113c229859c800f 0x4a62688abc81c7 0x38a0abc51d0f95 0xb020b5c0dd0b82) (w 0x217c1b7c3b909be 0xcdc4a54391814e 0xf461e887ca87cf 0x204a18cc2bb0631)) (q (w 0x73c188832d06c6 0x94e039825304aa 0x4fc2a0810702fd 0xcb429083710662) (w 0xa8c15a84b30f96 0x176c18c882704a6 0x94e267827682ff 0x154c0c084430f95))))) (q (q (q (q (w 0x21bc0028451089a 0x1ebc2678253104e 0x5fe437800502fe 0x217c053819d104d) (w 0x5fc1e887af06de 0xe44003417f90de 0x6763d78297104e 0x6741e883190001)) (q (w 0x824428817f0d2a 0x37407185a50b7e 0x1f942ed8453089e 0x16e4071400182d6) (w 0x606e800110ce 0x114422980dd0d3d 0x21ba0b5c0010ca6 0x15a4433816b0c7e))) (q (q (w 0x172c09440018002 0x11fc4c487ca8253 0x5ae25e84c510be 0x113426b8b770a99) (w 0x1074002417f88a2 0x89a0cec39f02fe 0x89c43342558002 0xe7c0ce885f074a)) (q (w 0x4a43d7816b07c6 0x4227844d0b96 0x6762e28a028253 0x113c226825510ce) (w 0x5fc3d742558996 0x1f2c221882704a6 0x604437825510be 0xf8a0bfc4cb14ee)))) (q (q (q (w 0xe7c265844f089a 0x31c433417f82fe 0x1514000817f0b8a 0xcc40d740c790de) (w 0x5fe4a58a770d86 0x31c34a80070576 0x4a43f285450996 0x3f40c18c0c818f)) (q (w 0x217a07ec2bb03d2 0xf8c1cf83a5083a 0x12a407e88670b8a 0x14056844f089a) (w 0x409487e5018e 0x29c462885e81fb 0x252c198845b0f5e 0x3f441383e71026))) (q (q (w 0x1f94063800514de 0x21ba07ec16b0252 0x1400080fd05ea 0x411140c7818e) (w 0x3f6063885110de 0xc306801116f5 0x1cc12b853d0c0a 0x209c05387af09ca)) (q (w 0x4061809901fa 0x231442f886f0d6e 0xfa001c0c710a2 0x243a07ec0b50226) (w 0x233a094c6c5035a 0x1f2a0b5c6c50a3a 0x5ac3e54183834e 0x136406388510306)))))) (q (q (q (q (q (w 0x5820b5c0c710a2 0x76c00e872d00d6 0x136407e81f1125a 0x204c02d80d70226) (w 0xc0b5882707ce 0x406388510132 0x1ae1ad82288007 0x586111817f10dd)) (q (w 0x1b0c0b5c2bb0891 0x2144000816082ff 0xc00284cf018e 0x5860bf87af0576) (w 0x60e114835f0965 0x8a435a82fb0919 0x58400080070306 0xe06388510006))) (q (q (w 0x58606384d910a1 0x6c00c80110e59 0x66c0ab846e8307 0x231442f80a70f5e) (w 0x31c4288099030a 0xc0008161002a 0x6160d1885e82af 0x21bc0c285170151)) (q (w 0x214404c816102ae 0x55e0008003018e 0x61428b84df0151 0x2640ab86b710de) (w 0x400180c710a2 0xc182868e8153 0x94c3d780070002 0x214441380a9000a)))) (q (q (q (w 0x130455d4157818e 0x1444103801882c3 0x138c1dc84110a3e 0x55c281816110be) (w 0x2a400282530f5e 0x540638851104e 0x1cb2054c0030002 0x14440f982070032)) (q (w 0x4ec1dc89330a3e 0x7ba0abc0150132 0x14543e541858c1e 0x4a40b080048337) (w 0x78c0e789e90f5e 0x217c0cd81830c0e 0x614054850302ae 0x406388510006))) (q (q (w 0x1f2a001c0a912ca 0x1a054c9650a46 0x1f2a003c6b50d82 0x217c054800704ce) (w 0x3a6074892e8153 0x12094c4df0009 0x1adc00241578d8a 0x69e36080048337)) (q (w 0x120d7c5170009 0x147400241db89c2 0x7be28d800483d3 0x120f8c5570009) (w 0x14dc00242078a72 0x95629d80048447 0x1212bc46d0009 0x136c002427789ca))))) (q (q (q (q (w 0xbd62698004856b 0x120d6c1ad0009 0x14d400242fb8a1e 0x162ae8004860b) (w 0x11ca18cc5450a85 0x1514293435f8a8a 0x6c62a281b086df 0x2fea003c6c3000d)) (q (w 0x2540d54391835e 0x3ce26e80f28357 0x57a159c30f0565 0x144c28c415f8ce6) (w 0x18e2e18062861f 0xb420adc15b0641 0x3a40c142d1818e 0x5840f7825705f6))) (q (q (w 0x1a3c02780a90a06 0x2d7c3d741618d86 0xa440c14321899e 0xc8434781ef05f6) (w 0x58636181610ffa 0x60a190c6c31765 0x1a3c22283d185f6 0x1532190c6c30642)) (q (w 0x584361868f0a06 0x5862288321089a 0x138c09482530f5d 0x62c1d984a28643) (w 0xc84096811308fe 0xf8e4378161104e 0xbde332811305ed 0xfec1fc84390021)))) (q (q (q (w 0x48c1ce853f07f3 0x44c08d80f30962 0xc6c333817305be 0x58441380a70f5e) (w 0x21bc1f1885f05ee 0x217c05387af09ba 0x48e0b0882707c6 0x89c0fa80f30795)) (q (w 0x2e43d78015078a 0x584413848b014e 0x128418c81ae82e7 0x22ec0bd82f7825a) (w 0x1a54089847f096e 0x48c0b9885f0642 0x204a091c161104e 0x16c437817387ce))) (q (q (w 0xc860b088270186 0x48e190804f0245 0x14c440981e516a9 0x2a405387af10de) (w 0x48c3fe80030fca 0x60a0f2c161104e 0x2ad402a81850316 0x44c2f4886f03ca)) (q (w 0xffc20384dd016a 0x1024043808d0116 0x209c05480a70f5e 0x61609187fd02c2) (w 0x160c18e84cd0701 0x3cc2f481850172 0x1ebc05a811309ba 0xc054848b014e))))))) (q (q (q (q (q (q (w 0x58441381230ffa 0x60c21f86908007 0x48e02d81728153 0xc6a0b0c297104d) (w 0x7d40c480a9090e 0x1334113816d0076 0x2d442880c70ffa 0xffc203808b156a)) (q (w 0xc2048087011a 0x101c0458ab502c2 0x1024043808d07fe 0x22c0b68ab48153) (w 0x21c04683ff080e 0x48c0b041738812 0x7d420f84890cce 0x54054817303fa))) (q (q (w 0x2340458087156a 0x1ff4204840707fe 0x2a60018851018e 0x140c0d384cb1575) (w 0x161c2fd86910d1a 0x17143358a610ca6 0xc42880a9039e 0x31c17187fc8153)) (q (w 0x2a600188510152 0x31e28886050305 0x1314227844d0339 0x48c1a48ab48247) (w 0x22c001885110be 0x21c04683ff080e 0x2a443786b50812 0x2a60548a7c8007)))) (q (q (q (w 0x111434680c70d1d 0x38a001c0030152 0x2a600186530c96 0x2ad2063c5c10005) (w 0x15a443785030aca 0x1134071869f0a9a 0x22c043845108a6 0x102420383ff011a)) (q (w 0xc33680c70152 0x264456640a98fca 0x1304267885f0f5e 0x23404580870152) (w 0x21e204840707fe 0x1ff412988db0f5d 0x22e04380030002 0x21c0458bdd104d))) (q (q (w 0x600180010ffa 0xe00081ef07a1 0x21e0008a6f0d1d 0x29bc0438bb30005) (w 0x44c1f240018002 0x21e0f081d48007 0x44c14883b307e5 0x22e12b8129060a)) (q (w 0x23632d82e90b41 0x1f3a054c2b31395 0x440c440c79732 0x38e50e80190036) (w 0x22ca026c1c30099 0x41a141238002 0x5ce000890482c3 0x1cd20c1c0010dad))))) (q (q (q (q (w 0x437541858002 0x23e000808e8317 0x1bc20cec0010dd9 0x436d41e58002) (w 0xace000873884a7 0x1b52174c0010e31 0x436543218002 0xe0600088ca8687)) (q (w 0x157a1e8c001149d 0x458843e38002 0xffe0008b3087cf 0x29ca0c8c0010321) (w 0x414144018002 0x101e0008b1a8507 0x224213ec00104f9 0x428044098002))) (q (q (w 0x104600085808817 0x156a20ec0011495 0x4005441f8002 0xaac58181e88003) (w 0x1ecc57983310fd2 0x53405f86448017 0x12e41a3837d06f6 0x7e416f800b1056)) (q (w 0x17d45798299085e 0x7d43b481410652 0x2e3d5807b05c6 0x111c049844b06c9) (w 0x2c5af886d0a42 0x2bcc194842f0532 0xb8c0fa87690282 0x2e40087ab00f6)))) (q (q (q (w 0xe05a847f0005 0x51c2a3809d16e1 0xbae06182ea828f 0x1f5a1bdc72b0e91) (w 0x11143028ba10a2a 0x29c536868f0d1a 0x21e400389ae86fb 0xc3c5d0443786fa)) (q (w 0xb8c5a388bf0c0a 0x10dc404837d10f2 0x285c5a28ba0861f 0xf94027808a86fb) (w 0x22e23f80b50226 0xc621f2c9b90b29 0x7d41cc443789fe 0x10f62bc84fc8873))) (q (q (w 0x1c221c2670f9d 0x514005836e8893 0x241e5844d8d22 0xf1414a84491002) (w 0x215430585b70c12 0x8d45f180150b96 0xbec3d542958b82 0x69c49880e9078b)) (q (w 0x2154305829504ae 0x2f8c2db80150b96 0x38a074c5c1046a 0x53a0f7c2fb03de) (w 0xe44347414f8286 0x19e410386ae852b 0xd7e04a835e8893 0x77c15282ad02e5)))))) (q (q (q (q (q (w 0x17c031813d1426 0x66c14a444f8426 0x114635a8266852b 0xca414c866904c5) (w 0x2fc127864284c7 0xdc2238203017a 0x1a4416f82e30016 0x108c130842f0bea)) (q (w 0x200419482630832 0x2ec218400b865a 0x25ac3f4400b8016 0xb7c22883650612) (w 0x2004049833106ce 0xcb40a680950302 0x18141e240bb8016 0x246c346868f088a))) (q (q (w 0x2ec2188150849f 0x2e0a18bbd0016 0x249205dc60d03cd 0x2ec06341e78a96) (w 0x1dfc15b40bb8f56 0x31e183834f16e6 0xbb4179833507fd 0xc1e199837084c7)) (q (w 0xb6a184c1af0d15 0x20ca019c0330062 0x236c3dd80a717ba 0x21e445f87d6869f) (w 0x5141be8605069e 0xd3c43c82e31702 0xd9628a8aea869f 0x4840038b131011)))) (q (q (q (w 0xb3420d83d486fb 0xb3609081a706fa 0xd3c3f882210521 0x1a441b2885d1012) (w 0x29c3dd886d103e 0x48453680071012 0x159c164437d859a 0x18dc31689250b0e)) (q (w 0x1fc42e3837d0bf6 0x4840038809069e 0x202458982cd10ba 0x1eea166c121000e) (w 0xb3443c830f1322 0xfb403d874a859b 0x1a441b2857709fa 0x21e453680a70f76))) (q (q (w 0xb344418609117e 0x48609080071012 0x60c0b9872307f9 0x35c2bd42cd81ee) (w 0xac457240d7861a 0xc360038b008563 0x4e603984e30271 0x158a187c4c705c5)) (q (w 0xd3e346868f0c0a 0x153c2a680b30321 0xd9614b89c28167 0x51e00c801b028d) (w 0x6121bec3d90a99 0x6bc45c41858e46 0x69c34743c583b6 0x2f743de43fd8722))))) (q (q (q (q (w 0xd62ec803487ff 0x456072811501f9 0xeee24183bb0735 0x106615782a70305) (w 0xa220dc4550d15 0x120c1cd4029895a 0x10c62748408885f 0x231a097c1ab025d)) (q (w 0x19343df4447800e 0x114406e812e88a3 0x2e6c051806d043a 0xc44084845b06b2) (w 0x1b618882df0d02 0xbf4180804d00b5 0x274185835905ba 0x6ac0d8404d820a))) (q (q (w 0x6bc1e584a6813b 0x2302082c1db078a 0x5ec18c412f85ea 0x46e089811b1176) (w 0x11220bdc0070d19 0x26408a41ab8336 0x6c61ad8340822b 0x4a425083bb094d)) (q (w 0xcc1f84129835e 0x2d2c59082c5058e 0xa3410c403385aa 0x99a0d7c59d0b42) (w 0xadc1c341db800e 0x11fc26a811a843b 0x19bc2e088bc85bb 0x92e165824a85eb)))) (q (q (q (w 0xbe011802f0481 0x179206fc0df04f9 0x19e4097427d8dfe 0xbf60038930825f) (w 0x129441b823d0791 0x5de0bb8436847b 0x4e2180c0a70171 0x9c08f4139862e)) (q (w 0xbc2013c3af0062 0x2b6a018cad3066a 0x2d416e43118bd6 0x13e42a342dd825a) (w 0xc3a18cc485090e 0xf22187c4a50906 0xec45f84410b1e 0x1f9a1a0c3d705c6))) (q (q (w 0x1fd21a0c341126e 0x225a1a0c341088e 0x231a1acc8e104d6 0xd061a083af8d86) (w 0x24c414e8b9d17e5 0x20ac361820a8777 0x82a1a0c3410417 0xebc41243c59316)) (q (w 0x82e1058341078a 0x10143a8852d05d1 0x16741468a290c36 0xa362b483a1145e) (w 0x2ae43e288bf1079 0x17ec12684cb0bf6 0xd061398618849b 0x15a42e285850b12)))))))) (q (q (q (q (q (q (q (w 0x6de14781b6878b 0x1ecc3dd87ff0f3d 0xf5e5fc87a28793 0xe840ce81b706e1) (w 0xfc60c781870cda 0x1fa21ebc06d07ad 0x10de3d087bd1322 0x110628689910de9)) (q (w 0x11043d288c30791 0x124a1e4c43707ae 0x1b3423d83c90a0a 0xf140c683f105d2) (w 0x9cc2fe85ff049a 0x7ac0f681d904da 0x16242c281cf03c2 0x171433684cb0742))) (q (q (w 0x2e4c20341ed8ad2 0x186c2858375049b 0xacc3a887450802 0x2492136c2e90642) (w 0xe02135c26f04d6 0xabc30d850b13a2 0xc8413687510e8a 0x59c1b9426d85d2)) (q (w 0x6bc1ec855304df 0x19b4265818715fa 0x118c59b80b684e7 0x14cc455819c86eb) (w 0xe84385874704e6 0xc42139c66d0996 0x6bc57481bd01aa 0x15341b681bd87b2)))) (q (q (q (w 0x1d3438685330a9e 0x1b3430982530306 0xc465c983a1071e 0xc440c3826f0a9d) (w 0x1be42858b930056 0x24940ec82730dce 0x9b42f686130752 0x7b41c783a50746)) (q (w 0x19b42e285690742 0xe8413685fd0996 0xe3c1d183a50ad2 0x19b42e284cb03da) (w 0x59c1298b3484db 0x1532137c54f06ee 0x1d343868533037a 0xdac0c384010306))) (q (q (w 0x1b342858b9304de 0x184c1c783a10df2 0x61c0c7819c837b 0x154c1ec81ae84df) (w 0xdd2139c167066a 0xddc139819d0a66 0x6f4385874704de 0x184c49281d904e2)) (q (w 0xea42b483a10bfa 0x132c1d1826d04d6 0x7b41d2866d0b8a 0xddc285824c837b) (w 0x1d4413787450c36 0x9ac0de82e90642 0xe942b483a104da 0x132c0f6838f0746))))) (q (q (q (q (w 0x154a0dec66d0b8a 0x2e4c231824d89d6 0x1d4c1e8861a84db 0x197c0dd8a2e8623) (w 0x154c27784ed07b2 0x15a429682730a9e 0xdd633685c50996 0x197c51781bb035d)) (q (w 0x153c2a984ed07b2 0x101434e8699066e 0xe84188870d06ea 0x1714136840f0ad2) (w 0xdca0d7c4cb0cda 0x7b40d7837704d6 0x28bc276837c835f 0x9d40df81b90cbe))) (q (q (w 0xf220dcc5690bce 0xdb40dc81cf03d6 0x14ac34286a306d6 0x9bc20283e70e2a) (w 0x6bc0c3818f031a 0x15a41d081bd081e 0x7b41d183a9074a 0x6be33685c50996)) (q (w 0x1a14351836b0bcd 0x10141c083e70e2a 0xa342a9818704de 0x166c106805d07be) (w 0x2b54155823f141e 0x132c1d081af03c2 0xe3c2b485c50cda 0x6be0f683a90746)))) (q (q (q (w 0x6e627984ef0a99 0x6f60dd8ae90431 0x6fe27884ed0a99 0x15340c384011669) (w 0xba4341850b0aaa 0xf220dcc6f90372 0x9a413281cf1536 0x17f42f7810b124a)) (q (w 0x6f432f81bf05d2 0xf6c17c859f0752 0x6bc2ce83d90372 0x7b41c783a50746) (w 0x19b42e285690742 0x2dac1e4410b8996 0x24941348265039e 0x17f42f785c9037b))) (q (q (w 0x11f417480d101aa 0x17ba068c569037e 0x3562b485fd037a 0x60a0dec24d0aa9) (w 0xacc0de8187031e 0x1b3416380d301aa 0x1c4c068865f0376 0x6e408587110e1a)) (q (w 0xe8c1d2838f0742 0xbe41ec859f0752 0x15a40d7859d07b6 0x19b42e284cb03da) (w 0x2bf4157819c81a3 0x67206ac26f06f2 0x9c41bb80b704e6 0x76410c80d504d6)))))) (q (q (q (q (q (w 0x1d1419085fd124a 0x9bc2aa81bd0a16 0xf6c17c80d10e16 0x6bc2ce859f07b2) (w 0x171433684cb0742 0xe8c1d2838f0ad2 0x12bc3d240b783da 0x1e7c291830e81a3)) (q (w 0x49a085c7b30f46 0xbb417780d315d2 0x42c03680d1042e 0xe8421b8371065a) (w 0x63404483a9071e 0xa9c2b481b706ee 0x7b41cf83a5016e 0x8fa044c66d0b8a))) (q (q (w 0xa9c04481e10422 0x1f4a044c5c5016e 0x2de4178875075e 0x1f5a062c6c30189) (w 0x11640c140d18242 0x42e30283c681a7 0x1e8a090c46b0c91 0x7844734127814e)) (q (w 0x95c0cd8004835f 0x6de072839c800b 0x216408980250091 0x6e62e585b7069a) (w 0x6c00880190731 0x117c28a8a9c8377 0x124361868f0d1a 0xa5c60480b50226)))) (q (q (q (w 0x82410985c70b6e 0x6fe0898c08837b 0x24c411388350691 0x8662888b3883db) (w 0x29c11380e9181a 0x2d4095828b104a 0xb72074c5cb0b6e 0x29c5f1808b09aa)) (q (w 0x8d40748c09105e 0x84c0de85c70372 0xaa4051408b8412 0x3d43aa810700d2) (w 0x124081813101ca 0x6fc26e80b501fa 0x171c2db8c090f6e 0x1fec414843880d3))) (q (q (w 0x89c01d81ed000e 0x4ac01f828b02da 0x1a401dc015016a 0x16dc10982090116) (w 0x56c0b440698b96 0x14bc19f8ad302be 0x3a6003834e8117 0x40e302860d01c5)) (q (w 0xf2c49281c30091 0x24dc11e81cf07d6 0x12042fd82e30b7a 0x18dc3db80e3028a) (w 0x182430686890c5a 0x1261b382870c0a 0x41e14388bf0f3d 0xa1c0838049069d))))) (q (q (q (q (w 0x12407487a28093 0x2ecc2cb4049850e 0x41e52086b501d3 0x1560fe8055116d) (w 0xca095c04f0591 0x16e404481eb065a 0x1eec083879e8067 0x82c3cf41078092)) (q (w 0x1e9a098c48b020e 0x57e083815b852e 0x1e9c36184bf0f3d 0x2a3c3d14169820e) (w 0x1e7a0dcc1cf13da 0x1b0c34986c301d2 0x38421840e98f4e 0x1aa41d683ab0ad6))) (q (q (w 0x16342c38a91152a 0x3a42fd86050c1a 0x171c3d987630f52 0x31c3d140e98f42) (w 0x6e43d386c301d2 0x1e9c0af87b702d2 0x1e9a063c131020e 0x184406740e98092)) (q (w 0x2d401f82c90412 0x72c194403f8226 0x142434640cf8cce 0x1e7a083c6c3088a) (w 0x41e08389650a2a 0x572098c2530e7d 0xb94083831f059e 0x56c3db415d846a)))) (q (q (q (w 0x1e8c1618c01045a 0x2a2457b415b82ba 0xab4069415d827a 0x3dc0ae8285089e) (w 0x22c42d185710f26 0x36417a822d1112 0x84c2e0866f17d6 0xbc51340d382b6)) (q (w 0x1c9c39786cd04a6 0x69c1c8893082bf 0x6e62e0844e82d3 0x94c029802f1581) (w 0xf3c393872f0d9a 0x57414280f70372 0x6e62e082130086 0x26c412b85d907f5))) (q (q (w 0x1a7c42541bd897a 0x11fc24a812f0a52 0x1d40de8035097a 0x1b34129801f014a) (w 0x13441e787270e5e 0x57414281b9097a 0x3dc3298571079a 0x168c444804301e2)) (q (w 0x2fac45880d905ea 0x84c2e082350cde 0xf3a01ac15b01a6 0x574142815f089e) (w 0x222402180f70ae2 0x22c406c82f50b46 0x84c2e0866f17d6 0xd60ad8035099e))))))) (q (q (q (q (q (q (w 0x1a344e789e31119 0x8b435a868f088a 0x2962e088890662 0x2945d88b5f105d) (w 0x2224116803505ca 0x29c41c340a58b82 0x1f4c0d0800706ca 0x8d41728bb1105e)) (q (w 0x22241988213006a 0x8b405288050b82 0xafc090888c81a7 0x226416b861f099a) (w 0x8d404886790202 0xedc08e40918d72 0x11c4037888d07ea 0x226416b861f1182))) (q (q (w 0x1ae433c810109ba 0x22c407880350122 0x19bc10985a3079a 0x8b42e088890662) (w 0x3004417406f81a6 0x8b4052880500de 0xa5c037c2f50cb6 0xcf413e81828123)) (q (w 0xb8c0e78a6d0042 0x170433781250196 0x243434681110426 0x8b401a80910fea) (w 0x84c45881630086 0xbd432d85c11112 0xbd432d88ad00de 0x24604887f480df)))) (q (q (q (w 0x2960e782e303ba 0x17940668359065d 0xa140f287010e36 0x1bc052823f0042) (w 0x10c33780350222 0x222410988b102c6 0x1be17a865b0b82 0xaa052ca070aa5)) (q (w 0x10cc13d402b8c02 0xac20185330a9a 0x1841ee80a506d6 0x1d3c36e86e504b6) (w 0x23c0c587490e2e 0xdec1e7402b83ca 0x63c057805d014a 0xaac54482430056))) (q (q (w 0x168c11680350222 0x22c40b180430cde 0xbd42b785710426 0x22240378333066e) (w 0x26443e9402b8b82 0x1334348405d90ea 0x140c59c805c80c3 0x154429480c080bb)) (q (w 0x12f401a822d00ba 0x2bc200802b0982 0xccc12985c10562 0xf3c3978335008e) (w 0x19bc2d1802b0996 0x170444482130b82 0x1762e08888808f 0x2024037c1dd11c1))))) (q (q (q (q (w 0x2002047c8c10cf2 0xf34260808f00de 0x1c0c2f280cd01e2 0x132c2d183cf0e5e) (w 0x22c432d80350222 0x14a434f82130b82 0x19bc01584bd0182 0x20ca037c2f50ca6)) (q (w 0x1ba047c82b11ea 0x1a7c047803516be 0xbd432980c10a52 0x168c1e688b101e2) (w 0x11c33785c10426 0xae01584bd0982 0x872023c22d1105 0x5bc41981ad02ae))) (q (q (w 0x14a410382550d3e 0xcc417a80c10ca6 0xac15a866f00ba 0x6ac404406f806a) (w 0xac02e8331066e 0x1be037809100de 0x14409b80f11161 0xcc41c482a30486)) (q (w 0xad410985c100ba 0x1bc18a802b035a 0x7a40a3406f806a 0x1a342228b9d09f6) (w 0x17419883270d1e 0x7ba023c0470056 0xcdc417868f173a 0x1bc023805d045a)))) (q (q (q (w 0xad406040478056 0x11c103803500bb 0xac02e40478056 0x8b40304035806a) (w 0xac01a81f1060a 0x2c4121402b808e 0x59201ac1910156 0x10d40c1404782ce)) (q (w 0x258415682a50d9e 0x113c09e8a1303be 0x176109805f00c6 0x196c031c3cf0b41) (w 0xab420f406f8e4e 0x1bc17980f702e6 0x2fac0ef86cd051e 0x18a047c1d10426))) (q (q (w 0x1b34393808f17c2 0x84c5f581df03a2 0xbcc574806e80c7 0x845688053059a) (w 0x132402e80630482 0x84c2e08beb0056 0x16455140218cde 0x17628a814e80a7)) (q (w 0x25840788a1b0119 0xf843b240639152 0x180a037c0190022 0x29c3d2408d875a) (w 0x1ba047c80b102e 0x6640d4406f8036 0xafc1a34091870a 0x1a32048c0910352)))))) (q (q (q (q (q (w 0xdfa052cbb9099a 0x98a055c3670586 0xd7c32140af859a 0x30636987c28163) (w 0xb7c189889d0f79 0x1b0c3e9868d0bf6 0x1fe436181e6819b 0x34e06687bf0fa6)) (q (w 0x1e7c05581eb12a1 0x1efc069816b018a 0xa5c3e986c3019a 0x1613b80048157) (w 0x1e7a062c86d0f81 0xb52066c0a710da 0x6c2069c1d3058a 0x68c3eb867b046a))) (q (q (w 0x36605587c30916 0x42406c806d0f79 0x2ac3e180a70f3e 0xc2c4e440d98f82) (w 0x1f5c0cd868c81e3 0x2ac3e1848b0346 0x88c00287c881ef 0x2a743e685bb05f6)) (q (w 0x29c3cf86050c1a 0x1f0c24581a30fae 0x1607b85fb0156 0x1f143b380010a19) (w 0x1f0c06c80a70f3e 0xa0c1b140018156 0xccc46d87bf0382 0x29c3cf87c50ece)))) (q (q (q (w 0x1f0c06c800515fa 0x402000c0010156 0xac30889b70662 0x36435a80010f7a) (w 0x1f0c24581a30fae 0x7843e940018156 0x1f5c11f86b51602 0x1704000833706d2)) (q (w 0x1605587c30426 0x29c1bb815901f5 0x2ba437e82cb12c2 0x84c2e08a891152) (w 0x1f143b380050556 0x1605587c30f7a 0x1f043cf886d06ad 0x2ac3e180a7000a))) (q (q (w 0x236c1ab40058002 0x2ac3e180a70f3e 0x892000c0050002 0x2904346844509ee) (w 0x4002c6b505d6 0xa5c0f587d28157 0xb0c3cf80e705b2 0x3663e183ff0f7e)) (q (w 0x36207bc4870455 0x3663de87c302fe 0x1e7c46d82370f7d 0x47606c80a70f7a) (w 0xb540e78a9d0769 0xb0c08e87d3065a 0x29c3cf88db0f7e 0x36600087bd01b2))))) (q (q (q (q (w 0xc7424580070691 0x36411a82e50002 0x9440b6411d8fa6 0x4743df86671052) (w 0x43e98015016a 0x1a342b38a46823b 0x1f0c36183190cce 0x2d405587d70602)) (q (w 0x36408e85830b8e 0x1f02055c0010916 0x1f0a066c0ab019a 0x2ac3e080cd1502) (w 0x83c03587d6819b 0x1ae05587c10002 0x39c3e987f90969 0x13e43cf822b0992))) (q (q (w 0x11dc3de86c30152 0x1efc03587c301ae 0x2ac3e0805b019a 0x3cc24b40018002) (w 0x1ae04c8073022a 0x1f1c4c3823d0d21 0x43e782e303f2 0x9240fb828b085e)) (q (w 0x2b400087cf05c6 0x5dc0014099816a 0x1e7c03c87c90252 0x1f3c19b87c10616) (w 0x143eb82ab0002 0x2ae04c87bd064e 0x1e40c681290f91 0x1da066c0010f9e)))) (q (q (q (w 0x11fc26b80030456 0x1e7c0828177016a 0xc9c0558377019a 0xb8c0e780050556) (w 0x43e780990f7a 0x1dc096811a8157 0x2d423f84d70456 0xddc066879f020a)) (q (w 0xb8c0e780ab0662 0xaac00087cf000a 0x1f0c16f80990f7a 0x42a487ce800b) (w 0x16002807781ca 0x8c163811701d9 0x27c60089e7048a 0xf0c113402383ba))) (q (q (w 0x43e7822b085e 0xe7c49b4099816a 0x1834302858b0f9a 0x1f4c00087cf0bf6) (w 0x3b400f842e813f 0xc241b080570636 0xef43eb809f0d16 0xb1c3e08099000e)) (q (w 0xd8c16d865b058a 0x1f3c3e2876705aa 0x1efc1ab80b50002 0x73c0a283e48133) (w 0x1ef404d89330eb6 0x5400087cf03ba 0x1dc04c81eb0fa6 0x1600287bf0f86))))))))) (q (q (q (q (q (q (q (q (w 0xbf2011c0d30045 0x1f241dc89290f8e 0x1f3c00285b70b7e 0xaac01140778002) (w 0x26ac3e04023865a 0x24a40e7849d06c6 0x43e785771376 0x8c3de40998bb6)) (q (w 0x1dc17e87c70132 0x43e787c50ece 0x5a2011c7c3065a 0x13404e40778002) (w 0xec200bc01701e2 0x1b240c186f701de 0x14c58187370d9e 0x32c00b879f099e))) (q (q (w 0x1d6c108820d00a2 0x7d40fe823f048a 0x43e28767039e 0x8c3df80770cda) (w 0x1ef415580050b82 0x1efc20982e30f86 0x7e417140178046 0x16414780ae809b)) (q (w 0x2c0c39b8ac900be 0x1704155802b0426 0x634267804d0f7a 0x1433687c50ece) (w 0x1f0c01187bf00ee 0x12028c0170f82 0x1f0c01187bf08c2 0x1ef200bc0170f82)))) (q (q (q (w 0x1443cf801705c2 0xa5200bc0230f7e 0xb043e740238002 0x16141cf84d50002) (w 0x2243e485690b72 0x5c3e98023000a 0x15d400087cf0f86 0x1cc5a9809c8047)) (q (w 0x14627183170272 0x1443de8ae70189 0x1efc3e780230cda 0x404487c90066) (w 0x1f4c00287c30ece 0x1c941e84051802e 0x2c0c02985ff004e 0x78444d82ab035e))) (q (q (w 0x133c04485690b72 0x2ffc3e0405f831a 0x1a142958ae300ef 0x1efc3e287210686) (w 0x1e7c02f87bd0066 0x1401187d700a2 0x17fc3b380010f86 0x26600b87d30bfa)) (q (w 0x264013834111cd 0x1404480010bfe 0x63426780170fa6 0x9e3e180510f3e) (w 0x1efc1bb833700ed 0x17c3de818d0066 0x8c3eb80510f3e 0x1f0c00280170fa6))))) (q (q (q (q (w 0x47a019c7670002 0x67409186cd1776 0x9ac15382af13ca 0x161c0a481d90066) (w 0x133c0c6805f004e 0x1d9c04480510f3e 0x15a42dc80010f8a 0x1f5c00b87d3000a)) (q (w 0x41fe87c30046 0x5e2ef8558800b 0x1a3434786050f8d 0x1b0c00087cf0047) (w 0x161058001800a 0x1374013c0b500d5 0x1619680048067 0x44c01385e907f1))) (q (q (w 0x1cc2ef8291016a 0x2ee4000402789ba 0x17e06e8a9880a3 0x1fa2035c1e90001) (w 0x12039c7dd014e 0x1ac347407792a2 0xc54048406b834e 0x42c03b82d48113)) (q (w 0x80c0f08a8f13fa 0x18242fd83d314ba 0x641cc839d144a 0x1de30680110036) (w 0x161a048cb990001 0x1fb204cc56b0bfa 0x21d204dc5b90b82 0x18204ec82f0602)))) (q (q (q (w 0x89c1178417087e 0x204418e881a80c3 0x171c2e085cb046a 0xc08682f6813f) (w 0x216423f84d5068a 0xf2a001c0d1013a 0x89c0b681c301ee 0xd9c2db80030076)) (q (w 0x170402d85c70b96 0x54335803e8007 0xcdc2e385b700c2 0x464058403f8b82) (w 0xefc14f829317ce 0xec113860902da 0x5405a823500d6 0x44c14f813a8077))) (q (q (w 0x16dc11a803f0076 0xc04f80b50b96 0xee06885c1002a 0x216423f893f0689) (w 0x1a419b803b013a 0x172c1b38003013e 0xe06885c70b82 0x201dc4810695)) (q (w 0x201fc00704ce 0x1b0c05240618a2a 0x171c001882f0002 0x227a04ec29700d3) (w 0x18240048761016a 0x543058055143a 0xc343fa40098522 0x16dc04e88250012)))))) (q (q (q (q (q (w 0x1a42e085cb0006 0x262388abe8007 0x133202ac13108c9 0x1a643a88bf00ba) (w 0x34402e84cd0895 0x4034848b0602 0x414e844c80d3 0x2ce421e807b0312)) (q (w 0x276167806b0c12 0x27401fc03f1001 0x109c215858c813b 0x91402c8054813f) (w 0x21a02acb1300f2 0x17ec3168681113a 0x15542818691162a 0x16622186950006))) (q (q (w 0x16402a81e1013d 0xce419d8337102e 0x1e2c0c684cf1606 0xc04e80b910ea) (w 0x93c155803f0d2a 0x2ffc00288008007 0x2a6c1bb8337102e 0x1fa42c180b9031a)) (q (w 0x812002c24f0006 0x236c28180490472 0x1a3400388010d22 0x93c00288750c12) (w 0x2002002c0030fd2 0xfe00187e9009a 0x5b4123829b0655 0xa6c013822e809b)))) (q (q (q (w 0x1340f989a90656 0x10ec1b7842309f6 0xbf432486410092 0x176c00381db00ae) (w 0xfc196806b0c12 0x1fa434a883d06ce 0x2013c2a30006 0x14a4348810305fe)) (q (w 0x133c2aa85530a06 0x9c05c806b031a 0x205a002c367000a 0xc3f4833717fe) (w 0x18242268188804f 0xc3f4807b074e 0xfe0008b47059e 0x9ac27380ad08cd))) (q (q (w 0xa8c005810301c6 0xfc43a83771142 0x236c0248b47031a 0xc3f48367004e) (w 0xe000800508ba 0xeec05c832d00ad 0x40018801000e 0x110a001c06b107a)) (q (w 0xe00180d10d6a 0x342002c02501a1 0xae420c400b8d6a 0x88452481b2804b) (w 0x73c3f987d90402 0x42c25984aa804f 0x20141ea87fb0d6a 0xc0e7802703f6))))) (q (q (q (q (w 0x3ac09980fa804f 0x197423c803105e2 0xf41cf849b0926 0x1940a68323004e) (w 0x7c198848d033e 0x1e8c13f84c100ba 0x25c42818003014e 0x199a00fc7f300be)) (q (w 0x9e33c86b30052 0xc944d486b50201 0x7e007801f0053 0x17dc12f80270145) (w 0x7c1ad88231352 0x1e8c13f800f12e2 0xa200fc003014e 0x7c0aa819f091a))) (q (q (w 0xc05387a3001e 0x158431e80c8803f 0x322014c5771372 0xf2c2c8863d0c76) (w 0x3429080a30052 0xc92006c577001e 0x15dc0068bab04be 0x182414e868d1442)) (q (w 0x9fc00f80d10602 0xc05387a300ba 0xc9409f838c801b 0x2e4068848d064e) (w 0x1f401c8a210436 0x1740068081006e 0x2f32006c003014e 0x3e21186b50216)))) (q (q (q (w 0x17e40a0857f0739 0x2f4007401f8652 0x2e406880a3017e 0x2882007c003014e) (w 0x28c03f800f00ba 0x98404b8b38801f 0x29c3d1800d12f2 0x52c0e240298006)) (q (w 0x3c01483290286 0xa614e8082801f 0xc94579825d0ebd 0x2e4068848d0063) (w 0xc05380950052 0x2e424680d0806f 0x24c09f8029064e 0xc0538037001e))) (q (q (w 0x12344f0400f801a 0x2d1451040298146 0x2bcc3af8261012e 0x14840a8800d064a) (w 0xc05387a3001e 0x34430f801e806f 0x181400180a70172 0x345a38a21115e)) (q (w 0x1e8c007852102a2 0xde00180a7006e 0x34401b835d0061 0x3400180a70172) (w 0x2ef412f8a208063 0x7c5104037864a 0xa8459c85150c12 0xde14e80370532))))))) (q (q (q (q (q (q (w 0x18cc051883f0369 0xca400f81750c62 0x7e2bb8521115e 0x7c1928af30859) (w 0x15dc346829d1552 0x54451081c51492 0xc401b829d0a42 0x29c3d1800d001e)) (q (w 0x342006c0010006 0x1034343400f841e 0xb4c070828301aa 0x13cc2f9800f0d2a) (w 0xb0c06e80470cbe 0xe4c23c8282803f 0xcb40e082828063 0x2d54018801f072a))) (q (q (w 0xbac0238217003f 0x1140078529000e 0x2c040f5881a8063 0x17422b4037800e) (w 0x7a01cc0070002 0xc44a1823b0666 0x37401c80470586 0x229200fc00d0006)) (q (w 0x3c00f867b000e 0x7e00685290006 0xd8c1418025060d 0x2a9a018c32d15fa) (w 0xdc40c7826f0512 0x1b34374841906f2 0xcb416a82c51076 0x127c00a80268073)))) (q (q (q (w 0x208c0e481b10606 0xfb40848029043e 0xcc4140806d1386 0x1b341bc837104de) (w 0x401c81d7004a 0x29c007867b018e 0x9619681c101fe 0x6041448a2b04e9)) (q (w 0xaac0ee8b2902c2 0x1b43ef83c113ce 0x13040128ab90a06 0x31c17286950002) (w 0x9619680a7001e 0x11403683ef0ed5 0x102c2e440278082 0x1b43f6809b1386))) (q (q (w 0x140c19885650452 0x61c4f3854f06e6 0x3fc0e08027004a 0x3c06384c1065a) (w 0x3400f8003014e 0x2f4c168881a804b 0x10a42a9850308ca 0x1cf404281870a9e)) (q (w 0x1dcc02e86cd0072 0xb541b182c5101a 0x130419680ff0382 0xc006801f0002) (w 0x9643b9401f804a 0xda013c043008a 0xcb40e080ff0062 0x2112013c003004e))))) (q (q (q (q (w 0x7ac0138ab90466 0x340078025003e 0x1ac006c0030982 0x7e2918000801f) (w 0xa012c0031055 0xaf400b40278602 0xa62618410802f 0x22a018c3a107c5)) (q (w 0x19d403140378ce6 0xf606180d08073 0x34201fc6b901a1 0xd4c068404186a2) (w 0x1161aa80d08087 0x342023c35d01a1 0x1aac068404d8d5a 0x15e0a0800080ab))) (q (q (w 0x202cc1430001 0x67c000405d8a4a 0x18e0d2800080bf 0x2032c1970001) (w 0x54c000406d832a 0x60a6800080f3 0x3203cc1c700f1 0x261a03ec06b0432)) (q (w 0x1e449b407f8a22 0x1f4288807f00b2 0x42c361809080b3 0x1b0c22240799442) (w 0x1c7c0f582d080fb 0x1f400d80190022 0x244446407f80d6 0x1b0c1a4807f099a)))) (q (q (q (w 0x1e636180790176 0x1b0c03c84450325 0x7844b68a5c80f3 0x1a342fd858d039e) (w 0x22340c983a50b8a 0xd2403c844300fa 0x1e63618bb30d86 0x1e403ec6c300a1)) (q (w 0x8e361802280f3 0x1fe288841b126d 0xe1a011c02300f1 0x28c1fb80650c6a) (w 0x1dc004849100ea 0xf4c3548a5d0b8e 0x3d402786c30152 0x5f40b883868013))) (q (q (w 0xcc051810f0976 0x2411880710576 0x2d409580fd01ea 0xe641cb84150eaa) (w 0x13c1cd8421036e 0x2601186c31602 0x245d984450021 0x111400d40098d86)) (q (w 0x62011c6c31766 0x243618bb3088a 0x1912004c07d0046 0x8c2011c60d08d6) (w 0x6dc016804b015a 0x440dd80190036 0x1a3c34684f70c0a 0x10415b80a30046)))))) (q (q (q (q (q (w 0x13402a80450086 0x1bc50e4011800a 0x11402180a28033 0x12405380028037) (w 0x8e00f86908007 0x261a016c01f0269 0x1060138033803e 0x1a4411e84810205)) (q (w 0x104013801f06ce 0x8c02c81028083 0x9e020802706ce 0x10600f800b0d1d) (w 0x1792021c0050099 0x1c9c3978ae90e06 0x196c2b88af8808b 0xbc02283cf0b42))) (q (q (w 0xbe2e082130496 0x20ba022c60502f5 0x1eda024c0691502 0x21143c980210112) (w 0x1a441786c30012 0x12c5ee87ec8097 0x20bc05b80491036 0x144266404980d2)) (q (w 0x12440280070d1a 0x1a3c2b9868c8093 0x104006404b94da 0xf4021404d80d6) (w 0x13c00281d48087 0xf544928193007a 0x140c03085fb0c0a 0x2c34784450d1a)))) (q (q (q (w 0x1ac02085c7004a 0x1240f0804b0556 0x18140308a5c8083 0x2c346868f088a) (w 0xeac56f40418082 0x17c03680a28097 0x166060898e80a3 0x17e271812d0765)) (q (w 0x13602088db0099 0x19600581eb03cd 0x1540be80470145 0xf40028043002e) (w 0x1ddc168882500ca 0x104035800b03d6 0x94024804d0fea 0x20942e2807e800b))) (q (q (w 0x211c302893700be 0x1240f5800b0d16 0x134002801f0fea 0x62002c04111b6) (w 0x111434680610c0a 0x1400bc00b0d1e 0x665898924800b 0x1060f5803f03cd)) (q (w 0x1a3c34680610215 0x124020803f0087 0x18c00d4041800a 0xc4c15d838b0706) (w 0x1114347806114ba 0x227401f868d0c0a 0x12401f868d0bf6 0x4200dc041000a))))) (q (q (q (q (w 0x6c01e8005007e 0x2494003854a800b 0x4602481eb0092 0x11400380c10d1d) (w 0x440048005004e 0x1fd436180428023 0x12a00dc005004e 0x6a01ec5070bfe)) (q (w 0x83403340118022 0x1a1420e84090a9a 0x73430b80308037 0x1a4200dc01b07d2) (w 0x137406083f30c5e 0x13c14881130256 0x10942b3839f104a 0x13d449285870b1a))) (q (q (w 0x12446d87dd0b8e 0x612018c02d004a 0x28c401783cf14b2 0x2092017c4c11472) (w 0x140c06083d50522 0xc42fd802f0d22 0xb401284c1007a 0x13d41bf85c70132)) (q (w 0x1ddc46d886d0fba 0x124008882101d2 0xb600280270cd6 0xb4083801116be) (w 0x19840bc8bf4805b 0x15c19380db019e 0xb8c06081ff090e 0xb9449285fb0d22)))) (q (q (q (w 0xbe5898049000a 0xb8c124862d05cd 0x30416f86910d1e 0x141406f40318522) (w 0xe9401e808d11d6 0xc441285c507aa 0xbc0248777099e 0x263c00c402f9626)) (q (w 0x2d446640198092 0x20941cf85c50032 0x7c019847f061e 0xbe024802f004a) (w 0xbe01782e50429 0xc60e78bf909e9 0x1a442818bd50035 0x28e45ff87dd00a6))) (q (q (w 0x17ec2ff85fd011a 0x1242b485b9124a 0x208426780050cd6 0x6e00880310eee) (w 0x159c00e80590b0d 0x211c0608690803b 0x7402d8ab30522 0x1f742e38029104a)) (q (w 0x1ddc024801b17fe 0xb4017837f0062 0x6e0088005004e 0x6400e803b0eb1) (w 0x7c5ff87dd0b8e 0xdfc018801b004a 0x9c0248011005e 0x122002c02d000a)))))))) (q (q (q (q (q (w 0x143618b1303ce 0x1ac00280090022 0x1400a8548800b 0x660fc80048023) (w 0x1200dc6090009 0x2c04002401d8aee 0x9e1138004803f 0x12014c0a10009)) (q (w 0x4c002402d836a 0xbe0f180048027 0x1200ac0150009 0x2ce4002403180f6) (w 0xee14b80048067 0x1201ec0f90009 0x9e4002403f978e 0x44c14f802e800b))) (q (q (w 0xbe05a8015009e 0x1fd4003c007003d 0x360088009001a 0xb200fc0150051) (w 0x4c019843f005e 0x4400a80270036 0x1fd2006c00d003e 0x641714013824e)) (q (w 0x36006806a802b 0x1fd200cc0730f41 0x24007c007001e 0x305c01940098022) (w 0x13040028475004e 0x340048a81004a 0x8a002c06b0022 0x1c00940098036)))) (q (q (q (w 0x1e01d8009004a 0x304019400d802a 0x20a401e40118076 0x4400e86811356) (w 0x3a4010808f000e 0x9400680190eee 0xec00480031042 0xe01d8017000a)) (q (w 0xec01240078222 0xec007400d8012 0xec41240098012 0x462e08004801f) (w 0x12009c03b0fb9 0xec3bb40178426 0x7e26e80028033 0x32010c6170009))) (q (q (w 0x2ae400640238982 0x9601d80e2801b 0xd2013c0070165 0xac0024007800e) (w 0x1601c80048053 0xa015c03b17e9 0x21b4001402d80a2 0x5600a80088007)) (q (w 0x28cc002801f001d 0x9c2aa85290d3a 0x5c01b8021000e 0x4c1bf80110052) (w 0x178c00180150032 0x184005805d004a 0x1a44281868d001a 0x1ac011801b0012))))) (q (w 0x40498082800b 0xc9c5d5802d0056 0xfc018818900ae 0x174012801d0006) (w 0x1a44030868d0016 0x2801b0012 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h89 h93 h94 h107 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u121 (R u93 Z3138 93) 121) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z912 u86 86),(R u37 Z1874 37),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z291,Z4153,Z291,Z291⟩,Z1129,(R u121 Z2096 121),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z522,(R Z1390 u89 89),(R Z2325 u125 125),Z3427⟩,⟨Z758,(R Z1653 u94 94),Z2537,Z3915⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4065,(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,(R u101 Z1899 101),(R u120 Z2837 120)⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),(R (R Z2166 u74 74) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨Z579,(R Z1446 u124 124),Z2373,Z3632⟩,⟨Z796,Z1723,(R Z2618 u179 179),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2907 120)⟩,⟨(R u71 Z365 71),(R Z1229 u86 86),(R u60 Z2235 60),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u93 Z631 93),(R Z1577 u29 29),(R u107 Z2427 107),Z3704⟩,⟨(R Z833 u145 145),Z1757,(R u60 Z2656 60),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z163,Z4115,Z163,Z163⟩,(R u93 Z1067 93),Z2026,(R u121 Z2936 121)⟩,⟨Z450,(R (R (R Z1338 u74 74) u89 89) u122 122),Z2262,Z3353⟩,⟨(R u7 Z720 7),Z1597,Z2485,Z3868⟩,⟨(R u22 Z877 22),Z1837,(R Z2697 u124 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u37 Z1880 37),(R u126 (R u120 Z2790 120) 126)⟩,⟨(R u7 Z314 7),(R u7 Z1143 7),(R u121 Z2109 121),(R u126 Z3198 126)⟩,⟨(R u107 Z529 107),Z1422,(R (R Z2353 u14 14) u62 62),Z3472⟩,⟨Z775,Z1657,(R (R Z2565 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4069,(R u1 Z40 1),(R u1 Z40 1)⟩,Z952,(R u37 Z1907 37),Z2850⟩,⟨(R u7 Z338 7),Z1187,(R u107 Z2197 107),Z3245⟩,⟨Z589,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2382,Z3645⟩,⟨Z801,Z1728,Z2639,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,(R u101 Z1941 101),(R u120 Z2911 120)⟩,⟨Z386,(R u57 Z1250 57),(R u60 Z2239 60),Z3317⟩,⟨Z682,(R u93 Z1582 93),Z2439,Z3754⟩,⟨(R u65 Z849 65),Z1761,Z2663,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z182,Z4121,Z182,Z182⟩,(R u22 Z1081 22),(R u120 Z2051 120),Z2999⟩,⟨Z460,Z1355,Z2276,Z3375⟩,⟨(R Z728 u143 143),Z1608,(R u57 Z2490 57),(R Z3898 u14 14)⟩,⟨(R u22 Z881 22),(R Z1844 u164 164),(R u37 Z2712 37),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨(R u71 Z319 71),(R u71 Z1158 71),Z2135,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨Z546,Z1428,(R u126 Z2361 126),Z3505⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u37 Z1911 37),(R u120 Z2890 120)⟩,⟨(R u7 Z342 7),Z1199,(R u107 Z2217 107),(R Z3261 u125 125)⟩,⟨(R Z594 u74 74),Z1553,(R Z2404 u43 43),Z3661⟩,⟨Z808,Z1735,Z2644,Z3950⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1018,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨(R u1 Z396 1),Z1296,(R u60 Z2243 60),Z3322⟩,⟨(R Z702 u94 94),Z1586,(R (R Z2459 u64 64) u176 176),Z3820⟩,⟨(R u22 Z865 22),(R Z1791 u43 43),Z2677,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,(R u22 Z1093 22),(R u120 Z2056 120),(R u57 Z3010 57)⟩,⟨Z493,(R (R Z1364 u28 28) u155 155),(R u37 Z2287 37),Z3386⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2503 57),Z3904⟩,⟨Z892,Z1854,(R u101 Z2729 101),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨(R u71 Z327 71),(R u71 Z1169 71),(R (R Z2142 u58 58) u170 170),Z3226⟩,⟨(R (R Z569 u28 28) u140 140),Z1437,Z2368,Z3560⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2594,Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R u101 Z1932 101),(R u120 Z2899 120)⟩,⟨(R u71 Z361 71),Z1225,(R u107 Z2221 107),(R u126 Z3294 126)⟩,⟨(R Z598 u74 74),Z1562,(R u107 Z2414 107),Z3670⟩,⟨(R u1 Z823 1),Z1752,(R u60 Z2649 60),Z3955⟩⟩,⟨⟨⟨Z158,Z4108,Z158,Z158⟩,(R u22 Z1030 22),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨(R u65 Z424 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u107 Z2254 107),Z3327⟩,⟨(R u7 Z710 7),(R u93 Z1591 93),Z2465,Z3825⟩,⟨(R u22 Z871 22),Z1819,(R u120 Z2685 120),Z3981⟩⟩,⟨⟨⟨Z247,Z4139,Z247,Z247⟩,(R (R u22 Z1099 22) u150 150),(R u57 Z2074 57),(R u121 (R u107 Z3037 107) 121)⟩,⟨Z505,Z1373,(R u101 Z2307 101),Z3413⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3910⟩,⟨Z905,Z1868,(R Z2748 u125 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z913 u86 86),(R u37 Z1875 37),(R u120 Z2780 120)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4157,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u57 Z3116 57)⟩,⟨(R u107 Z523 107),(R Z1391 u89 89),Z2329,Z3430⟩,⟨Z764,(R Z1654 u94 94),Z2541,Z3916⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1182,(R (R Z2167 u74 74) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨Z580,(R u93 Z1487 93),(R u126 Z2374 126),Z3633⟩,⟨Z797,Z1724,(R Z2619 u179 179),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨(R u71 Z367 71),(R u57 Z1239 57),Z2236,(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u93 Z635 93),(R Z1579 u29 29),Z2432,Z3743⟩,⟨(R u65 Z840 65),Z1758,Z2657,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z164,Z4118,Z164,Z164⟩,(R (R Z1072 u69 69) u86 86),Z2029,(R u121 Z2937 121)⟩,⟨Z454,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),Z2264,Z3359⟩,⟨(R u7 Z722 7),Z1598,Z2486,Z3895⟩,⟨Z878,(R Z1839 u164 164),Z2700,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R u37 Z1882 37),(R u120 Z2791 120)⟩,⟨(R u7 Z315 7),(R u7 Z1146 7),Z2117,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨(R u107 Z535 107),Z1423,(R (R Z2354 u14 14) u62 62),Z3500⟩,⟨Z776,(R Z1658 u94 94),(R (R Z2566 u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,Z954,(R u37 Z1908 37),Z2858⟩,⟨(R u7 Z339 7),(R u22 Z1193 22),(R u107 Z2198 107),(R Z3258 u125 125)⟩,⟨Z591,(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2385,Z3647⟩,⟨Z802,Z1729,Z2641,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1958,(R u57 Z2919 57)⟩,⟨Z387,(R u57 Z1251 57),(R u60 Z2240 60),Z3318⟩,⟨Z687,(R u93 Z1583 93),Z2444,Z3756⟩,⟨(R u65 Z856 65),Z1763,(R u60 Z2667 60),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z183,Z4122,Z183,Z183⟩,(R u22 Z1087 22),(R u120 Z2053 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z461 u14 14),Z1358,(R u37 Z2278 37),Z3382⟩,⟨(R u71 Z733 71),Z1609,(R u57 Z2493 57),Z3899⟩,⟨(R u22 Z882 22),Z1846,(R u37 Z2714 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u101 Z1889 101),Z2817⟩,⟨(R u71 Z320 71),(R u71 Z1161 71),(R (R Z2138 u58 58) u170 170),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨Z547,Z1431,Z2362,Z3506⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 Z1913 37),(R u120 Z2894 120)⟩,⟨(R u7 Z343 7),Z1213,(R u107 Z2218 107),(R Z3263 u125 125)⟩,⟨(R Z595 u74 74),Z1558,(R Z2408 u43 43),Z3663⟩,⟨Z809,Z1749,Z2645,Z3951⟩⟩,⟨⟨⟨Z155,Z4104,Z155,Z155⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨(R u1 Z401 1),Z1305,(R u107 Z2250 107),Z3323⟩,⟨(R (R Z703 u74 74) u94 94),Z1588,(R (R Z2460 u64 64) u176 176),Z3821⟩,⟨Z866,(R u107 Z1799 107),(R u120 Z2679 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z187,Z4133,Z187,Z187⟩,(R u22 Z1094 22),Z2059,(R u57 Z3012 57)⟩,⟨Z494,(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),Z3388⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3905⟩,⟨Z894,Z1865,(R u101 Z2736 101),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨(R u71 Z328 71),(R u71 Z1171 71),(R (R Z2143 u58 58) u170 170),Z3227⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1442 u124 124),(R u126 Z2369 126),Z3602⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),Z2613,Z3937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 Z1933 101),(R u120 Z2902 120)⟩,⟨(R u71 Z362 71),(R u120 Z1226 120),(R u107 Z2222 107),(R u120 Z3298 120)⟩,⟨Z599,Z1563,(R u107 Z2415 107),Z3689⟩,⟨(R u1 Z825 1),Z1753,Z2650,Z3959⟩⟩,⟨⟨⟨Z159,Z4109,Z159,Z159⟩,(R (R Z1049 u5 5) u29 29),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨(R (R Z436 u74 74) u89 89),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u107 Z2256 107),Z3328⟩,⟨(R u7 Z713 7),(R u93 Z1592 93),Z2480,Z3854⟩,⟨Z873,Z1822,(R u120 Z2686 120),Z3982⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4147,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R u22 Z1100 22) u150 150),(R u57 Z2083 57),(R u121 Z3038 121)⟩,⟨(R Z515 u43 43),Z1384,(R u101 Z2311 101),Z3417⟩,⟨(R u71 Z749 71),Z1637,(R u121 Z2525 121),Z3912⟩,⟨Z906,Z1869,Z2753,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z915 u86 86),(R u37 Z1876 37),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u7 Z304 7),Z4161,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z3117 57)⟩,⟨Z525,(R Z1393 u89 89),Z2330,Z3449⟩,⟨Z765,(R Z1655 u94 94),(R (R Z2562 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120)⟩,⟨Z334,(R u22 Z1183 22),(R (R Z2168 u74 74) u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨Z581,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u126 Z2375 126),Z3635⟩,⟨Z798,Z1726,(R Z2620 u179 179),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨(R u71 Z368 71),(R u57 Z1244 57),(R u60 Z2237 60),(R u126 Z3306 126)⟩,⟨(R u93 Z644 93),(R u93 Z1580 93),Z2435,Z3746⟩,⟨(R u65 Z843 65),Z1759,(R u60 Z2661 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z178,Z4119,Z178,Z178⟩,(R u22 Z1077 22),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨Z455,Z1341,Z2267,Z3372⟩,⟨(R u7 Z723 7),Z1604,Z2487,Z3896⟩,⟨Z879,(R Z1842 u164 164),(R u37 Z2703 37),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 Z1883 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨(R u7 Z316 7),(R u7 Z1148 7),Z2124,(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩,⟨(R u107 Z538 107),Z1425,Z2356,Z3501⟩,⟨Z777,Z1659,(R (R Z2567 u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,Z958,(R u37 Z1909 37),(R u120 Z2887 120)⟩,⟨(R u7 Z340 7),(R u22 Z1194 22),(R u107 Z2209 107),(R Z3259 u125 125)⟩,⟨Z592,(R u22 Z1511 22),Z2386,Z3649⟩,⟨Z803,Z1732,Z2642,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4101,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨(R u1 Z389 1),(R Z1256 u29 29),Z2241,Z3319⟩,⟨(R (R Z699 u74 74) u94 94),Z1584,(R (R Z2456 u64 64) u176 176),Z3757⟩,⟨(R Z859 u89 89),Z1765,(R u120 Z2674 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R u22 Z1089 22),(R u120 Z2054 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z462 u14 14),(R (R Z1362 u28 28) u155 155),(R u37 Z2281 37),Z3384⟩,⟨(R u71 Z736 71),Z1614,(R u57 Z2497 57),Z3900⟩,⟨(R u22 Z883 22),Z1851,(R u37 Z2716 37),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u101 Z1890 101),Z2821⟩,⟨(R u71 Z321 71),(R u71 Z1163 71),(R (R Z2140 u58 58) u170 170),Z3211⟩,⟨Z551,Z1432,(R u126 Z2365 126),Z3519⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3928⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 Z1914 37),(R u120 Z2895 120)⟩,⟨(R u7 Z344 7),(R u120 Z1215 120),(R u107 Z2219 107),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R Z596 u74 74),Z1559,(R u107 Z2409 107),Z3665⟩,⟨Z811,Z1750,Z2646,Z3953⟩⟩,⟨⟨⟨Z156,Z4105,Z156,Z156⟩,Z1021,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨(R u1 Z402 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u107 Z2251 107),Z3324⟩,⟨(R (R Z704 u74 74) u94 94),Z1589,(R (R Z2461 u64 64) u176 176),Z3823⟩,⟨Z868,Z1814,(R u120 Z2680 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z188,Z4134,Z188,Z188⟩,(R (R u22 Z1097 22) u150 150),Z2064,(R u57 Z3014 57)⟩,⟨Z496,(R (R Z1366 u28 28) u155 155),(R Z2299 u173 173),Z3390⟩,⟨(R u71 Z745 71),(R (R Z1630 u64 64) u160 160),(R u121 Z2516 121),Z3906⟩,⟨Z899,Z1866,(R u101 Z2742 101),Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z942,(R u101 Z1896 101),(R u120 Z2833 120)⟩,⟨(R u71 Z330 71),(R u71 Z1172 71),Z2148,Z3231⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1444 u124 124),(R u126 Z2371 126),Z3610⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R Z2615 u179 179),Z3938⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4085,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2903 120)⟩,⟨(R u71 Z363 71),(R u120 Z1227 120),Z2223,(R u120 Z3299 120)⟩,⟨(R (R (R Z624 u5 5) u14 14) u29 29),Z1571,Z2418,Z3690⟩,⟨(R u1 Z827 1),Z1754,Z2651,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z160,Z4113,Z160,Z160⟩,(R u93 Z1060 93),Z2011,(R u57 Z2928 57)⟩,⟨Z443,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u107 Z2258 107),Z3351⟩,⟨(R u7 Z714 7),(R u93 Z1594 93),Z2482,Z3866⟩,⟨(R u22 Z875 22),Z1825,Z2689,Z3984⟩⟩,⟨⟨⟨Z284,Z4148,Z284,Z284⟩,(R (R u22 Z1101 22) u150 150),(R Z2086 u43 43),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R Z517 u43 43),(R Z1388 u89 89),(R u101 Z2313 101),Z3424⟩,⟨(R u71 Z751 71),Z1639,(R u121 Z2529 121),Z3913⟩,⟨Z910,Z1870,(R u22 Z2760 22),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4029,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z916 u86 86),(R u37 Z1879 37),(R u126 Z2784 126)⟩,⟨(R u7 Z306 7),(R u7 Z1139 7),(R u121 (R u107 Z2106 107) 121),(R (R Z3129 u29 29) u62 62)⟩,⟨(R u107 Z526 107),Z1421,Z2340,Z3469⟩,⟨Z768,(R Z1656 u94 94),(R (R Z2563 u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,(R u37 Z1906 37),Z2843⟩,⟨(R u7 Z335 7),(R u22 Z1184 22),(R (R Z2169 u74 74) u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨Z582,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2377,Z3644⟩,⟨Z800,Z1727,Z2623,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u101 Z1940 101),(R u120 Z2910 120)⟩,⟨(R u71 Z370 71),(R u57 Z1245 57),Z2238,(R u120 Z3310 120)⟩,⟨(R Z647 u69 69),(R u93 Z1581 93),Z2437,Z3752⟩,⟨(R u65 Z847 65),Z1760,(R u60 Z2662 60),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z181,Z4120,Z181,Z181⟩,(R u22 Z1078 22),(R u120 Z2049 120),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z456,Z1353,(R Z2275 u124 124),Z3373⟩,⟨(R u7 Z725 7),Z1606,Z2488,(R Z3897 u14 14)⟩,⟨Z880,(R Z1843 u164 164),(R u37 Z2710 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u37 Z1885 37),(R u126 Z2796 126)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1149 7),Z2126,(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126)⟩,⟨Z540,Z1426,(R u126 Z2358 126),Z3503⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2586,Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨(R u7 Z341 7),(R u22 Z1196 22),(R u107 Z2211 107),(R Z3260 u125 125)⟩,⟨(R Z593 u74 74),(R (R (R Z1523 u14 14) u29 29) u62 62),Z2392,Z3651⟩,⟨Z804,Z1734,Z2643,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1011,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨(R u1 Z395 1),Z1288,(R u60 Z2242 60),Z3321⟩,⟨(R (R Z701 u74 74) u94 94),Z1585,(R (R Z2458 u64 64) u176 176),Z3816⟩,⟨Z864,(R Z1787 u43 43),Z2676,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,(R u22 Z1091 22),Z2055,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z465 u14 14),(R (R Z1363 u28 28) u155 155),(R u37 Z2284 37),Z3385⟩,⟨(R u71 Z739 71),Z1620,(R u57 Z2499 57),Z3903⟩,⟨Z884,Z1853,(R Z2722 u181 181),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u101 Z1891 101),Z2824⟩,⟨(R u71 Z322 71),(R u71 Z1167 71),(R (R Z2141 u58 58) u170 170),Z3225⟩,⟨Z557,Z1434,(R u126 Z2367 126),Z3524⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u37 Z1915 37),(R u120 Z2896 120)⟩,⟨(R Z360 u136 136),(R u120 Z1217 120),(R u107 Z2220 107),(R u126 Z3293 126)⟩,⟨Z597,Z1560,Z2411,Z3666⟩,⟨(R u1 Z814 1),Z1751,Z2647,Z3954⟩⟩,⟨⟨⟨Z157,Z4107,Z157,Z157⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨(R Z410 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u107 Z2253 107),Z3325⟩,⟨Z705,(R u93 Z1590 93),Z2464,Z3824⟩,⟨(R u22 Z869 22),Z1818,Z2683,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z190,Z4135,Z190,Z190⟩,(R (R u22 Z1098 22) u150 150),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨Z499,Z1372,(R u101 Z2304 101),Z3412⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3909⟩,⟨Z904,Z1867,(R u101 Z2745 101),Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z943,(R u101 Z1898 101),(R u120 Z2834 120)⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),(R Z2164 u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1445 u124 124),(R u126 Z2372 126),Z3613⟩,⟨Z795,Z1712,(R Z2616 u179 179),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2906 120)⟩,⟨(R u71 Z364 71),(R u120 Z1228 120),Z2234,Z3300⟩,⟨(R u93 Z628 93),Z1572,(R u107 Z2420 107),Z3696⟩,⟨(R u1 Z828 1),Z1755,(R u60 Z2655 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,(R u93 Z1064 93),Z2022,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z444,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2260,Z3352⟩,⟨(R u7 Z716 7),(R u93 Z1595 93),Z2484,Z3867⟩,⟨(R u22 Z876 22),Z1831,(R u120 Z2692 120),Z3985⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,(R (R u22 Z1102 22) u150 150),(R u121 (R u107 Z2093 107) 121),(R u121 Z3040 121)⟩,⟨(R Z519 u43 43),(R Z1389 u89 89),(R u101 Z2317 101),Z3425⟩,⟨Z754,Z1651,(R u121 Z2532 121),Z3914⟩,⟨(R Z911 u86 86),(R u37 Z1873 37),(R u22 Z2772 22),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
