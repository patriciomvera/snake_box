import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1695751) (lf 286725) (lf 286725)) (lf 819750800901554310) (lf 5973254153) (lf 16980484269)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 4362477615) (lf 1744981) (lf 17114833147)) (node (lf 6715326495144419672198) (lf 1531963) (lf 14967070875) (lf 3260687)) (node (lf 14966595743) (lf 96114251527134608856825886) (lf 123710025212065) (lf 3424597))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 129204361732267) (lf 1679437) (lf 140203773452463)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 417827) (lf 47834326425623) (lf 139105000063196)) (node (lf 6789122479188201341064) (lf 9224227824150620029082) (lf 123709890978005) (lf 3457315)) (node (lf 53330676293657) (lf 140200551833759) (lf 15504007331) (lf 3424613))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 97318390292621) (lf 8707854109071898083468) (lf 974931)) (node (node (lf 5704491029) (lf 16912449603) (lf 5704491029) (lf 5704491029)) (lf 1499191) (lf 5973401685) (lf 140204578824383)) (node (lf 120407194837147) (lf 8389140541) (lf 9298167940976811344076) (lf 3375413)) (node (lf 106113677861009) (lf 106115691389105) (lf 131407277777063) (lf 3391859))) (node (node (node (lf 95117487743109) (lf 11543371820) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 14027432081) (lf 8523800679)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 123709622493337) (lf 3252619)) (node (lf 103914654638229) (lf 1135012671898730652) (lf 140202699579551) (lf 3408193)) (node (lf 15235080355) (lf 1859779) (lf 15906726059) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 3825524745) (lf 1477229061658411016) (lf 1957999)) (node (node (lf 3288473609) (lf 105565599039546) (lf 3288473609) (lf 3288473609)) (lf 11215908654132681342992) (lf 12544200349672429731908) (lf 17114816747)) (node (lf 18143619768341) (lf 105016045559963) (lf 53332555817045) (lf 3162391)) (node (lf 12819095703) (lf 140200686117051) (lf 1013431976714764496) (lf 3359063))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 129205167055019) (lf 5167947789) (lf 16040927441)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 103367511432038939215052822) (lf 139104060407996)) (node (lf 7969822190145161576584) (lf 1548349) (lf 121510733455517) (lf 3408169)) (node (lf 88521357631641) (lf 9371806279240076607646) (lf 195720318304324) (lf 3359079))) (node (node (node (lf 1677860873) (lf 13892812828) (lf 1677860873) (lf 1677860873)) (lf 130304812884139) (lf 778319) (lf 1007667)) (node (node (lf 117108257235091) (lf 14227767375) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407855654) (lf 5973401625) (lf 140204511707326)) (node (lf 981871590655615122) (lf 8389107741) (lf 1826911) (lf 3506485)) (node (lf 7084274890716363292816) (lf 106115288670369) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 5839167571) (lf 7986798647)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 1794139) (lf 3416479)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 9371950412022486253726) (lf 3375433)) (node (lf 11544076450) (lf 565253) (lf 16846250155) (lf 10469212167)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (lf 162731479400456) (lf 1794253) (lf 16040943847)) (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 106114751766673) (lf 12544200349672429617172) (lf 16846119099)) (node (lf 84628054252200188107210760) (lf 138001394393243) (lf 51133398294557) (lf 3408153)) (node (lf 18144022470681) (lf 140200686117039) (lf 1013430876934635680) (lf 3539287))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 15906513101) (lf 15638077617)) (node (node (lf 1677893651) (lf 139650862661696) (lf 1677893651) (lf 1677893651)) (lf 12550824083) (lf 122609976631495) (lf 8523735135)) (node (lf 32437539397651) (lf 68723839311931) (lf 123709890928797) (lf 3522857)) (node (lf 123705863954585) (lf 4362592305) (lf 23891640388) (lf 3539303))) (node (node (node (lf 79174032212100) (lf 126454307012636) (lf 79174032212100) (lf 79174032212100)) (lf 8707709976289488486564) (lf 1827023) (lf 13651140118577370775602)) (node (node (lf 117108257235077) (lf 15033172047) (lf 117108257235077) (lf 117108257235077)) (lf 101717107957911) (lf 6510288921) (lf 8523849825)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 69825364451415) (lf 3473719)) (node (lf 2886000675) (lf 869299194036617376) (lf 1908967) (lf 3391869))) (node (node (node (lf 1187975) (lf 102266795671606) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 5839151123) (lf 1900728)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362543129) (lf 6107586587) (lf 3522821)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 53332690051105) (lf 3539273)) (node (lf 3691307043) (lf 116561924366530) (lf 7315742765) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 17046683655) (lf 1089541) (lf 1089541)) (lf 58826892337187) (lf 1794243) (lf 16040911023)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 864788446912544912) (lf 990909030104334484) (lf 14020088513050138345532)) (node (lf 119307817394327) (lf 102816351084699) (lf 68725987057741) (lf 3326235)) (node (lf 53328528777241) (lf 140200551866551) (lf 811043) (lf 3473761))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 13758931085) (lf 130857454665904)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337452052) (lf 999917878962077846) (lf 69827243663423)) (node (lf 10404368998033204142098) (lf 33539064438813) (lf 139103053717709) (lf 3457325)) (node (lf 123705863938201) (lf 96716463925156082222497824) (lf 13208400238163494748198) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 6510223377) (lf 1859795)) (node (node (lf 954846693886673028) (lf 16912449615) (lf 954846693886673028) (lf 954846693886673028)) (lf 855785096552530086) (lf 15101272279) (lf 3162371)) (node (lf 121506840682651) (lf 139101174472877) (lf 140202833862871) (lf 3473723)) (node (lf 11476967587) (lf 811075) (lf 8255299691) (lf 3539325))) (node (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 14698602707) (lf 2056315)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 12953526455) (lf 16846135515) (lf 3195149)) (node (lf 2080595991) (lf 34638576148511) (lf 6510321697) (lf 3342667)) (node (lf 6912663591) (lf 963883583311200390) (lf 16980484331) (lf 12885426183))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 1477229061658427460) (lf 15906480301)) (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477613) (lf 48933972369477) (lf 16980599019)) (node (lf 7895918115861830975622) (lf 94905178124558541550665770) (lf 14698569883) (lf 3293455)) (node (lf 10671579287) (lf 106115691405495) (lf 123710025179297) (lf 3473749))) (node (node (node (lf 10000375941) (lf 102264782405656) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 5570256915) (lf 12885549120) (lf 5570256915) (lf 5570256915)) (lf 417811) (lf 103367511432038939215151174) (lf 139105000063164)) (node (lf 7969714099905612644488) (lf 9224227824150619963546) (lf 139103322218715) (lf 3522851)) (node (lf 53330676293649) (lf 7084410014100092207262) (lf 15772442787) (lf 3457381))) (node (node (node (lf 1677795333) (lf 10469531676) (lf 1677795333) (lf 1677795333)) (lf 130304007577771) (lf 1695823) (lf 974899)) (node (node (lf 5704425477) (lf 16913031292) (lf 5704425477) (lf 5704425477)) (lf 34638307581975) (lf 48934106603545) (lf 140204578693311)) (node (lf 102814874558611) (lf 35738221912093) (lf 8265136760400524181660) (lf 3391797)) (node (lf 123705863905425) (lf 106115691389089) (lf 128108608413863) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 13892943916) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 15101206673) (lf 8523800663)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 14564368537) (lf 3293443)) (node (lf 121506840682645) (lf 1135011022429847708) (lf 8265145767599913156766) (lf 3440961)) (node (lf 12013887651) (lf 1613893) (lf 16040943843) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 162731479400486) (lf 12175328519692063703106) (lf 69826438324327)) (node (node (lf 3288604689) (lf 12482797626) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 12544200349672429731860) (lf 17114816731)) (node (lf 84626873552489231146975240) (lf 138001528627387) (lf 68725987057755) (lf 3227927)) (node (lf 14966579351) (lf 106115691372719) (lf 1013431976714764448) (lf 3408215))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 7315628109) (lf 16040927409)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 119311441748119) (lf 2089087)) (node (lf 7969822190145161560200) (lf 4362575931) (lf 139103053766813) (lf 3424553)) (node (lf 106113677910173) (lf 1581121) (lf 23891640418) (lf 3408231))) (node (node (node (lf 139273) (lf 116558702215196) (lf 139273) (lf 139273)) (lf 130304812916909) (lf 909391) (lf 811091)) (node (node (lf 117108525670547) (lf 14228774996) (lf 117108525670547) (lf 117108525670547)) (lf 93696104730989123407855638) (lf 6510288981) (lf 140204511576254)) (node (lf 981886983952621714) (lf 106115557187757) (lf 53332690034775) (lf 3522869)) (node (lf 8264866511433774596240) (lf 869299194305118384) (lf 1044962122311188646) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 6107603027) (lf 7986667575)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 4362543159) (lf 6376104027) (lf 3449251)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 1843297) (lf 3408201)) (node (lf 11074289796) (lf 5704884293) (lf 9224444023324234498218) (lf 10470088732)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 1925325) (lf 17114718443)) (node (node (lf 11879456905) (lf 116560715481146) (lf 11879456905) (lf 11879456905)) (lf 12953460909) (lf 990910679573217476) (lf 2072701)) (node (lf 84628054252200188107194376) (lf 105015911211163) (lf 53332555767885) (lf 3473689)) (node (lf 53328528793625) (lf 140200686117023) (lf 1859683) (lf 3440987))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 14027432077) (lf 130857723298000)) (node (node (lf 1946329107) (lf 1695811) (lf 1946329107) (lf 1946329107)) (lf 837769598262853778) (lf 999917878962176198) (lf 8523735103)) (node (lf 50029725442067) (lf 4094124077) (lf 139103322218701) (lf 3195179)) (node (lf 123708011454623) (lf 4362592289) (lf 1892455) (lf 3457387))) (node (node (node (lf 83572078723204) (lf 138548935098396) (lf 83572078723204) (lf 83572078723204)) (lf 8707655931444491223180) (lf 1958095) (lf 2056419)) (node (node (lf 117108525670533) (lf 15034081376) (lf 117108525670533) (lf 117108525670533)) (lf 105015777091751) (lf 123709622509781) (lf 8523849793)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 52232909938719) (lf 3506487)) (node (lf 3422871587) (lf 869298094524989600) (lf 1925227) (lf 3416479))) (node (node (node (lf 1302673) (lf 105565330604086) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 14430150867) (lf 1769656)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 466969) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 6510338129) (lf 3162443)) (node (lf 6912532515) (lf 112163408068740) (lf 8389501005) (lf 12214919222)))) (node (node (node (node (lf 4630683653) (lf 17046757502) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 1925315) (lf 17114718383)) (node (node (lf 14027202705) (lf 138550948364346) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 990910679573102740) (lf 139105067180221)) (node (lf 101715631349909) (lf 138001260044443) (lf 68725987057693) (lf 3490077)) (node (lf 53330676293661) (lf 140200551866543) (lf 7181492323) (lf 3514795))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (lf 11068532865974057410602) (lf 15906611405) (lf 129757943038128)) (node (node (lf 1677893637) (lf 15033983072) (lf 1677893637) (lf 1677893637)) (lf 169328549183508) (lf 999917328870719638) (lf 69826438225983)) (node (lf 10404369013426501148690) (lf 68723570860077) (lf 121510330736797) (lf 3522861)) (node (lf 106113677893777) (lf 106115691421881) (lf 13208400242012120989734) (lf 3309935))) (node (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719403) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 954848892909928580) (lf 16913129596) (lf 954848892909928580) (lf 954848892909928580)) (lf 855785096552530070) (lf 123709622509721) (lf 3187075)) (node (lf 86322065875085) (lf 139101174472861) (lf 140202833862815) (lf 3522875)) (node (lf 12013838499) (lf 1614019) (lf 109412288176133265261609002) (lf 3359103))) (node (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 14430134419) (lf 8523849851)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 12416639129) (lf 14832853147) (lf 3162383)) (node (lf 10805829787) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3178833)) (node (lf 88859811120685952352403462) (lf 1035941177349128326) (lf 15906726061) (lf 12886007872))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 1035927981061849222) (lf 1477229060987322376) (lf 139104127393965)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 46734814781461) (lf 16980599003)) (node (lf 7896026205551422750854) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 3326223)) (node (lf 12819095707) (lf 106115691405487) (lf 123710025113761) (lf 3490133))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 6241755205) (lf 16040960233)) (node (node (lf 10134659219) (lf 13893107776) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 103367511432038939215151126) (lf 139104999932092)) (node (lf 7969822190145161576596) (lf 9224218816401005428890) (lf 123709890977949) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 9371810785588751483038) (lf 1053968771877191842) (lf 3506533))) (node (node (node (lf 1677795333) (lf 13087506460) (lf 1677795333) (lf 1677795333)) (lf 103915460059301) (lf 663631) (lf 1007715)) (node (node (lf 83418980732527781374738436) (lf 17046683715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 65424633159703) (lf 6510288983) (lf 140203773386943)) (node (lf 120409073885339) (lf 4094009373) (lf 9298167940976811278492) (lf 3424565)) (node (lf 123708011454617) (lf 106115557171377) (lf 131407143526567) (lf 3473779))) (node (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1008921229322190992) (lf 8523800631)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 4362543159) (lf 15101272217) (lf 3326211)) (node (lf 121506572181645) (lf 1135012671898615964) (lf 9371954918371161129118) (lf 3522881)) (node (lf 15235113123) (lf 630853) (lf 16846282987) (lf 10200743943)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (lf 162731479318536) (lf 1695949) (lf 61030076833839)) (node (node (lf 5436088337) (lf 13087752250) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 12544182333624451366932) (lf 17114816699)) (node (lf 84628054252200188107210772) (lf 103916399648939) (lf 53332555816989) (lf 3277079)) (node (lf 14966841503) (lf 106115691372703) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 13892780056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 837765199746654370) (lf 14027432133) (lf 15906709713)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 122610110881991) (lf 8523833407)) (node (lf 1269787) (lf 35738222026797) (lf 123709890928845) (lf 3457321)) (node (lf 123705863954589) (lf 35738356260913) (lf 23891558468) (lf 3457383))) (node (node (node (lf 204809) (lf 117658213859356) (lf 204809) (lf 204809)) (lf 130303739076749) (lf 1712335) (lf 811059)) (node (node (lf 86321931657349) (lf 14362001487) (lf 86321931657349) (lf 86321931657349)) (lf 93696104703966975552176150) (lf 53332287332377) (lf 140203706269886)) (node (lf 1286173) (lf 106115557187741) (lf 69825498701911) (lf 3359031)) (node (lf 8265006124671624741008) (lf 869299194305118368) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 138550008840236) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 5704933395) (lf 15638143161)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 3825655833) (lf 6241869851) (lf 3482023)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 53332690051153) (lf 3457353)) (node (lf 11544076420) (lf 5704818693) (lf 1941613) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 32438747504683) (lf 1794255) (lf 16040943791)) (node (node (lf 14026940553) (lf 117660227125306) (lf 14026940553) (lf 14026940553)) (lf 11879686289) (lf 990910679573217428) (lf 68727732019293)) (node (lf 101715094462613) (lf 138001528610987) (lf 68725987057749) (lf 3490073)) (node (lf 18143888220177) (lf 105015911309487) (lf 843875) (lf 3318163))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 1417261) (lf 14832738501) (lf 130857723297968)) (node (node (lf 5704425491) (lf 14227767363) (lf 5704425491) (lf 5704425491)) (lf 1387141674337452052) (lf 999917878962176150) (lf 8523604031)) (node (lf 50031738724379) (lf 4094124061) (lf 123709890863261) (lf 3244331)) (node (lf 88521223381137) (lf 4362575905) (lf 13208400242012121219142) (lf 3539307))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 8707709976289488486540) (lf 1712209) (lf 2056403)) (node (node (lf 702645114753925252) (lf 15435874383) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091735) (lf 14564384981) (lf 8523620417)) (node (lf 88521223397525) (lf 139100906021021) (lf 123710025195735) (lf 3522871)) (node (lf 10699552943005631823907) (lf 565315) (lf 7449976939) (lf 3441021))) (node (node (node (lf 1433745) (lf 12214362166) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 14698586323) (lf 15571026104)) (node (node (lf 100615582834835) (lf 138553498501216) (lf 100615582834835) (lf 100615582834835)) (lf 4362543129) (lf 14967087323) (lf 3383707)) (node (lf 2214846491) (lf 69823350956063) (lf 6510338081) (lf 3195211)) (node (lf 3691372583) (lf 1630279) (lf 8389500973) (lf 12482723847)))) (node (node (node (node (lf 9592613174099549683717) (lf 85772107743256) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 10994736874783114616866) (lf 1925339) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 139650460008506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 450611) (lf 1761367) (lf 139105067049149)) (node (lf 101715094446217) (lf 7010609527555859234970) (lf 68725718556749) (lf 3178785)) (node (lf 35736342700049) (lf 140200551866527) (lf 6913024035) (lf 3375461))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (lf 11068532865974057410572) (lf 14832738445) (lf 1007735)) (node (node (lf 5704458261) (lf 15435874371) (lf 5704458261) (lf 5704458261)) (lf 169328817618964) (lf 1777753) (lf 115457101795695841518534718)) (node (lf 87421711769747) (lf 4362575917) (lf 139103053717661) (lf 3178801)) (node (lf 123705863938193) (lf 106115691421873) (lf 128108608643271) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 11543273516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 15101206733) (lf 1728691)) (node (node (lf 954848893111279748) (lf 17046683727) (lf 954848893111279748) (lf 954848893111279748)) (lf 828762948696850582) (lf 14564384921) (lf 3195139)) (node (lf 103914386186389) (lf 139100905906333) (lf 140202699612375) (lf 3277119)) (node (lf 15235063971) (lf 1630403) (lf 16040960235) (lf 3383707))) (node (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 14698569875) (lf 8389615675)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 12953526425) (lf 14967070931) (lf 3211535)) (node (lf 10805829783) (lf 69823216672815) (lf 123710025212121) (lf 3375445)) (node (lf 127005875298467) (lf 4765294601) (lf 139104127639725) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 1035927981531652230) (lf 1477229061658427400) (lf 1135037413930401964)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 4362477585) (lf 51132995510293) (lf 16980598971)) (node (lf 1253401) (lf 105016045559979) (lf 1810525) (lf 3178773)) (node (lf 14966579355) (lf 106115691405471) (lf 123709890961617) (lf 3539285))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 7315497029) (lf 16040960209)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 103367511405016791359471638) (lf 1139548160517701820)) (node (lf 7969822186296669536392) (lf 9224227823600260169882) (lf 139103053766869) (lf 3375401)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 7315677253) (lf 3539301))) (node (node (node (lf 73733) (lf 10469629980) (lf 73733) (lf 73733)) (lf 130303739125925) (lf 647239) (lf 1007699)) (node (node (lf 86321931657363) (lf 17047249022) (lf 86321931657363) (lf 86321931657363)) (lf 93694038668630720082395158) (lf 53332287348761) (lf 140204511707358)) (node (lf 120409073868947) (lf 8389107757) (lf 9298154428528259072156) (lf 3473717)) (node (lf 123708011454609) (lf 106115557171361) (lf 1071984270166999238) (lf 3506547))) (node (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1728595) (lf 7986798679)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 466999) (lf 1008925627905638552) (lf 3350935)) (node (lf 121508719730837) (lf 1564735) (lf 9371954918370892693662) (lf 3547567)) (node (lf 8338730055520019054755) (lf 696389) (lf 16040943787) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 1333096279248781320) (lf 1679555) (lf 13503584176538449985582)) (node (node (lf 10805715085) (lf 12482895930) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 12544200348022960848916) (lf 16846250171)) (node (lf 84628054252196339615170568) (lf 138001394393259) (lf 68725718605909) (lf 3375385)) (node (lf 1318945) (lf 140200686117047) (lf 1013431976446263456) (lf 3490135))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 14832771277) (lf 15906709681)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 122610110881943) (lf 8523800639)) (node (lf 32437673631771) (lf 35738222026781) (lf 139103322218709) (lf 3506473)) (node (lf 106113677910169) (lf 4362592317) (lf 195720318304324) (lf 3506535))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 6936768500368374268044) (lf 1695943) (lf 679987)) (node (node (lf 117108525703317) (lf 14362992726) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407757334) (lf 5973385241) (lf 1148555359906676926)) (node (lf 18143888187405) (lf 139101174472891) (lf 53332690001951) (lf 3408183)) (node (lf 1335331) (lf 869299194305052832) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 139649520484396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 6107619411) (lf 1900760)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 532537) (lf 8255168603) (lf 3514795)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 6510338141) (lf 3490121)) (node (lf 1368103) (lf 117111747289221) (lf 8389501035) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438613270563) (lf 1925327) (lf 17114718439)) (node (node (lf 11879587985) (lf 123157785346106) (lf 11879587985) (lf 11879587985)) (lf 12953460881) (lf 972894631594852500) (lf 8389501021)) (node (lf 119307280507029) (lf 138001528610971) (lf 53332555767837) (lf 3244315)) (node (lf 35736342732825) (lf 105015911309471) (lf 876643) (lf 3408225))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 33538393350187) (lf 15906480325) (lf 130857723101360)) (node (node (lf 1946361877) (lf 14228676692) (lf 1946361877) (lf 1946361877)) (lf 169328817668146) (lf 972895731106496662) (lf 69827243663455)) (node (lf 32437673615379) (lf 8389107771) (lf 139103322218653) (lf 3440941)) (node (lf 106113677893785) (lf 4362477601) (lf 13208400242012121219110) (lf 3244399))) (node (node (node (lf 24740957921293) (lf 100067101294636) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 6510223437) (lf 2056371)) (node (node (lf 954848893111279762) (lf 15436734566) (lf 954848893111279762) (lf 954848893111279762)) (lf 105015642841239) (lf 119311441764505) (lf 8389402689)) (node (lf 88521223397517) (lf 106115557073053) (lf 140202833862875) (lf 3359035)) (node (lf 11208532131) (lf 680003) (lf 7315742763) (lf 3473789))) (node (node (node (lf 1695889) (lf 13087719478) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 14295916691) (lf 15571026104)) (node (node (lf 100615985504407) (lf 139653010145376) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 14832853203) (lf 3178765)) (node (lf 2214846487) (lf 34638576148527) (lf 6510321753) (lf 3244363)) (node (lf 6912598055) (lf 6912925767) (lf 7315497005) (lf 12483354682)))) (node (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 1053962173398220994) (lf 140203773485231)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 483379) (lf 65426915254295) (lf 139104127525053)) (node (lf 119309428007061) (lf 9224227824150620029098) (lf 68725718556701) (lf 3359011)) (node (lf 53328528744465) (lf 140200551833775) (lf 15772475619) (lf 3391845))) (node (node (node (lf 1630343) (lf 102265050841116) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 15906480269) (lf 974947)) (node (node (lf 1946329093) (lf 15436636262) (lf 1946329093) (lf 1946329093)) (lf 169328817668116) (lf 53332287348821) (lf 140204578824415)) (node (lf 102815008792731) (lf 4362575901) (lf 139103053652125) (lf 3309873)) (node (lf 123708011454621) (lf 106115691421857) (lf 131407277777095) (lf 3359091))) (node (node (node (lf 86321394720901) (lf 13087637548) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 123709085556881) (lf 137454121795762)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 15101272277) (lf 3227907)) (node (lf 121506572230805) (lf 864795044787617948) (lf 140202699612319) (lf 3350935)) (node (lf 11476983971) (lf 1728707) (lf 16846266603) (lf 3408255))) (node (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 8043744303020015894674) (lf 8523833403)) (node (lf 118209782210711) (lf 105565532897432) (lf 16846151899) (lf 3244303)) (node (lf 12819112095) (lf 69823216672799) (lf 123710025212113) (lf 3391829)) (node (lf 127005875364007) (lf 5436399625) (lf 16980484301) (lf 1597575))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26d4160869b107226cc47b8a2b10aa066c17e88b094571a0446388df0dde23a434189190caa033c2718494936719542708a2c8d37063c34088df0d06231c37788e9123226d432a810713661a6c5158855033223dc26f8a2d8b2210b42494a2b94420bfa4d9c68111be1a0c46386ef11d224644d94a19830e052a376c6ed0e5909a61348230942f10c421786a88e571f2c3954a1385060842504c0b914351dde3bb840a874b01d41d249938f3e1ca249cc5950b511bbe34086ef13260bcc41c47bf8b2a11a4333848d12721efc3be4993932612f434086ef05c6231c46f89b509ba23c4234867107ce0bbc4588a090f061bb43d18a2a9413123424480af0182141c504885493271bbc480c2e30ce51efe3ee87be8f0b03e425b46ef8d02231c46f89b50bfe1bba2b8c57102191d1605487448ceb137433a476181822892377c681143222c43418687113a231c46f89b5140e0a7c50980c1017a215441c89010d520d7443782b70e861d1c3a486e90dda1bbc3b087a30f0a0f9c515866f0ce212f426e84e505f623c447b888708d20a0c4c985790911284e3408a1911621a0c343889d118e237c4da8a07145a0a7c15c87490dde1e1450b8a1311ed28be1f385ad0c961232516c66f053e0ae43a386ed0f460f9c515c5ad0b2a289e2e888fa944b145c511c4cb1445286634086830d0e227446388df136a281c14f8a2110aa030415c87490f361e1451388391432141c29988f7099a288a50cc6810d061a1c44e88c711be26d45038a2110aa030414f82b90e921e6c3c28a2710721d0c37487110d5228941e38a1911ee133450d4a19943228a622e8590943319b450c4a258ce612f451288f709b223c44bbc3e712ed289625e8a24944f0bf433984bd09ca23dc512c51714470f9c2484a2192020d6c3544a138e921bbc3c287430dd21c4426583e7091a11a447884dd107206845094a1f85fa287626e8672943706645094a198cde285e1f384bd09b2123423488f0942b133c509c04d0225284617d8a0f89ca19ca506c3590d51282e05e848c94130d6c0db86a9087e05ca503c8df118e0ca419a833310aa21bc48086050d512816035825886ef07d41bb82c88e8b060c0a547158f361c52375c7450e8e1bac37687d50f461a6432285aa94070ccc500c29f056d27fe07c82dc93fb19a40fc82c892770d5c1e583d3072624ea4fdc033006a0b324fcc1f9041527de0fc820c93eb14bc26f849a8f1302f415f475d8fba1e220f6c2a907060c820f4c1e9001207b2383c7010f721d7236cc0970105031600180c50db21f3438349f38c2627c62fc863293df18442cf85c68aab155423c84b293db155c36349eb8ca61b224f4c681132d279e14b828f01051dce231858e84df025c13780828db71b6c3b9840a93cb0a7c19582b693c716542d549b38d521a942fc85ff1365278623484a493bf02f426782b90c9e12324eec67f0605276e322864913b316b44ebc91f056d27563ea87818f961e024e9c66506f60b2a4e8c9cf010604fc1cb8320939f087c1ca831e8e371bbc38d49938656264a4e6c8710666215a4e5c39b073a020a4e4c5590d95271e1118324938b033c4e1c53d08e612524e0c6870d1a23f24c2c385130926fe1aa86a4937b0e6416d49bb836e04824dcc6810d4926de32c8494936b1a0c4d9c685083d26c629e835b0d49256e429885512b620ea4d7c33d065621624d6c3910726020a4d5c38305b526a64a1848c934f0d0441b49a5867a0d0443649a392860af24d0c2b1055e005a4cfc2fd0ce526762c48591030207224cdc3a105b5266621b84350d41265e30b86c8932b1a04350499386d20ee24c8c68d064d263e49385b892b71a044ad47d78f7a1f5a4c6c1c509ca04a24c5c38f0d91262615d8987923e16b24c2c3870105260e3d187bd0f052606136817f010525fe37687468e731ef439c479f8fa61e7a4bec6010d4525ee23a849492f31a8c3548683123125de234848c8e671f3c39948b7916e005a4bac8091196020a4b9c7370f431f2c3d04971911a1fdc00b496f8d021b1a384c7cd0e1125b6166896b924a1c9a4b4c1870291259e26a86728eeb01bc20586fd0f9e1dd24b2c2d905ba0624081496388e625861f1849692bf14c424a495d893210dc354495b8d461a942fe891892b3137c4a949578a7a1a924aac6810d45254e297849492a3138c33a475588e612da379c6f30ea91f6e3ee87da929f11d432f474b8de61d2a4a6c4730965252e313858c9293043c4a3c7430fa61c424a2c38f0d95250e49a87488193032423b849492830bf4338493f8f7e1942382c06304b11b9e03786e70e0924f61a382b6927706ec041493988d2194249bc90f0fa924d6377878492670a7c15c493184b209540ec82328fa31f4c3e8492f85f624b627186729257118c2c649298cd216540fc85ab0b6e249e3ce87a98fba1ea2492c7dd0e99248e001806f0dba1f3c37e46e180061b7e37086de924316ac48fc747123b1ef43d1491b853a0ae23b2c6f30ec924662938539083d245e1c7839906bd1dfe3e9877e922b000c20586df0f921dda489c52f0d41244620e8546921f1bac3a2490d8fa61d0a485c35106260952484c6890d16107a483c1bd035a020a482c89307ce122220dc41b002d240e33580e9098e129a480c52b0a7e107a47fc0ef0a9e0dbc252864f0595) (q (ReplayFast.packedGroup 6 0x1d9a3afc7ef0ebd107e402841e87bb00fc1ee43f9889e0fe21fdc44f07f5107e3ff841e802b005420f400b8016107a009c013083d005e45d80168f83230c00b47bd9052005a3dac877002d1ece45080168f5b22e400b479b917e005a3cac845002d1d9e46380168ebf217c00b44198832005a1eec3dd002d0f7e1ef8016881f103c00b43db87b6005a1f0c3e1002d1b963af86e48e331d7c38c406f8f2a01ba001c79500051c963e487248e171f2438546dd8f9e1b7237cc7cf0df11bc63e686f083ab1d9c0ea401d8ece0072398c7670e611cee3b3873a8e431f2c390471f8fa61c7a3c7c79b0f1d1dbe3cd876e8e071ef438146fb8f7a1bea3c9c7bd0f591db63de876c8dff1f7437f46518f8a1942391c7c70ca11c863e186508e3f1f0432845db8f6a176a381c7b30bb513ce3c984f283ab1c8c0ea46ff8e3e075237dc72103a901be381806e8de31bec03746e38dfe01ba00ec6f10039000e37180028dcb1b9400149a18832268253ecac714f9038601980e093a30aa44e8495b908a256a47fc66b11fd28262658a08957f130c55f49b38a5a26ca564c2a905b52b1e1498a7e94c30e0c53049cf8552273a4e9c2a513a5263617e898c83f700d40fd460f8896183a22dc44508b503ce01980f281e300cc07846cf87321b3a137c45304dd014601c805088cb113423241038076040a082c03b0209040601d8100840f00f41034203807a080a100c03d04011596228856488ff0f7c23f43f187b60fc21f9c3db07e516961f085a48ad311442b4456388a2158a2b3c4510acd0fe61ee83f88c47114c3114205807a08121fdc3dd07f5014e01c805294b709d452d4ac58b2a16da561c38f07a12b062ac858a957f11a407484a48e031c0403746cf8d1a1b3a55ec0e911291b7636e800295770f9c2024ab981be12da55bc6090b6d2ad648e85b08eb71d9c3ad4ab1860a2ac415b4ab3860a2ac63a087578fba1d5a4c0c09713012abe32682ba927f1f7449f428d852a0a340414aad84460c7a38bc68f063d1b7e00186df0e2d2aae189824e955303fc16d4aa78cae1b2a27cc4f909ea1b2a552c43b087a0952551c03b007a0b82484c89112112a8632c86550bd52a7e154835115352a761548a9b8d1e089c18f4a998c261b2254bc42f087618da54ac09300592a4e34785dd0d912a2e14b84630c6d29f61a68a8b14f92a461a48337107d2a3e1c486cc951b12142444a8b8d1a0e241a6828f13ce04fc18e8321055e296c3644a898c2e18d238ec71d00dd069603781a50e3b1bec3e6871c875301d403983a893d7187436447b988a211342c74707881a10542a3438187021c1c03747018f721c02191c61713d6293a18ec3230cae0c72543c29d13f9268627d8a8502d201a44d04a8589f213ec1904a83912e22742a688949503180c31b4a7f869629f61c483ce94f7184c53cc5fb0c6d29de4d6808305160f3a53ac72d041529ce4fc872d0575121632584850b5929560f78a5494e311a42454a6f88a6113c2e64a6d871a0e2c0414a6b853a0ada534c0c11039299e1cf83a10105299623488a89223104c4884a6388a6113431c4a6185520d341904a5f88d2129a52ec6430c8228fa484c7f701052236346888d1211296e2f3822e94b30a7c19b82bc94af11bc2a584a294ab0d9c1644a5381d2043a528c0df094d293e30b85c6949b168432f4a4b8806128c524c75d0ed1291e25b84b908f21592522c8fb0cd2221a521c8f10cd6221a520c7a90e4d28fe15c8943091528f61a088b08ef302dc15a440b8ef2102a51dc2b91473251c0854a37899a02f415a4a358b2a27e44c985aa946714f424a445988b2101a518c6490c9a1a6437a85aa944314542454a1b8c8e122a503c29d1279038607280e11245275614e82ba92670cdc49949b583de0b724bfc2f1057d24e61f3893892f30aec327848a8e5b25fc39649198d32275424547d789b219ca3d1c0e90cd60b2a3a1c3f70b711bf6148828b01051bd63eb87a28d37137c33945c389a2286a1d2c6810d3623dc37788e90caa256434088c711be1bbc47486fd12f21a6c47b86f50d0624644da881b0d0e1a1432b86550e86124c4d983ef085a058406a8589014a06042b484b707f619cc33783c70b86267417f83a505c11d0e340869b11ee1bbc26f88e88dfb1a0434188c711be26d434d88f70dde23a448c8655086e137c24946e98dfa01ba34dc6810dea20e434d88df0d06231c37788e9123226d4343889d0caa1ba421b8493093212f4057804d140e28aa374c6810dea20e434d86ef11d2231c46f8687113a25e4268804d14621a0446388df0dde23a44bc83290dea20e43418687113a0bcc05b874310aa1ba4510835d0e5222c4509886e946301341948a2b853e0bcc15ac2b5144f251c08946f58d021bbc47486f511621d3617e892c8deb1a1c340889d053e1bbc47482ef13ca1d0449684e305f61bd433788870e9a0da44fe8a268d371a0437788e9145620e434d892c94571a0434186850d0e231c46f89b50dde23a448c869b146223dc0c78a2a9463063c46f88c70332068442a88b114420d6c1e6843f02de06140b98a2d814e052a3a1c29f0e860ada34dc6810d36221c17c8681118e237c4da86ef11d21a0c48c818f0d36221c17d88391162068447b8a2b89be26ce32a8a2c8d37063c34088df0d06231c37788e91232) (ReplayFast.packedGroup 6 0x137c29786a10caa1a143418abf092619cc56b83ef087210b44d9811b133b05844ce80d506be01d404b8011046607ac12949df91122f4c5968bd513be2f825f5c4cf17d302f459e49df8b2a0b8c19483e70b5a1e9c3d2874b126a277c15b8be790460a7417d887097cb06042b44be38b2a2f862e88898965b2f5433984bd09ca208c1f387d7112a11a417a8b2c97a719c45e98bd497bf0b8c0fc829d05922f6e4ad82b697a72dfc44a8bdb17a6208a5eec93f0e812f6e26083e705c611a4596c32916592f662348481098224125ebc48f0c9616b25eac8910d461aa434286830a662b5a596cb2d0f112f4e272866e97a31a0c56b4bcf8d0a1a925e6c6a30d521a0c5e2c8910a4e2f125e5c6810cbd2e5e1fb8b9697931e3c3d74bc78ec60ee25c6cb8d0d8d2f1629c8ad6881301342044bc390e219f44424bc1899a0a7405e82e914422efe4a182b8977b0cdc4444bbb89aa25325dcc277176f09e43644bb587ce288c4c185b0975b09c45d64bb382262ec6388890d05752ab61578aac975f0ac40a18320975b077c1174bab8cde17441fd4ba9853a0dc416549ab855226aa59ec2f3167a193432589a905751be602e86f90dd12e9e17c8672974b07e44fe85bb17471e4c3a84ba1892612545cfc02907e52e762968a28973714842ab858a9733202421a8abe96cf17c45b3477788de11c448a45e5894e12a423886e10aa5177e2f285df0c6d154e3bb85530dc5038e07380e312452e5e3348b970c9a192c4fe8b7d09452e5e33481f905d616e43d887af0de61e3c4fe864f09452a0614a846115012e562708b938ab225325c8c659092d2e3e1768b848c3f187c3644b5385da19a40fc85b70c122d4c1644b8d8c1216d25c5c2b717131d1c37689f6970f0a4c1ab83ce970b01344fb4b838bea16aa5c0c5cb0b8e09e41004b7f89b219ba38cc5a90c96122209cc30501420c0c18285d702721c642054a1585ea02e40cb8a1496fb1e3c3a94b7b90d20d5c4274b79898629c25bbc12f032205425bac2f9071e0f325b9c4cd14411c16148870496e311b42464b678b2e16aa1bcc25d16cd0986132826104150dde152837681cb0a94072837896df192c2dc4b6d8c261a243634b6b8eee166437047338e661ba25b4c2a513f92d9e037873f8e7e0a225b2c46b09112d8e0c980e502212d861c782da96bf05e418249fb93f61fc25a5c5990b552cae5958b4b0ee92ce623c865e81c30b2407082ca841f044459c820e86f30de41654b5d91b6005400580130f811f7646587dc95b71a14341882d00162b6a5adc6830d0a2ba25acc5ff15d12d5e22e858c96ab01240ca811296a70d9c3644b5186fe0df43744adb905a1a0c3428ada84fb00cc0188110840b081413e4b4f87be0f8432f4b4d891610942464b4b87ae0f542464b4987ae0f6449f4b4782a6124402a83e300591f863f087930b692d1605e8b32968711ac284848a9683019c49847dd80161f7259fc3670c121b2259ec5ad0f4e1e943a589350576193c50546db809a084202dc23d0476016c10d86db0ded2cee17c83d3079a0e3437e4b3983de037c1704b3790b6215c59ac2f90ce12ba64528ae89667133c5174b318f12251c50a4ad580162b52597c6ed04212cb63a4893514152cae0198031021d2ca63968210961b2c3425b4b278f261d1a58cc37306ea1b8a504c0b90a2e2c645044b2587ce2c8e2028b218b5a2c7e3cf876a963b1e0c58dc91d0b592c66388877f14452c5e0528102962b06840cb884e962721ec00a800b00261ed2588c4a5161f1d743874b0d81fe15942594b0b899a02e428b848a96130f8c2d64b07816a030c48a4b058b2a2c0e1f385ac96031424289840a95ff03a417687490e2a01340874afd8cd22bea2b8c0e908d213343a087490eba1c5449a857095f707e43e2c5950b7115c63e2857109152be64868a0295af002c56b4af786b22bd630086a895e701240cf811295e30a1402b823c95df2b3c4794aed90c617fc56fc00b15bd2bae1f385b095d30054009800b0f652b664488ad895cf02f415c4ae58ca61b1a56ccad915c71a9435486830d0a18140054ae18ba219c256fc013002a1d7a56ec37b0cca0a9417689d301c20b2256dc01500261ef256cc6a50d521a0c342860515af0054009897095ab005400987948fbb00543ee40e183ea0382569c62f0ce12b463d187c506ce15243654343842a248a070c1f101c10cbe0f8820c865b0cbc41d832d107d0cbe197834310b12b3e2e8866e959b19941644acb830602a40824ac786a2018c1274abf8caa125254dc4630b2129861a8870493a318742cf85ea8e2f088c38b801493430ac454d801293230a7440282b912b724343a748c78d221412461c2a90732264245fc2b1055e106245dc1450d22298245cc2a105461b8245bc4390931228621d843709311fae34887eb064121de09f83970639217e15483990d1a0c7a145c34b05160a44422c985010604fc18e4829855e0c92404c655092d201614e82ca8fff0a7416447eb828e10623eec0130f851f4e1ed84988f9f095412785fb002a002c0f547cd914a089c00588a50446089c00987b28f970d444d047c986a227423e3c84912b51f163358abe802f203c00b47c1902e1f023dec7e70f791ed63f987b48f671fec3d947c3901222da3d6c80b0f591e6e409879a8f2b1fac3ca47679036))) (q (q (ReplayFast.packedGroup 6 0x137c36b889697370efc444811b0dae226a446c89109be2e745cd888d15322b5a603c6e90dc61b7445c80b105710efe1df82f9166a22443fb8c07113a0e3c1e88c09871e279c315899b93161b3432b818b13350efe603889d071e0efa603cbfd11262e9c26f889702361b4444d43bf97fa224c5d384df05f2259c3fb8aa7077e0f2c137898b180b1b343458562877f0be455383bf17fa224c5d384df12ce046c44887f706c606ec0418c050cae1a2c16c856304f21b32602cba709be0be44b3874d166a262c3658bb90ac6303416f43bf97fa224c5d384df05f2259c3a68b35180e0efc1ab8c05154e072c03a8c0b13161b2c2b18c0d05b60b7c1558c08981b10740818011055a0b644a785c10b49302e32b868b05b60b642b181030d9a0044604c5c10405301e5fe8893174e0be444887f7180a0e3c1e586fd154f05f40c08aa6980b137c44b811b1136300e368889c967b06ec0d58a6d16792ff65fe84bd0902046c44d8beb10460bec26e84e5112a225c2348515120a1e0c48e8b0518032b8444c4a918236226c44887f706520d0454883471112216417c829316760f2c0dd8a6c97ff0fdc2da4bfd8ce60bec411811b11360be4444834105c61e243a48747126a24745a24bfb93520afa5fcc259049e17841194bf7815e12525fac90d12fd15c6176857097e317543074aa7954e0b6a5f4c2ab03fa0b825efcbc909512f36369889c978b0be45ba838f03562cf637e83ca936b12dc259818b014a040214dc29b13692b6623484a29507100c2da87a90ed1270e2398492935f128c32585b49207149c24a411b8236225c54188231206224c26689c2920726bc4b3867315b2240c4448a8310460bc44d786710ba222645e68b3d11392b6648188890236225c36a83a4935f2f341d2889d15b226bc17189031112046c44b8a83104606843fb8bdf11322fc4598889317ea2fa4312861317892fd654188231206222408d889703420b8c56c89af179a22741d287f717be22645f88b31112619b41fd875508e60b541688bcb0d92178c3128bc5978a1a825f8c9af1206222408d88971506208c0d0866f167a13545988892967b2a0c08d889509ce199c1fb8be90c12184c5e28b3d0f3a16543d485b497d326bc48188890236225c541882303421b243638367031a158c29386a1167a18043d388590eca0a0c1dc4bdf8ba22b3c30b86c90d8e0b4c2e684ad07f12cc605e8b3097a302dc2e14bcd9206222408d86d5112d2cf63508b078bda278a56cc90305fe2a0e08d88970fea222c4478a83113217445678671097a137427182e305f62254449887108d226bc14e866b07ce29ac4ed87410e921d1c49f8935123a16642cb8bd9145e2ade2848513160d2a0e5418893125a2a0c4498bcd0652240c44482e305f621c433481f90b2a2f7c535836706e21d0444e83a50f522adc3644a838b2a0f9c54182e305f621c44d7898714d52a0e1f385950236225c26586710ce6137444a866707ee11a455a84a30a922a0c34086c70c1218942da86a10f52141c3be8bd8956b16545f849af92062224194833f135e20fc59e85fd11222b643028ab4965b2b6442c49c387ce2fa2481cbf51386225408d889717a2208c2638b2d0ba2226402683f7179a224c273846907ce2e9c20288710ed21d744814bcd91222f342fc85ff178a2f3c56b4bf597a2208c08d889706520d6c41f8bf3816e0bcc5f0c2bf128e170a5e8cb2d17c2267c271889307ce270c44a8469097a199c1fb859517a2128c5f8c78b0f3e16b25e8c99f165a270c44a83f70cce138c4498469097a046c2a48a830d021b1c30486250b6a1a843d585070efe24124e1c9c3143e208a4e1c2f313852cf644886a90d4614ac29f8bd081bb250c51140d781ae001c06e49c3938621c45d384d5112602f45d384bd07ce2cf25c4c6830d45270e5c480af016e02f441f889309aa270a5c4cb2d0ba222644ea804d17112cb6337867105fa208c5968bef912a13545eacbeb11252cb633882fd10460b8c33784bd166a21c444880e917aa224c0268be7015e2cb405b883f06b62f3435286550d0a1a0c4508ad697cf043c388890d13a92f5608d8571112d2f4e26a866e965b138c29e8823016e20fa2b8c0bd0ae2275255ac52b15ad25663c7874882372ad4449811b165a0bf44ac4b2d97ce2ad608d889109be14bc34d8b2d0d0a1a0c55a8ad717aa0f1c4d94b2d89be19bc08d852f0d361a8435283c71659046e08d8bd311262fb626f866e97a7046c5e9866e97d70f9c5f5432d9306122208dc11b065a2f9e449867317a713944acc3e717d6208a196c69b02370cb419489591126046c2f68aeb0f4e1d2c17182b70f122f9a196c32d0236224435286850d0617fc56b432d92b2224c08d85ed1112224429985370a4620fc56b85fd065a0f9c5e987a70b612f4e3a582e301820afa4acc52f023619b455a86a506520b8c2f6889112b2208c17d8871053a0adc3a3891d0b620f8c4fa8493019e11d41af86050bfa2b5a4acc52f023619b455a89590d492ad644886550d0a1a0c249843715ad2566297866d05c6046c2f688910652256430285fd06ba2b5c41f8475016e124c15f83e313bf2ad43a349598a5e19b408d835f13be2564596c62d0b21256608d889102c2256423a85f915ad277e2978437086227d40b08590823722445ea89df1126) (ReplayFast.packedGroup 6 0xf5c3bb4845869a211238bc2af0e2d305e1798c16975700fc5d54ca385ce27520a3c691028d2ef61a08bbc8e0b0d5c3824aed8c022bb24e8c68913a12b7e4318ade95af224456b4c218d1e30821fdc03f07f532861a8817302da01a40a18766848b237c0058244993f077c101472d8e5a0ada446c59508d20fdc26083e70b7222342464c9d89820fdc234859507ce16b43ce87a50eba1dbc49a84a7080a123464dc0df008202bc0934c99880615b424449238f521f12133c2e7124502262ca81f9053a0b9c2d6879d0f4e24943d4874b0e620b343ff85b7056e082c10680ef04ce0eb419b8089070125862d680af12c1325e113832498a70cac1b4899097c717f43514bd98e5a27e25b7c2cd17b21d44253879316dd1bd637a8698924707e45f147eb8096011c491424787d216b2122c8df002a004c3b3402180c2001c0158021048a08fc1238321013a11040ac8148803701342688c230222006c04f86e4828f051c1588011000e10743f58c53064932561c182a905b1324e1a783cc83db0e0c34381ec92cb317c4b243f9807e0fe2554ca6d1552020a0f6c34f055207b40c182da99230d6c647c53f0d5132365dd8b0d082213d4645cb11173e124a644c75d0945321e1a8814302e11d0e2ca8742990b0f941f48914990720e441286d3106d320631a863908620264232456f8f3a1e843ae87d5095215bc34c4c7f924e16d263ec68d07321b2263dc4a70e471e3c3914c7987a60f2c1c88aa698ef0ca415e4c7588fe197a639c78f0f4931c601d8c6f807a0b7a3c0c25306c51c6634c87d50f021e8438c4c6d907a0d5c42b4c6b868e0af2634c6d71065319e36486c7031a158a632c4a3179216d2631c53b0a52002a630c497092a10d41f94c5f807600f416e4c5d8306230a62dc5e30cbd316619b833310d9060e054818298af141c3524c5585d2221a629c273045d31461748880989f1b444694c4d8da223a2625c383079531261c88c478c361b22534c32906b629a415e4c458da220da621c2f11161310617887b2987f114c22886c6987b14542444c3b83420bd461141838306040a022c0bb008a044a4a9c4d312a530e62ab8c378d161b2a61ac051025130ce092801f025130c617782f3104930be17782e710e530b64198c2b97d6238a614c007002207aa613c0c1016e20ba612c349067e22ba56ac76111d11f4648687d1056e192434c484990922b525d0c47309a614bc5d04ab3853e19f4559893c8db305ec36c4c23809a13440894c218d0e1a445ae41e784e609dc0f34b398d162ce260fc3390609136e20f8013002a0f7c1ee87ad0ab212ec25984db0201306e00a8c1a983b004c00580d49837004c005841f05662d3a60cc38f0795305e15180b105752dae2cb8b6a982b2abc2d646218c420e443644c13892a124c05783e3130e0afa608c7250dc5303615b864d0b59302e29f85ff0d4d2a9e0dd8aa6980718442cf85c8954f06ac041426f871e0f341e58aa704dd30062ac86c697fb185c363818d0d912f4e5b784a2968b191434c4b1188e6135424a47f7837e0f4a2d3c0bb01621b722a7c1930a9e2c44088411b968a22642e8811a877f07d40f8892282370efc5e98b45113212743fb85a711260fe45f688970236226c5e68c028b4f0efc43885a717a6130e07482ed098602f40268be697df062c0804bd3968a22642e88bd297ab14c44af81bf09261644069842d07e52f4e44a8bd317aa169a5a2c3bf10e207e433485b30b4e0bb43fb83fb009a2f8c44a8bef053a27dc3938729124a1dfc3cf82cd168a037c5fe4bef877e21c42d382ed03f22f8c5f74bfd8eaa224a5f1c66901d213241fb8bd9094e193c32582cd174616e25ecc6690f221e343798793059a19342dc4bcd8ba22e3630b8323149e17342d0827704012c7e2ac8a9189b212e251cc0cf093524162d48b1f0805169e51c82e310460bf4444811b11360d042d346958f561dfc24445a7877e21c414e811b113629ac3a087490e8e1ea449a86ed123a24142718b8d0d2a1bac2d38a91173719a40fc89f707fa16e234acb8d07c60efc438811b1136141c249846708e619bc44a866b17c616ac34a893e971b16b42ca8a91959e2262482c11b1136224c1f385ad0c96165444c85d10cde12f427289050a2a225a51cc8231472287444a4a3994723002525c3e7149528e633984e5112e138c449811b11360efc438866b03f20fdc28a8a388a97153c2a58774947316545ec85b9111b1e4c3c147f58a922e321dfc11b11360efc44487f51799222e51c897e8feb2ff444987f70fea225426a866f0ba20fec5cd47f5911a222c0c78bfd112624bc41183bf11122a4460585d10cda1fd444c488d97fa224c33984df1119222e5fe88930fee302c2e8866d07f6222c44a8b9b929a1564446cb9b112d222e60585d111322ff4449892f104601341df8889152222443fb84c9181e20fc3fa81a1112e22342988a9b14cd1fd602684c9181e20fc33383f70b2a1aac17887f51116223c60680af0176304415b864f11721edc60987af0e5e1e942da85ab0baa09843074c1391221dbc3c7840509460f8c2a4849b092e202427b853b0d8e184c56b4c118cce1d043a487470f521c5437685b50b720444108826103e60a1c0714c0d85e23032607c2f1016e065c606ca2712fd302e5fe8893077e222408d889b0cde)) (q (ReplayFast.packedGroup 6 0x17d439b805502de061c65887470dda24744f188831976220436887d9110d32ee171858b023e1b6c41047378bea0b8c1e7833b04fe02bc11e8737121e24ca5e3c6a9140217fc589806d028205ba599c27f15162e241718845015e0bf441089cd057e1d243a389350e7224745e387b501a62ccc43e4bc79516215c0928007014e05bc02a806d047a10fc2fa8c91110921165c48a8b10ae2f1c4228884978f04945e386a8908b21ec3f982e3015e17d44c28347057e1d1c39c83cf04fe0a3c11d821310892e265c483d299630a7c6354b8990f61fcc3a28887151604944f383cd030a06340b7802300da10fc2198c910b1a32f44424a8b824a05b45458b89030a0f325c4c7f310f6279c1e94a8b824a05b43f9887b1516261409f89e7079d2a2e5c4812502e610fc648888510ae21c419d887105c604940b98b89086610fc02a816d10ae32c40c283cf04fe2a2a658c7f310f6279c04183cf172309ec31b4b89824a05b409681730fe621ec0368b8913ce0f3c1e98367135a2614171888710e232c433f829f15612e26092817302da015409f8141030a32c4589887110ae0f3c1e6827f05c628044428a8b853e0adc3a387390bea08f2500c5f90d5125fe30986cc8fb3185c366474598f209a40d589e68093067c02481108e3301bc3dd4409870a08a418f426987a60f3414b89ac82cb0a5c1e9416388aa0f8c204412584d221f40b28cc30a0e058c34987f310f60f9c5f5882105fa0f4c1e689e7052604941c38857097a2f0c4e685f50e3117a62fa83e70e3109a666185311976220413486d10bcf1fcc43d8887135a15063448a9884d3330c0b28cbb04d214c444085290d26058c28387f310f601cc14b83d305c61b444438a7d0d12184c5e185410d8e1a642b185ed08e6135431b8635012217440b483fb0e8a12da2a0c7d90e96280443842698fe621ec19b834710e2215c1498b870bf6089c4bf898482cb330c3f9887b154e06ac4f381bf02ca2202115c4650c6d059636888870722186c62484f90d122a5c58941638fe621ec0b18165172208ac53e82690bc217a42a086a3110915060b18165045621ec3f98a7d198108ae5c48885110e331420e8413110a2e440b28857015e141c2f3854101a6032c3da822b197d179e5c885e70bc214c4545887d198e0bf4664cbeb1041331e0b281630fe621ec1e68985198333044384cc58da222042928535162525e63bf897884d308c41348273079d2e460b287f310f62e441478297108a21c46608cc397122212660c857015e141c49b4cbf90e224de1a385f5126d20a634788289723059442b8163015e141c3f9887b171222141a383d305c60afc48787d50bea24dc34c88710cf629f44434b898a5614fc5c88b89162532ee29d852916252e4621d8b90926f19f449b4165815e141c65f887102ca17b4300888517860cdc49bca59126e1a620ecc3670605059665d829302ca095412c81d903d532fe65d829302c605943f9887b14fa32fc12a8259044607aa65fc8870c0210ec2fd88851626149465ec6d1110132ee06680d31973208465bcbeb10f932c66588885066e21c2658c32918c632c430089cc99630ca463180070fe621ec3548c910a562c4c4e6829300d2095412c8221004e2a9c0b48b87030a052a631c6870d462f1e34385ff0bf22c4c29586a497371a8c6058b918a562c362fc8b12936f17e435141258256049401c818913cd25fe0318254929b137c5d347998b9a171c32985a113161884100471d85ee0b6a0d3c71d034d1cae3958bc68bc70d9c1b486cb0d1a046a27fc49518c631821dac473129a26d40c58c61000e040207cc66f0ba223e42ca83fb1962037c2ef888501f220dc5f588e712ce11cc4a68ba709fe0b544578629076a24742d683e3092615fc27a842f161a2d7434486c8876b11542a4847305e61e641da80af092a141c2bf88f509a206842bd45df85ce177a27fc66f0ba223e465880df05c6177c4428ba705f613fa2efc595053a19a40fc82cd0e9e1d443cf86ed0f2615965cd85ac89ff22bc33782e30ba223e41fd8cb101be20dc17f8beb009a03fc07e82d505a2239c239894d0bc613fc3a383b513ca02bc08d8b99184113fe27f85950dda247410889e30b5a09fc2f683e30c6e177c24986bf16ba14b42b245e3906e2fac473894d08e6013447c85950cbe25fc1da86ed123a08444f185ad04fe17b41f18637092e124c2f184f50b4a2d74004853b01a925fe4a68473015e02dc5c889b710a610d427a853116ba2c342f186c8876b1d1c389804d02160ed44bf4cb586a20c825d4c665175132ce2ca866903f2328c59385b899632eac3aa84b711ce119c33786730ba20b8c47c859507ce32c45f5883705f62214334829d14d61d044ed893e99630f9c2ca82e317d616b441b879d0f4e0bf417d89250e6222bc442829d13fa0eb44fc4caf8c0617ec5ae4cad828a05c2655c2270bf618442f54ca98a2e030423484bf147d231e0a288c6994f0e9429386a0994b17b42d54b8b85ce2e2a5cbc2eb172d29ae1738a6a828f00340a3495388e6254a56bc68d0d121a2c56b40e185da03825b7c66b16dd2e2e14e8b8a993b199c64e4c8587aa321259ec3571679152e224854a877f00d41df40e38066038a5d2c6691749154e224855298a70b946294b3185e62cc2607c33f181d2f161ab8bc48eef) (ReplayFast.packedGroup 6 0x298a500c415082e10340e281b711a6146c42441d98426020420b88910466078c0ef81d91402235a0ecc8db0bda0a7c19b89d711b60cdc14f867d0bda0b8c17389e310f61e743ab81d905b129ce4f1891f13c9275e4eb89e29403174453749bf8d0e26fa414c5370d491f661aa89cc862f114c22886c711bd0b1e14e82e5056d088e23988e683cf13641fc41dd83ba0d441118317001e079c16388770bd50c5e1638351001e088c0f3831708d70a2c23545eb851a11aa18bc22306a2003c2f58317063a04fc14645eb858e0d4411181e708d7180c12a4317801e260413f82c714020d440f38c2f0bd61a3418b816f02d214d4057846b0dae22b4439829d14e511ae45586d311ed0b1e1a8800f001211ac11181e7002a20a409f82c70fb10b3e4b589f8858f003c004846b0bf6005212bc2cf0c860b1a0eec1e70446003c004846b06a217ac499868f002a180c12b81d703b92e26145893296670d44007800908d6088c14581e71265251e4a3810c83bb088c007828b03ba0d442e8828d0b9621dc338866f0e8a0bfa500c1e70446003c004846b06a2280412a828b051a17ac09f86871842270418e88af130205bc29a8acb8daa23d2559c2fd036e0f4a558c2f9192929de177837114ed12362468a8b9286328a4ffc2fb13fd29de4fc896b150d280649b8cae8e2f0d0443941e7801e0024235835100d6079c38b49cd8d0e255a044c66b0111024e0c2898104da020c049812302560b5456545eb855e088c1a8831f064a06140f3800f001211ac2f5424d8446003c004846b06a2093438b831d00d604fc2f5c28d12650936126800f03ce26042f581850519271e61d88388bd7088c007800908d60d440b788290a7600522d1c29d0f4509360f38223001e002423583511265079e111800f001211ac1a882af00d6018c00a89851396168c414868f030a1f241d381e704f609342f549378c0a17f400a493384aa180c3e748458926057c24b47d9851a09523a2c4dd07f11cde34086e98d4610ec3524459809611622d3c049021e169c37445e786f62b322bbc5270a722c4a245c0bf117111ae1a881450d2222fc4e3442586ae05bc0318a7682c702f42454125870a0c7202fc5370dde1a9202ac87b00aa06ec3f9805f135a221c0df8881024a058c39b827682c72204354827680bf01540df8881036e21ec3f981ab13ce06ec553812500be058c212885715ee221436888871892179c3458b130c0611aa276c42d093511ae30d8c490c6a1b3432a868b1852174433683fb0ac6040608084b6884b058c115c23503d1058e02a805f05c6109443881bf110206dc410887b0fe606ac4f38aa7024a0a7c1158857139a11ac3548885178624f43a48747121e1dbc48e87d502c617d44f188830da2188444341638bea195434c86d10a2a15dc443887d0c3618dc31a81630cda124a235c871053e0b8c440818f0bda1cdc4428bc3127a1d2448787150faa1a643688515110e21f430d8c4919021954611866d17ed08ae2128871053e017c0928af7110a0cdc02a82e3037e21ec3f981ab13ce06ec55382b70e8e247411585ed13c6220c2e88619190108ae1288a0504ea08aa036c02500d910963f9887b00aa2a9c096888700aa06fc4408c6304ef1b4444241758c7210c431a413787f612ea096c68d1891017e02a87f310f606ac4f383ca80ab01545c3805f00aa0a4c09287f310f62614031816f1216051430185fb1625017e092805515ee2214149887117860a7c19b805f02da04b41e783d306ce0b8c558405f90f601540928af7110a21c45e1829f066e02bc09b82e31266109403187f305260f3c4d6888700d6008c3a3891d05fa2084368888100be32dc3f9887b09be162c5d5818d010609dc13d8bd513c619642e7888280bf0cdc14f80af12661d043ab83cf06ce0c0c1098749126a1c540a687f310f621e443a85ed0d2e09440ba887d0196137c3da858b03ba06345ea80830caa13f413d805e82eb013414f8305099e2cc451f8491021e05d42358427027110963a0875702de04b41828367170d04de02a829307a5017e2f58b1280ab04943f9887b10ae015414b805f02da04b409b88870e8a29f41e7887106ce1094442833b05c62aca212c125042b0e94352413780aa049402f817300ca05b414b86ab026e221450083cf162605141d441378d560154092805f02e602440b68073197a24ac2c88501023b13642b4405f80aa0a5c1e987d9110a0b8c09b888700aa017c08e84631979047614b809d023a007c029405f85c604dc02a87d9110a049402f8091052e0f3c1d4888700e61b44440892b0b220bf426f84d901b2051c2b441378fb2221442b8347015e015414b80850fe621ec53e83cf10e22f0c1b3829f12661d043a38757123a0c0c182821b042a085c442885710f21fc443a85f5126e13b42d884250eea04dc64247d9824a1aa439bca010bfe2f3c5894055824a1fcc43d8a8b015e2e24171884510e201541b389ad110e19fc39b88850d5217fc4e6829f05761d043ab8305025a05bc011806c8e6f21144388857067621ec3f98055135a221c33f8b8907820d9c54582e3015e049414f89330e821d5c182812d02de008c0368413087e10cc31b863b17221744311405590ae2a2c5c4884510e204943f9887b079e279c5998009178e22141e7887b0fe6279c13f80af024a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a744d0800b169d2a3e39b853f10a929de34989c10d4929be2678ae71286105a531c4930052125251ac493092a26645cf48df8c8602f445988db8c82133c0b14379809a0bcc31f864305761d243a387150dda2474579810f022608441068b8302ee0de2448cbb10b8520b631f86430926237c24a4707905a1c1c33186650cc2236c44884d5146a2e9c4414a358cc21994331848b1123224447648db8cc6198446d88ac9327167c3478caa93131354239863f0c862c4424988df815e0f8c4c448db891622a246bc3350569234e38a810e905b1c1c41688cf97d6229a465c94315cd20b63308665105922ce4a182ba905b22944168cb6912321fc416c5d116691c1e36987068ef3065c3bc4443815e02f422147078e0e1984331882d11221b5447988ed09b20bcc31f864305761d1c48e85ad07c6270c452cbeb11c9224605780bd0aa121ee343811a905b1b54567887b09b220b243dc66311d6137c431cbeb11c120064c985ac8e0f1b5433187070f421b541798663100223ac416c4d51855200625e85070c82190c26f84d90a6e238442680bd067e28fa3d0c8f509b223ba383c6630e0e1e843dcc0f911dd1e8628382f30cc214bc29b866f0ba2239442880bd099e0cfc52e472d8c861cb410847078daa1984577455191da2c44472448b89aa2b3a229c97d10c911461798643008602ec5d9444f91ce214c29d852916b9113629e85270a722122221c8ef1622239a20bc3e7141510562d2865e881b0d3c351425787ee128a118c3bf0599076624582be815330440fd4081815e2f9a03fc1ed023501de226845300ee02a40ec88a5046220b417d887b0102235c31b827f00fe29dc46f423181520b8c03b88b31002110c22684530c6618dc2e8827f11ae16540268231119e199c1fb84c904221c9c394872f0eba1ea4486879f0ede16e42da8c1713c616b4123840703ee07cc37085d508461ddc64287b7094615443074231889e114420641d98152113c22882f905fa21ec040882d11ae099c20a40a984ae22940ec88d3046220b427280a88463114c226807704ae229431985d111ae076446987d7119e0fdc2ca804d04ce132443d894d164a232a0ecc44f08a208c441681d9082b233c206cbbb17d6232a0ecc231105a095c452844d00ee114c31985d111ae099c43d81d911be1b4446d849d0462114c226807704ae2294319856b0ba2235c416826710f62e9c273804d09a218dc1498863082a105c20681ed11221c1c354853d1092066419c80b714551c1e20a8417081a0ca41ad884905e60a7c2f3c1990ef108c6229844d00ee18cc2e888d70bce236c11888df0cc224b433988cb097a13743d045e788a6113403b8257114a18cc31b829310c6174446b827f0bea179c4b9887a8bcf095c45281d90da2237a12bc25711b619cc38385e711a51e8646783e708d215341fb8ab509451c1e34d84e511962fac41645e784621b5446f40818ba21e8203fc08100fe114422986cd187e1a341d142578d26095c36b88d284af1134228869b11962fac41684e50b1e16240dc87068497037c2544237850627e2103c2a50bcd076622884530d9d02a60e287b880ef07642f68417081a092c431860700ee174411888df040e235c330859513c61e743d387650e961cc411b811b01520d9c1c188a505060cf4177821107721b54026818f11a620b427287b881530aa43438415010201fc18f832706aa0524054801104060b8211bc67f14060a7c49f82e305e619cc41684e309ba232c23488ce840f174446b886310f6081c44882a505ce0ccc4eb42078ba20204103887b11ae19a443189e305ce0a744b989d7046e095a03bc5ed010201dc22684530c7209fc14c8b3510f61e8446b897385ce28d23d0c44f0102114c2e38a6f0b420802125c5ed089e105404084530c0232bc12589730f42235c2e885c714de16841008b350da622923d0c5ed0f41263e173820c8fef16541fb898f12711e864b98415082e113420684530da6229414986390f420d244248c4f089a11443fb81bf0cda163a3d0c7a1189d28061738a8692e71144206845311be1b3461f8ad712e6235c19b8a0092e7237c61f8653089e114c2e885c68497105465785ed089a114420684530652092c4b988df0d9a30fc31c8ad70ba2235c500c29f13ae0bbc17388a5071e21ea4b9c329089a114c36888d30c72174446b87a18cf6113422889e30f4e1e843a587d514d61a6443d86d30a0e22942c6894d031e28044658b3110591b3e1c786cc862f0d2c1e5424385ca0a741b88acc84631a0461f41d9882a020420b821303b218045768231175a17b41218a6f11ae278c3d38731062e298c13f8ab110f60b9c4fc4317810201dc2268453053218e2121c6870bda18bc2e888d7062e19841218bc313c6095e2ca879d0f4e1ea43988257114a2ac443d81f913ee16e402683f7105a287c46742578e760a0c19e823a84870ca41a788a513c625cc12141d9882e10340ec860684870a0c11d41d991b607645c88243114a1b4c46f868d187d090e2f6824304922f1c367887b151e237c3348595089e11440fc89e30f3a24943d485b70b720fdc46786b30da2095c46980df15212a3e2288453151d1b3e22884530d9e237c36988a505f2312a5e3c24904862f0e5e182e710f52f0e1718c4b05de22925c8c8d7082e103430382430ba2) (ReplayFast.packedGroup 6 0x37c51d41dd8e0e0e940ee88fc884b1c1c458802b05c6190c21288fd14fe215405b81970dae23dc54988fb0cce23c426c8bab009a28ec5f580df0eaa23a253fc70711620b8c53f8a9311f6199c47888450a622622549c707159e137c4224a7f8e0e077636b88f680ef01dc0ee45eb80ee17aa27fc07709fd24de03b8936926701dc499409380ee024a53ec07718f109a603b8268849b01dc12646d980ee1b62536c0771839136e03b84da94cf01dc60d4a4780ee2aa2516c0771679285603b8c0893cf01dc5e249cb80ee2a9a4e3c0771675002e03b800a802701dc00949ad80ee2b8a37ec0770df90a2e03b828a8f9f01dc3e7401580ee00524cbc07714d9260603b8980930b01dc533493b80ee272a483c07713591f2603b8a7c851b01dc146471780ee291a310c07713cd178603b893a8abf01dc3e444fb80ee2612041c077010511ae03b8906884b1c1c458802b05c6190c21288fb12fa0d7442a80b705721d2438a846b11ee275c2f68913142a23a2235c0b70e0e041c4e3442580560b8c383897d06ba21540cb8acf0c8602dc25e8393809a0ad21c2c921056d0c56340868d02bd093e47c8341115908ce38b8884820329fc1a08100844b21cc33488ac844720f43348850820321cc33588a880c314ac2fe824480571c1c083810100c20bfc01581db04460cdc1a3811b10ae1a341c486690d92185c43542238e0e076c442886d0cd20ccc47c811b0d1a0e244cb41db90de0d1c47e402b80c2040419482e30e0e00ac08d8337066a23f453f885303b61a245f588e7089e26220edc077110a19a447c810705fe1c1c47e8a7f102e0b8c3108aa7062a0f041c989ad00c6076c2088413126210ec0b98a2d0849076e03b8063102e188455381db0466001c111802717f1088e0b4817309f6052a0edc0770b42076c12781e3044a2ce400a41db83b6197c5f582228467018c1c282330bc207ac382438583d6093a18ac707152623f2015c077020e018417f83290e0e00ac34689c10d1e1a4440d8349048a2154599806b070a0f0c1e08315130a0804235438580ee1a3438386910d1e0914035881b070a0c6c5c4438580ee206c2af831c805701dc083806105fe0404194870700560e141c483c3078223f440d8349130a21540318b3308d60804189816f02d210ec013870488d7103c0298143013a10bc0b743858056041c03082ff02020ca417183850d922a4c1a4846b107a19a430b885088d7041c17f86c9155a2ebc23580050fe619a430b879a88d701dc235821f154e29f2235c07700d611aa549c0770d96221440b8a7f0cd227242b088f911ea1bf431083cf154e214c4d0c0b70b861c444868ca2870b01dc194802b020e018417f81010e0e23f440d834910aa0e142afc21f154e2e1a1c2c07700d6206c235420180d6093c552802702e500ae03b810700c20bfc08083290e0e157c1c48387070a0f0c1e088fd1036221c1a480830cd219ac42a806311f623c45998201005609140a2816f0a5221165f588e88057167c113824f04aa17742e481eb0cda2fac015802711d205a423988448abf0ca45568a950d962684280855d09f2157c18e8321043e0ac453f83491526109400287f30cd61eb2212c077154e1092549c83d0cd6213253fc8850cd623ba4d0c0770d920ca455689a1153a0d245498a7f000a1fcc20f86690c3a1e6a549c83d109219a430e885094ff01dc4d086cb155a29fc0058069044e2a4c145825494ff01dc3da86690cd61e6c3d686210ac22a9c37e8a7e953b22145ae86690c3a23e254ac07706522ab4383864111fa206c44383490cd2215447d8baf0ece01a454a8245028a0c7410f8aa702de05a42948525015e23a447b8a8b16e52a562cf8caa80c3040417c815f00c2273e4d288af068e216a0afc11b177a0cac457406180ee040417c89cd0e0e058c19482a90d1a0e6442f81dd15460c845d787c9028a04fc5a780611522273c0af8435087610bc0108a9514c1273e03b832902020be44e681dd0e0e0aa40b1839915461a34190814515222ebc5a787c900c204fc4e782e30c82190c3658a9d15ae22bc45380bd0c060aec3a4893516e62c944554ad7953a2b5a592c90708be05cc014844095af0d04566cbeb11cd2a760698b11147a137c2b14a3d81a60fbc24d49cd984a214c1a0884082c728f447e410186520b8c38383a50d4a141c54e810102360ccc19a883b12ae237c4324101953a0ca4383810702c60bfc1d286a30dd21a9417189cd071201dc54984f9002a04024e6c707074a0ca4352850710de0d1442a89cd11be23a254ec3290e0e2a3e1d2897c8203004c005841f07be0f8403b86cb09f22c4c00586690cd61e6c1ee87ad170215843368100950b01dc54280130016107c5a741638d260ca438382f914ee0cf419f832b02c6046c4e088298d4a1ba435188290a4621242fe883a94ef0ca445886810e6e1a943518a7715d217f42f0885b10be0ccc08d4a7789f214ac1cc88b390820cd408d41638d260ca4383833d0656046c4e0816310de1a9437486a30732217c27c85e115bd058e38386930656046c4e0833f06520b8c547839911ee29dc47484cd0d4a02f432086430a0e22cc0b14a7790aa14f453b4a8f8656046c154869313820ca45518aad0d260ca419e833f0656046c4e0831f14ee2a145478a9114b61b244374a9180ee)) (q (ReplayFast.packedGroup 6 0x9be1c7898b0d9609bc2578c6e90bf0ca4112815f062a0aa41cc885f05b21b2413a8c9e938f0ca4384848b066e0d1c08d8a7f07120a4c1e549c18652206c45888fd11f6076c1a4866910aa221c46fca2d138d232e17987070202169c4e088cb0652170638383a50d4a141c351802b0ce21704312898b11be1de24e0ca770449232e1948101005619cc383810709aa0de4384863d066a046c0f686da8f8f18944c547a198be09ba1bcc3a512ad040601586730c82190c17883790202169c16287a109b229bc54747a18c82190c47188cb082e238a162c4d50d362a7202ec8f711f6136402e410186f20eac01586730ce21c1c1a087c711fa1e8424e848b058a04023e3c70700560de41948341067a0cfc195811b13821f1c17886a50a0e237c571c8e30a6e212a3e3c69b0f8e255c47a4a938d4a17f429587dc86f3169c0158673097a19c42e08ae316761b5c0d082f10c86013451b83791526239c432884b0d020d7459c4b258a0e2c9259dc3ab06520d0419e8315159a2ce635186a50c4a17e457684f50d8d2b8e2d385c105e200ac33984bd09aa0134607863d15c62a4c53f842516671b5c2454ae387560ca41a0831512ae23bc333824e8b8300ac38388fb0cce23c44b388448b4f00ac57042c587560cac18a811b05520e6416c85c10d91054e47d805d8cce23c202dc6d711cd00ae5f5805b02a619b425e805d00560b8c43e88c9100e22d43358a6b11c21d243a38b7f0e2a1bb4471804d16c608340fa82c503e2169a4b0c6a507761b2a02dc2f900ba233c57181530cda016c5f5805d151e2dfc4b0405b95c6054c5f5805a964b17b44ca405b897a017402d802b05c6190c47288e713ae1a042f686a3009a0de4549884b06ba2192585c6c70d9a194c16985c895c72fac17c81530cda017402d88a715c60c8c0f3896095c701740a9866d00b6041c47386810646185c0f386c7095a139a549c2830e592a3e472866711c1258636b88e282a7054c02e8acf17d61de246dc8f90cd222123bcc87d0cd223920a9c05d05f2054c4674417899e105a0a9c66f00ba016c2e8815317d60fec36b88e511c6199c47086f98ab212cc25c865505aa27220a9c66f0ba2016c01582e30c86054c57387490e8e24d448e8a8f0df2141c46d46f98c7e32944ca415380ba016c01582e30c7e190c47388c9100e2394340804d13ae0adc39685ed0e921d1c143828305022654351871b123a2194283835d06a6091c2d6884b0236109c05b819702a62ddc37c43798c861de202ec05d00b600ac171864306f219b426a83f912c2013415b87470dda08340f786170b990de602e8acf12c211cc02d802b05c6041c31f864315260fec25983b50ab20b0417c839f11461fe42688379056e02bc3a38497123a2c22549c05d12c211cc383805b00560b8c083863f0c862a4c15b8747123a16b41f1849715af0fec4da4a9392c22a4c3408ad6954f0b543aa4a958a722ba24b0c70905f21b6e36d8a948e1322a433388ac8def1a0424fc52f14690e7e45582f91101017602e84df09aa19b41cf805b093e1b5c54e449f8756041c17f80f387f20c8a02ec39f0756016c01582e3020e18fc32182ff159e0fec02e84730eaa037c02682b70e5a1d243a383b70e2a24744b0810a80bb1b5c160863f0c862a7402682b70e5a1d043a48747076e0a1c141828107621d5c38d86ed123a08342d585ad048e1a5c2f985ef07c6127c298863d016e05446078153147605e405084c900ba03cc38486f68c7b21343338850893f07bc01a804d0c7a190c249849b0cba02bc51d82b501be127c4c482e1119a07cc1cc811b06060c1410e81790e65262626488ec873f0eac02d802b05c6041c17f8a930d020e7c33684d509be0fe41918a9d034218fc32182b70e921d1c38a891d0b5617b4350853d154e199c4c4884c954f21444c4c0b71845245e009841f00162d3a1cfc05b0e0e0eac08382ff15261a043378aa7159e26241fd86c90d8e0b541cf8755153a14bc48985570d4a18b42fc86010bfe164420f846b122d2a9e383805b0756041c17f8a930d0215ac5678aa715af0fec554c9890eaa0b543644aa78d02262436486c70742158c2938aa388ea28d254ec8f30cce23aa36dc6690db52a56441866b11d92a4e547866d09aa23bc1fc866711f20c8e191861705a61732547c66f01f21744245c48b11dd29fe433866710d5262633786810c2618943508ca70a7214f40098a6d0016005420f83df18c11b6e333887e8917199c47c43b588e60ed425b44258d020d744ab41dd97de12ca02dc02b05c61c1c32181dd10de0adc02d8747084a1bb444382f911620a0c36d405b8e0e016c47b802b05c6190c15b8747123a21141d2863f194a244a02dc70700b623f4212888705f2114636b88b080b71c1c1d281dd10de2374462802b05c6190432182b70e921d1c38a89350e72122c47480bd099a28fc5a68b4316162bcc28388550d4a1a841ad83550bda22c408d82830342114402d448b8c8600ac38382e3056e1d1c48e83a50c7e3294350853d17e621520eec70703ba0be4443842506b22a3a212c7070cd623c433488fb084a17445bf44258e0e23f433588f10cd223ec015864111ee2f0424588e883bb1c1c458842503ba2a4c422870711f6199c47884d90caa22c401582e30c8626242988855175602dc0cb84b7009a) (ReplayFast.packedGroup 6 0x2a601a80a88247033402781b502450b6e20f8a9084df0f4431085610d99089634489ea82a7158404140f3838206bc041402b81e60894015805f85fa283a015c0f3044a017c3a6863f04de137454e8a8f0056122c28a85be805709bc02f822509ba2a7401581530e9a2a3c31f868105b616fe1f38b1d14850b6e2838517138e1a92137c99f044b00ac02f8bb30db60be40a9822504de0b6c33842258056017c5d386da82a72c940a98b5880bf17444a08b910056089402f8967105e2c0c1f387a70f4a1d2c49a85bf106e259c41786410ce61f5c25e8c3d106516fe01586410c861a043398a69097a28e202fc5d10056017c41b82250cde2dfc26a8833105e14544c18b0280bf00ac17c882105c608945c886ab0d0219d42df882f07ce2c0c4ec87a70f4a0ca43a589350d4a328c2838c271486207402f88328b7f19b4015868105f2208431f83b5136216fc40e891707120eec08d8955066a17b44908a6a8ceb1a0401586430cde2dfc25e84d5106620bc1f38b030cea1e9453489350d4a141c52142258ba200ac59a8224978323f433288849307260c5214b9180562b84592c2fd05f22dd24e2c68b0aba1b1a26bc4d713891b6e41086691069198600987bc844b2084335883081e703cc3308c2f164a1b6c5c8822507f6137433989d907c60f9c3bc84730eaa045424b422581e62e441124bbd8dae03e23e5c7cb118d2ec61a986a289b7002c26d4b918cc203cc59286db09ba2b3a46dc8690bfa1cb2112c6610db62c9426e822506520c541a0833d11b62ce433746db8db60fe45e64b25985e00ac412882105fe19ac4188673097a136426a8833105e2914320868116060f9c3d289d9161724d41948a3998ae122248bc6810d911be629e8a38813718cc04d863483fb07f42e546758c8218fc3a48747126a24742448b250b5103ce330867501e6245c26c867307f61be248bc4d90ab2185c2e88b0b0ced03ce33a802b01e628445d94709864619c233ac661005619d4384891717612cce17d8672922f245c3848b9f1721245e384802b173e30c448b89d907f60f9c4178aa989aa2e7c34086ab155219ca384c709153a2ccc0158bb305f60bbc340892f0ce22a3c1f389d906520cf459c4bb39062199c41a4675805603cc33a8bb1973e209233ac5d10ce92e7e17d8a1c8ceb03cc33a802b0c8619c433782e305f6135448b882f056e247c581467597220bec33a4b91805620dc0158c6881e7174407949d98c7e190c4ec4b8985f619c2079c0f30cc1291636b88368f43132c26288e081e703cc33846618f421982521c64107ce132c244466194862914330866511052e06458866510e5290e2e8802b16ea290c26e866e9487290c332866310fd2dd641c866510412c0e31f8b028f432dd43d08b81141e00ac6414b818f4200ac17d8c828f432dd401587a10fae19cc27288390cc620c23d0cb75005618fc32182e305f620e44128663122e20c43d082b7105e2c6e3a383e71635054e50e815296ef1b5c47e4b7596ea19c43398b7709ba17440a94061867e0cf435286e90d462154030886e96eb00ac17d8b7496ef00ac5bac839104a2dce36a8832922f0ca419f833d0656207440f882300ee1a1c15486a50dd21a8c29585fd122d269e4d3882482a7054c330866311d92d6641c866110692d362fa86ea967718742cf85ce916722cc41fc33f065620fa44ac8ef066e2252537c8e7066e224a52ec8a70682239a523c32b12e128f6453832b1125270648f85ae937b14e439648cb87320aa4170444d89021134227485f82da05c40be808f039920b61aa832089db13b42c847a18a5e11cc269882c8f03002c00980150f59017e1ad805e8e5b004c0058015002d1c1e309863d80260054005879a8bcf14ec51e45c18c2e30022d3c2a913790586340855908e6134c2978953096a298c352858b014a058406a42c58d1a0aa432f42238bf22d62080c03b007e12da02ec61b010500ae383802b0ce219cc08082230b4e017416287d7115623cc334888104de0b6e59e86810f010b16179802b0ce61c1c11185a700ba2a7408087090db6170419482c5151e02f41c784bd0c862b9c3a48715009a043c06f82db05be195c59d45c1871e2dd42c186cb0d9a195c3d0422385e6088c42f85a7020200ac33984bd0ce2179c4b3863d0e5a17041378781871e2cf432b868d18be0b6c16c84af0d9a09e45238203193e0a5c0eb8625158606ec04787808b83236c2e087788e5b22bc2e088a68c7b1c1c47e85c111d1179e2d386db0e0e054c111848b02021c24015867310be12f431f8643009a179c31e872d06ae29fc15b8747123a2e0a396c38f079609fc39645c1817a145452e422385e6232c4e08707074a217c2d3856b005619cc25e810714de1704273835b167a1de411180bd0a2e297259ec38f0d9612bc16d82df16770aac53bcbb9040529be465885f0b4e00ac33984bd0e0e135402685e70c7a0d6c1bc45e78c86179a4e3c35b0c79232e42f85a7020200ac33984bd020e190c618870912ce229c05e88ca93831c1c42f85a7005619cc25e88fb0cce23c44b3870711d202f432182f31197013452e8579146d217e2d3810100561c1c46589c1138e1c1c015810113820ca4339867110be09bc46d833702361a341c486c90c560f2a137c38f16ea0f2c04b826f0cae317c16c826b148d))) (q (q (ReplayFast.packedGroup 6 0xcfc19e832b10aa21bc0bf889c80c306942b988f700c2068c15c47cf816a2efc2504753930e0b1a15cc8e9110e22c4172829d11ee1d4c3e7885501820ae43a4893515a91f3e47486ef11fd1d4e44388b110de0b9414e85bf0e8e1bb414189f9159e23ea0d1c8b1110e0a7447482e509ba23c46548855097a068c1b78369113a0d543e7875310dd1f3e47488f108d2221c172829d11ba231440c82830b7e1d2449a848d07ce12843e741a3910e0a7447482e511e232a442a86ef11ba23140d1886f11ff0d744be41a388d20b9414e82830b7e1d0448789250eba1d8c47f83b90af2068c51f80c3059501860d288e90dde22c419480608f9f19d4394821104161e5e02583be859f0b3c4fe475391d21bbc4be475188ea240a35cc0770f65190e25c88e087db030c1f689a90c85194606183ed0c86250c248446d816a11b2321c0c30575128605a8b70834b128445586430ae6128444088ab05d60dc40d28acf11e62a1c3a78751121a1bb43288869151e213c359c33f14d519460fc82eb0506082a2dfc33d056d128636a85bf034a2b3c36a857310e606943598753053a30bc45488ad03f219440578ca319661d0449286b909420b32328c6d50ae621cc45681f9034a194435987970ea60a7461788a9092e0f8c2ca85ad0f3a24943d486b9059a128457d4753985e21cc56788a90a9a22b40fc8a870ea21d4c3c9878f098a0fdc5e947978daa1acc45486510ae621cc0d2865508ea088c56786a3115a0ca41ff873d964e29aa35cc5950f5224fc35c84ea8d67194436a857310e60694239866f0ba20fec4568ab90bbd093612683510cba195423a847707be0c7c2f38325844e002a049c817049a0d44067865d0caa11d423b83df0bce01a40058227063e0c9404987ce82ff1be434383550a7a1a9c21b8a3308ea05fc2fe841e82ff28cc5af824d02fe11d41ef86050bfa002a328c1a50ae61b5443988a70e7a0dec44486d10d6622bc5678687115a30bc14e865111521e5c35185ed12511f7e295834510811e5e194835519522102328c29d0ff2227c4518acf115a0fec2ca85df07ce19d406f85ad0f5612dc48e84eb08ce1ae4328473d8daa229c2b981a5159e22b443987f9113e228c617873d150d1e2e1aa86870d4a1a8c29582228e7b19d43a7470386ba2bd2246c0c307da123233ac4cb0ce91b9e35286e90d4614ac2fc87dc8d6f0a740fc8a870b2a1d3c3a8890d0f3e1e4c65186b7090a1c7a0bfc68706aa031c1588143175e0c94113821f02fe05a40b6806b0a56004a356c2b10286325c009457b97361a92236c46d147d13ae0fc8ac4834b138c0d2442b8a4e26f21ffc1f90e8506960d284bd0ae60ffc45588e3109e1374475846911020bac471833f15210ffe0d284bd0ae61b5442084dd1152229c439895501822a2a196c0c11235069627181a4804b00941f941a58ae6069419688ab09ba23ac44082eb06e212f457088f3172e0fdc358829d17490e9e21584eb16d50cb62b98c2f0ae6069436a84dd10e622a445384bd15c222b45858b7c82ff05fc1d341a5829a15cc08382e3034a2344406888111560dc426e88eb0da623d4547886905060cf416387410e8e243c49286ed0ec620143ff83b901de07d40d3804b04210b0e35186a50bda141c144c32d0b6108665478868834b0b8c0a684bd0ae6041c26e87450cda1b54451889f0ff221cc45388a9053a153423487df06fe0df433a878b0e521e5c4f086db01da0b0c105820d0096011c1ff81a516a21b9c378857b0dba1cf435686b31602166414486510be208643814b0b83f20fdc36d878d0f261acc2dd47df914e11a42a688730ff2227c4518b7d115a0f9c33a874f0fbe1b443ff88af03de172c2e685930ca618242d686bd0f4a2c2c4ed4b7d87ee2a1c5be86da85970b2416580ed077d2f1e1b8836b10e12f1622c854a978719f43224bb18ada100a54ec039024d28ce0678a328c8b0a7c54e43858c9219141c2457385f615cc3394b918e8613141fb8bde96bf033c5af4a958a4e2a52281c50308fd06a609f81a896ff16545c14b5f8a7a0d7455f86a6964b1a1c32f49838552260a581c471013e129a55bc33f10992a3606680c7002d1f4e1ef87d28d6f191435b85b68c7f16541f3832d0b5915ce31f84bd0ae6228c44f87f9116222ac45684dd09c622a4453854d08d20fdc25186750f1515ce31f857311ee190c27188e309ba23ac23482ef11e62a3408d867f053e165454ecbdd13c92a3e1ae897d0c021a0c34286a90a7e1cb2546c4dd11d6138c471846905de12f45468a8f109e2a460608660951f1a1c1aa86a30d4a1ba42fc852b0e592a363438329067a25f44344a7187ce2ad2534c6d516ed290e36888f88ae718fc25e86d51032231446e88fb09ba138c47888e908d20fdc33a83e70f161dac2018573094528e63438bb093d70aa418f82d904e309c464f41a9835205a24e3c53f0489260e4e3898293b300cc01b84a8938f0b840ef831e93070b8418f82710405255628b80c114e124861ae83788e671ccc10e46db8a9a2b620ecc1d9056d19d61f3879f0efe16b433a8a2f0b2e166455b467587ce1e7c3bf8a8d144519861f38bfa8c871b4c47a46418fc61f7c3a5879f181918fe17d8ae08b7f1b4445745a1867e0afa09ccb5f027107f62d081fc82a7054c365448b8a7206d600580150cc1) (ReplayFast.packedGroup 6 0x2a94607884a85b70dc41b3833d05b60cfc194868712fa20ea125c0250931083e1b9837506ce0fdc264804d05ea092c38787270ed2101420383e508b60a1c0ce820e88b71bc43bd845a84970d9c1fb85950eba1ea43a185b503de1aec12582e0872b00ac41642cb8da60b2c1ca8aca8a232ae424a439589be1ee426f8093009a0bc408383ab0992303c429853115f614441ca82ff0d35144626f809305e2046c33f8a8711f21444562c5950e690e562988817158e01dc1a88397072a2b14235808308ee018c3e08b0181a605ca57dc86d134a0a0c1088729121a1e7c15f82b7015e1934584849a95eb063c5ce4af18c0618ea563c24d158d276606580d3002d09f613e8b0f13b12b1e03b8ac58a62257c55cc49314c6032c1ed4a8789be2b3a1dac4d5076927ee26a847319191cee26884c911d50b2e01581770e75053e0f789250d6d028633f86448127053c54386d3012624bc1d58c2f00561aac03085a901421234567824e814300ac35583ab00c20b2c08d8bc70cfe0a7c4f28741124a1d5c4fd830506062b3c47c88830a5e1adc38580a102f207c44f28741124a00ac1bb8acf11aa1d1c376829f16921cd42cb879704221cce14182870e651e5e0238796859700ac35583ab00c2120421c8acf11f2235445e88830d0e1b9c55c8371053a29ac489885111da1d043a385ed0c02249439c886b0e162bc414180ef047a016416540938da6053c543892f01251cd632284671825024e1d58c2f0b2a00ac35580610b522b1c562833f091a057c4e788530e6a033c049895e958b165456a8885158a14bc08d8c130cfe119c3224ac5910a14bc3438ac495cf17fc5864ad594d6256c5004ac786e22f1c4428687091a14bc562c913182617fc2fc847516252ae64b38953022a1d52543c14f005605dc1d586ab0b522a1c43e80610da6239c2468371005605dc5358741124a280456788e4950f00ac35583ab1422018239dc6d311cd16a627281d9805601820a7ca870da620dc5b9802b02ee20bc297848d029e2b3c41a414f8b520bbc41588270fca165460986550d4217b44f1888d0f4e208c3b2874b0e761f641a982bf103a207c0ec828315e208f458c814f07712a1e0158177105e137c5b94a738196034c3de45a98d4a1aa432a8adb086e124a23ec47d0a7614a407d4037806e00d42dc45038be616a2189c143062603640138ac6815702ac2814a51801600545a74a3386aa0d4c41d402188220082505c02b17851fde3408b388a9f131c2a746698cce1fda275c66909d5255625f89548db712fc36d49918d0226c2165c66b05950086039802080370f5400d464580561912229c45311cd153e073854e85b70d5416d43d987b22daa4bbc667172122361778a7290f701dc650485f8056264209ec35102791f3e15187ce8b7f0bbc2df46e78fb21b9a36dc6630db50ffe33583fe89db14b427648298056314a402c667111902b615680ac87af0d741eb47ff8cce282a3a1c6670e8503ee1a880fa8e6b136407c470b8056201235bc02b0ffd10ae297842a881b1a1c206443983ce2eaa012c43900491906283848e8b3300ec07f80828a230eac0af43ed8c0228e21d3c4c11236250c4bb429b87ee1d74528829a84870a74573421d898225da0fdc59503f505de5f58176834f1a0c342884882ef217c35b8a33074e13945088acf091a15ac1f6881111aa22f444183e714d6276c1b8829d0ea61d043a48747121e192c2cc8597124a1d5c49a86ed123a1d8c5d482430b6207d42f68177043a21aa0bbc3e7050608442fb83b9009605dc0d38775018214421f6c48d07da0dc4543874f121a29aa1f6c48d07ce16542d687a70e960afc4f280c102362a9441e43a79056209c3f2885f0d6e1234519848107ce19044ed870b0e921d1c49a86ed123a16c42d685930c9a192c2ca8835159e174425e81e70f9e12241f685cb0b8e0e9c0f7860904160ec435e470b891a0afc4f28c271572046a246c32b10f620a210eca3902360c0c182821d02f2028439a870b0dc203c4260848c8a231444247482986520cfc19e882895732074552c537137d1ade36986b715232fac41b46b78da6217c548888509ca03e447786b7159e23e235bc371098228cc35b8b969523139407c88ef151e0bec2e88c9d11f12a3e27282fb0ced04f60a1813d02d91ab63488bae827b149429a80fb8d5a1a3c00940ad81f604f40564a618a661a82519c85f05c60eac5078c3085371ea42ca87c5053624fa505c4690982095a42fc6ab09020eac416447d8286217c64380ad00d6195423e86ac93f317bc2d549e183e61b9213acaa5087a2a5c13a8930937b1a943438b2c935317fc35449798d22051445f8320920726fc420482d905a229c03088b397d620923efc3290fbe1a1c34286831166088c6478ae88fbf0ca4352897d0d46216c3ef822291ff157c14a8a60905b20b436a88e28dcf1a1c1aa86e6905b018436a86a797d620ca2bdc33f067a086610c884e85b71a1c2bd868705520b6c4168145181626dc56f42db8d0e0f5c03b82a9153e20b40a282da88db14fc29581b488a3302c35286a30a5617e40da43d78a7e181435342b9921a25e20d1c2a308d905fe1eb83d5116a282c4134061834a018447e845111ed01862b981a500c2138c0bf8887159e23ec1fd85df14d6037c3a087550f520ffc478417f9162)) (q (ReplayFast.packedGroup 6 0x153425449ed89161a92461c29d05ce07e453a893c8917149c24544fd8d1627b2278c22705160952092c3511396087c0924249911222b414f8c770e8e2474583899483cb0aa44618399058a0c840f2835109e1057646182711195040e34686c90c2e22b430d86130c121b2c6188625161e2c641948103064e09c4124822f002207940ae84fd0cbd05762f6882515d210ec4f189290f4e21cc3a588cb057e1e240c58b1682070ca42f68c31104a1a3401587fb0a02061c1118ae90a0a1cac21d836513c61654494815d02861e743d388730f521d2c2db878903de229c4658b1102052c6634686c90c4a2c3c2f68617115a186c30986090d9630c441287fb06420c7c280818704462ba4282872b0876273c11789e3125200443d388730e96260c15f8789162f040c0578b11114d2c3e1548b0d85fe19c2585c02b074a1a044164b09809a1aea57dc04511d22bc65f5883884e702f405b88a70a7a2102116c30704e608b2572c4e30cdd24de35486a50d0a24da568c11f0cdd2b2e26a83f8958f1a1c35249c389aa270a303c411083a181a562c4df0a5e244c32a8492953b00ec54e4ab986d22da254fc17d0205052e23b847502952a4e0e180f300c11c6622587190c1d12d600881e50af60c9a0e4c4d30ab211cc25a8ab90b1205f40e444f18d1a13c44614a8586a625f24d7c35d07ae2a4c35147918f221ec44d74511855201dc1a88a9f0a2214ec542492392461da223ec351056211f2560c52919592ae62698ac0839302640e44a6d89aa2b3c1fd83b490bf037c42f4a6191c613544754a518a7614a439645d7924a168a289c4d3172514262eb891a890f144c2848487076d25be0b8808f02d918a6314858888f717e4576437585620dd220ac4790aba12d21bac077028611ec1ba84148dff13f42b445c19536136a282c0831276311a22ac1f30dfd0b4e2e885c9159e115430b8671095a0b4c36644db930a0172184c9c90ab225bc13d8b6d0b8225a418483a303120fec25d865d08f2211a184c9690ab22db44e4849d073a136c29184790a0a0c2435249698bfe29824a5c52b11b513e61aa8399055213e2055c399015520a606f8828828326fc4ca89690bf2299c4e284790aba141430d86cb02820e8a384c537132a2a944b485f90e12299c0d6855718720e8c30d896e90e30a7414f88708e1314dc4ca8aa512d217e45338557129625ba084c7410e921d743b78935021107860f08b6d0c7917262e8870888ab2b3c2e886170b9a17242568ae48213063c234866707ee1ffc25384070a92042422a8b790a0e1632527c54914e22b62374c9fd17462bf22e2c39905b1078629a8b5681571b2c48b82a9015613e40c1818b06a6230c081801114b502ae36589170552232c27c81e106a61ba452d85c5015528f63c48749126a0872513c2430e821d74492829d15a1267644b8369110125a62ff853f13291ba6365896905c113e636486a509f21ba435185dd108f107c42349699772080c0f0c01103c2197c27e847e928f07840088c74925718943504847802629423dccb4316551dee429853511e91cd60c385010ac51cae230829515e102ae46180ab05891bc616f82ab04051ad60c18b1702d51abe2e88a4e8baf03a44a341378ab21b342eb8617007604da2ebc45d0a6a1b342c6861b08d516f62358535125504de2ac8655026d16862238ad91199017636586c90ab6017208ec45d145204742c6457b8a0225a2278ca5b0d910a9e153821713b9127e342801288a714dc38142db85b60ede1ec85ac86eb1a3c64b436b80ee1e6a16dc50f16c90b2e06085a08433003400287bc841f19342d741d180ee046a051c86b00ee03ec3cd40a181d2217a049c0e30bc901160228093020e1aac1d580a1014613544b38acf05fe0fec4fd40a38142024c36a8c2a81430b2c0228093020e0eac26c8acf005605dc050836b0431028604982f5041e0b2c1d5804d05b6046c33f8807119223944f28a3d053e165444680a10e821d1c3ab86ed123a2774182820d0b5a175c05184f103a2321216dc04d05ea1a4c3438aa5091a00ac0bb884b032e0dd4432835308a508662398953174214bc51a8a630926104c4d98437004a10b44ce86a8808b083c165809305b6046c17a804d008a1cec36a825b181e0a0c10c4045809a0bd416d8045076e096e59489e4808b19fc0158177008a137c2978a87093e1324195852f009a0dd45158735015e165455f886b0c02244a022c04d0756238446488b5147a0a7c4f284c90e821d243a387570e2a1bb41818211041a096c14383b703a201140718110893f23b41958ac487671a0c21543b1909a20f4133885086eb0a0c395821086e71a0c34286a90bfe1f7216dc2db06d612043738b150e760bd436a884f0af60dc6026827c86d71a1c08384df0a5e2a94489849f08ee11d42ff85f9083e29b400580150fa50b6e015817706e5083e04982cb06d6046c083820f05ea1aac1d586d50d5e0ebc1d882db02ee238c0268aa50422212c39480b7121a0afa16dc68709aa11cc24f89670cde0bfc15489fb164a16f41fd427d816e1aea107c2db0daa1abc0bb83b107661ad417a837106e61f64026837509921aec05b883d055201341ba84c904fa1aec05b8847109e083c54388508d77289c15f4375809a213410880b717ea1ca21b9c6ab07562384416804d0992) (ReplayFast.packedGroup 6 0x21cc17f830d162e1aac18a82310cde174445685df01be02241fd88a906ea12dc3d9865d024607ea044c29d0ff61fe4451808907ee0f8c1f386e9114e0d9c1268496846309cc171866d0e8a00a4118445b8da222aa202ca0312b6274a139c673097a2b8445680090ff2228c44f82731152116c4128c31009a2fac13388a710e61a6c4558093095a07bc202864f056e1f7c0848103139a11f41548964880b013425681f303ee024c60b83f7005616542a785050b6a14643ce87a50eba0a6c3b78a570bb23214202451987ee00ac2ca89e3048e16b42ea86e1190a1b8c52b8a4908b1141601587ab0f5e1e7c3b7878f048e116407184a6895b1d0c520820c88b70fdc01584bd0ff2228c44f84e309ca229c455846907ce29c433a863f09461dac5d842738b2a259c45383e700562fac41285ad173e13743d38873185e07e4139437f895a0fe21b0c55916d909ce14e874b0de61cc44ea82cd19360832118cb8d1159057e15280e5046100a6337815f06fe09cc27284df104a229c05e802884e719bc0af837f097a1fe445582730b521aac1308b8910e509861fb802b03f20a745b782b701de1d043a487470f521dbc37685b90b761164130859b0e3109ce455866f02be0dfc1fb802b097a00243fc88a3113e20940498c17056e0afc1398649054202ec45783610a32142c48a85ef13c607643d2856f0c1a1dbc22c80e28127165402683f700561d043a487470eba1ea43b7891d0f8a16d422c840713c6091c0f981f70baa115c0494273856e0afc14f80b704e6240c4444361904a22ac25e87f91146227c22d82b7057e0a7c51880b7111217d4420885b06a20d8222dc59507ee00ac3a087490e8e1bac3ae87a90ede24742f785f30f8a116412381f303ee024a1fec02b0ed21dac3ae87a90fa2128c2dc85b50a9a07dc5f8415f8cde057c1bfc8a909aa1374068415f8cde057c27284df01a1057e3ef815f0212273445783290cde12f400488ab06c2138c453837d88d2145431f4361893a01dc41284e704ce11f443987b300d22b04592853b0e5605cc0b8813f03990c3e1fb81f9053a00ac15b87410e8e24943d486ed13fa0b342dc89f706fe0df4076859d0fd50c3600487fb06521f7c0af89cd021201dc0dc813d0f6601a40b981690a6a149409f8ae90f9a0a342fd825483f724ec28286cb030e0c820ecc02b0b2a31fc4f141038fbe057a07ec7410eba2b62004c0af00120b8c08180fd114e19c42e888ad0b2a30c41f384dd1152059e58e821c8207240400440fd8012138c6184009815e002445383e701fa22a410e87870f061d2c48e8c1481fb00240818b9f01a1002608180fd115602bc497882509a2013400484d508e62b3c1fd84b702ce037c0cfc949057d0026081892f104a013407e88ab09a20b0400480af0ff2228c44f88a902ce23fc15f81930332067c3a4874710821c54376891d0196043c108820d0f6609740e786e301c61c940fd8246820703f40578873060e22b42e88103171a0fe40ec8745159d07664598a6d114d040e0ec8b0c81fb02bc07e84e5020621cc6178307159e22b2183cca30e8e24743768595196627dc0a0c3fd0b59040e272892f0282229a07ec0d1104a15ac00480af0ff2228c26f8a8708721a6c45682e30b2a040c0b38117115211cc3aa8c1301fa14c406a416780121f7c0af89cd0212032c35c411787ee1324026802b0b2a1aec15f87410e921d1c3d487150ede1bb42da810f080a101c07383e5011a098422d41098fbe273a081c4df087221cc1da8b19115100a602684c1057e04245984009805200244e680cd01a603464678824801300a445781031156008c0138009015e045c45384df01a60344543869b104a30c445682ff009a0afc3a487470e2a1bb448e820d0422278c5bf81ef04fe17b442d825904a60d841868307061e089c17085a501be253c0858af50f99045e08188ab022e21cc0a084e5116505065f58825151e0bec5cf85d1115232744564117815e0a741f38029115e0af43a48935022e192c20b848f104a147c0668840822f02bc1114029820622ac01480af0fbe045c439829d0282229c0b38acf115a1654124c3e70447261c15e416789ca136461883a71151050626f8ac50a5e088c23a8a62822f1f7c508882518622fac15f88a70e8e2b14543891d0bda278c4564103815e040c06880cd14ee229c42085d1022e145c4568873099618fc5cf8a648207040c45787df005615ac0578825186228940698167114e2c2c1ca8223099a14ac4dc89bf057e1d043ae81410492172430b82d307ea1b1c454854915b1050645787df10e6050451388a894ef2b443384a2590821f7c0578a2482cf034c58586a302ce1a82081c0af0d26040c45380d301a221044e68a25904a30c45f048ff809a134435d4103815e040c47f4a21926a1d8247fc85b0a2a17d45da41038d26040c43988ff11650e561ca88b091ff033442089cd0ec21e1c3a58a6a822f328c4a18a248207009c01584810d2615ac00480af165622a423484bf14421e1c3a58a5911120aa408182fb00c2045c34685c50ba229da081c0af01ae30c415f8103072a058a081c7fb062a0e6408188fe822f0bec0308677022e169a595cb9f11652c963fd8ae90f9a1a3c2fd8255052a157a58cc825159e099c4564b1797020182587c26711c12c1e03b881e94eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c4be40a390d60d44409806900c601ac051893b12f10ff64b483fd137110164d483ee87fb1a8c29183f18bf218f21f7c6850d0618f21cbc28f07950e5647c8329068e0d2419b824f10d6214444c81bf0a6201dc1ca879b019604f21cac06916010dd602288fa86e70d44092816e86871a2c344863c86231a44347863c861b066413e430b88d213043304305805611e425985550aba018208ac11f022a12da16bc50114310b3e015829f0cfe24fa118c30b16fd08261e983cb038213ea097c67f060a27740978131068500b63a6802c81eb30cc61a402d85fa00b447480f503d30e3c5cf8c7100be2cd450a8ac3035e03cc624861b180905962e886170f3103d643e82e7053a287447083f901222f34472402d85fa1aac016887d05ce0a7407a85d111ca0fec56a85df059e024419480df04fe23841e984dd038a06bc38b40f5853a0b9c17e867709ba23840488ae111c9025636888e681230fdc374402d973e238417e830d15c2283c5d388e511c612f41fb854d012218240168af706b20a4c18881c107a500b6472860b11c615342ca802b100e22d44648865005a025407a834f06b6224c425867f053e0c9c05f80b302ca1a8434286830fba10840f482a7042e07cc37d875883d324543bb850d026a1c84279416587ee165440388c90bda17e42ff823d13ae1f740f9820909d2321459140f586e61a9204ac32906662b1c449402d8c1200b4188832903820592048c5950056076411885ed0cfe1034449402d83d22194471854d11ca0fdc015880711921824305831100e2070414b83d307a22a5c1a7869f06b61a741f888930c6e212c2a18095012213a419380af0166048401680df05ae03d45a78a75039e321455a4327853e0fdc2ca802b057a079c3a0821708a90c461888327051e0e2c31b869f07950c9e4ba80f7071a1bc438e4311885e1192186c8e70da22844471430b8bea1bd2183c79f0e3e091c139429985ce0c1a139c47108de1ddc6428502847b1d0c49389e284631f8435e41ff87960f4c079827b190107ee1ac897c83cf0d1411182bd07ca0fa43a08777191107963448c5b0d91073643882b6834b1a2430f41818ff60d0440b417195aa29ac47685d70e81048e20f80150016004c1ed83df092504262fb823d085216c2081c28301a3013412d40ad815e02dc17480ad109a03a40688359069e20ec202811a81a31a4c06886a30d4a11342cf85dd0b9d034634986550d06069c226895c815b0d6c29e89570d52022632a86850d061264450800b07e500a626e89ff0cba1e12004c59507ce20044fb400384e6042417d8825119e09cc171800311120a7c04482b70e8e2474376874102120bec412802b0012013410681ef01a222ac056866d09aa00a41fc88ad0b9227bc2e588b10b2619642d686d107c622bc54a8498815b09cc08482fb104a00ac171800311120a7c04482b70e821d1c48e80d11156134400487f91146227c56788ad0b2a024c05640d18012137c54388ad0b2a16b41f189f5092e22bc233867d127d000e13982e3011200243fc88a30006210408482fb104a02dc15f87490e8e1c5448e85c311562fac45384df150e22b42ca8117015b16b44b188a88007000c3c588ae800709cc171800902120bec41280ad000619b401488ad023a05c41fc89ef15d205140b88beb114e137c23a85290932231c0128567030205aa001c27302120bec412808905c6002433785d1115a0fec5f588a7000622a423984ff12be27ec3098c7c80072fac453804d0b2a00ac3fc88a3113e13241fb84ad03ee07cc59183e307d2125c24d84670a0e14c445580930a9e305c603800308b21eec1fe40ad84e6042417d8825001202b433785d1115a2fac2ca804d114e14ec588849b11520f8c26483f7164502b6081810904e60bec17180090ff619b401488ad023a048c0b883f9015a171c2e681750cb207fc14c809b11420342056c27305c619b401488ad0c32042408e81710ff6040c4588411001202b404185690b7a116a0b8c4d509b20e52056c7fb0246047420982a9072e04fc19380ad175a08bc17081fd09560fe2091c72b0abd047630b8c7c8213022413982e310e60bfc084866f046216a2084c5d1115a29ac2ca87410e8e1ea4376891d0ac9040e01582730d1a22c4186810305fe06942d481b91451040e139800905f620940818b99119d040e13982fb0ff60024346830d0206195420882e30cda00a4456817106160c440568109023a048c0b540ad861a01f40398299015a05ac21f84330c7502b6056830d035a05f41ca8be909320fbc3d9417184e60bec3fd80090d1a0c340818657082605c41cb813f10ee05b45d6817d05c105c6186865508220024084811d02e6048e45b8394821309cc171866d005222b432a80090ff6042404b8461037a18ec45083948213194c04181cd0c32079c2e3410386a201ac0b8408984e60b8c00487fb06521f7c0848103139a0224091866d005222b44c981fb03ca2ba4035872b0abe1a34186817182e20c6c09f85ea861b14d429d839483cb00ac3fd8691028a157c0f2896f116214a4292882c83f71fec32a855f0e562ba40a284f712dd048e17d882500ee00243fd8beb114e048c32a847508ee157c3d980630bce2c92091c4ff092e104c20e80251649022608187df139a042403b88af065209cc17180090ff6) (q (ReplayFast.packedGroup 6 0x72409b801b11e6239402288fb09ca2844552888310a20fec060832d0e921d1c49a891d145e130447689c90ab212e41b3885e833f22640e4819f046a0eac09b801b11e6011450888fb074a0ff4384835e839304dc00d88f305c6283a0cfc04511f61a0400d88f310d60cac1d5813708a61804428891311ca0304508830911060e9c476417184f6188a09bc171106a006c4798137072a2292053c173014e0dca09bc835114a04dc0cf836b106a006c479894d1106246c02687490e2a29b4476898914a504de0cf836b106a006c47988ad17d6011447288fb026e14b429885210c7a21440cb8361068504de456804511f6006c4798813106a2fac472869b05fe08a40e481bd130a30e423581a50c7a063c0cf836b09b604dc1a141c98452063c00d88f3106a22b45f588e5008a23ec0cf836b03920d0e4c48b08845320d44568beb11ca006c47980450d360bfc26f88fb1026170400d88f313660d0a0cfc835017a2394057801b11e602dc428853109be1a6c55f8813033e22b417f804511f6136c0de85c0833f20d405e88e5015e006c47980b710a214c426f849508ce2c442a8836b005606fc4a6858b1106152414e80e913120adc4ac84a482e320d400d88f302e222b45f58045091a239434d88fb074a137c29782ff02c226544c4819f015e27d43a8899907e1067e41a804d06d6006c47988130d76063c2e04171803623cc1e488e50a5e08a44a6888306d620d41f7849d01d22624026817111f6264442880b7033d05c600d88f30792239441a894d0a5e0fbc24e8883040a2264114836b06f605c21f7c01b11e6239426f88ed0aa211cc56b43c997d620d21b5c2f31069056e3408944810f021c20340d986b22f8a053c0d702aa029c09f815b01b21bf40138aab079d05560aa812485230f4c1e6829109f5098e17c88de84530ca43528ac70d520fbc44c8605066621aa109c0c7019a0daa102c687069e1a92099c23506020d4c4de40b3853e0cdc15b401b840a226414f801b10a20cd409982b70e9224d438a80b3115a2f443b088350e9a2392099c2051132006c4288335053e02cc45682f3106a1d3447280c113461d82072c94314b1006e05988ad003623e41ad845507de098c352401b803623941028899053e02cc456802b11aa204c19b867d0a2a04cc15b87410e92243c4928715126a1f5434c86d10bea17cc2f788fb10d60a4c1ab89e714fa220c17e8377106a133405e80e515e61ee2099c01b11ca145410288990cfa0cdc05988ad10260b9c44184cb0da217a447d89e710d5006e05988ad026623e400d82e705e6220c497883482670d6c29e840512ad006e1028899053e0cdc15b890f0faa1d1c48e87490e2a19f405988ad003621ac149835715660cdc33e829f056e1d2438a8747123a243c3ea801b10d620d4268804d08b620d43a487150e82249405988ad11aa22f440989e714da220c47680e90265006e05988ad11aa22f440885f516ce16c45a586990af20f94285840b0e9a006c41a4205816622b44098213072e0bf405988ad1026084c10287c911f620d45f588e50fb2290a102c813016622b4109839704520fec1a6818f079206dc1e189cb035620d4268804d17d623943ec88f9040a0be41da888311da03a40888711121a281c4358125043e05140ab85eb0c790e5e1a6823b0376272c27d839684770f3411d83d284530d3440982e305e620d40db8428840b1a3c204861504520aa4157820488b71b4447d44558bfe3242214c209079a08ee14b84fa842702cc456885104260ca41a7834b11f221ac2fa823b0a3628c437582b7057a0bcc0608835125a239211dc0b3115a0b8c17e883503320dc2109c85108aa10a405988ad052621ac1a288130c420e1c147827f079a1b64079817d063a20d45648213016e220c65187470e7208ec2f685f5081a23e222ac851016622b4409842918960824441883508670a7417380b7112110a61718433106a0664214443381660bf4456442986e20d241a288f907da21aa131c6a30a560fc20a9c90702a509564e58125043e055c12a413396c60a740158049021e0b3405d80b1077d042617e8950816710a422d88e505de10cc428819b11aa22f41b88835125e220c1638747121e1bb43b18109016604cc43582830422082c1dc836f0f2d04ce2b58429008a116c472843310a2066c1778371106a24bc44182c70e82249427183fb02661c2c36b80df11f21d54230413386d222641f68454821315ac214804508b62394219885103360bbc1b88835125e220c27183fb11aa22f4408810910d611e422a4109858e243c3b18747123a1ce437687490e36066c141810916ce084410583b90096011c131836f077e1dd4286813302a111e623083ed0eaa20a444c446191f61a043008995194e14e43838c6686e313441b8445b85de10cc428842901822fac41a845b11062e7c47684bf08d2198222dc43310a203041778429123628843a4443388b6239421988990852235440883e705de132c3e789e50e921d1c49a891d145e030c24284870911116e2b5804511f6116c27180cf0dae19bc47c86810ea214f435084d70c4a319a22dc45b10d60a0c17784331132034441a445b808a248422a4433886626fc22a4433808a23ec346843308ab1b5c47c443386aa14ac29f83f10d4510a61d58329049e0cac19e889910d6) (ReplayFast.packedGroup 6 0xb0401f85ff102e084c4098bcd03c107ae5f580db801e001400680170fce0ac43e180db09ba202c23484cb010217b42ff88170a2a0f9c14440db8fce001400682b103d60bf401c803b01b507ae0078005001a1ecc02281eb0ecd0ac60408437087600a44e1880b0cd61d340f58060855f00e4002803b001a036e0948a9d036e036a02ec38900b9093e026802900f601e4038800f000a0034049880b099203a45f58975045e02bc05b84ed037e1e52117c2ed17cd067e3d980451035020603d807900e2093c0cf89750102206c02287fb0e9a084c00d408180e201ec03c819f12ea093c40d80450ff6003c2098029007e00f42e885cb159e2b843a686530cb2196c25e84d505c60864026880b01d208bc31d842f085a020424c422f85c601ec0078005001a09fc14983c1078a08443f7822f063e1ca457c8970833f093c40d80450ff6003c157881315c20bf40cf42af849e206c02287fb056202bc05e87e705fa0aba158c29900510abe40d80450ff600340078005007200ec4c68a9d002e1374405829587ee096e53886da849f00a4160803f001e00140068bcd003607ac127874d0f860bf40148039001e001401d800d009e0a62127c00f000a0034014803f05822f3400d821904ce202c536822997d61f0a0f5c03f00520b045e6801b0242003c00680050f6610442ca81eb00520bac03c803f0076084c2718755053a202c2b185e30121084e01482c1007e003c10c83b504ce202a0f5c7c307ce003c00680050f6600a43a983290e6e0602090c0931016048409ecacf003604f40d4c00f001a00143d9802907fe1ec43a58a6b091a060209ec0290072003c01d898d04ce0862090c093101600a400784e504320484133801a824300a4160803f1799024e01f803b163d019e14e833f018228fa027c0af018204840db87948053013c18087f3007e00f40078005001a019c3e18093002e04f43d986d517d61d9c3f385c90052006c523880b05de11a41f3859513b6191209ec00f000a00343f9813d0ece0e3c17c8c70827b003c006800500ce1f0c02787f3007e00f417c8ae1003616541f38beb0b5a1f9c3ce8029059e11a4405409380ce1fcc007800d000a1f0c508819e80cf019c3f9800f000a0034049880f09be253433787b3008a1d9c1d2852f132a137c4b483090bf2107a049c00f0fe624bc10c8067009e001400680930f661b543b382f502060134268875f181e10943ca4093801e1fcc497821900ce013c01e87fd100600bc01d82f9174e0b744b384bd053e195c4058ae103f6006c3f7833305e6024c15b40678fe601ec03c8071102e019c3fd813d035225d401e800f000a00ec00682f9129a0b7c00b838f03c31b4440d413d807a00e401d82f705be0e3c40d86d1027906a6007819f97d6086209ec98d101d04de2ea85b480cf01c403d8079001e04dc10c8beb12ea205c027833100ce202c401802f0dae203c34d8a8705c6006c026888d022e16542f785f3095a282c05d81f30eed04de40b87f3001e00140068a11016b1b5c00b40678fe600fc01e800f000a003402f87c317d600a43f3405f807e00ec26a8754809f1fcc03d807900e200f400780050076003448482a91196206c1708383008a1eca00dc01b11e604dc027805f1159017634686c8809f0bbc0278899033e23e436988fb13ca1d243a38935123a01744728137003623cc46a881107ce16b42d8864b0d2e17cc2478489018602d406084c1076e214447684e9037215640f0405d809e226409b801b11e6067c47c89e50e8e24743a08757124a1b4c47d867d053e0eac127802b11aa22f4408892f0872220c5ca83690e161adc1bb88ed060603b407781f10f2e096c1438733077e165c123404f86ea1a3400d88f3026e013c0dc83ab033e093c47c881305de139403380a30a0e2a6c49d805c814717d43758a31056d019e00d88f3026e06e4409886b01460d44109807702d206a409e8173028a0a343cd8535064a24ca027c0670756067c0278365026e006c4798813008a139447d839d1276006c47981370386204c146846306862a6c53d86c50aae2a5c31e40678756067c428824f026e006c479881300ce220c02284e511f61a344e4805d18721b2453588ed0386184c3a48747153618f449a891d0a5a239406084c1145d019e09b801b142223ca027c3ab033e093c03388e5008a23ec47c88510a3e013c43580c90732220c1728b4d0659032634686c90d96032452d831f063a0ac42bd40c980220abc2bd832080cf013c4358137003623cc270806703d6011447d80c90d1a1b24365857b063a0c840f18a5a83d7019c00d88f30a5a1484188863d008a2a6447d4067833e23e41d5824f1026011447d83991276220c14e82e500ce141c5a682b680cf006c47981370386138454d404f8452013c09b801b11e6204c02288fb127613940e1845f0b1e1b14540404f826e006c4798813008a23ec3468aad0c06117402e82950386019c04e8259009e07aa1a1c1c30ee508a600d88f3008a23ec1148bed003623cc09b84e50622204c184863d0c262db4364855b12760a342318a788613148427e85570c5108a6428819f11f2239428f80c105de0b2c0e4c7490e8e24d448e83e717ad067e0cf868703922a1443541c98392006c479852f026e13840cf8687122628d423a896907e1072619e819f0d0e))) (q (q (ReplayFast.packedGroup 6 0x26c4427834509021d3441980b7051a0bcc02682bf0e8e1bb410681ef01720c92146c0b7068a011445582f3026720344688299022e22045308ba6814323d447b83a5026620cc146811b06e60284212884f016e0cd41a988ab162a0c9a1a9c35901b210ac4dc4327809a0a7c5158a3b097a1cec06f82b101b61d52050c8f711ea04cc1b9828d023620cc1d288690142040c45540a186660dcc419899106a60c9c42786cb016e02821b9c2f310650c9e2a488330666264442780b706a6028414f8481101a234415b87410e8e1ea448e8373174e12f45308b67064e0c7a1b9c881122e1824275831e814312041b383bb071e19cc4408c51014229821a9c9b9136e10aa146c8f70fb20d4c1468389069e0322146c28d11550d4e1a98a39137217f4215428d826620cc17887d9109e02dc1f68869050600ec0268b2882671d34271892f115630bc440829d026621a4141833d05622f6415b4133925e220447b874d1156138c0998425107e2674135cad5056104ce11a81330a72149c46d8a38849b093414640c38942030c1ec417d87ee199c52f8c731271025e1c18c4b079a09ac0be8097009d029e1488209035e0562002c005014d05560028154852300141484263800a098a18dc005072d08ee002823a82a700140a94255800a095218cc00506e50ace0028a92855f00142784125800a0492104c005041107fe00281fe851b0014288424d800a0932145c0050f9503ce00280f284df00141374269800a17aa130c00514f908a600282688427001451641dd800a28520c0c005139505c600288be82b3001437e413d800a1062097c005051503560028996816b00144c040ad800a2612049c0051275020e0028906810300143e4407b800a0a3203cc0050c4101c600285e080bf001427d404f800a020a01fc339025d00f617e87d680770d1415f4021800a0d44217843b00d204fc0ac86fd04020964485821f06360c640108082807321cc02a883c805f00145f587c3007a1f0408383df07c20f6c20d80450ece00e401787b5058a25c4523803b085614f40d080d5092e12f40268a2a805f001401e8beb0f861f0401c803f008a1d9c340810707560f7c207841908360f741608a6705fe00bc3ec869b0ce61eb43ca8b15097a0cfc284403f87563102017c4d5005d00f65f587c3007a137c05a403d800a2fac3e1810707be103c1ed84190836125c09180d50a6202d201dc0050d260f7c1f0840f0832106c5e589b905660ca401d87b318822fac3e18039024612f426f8017009a068435d403b932a1a043e38b348073001420d80af016e11343e9402f83ba12da014c0050cfe0dec15283df07c20f7449287db040e274c4fe87a303de037c0f087ad097618242a486bc801f186c1c886cc801b147c0608349001a0af43a4890f126a1f5450d8698801b19243278918800b003c00680050072017c3d680290582020401f802f0f8200ec3b3831107e6084c1ff874d09c61ec43d986f90e961acc3ca403b801e00340028039008a1ecc01d874d0f7900ee007800d000a01143d9802f0f8200e401d805f0f5a00a401f803d009a099c07480ad045d00be006800f000a024c00b86d10d2600340078005007200ec02f87ad0126005c01482c1007e00bc3b3831104ce1ef4496874d05c60604130403b801e00140068093002e00fc01d84bd098a1d543d6403980e201ec03c8975001a0014007813d0f7a00e401482fd0056024c03082e3058200fc0b8804f0f5905c6015809300c2020401f803b09ba105425b841f0caa00a401f803d068607e40078005001a024c00b87fd100600bc30986c90cea0d9c3a786b68073003c0068005027a1ef4038807b00f225d401c8171143a1eb20b8c00f001a00140b887b283531eac3d787ff0efe1dbc64c4171801e001400680450ece00a4160803f009f0c440078005001a024c00b80290ffa200c01786750f560ffa01cc00f000a003409e87bd001e0014006807100f601e44ba82af09ba1eb40148039001e001401d800d009e2a2c10e413d801e00340028228812701ec03c8071001e0014006809309be13944ba8beb0f79024e01482c100f601e4038803f0072003c002803b001a024c4c687bd027a1eb41da8beb12e9024e007800d000a1ecc022876701261eb40d482b0823b16cc0b8401b823a006a056c0ad003505762d9815c82cb059400d43ef8b92006a169c2d300350ec62d983b087931abc00d43c793de006a1e1c5b313d50ede2d98982873b2b8400d43958b661de21bbc5b317650dd62d98a7e86d716cc5ac4225844a006a1b0c5b316790d0e59d801a86470c8c00d41fd83fa006a138c5b304e10cc65c6801a864b300c00d431f93d2006a18ecbfd00350c465e6801a86132a2400d42dd93a2006a158cacf00350a26526801a849f186400d42198c3a006a101c611003507ae2d9820283c3173c00d419f8b9a006a0a4c5cb0035048630b801a820316cc2d240db8b660fea05cc5d1003502060078005001a036c05c81210102067a05cc00f01b6139410c800d000a137c1144081801a01e420880db010210c421d8591037e0524002800f0f2a063c01d8039131a08642c48029007e0bb4026824f0ad21d5408086730f86197432a83c3078e133c05c8321053a235c4b840db805201c403d807903d625d404080db020e003c002800d002e) (ReplayFast.packedGroup 6 0x1344621804d181e21545bb80a7808a24843ec886f0206046a050c323066100961a580a6802f0d2413e400d802e0704240800d017219c415884bd14c2138c419804d01ca0b04074822f05fe02dc149884f004a06041278c80804b070400b80b9056213541fc83c709c620cc2408a6101ca03a402684bd045e02dc4278a51001a08d433882c105fe2dec14980a1170e05cc0b681bb004a06140a5849881cb070400b82b109aa0fe405c867111020e7c1f783d68143005c0e0848101ca234405780b90ce20ac411f84bd14c2047c15f88330e921d1c02687150dda08440878113041a028404580e901ce074c12e80a8814308fc05780170382120407280b90ce20ac425e84d514c2047c1fc8833009a0ad408780e911020e7c0fe89d91629005e0e080e5002e036c08580a1110207e414e85df01be045c13383ff095a20cc3d8804109c61d2c09382b705fa0d044554117838212044758a610ea902860e0810b0902039400b869311a220344978833009a04cc10e889703fe0e64346884f0d960d2405b811711d629842398b110aba028210ec02b0382165400b848101ca2344406867d066e0a7c05989d70e821d1c2f985ef127e1bb448e8467041a091c2d681f307c61ddc530849682670134160802b01b6165400b81c101ca234440688f713f619ec02288eb0e7622ac1cf83f7095a2c8c10e81f307ca0fa444b8337053e02cc4eb87410bde1ddc14d410b815e036c2ca81c109020394468880d047e0a6415f88810e921d1c38a891d0b5a0f8c49788330266013408b88ab11d62984239896713f6270c25b80df05a20b5408581e514a22c5211fc1c1001a005c1a48337109e09b444b421d83de07e4558888083ff0e6434681c1055200341268cb509aa1cd4365412f847e04ba0e0cc2d0382213c471800d0056087403081ff112e0d44346830b00360bec1cc83c28617070461688e300560874030801711560d044408373051b16541f3875283ff087445581ff01ca165458d89e4843b213c006823505262dec55941ff801a08d405c821d05262dec17e81fe843b00ac0308aef03930dcc3a283ee8383238c35380e5002e0d240e08881065a030428f81c88383030400b834901ca2e7c18588ea81cb003411a801705c60b9c17982ef110220cc45581c1125e0a345cf88e316f60d2c47580c1112e039410e41c185de22ac149800c821304b408480c882fb07ac16c40a384520f2c0e080828143125c21a8544801b028c0508881002e00ac43482fb125e2e7c47188eb0bea1304234800d11ee0e744f1817d0f3a037c14d85a707b9003649788e3002e0bec2fa8b9f11d61304006884f08d20f9c1a3802b11a22034355867b0ae60c6c44b85b10bd21e743d387a50a1e1474167874b126a030c658438585521712051c0a110d2220441980a307be0e14419801705e6013461584d5166a0fe44558045050623dc10883ef07c31ca43cf8b7e870b005c1a3802b017219b45bf8beb0bea0bcc3ce8a61070a275c327829a87bf220400b866f01722dfc17987a7009a1cc41088283174e22aa051c017068e12f433780b90b2a1cec17980a3185611cc2838c128213060404040a190d2028400b834714d61d1c48e83df02122dfc05c43df802e0f7c1b382c1005622ac030899d05061a3446183128213005c1a38a6b0e820b9c1ef829d00560bf4084867711c612f43a284dd11d611a41f0884f0636225c33e837b127e23dc2c9859507910f86060851f147d0f7e41982e9053a0b0400b893d0e8e1bb448e8b7f017230b45368b83009a0fe42c9898f03de0522050c2e701410f7633e889681430f7414e82c10142011447b89fd01720c44337874507bd028605088aa87bf0b0441985a311d629b461540a190d20f7414e83df0e8e247400b8b7f017202842d18beb14c219ba1efc93d002d0f7614e801710d20d1c5ed431382421b220ddc84f00be018c03b81bb069a05cc18c8a8d13b20c4a120c12f02b2090409f831887b70f9c3df43d98a3e17a21ebc04511ed0eee14681af00f10ece09086c687470d643008af707661a8a1cbc29f066a0ada136c07713b1026e36486c70c6a026c0c6809304da02b41d1435380be0c82146c17707960e2c079423785ee2b0a0bbc2f7079a0f4c14b80d4802f005c47188f500560a341d58177161623dc11b8353109e0bbc060802b02ee23dc16587490e8e24d448e83e70b6216b42f6864b0c8226521a9c86906ba0f5c4dc894b0d4508de00b88e3051a23d41d58b0b067a00ac0bb88f705de08dc1638353110108de177833d17d620cc015817711ee1d043a3823705f619c43398a1d097a23ac23483e713b60a6c05c42378dda2fac4198881046e0dce158874506210d4e16589e5109e13e408d428d802e23d445588e30d4e0bf450e88eb051a081408d829f06a60ca41ad884f0182268c10e43538d521a9434286830bfe1cb2146c50705190c9e19a82bc851b0bf450e88eb08d2130431f839c81432504419401791ea028402288ab064e10ac102811b002e21a4199829f09020d4c1b989d70bda1aa41ad884f0e9a0a34419437385e620cc49782e711010d4e02288ab064e10ac00b8869040a046c240874d06a620ca00bc359126e26b450686a5002e181424f435385e601145018741124a0ac41ce8a61073e03a44e94327808a22ac34180d910d2)) (q (ReplayFast.packedGroup 6 0x71c21d83ee890f09f430343bd961e20ba13ec68104fa07ec2ff85f910ca1f7411b83af040625843384237846e239c340827d0c4a17fc2fc86c704061f7211bc0b90bea08da13ec6810d4626540e083af0fba184c5b686c9047e0ef431b423793c61e9c3a5827d11260ccc5018a6b05c60bcc43e882f03ba071411b427d8d1a0e24364847d0c1223841fb81d8834b020c0d2804f043a121c13e8c370909121e04181a5009e08744bf81fd186e1f7213ec083034a013c10e829304fa0f4431d866d00190696149861b001e080c242863703fa06943ee44858c0617ec3ee427d852606cc027861b001e080c13e8a7b0c6e180c3ee447d83fe1b2a23cc8a7008a23a452e833d067e0c54235c865135e212a148c34b05220f2c0e3805e88cb04cc1fc4097914e0be455880971355101e20386a4814f211405383a5116211944d8834510a9029e02682f30506029c10888550e5202dc486803a88cb01341d282f3116211944d884bd025a0c3442a446591622e9c1588b8b110d118e34086a501b215da230c1e5073e2c4a22fc12d0cdd030e3f28827103a20844188335061d00f601e80c2861f00f41874273807a09ca054c03d01510c1e01e830682bf00f40af403f807a00fa16dc03d05b5117601e891488b700f464243bf807a0efa09cc03d0271114e01e8776889700f42f24381807a0e02071c03d01c5038601e80e0889300f45a84447807a1dd2205c03d0815111601e870080df00f40374439807a2b720ebc1d703d50e364b58b84859b20f4060887c840f081c1668abd10450bde0228ae882ef0bdc0bb4005800a2e1c109c06300bd056610983cd07a60e340ac44378aba20c2215cbeb103d10a60fe81e507b910961ef809907b9107e0ff8b6c883704cc33944198c4a27121b8c1610d49079e01e81e6861f0b9c187415f85da057a14dc667053500a63328028802f0bcc00b42f185e60dc2174c2e90a110b96177810280cf0b9403340d185e203421ddc6670f2104261c4810885ef0bdc1dd42578cce095a20ac2f317a1104617c8ac2881f0ba42d142c7867a0b1a204c2ef13c9090e1748242856701d4159440782c22b8a0e5c56b039510162b5854487fb15ac2a143fb8ad6139a1f9c56b08c90fc62b58562801b163c00643ef8b1a00321efc58b00190f762c4800c87af164400641c3838600320e3c1c7001906b60d6800c836306c400641b3836600321e1c52500190ebe291800c873f148400641c5838a0032198c58300190c2e269800c85a3161c00642b588c6003213ec585001909b62c0800c847f15fc006421d8ab60032101c557001907fe2ac800c83fb117400641e58a5a00320e9c53500190706299800c837f14c400641b9837200320dec1bd001906ee29b800c830b15f400641618a5e00320a5c4e5001904ce26c800c825b137c006411f837e0032040c081025a0602030c20313e100f601e80b9007a0184415813311462fac464804511ba047c17f810b064504ce030882b02662fac4644133823e0be409988cd007a1354158413380c220ac02688790892111c222802b099203a4254878d0eda101a08fc671007a02e2030c449088e1114015811f0ce624b450e84bd11920184466411f85fa228c02288dd05f600f41b9406188d2292a01ec03d023e0b8c0158a0f125a2874030800c823f00f4179882a80c31e840e088c8807b018401e844b088e00ac09988a30682047c17d887903f21cf42dd411f807a018409988a3023e19ca099c06100560bf43a688c90ce612f40e0411f89ca1b5c006411794d62c9c2754061807a018400681170dae228a08bc061001a20ac01e844b088e111401584d1009a101c3b4875d0f52045c2dd86d10c9607bc0fc88dd023e21e2030c82b00c200ac25e84d903750186415844b088e00ac0308ba710f207e42dd87b10e622e12030c82b0056228c5f580451192237403088cd09920612030c0db0a2500f646c8061097a036c01e882b09a2133c264800d1192233423987d702c2254c46e89b5008a0be4451403d8296018446c81d311921304466803d0265074e49684470056112c508887903f216ec3d8874b05fa228c2468a6a8297036c03084bd0896111c015800d0996131446488cd125e11cc25b887901be0a740fc85bb17460b32030c8d900c2052c46441c18896111c222859507ce2a0a0a5c4490056052c53885a08297111c222802b0266287c41580bd009a101c3b487710f521d2c55781168267036c22584470056228c5f5882b09ba2e7c1828879053a07e45d285bb06d21ec408d874b0b7e218423d8a3880c3236403088dd074a04cc466896708e6135406d84b71776037c2ae8a350bbe14e443c82d105aa079442341338892112c223802b030a1e44415874b0e9a24bc4518879172e0ebc535406191b204cc01586ab00c2052c27184d5105606ee46681858892111c222804d080e1da43ae87a90946192c08b414b974e21e414e844b088e076437485ed06f6103408d41338892112c015852f026601144518205129a223c43c867f06f61af43f186f3140104ce26f8449088e237406d86f70a26165423388cd022e2f242514127868a0ada08fc449088e0be41c78ba705b212f432b84a306c2233208bc447089616d2089c9e51135042e565866e81cb135423a8411191501860018045001a00ac0308afb1072) (ReplayFast.packedGroup 6 0x29c35286a110720d6c2f685a9116222341584285937e09f629589c6819b0334063876684e70584350426f9572256c4f240998eaa23c2007c5ed001e239c1d2826f06521a8a007c8e90d26003c449868d04de026452e426f90fa23a408b8b3f15a9003e474867d0b2a003c453888d05de27942f985ef0c8a1d043a387a9123a1b5c2338595100e036c123826111c21d0c0f9845284c307fc09984b28417184c5b6821d010506f60de804e835706ac1c383ce83e3082c5208742826b1654139854b04ad04c6098813508b9072e0ff84b2812b104c1e5838b16820352041c07b0c6d009601282fd05f220bc43e808303f202543a386ed009a263a04ac025012a020c17c887d053a0bf441782e3001e23a45c281590e5e0d9c1bd871511261054425834d0dce239c49e8865052607c204ac083004a0be443e82fd105e003c4748a6b19460ca405b884b023e05641b3837b079e2e1c449827f10ca25cc1a385ed081a239a041c2b1004a0b8c0418095001e23a417e882f05f221f414e80b904c21d045018865060204cc53581cb14de194c0fd426186f624943d188e1047304cc3374095801e23a404a80b90472219414981fb0c022bdc34186850c7610bc3ee423981060ccc01282f910fa003c474837b053a0bf441782e3116a013450187410e8e24943ab86ed123a27741088285047210e41f485b08107009417e882f1126020c13088e70d0e07ec37388651096098e1a28bf284c3020c0078c4c83e32e1c12a8125028a1212041c8930172009417c82fd105e003c47480830cdd072e02688e107f203a40a481ef00e1022e1a6811f079d020e05c887d053a0b8c40388b5097a119409988e1009a03a411780b7016202ec42586e711ce19ec03881ef03e2052436e859301061d3c38887290f460444108808b0891020e015879f13f20c1a038c29d005625b44c74025873a003c4748071005a0d9c041887d06f6224c01283cb07a20d3c04a81c4804b01c4016800f11d2020c43e837b11260094432836704fe01e446181af1926239a041c071005a0d9c0418079051e03dc38e809785be0aac0f5408380e22e7c470802d06ce00ac00788e907a2071415980f30da2239c5d381190e3a0b7c32b81ef04f208f42f686370d422a5c1f94071905e0bcc0388367105e003c474808310fa0dec449831b1096309c04b886505260c5a04bc03b0e8e1bb45c7408380e20d9c041884b0636224c14f822910ca0ccc4eb85f511ce0d6c1e583cd035601e2041c07106ce025c04188e7184e0d2415f8747123a2dfc432829303960f2a041cba7026607b404183351125025e41783ab03320bc40e58335012e224a114c35704c501c6417800f11d20eac0e5815910fa025c449867f00e2212c19a808282b30bcc1c68a0080e30a7c02682f3005601c443e815910ca0ccc50189d70e821d1c3ab86ed060608e410841cb905e0bcc194808310960c6c1ad83571126239c4328a03034b1d1c051c91d16fd020e417804d05e6309c04188e10ce612f418681328107013417988b507ee13242ca8b23057e12b435d83e90e9207dc0f9819501c6234a038c1f9054a0bb45c2896b0591003e0518229071e21f40078609022e0482007c22901060a5c007817503960694338866f00e20fec0b289c506fe2db43ee42298396003c0d282610d161a2433787dd04521b340ba80790ac20fea114c22900e20482130c22900e20c4a114c00f0ce1072e0078940831f1d2c1dd40a38652026434081fb10ca0424199889280e30be443e82fd00e220ba04cc8e714de0d24040884a80e301340fc829d0b2a0a644c780b70e4e1ca442589250f5224340408b5314d61a04537400f8172036c2ca800f05fa0be4336882f10fa01340fc8267053a177c4c788e101be1c9c25b89250f5219545a9400f80e221940078329021208a44498339109606041478260801f01c443280b9001e0264079802d06ce0f4431581dd04de245c43e88e111ce07e42fa823c81330694417809907f619ca04cc1a5017201c4432800f013201342ca80a310fa0e540fc82ed13ee1c9c49287a90b6e2d4c30482a500ba224a051c00f034a02e403888650132054c14b8ac3031e0604178884a813319e434088e716fe08c43d3851b0e62212c5c7818110fa01d60ee8ac2801f01c443280b9034a01f430d800f0722312448b86570d16239c33983f116fe12bc26e87a716c220bc3988b8f10f901c605c81a505260264194835700e201d403e800f189209f40e5868b143e0fc204cc29301460f4c60c83cb105e21f41c480830722099c04c808f11c229ec4988419090901c6038884b065209f40c780f305e220ba13ec41107a221f411bc36715a90696243868b0d121f740fe827d067608dc4328293034a18dc0e386bf0d82003433683d0867709f4243868b0d121f740fe8b350ce219bc319887d05fa04cc1de812084fb121c345868d1126194c13e88e70bda1214432823706762cd4338866f10fa0b8c23282a513ae0f22243cc4909121254101848510ca08dc24344898912125636583b306ce020c1c7802d038e0ad443e882f001a12360998b0e891308740ff8079009e23840e382b5082218dc43e81210d8a0f4417e8267105d121e62482350bda121c244821d00f2013c0e382b5082218e443e860912520482244c6cb16da1b1c04187dd0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc0f981f707d20b7c071808501a905ee0d4805910ce067443681b7021605ea0dbc05705e601340ce886d0056016426387ed07ee165413384ad1646215c0f781f307d20f940b48ab110b219f414f8c5913ae31ec2f7845282d301640ce816910d906a60ce886d00b2259c26a82b101b606dc0b4419d80ae067442d804510de041c215886500b201342688c0f10760de429e821a82170e7405c810b014106760ce835b00ae2fac0ee419d80ae0bcc0ce8857174e0be402c81071076066450482f110ca0cd426a807e833b067441d835b00ae01640d488670ae2077643289b10a7a1a0c3428aed0d5106a61608057020e2fac5368864833b015c2198059833a219c099866f0172036c433805900ae06dc4b381a8836f015c08382f9076a06a65f58864833b015c0ce885703522fac22f88648353015c13380b8833b016402b8beb10ca04b45d3412f85f2039656181dd0ce1016602b810710ba216c215804510ca21bc09682f50cde016405c804d0b2a036c097886706ea0fdc26489a5181e12b4591883b03ee07cc1f183e9037e126c24980af08ce0afc35d8741033a1d7407184a680b3216c0228057020e10ac43283a506e2039413940578352219410080590996015a02cc1b7043d015e40f81e3036e21bc02c886709ba19bc3fb881f09ba19bc0d4886500ae216c109885706520a3405c40598426215c02b885b03c606a443281b70dde21bc100849d08d2019c41d82190436019c194883b0a7e14ac56f828d00b108664dc87370d4614ac56f85dd122e1b1c0c6813e80af084c42b881f05fa015c1ce41b7842608040f181a9103e011442d8865036e287c43384bf05fa215c10c839c836f0bf4283851710760d6c0db86a915a60f4a109c20103c606a4432881f05f619c410980b8843f078c0d488650dde21bc28386a5043703944ca421385f628744338469166612f41ba83f7042621bc37783e70b2a085e53887ff0a921b1c3048a830b6a15b434a4213852a219a100c81f0296084c40f814b0562085c022820110b5085e40f814b03c60ac40d4886510de19bc33987f705fa0ca4146885a83c706a4432886d103e078c25e814b09ba14544338469042e215c5c4863f0171085e40f81e309ba219c43681a910ca052c28a8745097a0b0410b821988d20f9c34a83fe842f0c440bd41e3903e078c109cb3310ad078e15881a910ca207c4cf885b07ce16544d287528353207c27182b103c606a42ca892f10ae138c02289a510de0a6408b8ad50ea602bc304836707c6202436441e395ca138c158892f10ae078423d820110b6011443789950fee14e419481e315bd080617e805683c7184c11b891683c3149c3428aa283531d3442d417b8da221ba0b4c6d710b5039634f85ed065207840b4817b0e8e1bb448e80e5075606a440f80b713be02e41f1866f166e12f41f38aff10ca270c43341a9835216c2072c5ed10b60114177886f01ca16c41f3886509c60ac20b4c1e10d3e17b4519883b10b20d6c42d804508120bbc43787470dda247407285b107c60f9c43284e30df103962f6881f0856219402685ab08f608342c980e503de05a20f0c69f0bda0ca44f187a70e9605ec519883b10b20d6c446885a82f729ac42b817b0236081442d82ef05960afc43280b7125e207a0bdc29f02f60e5a0d4c2fd125a0f9c432417b85c60bcc339881f09ba052c271886702f6219202cc69f0d061074112821905ba1b1c0c6822d03c6004414481df068612c409f816108fd015e50e886707ee19cc49684bd029621941f38afd156a11a40d4403f80b2015c152803e83b7182c10d85db0eb627720eacc5d0b4d072e1c7898b0d9a1a2c1f841b18666088a088c67f0056280c3a087490fb61c5435e8575022105ee4aa80c1134505c63a187af0f1e1eac3cf87b10e960fdc2ca829f13c6091c15e85f70be22c0c20586e5042e07520b4c12107f207820abc2650c1d05561f285f71209050e14f8326807f0a9c01f413f89ea0fc2097c30b08e6072a092c4270846100a07dc1c30362013a076c687080d038623880ed09490336411881d160e29ca011c16d004605ba063c34f105e103456385f9091501de0e283d080d7012c143821080d304b447e83a502c201a4337862d0d4101a60968161146a0f5c1ee847508e62f9200fc693066e0d240ed889d003e2152010cb63077d007e03b801f0826107407d876700d20d2c2fd82ae803f0d2c0108241018e055400f82450d22051418c806300d2009e0b88352803f01dc035816f028604fc3b380270402007c12c821f0862027402740c780420d2c43d812502f606040ab8145043e09a412240218696008409280c70876091427b84f5019a0a2c1098168819b031c21d824511760f0c010812504fa23a42838077015e033441c84cd18aa22ec443829d005623143288b8706ce017c04282b90e9e0382063c34b018e1c1402f829304a1031e010812504fa23a403b834b025e095402f838300c6221c0b480af004e1d9c063883918aa27543a48935050a0914217805301390a162838a23078500860a28021048909561a5812f04aa0f3a010c077028600843b3427d8a7614a4122425180ee281412c825100d2089c3b386ad0489029e05383a50d421a8c29e832906b623a44588afb0b522ccc158828d110d029e2fc827d050a22741d2870310de) (ReplayFast.packedGroup 6 0x77e300805683b70d5c02b41d186a2015a0b8c23506c9022e1b3808a82ab074402b41438a3e12443c3874b0285053e3d38787018228ba095c35908c5007e349801f02c504a65bf88ee81532074074884c814b04a4052812a80df01bc39f403f83de067a00ec15500ae1a1c4118171103a0ce400088210d0220e41bd8653003a20bc53680c314d60b9c1fc80b90e82053c0a4401d80c205c440e851702aa015c34388230672000441082a50d0220e41bd8adb08421f9441384cb07ce03045da84910be21df43c38757007e02a4023801c82e3115456d41558d0e2b6c341807d8c0a0d64149827515ed0006000807d05f20e7207ec35901b227b203ec001104a011441c83a502160e7416982b101720c8c00d83b3105e20c425e83f51046152401580fd081100060ef88250b2a05543438adb104617fc648881d053e0cd4000882f184e0922000c1550d0e208c0ef882515b617fc648881d05f219cc19a829f08421a0c33c865700c22cd403e836b1072165425e87e5104e259c245883115ee0fdc2a6805702b611bc0b881ef03e60b6400083670be2076a0aac1df104a0be4030815512ce20bc58287a5126a079c3b0881c83cf0d6c228415583be20940fd805700c20be43398b3500fa0dac41c8595097a1f94413883107f607b41fb854d1362208c40e867f06720a7c0ad846f02e207cc05f80010be2182c0ec40018002114a05fc45702a9000600080bf03cd056e39184a2827f11bc22981f302e101f6340815b13160d8403e813f1255077e02283a510720bbc0ef839918fa1b2c3048613041a122c35085ed0bfe07640da83f7086d083602283a5107213e440e882f041a0b2a0efc595008a0e941d58823111a10242f687470d461a8448e85ad03be0d7c29e821483bf011441c8219122e184c10b41d5870a31f40ea827903be07aa109c64b0906088a030c21b10720114412806106520d6c1a7881d1046084c17182f910420dec1358821026604b4418882f184e0e9a109c21b107201144128061069e208c14f867f06b62074194839d042612f4099812d106220bc61383da84270e745d3882106f62b52030c0610d5217fc56d86a480c3087c10985f902c220bc0dd881d043620e40228825081a208c6138061041a050a030c0b900c1087e10985f902c220bc0dd881d03822b6c10d8839008a209416886a3081a0ac45d38329104620841bd8a0105ce1d3c486832c8437086c10f821313e60b44337421f8d0226542ff85f9036a080c1d985950bda086c10f83dd047204b4418882f127208243ce421f8bfe17e40da82030d02189c363421b84361a044ca85ff0bf218940da82030d8d086e0b08213105e107c41884c101722db41bb83f7149d086605683a10d02180410c82b504e6020c417821b0241084e1d7821284370e3c1cc8823104a1024106c20d0e8d08663008681071e20941cc88230d5625f44ca835d103a10243a48747126a247410c80b901b61d84417848b194e03b426a8aa712cd086634080cf0136165430985ad042f122c10ac3e7105d06c614f81b0842707040da42119502015a0c3c9b9136e11b20b9c24b02e505be36b8824828b12f43498205081a05141a2816e828b081429c8527081a1a4c24080c7028a05be2fc844c828b066405b82e90bf21e02013c5391329008e1a58691023e0f0c0a2816f0046018c013416d90c620c20b5c26711e103860b580218d562f044428107008a22bc2688a6d11de153401080e082d708d402288af05f2259c5d3819311de01340b5885303320e7425681ef1562046c19c82f082d7015c2718837009a12f42a68663102a0084070888505e60e7418d83f70b2a12b408d8b2303e619fc5018c59053e0fa41f2874113ae0a6c2f8845281c3099c1ce4021809a230440a82e305f22214074822f01c201c405d80b100920082036c12d023e06fc1ef83d7093625ec216856900e6061c0b6816b06ae01b2046c08d03821dea046cb5d03762122043c08d010d038638787110e261d743cf86ed01c21294197864b08de2d9c22d85ac841b2474582420b92462aea104c66707ee1d743d487f50ffd01f61c7807d0316025e04b8b6084030a4c02b41e384060e7c21280ad0d9507761f08a12837b02e4050839c836f11a41f3859507ee199c10b41af80e606bc0c580f4836718bc10441ad8bf6082a03dc07b126506a63958056833b0d6402b4193825a19ca098c75d08de24fc277825681cf0fdc12b84a908de039c223412384e61a0c34282f7074903b6309819d16d9033e18e81210c6a01e404d40a9867219fc60f82a7026102260d681bc805300a401288a6805300a4001835b0112033c4d8853d0d5217fc1798ada805300a41ad80028053000c01480898a7a1aa404489b08053000c076853d042a081408d86a913621a0c34280290bfe0052014c5ed053e015c19980cb01a6033c0578a7309a20adc3a087490e8e00a438a86ed123a278c0268c2315e608341088b4b0326097405440ed81da255c29e89a916b503b629e814d023e0dc407686550d061a140d4812d024506a629e86a9142e228421f83ef01960b5c0b7419d8d9206341f8417b8a92095a0b4c11f07a502161e683cb036601e202cc399076d015e02b8beb10ca016402b81a910ce131c42e82f3009a05ec06f80e910ae05a459a82f901720fdc25685951646)) (q (ReplayFast.packedGroup 6 0xd9c0a582b101b6012c17d82e30022000c00a800b0826107c2ca808710fe004c19e80910c9221c404981c3056a0f5c2838231110a05840dd80808123165415b89d70e8217b42fa8209110a048c43e40138022000c02582e305f6052c158836701b60054005859516da087420f8613035a083415a823f0126013c08d821b06562a846098012810f0a7456a809106520cf41a0822511dd00561b3830504061b1c30d80fb07be00341cf83af07860ad44e680930236004e35585950812223456a8741001e082443f400b86ce052c158804b05f600440018087056a07f40498b13002a002c0098a4715a9021e0a582b100960bec17180110006021c0dc80fb016a09ec1cd8637107e21c42f689d6810f0d9c1eb800d03fe01762ca805d10fe2c4c23081d3010321f4166816680bb0a7456a8091156e074c3c0404b809619ca02bc3f70b2a0bbc015874303e208f425687b10f561ebc14382810be617bc023874b0f3e1e3c15b85ad0c9e22e420085530945012e0c9802b0022000c25e814b026630c41ce859500962fac4708807116a123402683f719722c8c25681d507ca0fa40f981f70236102444680d10e820a1c3ae87a901c604dc225404b873a064c008814b186204cc25e87e500c220c44178837134e0f9c234802b04162c144ed8cb905361e72008c05d07f20594025805700221d34012801703d221fa00bcb050f4a1dbc3ce875d07ce0fdc64e84c108d21ffc0a584030ada18fa008c01700ae012c02e83f902ca16544188821002204bc0c9811f004a20740608166802f015c025805d07f205941d586ab020e2fac17980250326004403a887f046a005c11180e480af012c02e83f902ca0b04173829900ae021c4188b85016e0204431408780ba0fe40b2804b00ae0a6405785df01be0b9c3a68025001201be06080411376213202bc1f905ce0a741ff809103e21ec41b3827f0e960f2c1948a6a809701741fc816507561aac17182fd00ae0a740fc85df0066021c41883ff012207c425680ef0f62097c025874b0702280c037408780ba0fe40b280570532177c17e82f905c62fac5c280e9016e0094040c729049624344c88081112a29aa02bc2fd05f20b8c02e83f902ca0eac43f882117d6009400b80b7107a00e4636835b01020ca444288710bea275a00bc3f70b2a13240268b2307d212b40fb81f310ea005c19482bf0d761d2438a876f021e021c0714017809a12b40fb84c90fe221d41d58039012e015c4428255002e0afc0c881950e8e01bc597409787ee1654264804d16460f9425681f70056042401d834510e21d044eb86bb026217c40c88195088d017604b82f905fa29b40128cc9012e0be417e8a6d004a0f9c02e83c100f208041e2856102121b3408d81210b2a02cc05e81b0812f259c1ce802502a61a0450f80970286057c09a4153873a259c0128c4902a60a5c02e817d02872fac50e882080bb287c02e40f38182050a02ec21502ea0b8c1608a6d004a0f9c059812101720c24079805d138a17b40da811b0b62083448f8a02816702cc14c883701821a040f3881c842b0b040ebca6d03972fac0124175858229b40128135073a057e5f580b385ce0a6458280c10f4e20743a580810166046a09ac2c114da009409a88370d020e740f3881d01820a6209ac2c114da009417980bd073a2c1448f89d481ff099c03a40f3824202e40ba40e5816e092a05dc41d017501d60018693026a0be40af80970396004430d8b3501e601d204bcb3501720e3c17c80e516c20b7c04b8657176d039659a82f901fe01e45618c1903ae186c31285990302023c07241d785f21b3c257867281cb0e3c17c80e502fb0d8433940e58cae1a3416c821504e2075c10b4011871e0be41fc81cb02ca186c0088097153e039204bc38f012d004600882ad02f9057e17c839d05f2057c41c892d173e009447887a106f9057e00f82f905e61344026830d10aa08a418d85f5113a0a7c4eb4135910e000c0af80250e9a29b4410887f09a204d20afc2550a2a2fac41082fd073a2c14265863f0f4a191c49a85e90ec2057a12ac329069200e209ac7f110ea000c3a6810b104201342ca82f307ee12b459181f303ee0f941f481350c12017408d8871066e275c18685f502bf31b401c413587ee165401585b503b21eac3d785ef0f3e1dbc3c78459026902ee34480ec81630bb411780b3017602c43a08749124a1c54024815e83970e3c4cd81ca84a300541284223890200a4111416f82de20da129cb1109aa101421a849684a3004c005802e849b1a2c4a74235910a08d441b424b87622072017c02f0f7909261fb84c90b2a2c8a11ac26711dd082e1f381f907fe0fdc33488050f56082c53885f316061dfc3cf804705b5036634180d882cf0f9c0b3416b832619cc0a58afa825720e444380b914da05aa02bc12b00ad01f603e805681fb03f402b40238046015a03dc07b00ad00a611a80288107020c02b41ad835a015a04ac09500ad09161488056845308a402b4005800a015a084c23502110906126805684730e8c02b40d981b2015a064c235019107ee0fd8056846f0fb402b422d8e06015a113c235134908964be80568447248402b4147846a051a110cb8700ad087e57b805680c7018c02b421b8442015a10cc22700ad085e1298056842b08d41b1420d8bf6015a0f6c60300ad) (ReplayFast.packedGroup 6 0x1c3427584450f621cc4035401b802a004c27182b100361d0c3d5879f0f621d2c2ca892d05c624bc008800303e212b420485ad050600c408d83d5046e009c02580571109009e379874b14d60eb4500401b8016127405d84c5002624b417184e3056224bc00d81f90096009c2f685ef110a15dc4ca402787ee278c4eb81d90f3a193c43886090eba1a340bd86c680371aac005801309c60ac4015892f03e6009c49682e30b2a13141fb8037003611c41518035002207e40fb804700960adc3a087490eba1dbc12b81251789012e009892f0022000c1948233067a0c5411240478006275c4468233067a08dc08d402783f221d200dc03507ee1654370801b0f6e278c3ce87a9004d00de1f480471645006e01a83f7098a1654370801b0f6e295c3c68793004f055c2da401b88ba116c5908124802b00ac45a88070026002c00880030d560bbc00a811b053e10243a087490e8e1d743d4876f0dda2474035801b05f62e7c1ce87a111c21654446874307ee04c45ff85ad048e04942ea81f303ee116c22580eb0e31006e008800305de11e400986ab00350056008800305de11e400986ab002a006e1b9800f90fa0a7400789d6802b1a34009800b05f62e7c00d83990552169c2e288e10d96037c0f7854912ed004e00580110006009c009810b002a29b402740158022009c005816f002230c401b811b002a00440818002802b002c0088003186200dc08580db004e00542a48bbb0096182436b802b11de044c2ca87410f522ffa025cb6d0d8e1b3434580ad0422094200ac027001600440018c31006e046c14f802b02160cac029804b002a205446088ef02260344268804d13ae09243a08287050217541f2875d01cd014e26a8bbc80971b5c477811309a20fdc0c740378902009c005801100061a3402d839918fa006c15485410d9618242a4804b006e016402982c5049a11cc23b83f10af6062c0ae405987321a3412081d109aa016201bc2f50342089c36b84d1009a0bc401b86bb089e110a027c0110006002c013804e80b729b4013800b0022000c085804f8dae08d2025c00b0022000c52280278022000c355804f023608dc02e804b0056009c65381e10bda135402d8c3107f20004410829d058e1d043a38925123a278c09080b9063e29540cf405b8022000c027811b00ba012c01381e109aa11d420e806506521a0400581a10216016c1cc82a9058a014c36540278022000c027811b00ba012c04080270bfe0942040c04f0236017402586810016184c0768c7d14d901960088003009e046c02e804b0d0226e435187370a4e17e4128405d8d020d543738beb030d012e008804b0006013c08d823700160cf402e882f10960684178405d97d60a340008820809f1a0400580110006013c000805d09a201345f582e5181e11aa02ec04f00ba042c06d8aa880bb013c008800300020bd400580bb004e004402e8002804f1aac653802704a1017608181de809f002c0088003009e29b405d810b065601741b48ad480bb0cac410857703420b94116805b85e2092a027c04b0022000c65c836906562b52025c6810016004400180b90562033c1d983fb0bf217fc2ae8250802b002c00886d70005004e5228beb00b5002e025801100160bfc02780150732046c001888d00260b9403085f5106d004e00880030016013c00a804b05fe0b541d08399023602b415a805d00ca22342f682e3035a020c00986c503c610a4128406588121d1c48e87410f5222342f6859501b600ac582882f05ca020c30486c517fe190a02ec04b0022002c17f804f002a0e6408d80030cda04b4099816d00ba01943d8874b081101960158595111a2ffc2f68609013501760258011009e0b8c00186890025013e02580b905621194050403780560fdc1dd874b0b7e19343278c64802b1504005804b05c600ac00880030b2a004c23e86c90d96182430d8203043a013c15a8251006e046c1958409111a1d043a385ed0f5224742da8b0507ee238409681e5002900de00880030016150402582e300261b2c10182510d92186c10e804f08fa0bfc1548059065200dc336812d066206140d480ab02e2019435a82e1128e07aa02cc2a90642060c02c40378a820044001804b05c6002c009847d0d921b2c17f82a9006e087430d804f056a182404083d7002a02240f685ff00b90206025801100160bfc154800305c6150400986cb03a6014c32f405d82e20322029c4b5020100de101821d0c36013c15a86090022000c02582e30016004c423866f0c56189400a826d03ca10f404e847f000e014a00ac59500560f5c044808f08820f8c2d6879d0f4e1ea43a585b5057e0fdc41880b71099004e2ca80db0caa19e434683150d16098408d8409111a19143a087470f5224742ca85ad084e00ac1238b0500261e04470812d03ca304a009c595006e0fdc3a185b503e61754229400b80960b8c008800305f6052c15880db0016165400986550cf21a04346831504c2046c0e6826f111a19143a3887f10ea1fc444285ef0be611bc238891d00ae102c12389e08027150423e86c90d96182430d8203043a03ec02782b507ae01740098b130f0207e408b83ad03e1004e2ca81e503a607044e68117010221fa005c14b0562036c02582fb05c6004400183670016195418a86890d161b0c130805d15aa0f740fe8b128017))) (q (q (ReplayFast.packedGroup 6 0xb8c05e8a3c801f130c442400980120014006800b000e2bec00180190049003609682b08013001400082e300120be4001804d03b900261a3802b000a0004171800700160bfc0068009004a29b45bf80a3009a04ac3ce878d171616542fa89d70f5221fc5ff864f09920fdc35884a2801b001c00082ff05c60014004845f004900261a381a50f110016002800700c220dc1a38008800b001c000800b107201140018005105e04b4158859505f220840fc8b7514d61d043a387a90dda24742dc8141131d00260038005105e00040058839008a000c17c8061106e0cdc1a480cd103a29b403640058016001c41c80450006018441b8481001a08040048329066e0d2408d881d0356047c1108023000a017c0e98063036a086403d40098016001c41c8045000600341008061106e000417c882105c629ac3a08747121e24943ab891d0faa0024007881d023e08841b38ad50d6e1c2c05c81ef064a2bac1b380010016001c41c804500060be4410829d00c220dc33d88270bda18ec15a81fd00be06d408d84e90271003e0038061106e00040058839008a000c17c882114d61d2449a874b053a147c06083e7029e084c247400d800e018441b8001001620e40228003068e0be44108a6b0e8e24742fa8aea8003003420d80010da20052006c01500021b440088007001a064c417400d8022001c41884c108d2005c00380110002003400183e7003608040078245103a03cc08d401b87ce000400380110fca005433d800d000617d41ec85e90b62207428e850f0f3a1e9c3d2831b0e9624d408d8a59007a0b3a008c01500021b44006800317d6004200cc5f507ce02f400c84170c9e192c4e08c6a803317d43c387830e9624741078c6a802f0004006800306520cdc042811b00be071c11d4015801a000c00a8193004a002c0038af0802b002c0068003000e20e4000801512ce009428a801f00ea02f406e8242802b002c00680071072000447880ff073900460c98024801f0034001820103b605a2000c673001a000c000812d004a001c0078beb00c1003e0038a908003003c0068003000e004441b801d03ce0e7440e8015105e031c4b3811b0002030a00acb0514421e92008c00f001a000c0038beb004a259c1ce80110402005c00a819905e20ca419a83cb02360e0c11b8234802f0034001831b0452076c08d805506f6056200ac00d000608041ce800710a6092c11b81fb033a077c04a81a6802316544b38beb05e6013426880e10052098c12587e9108621342a683f7017e2c8c1f4807f07ee1654015829f0cfe0ccc4eb815b0be204fa007c00d0006001c005883911fa19cc1d280a7097a07ec42a804d05e60d14186400d801e1b5c006400f801605aa006c00b008a001c57d8839009a23f403483a509a2002c02280a710aa001c41c82f5006a0c32004c5f307d614745a285ae800f001c3a68007004a287c17e839d00220b9c17e80170bbe0a6400480df015e01ba003c0070022002c0018045001a0e940538855001e23a41f384cb0a2e002c02280a710aa019c01a864b0ea5003e02283a50016138c15880db0bbe00d406f8a6b0eaa1d0447887a907fd0036001800b14d1001e008814b000e0ac400182eb0016011416080db001a1a4c1d2803500d20a34007400d8bbe037c0fc82eb118a2064160816311fa0a3400780570131001e0a580110582002c17e81c50cee02e400c807707a61d3400382b5075200341eb831b069e13d44888547023a2a5a003c2fd029619dc00c8077038a006c00882c101ea001c50f8104800f001c02880a4802300440a5801505fa19dc05c801900ee0d9c01680270022052c00a82fd038a19dc00c80770036002c15a800d07ae13d450f8568804f0bf406a8017143e21fa00dc073031203d200cc1c500f218c40d7800c802b002c0018045110e006c02382fb0032005c05c40118016004400a8003008a221c17d839c80330bec2d48676802b004417e839c802709dc44340118026046c008804500060bf400a840d069e06cc3384015802201140018013023609dc1c182fd135603dc03c83d102322e9a008c00b0036004402340138602011c0198013002a006c00c80450d061a140018a1f10fe1e042ca83e702ee009c03e40478016011c0018045110e24bc47440478e9a0092019c013002a006400d8045000607ec50f887f0b2a0f9c0bb802783620d6c060884c8037002c4438b9f11e1005636b86d100e9004e00583f704b6004644382fb002d002e0088003004e1a0401a8033002a004c00582ef051a006c1f381b7160a1e9c3a58409056e0b2c08d864f05860d5441e8b9f109900d6194833d044900ce00981c90561009e00880030016004c013849d07f206f400a800b0066046c34684bf036d00ce019849d07f200d418880110006002c00a86d7006a2214195828c806b0054019801305f6005c1ce40338022000c009800b004f1b5c00c401b802a132c005401991de137407c4015802a004c27182b10b2a036c49682e3125e041c00580110006006c01388750fe221fc0258473022a0c145888c61092e00641f184350b5a2c4c3d385410eca1d2c1b382b7057e073415082a3018a05340cd825307720a0c11b40278026138c15880db125a0b8c08380110006177c14c826f0066037c04f811b0eaa1a34043836706da0dbc36480f10c12) (ReplayFast.packedGroup 5 0x1417c801314da23bc26380e907f208d402680b9078e08bc038844d015e07bc0cf8149049e19640c081728023003c0038011106d005600286d1001e003424083ab0052001c00082f9000a008441b4013829a0eac4108887007231b41ad86d101c1003e009800d000e000417c80050016003c41088870da2098c442821f01b215da007c00d000e000417c8a6d00020a741fc800d090200ac00282e3000e002c4d088390fca209c418800f0a9a007407e80c7068a049c08d830f0e8219fc1bd892501721f6c35e86b70c1200fa009c00d000e000417c8a6d000a0b8c005881d107a215442680a9098e092c1fc80b90562013403881ef033e052430486530da2214c0fd814502360dec088400d8016001c002800d039620e46228011800e00740f3400d800e00940068beb1039003600082f9000a002c0068013053a0014005800700020b8c012800d001e06642668c2700220d241c940118016001c002800d159a003e6228838801b00040038c27004a001428b82e3001a00740fd80dd00750036012800d000a066401284cd000e00040a680d7184e145c1718301046e0d3c563840d04560d1401d843b05720c340d1874907fa1c44018804100861c6c49a84e9028e04345a3815102fe04f40bc813b039e1b7a006c0050332000417c82e3023621c419a804d146d00263688005800a003c0e580070002003c17c800d001208e45368235040200ac00282e3009a165400b80110a0e06fc12580b705320afc3f8887510fe11843a087490dd612b426483f70ba61d7438a85f303ee07cc01b84530029005e1d583370692095408d824b01160562008c009001a1654002804d025a000400782f900560b8c003800b1826119c008824b016e0a6415f887510fe1d043a484ad09920fdc3ae871503ee07cc01b8015894e2d540714011823e0f7c110818d0dfd003e004800500020b8c003800b0006011457d812d001a165406d804d00d20d0400788f109920fdc6078b2310aa0f8c0df849b0926034c0658467005e282c0aa400f88e61d5460980df037e21540cb80b711150026003800b0012003c001804500d22bea007c01100020be40028007001e075c43f400f8022003c000802b000a0b8c003800b053a07e45c287270e522494486879f002a04a443188f1040e0584102401580020a7406d82f9000a0b8c00383b5004a02f415d4011800e000417c800f0012127411a800105f2001402684c907ee099c2ca8beb164600941f1812d02c207842498ae70caa09ca007c2b102660004004800d004a001405c82f907f20f1c4318011001e0ca4199834502362b1c1d7808c802300340128001000a)) (q (ReplayFast.packedGroup 2 0xbc2004c0050002000c0058045014e2dda000c00500020b8c003800b07560be4015800d001e29b400980091032231441c80a711e223f426380e9003e29ac02687410e9201c405889250e2a07d42078b6300920e02004c00f001a0054004853d043d002600480110002003c0a6800d002a076c005800705c6) (ReplayFast.packedGroup 0 0x58001000601140048855000a001c41c81a1067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h36 h50 h56 h58 h64 h84 h90 h100 h114 h120 h122 h123 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u50 (R u26 (R u20 Z879 20) 26) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z964 u84 84),(R u36 Z1833 36),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u20 Z1187 20),Z2117,(R u121 Z3132 121)⟩,⟨Z540,Z1447,(R u101 Z2317 101),Z3386⟩,⟨(R u71 Z740 71),Z1577,Z2465,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1053,Z1905,Z2850⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u26 Z1244 26) 57),Z2185,(R (R Z3205 u122 122) u128 128)⟩,⟨Z593,Z1496,Z2356,Z3483⟩,⟨Z777,Z1598,(R u121 Z2529 121),Z3778⟩⟩,⟨⟨⟨Z141,Z3965,Z141,Z141⟩,Z1105,Z1957,(R u57 Z2921 57)⟩,⟨⟨(R u26 Z459 26),Z4099,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1341,(R u36 Z2225 36),Z3252⟩,⟨Z629,(R u26 Z1513 26),Z2376,Z3563⟩,⟨Z801,Z1637,Z2627,Z3835⟩⟩,⟨⟨⟨Z285,Z4006,Z285,Z285⟩,(R u7 Z1139 7),(R u120 Z2053 120),(R u57 Z3010 57)⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,(R Z1393 u123 123),Z2262,Z3322⟩,⟨Z690,(R Z1549 u90 90),Z2427,Z3615⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z978 20),(R (R u36 Z1844 36) u52 52),Z2806⟩,⟨⟨(R u7 Z340 7),Z4050,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1206 u56 56),(R Z2138 u58 58),(R u121 Z3142 121)⟩,⟨Z547,Z1476,Z2330,Z3422⟩,⟨(R u71 Z748 71),Z1583,(R Z2482 u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1064,(R u37 Z1912 37),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2195,(R (R Z3210 u122 122) u128 128)⟩,⟨Z597,Z1500,Z2362,Z3509⟩,⟨Z785,Z1605,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3784⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3970,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1111,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,Z1363,(R u36 Z2232 36),(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z647 u69 69),(R u26 Z1519 26),Z2382,Z3569⟩,⟨Z805,Z1649,(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨Z290,Z4010,Z290,Z290⟩,(R u71 Z1158 71),(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,(R u26 Z1397 26),Z2276,Z3331⟩,⟨Z699,Z1554,Z2434,Z3652⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u50 (R u36 Z1728 36) 50),(R u101 Z2746 101),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u20 (R Z996 u18 18) 20) u52 52),(R u101 Z1891 101),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1222,(R Z2143 u58 58),(R u121 Z3150 121)⟩,⟨Z571,Z1483,Z2336,Z3433⟩,⟨Z759,Z1588,(R Z2487 u128 128),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1073 u69 69),(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨⟨(R u26 Z443 26),Z4078,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u121 Z1280 121),Z2207,(R u64 Z3219 64)⟩,⟨Z605,Z1504,Z2368,Z3515⟩,⟨Z791,(R u64 Z1615 64),(R (R (R u50 (R Z2567 u18 18) 50) u52 52) u58 58),Z3792⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3975,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1124,(R u101 (R u71 Z1999 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z481,Z4118,Z481,Z481⟩,Z1370,(R u36 Z2241 36),(R u64 Z3267 64)⟩,⟨Z675,Z1534,Z2394,Z3577⟩,⟨(R u1 Z823 1),(R Z1657 u128 128),(R u124 (R u120 Z2678 120) 124),Z3874⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4034,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,(R u26 Z1406 26),(R u37 Z2294 37),Z3338⟩,⟨Z703,Z1560,Z2439,Z3660⟩,⟨(R u20 Z919 20),(R (R Z1759 u100 100) u114 114),(R u50 Z2760 50),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,Z1030,(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1229 u84 84),(R Z2168 u122 122),(R Z3183 u58 58)⟩,⟨Z579,Z1490,Z2343,Z3449⟩,⟨Z771,Z1592,(R u57 (R u50 Z2497 50) 57),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R u101 Z1938 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z453,Z4088,Z453,Z453⟩,(R (R u26 Z1311 26) u58 58),(R Z2221 u123 123),Z3226⟩,⟨(R Z621 u5 5),Z1508,Z2372,Z3531⟩,⟨Z797,Z1627,(R Z2618 u52 52),Z3823⟩⟩,⟨⟨⟨Z264,Z4001,Z264,Z264⟩,Z1128,(R u36 Z2029 36),(R u121 Z2942 121)⟩,⟨⟨(R Z490 u90 90),Z4128,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1389 u123 123),(R u124 Z2255 124),Z3317⟩,⟨Z682,Z1541,Z2414,Z3594⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z3879⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z3105⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,(R u124 Z1427 124),(R u101 Z2310 101),Z3373⟩,⟨(R u7 Z716 7),Z1565,(R u64 Z2451 64),Z3670⟩,⟨(R u20 Z926 20),(R Z1813 u100 100),(R u120 Z2781 120),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z966 u84 84),(R (R u36 Z1839 36) u52 52),(R u120 Z2795 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4045,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u20 Z1193 20),Z2119,(R u121 Z3136 121)⟩,⟨Z541,Z1469,(R u101 Z2320 101),Z3388⟩,⟨(R u71 Z742 71),Z1580,Z2468,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R u37 Z1908 37),Z2858⟩,⟨⟨(R u1 Z405 1),Z4068,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 (R u26 Z1245 26) 57),Z2191,(R (R Z3206 u122 122) u128 128)⟩,⟨Z594,Z1497,Z2358,Z3486⟩,⟨Z778,Z1600,(R u121 Z2532 121),Z3780⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3966,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1106,Z1958,(R u57 Z2922 57)⟩,⟨⟨(R u26 Z460 26),Z4100,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1358,Z2227,Z3253⟩,⟨Z631,Z1514,Z2377,Z3564⟩,⟨Z802,Z1638,Z2630,Z3837⟩⟩,⟨⟨⟨Z287,Z4007,Z287,Z287⟩,(R u7 Z1146 7),(R u120 Z2057 120),(R u57 Z3011 57)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,Z1394,(R u124 Z2265 124),Z3325⟩,⟨Z691,(R Z1551 u90 90),Z2430,Z3616⟩,⟨(R u65 Z854 65),Z1712,(R u101 Z2738 101),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u20 (R Z992 u18 18) 20) u52 52),(R u37 (R Z1888 u5 5) 37),Z2817⟩,⟨⟨(R u7 Z342 7),Z4051,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R Z2140 u58 58),(R u121 Z3143 121)⟩,⟨Z567,Z1477,Z2332,Z3425⟩,⟨(R u71 Z749 71),Z1584,(R Z2484 u128 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z431 65),Z4072,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1276 121),Z2200,Z3211⟩,⟨Z598,(R u26 Z1501 26),Z2365,Z3510⟩,⟨Z787,Z1606,(R (R (R u50 (R Z2563 u18 18) 50) u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3971,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z1117,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z473,Z4115,Z473,Z473⟩,Z1364,(R u36 Z2234 36),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z651 u69 69),Z1528,Z2383,Z3570⟩,⟨Z806,(R Z1654 u128 128),(R Z2644 u123 123),Z3861⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,(R u20 Z1399 20),(R u37 Z2278 37),Z3333⟩,⟨Z700,Z1557,Z2435,Z3653⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u50 Z1729 50),Z2748,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u101 Z1892 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z366 71),Z4056,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1223 120),(R Z2164 u122 122),Z3158⟩,⟨Z572,Z1487,Z2340,Z3436⟩,⟨Z765,Z1589,Z2488,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),(R u101 Z1935 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u26 Z446 26),Z4082,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1282 u90 90),(R Z2217 u123 123),(R u64 Z3220 64)⟩,⟨Z606,(R u26 Z1505 26),Z2369,Z3519⟩,⟨Z794,(R u64 Z1616 64),Z2594,Z3806⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3978,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1125,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z484,Z4119,Z484,Z484⟩,Z1372,Z2250,(R u64 Z3268 64)⟩,⟨Z678,Z1535,Z2395,Z3578⟩,⟨(R u1 Z825 1),(R Z1658 u128 128),Z2700,Z3875⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4035,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,(R u26 (R u20 Z1408 20) 26),Z2299,Z3339⟩,⟨Z704,Z1562,(R u64 Z2443 64),Z3661⟩,⟨(R u20 Z921 20),(R (R Z1761 u100 100) u114 114),(R u50 Z2770 50),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R u101 Z1899 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z370 71),Z4063,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,(R Z2169 u122 122),Z3193⟩,⟨Z584,Z1493,Z2345,Z3456⟩,⟨Z774,Z1594,(R u57 Z2499 57),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1098 u18 18),(R u101 Z1939 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u26 Z454 26),Z4090,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R u26 (R Z1312 u18 18) 26) u58 58),(R Z2222 u123 123),Z3231⟩,⟨(R Z625 u5 5),Z1509,Z2373,Z3534⟩,⟨Z798,Z1633,(R Z2619 u52 52),Z3824⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4002,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1132 7),(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨(R Z491 u90 90),Z4129,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1390 u123 123),Z2256,Z3318⟩,⟨Z683,Z1542,Z2418,Z3596⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1692 65) 101),Z2722,Z3880⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,(R u124 Z1430 124),(R u101 Z2311 101),Z3382⟩,⟨(R u71 Z733 71),Z1566,Z2457,Z3689⟩,⟨Z943,(R Z1814 u100 100),(R u120 Z2783 120),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z967 u84 84),(R (R u36 Z1842 36) u52 52),Z2799⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u20 Z1194 20),Z2126,(R u121 Z3137 121)⟩,⟨Z545,Z1470,Z2325,Z3390⟩,⟨(R u71 Z745 71),Z1581,Z2470,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,(R u37 Z1910 37),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z415 65),Z4069,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2193,(R (R Z3207 u122 122) u128 128)⟩,⟨Z595,Z1498,Z2359,Z3501⟩,⟨Z779,Z1603,(R Z2537 u114 114),Z3782⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3967,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1107,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,Z1361,(R u36 Z2228 36),Z3257⟩,⟨Z635,(R u26 Z1517 26),Z2379,Z3566⟩,⟨Z803,Z1643,Z2633,Z3839⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,(R u7 Z1148 7),(R Z2059 u100 100),(R u57 Z3012 57)⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u26 Z1395 26),(R u124 Z2268 124),Z3327⟩,⟨Z696,(R Z1552 u90 90),Z2432,Z3619⟩,⟨(R u65 Z856 65),(R u50 (R u36 Z1724 36) 50),(R u101 Z2740 101),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u20 (R Z994 u18 18) 20) u52 52),(R u101 Z1889 101),Z2819⟩,⟨⟨(R u7 Z343 7),Z4052,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1212 120),(R Z2141 u58 58),(R u121 Z3144 121)⟩,⟨Z569,Z1478,Z2333,Z3427⟩,⟨(R u71 Z751 71),Z1585,(R Z2485 u128 128),Z3721⟩⟩,⟨⟨⟨Z87,Z3950,Z87,Z87⟩,(R Z1070 u69 69),(R u101 Z1932 101),(R u120 Z2897 120)⟩,⟨⟨Z436,Z4074,Z436,Z436⟩,(R u121 Z1277 121),Z2201,(R u64 Z3215 64)⟩,⟨Z599,Z1502,Z2366,Z3512⟩,⟨Z788,Z1608,(R (R (R u50 (R Z2565 u18 18) 50) u52 52) u58 58),Z3789⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3972,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z1121,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4116,Z477,Z477⟩,Z1365,Z2236,(R (R Z3262 u123 123) u128 128)⟩,⟨Z652,Z1529,Z2388,Z3572⟩,⟨Z809,(R Z1655 u128 128),(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u124 Z3098 124)⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,(R u20 Z1402 20),(R u37 Z2285 37),Z3335⟩,⟨Z701,Z1558,Z2437,Z3656⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u50 Z1732 50),Z2753,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1025,(R u101 Z1895 101),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z367 71),Z4057,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1224 120),(R Z2166 u122 122),Z3166⟩,⟨Z575,Z1488,Z2341,Z3437⟩,⟨Z769,Z1590,(R u57 (R u50 Z2490 50) 57),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u101 Z1936 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u26 Z450 26),Z4085,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u26 (R Z1309 u18 18) 26),(R Z2219 u123 123),(R u64 Z3221 64)⟩,⟨Z609,(R u26 Z1506 26),Z2370,Z3521⟩,⟨Z795,(R u64 Z1622 64),(R Z2615 u52 52),Z3809⟩⟩,⟨⟨⟨Z247,Z3979,Z247,Z247⟩,Z1126,Z2011,(R u121 Z2940 121)⟩,⟨⟨(R Z487 u90 90),Z4122,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1373,(R u124 Z2252 124),(R u64 Z3274 64)⟩,⟨Z679,Z1536,Z2409,Z3579⟩,⟨(R Z833 u18 18),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3876⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,(R u20 Z1411 20),(R u101 Z2304 101),Z3341⟩,⟨(R u7 Z707 7),Z1563,(R u64 Z2445 64),Z3663⟩,⟨(R u20 Z922 20),Z1765,(R u50 Z2771 50),Z3907⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3939,(R Z61 u18 18),(R Z61 u18 18)⟩,(R Z1046 u5 5),(R u101 Z1901 101),Z2843⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,(R u57 (R u26 Z1239 26) 57),Z2170,Z3194⟩,⟨Z586,Z1494,Z2346,Z3469⟩,⟨Z775,Z1595,(R u57 Z2503 57),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u18 18),(R u101 Z1940 101),(R u57 Z2919 57)⟩,⟨⟨(R u26 Z456 26),Z4093,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R u26 (R Z1313 u18 18) 26) u58 58),Z2223,Z3237⟩,⟨Z626,(R u26 Z1511 26),Z2374,Z3545⟩,⟨Z799,Z1634,Z2623,Z3830⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨⟨(R Z492 u90 90),Z4130,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1391 u123 123),(R u124 Z2259 124),Z3319⟩,⟨Z684,Z1546,Z2420,Z3610⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3881⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨Z535,Z4167,Z535,Z535⟩,(R u124 Z1439 124),(R u101 Z2313 101),Z3384⟩,⟨(R u71 Z736 71),Z1571,Z2462,Z3707⟩,⟨Z958,(R u36 Z1822 36),Z2788,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z968 u84 84),(R (R u36 Z1843 36) u52 52),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u20 Z1199 20),Z2135,(R u121 Z3138 121)⟩,⟨Z546,Z1475,Z2329,Z3412⟩,⟨(R u71 Z746 71),Z1582,Z2472,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3946,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,(R u37 Z1911 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z418 65),Z4070,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2194,(R Z3209 u122 122)⟩,⟨Z596,Z1499,Z2361,Z3508⟩,⟨Z780,Z1604,(R u50 Z2547 50),Z3783⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3969,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z1109,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z467,Z4102,Z467,Z467⟩,Z1362,Z2230,(R (R Z3258 u123 123) u128 128)⟩,⟨Z644,(R u26 Z1518 26),Z2380,Z3568⟩,⟨Z804,Z1644,(R Z2641 u123 123),Z3840⟩⟩,⟨⟨⟨Z289,Z4009,Z289,Z289⟩,(R u7 Z1149 7),Z2064,(R u57 Z3013 57)⟩,⟨⟨Z500,Z4138,Z500,Z500⟩,(R u26 (R u20 Z1396 20) 26),(R Z2271 u100 100),Z3328⟩,⟨Z697,Z1553,Z2433,Z3620⟩,⟨Z859,(R u50 (R u36 Z1726 36) 50),(R u101 Z2742 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u20 Z995 20) u52 52),(R u101 Z1890 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z362 71),Z4054,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1217 120),(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨Z570,Z1482,Z2335,Z3432⟩,⟨Z758,Z1586,(R Z2486 u128 128),Z3722⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R u120 Z2898 120)⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,(R u121 Z1279 121),Z2203,(R u64 Z3218 64)⟩,⟨Z602,Z1503,Z2367,Z3514⟩,⟨Z790,(R u64 Z1610 64),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3791⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z1123,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,Z1366,(R u36 Z2238 36),(R Z3263 u123 123)⟩,⟨Z663,Z1530,Z2389,Z3574⟩,⟨Z811,(R Z1656 u128 128),(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4016,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R u26 (R u20 Z1405 20) 26),(R u37 Z2290 37),Z3337⟩,⟨Z702,Z1559,(R u64 Z2438 64),Z3658⟩,⟨Z917,Z1756,(R u50 Z2758 50),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u101 Z1896 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1228 120),(R Z2167 u122 122),(R u64 Z3172 64)⟩,⟨Z576,Z1489,Z2342,Z3445⟩,⟨Z770,Z1591,(R u57 (R u50 Z2493 50) 57),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1078,(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u26 Z452 26),Z4086,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R u26 (R Z1310 u18 18) 26) u58 58),(R Z2220 u123 123),Z3225⟩,⟨Z611,(R u26 Z1507 26),Z2371,Z3530⟩,⟨Z796,(R u64 Z1626 64),(R Z2616 u52 52),Z3821⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,Z1127,(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨⟨(R Z489 u90 90),Z4123,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1379,Z2253,(R u64 Z3280 64)⟩,⟨Z680,Z1540,Z2411,Z3589⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3877⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4037,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,Z1426,(R u101 Z2307 101),Z3372⟩,⟨(R u7 Z710 7),Z1564,(R u64 Z2447 64),Z3665⟩,⟨(R u20 Z924 20),(R u36 Z1773 36),(R u50 Z2772 50),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z2847⟩,⟨⟨(R u1 Z389 1),Z4065,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2180,Z3204⟩,⟨Z588,Z1495,Z2348,Z3477⟩,⟨Z776,Z1597,(R u121 Z2525 121),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨⟨(R u26 Z457 26),Z4094,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R u26 (R Z1314 u18 18) 26) u58 58),Z2224,Z3251⟩,⟨Z628,(R u26 Z1512 26),Z2375,Z3550⟩,⟨Z800,Z1635,Z2626,Z3833⟩⟩,⟨⟨⟨Z284,Z4004,Z284,Z284⟩,(R u7 Z1137 7),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,(R Z1392 u123 123),(R u124 Z2261 124),Z3321⟩,⟨Z685,(R Z1547 u90 90),Z2424,Z3613⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),(R u101 Z2734 101),Z3882⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2112,(R u57 Z3118 57)⟩,⟨Z538,(R (R Z1441 u84 84) u90 90),(R u101 Z2316 101),Z3385⟩,⟨(R u71 Z739 71),Z1572,Z2463,Z3708⟩,⟨Z961,(R u36 Z1825 36),(R u120 Z2793 120),Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
