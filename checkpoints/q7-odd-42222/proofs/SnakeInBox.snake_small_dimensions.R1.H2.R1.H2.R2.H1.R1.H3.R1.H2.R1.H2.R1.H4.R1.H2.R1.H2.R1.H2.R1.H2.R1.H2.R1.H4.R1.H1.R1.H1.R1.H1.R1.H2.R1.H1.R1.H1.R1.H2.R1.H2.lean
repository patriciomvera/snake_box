import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001415) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 139100906021045) (lf 7449960551)) (node (node (lf 139271) (lf 11543371820) (lf 139271) (lf 139271)) (lf 56628540137507) (lf 106115489988768) (lf 8658067521)) (node (node (lf 86321931657349) (lf 15034138710) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486564) (lf 103367511432038939215151126) (lf 3309867)) (node (lf 12550627475) (lf 12148170915) (lf 15504023779) (lf 3277151))) (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 15235080355) (lf 9298023808194401632412) (lf 1657395038999150640)) (node (node (lf 5435957261) (lf 126455917625396) (lf 5435957261) (lf 5435957261)) (lf 8486322024707295297670) (lf 6912925767) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 138553901154406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702699) (lf 136903762043033) (lf 3506487)) (node (lf 8117288054694580748428) (lf 103915996995733) (lf 1062977070778040516) (lf 3441003))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 29140078338053) (lf 140200686117051) (lf 15168323762)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447385737) (lf 6241755205) (lf 3522835)) (node (lf 48930482233353) (lf 35737416605737) (lf 15101304989) (lf 3506497)) (node (lf 10805829787) (lf 11437512784544503480342) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 84122371432581) (lf 102265856147496) (lf 84122371432581) (lf 84122371432581)) (lf 125906229469349) (lf 35738356162593) (lf 14020102025499227553884)) (node (node (lf 1677893651) (lf 138551351017536) (lf 1677893651) (lf 1677893651)) (lf 102266259726498) (lf 679955) (lf 3178785)) (node (lf 972865490711134356) (lf 864788446912544936) (lf 123710025179297) (lf 3342667)) (node (lf 35736342732817) (lf 11585104751532957909018) (lf 7315742765) (lf 10469212167)))) (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 106115557138605) (lf 140203773452463)) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (lf 88859811120685952352403462) (lf 811075) (lf 3227907)) (node (node (lf 702645114753925252) (lf 138552827412566) (lf 702645114753925252) (lf 702645114753925252)) (lf 8707709976289488437388) (lf 999917878962176198) (lf 3457325)) (node (lf 18143888236557) (lf 12282388627) (lf 1876069) (lf 3375461))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 24741763391523) (lf 35738356244527) (lf 974931)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 5436399625) (lf 3195149)) (node (node (lf 118208171548823) (lf 17047715964) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 1810587) (lf 3440955)) (node (lf 8117414157133615890572) (lf 103366241173652) (lf 1062977070777794724) (lf 3342703))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 88253503491431971867082756) (lf 140200686117039) (lf 1684411688424226870)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 1044931881915957384) (lf 6241755149) (lf 3375385)) (node (lf 10330573011789929414664) (lf 4362477613) (lf 192420910841886) (lf 3342663)) (node (lf 10671579287) (lf 100617327796375) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 117659019165736) (lf 684626317392527492) (lf 684626317392527492)) (lf 125905692565637) (lf 1441222253865320496) (lf 1711438235534458972)) (node (node (lf 29139004497941) (lf 15301640259) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292748) (lf 1728659) (lf 3227941)) (node (lf 1269787) (lf 864788446778294416) (lf 8302034753247350751392) (lf 3473749)) (node (lf 88521357631641) (lf 105016045559963) (lf 7315693645) (lf 11543085063)))) (node (node (node (node (lf 1335443) (lf 2031623) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 139101174472877) (lf 8657952849)) (node (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 827461) (lf 3326211)) (node (node (lf 30238247673875) (lf 2031840) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 999917328870719638) (lf 3424565)) (node (lf 10478164980977407000588) (lf 29140480991253) (lf 1603340847750594596) (lf 3506533))) (node (node (node (lf 11074117765) (lf 15033630744) (lf 11074117765) (lf 11074117765)) (lf 55528357404707) (lf 34638576148527) (lf 1007667)) (node (node (lf 11879456909) (lf 117659958689846) (lf 11879456909) (lf 11879456909)) (lf 1333088032240467976) (lf 1477229061658427460) (lf 3211535)) (node (lf 6715326495144419672198) (lf 16040452263) (lf 122060556353690) (lf 3277119)) (node (lf 4228128799) (lf 1499191) (lf 13208400238163494748198) (lf 3457393))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 140200551866551) (lf 16712007896)) (node (node (lf 14161191059) (lf 17047175226) (lf 14161191059) (lf 14161191059)) (lf 32438613270563) (lf 778319) (lf 3490073)) (node (lf 119307280507029) (lf 4362477585) (lf 140202833862871) (lf 3457353)) (node (lf 14966841503) (lf 104465887019158) (lf 128108541542568) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 16644374568) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 1441222253865205792) (lf 16980345020)) (node (node (lf 3556974613) (lf 2080835) (lf 3556974613) (lf 3556974613)) (lf 130303739125925) (lf 1531274456747098180) (lf 3309863)) (node (lf 1270046982769180699) (lf 3557187619) (lf 1013430876934635680) (lf 3408215)) (node (lf 123705863954585) (lf 846779546229620890) (lf 68726792429645) (lf 12214255623)))) (node (node (node (node (lf 2483101701) (lf 2080775) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 139100905971869) (lf 1657395038999380048)) (node (node (lf 95668115996806) (lf 12080242740) (lf 95668115996806) (lf 95668115996806)) (lf 127005875298467) (lf 6778560517) (lf 3449251)) (node (node (lf 47832447000599) (lf 16644866148) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 5973401625) (lf 3359031)) (node (lf 88521223348365) (lf 1387137825643986964) (lf 130307766132963) (lf 3457383))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 11732412989545260630046) (lf 13651140118577370775602)) (node (node (lf 14026940553) (lf 16644489270) (lf 14026940553) (lf 14026940553)) (lf 128104447402149) (lf 647245) (lf 3326223)) (node (lf 1253401) (lf 35737416622125) (lf 8389369885) (lf 3375425)) (node (lf 6375596059) (lf 11437260579116744491030) (lf 131407143526599) (lf 3391859))) (node (node (node (lf 1677860873) (lf 17046929436) (lf 1677860873) (lf 1677860873)) (lf 99517413531813) (lf 140200551833759) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 15033958464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 663569) (lf 3277083)) (node (lf 88520954912905) (lf 106114751766697) (lf 17114587295) (lf 3195211)) (node (lf 35736342749213) (lf 1531963) (lf 109412288176133265261609002) (lf 3539325))) (node (node (node (lf 86321394720901) (lf 100067101294636) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613411) (lf 106115624304816) (lf 17114710206)) (node (node (lf 3556941829) (lf 15435874383) (lf 3556941829) (lf 3556941829)) (lf 130304812916909) (lf 1531274456746983444) (lf 3424553)) (node (lf 102814874558611) (lf 3691405331) (lf 6778806307) (lf 3277149)) (node (lf 123705863938201) (lf 106115557187741) (lf 16913375460) (lf 12885426183))))) (node (node (node (node (node (lf 286725) (lf 14362402902) (lf 286725) (lf 286725)) (lf 123705863905425) (lf 103916399599773) (lf 7449960495)) (node (node (lf 253969) (lf 117659287601196) (lf 253969) (lf 253969)) (lf 56628540203047) (lf 565315) (lf 3162371)) (node (node (lf 99516339658901) (lf 125358687682646) (lf 99516339658901) (lf 99516339658901)) (lf 8707655931444491223180) (lf 103367511405016791359471638) (lf 3375405)) (node (lf 837756402579759250) (lf 12148170899) (lf 15369789603) (lf 3318163))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 9298010295745849426076) (lf 1657395038864932912)) (node (node (lf 2214731785) (lf 16644472884) (lf 2214731785) (lf 2214731785)) (lf 1384489) (lf 98531217821735768159698950) (lf 3383707)) (node (node (lf 100615582834835) (lf 17047535718) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 136904298930329) (lf 3522871)) (node (lf 8117414157133615939732) (lf 99517816152213) (lf 1062977070778040484) (lf 3211631))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 55528894341157) (lf 106115691372719) (lf 7986798679)) (node (node (lf 1204243) (lf 12482895930) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 7315497029) (lf 3211543)) (node (lf 10330320810210796666888) (lf 26941055115281) (lf 16980353181) (lf 3522881)) (node (lf 10805829783) (lf 93696104730988573316399126) (lf 1071984270166769830) (lf 3228023))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 70922862583857) (lf 1711438235534573676)) (node (node (lf 29139004465171) (lf 17047224384) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 5839151123) (lf 3244321)) (node (lf 972861642219094152) (lf 797232803100295312) (lf 123709890961569) (lf 3375445)) (node (lf 35736342700049) (lf 11585104751532957843482) (lf 68726792478821) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 106115557138589) (lf 16040902830)) (node (node (lf 647215) (lf 16644407340) (lf 647215) (lf 647215)) (lf 100616656707747) (lf 1613893) (lf 3252619)) (node (node (lf 810733704834072708) (lf 17047404630) (lf 810733704834072708) (lf 810733704834072708)) (lf 1433647) (lf 999917878962176150) (lf 3522861)) (node (lf 51129505521677) (lf 12550824099) (lf 59930162520101) (lf 3391845))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 29139809902627) (lf 35738356244511) (lf 974899)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 10920688686960707141640) (lf 5973352517) (lf 3244301)) (node (lf 118209782161559) (lf 12819226795) (lf 1827027) (lf 3473723)) (node (lf 1302559) (lf 99517749035156) (lf 1892455) (lf 3375473))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 88255274378863047984037892) (lf 140200686117023) (lf 16712007896)) (node (node (lf 82814444134824463330082835) (lf 126456320278586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1044931881915941000) (lf 7315496973) (lf 3408153)) (node (lf 10330573015638421454856) (lf 35737416572945) (lf 15101321431) (lf 3375433)) (node (lf 12819095707) (lf 105015642742935) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 15033761832) (lf 756683911430455428) (lf 756683911430455428)) (lf 125906229436549) (lf 1441222253865320480) (lf 139104127525053)) (node (node (lf 1946361877) (lf 15435874371) (lf 1946361877) (lf 1946361877)) (lf 11068532859376786243596) (lf 6241804309) (lf 3309861)) (node (lf 32437673631771) (lf 1466419) (lf 1013431976714764448) (lf 3490133)) (node (lf 106113677910173) (lf 855787295844221098) (lf 7315693613) (lf 11543830572)))) (node (node (node (node (lf 89070240841860) (lf 2031751) (lf 89070240841860) (lf 89070240841860)) (lf 2886000675) (lf 139101174472861) (lf 8657936465)) (node (node (lf 1302663) (lf 102266661453876) (lf 1302663) (lf 1302663)) (lf 127005875314855) (lf 565253) (lf 3350935)) (node (node (lf 47830433718291) (lf 16913268860) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 1777753) (lf 3473717)) (node (lf 10478164982626875768844) (lf 1387137825643986964) (lf 1603336999258325028) (lf 3539301))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 55528894275619) (lf 34638576148511) (lf 811091)) (node (node (lf 14026940557) (lf 15033876534) (lf 14026940557) (lf 14026940557)) (lf 1333091880732508168) (lf 1477229060987322376) (lf 3244303)) (node (lf 7895918115861830975622) (lf 16040583343) (lf 1810525) (lf 3309887)) (node (lf 6375612447) (lf 34638307680295) (lf 13208400242012120989734) (lf 3482023))) (node (node (node (lf 1677795333) (lf 126454307012636) (lf 1677795333) (lf 1677795333)) (lf 125905424130211) (lf 140200551866543) (lf 16712007896)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 58827831877675) (lf 909391) (lf 3522841)) (node (lf 88520954929289) (lf 97318524526761) (lf 123710025162911) (lf 3490121)) (node (lf 8191210140627843104918) (lf 100617260679318) (lf 7315742763) (lf 3441021))) (node (node (node (lf 42334217805837) (lf 138549740404776) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855876) (lf 106115691421873) (lf 139104060407996)) (node (node (lf 29139004465157) (lf 14362001487) (lf 29139004465157) (lf 29139004465157)) (lf 130304812884139) (lf 1531274456747098132) (lf 3326247)) (node (lf 1270046982769172498) (lf 3557187603) (lf 1859683) (lf 3473751)) (node (lf 123708011454623) (lf 855786745484361882) (lf 68726792429613) (lf 12214919222)))) (node (node (node (node (lf 4630585349) (lf 2080903) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 139100905906333) (lf 1657395038999380016)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 127005875364007) (lf 1867973) (lf 3482023)) (node (node (lf 47832446984211) (lf 138553766936676) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 729113) (lf 3408183)) (node (lf 103914654638229) (lf 1387137825643986964) (lf 128108474425509) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 17046896664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 106115691405495) (lf 1859795)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 97318121824393) (lf 876623) (lf 3490065)) (node (lf 18143619768341) (lf 35737416622121) (lf 68725718491165) (lf 3408193)) (node (lf 4228112407) (lf 11437512784544503578662) (lf 131407143297191) (lf 3424627))) (node (node (node (lf 2751602697) (lf 94569274638376) (lf 2751602697) (lf 2751602697)) (lf 95119098552453) (lf 7084410014100092207262) (lf 8255266875)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 1712272) (lf 3326235)) (node (lf 119307817394313) (lf 97318390276241) (lf 140202699579551) (lf 3244363)) (node (lf 35736342749209) (lf 34638576050203) (lf 1941613) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 102266124582956) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 106115624304800) (lf 17114579134)) (node (node (lf 86321931657363) (lf 2031695) (lf 86321931657363) (lf 86321931657363)) (lf 130303739076749) (lf 1761367) (lf 3457321)) (node (lf 10537361555) (lf 3959840787) (lf 7181492323) (lf 3162463)) (node (lf 106113677893777) (lf 139101174472891) (lf 15906668716) (lf 12886007872))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1835015) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 139100906021037) (lf 7449927727)) (node (node (lf 385041) (lf 15033794604) (lf 385041) (lf 385041)) (lf 88858040197222780681601030) (lf 581699) (lf 3187075)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488486540) (lf 103367511432038939215052822) (lf 3391789)) (node (lf 1286173) (lf 12550856883) (lf 15504007331) (lf 3342687))) (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8338730055520019054755) (lf 1564735) (lf 1007735)) (node (node (lf 3288473609) (lf 138550545711156) (lf 3288473609) (lf 3288473609)) (lf 26940786663461) (lf 14362927238) (lf 3178761)) (node (node (lf 118207768879251) (lf 16913465468) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 123159866687640) (lf 3359035)) (node (lf 8117414157133615939724) (lf 103915996881045) (lf 1044961022799544484) (lf 3285391))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 55528357404677) (lf 106115691372703) (lf 7986798647)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957412) (lf 5167947789) (lf 3227927)) (node (lf 84628054144109948558278664) (lf 3288703017) (lf 139103322218653) (lf 3547567)) (node (lf 12819112095) (lf 105015642841255) (lf 1071983720075411622) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499013) (lf 70922862583841) (lf 1711438235534573660)) (node (node (lf 3556941843) (lf 14362001475) (lf 3556941843) (lf 3556941843)) (lf 11068262641749675245580) (lf 1761491) (lf 3326241)) (node (lf 972865490711134344) (lf 864788446912544912) (lf 123709622460577) (lf 3391829)) (node (lf 10625473221738958618640) (lf 11585104749883086422042) (lf 68726792478765) (lf 11274616839)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 139101174472885) (lf 17047609518)) (node (node (lf 9961593105864873607174) (lf 138550008840236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127004935774371) (lf 630853) (lf 3285391)) (node (node (lf 1237015) (lf 15302656100) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 972895731106496662) (lf 3375413)) (node (lf 51129237020685) (lf 12550824083) (lf 59930162274341) (lf 3424613))) (node (node (node (lf 13221568645) (lf 10201194520) (lf 13221568645) (lf 13221568645)) (lf 55528088969251) (lf 35738356211759) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1333091880732508196) (lf 5436383241) (lf 3326221)) (node (lf 118209782145171) (lf 16040452267) (lf 1826971) (lf 3522875)) (node (lf 2214846491) (lf 846776247694688404) (lf 13208400242012121219142) (lf 3408241))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 88255274414891845003001860) (lf 105015911309487) (lf 2040040)) (node (node (lf 10134659219) (lf 16644522042) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 663631) (lf 3424537)) (node (lf 10330573015638421438472) (lf 4362477609) (lf 17114603743) (lf 3408201)) (node (lf 12819095703) (lf 855784546461073558) (lf 136904835899561) (lf 3375485))) (node (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 8412526040113757855906) (lf 11806492703664705503264) (lf 16980476124)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 97318390292645) (lf 6241853461) (lf 3211559)) (node (lf 32437539397651) (lf 3691421747) (lf 1013431976714698912) (lf 3539285)) (node (lf 123705863954589) (lf 855787295844221082) (lf 8389501005) (lf 12080021511)))) (node (node (node (node (lf 1089541) (lf 16912449543) (lf 1089541) (lf 1089541)) (lf 3422871587) (lf 103915996946589) (lf 8657936433)) (node (node (lf 1433735) (lf 105565196386356) (lf 1433735) (lf 1433735)) (lf 100617059360931) (lf 6778560517) (lf 3391749)) (node (node (lf 30238650343447) (lf 2080992) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 729175) (lf 3506485)) (node (lf 88521223397517) (lf 169328347856932) (lf 13134568224772871192612) (lf 3359079))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 11732417495893935505438) (lf 811059)) (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 1333091880732491784) (lf 1477229061658427400) (lf 3260687)) (node (lf 7896026202252887867526) (lf 8781505959783715651750) (lf 8389369933) (lf 3326271)) (node (lf 2080595991) (lf 30239992635415) (lf 131407277777095) (lf 3539313))) (node (node (node (lf 2751537157) (lf 16644276252) (lf 2751537157) (lf 2751537157)) (lf 99517413499043) (lf 140200551866527) (lf 16712007896)) (node (node (lf 14161207443) (lf 12885549120) (lf 14161207443) (lf 14161207443)) (lf 10994736874783114616866) (lf 1712209) (lf 3195163)) (node (lf 119307817394327) (lf 106114751783085) (lf 140202833862815) (lf 3539273)) (node (lf 1318945) (lf 104465886920854) (lf 7449960547) (lf 3473789))) (node (node (node (lf 9887797112474236461060) (lf 17047027752) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 106115691421857) (lf 139104060407996)) (node (node (lf 1946329093) (lf 1835087) (lf 1946329093) (lf 1946329093)) (lf 130303739125901) (lf 1531272257321074708) (lf 3375401)) (node (lf 102815008792731) (lf 3959873587) (lf 6913040483) (lf 3490135)) (node (lf 88521223381137) (lf 106115557187765) (lf 68726792233005) (lf 12482723847)))) (node (node (node (node (lf 2483134469) (lf 85772107743256) (lf 2483134469) (lf 2483134469)) (lf 15235063971) (lf 7084401006900703232156) (lf 1657385143260282928)) (node (node (lf 1140957193) (lf 15033860148) (lf 1140957193) (lf 1140957193)) (lf 6715398561535624495238) (lf 1613956) (lf 3490053)) (node (node (lf 47832447049751) (lf 17047519332) (lf 47832447049751) (lf 47832447049751)) (lf 7449468967) (lf 136904298930391) (lf 3424567)) (node (lf 121508719730837) (lf 169328347742228) (lf 130307766132933) (lf 3539303))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 55528894308389) (lf 106115691405487) (lf 1859763)) (node (node (lf 14027071633) (lf 17047142454) (lf 14027071633) (lf 14027071633)) (lf 128104984289447) (lf 1486246156383649858) (lf 3358995)) (node (lf 13745439023113) (lf 3288719401) (lf 1567320846287601692) (lf 3440961)) (node (lf 6375596055) (lf 11437512784544503578646) (lf 1071984270166999238) (lf 3473779))) (node (node (node (lf 2751668233) (lf 98967321215016) (lf 2751668233) (lf 2751668233)) (lf 125905692598437) (lf 9371810785588751483038) (lf 2072701)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 95669055742114) (lf 1728595) (lf 3391773)) (node (lf 720660063086346376) (lf 106114751766673) (lf 123710025212121) (lf 3260747)) (node (lf 18143888220177) (lf 11584834533905444192282) (lf 7315742821) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 869299194305052832) (lf 140203706269886)) (node (node (lf 99516071190675) (lf 16912449615) (lf 99516071190675) (lf 99516071190675)) (lf 130304812884109) (lf 48934106587159) (lf 3506473)) (node (lf 12550643867) (lf 12282405043) (lf 6913024035) (lf 3211615)) (node (lf 123705863938193) (lf 103916399665325) (lf 16913375404) (lf 1105987))))) (node (node (node (node (node (lf 1106053) (lf 1835143) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 139100906021021) (lf 13503516619794991923246)) (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (lf 88859811084653856798556166) (lf 680003) (lf 3195139)) (node (node (lf 99516339626117) (lf 16644751446) (lf 99516339626117) (lf 99516339626117)) (lf 8707709974640019669132) (lf 122610110881943) (lf 3440941)) (node (lf 18143888236565) (lf 12282388643) (lf 126459139874978) (lf 3514795))) (node (node (node (lf 9463472261) (lf 102264782405656) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 35738356244535) (lf 974947)) (node (node (lf 5435957257) (lf 17047126068) (lf 5435957257) (lf 5435957257)) (lf 22542605918217) (lf 15436669062) (lf 3178765)) (node (node (lf 100615985504407) (lf 2081016) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 1827037) (lf 3391803)) (node (lf 8117414155484147122316) (lf 103366241173668) (lf 1062975421309026468) (lf 3309935))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 55528894275589) (lf 140200686117047) (lf 7986667575)) (node (node (lf 1812111379) (lf 15033909306) (lf 1812111379) (lf 1812111379)) (lf 1044928033423917192) (lf 7315628109) (lf 3277079)) (node (lf 10330573015638421454868) (lf 35737416605713) (lf 1826911) (lf 3227975)) (node (lf 14966595743) (lf 105015642841239) (lf 136904835916005) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 11274936360) (lf 92919001391241) (lf 92919001391241)) (lf 125906229502117) (lf 1441187619047604256) (lf 1711436586065690716)) (node (node (lf 15944596496389) (lf 1835075) (lf 15944596496389) (lf 15944596496389)) (lf 11068532859376786292772) (lf 14430134419) (lf 3178789)) (node (lf 972865490711117960) (lf 864788446912512144) (lf 1013431976714764496) (lf 3424597)) (node (lf 10625612834976808796176) (lf 94905178124557991190806554) (lf 8389501029) (lf 11275395112)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 2617548835) (lf 106115557073053) (lf 7449976913)) (node (node (lf 1302673) (lf 17047060524) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 6778626117) (lf 3293443)) (node (node (lf 17044108140563) (lf 15436873830) (lf 17044108140563) (lf 17044108140563)) (lf 3288719399) (lf 999917878962077846) (lf 3391797)) (node (lf 10478164982626875818004) (lf 1482805) (lf 1603340847750594628) (lf 3457381))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 29140078338083) (lf 35738356211743) (lf 1007699)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 10920688686960707141640) (lf 5973352457) (lf 3162383)) (node (lf 118209782210711) (lf 12819226791) (lf 1728667) (lf 3244351)) (node (lf 2214846487) (lf 103366241058964) (lf 13208400242012121219110) (lf 3441009))) (node (node (node (lf 1122313) (lf 15033663516) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 105015911309471) (lf 2040024)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 32438747504683) (lf 647239) (lf 3473689)) (node (lf 88520954929301) (lf 3288670225) (lf 15101321375) (lf 3424585)) (node (lf 14966579351) (lf 104465887019174) (lf 136355080093924) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 126455112319016) (lf 24740957921293) (lf 24740957921293)) (lf 8412490009117514285188) (lf 11806492703664705503264) (lf 16980476092)) (node (node (lf 1677893637) (lf 16912449603) (lf 1677893637) (lf 1677893637)) (lf 130304007577771) (lf 6241689621) (lf 3227943)) (node (lf 1270031589472165906) (lf 3959857203) (lf 1013431976446263456) (lf 3359063)) (node (lf 106113677910169) (lf 855787295844155546) (lf 8389500973) (lf 12080701492)))) (node (node (node (node (lf 872488965) (lf 16912539772) (lf 872488965) (lf 872488965)) (lf 6644129827) (lf 139100905971885) (lf 8657707057)) (node (node (lf 1433759) (lf 12080144436) (lf 1433759) (lf 1433759)) (lf 127005338427555) (lf 6778626117) (lf 3416479)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 5973401625) (lf 3522869)) (node (lf 86322065875085) (lf 169328347856916) (lf 1603340847750348836) (lf 3408231))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 24741763391493) (lf 11732417495893667069982) (lf 679987)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 1477229061658411016) (lf 3293455)) (node (lf 7896026205551422750854) (lf 1450033) (lf 6241755165) (lf 3350935)) (node (lf 4228112411) (lf 34638307581975) (lf 131407277777063) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436579) (lf 140200551833775) (lf 8389615723)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 96218878664867) (lf 663629) (lf 3244315)) (node (lf 119307280507017) (lf 106114751783081) (lf 17114587351) (lf 3162443)) (node (lf 18144022470681) (lf 855784546461073558) (lf 7181459499) (lf 3506557))) (node (node (node (lf 9887797121270329483268) (lf 98967589650476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239321546787) (lf 869299194305052832) (lf 17114710238)) (node (node (lf 3557007381) (lf 15301640271) (lf 3557007381) (lf 3557007381)) (lf 97318390243469) (lf 1531274456344330260) (lf 3408169)) (node (lf 10671595675) (lf 3691405347) (lf 7181475939) (lf 3539287)) (node (lf 106113677893785) (lf 106115557187757) (lf 139104127590573) (lf 12483354682)))) (node (node (node (node (lf 4630618117) (lf 92369177608216) (lf 4630618117) (lf 4630618117)) (lf 11476983971) (lf 9298023808194401697964) (lf 13577380159482921353264)) (node (node (lf 2214731789) (lf 125356405981236) (lf 2214731789) (lf 2214731789)) (lf 8486285992611741450374) (lf 1630279) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 16644882534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449600047) (lf 123709622509721) (lf 3473719)) (node (lf 6936696433977169445004) (lf 103915996995749) (lf 130307766132901) (lf 3359083))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 55528088969221) (lf 106115691405471) (lf 1728691)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 128104984289445) (lf 5436448781) (lf 3490067)) (node (lf 18143619768329) (lf 4362477615) (lf 16980386013) (lf 3473729)) (node (lf 6375858207) (lf 11437512780695877238806) (lf 1071984270166999206) (lf 3506547))) (node (node (node (lf 79790579942186610048679940) (lf 100066832859176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517145063557) (lf 1581121) (lf 68727732019293)) (node (node (lf 29138736029715) (lf 16644571200) (lf 29138736029715) (lf 29138736029715)) (lf 102266259734699) (lf 712787) (lf 3522845)) (node (lf 7969714099905612644488) (lf 106114751733905) (lf 123710025179345) (lf 3293515)) (node (lf 35736342732825) (lf 11585104751532957909034) (lf 8389501035) (lf 10201653272))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 56628540153895) (lf 106115624206496) (lf 140203706269886)) (node (node (lf 99516339626131) (lf 2080847) (lf 99516339626131) (lf 99516339626131)) (lf 6936768500368374268044) (lf 103367511432038939215151174) (lf 3522857)) (node (lf 12550660251) (lf 12550840499) (lf 7181459491) (lf 3244383)) (node (lf 123708011454621) (lf 103916399665309) (lf 1957999) (lf 1105999))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba495c34908d1 0x4a496c2830c0a 0x1244278492f81fa 0x7b404c49319192) (w 0x1f44387493383fa 0x24de38c83bc926b 0x1c4249cc6590cc5 0x1f143ad493b8d32)) (q (w 0x24f600284bd0d12 0x24fe047809108b5 0x10724a0c7d10ec9 0x1d0a4a1c44708a2) (w 0x1db423387438d42 0x251e1b68396928b 0x1c4c4a4c7b30f1d 0x1a224a6c5911297))) (q (q (w 0x253e002868b8d16 0x23434387cb0d61 0x5b40b58951800a 0x64c0c7807112a7) (w 0x255e3e3873c92ab 0x2566004801104dd 0x1ce44adc7db0e31 0x1e563ed879492bb)) (q (w 0x13a4320495f8f12 0x1f3e3e887ce92c3 0x1f4439d49638e76 0x259e4b1846a92cb) (w 0x1daa4b4c36f072d 0x24ec3e9496b8d3e 0x25be333839712db 0x122c27a497186de)))) (q (q (q (w 0x7cc103809892e7 0x25de121839492eb 0x2624bcc2350729 0x1ae24bdc1ef0402) (w 0x1d2435cc08d0d26 0x25f603e83088e93 0x2623dbc7b70c71 0x14e4332497f8406)) (q (w 0x260e24e85a49303 0x25ac38a49858b06 0x26263ed87cc930f 0x1c3c4c5c7d10d95) (w 0x1c5a4c6c1490e1f 0x176c33747178d42 0x1c763e3871c931f 0x264612b826b0025))) (q (q (w 0xf424c9c1df08e1 0xd4009499586fa 0x26660b483e0932f 0x1c8a4cdc5cd0b45) (w 0x48c1e847238d42 0x267e3e787ac933b 0x19324d0c96308e1 0x25741de49a38b8e)) (q (w 0xf4c0e68132934b 0x73c33d49a7879e 0x26ae2fe85a69353 0x12f435887cb0eb1) (w 0x1f6c36449ad811a 0x160c32047198e32 0x26c64ad86f4935f 0x1952497c105125d))))) (q (q (q (q (w 0x171c32546558b9a 0x235c206889a9367 0x154433b49b58ce2 0x26e62a68676936f) (w 0x19c24ddc2051221 0x81448649bd881a 0x1fdc00949bf91b6 0x1e363e3878c9383)) (q (w 0x270e17585950e0e 0x1cea4e2c259110d 0x17dc33749c7926a 0x1a5c39d84669393) (w 0x25943c546978f16 0xd6412c82c292cb 0x27363e387069397 0x273e1c180fd0751))) (q (q (w 0x1c124e6c9cd0e21 0x1f2c36a47058fa2 0x274629c86668dab 0x13d24e9c5390cd1) (w 0x104433749d589be 0xe9a4ecc5f713af 0x11041f649db8702 0x277e12883a693bb)) (q (w 0x1eb43c5c7d10f15 0x278e1ab809893c3 0x1b7a384c7b30e11 0x1a6c38946df8d42) (w 0xa2c1c383d293cb 0x27a60e2809893cf 0x1e1c3eb49eb864a 0xa3c22183d493db)))) (q (q (q (w 0x1e3c3d9876893df 0x10fe21f809893e3 0x27ce1cc894b0b25 0xe624fac4470cf1) (w 0x1ecc3ea49f786da 0x13dc317866493f3 0x27f632c866493f7 0x231a4ffc5390d02)) (q (w 0x257c2d84a01884e 0x28160e3867a9407 0xb1a503c417074d 0x11641e84a098526) (w 0x2836299866c9417 0x11c4507c9c70739 0x1b763e886dc9423 0x168a509c255140d))) (q (q (w 0x10443384a158bee 0x28664e38470942f 0x4a50dc32b0131 0xc0250ec38d0716) (w 0x261c27a4a1f85b6 0x288e14780989443 0xb2a512c43b07a1 0x262513c2c90432)) (q (w 0x11ec514c4490896 0x28b60fc88d89457 0x19c2517c4130ce1 0x28ce2a28a318832) (w 0xf4251ac5450ce1 0x101c3384a3788a2 0xfc40e28a1a9473 0x10f421f4a1b87da)))))) (q (q (q (q (q (w 0x1a4e3498760887f 0x15aa51dc2db07e1 0x93c1614a3d8aa2 0x29062a8867a947f) (w 0x290e22984550131 0x2452522c36f0735 0x7c40e381c50cf6 0x28b60fb8a2c948f)) (q (w 0xfaa524c5550cf5 0xff41f64a4b889a 0xdd421383e0949b 0x1d663ac84bc949f) (w 0xfb2525c2d91495 0x264227c175089e 0x18c43324a4b9496 0x294e16d83ea94a3))) (q (q (w 0x1a7c3e9876b13f5 0x1a7e38887150d32 0x1f4c3b3c7c70ecd 0x19944b1846c93f7) (w 0x246252ac659084e 0xe5252bc8a3047a 0x296e2c98a599296 0x146c1cb863709e9)) (q (w 0x7a404c4a5d81e2 0x12c252fc1f503d3 0x1402053c4b3014e 0x1f1c3e94a6189be) (w 0x29963e5868694c7 0xe52533c5750b21 0x1d5c25e4a6986de 0xc9c04c47578d0a)))) (q (q (q (w 0x111c33d4a6b8176 0x29be4ad87cc94db 0x2624c4c9890e49 0x13942844a71824e) (w 0x26f44234a738a96 0x29de05d809894eb 0x98c16341c7838e 0x1e943984a798b9a)) (q (w 0x23421c87318d6a 0x1b8402e81e494f7 0xc6c04686af0d0a 0x1a1605582ad056a) (w 0xfd453ec37f074d 0x8041af847e94ff 0x9b400582729503 0xe1421d83ec84db))) (q (q (w 0x1dbe3ed876e84e7 0xac2541c0f10739 0x18b43314a8584fe 0xefa544c591150f) (w 0x11a2545c0410086 0x109c546c66312c6 0x17241624a8f8cb2 0x22242e5885a9523)) (q (w 0x165c2ba8243047a 0x1a045474a938b1e 0xeea54ac3490bde 0xf4a54bc64504fe) (w 0x7c44bf4a998256 0x1694016849c83e3 0x25e24bfc263058e 0x18b42c84a9b86de))))) (q (q (q (q (w 0x1a6c3e9878f0cce 0x1a6638887130d32 0x119c54ec9570d99 0xf3c0868425028e) (w 0x14fc3364a9f87a6 0x2a8e3c386d09543 0x2a9613d84310775 0x1a3625e868d0eb9)) (q (w 0xb0a3aec28b079d 0x3c427a415382a6 0x2aa62e485a2954f 0x193a555c12b07a1) (w 0x1740a64aad8a46 0x193a558c51b155f 0x12444ea4ab38a42 0x164c31984f4956b))) (q (q (w 0x15d42f58590956f 0x2aee24885969573 0x163a55ec12b0a19 0x1e2c37b4abf8aea) (w 0x262e4c587649583 0x2b0e37d87b30d9d 0x12f2562c1df08d5 0x4b41e9475b8eb6)) (q (w 0x2b264f884f4958f 0xaca4abc9570df1 0x109c13f8a971362 0x99c1d64acb86ea) (w 0x2b3e13083a6959b 0xf3a37cc7c70df1 0xc8416f4ad18526 0x1a6e34d86fa8643)))) (q (q (q (w 0x2b4e39e871d152d 0x1a8c3238119126d 0x24de4a5839a8d47 0x23256ac70f0299) (w 0x1a8436946b18d62 0x1b363e386cc8d43 0x1b42369c5e70cc5 0x10241d346d193da)) (q (w 0x1e3e4fc878e93db 0x163a4fcc6630b1e 0xd5404c4ad78bce 0x12842d84ad986ba) (w 0x2b762f3891c95b7 0x2b7e08c86470779 0x188a570c28b134d 0x2b963318ae3933e))) (q (q (w 0x193a56ec5cd15b9 0x27ec2794ae78a3a 0x1bea575c66715d3 0x279654186fb93ca) (w 0x2afa576c63709e5 0x9fc53d4abf8922 0xacc0d881e304fa 0xf4a577c46908e2)) (q (w 0x1f443a64af184ea 0x25423b2c7650966 0x79a579c1150222 0x1a24370800501ba) (w 0x1acc35787c50f92 0xdb41ca40dd811a 0x2bd631784f28d13 0xdd4233895d15bd))))))) (q (q (q (q (q (q (w 0x15f449e495d884e 0x27c42c74af78af6 0x145424884f515f3 0x1e3c2c84afb89be) (w 0x18c431a866715fb 0x2c0620583ae95ff 0x27a2581c4e701b1 0x27a61e983d1065e)) (q (w 0xe5a582c36d077d 0x11c2583c14d0e1e 0x2c2e0a58b09953a 0xeb2586c23d0569) (w 0x12f2587c37f07fa 0x261c27947618ec2 0x1a2589c3971623 0x56605a802902b2))) (q (q (w 0x1d2a58ac4e50a19 0x2c5e25884ff0ede 0x140a58cc1110291 0x7d40d44b1b821a) (w 0x5e40d14b1d80fa 0x2c8616d8224963f 0xe5c3888a630cc9 0x18ac3148b128e23)) (q (w 0x2c8e293867a94c7 0x262592c4df0a05 0x278a593c45708b2 0x3dc40e49e386be) (w 0x2cae1b689789653 0x2cb6121823510d9 0x110e22284430131 0x572597c10d07a9)))) (q (q (q (w 0x49c5114b318246 0x13ca599c3d1079e 0x4942854b3589be 0x2ce637d82ac966f) (w 0x1dac3c38715072d 0xfdc220847c8ed7 0x2cf629483ec9677 0x2cf40cf807f1439)) (q (w 0xdb454b4b3d8a52 0x2d0611e8886967f 0x23235ac7a50d69 0xd3c21ac4350e62) (w 0x3dc3884731867a 0x1e9612e85a88e23 0x23435787c90dc1 0x12f434986e49687))) (q (q (w 0x100c1c28a4a968b 0x207c11e88329497 0x111c40d8442968f 0x12402583cc9693) (w 0x2d2e095850e879b 0x182a5a6cae90cc9 0x154433f4b4f8662 0x2bb6576839696a3)) (q (w 0x223a5a9c12f07a1 0x1a2c36b4b55888e 0x362345c16f000a 0x1f6c3db46d789d2) (w 0x2d5e0bc83ec8f6f 0x1b9a5acc17d07dd 0x1412586830f92 0x1b9e0be83ec8d07))))) (q (q (q (q (w 0x8925adc6350b21 0x2ec4f54b5d8b06 0x1c963ed872493d7 0x1bca5afc40f0901) (w 0x1cb2349c4bd0d26 0x151c33f472d8e8a 0x2d8e03182c296c3 0x125b2c2e105fd)) (q (w 0x8ec4a746878d0e 0x1c425b3c37306e2 0x299436147118a72 0x1ad404646c3800a) (w 0x137c08c85008d6b 0x2da6223847e94cb 0x5625b5caf50cc9 0xcb416e4159808e))) (q (q (w 0x4d6024813496db 0xa72150c04b0541 0x12c14f429d8096 0x4c60248130853f) (w 0x4ca09bc049026d 0x11c03441338092 0x1ae023806a80d3 0x482509c3811425)) (q (w 0x11425141218082 0x17e01f805e8947 0x181a2a4c4d10a91 0x10c143460789a6) (w 0x47e020811e850f 0xa22142c0430509 0x191449642898086 0x2dbe22c8a48925b)))) (q (q (q (w 0x2bda532c51714c9 0x1045794af78912 0x1cc61a6873095e7 0x12342c4cd0d09) (w 0x1a3c00246918d22 0x1a3e34a8024800b 0x232012c69d0049 0x1abc04646958d66)) (q (w 0x23635b808c8d3b 0x32a056c6bb0159 0x1af406546af8d7e 0x32e36080ca8d67) (w 0x176225ec75f0979 0x1e842ec46b78f3e 0x1aee3dc86388bb3 0x18e235ec7bb0c71))) (q (q (w 0x1efc31c46bf8f82 0x18e63de86388d83 0x1aca324c7c30c91 0x1f6c35b46b38fb6) (w 0x1d463d987508d6f 0x1ec23afc7b30f31 0x1e1c3a947998f66 0x1dd63c387748ea7)) (q (w 0x2b2012c7870049 0x1e1c35740ad8f0e 0x1c9e3e887268d5f 0x1aea347c7d10d1d) (w 0x1f1c3a746bb8fa2 0x1af63e386bc8e9f 0x1bfa385c7450e15 0x1d1406546ff8e8a)))))) (q (q (q (q (q (w 0x1d163e4877a8197 0x1aa234ec7c90d39 0x1f2c34346a98f96 0x1d663e587588d0f) (w 0x1b123a3c7c50e8d 0x1f1437446c58f8a 0x1bbe3e286ee8dd3 0x12324c7c50c91)) (q (w 0x1e0c04640058f06 0x12f63c184bc811b 0x1b6a356c7370d59 0x1cdc37246db8e6e) (w 0x1bce39b86f28dcb 0x1a4239ac7370e69 0x121425146918e6e 0x1ff400944a3899e))) (q (q (w 0x1dee02680128e6f 0x4a3c1c7eb0025 0x206c00947878fce 0x1e8640580128f3f) (w 0x4a3d8c7e30025 0x200c00947b3901e 0x1eee3f780128f73 0x4a3dec7fb0025)) (q (w 0x204c00947bf8fe6 0x1f0e3ef80128f83 0x4a3e2c8170025 0x191c53247c7900e) (w 0x1f2e2018b3c8f93 0x4a342c1b10d09 0xdb41dd41818302 0x1f6e1b683bc8fa3)))) (q (q (q (w 0x198c29d86570eb5 0x5d41f747e38cd2 0x21b2532c43f0132 0xd745324b3d8bce) (w 0x302532c3f706aa 0x11441f54b7180c6 0xdcc4a74b73870a 0x11441f94b7586e2)) (q (w 0x24d438d4b77870a 0x2de61b687db072e 0x2625bdc5f90611 0x1ae43c24b7d80ce) (w 0xcfc2ef89ac96ff 0x23d440289509703 0x10341d44b8391ce 0xeec31283de970b))) (q (q (w 0x2e1e1ba827b059e 0xd8a5c4c2390569 0x17ac3114b8b811e 0x15c44d984d51066) (w 0x2a5c41a8831171b 0x1ce439f895b0f32 0x2e3e1ba842708d2 0x2e4641088270682)) (q (w 0x2e4e39e86cd155d 0x2a740a64b9588d6 0x1745ccc471172f 0x2e54213887b0682) (w 0x2e6e07581df172b 0x196c27985370ec1 0x2bcc16783df0c5e 0x44407583750d22))))) (q (q (q (q (w 0x171c2c08982973b 0x209c5c78836973f 0x20825c7c3410a36 0x2aba5c7cb8f0a36) (w 0x11c439e86cd01d6 0x2abe28d834103be 0x1d2626787490945 0x2e8613b82290561)) (q (w 0x140a5d1c3450c45 0x224a5d2c7210eea 0x2e9e45f88cf137a 0x228a5d4c49309f1) (w 0x193c46f8925137a 0x236c206889e9757 0x2eb62ed85eb0ce6 0x22aa5d7c27715e5))) (q (q (w 0x14744274bb1937a 0x1ce44ad8adf109a 0x21141ba842708d2 0x2ece1a085131736) (w 0x144c5d98b9b10a9 0x23644de889c976b 0x2ee62188b86976f 0x26d64da851d176d)) (q (w 0x10945dbc5470cf5 0x2ef656f87c91777 0x238c364895b0ede 0x4641ba805d0292) (w 0x1f245dd88a6977f 0x256c3b7840d15be 0xdd40a486c90ce2 0x26d45df805d0232)))) (q (q (q (w 0xd8a4dac0eb0a26 0x24842b68609017e 0x9fc2a3867d08fe 0x2b7c1df87c9084a) (w 0x24a4364895b0ede 0x242432381190292 0x238402e89130a3a 0xdd40758513136a)) (q (w 0x26d453a8840936b 0x26d442b4a75974e 0x2eba4daca75174e 0x13640564a7584f6) (w 0x1a3a056c05b00de 0x1c42498055046e 0x784056405581ea 0x9dc02a894f0d2a))) (q (q (w 0xef41dd811d0236 0x20c428e882f0c8e 0x1cec41687dd1056 0x256c3928b870e82) (w 0xdd41a084690e72 0x144c5cd4055884e 0x147443540ad907e 0x1ce44ad8adf10d2)) (q (w 0x207c1ba8427158a 0x2ebe20b86708d1f 0x2ebc4114bbb9126 0x2ac25e0c839177f) (w 0x77c562873d0d9a 0x2f162138bc381d6 0x2eec5e28baf1081 0x215c5e288ce978f)))))))) (q (q (q (q (q (q (q (w 0x11a25e0cbc1178e 0x147444e4bc58682 0x2f265188892978f 0x213c5cdc51b1735) (w 0x15c426a86229797 0xd045e58bcd8bb6 0x109c5e2873f0f32 0x2e525d9cbb30cda)) (q (w 0x2b45c7c0eb171e 0x2b65d9883f03be 0x208440e80551721 0x2ed45c74055815a) (w 0x211443d882703be 0x17ac55d405580aa 0x227c5c7c239015b 0x19c420c88a11346))) (q (q (w 0x256c54b873b0f16 0x109c1ba8bc50e72 0x2e4451888769723 0x210202ac0551792) (w 0x15433884171786 0x2eec02a8bbf084e 0x3fc1d44b9180aa 0x2ece3e38b958706)) (q (w 0x2e445dac41b0ce1 0x9541d3405580aa 0x1f244844b918702 0x244c2b585470aa2) (w 0x20e439087751252 0x2efe2a889289777 0x2b7c48489130ad6 0x109c1ba88391776)))) (q (q (q (w 0x6a403e84da9777 0x5242a380db0ada 0x242408c87c900ba 0x2a8c3ba89130a3a) (w 0x144c20a88390e42 0x2f2e28e89129793 0x2f2456f8bcf9212 0x109c1ba88391776)) (q (w 0x2eec5e188569777 0x246a5ddc4271072 0x1cec3c589b3171e 0x1ce44ad8a971242) (w 0x2f2c2138375178a 0x1ce44ad8adf1212 0x20e42138375178a 0x233c4528bbb111a))) (q (q (w 0xd34234405580aa 0x2f0e49a873b1777 0x2ed440e80f7072e 0x2f0a5e4c42706da) (w 0x3c41cb4bcb884e 0x2f245e5cbcb17a3 0x24d44bc4bc986da 0x2f4e4108bc50e76)) (q (w 0xdb42138bc91796 0x11c421787309793 0x24d40ef873b08d6 0x19c420d8bd1108a) (w 0x2f2e46187f506da 0x29042a387c91189 0x231c21288d10cf6 0x24d43b7873b08d2))))) (q (q (q (q (w 0x21ec5e883410e1a 0xdb45e488271796 0x2f0e5e189689793 0x20e446780f1084e) (w 0x1f0202ac0551792 0x19d25e4c10701fe 0x2f241d781a905f6 0x228c5e08a13082e)) (q (w 0x215217dc055124a 0x228c17d8a311736 0xbee02a8837124a 0x109c17d80f11785) (w 0x15602a8837119a 0x9dc249805b12a1 0x13d415a811d0236 0x191c26f8b790fa2))) (q (q (w 0x2e34289851d105e 0x20b43ee882b068a 0x207407b8831046a 0x2a5c5c38835145e) (w 0x25ac386872512b6 0x1c4c3cc869b0e2a 0x285c410837512f2 0xd1430d42fb9046)) (q (w 0x19b433c85db0bfe 0x1e6417d84251076 0x208c1ba89790e26 0x20a44de8a171042) (w 0x19d650b889485f7 0x26d45d54b8d975e 0x225433884191737 0x104c5cd4bab971a)))) (q (q (q (w 0x2e365c68bab0ce2 0x268c46d823d1575 0x256c4a48a9711ba 0x176c5e8870d0e26) (w 0x28f25cdc3750cda 0x220c4428bab8a3a 0x21325e0cadf111e 0x2f0e42788591756)) (q (w 0x2e725e5c1891561 0x144c28e88e511e6 0x44408a8b83179a 0xf843128b791516) (w 0x2f0c03780711796 0xd1417582e705a2 0x25ac55180f10bb6 0x1c4c3cc87090e2a))) (q (q (w 0x1c945c3823515be 0xdd45e8870d12b6 0xd0c03782ea973b 0x256c5ce8bc09797) (w 0x10441ba8bd10e1a 0x2e7633686710826 0x1f6c312895307c1 0x1bc03882d115e6)) (q (w 0x1c3439282eb05ce 0x3a41c987130e12 0x2e745cd439386ea 0x235c52088d88fb7) (w 0x238c33d85470f92 0x220c520888492a7 0x19ec2a387c91737 0x1f245e14b9d911e)))))) (q (q (q (q (q (w 0x2f0642c867b0a8e 0x2f0e27081110d65 0x2394479880112a1 0x51a5eacbcd0a3a) (w 0x137c08c84f30316 0x2e0c5ea8bd78a2e 0x2f0403780711786 0xbac17383db05a2)) (q (w 0x10cc2128375068a 0x1be3b785db0862 0xefc0a482a905d5 0x191c28b811917ae) (w 0x2e7411a806e8553 0x1e644a984110826 0x1dbc551896b0e12 0x2f4438687150e26))) (q (q (w 0x19c4212837501e2 0xbec5c687db0cda 0x17415a406f80aa 0x12041ae8a2a85f7) (w 0x1f6e2ed866c87b7 0x256c3928b870726 0x215411a8a9b0e1a 0x19c420684131146)) (q (w 0x23ec40888ed068a 0x237c50b888b106e 0x174c26187608727 0x77435c833705ca) (w 0x2f5c1548aa7028e 0x241c28b84df0232 0x2a8c4b587091482 0x1c54389891112b6)))) (q (q (q (w 0x8d454d847f0e1a 0x104c451885501e2 0x285c4458671081a 0x10942198431124e) (w 0x20dc40888fb0726 0xdd403788df11da 0x2eac463406f80aa 0x2b7c46288d10553)) (q (w 0x3c41cc870d12b6 0x285c43d823506da 0x1f2415488c485cb 0x1094468867b0a8e) (w 0xe64386876f05ca 0x21ec1b680f1046a 0x23344138a17174e 0x1be02a806f117e))) (q (q (w 0x14bc1d3821d0c81 0x41c07f87c50702 0x2c44da81a9034a 0x120423d8a2906ba) (w 0x2294494864f102e 0x102c4da42a991c2 0x229432782a90812 0x124455b42a991c2)) (q (w 0xe4e2ba85b085cb 0xe4a261c74f0f5d 0x5224a9c64504fe 0x1c5455189b580ba) (w 0x1d143704b838232 0x15c0d981e70a92 0x1dd40a481470f92 0x46428b87211546))))) (q (q (q (q (w 0x145c5c18bd08dc3 0x24a44898bab1212 0x24941ba82a901e2 0x1540378839119e) (w 0x19cc20b882080ab 0x2082037c5db0bd6 0xaa61138239140e 0x1d161a28baf1041)) (q (w 0x2e0e327851d1061 0x2e1e40e818d05d5 0xea420b84191042 0x25ac27a84f101b6) (w 0x2aec3c987910e16 0x1be248806f0552 0x151c154c4d50ad9 0x19dc199867a971b))) (q (q (w 0x269c005854d053e 0x19041d580d10212 0x19b420c85990b3e 0x20cc4d1883b0ce2) (w 0x144c3ef874500de 0x20c441784df0c9a 0x208c5c1864f06fa 0x17fc30d406f904a)) (q (w 0x1c5c33c87b50e8b 0x20845e98a9b084a 0x20ec33685db0bee 0x1d123efc34d06de) (w 0x19b433c8b9d8bb6 0x1cec23484251076 0x29a438989350f32 0x2f062488592974f)))) (q (q (q (w 0x19e45e9c3270c15 0x20ec5eac44716d2 0x1f7e3ef88291346 0x6a25d3c34d174d) (w 0x63406d881d0826 0xbac1cd84f100da 0x1e44385871712d6 0x17ac55d84910f26)) (q (w 0x2f6607c893c97af 0x193c1a2851317ad 0x2e9c4148a171042 0x20cc5a384df06de) (w 0x1bc5c1882f0fbe 0xe9a037c827104a 0x2c08447df86fa 0x16042e385a2974f))) (q (q (w 0x2f6e197829e97af 0x186a5eec0d50c81 0x86414f49e193c2 0x1b225efc3d3065e) (w 0x2abc4214be18ede 0x19c420b841910f2 0x14745e64aaf9122 0x2f8e0668132979b)) (q (w 0x2f961e783d3039a 0x216433c85b7169d 0x11c421281df079e 0x4340a44b4f88d2) (w 0x9d41d583d301b6 0xdf415a82b3044e 0x2fa611c859097cf 0x1b3437c805d17cd))))))) (q (q (q (q (q (q (w 0x144c5a7873d17d7 0xdf420c864f0c9a 0x19ea5a7c671069a 0x229c44e8bed8a9a) (w 0x2fbe1a68469084a 0x15c426a87db0c45 0x186c2ff89b897e3 0x2274453866d0bb6)) (q (w 0x2d3c5f7873f0f32 0x26e6037834d155e 0x193c557c51d118d 0x2ec65d88890969f) (w 0x136a5f7c51d11b1 0x2c2b6829f0122 0x3444d381090a56 0x167c2cc83ab0c82))) (q (q (w 0x2f9a5f9c41906fa 0x12d25fac6ff0d42 0x1d3c5fbc4ff171a 0x190c3d587af0ede) (w 0x2fcc33647ab8942 0x10343fd864d1346 0x12445648aba97f3 0x2eb446d8ac98472)) (q (w 0x235c26f88d917f2 0x2ebc43e864f0a26 0x103420c884701d6 0x193c338840d17de) (w 0x2ebe4dc8bb100de 0x2fbe2ff89f5114d 0x1eac5f787db0c35 0x2b2444f4bef89be)))) (q (q (q (w 0x2fbc45085c7175a 0x226c26f889d00ba 0x104c42080eb178e 0x19341a285130ce2) (w 0x225433a88770c9e 0x1bc4dc8bb1175e 0x25242c9467580aa 0x1e2c3a649b98ed2)) (q (w 0x2eb611a8a109593 0x25a2597c275165d 0x17dc3364baf9432 0x2f1e11a82fa9763) (w 0x2a9c00f84c500e9 0x2fe6089894e97df 0x8ec34a888310fe 0x10c26682350456))) (q (q (w 0xacc0a48623056a 0x2fee28d80f100ba 0x2a0c5fec6fb0569 0x28425ffc87b046a) (w 0x30065d788c9047a 0x300e42c87450cf1 0x17ac38989491575 0x19e45e68914980b)) (q (w 0x186c5fd85ff179b 0x10a433685db0bee 0x1e6439d8469084a 0x76c0f18aa30d36) (w 0x2ebc38a8713126a 0x301e1a680f112d2 0x21140ef8b091561 0x301c02e8bff176a))))) (q (q (q (q (w 0x2fea584c34d01e2 0x1a6c38a8aa3179a 0x1cec2348429084a 0x176c30d85ff126a) (w 0x25a43898799069a 0xfc0a44bcd81e2 0x106c5e64bfb8082 0x19c433685db1806)) (q (w 0x1e6439d8469084a 0x3c44b48713126a 0x1a142344bcd869a 0x1a6c3cc873b0c46) (w 0x2a0c2f58713126a 0x211411e8bb510f6 0x77c5e687f51192 0x2c2460081db03c6))) (q (q (w 0x2a9a342c0f1069a 0x2d02584c71512d6 0x146c1724b41846a 0x2f363ed859085cb) (w 0x1c4c4a487db1575 0x236c1b7823d17a2 0x2ec43388411117e 0x5b408786ae97ff)) (q (w 0x1d844a786b909c2 0xb4416782d30eb6 0xf5a087c0f106de 0xbea357c275021a) (w 0xe72600c7130d36 0x3c417d86f7126a 0x9d45aa83d49807 0x1a6c0a482b3021a)))) (q (q (q (w 0x2f4438a87131546 0x21e41b7805d0a36 0x300c11a887d10f6 0x2d5423f4c0781e2) (w 0xcdc1a2887d10f2 0x1bc3428bff180e 0x11ec2228ad880df 0x1d5c35346858902)) (q (w 0xbac173807505a6 0x1cc038810e96ab 0x1c545e582eb05ce 0x8d454187130e12) (w 0xe6431b8aa680e3 0x1e4c3c8871712d6 0x1bc33a410f8b26 0x17fc33c406f80aa))) (q (q (w 0x11a433ac61b084a 0x301e4e3839497ff 0x30263b081170d71 0x302e04b808f06cd) (w 0x17fc33b854d1221 0x19b42ed861b124e 0x77c238873f0f32 0xa22606c8df069a)) (q (w 0x303442a46938d26 0x20dc338840d0832 0x23b42ed8070981b 0xd1433688fb1022) (w 0x1044209888b10aa 0x303e45188370ce2 0x137c5f787db05d5 0x290435489070a2e)))))) (q (q (q (q (q (w 0x222c49386b1046a 0x11a420d84250852 0x1cec488867110aa 0x78c0ef896b0e12) (w 0x1c54389893503b6 0x237c1a68969175e 0x3c447d8811181e 0x21523edc8371146)) (q (w 0x30343ed4bef8836 0x2f42037c06f119a 0x2cbc0a447db86de 0x193c02e82b30a26) (w 0x24a4223847f066e 0x1c543898aa30d36 0x2cbe41c80f10fb6 0x1a1c0898a411211))) (q (q (w 0xbec0a4822b0476 0x24a4358805d0a36 0x244c23484250852 0x78c551869b0e76) (w 0x1c54389893503b6 0x23841a68969175e 0x205445280f1165e 0x233c41c88fd11de)) (q (w 0x10244464b2f9176 0x89c11c87df175f 0x303e2f5888c981b 0xcdc1a28baf0901) (w 0x2aec56082ae975f 0xeaa606cc0d0bd6 0x4400582570212 0x303448d89a3053e)))) (q (q (q (w 0x1024205888d00ba 0xf3c23d832304ea 0x2ebc494844708fe 0x2aea606c37d1072) (w 0x215c1138415181e 0x36c07583ab0752 0x147448484df09ea 0x144c1be84911226)) (q (w 0x12843218bf6981f 0x244c28e890909be 0x303c48d89a31242 0x1d543b687770f26) (w 0x23841a6805d17ea 0x2cbc3278513181a 0xb92597c8bb1072 0x2cbc4924bf7847a))) (q (q (w 0x1a1202ac05500de 0x2c241cd406f8822 0x3c44368b2d0922 0x268c5ea8874965f) (w 0x147443484df165e 0x193c289836f10d6 0x2cbe3f3806f10b6 0x16b42ff867710e9)) (q (w 0x140c2a3811315ee 0x21bc32184a109fe 0x1244249886d1346 0x21a426f84f5091a) (w 0x193c289886b0a3a 0x1e543b787e510ce 0x25a438a896b0e1a 0xd245ff4c0d81e2))))) (q (q (q (q (w 0x19b42ed85f710b6 0x13d4248886d10ea 0x2ffe28e886909be 0x124442d85f710d9) (w 0x137c5f884f50692 0x21d42a8866d10d2 0x146c4358bff0ad6 0x1c4c3cc871512d6)) (q (w 0x218c4b489350e76 0x2cbe40f80f1165e 0x3ac1d484191079 0x26f44314bf181b6) (w 0x1e6433a846c97ff 0x19d63b687690e86 0x124443689a317e5 0x216c1a4867509ea))) (q (q (w 0x19c433684170bb6 0x147443484df10ea 0xdf45f887e710d6 0x193c289864d103e) (w 0x20f40ef8b2f10ba 0x217440f8bff1462 0xeba33ac861165e 0x2eac43547e784ca)) (q (w 0x256c3b78bbd10d2 0x3c443a83970e1a 0x207c43189bd10ba 0x218433a885f06ea) (w 0x207c606885c965f 0x21a451e886a977b 0x2b1439c895b15be 0x2ef420c883d0d1e)))) (q (q (q (w 0x2cbc21388750ce2 0x21c433a885f06ea 0x154430881f10e6 0x121c24487b680ab) (w 0x79e5a181e68ceb 0x1a3e0ed81bd028d 0x2b1619d842908d1 0x2cbe0ed842b08d5)) (q (w 0x2ef6243848309e9 0x2fc634687790a79 0x2fce27984c109e9 0x8c15a4bff8eb2) (w 0xc743104c0d80a2 0x105c20c883e981f 0x133426986209823 0x30561be83a89827))) (q (q (w 0x305e2068419108d 0x306644282671219 0x253c35886030eb5 0x641594c1b8d0e) (w 0x2fcc5f84c1d855a 0x15c0f1814c983f 0x3fc08389c09843 0x309611685909847)) (q (w 0x21ea613cb750eb5 0x30a62088a83046a 0x30ae1a2834d10f9 0x1354616c54d0ad9) (w 0x30c652088f2985f 0x30ce02b81dd0299 0x13d261ac48b0b4d 0x1d8434884e101c2))))))))) (q (q (q (q (q (q (q (q (w 0x16362f485dd0b1a 0xf3a61bc44707a1 0x24f261cc37d088e 0x10cc1de4c3b81c2) (w 0x1abe35782b2987b 0xaca301c6030c35 0x83c1594c3f8512 0x8fc15a4c41856a)) (q (w 0x160c2d34c4380a2 0x311e0f18694988b 0x19e2624c44708f5 0x31361b18c4b864e) (w 0x313e1dd8a750779 0x1902628cbf31279 0x20244d64c5389ca 0x26b262ac8f711d2))) (q (q (w 0x220644087e910fe 0x2ef65fd8bbd1359 0x1862612c5791849 0x1fc230cc4cd09a6) (w 0x6d41f34c579516 0x3fc41f43e78376 0x9ac13382570f06 0x31661be8c15074e)) (q (w 0x316e29a85ed0cc1 0x213c07f81070f8d 0x6d60da83e098bb 0x20fa62fc3b707c1) (w 0x2212630c40b0812 0x11c2631c84f082a 0x319e1a58c6583c6 0x31a640288e71359)))) (q (q (q (w 0x31ae40c88f11359 0x2ada636c22b0d0d 0x1e2c4a08499047e 0x27b613389ec98df) (w 0x14d40ed831f1359 0x19a423884690cae 0xaca638cc670cc6 0x21244d64c73876e)) (q (w 0x15e44a74c758fc2 0xcf43014c778eb6 0x31e631985b08c07 0x30f61ba81151879) (w 0x163a552c3751549 0x6bc0a44c7b8aee 0x31fe0d683e098fb 0x11aa640c6591301))) (q (q (w 0x13d263fc42b18fe 0x31c430d4c8389c2 0x179c4644c71869a 0x25f61ae897c990b) (w 0x13c2634c8f518d1 0x1d82643c7d30ece 0x1902644c5f50bca 0x13d2645c4e90706)) (q (w 0x135c11f86331876 0x163c30c8045090a 0x12dc612859718f6 0x1d9c3c687990966) (w 0x198c3e987d50e9e 0x146c02e85e70922 0xebc06d84f48c33 0x165c2c782270c66))))) (q (q (q (q (w 0x120261dc7670f1a 0x75c0c74c8d86ba 0x17543db41d782d6 0x323e28b8b348bab) (w 0x32461c183810f81 0x2a9a4c9c34d1325 0x121c24188970eca 0x12d23b2c51b090a)) (q (w 0x13342678c130986 0x32561be83aa9927 0x325e20a80ff0759 0x1efa64cc51713a9) (w 0x1e0a64dc843020e 0x316264ec83f172a 0x103c43b4c5998c2 0x103c4274c9f9082))) (q (q (w 0x8644c14ca1910a 0x16f4304829d0016 0x1c82651c5810b82 0x2e941df4ca58eea) (w 0x146c26f84a10232 0x10241ed4ba58c8a 0x17bc1a28ae487b7 0x4c40e6847a994f)) (q (w 0x151c27f4ca98a22 0x13543e6856d0ede 0x17bc6538cab8cc6 0x3ac0ef8ab0995b) (w 0x1b6e36d8760995f 0xf7c1f085d302de 0x32ce1f080c91963 0x32d62c7863309e1)))) (q (q (q (w 0x262c0a44cb78922 0x14743254cb989ea 0x16f4198829c9977 0x102c1d4429d8b82) (w 0x2fa62f98be88b7b 0x32f63ed896d13f9 0xacc11b834315e5 0x9fc5428ba1077e)) (q (w 0x1f7a1a1c05d0c8a 0x1412542c267082a 0x151c13e86011812 0x1dbc3ca85b10b5a) (w 0x13643e686330ada 0x198c65684d509ae 0x128428c85ef194e 0x25b41ca45058c86))) (q (q (w 0x292456c4ba18cc6 0x198a524c44716d2 0x11f2604c9490faa 0x17fc2d6447d881e) (w 0xea412a8c22994f 0x31c2611c37d0fbe 0x1e2c3a187d50f5a 0x18b42c787931292)) (q (w 0x1fd42f386190922 0x2112656c8c31182 0x199443d8539150a 0x2fd446287d90a0a) (w 0x230c46087f515ce 0x1ac265fc51b00ba 0x177c3ac842f085a 0x198c62d8c6708d2)))))) (q (q (q (q (q (w 0x1bdc34d87cf0e7e 0x32fc454827f0566 0xd3446188c10fea 0x9e460d4cbf80ba) (w 0x123426c8113022e 0x2c942d885ad0926 0x1ddc3ce84b3096a 0x128428d805d0eaa)) (q (w 0x1d0c37f8aee84f3 0x23445d588c504f2 0x17465f86250c5a 0x32b446485c71196) (w 0xd3446188c10fea 0x1cec3e98c7095df 0x1c4c49a893b0f32 0x32b62f3823d1506))) (q (q (w 0x1a42655ccab15c9 0x31040a4823b0226 0x17437f86a105f6 0x13fc08b8548997f) (w 0x1df465f8777164a 0x146c07887590ec2 0x17b42ef8cbf89be 0x137c32184a11956)) (q (w 0x23043fa8bab118a 0x32ae28d88c71186 0x2342660c99f0c35 0x2312661c34d1956) (w 0x234438b8bab04f2 0x18c4312862d17a2 0x23242e388cb1986 0x231c5778893195a)))) (q (q (q (w 0x2bbe46188c10fea 0x8f443d83db1125 0x32b63fb859117d2 0x120423d80b11451) (w 0x36c07588450352 0x312445481191972 0x2112661c4df0fee 0x3c407588930816)) (q (w 0x330c30c862d15f6 0x146c02e85e70922 0xd1461786228c33 0x30be3fb83db10f6) (w 0xcdc43d8b5f1089 0x2bac65585050a72 0x1fd4617889301e2 0x1743d588c31182))) (q (q (w 0x2eac46284df0a36 0xdb45d24505918e 0xf6c454889304fe 0x292646587f71492) (w 0x1c8c37f83431151 0x17fc302827913ea 0x141430d86310c5a 0x292443d85ef068a)) (q (w 0x171c46586430f56 0x231426f86191192 0x23043fa88c71756 0x22fc28d805d1186) (w 0x2702282c82715de 0xe0c1c085a7006e 0x99c20483af0c7a 0x1414468461993da))))) (q (q (q (q (w 0x1eae4d086688a0b 0x1dd454b863709fd 0x16c43ce879b0e46 0x13fa524c64504fe) (w 0x18d43198a97194a 0x1a1a524c6451492 0x25425afc37706f2 0x24f25d2c1170226)) (q (w 0xdf41e94c2f89c6 0xf4414d8a709957 0x330e2218a71879e 0x16cc662c75f0e3d) (w 0x4c2663c27f152e 0x24a2654cca90386 0x2f7c4ca4cc9888e 0x43e11e810e97bf))) (q (q (w 0x332e2c7822d0b19 0x145c666cae71211 0x1dc35486b0999f 0x1de0c78193036e) (w 0xe620dbc5ab0ba1 0x18d43198cd19442 0x3332087c23d021e 0x334e075896b1932)) (q (w 0xb94319823f1995 0x124428d80eb09ea 0x4645f388ba85cb 0x2ac40a481d5175e) (w 0x24245d7c05d0a36 0x1a8465788e115ce 0x1bf43c882e50eda 0x124408788a519a6)))) (q (q (q (w 0x23f447788150a36 0x2652172c91301d6 0x3ac5d74cc99992 0x22ea5d7c9090dfa) (w 0x2c9408681191992 0x12845d786c90ede 0x244c57389090c86 0x246c28d85c71242)) (q (w 0x2a7a5d7c8a505ca 0x9d413f88bb06fa 0x23840ef834d0566 0x248407588a5175e) (w 0x246c02e851b0b8e 0x24225d7c6fd05ca 0x10944948a4104f2 0xe5c233862b0c6a))) (q (q (w 0x77c1a68caf0d42 0x3ac47e88ef102a 0x44c57b82789993 0x32645f98b250926) (w 0x3ac32184df0942 0x1b243b786a10a36 0x333413cc6cb1282 0x332e47e88ef102a)) (q (w 0x2efe28e8bbf0a1d 0xe145124cd3821a 0x22ec3ed88cf144b 0x43466989090232) (w 0x33244708ccb0292 0x3ac3a08715175e 0x205c25389211226 0x246c02e851b0b8e))))))) (q (q (q (q (q (q (w 0x14cc5c6474185ca 0x128464784b509fe 0x2e3628d864309be 0x4345c68bbf1211) (w 0x3ac558814903aa 0x25ac3ba805d0a36 0x129c3a08aa30ea6 0xb9448d85c71242)) (q (w 0x422172c913102e 0x250452e4741806a 0xff41d34817926a 0x163a5d7c25906fe) (w 0x183c25849e193c2 0x1da43ca87510b5a 0x128457d8c990ec6 0x12442ba851b0c86))) (q (q (w 0x51c40b86ca8c1f 0x2efe28d80eb03be 0x248448d860f1999 0xb9443985cb0b9a) (w 0x26a2172c0eb1226 0x87c16e49a98896 0x2b7c65287c89993 0x2d5e1c68b569997)) (q (w 0x3342529c38b14a5 0xe6200dc0190036 0x8c5534ccd848e 0x1b2c49a89410732) (w 0x6e076801b029a 0x2e5a664c3291991 0x3b450884710032 0xcbc19886788033)))) (q (q (q (w 0x11b44b18662972f 0x3202668c3490bde 0x2ba6075853915d2 0x1f4a669c7990e7d) (w 0x196445d46bd8d7a 0x16042e04cd59152 0x255e4ab82b299af 0xbea653cca70ced)) (q (w 0x9444e04cd9869a 0x2b0c0a54cdb84be 0x337602e8ac3856a 0x193266fc53f0ce1) (w 0x1dd43cd4ce18b9a 0x29262508a4899c7 0x2b3a570c38115c1 0x32ec4624ce5881a))) (q (q (w 0x2f840a34ce7918e 0xd42d24ce98a02 0x33b601b849c99d7 0x209a584cb091505) (w 0x193c4308523195e 0x15d45e04cef8b96 0x252467788cb19e3 0x33be3b687690d42)) (q (w 0x24c626f85151261 0x137c67780eb09e9 0x2c22677cae7118a 0x106c449887b0486) (w 0x1edc3864b098832 0x262e4c5814699e7 0x43a67ac1df09e6 0x33de28d810f81e2))))) (q (q (q (q (w 0x33e63c986ff05f5 0x209a13cc279195d 0x135409e85670a46 0x13fc25884b30a8e) (w 0x1e443b787530a06 0x124457d858f0f12 0x128432184df0aea 0x8d46014cfb8a2a)) (q (w 0x211420c889319fb 0x1fd446088c304f2 0x2ab441342798692 0x21ec430827919ff) (w 0x33ec46485f70b9a 0x2b9c46285db117e 0x33ba13ccaa10cd6 0x105c422887b0472))) (q (q (w 0x209c67b88931612 0x218428985230922 0x171c2e5864f1192 0x137c45f82791196) (w 0x13c213ccae7118a 0x33be2c78b0993e2 0x145467d84910a66 0x337a67dc57509be)) (q (w 0x3c45bc427984f2 0x19dc199860a9a03 0x1534682c67b1a07 0x9e613c864c9a0f) (w 0x32ea684c34505f5 0x2ff46144d0b8b8e 0x104443d823500ba 0xd1467f840d1126)))) (q (q (q (w 0x21ec32685cd10c2 0x2ff613c8cdf0822 0x21ea614c53f142d 0x232413c8c290bd6) (w 0x14cc4984cff97fa 0x224c3c889bd12d6 0x218411c8cf71576 0x33fc67d88cb0b96)) (q (w 0x193c29188270922 0x2ff44648ae7118a 0x193413c8c2910f6 0x24c64a0877084f3) (w 0x2ff626f84f309fe 0x30a61df87190291 0x120267bc5430ce1 0x34360fd8cff86be))) (q (q (w 0x2b7a687c4490c15 0x1e2c21285910c6a 0x1bd437b847b12b6 0x46456182b503aa) (w 0x2b0e22b860a8b23 0x186a688c1bd1359 0x151c33b4d138bd6 0x345e2e5864c9a2b)) (q (w 0x29ea68cc0390939 0x18cc2d64d1b862e 0x347e08183a89a3b 0x12c42d687950e95) (w 0x348e26f84fe9a43 0x1d2578c36b15e1 0x168234ec69d0d4e 0x96450345a19a32)))))) (q (q (q (q (q (w 0x349625085b29a33 0x11e213cc279118d 0x111c0f58d2795b2 0x89c1d64d299892) (w 0x9fc2e388ca9a57 0x34b658682b31192 0x12d2611c4151845 0x31408f4d2f8942)) (q (w 0x34c64f28cd8818b 0x2322699c5e715c9 0x17bc2f3887b0c32 0x186613c88cf0bb6) (w 0x2d9612d807f16c9 0x34d60168039058d 0x34de0148035058d 0x34e62358a9d0295))) (q (q (w 0x2d9e1ce8b67072d 0x26b469dc6570cc5 0x34ea69ec33f1702 0x18143104d3b8bbe) (w 0x35061be85bc9a7f 0x3c40758893108a 0x2c344494d4381b6 0x1bfc1a6805d17ea)) (q (w 0x33ee67d88ca9a8b 0x76c53d4d478b96 0x319c23884690636 0x1b3434d873d0566) (w 0x35261a686810d9e 0x111c33d850707a1 0x43e248810e9a97 0x353664c8aaf1189)))) (q (q (q (w 0x19945e8862f1621 0x2bb26a7c0f114a2 0x1f643e987170ece 0x33ea6a7c0f11a9e) (w 0x209c08788611a2e 0x144c46288c70a46 0x9e446785e70c9e 0x19a267dc64f155e)) (q (w 0x8ec5fc4ae395c6 0x34c46a481490456 0x180a5fcc0f100ba 0x2e942ef8d3b133e) (w 0x8ac11d875b1842 0x34c45fc8d490292 0x3c43408d4f0a6a 0x7fc5c6460380ba))) (q (q (w 0x21144a087530eea 0x16b429c87970f36 0x195c300857b15d6 0x128432184df0bbe) (w 0x32fc19b8b688f37 0x14e442281ff11a2 0x232c3cd84a10c86 0xec430188bf1346)) (q (w 0x17446188c10fea 0x231c291882701e2 0x23246708861118a 0x233c327851319f6) (w 0x45c592499f84f2 0x2ff43b185490ede 0x1d643be899f191e 0x232c3cd84a10c86))))) (q (q (q (q (w 0xec430188bf1346 0x17446188c10fea 0x231c291882701e2 0x23246708861118a) (w 0x233c327851319f6 0x1d44697460384f2 0x180c26b8bf30ed2 0x137c28989a31196)) (q (w 0x218402e80f1118a 0x209c67d88c919c2 0x2abc32788c70a46 0x110c69346038c9e) (w 0x1e6e34281fb03d6 0xe5a4cfcb5b0729 0x1a543438b7501be 0x2b541ce40df8d62))) (q (q (w 0x140a557c0e903be 0x189431788c50942 0xf4c331810d025a 0x22fc15c8cdb0d02) (w 0x353406d8d43192a 0x1244327851306fa 0x1e444b587890ede 0x179c55f878d0fa6)) (q (w 0x33844648279119e 0x224c68b88cb0c9a 0x148c46342b98c06 0x193c15c882715ab) (w 0x2b5656a864e8573 0x264c0ef80db1725 0x99c3408845192a 0x21ec46488bf1846)))) (q (q (q (w 0x233c2f785e70c32 0x224c327851304f2 0x209c15c88610c06 0xd345cc461995aa) (w 0x211445f81df0d02 0x9e44678c2313da 0x2184327851306fa 0x36c56a88270572)) (q (w 0x2d6e3018893192a 0x10840ce819b15dd 0x9e4467845f0d02 0x209c15c88610c9a) (w 0x26a45f1419b95aa 0x23445738447132a 0x2d6c0cd88bf118e 0x209c02e8c950fbe))) (q (q (w 0x224c15c886115aa 0x2f744ca419b8c06 0x224c1be88d1088e 0x1cf463849a98c06) (w 0x2fd437c87b50fb2 0x26a445f868119b2 0x166c4e0887b068a 0x89c12b826704d6)) (q (w 0x1fd446088c30336 0x144c3268279119e 0x186430188930c9e 0x218456a882700ba) (w 0x18b42c7419b8572 0x1e4c3ec86630922 0x9e446786811a8a 0xae4430864f0a26)))))))) (q (q (q (q (q (q (q (w 0x186630c8ad5104e 0x111c4fa85b7079d 0x174430c88bf11a2 0x19341be819b1192) (w 0x66e15c86031126 0x1e5415cc547194d 0x18663af87688c07 0x2c5a4d4c7cf0ee1)) (q (w 0x179c2cb49c18922 0x2b5656a882695df 0xab258bc5e70d31 0x1a6c5adc27f069a) (w 0xa941ca4b8d8e26 0x173464242a58776 0x12c25c9c279119e 0x11a2564c58f1592))) (q (q (w 0x1d0c38b8723054a 0x18c433142a586da 0x2d465a888c69733 0x23145a8842508d1) (w 0x16bc2d885ff0942 0x234437c873d0c8a 0x17415986f50f2a 0x66c454834d04fe)) (q (w 0x14742874b5195aa 0x46446288c70aa2 0x2d4431a83bf021a 0xacc37a895b11a2) (w 0x1fdc1a684a700ba 0x9fc32285ab15aa 0x11a25a8c19b1152 0x2f761a686f90e7a)))) (q (q (q (w 0x52c29981d50a09 0x17409c851b196e 0x9e446785e715aa 0x1e6431184d914ea) (w 0x1cfc4a0878b0d9a 0x310c5dd873b0e7a 0x23044618bdd0566 0x2b5402e819b1152)) (q (w 0x233c2e388c90bce 0x2d44465834d04f2 0x1bfc639814a8a0b 0x130c25b4a758d42) (w 0x31ec4d644c38c46 0x5225eec4910f26 0x310c1db868701c2 0x1a8437f82b31882))) (q (q (w 0x135c26c86b117ba 0x10bc28d84910986 0x179c1a68505085a 0x232c2e388c900ba) (w 0x1fd446088c316a2 0x66c4548279119e 0x3bc343450595aa 0x2f760a48b5181c2)) (q (w 0x31040f183b70d62 0x1a8437f8a750566 0x5c253ac42f085a 0x13845e184f30a72) (w 0x12cc24f8ca297f3 0x1a1c11f8c0d1192 0x1b3c34d8cd917f2 0x232c5a881490d92))))) (q (q (q (q (w 0x9fc13b83b70766 0x10bc1518279119e 0x29d43b6875511a2 0x66c4548ad500ba) (w 0x1b5446188c10fea 0x137428688c48767 0x353464c810d093e 0x124c0a484b309ea)) (q (w 0x339a26ecad501de 0x2b540cd88a90232 0xefc3238ce697f3 0x2a8c26e8b5f17f2) (w 0xacc37a86fd12b6 0x1db43aa85050766 0x22a456a805d14ea 0x230c46087f50336))) (q (q (w 0x19f42a888c48767 0x177c2ff86070942 0x188c31084b5118e 0xecc3d186b109b2) (w 0x234453a87550f6a 0x230c212842d085e 0x9e446787f51182 0x2b5402e819b1152)) (q (w 0xacc4d883c08767 0x1e8e2f389e089bb 0x23242b985ff0922 0x232c65185c10b86) (w 0x46426e827504fe 0x147446284a50c8e 0x9e446787f70c96 0x1740cd88a90546)))) (q (q (q (w 0xecc46388d115aa 0x146467343b38a0a 0xece56a85050766 0x191408c84a11649) (w 0x178c116893c8a0b 0x26c631b85028b87 0x19ea1d9c34d0765 0x143c2738131039a)) (q (w 0xeca4f0c5510a12 0xece13c88cf0d02 0x1d7c1df86350b61 0x19143bb87730e46) (w 0xefc66285b094eb 0x29d428186370c66 0x46428c8bf98942 0x2d3c4624c0d8c8a))) (q (q (w 0x2b5413f8c0d169f 0x2112611c19b1152 0x32e406d80eb0b7a 0x2324289805d0922) (w 0x2b5408c89a30c9e 0x18dc1b58c231196 0x66c454836d1126 0x16f65a783b3117e)) (q (w 0x310e13d827712a1 0x37606e80e703cd 0x5240a5827b04ee 0x1c7c36780e7877e) (w 0x321624884b698e3 0x23044618c710ea2 0x46432385bd0fea 0x146402e819b1152)))))) (q (q (q (q (q (w 0x171c4648ad5169e 0xecc61188cb0c9a 0x17424884c298e3 0x179c56a8b4f0a32) (w 0x232c32685c71192 0x130e13c88cf1846 0x328e0a581b115bd 0x329e08c86a10e46)) (q (w 0x31c465387551909 0x22a42de84c3069e 0x2d3c28c805d0336 0x19342e388c915aa) (w 0x2322261cc231196 0x232c32685c70922 0x11244ba4c719846 0x102423c848111a2))) (q (q (w 0x8f443d889315b2 0x6ac63885970472 0x171c46485e70fee 0x233c61188cb0c9a) (w 0xecc45f88c704f2 0x1df42a449758f26 0x140465fc759196f 0x191c2c78c7b0c66)) (q (w 0x1e4c4ba8c710bce 0x46446088c30eee 0x2d3c28c819b1152 0x233c2e388c915aa) (w 0x193426184d704f2 0x39a4bacc231196 0x25d43508723194e 0x230446184c309b2)))) (q (q (q (w 0x191c2de83b30fea 0x1740cd88a90232 0x39e56a8b4f0a32 0x224c43d8409075d) (w 0xad469682270472 0x2b7c06d87310987 0x1c8c37f8ca70292 0x22fc3fa88c30d42)) (q (w 0x22a408c85bd0766 0x1742e388c90336 0x193456a8b4f0a32 0x18724bacc231196) (w 0x19f421a85ff0156 0xefc212873104f6 0x31c608c864715be 0x22fc0cd84c31151))) (q (q (w 0x1742e388c90766 0x2b5461188cb0c9a 0xd3c19e80dc8987 0x31c438f869b0986) (w 0x32b431985010a8e 0x5240a580db03aa 0x16f43fa88c11186 0x66c45481190c8e)) (q (w 0x2b545a7851900ba 0x1ddc46883b3117e 0x25d43c98c250f6a 0x232413c88cf0bce) (w 0x308c465864d0b8e 0x11e40f98ad881bb 0x224c43d840907b6 0x1cc415a8d2d0472))))) (q (q (q (q (w 0x256c34d8adf084a 0x230c06e86c90d9e 0x66c45487f70fea 0x171c4648b4f0b7a) (w 0x22fc4638ad500ba 0x232c32688d10766 0x28a423c40dd9846 0x10241ed8ad9040e)) (q (w 0x34b411c889310f6 0x66c45487f7056a 0x2b5402e85c71192 0x23441d988bf118e) (w 0x6ac61188cb0c9a 0x2a8c651427981ba 0x46437a86fd12b6 0x9e430b8c848767))) (q (q (w 0x25d43aa80dd0766 0x232402e851901ce 0x16f45a7864d0b8e 0x66c4548c231196) (w 0x144c32740dd95aa 0xd442f68b8081cf 0x2e4c6a388c88337 0x374430864d0b9a)) (q (w 0x3c44c68bd081bb 0x9e628b811906da 0x23121d9c1ff0901 0x3764638ae701ba) (w 0x130e32b85e50cc5 0xb0a2dec275058d 0xe040ac84490542 0x10241d383af08f2)))) (q (q (q (w 0x345c1ac83db04b2 0x1796317866682b3 0x2332398c62d0ccd 0x343c33b47b581ba) (w 0x29aa3fac5271646 0x111c23d8479140a 0x7ec0f580988fef 0x218611e859683f7)) (q (w 0xe5a454c233129d 0x2dd434388c181c6 0x16ba461c233048e 0x592189c313061e) (w 0xd4423848cb824e 0x19e24bac1e1119b 0xf524c6c6090892 0x110c04c8ad5824e))) (q (q (w 0x31da5a7c35f06ae 0x18cc2c74b818aee 0x198a611c4f51727 0x3032638c6570bc6) (w 0x95c4ed4c7784fe 0xcac197822493b7 0x7060e08a76990b 0x2ada526c37f1499)) (q (w 0x170253bc9410f16 0x160413182530ef6 0x2b1e1c48ac6956f 0x328e16280b7058d) (w 0x1dea087c51b021d 0x14e46474ca7870e 0x25ac3e98b6a995b 0x5925b5c7151276))))))) (q (q (q (q (q (q (w 0xf4a66dc1610052 0x1992673c3870532 0x29be1ba8a9714de 0x3b607680530299) (w 0xf820e4c1c90265 0x1b644d6816f0cb6 0x10541d74cfb8d6a 0x349e2f38a669a1f)) (q (w 0x221a696c43b08f1 0x22226a1c8db0692 0x220a6a2c8dd0692 0x19c26a3c8d70692) (w 0x97c1d74d498a66 0x1e8407f88509a9b 0x354e29c8b4c9aa3 0x41c6a64d5581d6))) (q (q (w 0x277e1c089de9aaf 0x35665ca8d570f72 0x356e128825f0f3d 0xb2a6aec65901b9) (w 0x34c0e44d5f84c6 0x358614983d28393 0x1d726b1cc790a05 0x96c1654d65870e)) (q (w 0xb226b3c35b00c6 0x349a162c2c50056 0x140a6b4c5e71812 0x18b431785b119c6) (w 0x115c1e74d6b8c86 0x7245bb4d6d851e 0xe0c07f83aa9adf 0x12402583d29ae3)))) (q (q (q (w 0x35766ae86629ae7 0x2b243ca86110b59 0x12442ba8abf0f12 0x35de2a085309aeb) (w 0xe6a6bcc5b50ced 0x1e3465a4d7b8486 0x32d633387d30ece 0x4ca6bec4250cf5)) (q (w 0x12c1ea4d7f8712 0x182c33c4d818092 0x3616075860e9b07 0x17ac121893714cd) (w 0x34562ff8d149b0f 0x3026c4c7750f21 0xb0a6c5c5610abe 0x2b0c33b4d8d805a))) (q (q (w 0x34126c7c67b1587 0x3ac5754d918aae 0x7ea6c9c4df0a72 0x365624084790892) (w 0x176630082d30bb1 0x1b0628187750d81 0x23626aec3ff1ab9 0x114433c4d978d02)) (q (w 0x21440838d509b33 0x36764d486629b37 0x367e1e981cd079d 0x12442828d890b25) (w 0x125449e4da18aea 0x15d456d4495891e 0x100c0bc81a695b7 0x139c09685109b47))))) (q (q (q (q (w 0x369e17c85fc9b4b 0x11e423d835703f5 0xd7c03182ca9b53 0x2ae61218ab89b57) (w 0xe1413981c907a1 0x1bfc1574dad87f6 0xa3c22683ce9b5f 0x1a4163444d870a)) (q (w 0x13425240699946 0x12966b989a6858f 0x16924d3c43b1b59 0x25ce2b9863312e6) (w 0x335a6d6c5ef1235 0x34342214cd78b92 0x96c5b144439b52 0x10ec1c283ce9b63))) (q (q (w 0x36d624884f49b67 0x2d8a6dbc2431115 0xa4c66b4b6386be 0x36ee1c487c09b73) (w 0x1dbc3ca8d1d0a05 0x2ac054861e9a3b 0x34762508d1c9b7b 0x2e544ef8d570f3d)) (q (w 0x1ae43c285489b7f 0x19c09b81649b83 0x25b43344dc3811e 0x1e3e3c786669b8b) (w 0x29be32c842714dd 0x1c7c281875f18f1 0x2de253ac3bf14ea 0x2d40354b79884e)))) (q (q (q (w 0x12c426b8c2e98f3 0x34743a985030c02 0x12843c487910ede 0x41412f83aa9a3b) (w 0x36be0278dae9b8f 0x372616583230541 0xe6a53cc06514f2 0x1bfc1564b119622)) (q (w 0x13c06d81629b97 0x140c25984f5021a 0x1e443b7875312d6 0x15d424885930f12) (w 0x373628a84a109be 0x12442d8861909e9 0x15d426f84a10a2a 0x373e37d83948c33))) (q (q (w 0x1afa67ac53919e9 0x374e56f8dd18e46 0xa7a6dfc40b1b7d 0x1342534dd5843e) (w 0x31866308c9e894f 0x25f23a4c0450e91 0xe0c64b497d881e 0x327e1ad8db0992f)) (q (w 0x28125e1c3791785 0x14542824db188b2 0x34fe19e8d3e8a0b 0x27a255bc5c9156d) (w 0x212c63a49e99ae6 0x31ae47f8c6a98eb 0x2b82617c487185d 0x103c6944ae18022)))))) (q (q (q (q (w 0x2d960058b649a53 0x36824c2c00b1309 0x1a046684da18a32 0x331e3228cc699a3) (w 0x310a5d2c0411749 0x120c24a4c438086 0x37363218dcc892b 0x306a53ac64714e9)) (q (w 0xd4469e4c1b89a6 0xd8404883689a7b 0xda60708bc286c3 0x33d2570c00f15c1) (w 0x2443054bc381d6 0x34f63408d3c99eb 0x14c268ec6431a39 0x2b0455d4dd782fa))) (q (q (w 0x277c6ab87c49583 0x1c641de4dd9972a 0x377620186e69bb7 0x15aa5a1cb4303c9) (w 0x253a6efc5510a3e 0x2d326f0c23b0456 0x378e29c84df0a2a 0x154459bc4e7166d)) (q (w 0x15bc05c8a289bcb 0xea6f3c0470aa2 0xb6417f4de98936 0x29144b686669bd7) (w 0x124465a4ded8cb2 0x95c1d64def8be6 0x37ce1b78d7a9be3 0x30b26fac24116e9)))) (q (q (w 0x10f41f74c2d8a82 0x37de22083ea887b 0x11ec51480bf1859 0x22f43f981ff1b2a) (w 0x3bc6374c2d9166 0x37e607884f298df 0x100c0be8a1d1475 0x3ce0798b749477)) (w 0xe5a6fdc37f0751 0x37f649a87cf14a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(12,316939248823404318968938438661),(13,26599393536268200399020037),(18,129659803073003585993244677),(42,66497783024292733092102268),(47,9740061028098951421956),(52,8560050449808729768068),(53,92368641532036),(55,9334921796642040709254),(56,147014943821589445931622765391756130459654),(59,25942680003083386629978382538154258800297690316804),(70,14942214005766452543494),(83,1477229060987322385),(86,195719848108068),(98,10256632915856673923093),(101,130869245464505973024653331),(110,16711630906),(111,419240837358325359305714266051415610802180),(115,2039897),(118,10330573027183763333125),(121,119988322805688494993874950),(135,55528894308377),(143,10256632915856673923090),(144,10256777044239291965458),(152,819742003801809042),(153,963857191877664914),(154,963870386017198226),(155,963870386419851410),(169,53198971810228306418278551),(172,631424682789077917966160699526),(192,842262201163104388),(205,309517955927918916181304786950),(218,94905178124557991190716439),(219,128108406833255),(224,797232802361991302),(227,1004400035360940166),(228,117658147291287),(235,85837127659277656353087508),(243,193137990638882247014594248710),(244,6420192103512862228614),(248,1013405584475758726),(253,869290396399935622),(310,1026919682631073957),(313,869298094726373530),(316,391843407707971592),(322,10846928735012546469922),(323,10847144907794660253730),(324,10847144912193109418018),(334,70126220951332925597876386),(335,1035923583082487970),(336,1035927981531652258),(338,1072094764001091355656017322025),(340,1013431976714305617),(348,108208269226468290463522886),(354,1044931881915957381),(355,1753287),(370,9298280537558255640601),(381,1333091880732491801),(393,13208400238163494576175),(400,102266461061291),(417,421999318507089064353437917760836690321433),(432,105564995944616),(436,1860016884418813971),(457,13208400238163696074790),(473,1013416031648350365),(486,104465887019143),(493,9408708771837367287942),(499,94905178111042243969409047),(538,193137991266184144307630505990),(542,7121289991997915218074),(543,869299743993495686),(545,7121289989798489202822),(550,102816619552937),(551,6936818045462370312349),(574,7121298993149721706653),(586,32040260813409268827045894),(593,179227241136199),(594,7896030720147173081234),(595,1884359),(606,1824016128436437058),(609,1711438235534450733),(622,292172589650911815061104410632),(642,1540287703248461849),(676,23488880670),(710,462802131792660150781179339580333868761092),(712,2152277821944756363252797454091159560551342088),(720,1062977070778040485),(734,1044928033289469991),(737,170159296240628312797428577792247944232964),(746,124826092412250233525387314),(748,1039906509222196338817910661165),(754,1711436585126035539),(769,124830999246169441615732806),(771,1648378493627318318),(775,463926292795039764),(780,4353895527688249327636),(796,15643388478538002350130),(804,1787994479853748278),(810,136904567357609),(826,1860053724232704050),(833,2028404381750012634529708617285636),(834,7121289989798757662854),(835,14499438098204019703812),(836,169328482099236),(837,163418362162067680691423854596),(838,1806001729926955074),(839,84628312650750550461325332),(840,15089733908562725355524),(841,2150187981331948967366226124005410),(842,14610172612439680614406),(843,1607820805260312608),(844,11400650846886330859556),(845,3481897),(846,1582216129874555527191914881269764),(847,11400664367030457630740),(848,3547417),(849,15237402452140222726169),(852,3219725),(854,3350797),(855,732917933985686815728478642184),(856,14462598659850004201478),(857,124824616366432827151122451),(858,14794640053176776130566),(859,124826092376219787239112746),(860,15089787958356128956422),(861,15385134061506068627506),(862,14056968488198980911154),(863,15938536383717355175986),(864,2474746155116704740840080767598614),(865,10293580449398241935364),(866,3252503),(870,3449113),(872,3121433),(873,1711438235534573669),(874,3219739),(875,801725406134829203),(877,1274576973897236546),(878,3416349),(879,3547421),(880,770025000933514111128000733204),(882,3350817),(883,855787295844221085),(884,3252517),(887,3252519),(889,3350823),(892,3449129),(893,2531625),(895,3547433),(898,3416365),(900,3481901),(901,3547437),(903,2531609),(904,4722929499896832999453),(907,3547445),(908,2547993),(910,3449143),(913,3547447),(914,3383611),(915,3416379),(918,3547451),(920,1711436585126092892),(922,3350847),(923,89070240825411),(928,743179710624866450),(929,3547457),(930,1657456063102681136),(931,3252551),(932,3763523139640452431888),(935,3449161),(936,3481929),(937,3514697),(939,1751958534398509122),(940,1769972932907991106),(941,1783483731790102594),(942,855784546461098147),(943,3481959),(944,1837526927318548546),(946,98960542998536),(947,3449173),(949,187470289715220),(951,3383639),(954,3514711),(957,109412279795844),(961,774708206148550700),(963,756693807639068712),(965,3416421),(966,3449189),(967,1607853794636169308),(970,3383655),(972,3481969),(973,7121289989798757638278),(975,139648849559684),(976,1026909785281298532),(977,38690238409138051903684656),(978,8707908163811694452905),(981,38690238400125902631862304),(984,729668911339962396),(985,1035916984536039526),(986,1523770),(987,15237560108916392214578),(988,963859390498111574),(989,810737003167514676),(990,864780198695960640),(991,819744202422255670),(992,136350314676356),(993,729666712316706840),(994,1134996176338190460),(995,123156175143044),(996,1540282755446136857),(997,547226928240431270665586376838),(999,3416445),(1000,11437512784544503603238),(1005,169328750534681),(1007,103366375415972),(1009,980563363789814059693632929821),(1011,846776247359012997),(1018,140203169390785),(1019,9408915944018302918790),(1035,229252738228249),(1072,13134568224770857803817),(1088,51987721295471544337940496),(1108,982954919004746136508650536964),(1120,1387137825643929619),(1121,8053089726611606117099180201844742),(1125,7969817686545936883848),(1126,1441222253865074705),(1173,1441222253865320493),(1174,1612345298024587311),(1175,815240603264786566),(1176,2810197),(1177,1013405584475791494),(1178,3416373),(1179,1607814207385141268),(1180,1711438235534458939),(1181,3449141),(1182,262466865186185459019685085188),(1183,864796144299327633),(1184,3416405),(1185,77076068507949713904205980),(1186,1535763211222384672),(1187,169328482099220),(1188,3481957),(1189,2924853),(1190,1391671665264181284),(1191,14647012050793696116740),(1192,1582191371073917402547305542893572),(1193,13208332683067693391913),(1194,25942680003081725013854013281011702741382419578886),(1195,1445681871416770568),(1196,1026915284316102803),(1197,3383607),(1198,26296534919090384597680153),(1199,2941285),(1200,15168061587),(1201,3121473),(1202,2924865),(1203,1715941831134920736),(1204,169328750534676),(1205,3514709),(1206,3121461),(1207,37783433354950487688232980),(1208,37783433354950488090910740),(1209,102767254987908162347794452),(1210,1441222253865050129),(1211,1387164214124494893),(1212,1387137825644060713),(1213,869290396399902854),(1214,8707732492637753811089),(1215,8560320698772056490117),(1216,1711438235534573597),(1217,1044961022799282308),(1218,127558718095523),(1219,2793781),(1220,3121467),(1221,12581075792630986752020),(1222,140203236270255),(1223,16980082797),(1224,1031423831544316038),(1225,11806492703663296061465),(1226,104465887043734),(1227,743183008958398598),(1228,11585253403306211369010),(1229,9187541524128665510052),(1230,855784546460967059),(1231,13135468948546837192740),(1232,1715941831134806048),(1233,16711999717),(1234,11843341154166113714198),(1235,9335016377732713341080),(1236,3121495),(1237,9298190461722250543268),(1238,262466865186185465617560240134),(1239,125908175700131),(1240,103367511405016790554009622),(1241,136904701681880),(1242,10330573020586223779860),(1243,140203706294487),(1244,1535783004847767588),(1245,136352395174041),(1246,139102986444981),(1247,1026909235994984512),(1248,292184378116679264721718345798),(1249,267425577478455518377904734220),(1250,8412530542063915925548),(1251,2629941),(1252,139103590383789),(1253,7121258459103539544200),(1254,2531629),(1255,103366240968851),(1256,1711436586065690653),(1257,1711438235534458909),(1258,1531272257656619028),(1259,139104060186797),(1260,139103590424749),(1261,125906699329699),(1262,9408708775686597656730),(1263,103366241099939),(1264,77077323008161509486805144),(1265,869292046204256390),(1266,163281033789465),(1267,100616656674966),(1268,824256599149428880),(1269,105015240040582),(1270,1031430429688086701),(1271,869295345141883030),(1272,2924885),(1273,30528992813381748808515604),(1274,140203706032311),(1275,1387138925356941332),(1276,38690238463185095924400196),(1277,3121493),(1278,1711438235534327867),(1279,1711436582240083997),(1280,1008908575474966583),(1281,13171506750016075644966),(1282,140200484544671),(1283,1139510223473844388),(1284,8560329682331811217544),(1285,1148518522240098454),(1286,16980475997),(1287,176475173322772),(1288,38688024543114886778191892),(1289,139100369035427),(1290,9335097462319832473764),(1291,139102986444973),(1292,1391682657964130336),(1293,56826413405900393277423750),(1294,102816350781572),(1295,71333560175304735051776163),(1296,1391660668872589332),(1297,6752269531134546804870),(1298,106115422937238),(1299,1044931881915932808),(1300,1148524020670529670),(1301,9408708775684785438854),(1302,88521223381056),(1303,139102986444957),(1304,139102986346653),(1305,139103321890973),(1306,139103321948317),(1307,1148520721599053974),(1308,139102986395805),(1309,6899861495923642253444),(1310,9408852908468806017184),(1311,6494033129601171218568),(1312,140202833797310),(1313,1148522920890466438),(1314,1387141124380196884),(1315,10805829785),(1316,31133308239327158769999913),(1317,6899906537417474179206),(1318,855786745685713050),(1319,11585104753182225391642),(1320,1711438235534327859),(1321,855787295844180131),(1322,316950432383413983513506349088),(1323,1117018063993380901),(1324,196266382737444),(1325,3726683693039764258852),(1326,1531393202660483097),(1327,783714856385847430),(1328,12618104422856315822102),(1329,535978939097980948),(1330,58337570675921678262050950),(1331,1603340847884836900),(1332,169328750534692),(1333,1076457628526428294),(1334,140202632290487),(1335,316950432789363953623858864169),(1336,69822476669749443081404550),(1337,123709555400902),(1338,255042247670868609510366560278),(1339,15385039469419205787668),(1340,41376927457355189521493255825501921413),(1341,193137688850243785514731831302),(1342,103366643851428),(1343,106115422920868),(1344,869299193029795985),(1345,169328347742233),(1346,1031424932129906845),(1347,1711438235534458979),(1348,114861087521699731826581540),(1349,1396180759362289671),(1350,38690238463185093508186160),(1351,38690238400111058822291504),(1352,8523427183136846692516),(1353,881488572200419183259267137589),(1354,562985691509088301),(1355,11437445230550093021225),(1356,968374537145335961),(1357,1387141124380270633),(1358,2629913),(1359,3712121714295909716684660910792724),(1360,16980476129),(1361,3514649),(1362,11437512782895236112425),(1363,12544182331974244278297),(1364,8707903660214080315556),(1365,968378385771675801),(1366,16711950489),(1367,26598766346961997491544072),(1368,1261030437799796756),(1369,16711868569),(1370,1531279404549464084),(1371,8523427179288354660498),(1372,1603338098971156525),(1373,195720318328868),(1374,7969961829224420925593),(1375,195720318345317),(1376,163284725309476),(1377,1148544363716403383),(1378,11806492703664504168489),(1379,118209782268051),(1380,32644723813299024409706564),(1381,31132238197548901296578568),(1382,8449455562006669402260),(1383,1031427680909017257),(1384,1040435979809603753),(1385,11843273600171703156777),(1386,855784545655709849),(1387,1603350193599430724),(1388,869292046472691846),(1389,13208400238163696214054),(1390,9372067513856114532461),(1391,11437373172956055093273),(1392,7896030721796641939608),(1393,4722929492202869096496),(1394,4722929499900524232752),(1395,16711950551),(1396,38690238310048412123504665),(1397,37783433354950490037305364),(1398,12545173129391166103572),(1399,1603350193599184932),(1400,100615380688935),(1401,1582191373794443236556237485244420),(1402,1531291499445813268),(1403,31133492661725849324666884),(1404,1535786853340037188),(1405,486444291670597652),(1406,1715930838434856996),(1407,4612172462718655553572),(1408,869294244891959444),(1409,7932901677101242024083),(1410,11437512780696078565398),(1411,26598323611591230288461832),(1412,1607835650412396612),(1413,316939248823381792174238777352),(1414,10920927384338698674184),(1415,842272647731773588),(1416,27808540847417753757581332),(1417,3394597271413300019220),(1418,118761685827734),(1419,1391681011112968228),(1420,84628054247692739853574152),(1421,103368729025234195102449734),(1422,66497856833785376866992273),(1423,66497856896837421186056339),(1424,68311208692245968312369315),(1425,17114570942),(1426,12618104419557713690646),(1427,1148522920622030982),(1428,702645108310474773),(1429,1387138925357015081),(1430,1026913077574344741),(1431,11806492703664504037401),(1432,6752228991040648011912),(1433,57430728741759516167766150),(1434,1531274456747139092),(1435,999917878961709203),(1436,1391638675888324644),(1437,9408708775136103604384),(1438,1026913082406707240),(1439,11437445230550093045801),(1440,1026915276597567525),(1441,193132549993065123368197554182),(1442,1301598571661459522),(1443,8412471985915394564120),(1444,106115691372688),(1445,8191327264457341984921),(1446,38690238463176298958831636),(1447,58337423101966889293914246),(1448,14499438098204489588742),(1449,968378385771675807),(1450,3345258794723617902105299819091628498043928580),(1451,855787295844049043),(1452,855787295844155549),(1453,10920936398135492943908),(1454,8449410519962276364451),(1455,14499438109751106387972),(1456,140203706007647),(1457,7121204412059384684677),(1458,465521676315952699018717667461),(1459,119997251088368065889599494),(1460,1148524020133920928),(1461,11400664367030457794580),(1462,131403183644834),(1463,140202833535135),(1464,62870636635070970534658181),(1465,1148521271623344298),(1466,14647012061241271173124),(1467,1148520721598988442),(1468,35665710021103761037115412),(1469,76170739197792748142100620),(1470,6420228132859636949126),(1471,12949965645805820968966),(1472,250093811727716662957159006212),(1473,136903627309080),(1474,1139516820744978580),(1475,49849214274198931265674694322282496021),(1476,10920927381589718278152),(1477,797232803100295327),(1478,11400551744051941285924),(1479,195719848108073),(1480,103366241132707),(1481,1603340847750471748),(1482,103366241001619),(1483,17114194087),(1484,1711438235534458931),(1485,1148522370127544364),(1486,1657456070417711152),(1487,1121523316177535108),(1488,38690238463185092702781476),(1489,13577380158381530390569),(1490,1764762774112797123438590556241924),(1491,734172511370125458),(1492,1531274456746590213),(1493,9408960997608910413984),(1494,316932297057197157435354382356),(1495,102816485318825),(1496,139103590645933),(1497,8264988121268500013188),(1498,139102986281117),(1499,17114316895),(1500,94912114086816707875545129),(1501,1441222253865320489),(1502,462830544142482101376589985987655431782416),(1503,2509049957139282599958),(1504,195719848542244),(1505,37782178859245040109297686),(1506,11806492703664705478697),(1507,10920711208807604494361),(1508,1116992224263118997),(1509,90673421170501635002310673),(1510,13135221312139983339556),(1511,1135044009858662486),(1512,169328347856921),(1513,16040902833),(1514,1148544361770180768),(1515,1121526065091354788),(1516,2150128559605231365866450237669382),(1517,1035932928931324066),(1518,7971680247255909444440917471723526),(1519,69519986951421555606069398),(1520,2810137),(1521,963857191877664917),(1522,7896030720147173081237),(1523,6004286544417928623509455730057224),(1524,13134644785966536302633),(1525,127246194837970612620959769),(1526,17114603710),(1527,1139547057851572252),(1528,37480611536674782240587804),(1529,1531272257321148436),(1530,1072111389055504385188481409032),(1531,107606942186564821218172948),(1532,35667112104275344477175830),(1533,1261056275853246471),(1534,35666780080896968118288404),(1535,973123633484082245029406982164),(1536,1391638675888308249),(1537,238717171281461273),(1538,169881324855332),(1539,176475173437476),(1540,1607855444105052268),(1541,105564995911839),(1542,463918594066268185),(1543,13577380142986220134439),(1544,1139514621720625180),(1545,202318730092592),(1546,103366375415956),(1547,1139514621720789020),(1548,1008905833407086636),(1549,2251535652839837332216208691347460),(1550,1333091880732508165),(1551,56494705102121176506347322955708727316),(1552,84628054292737532555853841),(1553,107606942218116410043301908),(1554,1603340847750127651),(1555,262466865186185469467260141572),(1556,2393542227302386202213211216969736),(1557,105564659392553),(1558,869298094390616118),(1559,262469585527588075253608267780),(1560,1148541612788990031),(1561,84628054184644544429195281),(1562,1062975421308764229),(1563,1148524020133937302),(1564,1148524020133961894),(1565,127246379305422348389908548),(1566,11437512782895235981337),(1567,6004321182253595113821105285251080),(1568,1333091880732483592),(1569,1582191373794258791636246970105860),(1570,1062975419295498403),(1571,980472087565787576298069237766),(1572,1148524020469522592),(1573,140200484675759),(1574,9408695258839394877584),(1575,421969742677092898114105378711087295365124),(1576,462801633068475551309783847059577274155012),(1577,15168364722),(1578,68912682878179236649353232),(1579,1396215947962236935),(1580,8449478081104518152220),(1581,1711438235534573645),(1582,1008905833206161436),(1583,777463219085680584994119172119),(1584,869298635421351964),(1585,1008910232526880796),(1586,11806492703663765790737),(1587,11806492703663296028689),(1588,8264618768366909505552),(1589,9371423412789482602512),(1590,973040820109872077192202076164),(1591,15385039469417393758213),(1592,1711438235534450789),(1593,89462835188960216867856392),(1594,47152018017013026699575312),(1595,463918594066292761),(1596,92369782382724),(1597,1603340848153272388),(1598,84628054148616846921859080),(1599,792376530542399082087926087711),(1600,1711438235534057501),(1601,1531272256381157395),(1602,8338788606713825362083),(1603,1715922041469288516),(1604,15053106174029034176557),(1605,15168086163),(1606,869298093786661009),(1607,1531274456679522324),(1608,136351590015108),(1609,576509136117039112),(1610,100617461989524),(1611,815246651317002387),(1612,1531271706625384468),(1613,55012803243485373355442204),(1614,56826192017950459277180956),(1615,779215655408902277),(1616,1008912432087007260),(1617,1044928033423917201),(1618,2810167),(1619,896316943174353028),(1620,36890438121090866031442423431178674322),(1621,100617462005910),(1622,12544348967906618581012),(1623,1261043632543342617),(1624,3501383072076678909896677029285106715099103250),(1625,3501383072076678909896677029285106715099103255),(1626,37783433354955438108115012),(1627,26307452958),(1628,26599393603808450243100680),(1629,136904768757975),(1630,4722929483404561260569),(1631,3911137628477079437342),(1632,1715941834155196464),(1633,69822587350213885338714246),(1634,2941239),(1635,33249260383967548939845673),(1636,11544125607),(1637,3468379733113528795161),(1638,11363649242107861958661),(1639,9298280533160209621017),(1640,4612235493320216125472),(1641,3023169),(1642,1135009372893569078),(1643,1040457421292904614),(1644,1333101226581327897),(1645,972865490711134341),(1646,26598139103620296039669782),(1647,16980385980),(1648,16711983273),(1649,2941271),(1650,9335083931726721204393),(1651,127005875265686),(1652,2393557092557860895820887300947988),(1653,8560320698773868290181),(1654,1613973),(1655,32644723813301223969931332),(1656,195719982784548),(1657,11400637341584805478450),(1658,16040902801),(1659,16980082845),(1660,1607811458002092057),(1661,28682839465138519396635840648196246532548089479174),(1662,238717171549937689),(1663,869298093518225553),(1664,4353710854812477890582),(1665,140203169398975),(1666,17114644702),(1667,17114644705),(1668,1333090231465050137),(1669,1121523316178034903),(1670,869298093518200977),(1671,815246651317002388),(1672,2150170650171398972037977946062854),(1673,13577380159482451329069),(1674,17113669727),(1675,16711999657),(1676,1139510223473844393),(1677,193137688850243783865464389638),(1678,485940335558613326882307766339218662539268),(1679,846776247694631065),(1680,292187098531859827510028582980),(1681,12618104422856315822150),(1682,13208400242012121128998),(1683,1603350193733672996),(1684,9408708772936878891142),(1685,846776247694557221),(1686,869298094726373552),(1687,12101528031499435769864),(1688,292763115588976665),(1689,4722929499900054470704),(1690,1044943426788049029),(1691,1044928033423794309),(1692,316939248823444842569021964296),(1693,208915800236139),(1694,7707625157974313791026465851293702),(1695,13577380155632751337513),(1696,869295345544437908),(1697,1026926279700283441),(1698,1035933478955040817),(1699,963875884916981809),(1700,16980082781),(1701,9408816876921464217778),(1702,846776247090577541),(1703,4722929483406507417625),(1704,68915450169053607925415964),(1705,38690238463174099532488724),(1706,38690238463174099532488729),(1707,846776247090651269),(1708,7896053239794778742870),(1709,1144013822497169554),(1710,940909692462844517304478179436),(1711,8560320671284265549957),(1712,1040432131183288470),(1713,7261949424761281316156492445171734),(1714,104465886945443),(1715,1044930232648343685),(1716,4722929499900188860452),(1717,37178269378793631952191510),(1718,1148518522240229545),(1719,77076917049169904617586839),(1720,99516809453715),(1721,12282380423),(1722,38992211600618577722015814),(1723,1013431976043192474),(1724,1148546013588078791),(1725,11363649242107862163476),(1726,17114579007),(1727,7896030720696392024215),(1728,12752183431),(1729,140203169136814),(1730,463926292795072537),(1731,3800484171886946000916),(1732,2924887),(1733,68010305578557651431817352),(1734,7268809891495854506117),(1735,140203169398967),(1736,17114644695),(1737,37783433354948290946506777),(1738,9408708775685859287174),(1739,123158188269693),(1740,140203705983159),(1741,8412530538214551486492),(1742,1544805049321865324),(1743,100617260679327),(1744,3800484190578979143705),(1745,66497819940297229112336524),(1746,999917328065290387),(1747,138554371449009),(1748,7121298999746523013254),(1749,8560158537849054044293),(1750,1135032457738616877),(1751,15975497387372452298788),(1752,140200014782623),(1753,106115422937254),(1754,1531279404549423124),(1755,1116987272366301221),(1756,1040457421293019305),(1757,1116993324915638404),(1758,13577380159482920968209),(1759,1144020420372275357),(1760,3505232680066530541574),(1761,534854781218009700555769921681),(1762,1391682661991153756),(1763,815249400431583365),(1764,574473698178420331718269747336),(1765,1950085029682266148),(1766,7969682547217141522468),(1767,163281033904164),(1768,11474424317879643684914),(1769,2474746155116667824822939088732185),(1770,1035923583283822759),(1771,999920077649698973),(1772,9298005789396704665724),(1773,10367601628269349584918),(1774,855786745484386461),(1775,9408852908468738457753),(1776,119988322805682997972582406),(1777,4722929499899114528788),(1778,9408852906269715144851),(1779,631417430082859082967732715657),(1780,8412453969323701108869),(1781,56826413396900891879309452),(1782,37782916774040687840886804),(1783,4612235513113439043629),(1784,8449455562006669320340),(1785,11363649245406598373396),(1786,119988322805688496067747846),(1787,9408708775686597656746),(1788,12544200349672228167705),(1789,103366643851412),(1790,15385161086951720656916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c433685f70839 0x380631286629bff 0x2842701c521058d 0x28ea508c0e903be) (w 0x2b7a51dc00f0016 0xd344354e0586da 0x38261a6885c9c0f 0x382e48c85e71249)) (q (w 0x3e407286c30189 0x38362c282248d87 0x238a707c0f1106d 0x1c3c0a34e118d02) (w 0x384e14c83ce8e1f 0x24ec4a487d31511 0xc8c1b34e158e26 0x79270bc2ff044a))) (q (q (w 0x18ac1dc46e38dc6 0x4fc15943b98782 0x38662ae86768783 0x386e4ad8b3f1179) (w 0x20ca70ec9c7128d 0x6ec0a34e1f81e2 0x266e129899a9c43 0xfe4686843f1b51)) (q (w 0x2ae41218a589a1b 0x93c2fd4da986da 0x160c4cd4e2384a6 0x38964a58a689337) (w 0x389e1a0823505cd 0x26b2714c40113bd 0x280c55f4347868e 0x1442501c5750942)))) (q (q (q (w 0x1d0460a4e2b821a 0xad23a0c40d0fbe 0x10041d44e2d9bc2 0x38c611a839c9c5f) (w 0x4c2719c12307a5 0x334c3104e3589ce 0x13c44fd866099a7 0x3252330c4910bce)) (q (w 0x37843ad49fb81b6 0x38e60818c149c6f 0x198a079c0f30739 0x14ec3344e3b8bde) (w 0x105471c453b8bda 0x38f62f686689c73 0xc1a71fc4a109fd 0x1bac1244197832e))) (q (q (w 0x4646804005800a 0x1bae1fd866e8493 0x3392237ccd308dd 0x12445534cd386fa) (w 0x39061c283d299cb 0x390e48185f71105 0x18ac603cc0708e1 0x18ac6e782b49c8b)) (q (w 0x2f3e5e789249b9f 0x2f42723c10f1205 0x13946eb4e49930e 0x179c4a683989c97) (w 0x3936313862b047a 0x2cf4672849115f1 0x189c439886d0a36 0x146c6fc4af98c52))))) (q (q (q (q (w 0x28645e84e4f8c52 0x25fc0344e518692 0x3392729c581156e 0x17247294e55930e) (w 0x2a4655b8a909caf 0x395628d8e5517a1 0x396629f8543109d 0x242272dc4510dcd)) (q (w 0x213272ec8bb0c8e 0x19ea72fc8430c8e 0x14a40d44e618aae 0x191c46b4529833e) (w 0x19144294e639156 0x25341ca4e659086 0x2f5c12e8884929b 0x1f1a733c5db0bde))) (q (q (w 0x2d0442d4e69871a 0x10945f64b41965a 0x39b632189209cd7 0x39be48086471165) (w 0x2222738c6431161 0x2422739c8830c86 0x191c4824e759cda 0x19147384e77916e)) (q (w 0x240c32189169ce3 0x39ee32189009cf3 0x190c4344e7d921e 0x191c4814e7f90de) (w 0x14644824e81916a 0x213432188529d07 0x275e4eb88849d0b 0x237646b864311b9)))) (q (q (q (w 0x2142738ce711ced 0x2c4c0ef8533176a 0x2d0448d8e1f160e 0x4e4314862b047a) (w 0x2d041a68dce9683 0x2c4a5a0c05d0a32 0x3c42fb8a0d941a 0x18a431589211d06)) (q (w 0x146c7218a0c976b 0x2ed4321890901e2 0x1624314862b1ce6 0x272620d89c8941b) (w 0x29025dacbb11109 0xaca561c5511586 0x2ef418d8e7780ba 0x43c73c4e8381e2))) (q (q (w 0x339628d8ce49d0f 0x373a744c3151359 0x3a0a745c2350682 0x1cf43e984691a76) (w 0x76c551896b0d36 0x24ec29a8e8d83c6 0x3a3e58387150e26 0x11a469d81db1d05)) (q (w 0x1a0447b8e8388e2 0x1c4c34d8e4d069a 0x2fcc49d87d30e7a 0x1c545518c2112d6) (w 0x18ac078851317a2 0x19144594e4d8c52 0x397a749c90f1d23 0x14c272fce5d145e)))))) (q (q (q (q (q (w 0x190c4854e9581ae 0x33da74cc9231d2f 0x18ac5e84e9b8836 0x24542a288589d3b) (w 0x243455f890e9d3f 0x17411e8dce9d43 0x3a8e4358e07121a 0x33944368b411205)) (q (w 0x147474e871512d6 0x18a42e589a31d46 0x3a8e32e864d0c9e 0x2454491851d1d2d) (w 0x14cc7458bb49d2f 0x21ac0788b1300ba 0x3a2a5dac6290c56 0x14745068e7f00ba))) (q (q (w 0x3a8c32e8513176a 0x33944864a0d8c9e 0x14747438e7e976b 0x3a7438a896b176a) (w 0x193c7518629141a 0x14746728e78941b 0x3a7438a896b176a 0x18a47518a0d19c2)) (q (w 0x2d044394a0d8c9e 0x172c4d18e4d179e 0x2be4327864d141a 0x283432685cb1346) (w 0x2d067368bce95f3 0x353c5e8805d1d1d 0x21ac7038d9701e2 0x393622f862b11ea)))) (q (q (q (w 0x24ec29a8c931d19 0x1a0458387150e26 0x2f44589805d069a 0x393428e8e7f01e2) (w 0x144c314862b19c2 0x193c5068af91682 0x18ac7248bb4941b 0x261c6724b418c52)) (q (w 0x147472a8e78976b 0x18ac57c8a0d1682 0x27d2506c64f0c52 0x43c48e47f78fee) (w 0x73c6bf4af990ea 0x19ec2db83d5079e 0x3a0422389f51927 0x27c46724e4991b6))) (q (q (w 0x2e5c14f4e4d957e 0x39561e883d5070e 0x39b6223867b0a0e 0x18a47248bb51d39) (w 0x268c57c8a0d0272 0x246a724c64d0b96 0x43c4864e87821e 0x39245738e8b90d6)) (q (w 0x392632685cb1346 0x1740a4810d1ca9 0x339473c8ce11cfe 0x2f4438a8aa312d6) (w 0x111c28986290c56 0x283446e8e7101e2 0x39563278e491d2e 0x22cc7368ce11681))))) (q (q (q (q (w 0x2b9c46c890f0c8a 0x28347248e971caa 0x11445f64a0d8c9e 0x392634086d29683) (w 0x26272ac10f110d 0x28344934cf599ea 0x3a3650689109cdb 0x19026ddc3871b75)) (q (w 0x101c3da4e8f870a 0x7c0c5885516aa 0x109411a82eb08ce 0x17dc1a68bed1116) (w 0x30845538bf30bb6 0x298c29986710cda 0x3c447688fb0c52 0x1c2438a896b1546))) (q (q (w 0x2f4449d873d0e26 0x21c428d862b141a 0x3a347368a0d11be 0x14cc3138bcc8317) (w 0x18a438a896b1bf2 0x3c41cc87131292 0x62c52b862b1232 0x2f365068871071e)) (q (w 0xd34586814108cd 0x24ec39e87130d36 0x2904212862b0732 0x3c45e68517120e) (w 0xe3c0c5891914ae 0x237c4388e8d1cda 0xa64252418b941a 0x1a041a68e82961b)))) (q (q (q (w 0x1c4c34d8a630a6a 0x308449d87d30e7a 0x1c544b580f11546 0x12d2531c62b17a2) (w 0x23ec5314bcd89aa 0x237c0c5892510e2 0x34fc3244a63941a 0x1d6c2b4842d09aa)) (q (w 0x6c429981d5135a 0x34ec633866508e2 0x1a041a68c5b1776 0x204447688fb0c4a) (w 0x1cf43898799141a 0x18ac5e8893b0fa6 0x144c28b89070aa2 0x237c0c5892514c6))) (q (q (w 0x3a347368a0d10e2 0x15a670a83948317 0x2c4a324c385146d 0x13942984a378a72) (w 0x14cc7274a638aa2 0x25ac1f0816914c6 0x241c38687150e4a 0x22e43da864712d2)) (q (w 0x2fb421284470882 0x283407886250c56 0x62e0c58e8d1cda 0x1902531c389194d) (w 0x101c1f64ca789ce 0x70c057820a9a7f 0x142a0d3c1a3034e 0x298c66b420b8ab6))))))) (q (q (q (q (q (q (w 0xe141eb4e158526 0x5f469f4e6d88a2 0x165269fc451070a 0xb145314e839296) (w 0x3a5e31e82930b82 0x3a764838643123d 0x2462751c4130885 0x18a41638ce519ae)) (q (w 0x38546534ea5941a 0x16042d28263156e 0x62a653c2930b92 0x2f4438a896b1d4a) (w 0x122c6534e158c56 0x146c6728aa71232 0xa4c50686291c2a 0x2f4438a896b0316))) (q (q (w 0xb1c2e24ca78c56 0x38564db8e8c8b8b 0x35f41dc84e51c55 0x241c70a85bb0aa2) (w 0x256c7468a0d0c8e 0x9d43158bd10e1a 0x38563148ce49afb 0x139429880d718a5)) (q (w 0x35f472785331ca6 0x385448c85c90b02 0x241c38a855112d6 0x18ac45c864717a2) (w 0x249c09c8e8d0316 0x3a7206bca0d194e 0x22e474689271586 0x283406b891f0c8a)))) (q (q (q (w 0xf3c1c48e5681af 0x2c74525418b8526 0x292e06b8830941b 0x35c32785231075) (w 0x189c5e04ac3922a 0x329e56189269783 0x194c6bec5cb094d 0x3856290812b162a)) (q (w 0x58c4f580350585 0x25fa715c06519b6 0x27ac0ae4e4f8b92 0xf541e98e971a6e) (w 0x198a4f5c0650526 0x2c9c5384e539982 0x18ac52d4a719ae6 0x8f452dc4910c4e))) (q (q (w 0x19342e3886b121a 0x840728c6c9caf 0x31b63158397072a 0x20d2746cab31495) (w 0x39f2752c82f0c86 0x296a72bce571d1a 0x35c4d18833168e 0x3a9252dce57155a)) (q (w 0x395c06b8a5b155a 0xea52dce5715ce 0x2cca03cc26300f2 0x39f25a3cd73164e) (w 0x345c7528aad1a2e 0x35c5c14e5781ae 0x296c72b8e151cae 0x316c69d875a9c2b))))) (q (q (q (q (w 0x6c45a281e49caf 0x11c462d8d3b00b6 0x1cf43e982b31776 0x35c389893b0d36) (w 0xd34312862b0e22 0x28362018a0c968b 0x34ec62d831b0d25 0x2d1439e87d31776)) (q (w 0x395a349c6251276 0x28c1594b458c4a 0x2b1463f82890d62 0x1c9437686250c56) (w 0x1d0c23886ff0f9a 0x28343da42898fb2 0x1d9c27882890a66 0xec43148b450fa6))) (q (q (w 0x17fc30e4a0d869a 0x19dc2ed8b4589aa 0x14fc2a6866d0ada 0x337a72bc7130f32) (w 0x25a444580f717de 0x1ed40f88e571536 0xd345f6845108ae 0x244406b88371026)) (q (w 0x7940518dce97df 0x34ec0d887610dca 0x1cf43e98bbb18b6 0x23ec1ca8e451276) (w 0x1c441a680d711da 0x796312862b0d02 0x19941448b410f69 0x3944a78a0d09de)))) (q (q (q (w 0x1a4c1cb8c6d01b6 0x8ec115888b0a2a 0x1c4442a81e5046a 0x1894315834d0d02) (w 0x204447688fb0762 0x16ac06b88371026 0x21c45f789251222 0x237c65389071d3a)) (q (w 0x139428541e59c2a 0x329c48885510a3e 0x385441b81e50256 0x28fc3e041e581ae) (w 0x1712144cc9f06b6 0x26431e84ef8c12 0x1a72349c293168e 0x10a421584c5003e))) (q (q (w 0x25241f082eb0b2a 0x1c3438987250e12 0x7e31386250c56 0x1c242ca849716a9) (w 0x189c394872b0f1a 0x10ac16889508dcb 0x1b941f083e50852 0x7c1cd80f901ca)) (q (w 0x6a40b484070f6a 0x18ac0c285430342 0x204447688fb0c4a 0xf547158dba803f) (w 0x2462372c81307a6 0x328c44585c90486 0x48c34980670512 0x89c1498813024e)))))) (q (q (q (q (q (w 0x327c6db89188e57 0x18f46dd8b271c9e 0x204c39583d307aa 0x17ac57d472b8526) (w 0x574445891901b6 0x19c10182891c9e 0x1a4c31e8dbb0712 0x204c3138b6f07a6)) (q (w 0x254674e8293120e 0xb1c66b80ad1231 0xe6c3898949141b 0x1cac315816701b6) (w 0x48c144888b0406 0x49c34980670526 0x35c41b8e9d12a2 0x7c42a4a3f9026))) (q (q (w 0x2bec4e180f700da 0x335c48c85eb0922 0xd2451f8151058e 0x19c10182891116) (w 0x49c09186930136 0x241c409862712a2 0x20dc74e872b0526 0x283200fc91101ae)) (q (w 0x17bc33187d30f1a 0x19c144888b0d02 0x254409381230d26 0x1cac488801f124a) (w 0x204c3128e9d0526 0x244200fc0d7106e 0x1b9637286938a3e 0x189c2c789f109ed)))) (q (q (q (w 0x18fc105472b8c52 0x82e0958b470132 0x19c0b282031221 0x3ec3e0420b8416) (w 0x7d40ae89518202 0x20dc349801e9387 0x204c147820b01ae 0x35c41b801f0256)) (q (w 0x79400f812b0dca 0x35c70a883711be 0x191c434401f994e 0x101433741e590be) (w 0x15446818a408417 0x2094323882e8dcb 0x10b419f8468941b 0x59c0948b7c947f))) (q (q (w 0x345c52d412982c2 0x2094322883494b7 0x39c45738e92906b 0x285252dc01f14b6) (w 0x155c7254a1584ba 0x98c12987c096df 0x2fbe2ab867696fb 0x18240f8853f1bbd)) (q (w 0x316e2a888130cee 0x191c48389b71221 0x296c653801f1172 0x15043888854936f) (w 0x26dc30481f11bbe 0x204c312862b0d02 0x244462d892511be 0x191448f8647120e))))) (q (q (q (q (w 0x35c41b801f1172 0x245200fca5b194e 0x20ec32781f18a46 0x19346498678936f) (w 0x35c5618a0d088e 0x4a506c0d71706 0x26413680b11bd2 0x49c1c3806f08fe)) (q (w 0x48c0a8815702aa 0x16dc1ea83cf0092 0x55e4c6844713ea 0x13c407b85331cbd) (w 0x2f043c8896b09ea 0x3a040f28491047a 0x193c68b851302ae 0xe3c314865d0c9a))) (q (q (w 0x55e5068ac31346 0x149c29681a10845 0x11fc04c8ad90162 0x5440aa81270fee) (w 0x16dc6d983d50092 0x111c4c689f50cf6 0x193432785231cde 0x2b0c506838f02ae)) (q (w 0x3a620abca0d1566 0x292a136c83b1566 0x20d475284471482 0x18a606b815704da) (w 0x55c32785211cf9 0x2f5241ac01f0c52 0x2b9c7384a0d840a 0x9b43148835141a)))) (q (q (q (w 0x55e00f80d702ae 0x9b66dd8e130f81 0xb22314cafd0cc5 0x244241ac293169e) (w 0x33aa506c39b1cae 0xd8c05b815d006e 0xf546dd82930b6e 0x28321b1c58107a2)) (q (w 0x278c438823501ee 0xcdc42a8363024e 0x1bc23f84131116 0x18ac22389f50fee) (w 0x263406b88371026 0xd8e0ab801f194e 0x191c4838c5b1221 0x20dc6538a0d9172))) (q (q (w 0xd8e1b1815701ae 0xe6a525c9490159 0x90c07b8a5b980a 0x1bc209888b10aa) (w 0xd8c48c862b0fee 0x20dc653898d12f6 0x55c00f881301ae 0x35c41b8ca7141a)) (q (w 0x3984483436382ae 0x2b0e1498b4e941b 0x282a57ec1571221 0x2fb457e4a0b824e) (w 0x191c45c844715fb 0x55c00f8927120e 0x2f065f689109707 0x249a5eaca3d1221)))))))) (q (q (q (q (q (q (q (w 0x244257ec15715fa 0x7c57e81651bce 0x35c41b89271706 0x176c4b74c5b82ae) (w 0x9a401b85b50b52 0x674085842314e6 0x14cc0b3867701b6 0x24442a88a3d1bce)) (q (w 0x18ac2408c5b024a 0x35c41b838f0c4a 0x249c57e84411706 0x55c1b18925003e) (w 0x37b42998bd4833b 0x59c11a85ef01b6 0x278c05b888b10e2 0x35c41b819d15b2))) (q (q (w 0x204c514844b1706 0x249c57e84410f6a 0x55c1b18925003e 0x55c06b88370d26) (w 0x3984493419d9706 0x42c69b88708b53 0x150452b85bb0b6a 0x19dc06d8ded14e6)) (q (w 0x28f46f3853302ce 0x1ed448885511bca 0xe3c2f38afd0882 0x249406b8837003e) (w 0x24645c1892706c6 0x2e0c3498157033a 0x26ec0ab80d7106e 0x35c0ab8837003e)))) (q (q (q (w 0x156c54080988217 0xe1c33d8b97053e 0x111c09583d107aa 0x247c32289271172) (w 0x204c41b810b1d3a 0x7e06b801f02ae 0x35e42c89c9111d 0x27ac66b8a6307a5)) (q (w 0x1354258410b8526 0x67618f8a7a82af 0xd8e2238d810fed 0x17a2adc2431109) (w 0x3622ddc4b3014e 0x7c45340d982f2 0x1a4e0088b0c8c57 0x1f020dac1b51965))) (q (q (w 0x2eb23fbc25104be 0x4143e0491f8682 0xac035496f81fa 0x23c0e2815d00d7) (w 0x2726116894e9377 0x2002079c0f30729 0x1160208045164a 0x1a524f5cde101e5)) (q (w 0x1aca51ec1d903c2 0xd04238417182e2 0x295e13287c68d67 0xf5c1f58329053d) (w 0xf5c10f83ea94e7 0x2c36250885295fb 0x2d0a539cafd14e5 0xca46ea4afd8146))))) (q (q (q (q (w 0x24d44a08aec8653 0x2e0e6798a6895db 0xf525d6cbdb1955 0x572511cd811446) (w 0x5725eac06703ea 0x1940808bd503d2 0x2f6e08283aa83d3 0xa1262dc0fb0f8d)) (q (w 0x316a376c6870dda 0x97c3e34c5b8202 0xa3c1614c6d84a2 0x329e55c888e9927) (w 0xb0c1a9835b0131 0x298c55e424f849e 0x2bb439d4a638c7e 0x29ce1c28a72957b))) (q (q (w 0x27a2659c34b0d29 0x2d60b18161016a 0x2fa24f4c401074d 0xdcc4604be98aea) (w 0x18b44a648c193d6 0xdbc5c1494d8c62 0x3604720845c93d7 0x1240258093012a)) (q (w 0x172455b8a088127 0x139c06c40958526 0x9ac12b878681b3 0x2826248888688bb) (w 0x164a55bc07f0a51 0x17dc1054b838932 0x2c10c8b9e8417 0xa762c0829d0b82)))) (q (q (q (w 0x19ba675c37f0c81 0x89c2c94d038b3e 0x373e13587c69b6f 0x2182055c0ab1685) (w 0x19c42ed85331612 0x49406c4b098cde 0x37561bf8e2e81b3 0xa7206cc38d01b1)) (q (w 0x3dc4a3429d8b8e 0xdfc4978e2e871b 0x36607d80d8925f 0x1f026efc2650759) (w 0x2e0a6f2c25704d6 0x38742354b83847e 0x287e12a8a1e9bcf 0xa726f4c4e11625))) (q (q (w 0x106c43b4e15858e 0x4143f34e1d8832 0x38be3b184f08fcf 0xeba720c5db1575) (w 0xd4c6f54a5794ae 0x19446be850c9c8b 0x320a273c4e7024a 0x3e4666450d81ca)) (q (w 0x33360728de89907 0x3e424c8a211905 0xa1e10782869443 0x1c42641c1051a99) (w 0x230c0794d4d86da 0x29e2079c6b10d2a 0x273c3e348c38b9a 0x320e4ef8c8314f3)))))) (q (q (q (q (q (w 0x35f61c180fd0755 0x230a6f4c1d901e5 0x18f41d548c38016 0x393e29c884e9c97) (w 0x1c5c23888c11965 0x1dac2864cb38e86 0x9ac1d7476b81ca 0x25dc2f98dc49caf)) (q (w 0x343e0818d0e9b8b 0x121c2418aa71055 0x397e5ba8394890f 0x2a0a666c3731999) (w 0x14f26facbd11bea 0x13840b7453d97e6 0x8d450784669cdf 0x309c1cb4a0f8682))) (q (q (w 0x1440a64c27926a 0xd1e261834680a3 0x1a7268cc37d1a31 0x2d7c6274e7d802e) (w 0x3a064a08af4989f 0x3fc746c1070f0d 0x3a4e41e885b1476 0x212407f81070e6d)) (q (w 0xd410d80128e6f 0x326a049c7df0126 0x33c0494ea594a6 0x307c57a4093982a) (w 0x277c62e83a8983f 0x2f840a44ea786fa 0x31bc6274ea9964a 0x313e37a86f712b6)))) (q (q (q (w 0x2ece4ef8d571765 0x2f22755c1070f89 0x3bc0284ead9476 0xff413383a680a3) (w 0xd412a80129d5f 0x10541d383a9172a 0xd412a87c49d63 0x10541d383a9172a)) (q (w 0x37661ff8dd88f8b 0x3ab64458ead10a9 0x2152759ca3b1935 0xdfc4f44eb59792) (w 0x3aae755885693d3 0xd406682190f8d 0x1f7c4ca8c15079e 0x5e40d386d69d6f))) (q (q (w 0x1b5e0f186b0834f 0x1f0275cc4911219 0x222c1328255133a 0xdf44ce4ebb86fa) (w 0xfac10f80129d7b 0xdf41d78105079e 0x1e1a6c0cebd1b02 0x3af642d826504aa)) (q (w 0x964128825f0f05 0x98422e47839d7a 0x20f412f87b088bb 0x3afe3fb88709d7b) (w 0x12845928ce30b65 0x179c55f4ce38a2a 0x375406889969d83 0x4224cbcceb13d2))))) (q (q (q (q (w 0x38fa4f4c035019a 0x1d62675c4df0a2a 0x38e442a4ec38a6a 0x25bc1d44e399116) (w 0x3b1e20b8a131d8b 0x12442f38c0915dd 0x16146e3801295df 0x99412a87c09813)) (q (w 0x26a64d485029d93 0x15d41c98af10f6d 0xd246894af18f2a 0x34d66e48d349a27) (w 0x308a5c9cb9309ed 0x32543b3878d01b6 0x2bbc33182270fa6 0x37264368b3d0922))) (q (q (w 0x308a765c60f1235 0x198c3e987670f1a 0x1a2766c5e70922 0x36c7664d379a6e) (w 0x258c4c04ecf8756 0x1f3c69d8c269da3 0x78c02c8b0a984f 0x1b4636881469da7)) (q (w 0x3c440b8493184d 0x3b5628d8d4f0a6a 0xe9c1d783811d19 0x216c20a8b950f06) (w 0x325c64d8b0e9d1b 0x1f450d4ed79086 0x5e42a08da30346 0x8c5ba4a1b801a)))) (q (q (q (w 0x5e42a081a29b47 0x99412a8d509db3 0x214420a87df182a 0x2b065608cd89aa3) (w 0x2c3c1328a1b0f41 0x21444438a3b1b36 0x3a4c5874a1b86fe 0x2e742df4b0f90b6)) (q (w 0x1be45f345bf97ae 0x3fc7554b9d8d9a 0x29dc37b4be790ae 0x29de28d849119b2) (w 0x2a0a61fcc41187d 0x311a6cdcbbb138e 0x1b444c04c4783b6 0x2f72368c1df01d6))) (q (q (w 0x319c62086b1174a 0x2f763a186a10dfe 0x1e0c2a084e91bad 0xac23c1c83d161e) (w 0xac662186b1189e 0xcec15889c9188d 0x76c0f18c4309ba 0xcee2a28a388563)) (q (w 0x2bba4e4cd0b1c29 0x2c3e28d8ecf044e 0x2ad2142c6ef0509 0x342e06d8c4f8a2a) (w 0x11ac1a8833f1bd1 0x375e3a1871708d2 0x2dd406f8c471199 0x37a61b68bd0919b))))))) (q (q (q (q (q (q (w 0x2e0236bc1db0dad 0x308c2c780e101de 0x2bc2749c51b0922 0x2bc6250876f1636) (w 0x2c6e26f8ab50ec6 0x36c3c48db71929 0x12442ba8b1b15e2 0x262c55a4af189be)) (q (w 0x262e28d81df01d6 0x14544a389871569 0x34dc725897e956b 0x1a62e6826100d2) (w 0x14124bfc5f71541 0x1f02550cadf194a 0xaa258dc1a900fe 0xfc57e4ca58a66))) (q (q (w 0x34de1bf86e695fb 0x18bc60f4db787fe 0xdc61b888cc983f 0x2a0c1b8802314b9) (w 0x1d0c38b876717a2 0x204447687d90fa6 0x3ac0a3437191f6 0x2d7c1de48cd83be)) (q (w 0x7860f0847094bb 0x4be024812f0131 0xaca5afc16907d9 0xdcc1cb4e4b869a) (w 0x14cc27b4eab81ca 0x222c76388a29d9f 0x3b7631984f69db7 0x285276fc0670585)))) (q (q (q (w 0x10344ef4a158b02 0x1f4600f87d09dc3 0x384a616c40b1859 0xff450f4e13870e) (w 0x2b6e3218ada943f 0x33aa227c385089d 0x14842734ceb8c86 0x340600f8d0089cf)) (q (w 0x1862771c6811775 0x7c5bc46198c86 0x926323824896f3 0x1a4a03cc06300f1) (w 0x3c1274693870e 0x7a600381e8849f 0x1daa75bc37d1d6d 0x100c76c437386e6))) (q (q (w 0x176632d85d88ed7 0x38aa085c5c90215 0x7344dd4e2b800e 0x2e062448b809377) (w 0x338a04ec09d1cf9 0x13340554ce38c86 0x27ae00f89ea8157 0x374a152c01f0549)) (q (w 0xdfc7574dd38c8e 0x17662f085d89cfb 0x230a2f0c6431405 0xfc04e48c384c6) (w 0x27619c8346807f 0x2e4a1a3c5c91429 0x2c6a501c4970bd2 0x2ac3114a1592a2))))) (q (q (q (q (w 0x1e2c2c68c229637 0x1b2c116823f1282 0x146c2488caf14ee 0x8e4560422d81d6) (w 0x163616b8224847f 0xeba53bcb510dad 0x277c5ca8bc91d7e 0x376c4664ac190e2)) (q (w 0x88e11185869727 0x36026edc29307ad 0x360644583fd1d76 0x3b22757c5f10b1d) (w 0x1bcc3d44ebb8ed6 0x41413583aa8de7 0xad425686228f53 0x1e2c37c87990b2e))) (q (q (w 0x8e439d873d0e7e 0x374454b44ad8bd6 0x271c4604dd18aea 0x24ac4e386889db3) (w 0xe601c8012938f 0x2b7a772c34b03c1 0x1dbc71f49b19362 0xd4426c8d329dcf)) (q (w 0x77c0748de69a67 0x256c3b789b09bcf 0x392e02e8e4a9363 0xacc11382750b7d) (w 0x16042e3805d19b2 0x4644d845bf869a 0x33662bd85ac9363 0x1a8437f86af0291)))) (q (q (q (w 0x14407086908d5f 0xf5a348c51b1562 0x90c5084ee99992 0x31dc4294a118692) (w 0x337a775c84d1086 0x2ed43ed4eed8802 0x1645d24bb589be 0xffc1fe883e974b)) (q (w 0x20f420a885a9ddf 0xcbc5f189949de3 0x3bce1be8be5012e 0x1292227c44f0265) (w 0x1f02252c37d172a 0x34644454ef58516 0x3bde1a6834910e2 0x271a77cc6350b29))) (q (q (w 0xa0457949c78486 0x3bee1dd83bd0506 0x231646283ff1099 0x3bf600680070f85) (w 0xe5277fc0f70739 0x8be4a78b75045e 0x8bc07c82410739 0xdbc6798968845f)) (q (w 0x16862d085a28483 0x2e042c985c30b1d 0x2dd6373883c8b87 0x38f2679cda31505) (w 0xdfc5ba4da38a6a 0x34ac1554b759dde 0x354445a42ab876e 0x29044724d2b959a)))))) (q (q (q (q (q (w 0x26b46358c691aa3 0x2014520880098d7 0xd342384e3d9032 0x3c0e7778dfa9e03) (w 0x368c69e4f0581b6 0x308454e8c669e0f 0x32746ab883e9843 0x3c267778baf13be)) (q (w 0x1b3469d8da31779 0x1cec39e89410f9e 0x3c2e610834d08e2 0x2dd2786cbf31359) (w 0x3c142128f091e16 0x1be415581429e17 0x15c1a5873d0d9a 0x368c63542ab98ce))) (q (q (w 0x11c439d87cf1a76 0x3bbc1bf82ab069a 0x38f47848b751e0a 0xaae2128f0b0a2e) (w 0x1b3437c8c730285 0x319c02b834b0e7a 0xd2e2128f0916ea 0x26b429a85f10cd1)) (q (w 0x286c4864c6b98e2 0x28ec39b4a1b9dde 0x368c44089ad18ea 0x11c439d87cf1a76) (w 0x3c14155834b069a 0x145c71e8f0916ea 0x210a155c4251e16 0x265406188791d66)))) (q (q (q (w 0x1b340a1810d0242 0x319c02b86c50e7a 0x10e47818a7b0e5e 0x3c2c28b8e3d0556) (w 0x3c245ba8f0507b2 0x28ec42140c3884a 0x3c02090c7df1dae 0x50e0a386cd0e7a)) (q (w 0x99c50d85e71511 0x4867778121044e 0x484155cb9b111d 0x11c439d878b0f9e) (w 0x6ec0a18517069a 0x3c245ba80c3085e 0x2ac2061c4251e0a 0x3c245ba8f0301b6))) (q (q (w 0xc44238873d0d9a 0x2f0a061c4250186 0x1da090c6d10c5e 0x64c05280170996) (w 0x1db435086df029a 0x3ac4c0866915ea 0x50e09080410a72 0x29400b84c500ed)) (q (w 0x1d9c0a6819309f2 0x1f643e986a10dbe 0x10429c80eb0286 0x2bd44c040178242) (w 0x11c439d89410f9e 0x146c29c80eb002e 0x293415540178186 0x14e436e818f02d2))))) (q (q (q (q (w 0x14e40758941191e 0x5c18884708083 0x109406180410e76 0x21aa020c349002f) (w 0x14bc32040779766 0x30e2fa8668814b 0x22f2090ceb71165 0x290445840938126)) (q (w 0x64e52089068287 0x10e2155c9951159 0x1eaa041c0850106 0x1b9a042c5350bea) (w 0x2904427434b87fe 0xf641ff88c510b2 0x1a7405086228873 0x1cfc3cc842d085e))) (q (q (w 0xba4173801d1c7a 0x109421c83eb059a 0x11c439d870506fe 0x23b457388e48143) (w 0x1cd404180748997 0x132c3b080838d5a 0x741ec80a10242 0xfac16682e905ce)) (q (w 0x1c141bf84250872 0x23c2050c4710e76 0x1d62265c8e71aa2 0x1524592877d090a) (w 0x145c21787c90232 0x1d8400e80828beb 0xb3415582e905ce 0x10941f683eb0392)))) (q (q (q (w 0x2982041c37f07b2 0x2654086867b0a8e 0x20c1ff88591086 0x28427d85170bea) (w 0x130c04285ef1c02 0x1cec3b787050f9e 0x4e402084710e72 0x1eaa042c017084a)) (q (w 0x14e400b80410bde 0xc7c30d4017810a 0x21666483ce8083 0xb9a050c52d0cf5) (w 0x1c2c4a782e9003a 0x1ab63e687d906d2 0x1ab42618ec30cd1 0x14d425f8ae28d5b))) (q (q (w 0x1f6438582e90d3a 0x1d62001c0030bde 0x1ab400184c31b46 0xfb41f58169059a) (w 0x17bc1bf84390996 0x38f462386d71c7a 0xe0ef81e303b6 0x1dbc3e480451b81)) (q (w 0x10b40f181db0f9a 0x1ab6323851709f6 0x2a2c17480ef0d39 0x1c2c4a082cd177a) (w 0x1dc41f586a10e46 0x17d431883ff0eee 0x130c6d1866318ea 0x145c32385ef0d5a))))))))) (q (q (q (q (q (q (q (q (w 0xdfc212842d0006 0x77c23081e303b6 0x15fc35b4003802e 0x3a4c3ab824d0cae) (w 0x1d435586a70dd2 0xb9c30f801d097e 0x1d9c3c6879905d2 0x1f643e987d50e16)) (q (w 0xc5c18f85ef0f9a 0xb9c00e8074849b 0x1eb4020401d85d2 0x1d5c353801d0e0a) (w 0x9342618da3097f 0x38f42658a7b062e 0x10942f783d9071e 0x35946ab8012849b))) (q (q (w 0x1fc43f283ff16ae 0x33022bfc03d0fc2 0x12fa2fac31f0bde 0x2d5c22744bf862e) (w 0x212445682ab07fe 0x17d42618da3097e 0x93427d857f14f6 0x109409c80030bde)) (q (w 0x78c0ed81df07b2 0x1f82126c01708c2 0x2140a1434b8696 0xfb41f581210126) (w 0xb8c1bf84250872 0x50e1bf834a810b 0x253c07081131369 0x1d628b80750d56)))) (q (q (q (w 0xd2e29a84c509e1 0xb9c11b822900ea 0x1a84385876705d2 0x145c26f87d90fa6) (w 0x1be41e0850080eb 0x1c0c38385490ede 0x14d43ac80830efa 0x1d42618e010cd2)) (q (w 0xc5c18d851709be 0xaac1ec814314f6 0x13ec1bf83ed0392 0x2142f784250272) (w 0x72466483f280eb 0xffc4218995079e 0xc04284fb00ea 0x117c09c82e3049a))) (q (q (w 0x76c0ef837f084a 0xe00b846103c6 0x31745ab8ddf0025 0x290403ac84f100e) (w 0x2132041ca5306fe 0x3bbc5cd80830dce 0x1b9c42c408386fe 0x20e777837f0106)) (q (w 0x24c52081c91329 0xfac1f683b10242 0x20fa042c37f1dde 0x24e777837f0dce) (w 0x24c5298e6b00e9 0x5c0ef80031dde 0x2b3203ac37f084a 0x2d5c50d879f020e))))) (q (q (q (q (w 0x223c42c8c6b14a6 0x1ab403a881911e2 0x78c0ed837f085a 0x77c00180831dde) (w 0x3a9203ac425002e 0x1d47818879019e 0xc77783ed010a 0xdfc212845f0272)) (q (w 0x30a001c01703be 0x20044d640178a6a 0xf34009407591ca 0x377a041c1071936) (w 0x14ac3204085820e 0xe34080028127 0x14e46a9862517f9 0x145c6db884b01d6))) (q (q (w 0x133c52088f309be 0x1a0447a88ff09a2 0xeba001c4250006 0x21c475f8ae11d6a) (w 0xb445a88f0c8187 0xd2c00e40cf85a6 0x1b5c35480cf05d2 0x1d9c3ec870b03c6)) (q (w 0x50e32c86630fa6 0x17bc1a486631342 0x290448384df0a2e 0x204447686591116) (w 0xeba114c18511f6 0x21c4061825901fe 0x26b2061c415030a 0x177c56680db1842)))) (q (q (q (w 0x23b432e8e0b0bda 0x2f7211bc8fb1022 0x145c02e86af01de 0x8dc1a686630fb2) (w 0x290448385170186 0x196409c8229082a 0x23ec40888ed0f6a 0x30e48888b906fa)) (q (w 0x1f4c3b38c8f1419 0x21540758c810a72 0x22ca061c7b50186 0x1094114c42717da) (w 0x19ec283864e846f 0x97c64a424d932a 0x359400980830557 0x20e0c2837d079a))) (q (q (w 0x19345cb85b70c15 0xd2e1be83cf0cf2 0x10a421282370186 0xc3da84270856) (w 0x17cc2f040c38d02 0x248c6b88261123a 0xf3c13a8ad10106 0x50a041c8bd06fa)) (q (w 0x3b4c58586b91912 0x23c447f881900ba 0xd0428b84df15d2 0x3ac4447808310ea) (w 0x137c28b8ae910b2 0x206c3da8ae71216 0xdf44938995021a 0x30c7088915117a)))))) (q (q (q (q (q (w 0x1ed4214842b084e 0xe001842508be 0x20e4d68d3d18c9 0xf42061cd3b1b46) (w 0x348c4794143821a 0x17bc6ce4237899e 0x20f42508e8d0a06 0x268c5748e7f10de)) (q (w 0xf064348dc909be 0x2fa411c8dcb0f25 0xfce28e89e0879b 0x1dbc3e48de91135) (w 0x10e63ec87170f9a 0x113e44d8e4710d1 0x37a428b81190e1d 0x23cc03a446181e2))) (q (q (w 0x37a40f18a1880eb 0x226c47980750336 0x13163408e3d0996 0x66c295c6d708e1) (w 0x22643f688970eb2 0x1ddc3a187171bd2 0x368c33184c50f92 0x19ec2a384391a76)) (q (w 0x20a0cdc6811482 0x1a0469d8d4f0a6a 0x10b4217819a898b 0x1cea0cdc003084a) (w 0xd4400c8471184e 0x353c29a80f103c6 0x6ec67440198d02 0x18d45e841bb8362)))) (q (q (q (w 0x1f343ec86b70e2e 0x32622bfcd3b0bbe 0x1c5c3b38bd119e6 0x1a7607887d90fa6) (w 0xd46758bd7116d 0x2d5c0d487710f7e 0x100c529807d1daa 0x22d42ed85ef10f2)) (q (w 0x1d6c34e86d30cc6 0xc5c04c89330afe 0x640dd8a7b0616 0x353c42185330a6a) (w 0x17fc26f85171aaa 0x19e445885470aaa 0x7c0788a410cf6 0x22bc45687f10fe6))) (q (q (w 0x10940cd88911172 0x66e34087b50006 0x34f43a187590a55 0x298421c87771b46) (w 0x19ec28b81190a8e 0x1fb444b8a411136 0x2ef2295c6811132 0x121c07886570032)) (q (w 0x290411b457f8272 0x15fe312857f09a2 0x30c432b86810105 0x368c2bf85170996) (w 0x25ac39e87d318ae 0x24ec4ad876f1546 0x14ac6f4870d0e2a 0xc212842d085e))))) (q (q (q (q (w 0x195c31286310d02 0x15fc69e80408107 0x323c6d181bb0cbe 0x25ac3cc87d30a2e) (w 0x22c42a3876f1546 0x1c3438a87131276 0x3c45e88a410cf6 0x224445788ad0fe2)) (q (w 0x1a0400184250106 0x66c31786250c62 0x20e001889d0083 0x368c69e8c6518d1) (w 0x24ec39e87d31a76 0x37a447a88e7100a 0x10bc21686810106 0x109411480411166))) (q (q (w 0x313c4988cea8083 0x66e0d88e208107 0x30e39e87d30185 0x288a114c7db1276) (w 0x132e0488d6d1afe 0x146c726862f1d99 0x338448185e70a57 0x8a453d457f81e2)) (q (w 0x6ee0df81ba8453 0x17bc2fa8d3b097d 0x8a600c8228897f 0x13ec0228be117f5) (w 0x134411b45f58a2e 0x204447d80c2846f 0x200447980c28cbf 0xc735889c8d53)))) (q (q (q (w 0x389c4e68a828d57 0x66c53d46ad846a 0x14e45b7884e8d5f 0x1ed44808d4f0a66) (w 0x1ade3408e6b0d56 0x1ab40ed81e31a35 0x1a042f780f1123e 0x1f3c6d18c268d8b)) (q (w 0x1ada368c73b0476 0x1a0406146b78a36 0x1f6c381c93b0187 0x1adc387c4290856) (w 0x1aac47a88e7100a 0x100c16e46b79cd6 0x19240e48b7707da 0x1cbe1c281391aca))) (q (q (w 0x21ac3628ddd1109 0xc2c29c884f0e5e 0xe1434082291a9e 0x13ec1d88425118e) (w 0x6ec40288e711ea 0x1adc26f851701e2 0x39ac02086ab003e 0x1cf43e984c48083)) (q (w 0x10421487db1276 0x23d447388050376 0x145c355801f01e2 0x10673586b709be) (w 0x10b421787031bd1 0x23c447f8819117a 0x13160208003114e 0x1b2c2d7819b0339))))))) (q (q (q (q (q (q (w 0x1e7c00a8c270f2e 0x248c09682750aea 0x2b441e883cf123a 0x206421286551aca) (w 0x3c400f88f111fe 0x14d446883850762 0x3774447412d9a9e 0x4b443a86c5033b)) (q (w 0x646a7853910b2 0x13141d883851c22 0x147447888ff1032 0x109422f88d1124e) (w 0x10400188a7122a 0x4b6020890b0a36 0x51c2a481e316fd 0x1c543b78aa30f92))) (q (q (w 0x10b46f481190e1a 0x145c0dd88ff1032 0x229c00f80f109be 0x12fa262c0030082) (w 0x14e442c819d0622 0x646a782290a6a 0x131445e83851c22 0x4b426f85170376)) (q (w 0x7c47888ff1032 0x229c22f88d101e2 0x1c3c02084250006 0x206447f88a711e2) (w 0x3982001c0030082 0xab2020c901084a 0x2b9c489412d8472 0xeaa0cec909124a)))) (q (q (q (w 0x21cc570826117ce 0x150c518422986fa 0x88611080928623 0x187225fcb97053e) (w 0x280445944c58f5e 0x1ade59186708d57 0x132e68b84cb0c15 0xf5e33d84bf07ad)) (q (w 0x3ba225fc5250c9d 0x3b2c49046c58392 0x2f02381cd1719c2 0x39ac020470f884a) (w 0x1cbe2978b768083 0x243439acce110d5 0x12fa39bc243046a 0x1c3c21284fb17da))) (q (q (w 0x2db2020c1390082 0x10145bb81330022 0x192435b81c9039e 0x249a35bc67b0cf2) (w 0x2a8c357470f8082 0x2abc18b871500ae 0x8d403886ad1506 0x10447888ff1032)) (q (w 0x2b9c48a407181e2 0x1ab6020890b0e1e 0x1abe0ef80eb031d 0x3c43d7c36f1625) (w 0x14cc45388d110df 0x19bc3368419080e 0x137c00180411252 0x2472440c6ad0a2e))))) (q (q (q (q (w 0x1546708931976a 0xc09c8e5103aa 0x104468836f0d5a 0xba41688ba480ab) (w 0x2c1c00d8147007e 0x2fcc02a846508c6 0x1c4c551896b0e12 0x10a43ed836f0e2a)) (q (w 0x106c33588d1111e 0x3c40dd8cf7080e 0x23fc18888a70c56 0x137c001892911e2) (w 0x176c38786ad0a2e 0x6e02088591102 0x23343658941191d 0x109c45e8995021a))) (q (q (w 0x24a4212840111a2 0x1ab428b80410006 0x233201fc01b01d6 0x22f4365836b0286) (w 0x229c2308aed1626 0x19bc3368533007e 0xc0208929084a 0x77c356851709be)) (q (w 0x305201fc01b01d6 0x22f44ca87df13d2 0x245477688d1084e 0x10449484250272) (w 0x15600d81850006 0x24746708e4b10e9 0x2334367898b0d36 0x26541e7810d04ea)))) (q (q (q (w 0x234421388bd06fa 0x24a421280550802 0x1ab428b80030082 0x1aba02ac01b0e1e) (w 0xdbc36f88d116be 0x37e4589876d06d6 0x24a421286710a66 0x1ab428b84df0006)) (q (w 0x154453801b01d6 0x284448e41438082 0x77c48f887519c2 0x2474086898a8377) (w 0x1042128ce107a2 0x145c03842e98d5a 0x1c635681df08c2 0x118c03882e910e9))) (q (q (w 0x10141c2888f0376 0x1c3c001892911a2 0x22f4075803f0bb6 0x77c02a88a708c2) (w 0x50c02086ad0036 0x10742fb893080e3 0x229c0a1807107b2 0x24a422f803f00aa)) (q (w 0x61435680030082 0x5c04e40038036 0xfe69b88548037 0x222c7568ebb0759) (w 0x187a020c85506fe 0x1f3c3cc8669194a 0x17bc234873b0e7e 0x19dc2ff80410692)))))) (q (q (q (q (q (w 0x215440985511266 0x1a040018911120e 0x1efa02ac453124a 0x1c651d8085172a) (w 0xfa04ec1151d11 0x76c783403f80aa 0x1ed202ac46b08d2 0x3840a3403f807e)) (q (w 0x19942638cb1036a 0x1c943e786cd0cc6 0x11ac39c873b0e7a 0x2c0a0a1c6590006) (w 0x1fc7648c9101fe 0x33c44583050602 0xc3435886d51cde 0x1d9c1f083df059a))) (q (q (w 0x19643e687d30e4a 0x215440888ed11f6 0x23ec0018f07066e 0xee20ddc81111da) (w 0x14d44d681b5062a 0x1f3c1ef86650ba6 0x1ce439d895b0e4a 0xdd432c8469151e)) (q (w 0x1f041468e0c85d3 0x9645b28c971922 0x222c305834d10e2 0x1ac436a8e6f019e) (w 0xf841ef82cd061a 0x1f343e987250ece 0xcdc0dd85db0cc6 0xc0a181e305d2)))) (q (q (q (w 0x23ec1ba865907b2 0x154433b881111da 0x15042b5414390aa 0x72c0e681430a26) (w 0xccc22d89330356 0x215448385510cee 0x50e1ec845f1026 0x22e20d5c4e51aed)) (q (w 0xfc0c986810286 0x3c1a01fc9251222 0x1ce43e68469165e 0x6c02041438006) (w 0x11ac23481d503b6 0x1ddc3b887430f9e 0x204447688fb0006 0x76c1878dc08377))) (q (q (w 0x1d0c1dc846b08d2 0xc3e687d912b6 0x204447d8e3b0232 0x76c00d41cb8136) (w 0x1f3c39c846b08d2 0x18c456f871b12b6 0x290c49980410396 0x6ec3e486e708a6)) (q (w 0x23b447d88130006 0x1ed41bf88551022 0x78c4d6401b9222 0x2cbc18685d70a6a) (w 0xf7c332846b08d2 0x256c39387cf0e72 0xdd456f8dd30e36 0x204445c801b0cb2))))) (q (q (q (q (w 0x137c00188fb11da 0xdfc038401b807e 0x377201fc8791086 0x2d445ff404186fe) (w 0x175c10b85490efa 0x1a0400d40718372 0x2fc184401b924a 0x222c133856d00fa)) (q (w 0x176c2f78e0b0a66 0x1cec3e786630cca 0x1964499834d08d2 0x64c3da8457164e) (w 0x2b04409837d1cb6 0xc483855110aa 0x1b141f641b98036 0xdf45b984510082))) (q (q (w 0x32642c18c348083 0x99c69580db1792 0x176c2f78e0b1116 0x25043e786630da6) (w 0xc1a684690e76 0x1043da865910aa 0x4e448881b909f6 0x2154560837d0762)) (q (w 0x35ca00dc6810036 0x3a9c435404186fa 0x6e00d89248373 0x2a320ddc9670cc5) (w 0x72e34083490bde 0x1b54067816f07c5 0x2cbc0f183390dae 0x1d0c3b3846b08d2)))) (q (q (q (w 0x1f343ec87d30e4a 0x33e32c80030cc6 0x196420a81cb1115 0xc42a83ff0f6a) (w 0x33d200dc01b124a 0x114c33b804d0b6a 0x32ec2a883f308aa 0x3564434416f9482)) (q (w 0x85e573801a8397 0x22ca174c1cb00ee 0x220a180cc63152a 0xc0410b88b1152a) (w 0xba41ff84150f6a 0xc061ba8aa085d3 0x1efc3d082271b41 0x17345ca83a70f66))) (q (q (w 0x345c32689df1aae 0x1f3c5cc8ade861b 0x11a439c873b12b6 0x10a634083490bde) (w 0x217c214854d0f05 0x118e001837f061a 0x1e841b585751ba5 0xc345ca87b30f7e)) (q (w 0x19344ef8d570b9a 0x50a186c4df1a2e 0x219c1ba86810d46 0xc3442f87e510ca) (w 0xc23187b50cb2 0x114038414380ee 0x25043ba83df07c2 0x1c8426884890e4e)))))))) (q (q (q (q (q (q (w 0xef46658dd30e36 0x137c27d811906ea 0x38406740458a2e 0x22d434085ef1d9a) (w 0x22b43f888af10f2 0x345c6708e71008a 0x196428b84df09f6 0x79402240718006)) (q (w 0x1ed432c807110be 0x13ec0a183ff082a 0x1c600d800305d2 0x50e0e58ae70371) (w 0x33843408b0f1205 0x6e61be8ae710d2 0x17bc23489631ab9 0x318c0e5c6810692))) (q (q (w 0xffc3da86590372 0x4a0a1c0030286 0x2e5425281070432 0x10602087df182a) (w 0x22244438e7315e1 0x13ec68b8ce10396 0xffc3da8659082a 0xf0408980ce8373)) (q (w 0x219c77886810bde 0x137c0dc87e510ca 0xffc3da86590006 0x13ec28b81390082) (w 0x10600d80710286 0x1044268217109d 0x11632c804480e3 0x10a441f8baf0f6a)))) (q (q (q (w 0xc42180710c8e 0x213a038c041107a 0xf3a067c84d15ce 0x37413a814388a2) (w 0x2bc42f386590bc2 0x190c1be8ce110a2 0x33c28b8d1710a6 0x6c020883d00e2)) (q (w 0x2d5c22989328083 0x2143dc80ff0ed6 0x1c61bf88031476 0x11ba0dcc9c9094d) (w 0x2a5c3d3830b0c0e 0x12f40ea893309aa 0x23a45d5856706ea 0x1b4c6098533116a))) (q (q (w 0x1e6469d8da30cca 0x1cec39f895b0f9e 0xc1a684690e72 0x196402685510a3a) (w 0xa8c09c83f30372 0x2a5c66289528397 0x1ed434081ca83cb 0x6c020813902de)) (q (w 0xeec04e83bc8397 0x198c700801d0c62 0x220c52185ef0136 0x23141bf80710dce) (w 0x1a9c401880101ba 0x23944798d3b0eae 0x240c4e4890480e3 0x19641ba86d3152e))))) (q (q (q (q (w 0x1c143e78da300e2 0x11a439c873b12b6 0x72c4588681069a 0x104151801b0006) (w 0xde41bb893c80e3 0x34ec6d18c1d013b 0x256c3e786f9152e 0x9fc39c873b0e7a)) (q (w 0x2014703890f08d2 0x72e15188e711ea 0x1742df8eb90965 0x1d6c3a384a30a36) (w 0x1d3c3cc8d3b1b46 0x1cf439f87cf0df2 0x72c23485ab0e76 0xc47388f51c0e))) (q (q (w 0x1c434088b30546 0x2a3a038c0410036 0x1a041a687b50bce 0xfcc0dc816f10a2) (w 0x213442788430546 0x10400d813900e2 0x72e0778c4280e3 0x72a022c6470089)) (q (w 0x8dc242814906f2 0x26c43668adf0772 0x1ce439e895b0ede 0x34e40ed81e31dc6) (w 0x191c28b84fb0006 0x72e02e86810232 0x33ac28181bd0a91 0x13ec73888b70942)))) (q (q (q (w 0x1a343c0851709be 0x368c45788ad1a76 0x26c18c801c842f 0x1b9c30d8a430c0e) (w 0xdfc1ff803f0bde 0x272445a401d8fe6 0x16ac00e8cd50da6 0x1d5c3d386a7042e)) (q (w 0x1e6469d8da3097a 0x1cfc3b787050f9e 0xd3477187390e76 0x72c45688af0d02) (w 0x104151801b0006 0x14cc528401d80e2 0x31740098adf034e 0x28ec042895b0f9e))) (q (q (w 0xffc44287390e76 0x1a042148ee306fe 0x4e4022880701ba 0x74459800308be) (w 0x7603880410036 0x1d644a786d700a1 0xde41bb827b0eb6 0x2b7c1dc8d3b1b46)) (q (w 0x1cf44ad87cf0d9a 0x1a0477187390e76 0x1f8442588430232 0x1c428b801d1092) (w 0xa7a00ec0410006 0x14cc2b6403f9de6 0x151c09d84d5191e 0x12846758503096a)))))) (q (q (q (q (q (w 0x1460ea84df0c86 0x2faa038c0031dc5 0x144c038873d069a 0x114412640718c9e) (w 0x104038801c810b 0xc04490401d8036 0x2b9c68b88cf1212 0x89c66e40419bb2)) (q (w 0x38407783ad0562 0x246c2488cb901b6 0x31dc02e89211392 0x23bc47e88150006) (w 0x145c26f8873069a 0x242472e88bb0232 0x4e41bf83ff02de 0x1c600188bb0082))) (q (q (w 0x79449085b517dd 0xfcc24f81b91236 0x21cc45d81391976 0x52413d8a768277) (w 0xc02e84dd1882 0x1c8434d8aa3069a 0x4644ae8adf0e3e 0x4ec4848e5d0a2e)) (q (w 0xd3403888cf06ea 0x2054001804110e6 0x10645d88ef11fa 0x244a038c95708cd) (w 0x7442b801b0082 0x2afc4b284688083 0x128409dc5eb1aea 0x39d449085171236)))) (q (q (q (w 0x2b9c68b819d0452 0x21cc1a480030272 0xdf400d87c5111a 0x244c00e88570082) (w 0x144490416f803a 0x17ac11f41a78a2e 0x69c2e3891b0397 0x1d543b6877708ce)) (q (w 0x1745ce8bf50e7a 0xc0ce864d0a2e 0x22340b789130682 0x215c020837d0f8a) (w 0x3bea00dc01b003a 0x256c00ec05900a6 0x1061b6870d160e 0x5be4508249116d))) (q (q (w 0x67645182491171 0x37a451f893b0cbd 0x69e45188ed1172 0x7964518de91171) (w 0x24ec08a873d034d 0x228c45c81e51a02 0x226a0d3c6810006 0x1dbc6f488a10a0a)) (q (w 0x79639d89350e72 0x2bdc2a4831316fd 0x5345f9811300b2 0x25ac6758b2501da) (w 0x1c543b787951546 0x137c28d80f10e1a 0x1dfc2a440ed8942 0x1a0451f42178d1e))))) (q (q (q (q (w 0x303c35842298186 0x29741dc84a91e0e 0x256c4d887cf0f32 0x1cec39f805900a6) (w 0xc2358d390e72 0x191c08c86810a36 0x1e142a48438847f 0x28fc23486b91e0e)) (q (w 0x32fa126c6810006 0x1f3c3e48d3b1b46 0x93439c873b0ede 0x8fe340823f03c6) (w 0x2b7c69d8da30139 0x1cec029895b0f9e 0x76c2358d390e72 0x2b9c44d8119047e))) (q (q (w 0x1fb444b851b0d02 0x1aa204ec0031132 0x1cf44728681147e 0x37a412481151276) (w 0x276001809d1a02 0xcfc783869d0d29 0x1cec235846903b6 0x146c3408ed50032)) (q (w 0x22b43f888af1162 0xc573809d1122 0x24ec39e82288033 0x20146808de9022a) (w 0x22cc44e88e711ea 0x6c0d380190006 0x27634e8c468033 0x2fec01188fb184d)))) (w 0x1cf4366851b102e 0x37f429a89351506 0xd3c0f10e76 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4362592281),(2,1338767792904755849467804898082820),(11,1711438235534204973),(12,77078318979169615522005017),(13,9408974484208133308441),(14,51509978416037945553652842406124658697),(15,974901),(18,129659803073003585993244677),(28,887299847174111366),(31,4665484102491733065686049713488021),(32,3445625763565763449236532088759659430834020372),(34,4612077865683789471769),(40,56831393651227066783570320899671531528),(42,63144820487807104364376154831998623750),(47,9740061028098951421956),(52,9187509972539169620120),(53,92370050875529),(55,9334921796642040709254),(56,19647332181198188725927944),(58,64681442446477639754694672),(59,1008909682771992616),(60,69218235057809073017856133),(65,463926293265309716),(66,9408960992109137420469),(70,14942214005766452543494),(73,15168430258),(74,8523427186985137225864),(78,63306248062030731945229104575833907206),(80,17114316955),(82,15168061595),(83,1477229060987322385),(85,24482445096286304323436550),(86,195719848108068),(90,7969817696441138856084),(97,8518921542120011668588835448758278),(98,10256632915856673923093),(101,130869245464505973024653331),(103,136899667345436),(107,1144053408941309980),(108,968376734759198867),(110,16711630906),(111,419240837358325359305714266051415610802180),(115,2039897),(118,420608613716521382668823113825262034427910),(121,51177326554227825285614408649511403526),(133,69823915515782244624154758),(135,55528894308377),(143,10256632915856673923090),(144,1008910782753579062),(148,534855083154316699033710788742),(150,10920927381589718278182),(151,968374536876777616),(152,819742003801809042),(153,963857191877664914),(154,963870386017198226),(155,963870386419851410),(157,2393579379407613785876476618735661),(161,1148520721599053990),(169,53198971810228306418278551),(171,1477295582648778820),(172,631424682789077917966160699526),(183,69519950053388021681078297),(184,68627115124944209421714900572740681747),(192,842262201163104388),(197,8523427190834367635608),(201,1148554259522371670),(203,584364524439560528934246506645),(205,10330573032681254363156),(206,9150404814654004510745),(211,97025447185664027417550873),(213,1013431976378736794),(218,427414925790610218493246707676404628291607),(219,128108406833255),(220,9187509996730438828200),(221,38690238463185093508186144),(224,797232802361991302),(227,1004400035360940166),(228,117658147291287),(229,454899299512557593),(235,85837127659277656353087508),(240,11806492703663765823505),(242,11843845640895651569689),(243,193137990638882247014594248710),(244,6420228132309881241733),(248,139654688612505),(253,869290396399935622),(261,139103590375597),(267,119693986746419913118916628),(272,122607493243043),(273,126459139874987),(278,250087464424392275045904490502),(279,119997251088368066158018566),(283,1540348728224448591),(288,36876591371245432701624340),(292,391847256133115929),(295,6383334649110935617672),(310,9150625496539746943108),(313,869298094726373530),(316,391843407707971592),(322,14646958014196714102818),(323,10847144907794660253733),(324,74959784150756118626443400),(334,9187519006128649715880),(335,1035923583082487970),(336,1035927981531652258),(338,130870942632534542138122281),(340,1013431976714305617),(341,824258248953725061),(348,108208269226468290463522886),(354,1044931881915957381),(355,1753287),(370,9298280537558255640601),(381,1333091880732491801),(392,16980025501),(400,102266461061291),(404,126455314186407),(413,139103321940125),(417,421999318507089064353437917760836690321433),(419,1139537714687090857),(421,1148554806929318069),(432,105564995944616),(433,140200686092471),(436,1860016884418813971),(440,943385268058935122467534127129),(441,48383075459091),(454,169328482099229),(457,13208400238163696074790),(473,1013416031648350365),(486,37782732347126299540922406),(491,77077507358491062742352022),(493,9408708771837367287942),(499,94905178111042243969409047),(505,77078208492409444191617176),(532,37782141889194051502448665),(538,193137991266184144307630505990),(542,7121289991997915218074),(543,869299743993495686),(545,7121289989798489202822),(550,102816619552937),(551,8412679166899134316569),(558,1031423831544315944),(560,391843407708028953),(574,7121298993149721706653),(579,1531307442095808565),(586,32040260813409268827045894),(594,64684468149412624390660248),(595,1884359),(598,11843386211602394357801),(606,1824016128436437058),(607,136904231796888),(609,1711438235534450733),(610,1891572323883548720),(613,5172631015311953861705635575611544),(627,1121514516057890963),(631,9408879933364970578086),(642,1540287703248461849),(646,1531272256381427731),(660,846764701413179532),(661,316950432973880953747661856788),(669,1711438235534204957),(670,861709030612503328238969520148),(676,23488880670),(685,1008900881309409317),(692,38690238400130849628897316),(703,5050849880727918886528058713874457),(710,68310876637341842658328739),(712,2152277821944756363252797454091159560551342088),(720,129757943210210),(724,16644759742),(733,812168458122246272192233013252),(734,1044928033289469991),(735,7464659669911227359302736467533849),(737,484582861731567022869406422241806878031876),(738,1071983720075542694),(746,124826092412250233525387314),(748,15495746963707577983021),(752,486445391383552038),(754,1711436585126035539),(762,531472586463412231),(769,124830999246169441615732806),(771,1648378493627318318),(775,463926292795039764),(780,463926292795146260),(788,38690238463185095924400164),(796,15643388478538002350130),(804,140200283398294),(810,136904567357609),(816,38690238463181247029641298),(826,1860053724232704050),(833,2028404381750012634529708617285636),(834,7121289989798757662854),(835,14499438098204019703812),(836,169328482099236),(837,163418362162067680691423854596),(838,1806001729926955074),(839,84628312650750550461325332),(840,1012719579377968972917941411846),(841,1040449173949014168),(842,14610172612439680614406),(843,1607820805260312608),(844,11400650846886330859556),(845,3481897),(847,11400664367030457630740),(848,3547417),(853,1008908583326720063),(855,10478165000768817676313),(856,14462598659850004201478),(857,11806492703663564595232),(858,14794640053176776130566),(859,77078356016808693333418136),(860,15089787958356128956422),(861,15385134061506068627506),(862,14056968488198980911154),(863,15938536383717355175986),(864,2474746155116704740840080767598614),(865,1338772747384774692662241008984070),(870,3449113),(872,53337869788807603124116008587984273414),(873,1711438235534573669),(875,118477608307068424572575750),(877,1274576973897236546),(878,3416349),(879,3547421),(880,770025000933514111128000733204),(881,14609969941660221767696),(882,140203169423575),(883,855787295844221085),(884,3252517),(885,139104060186811),(886,1338772745269375909803418336673796),(887,3252519),(889,3006759),(892,3449129),(893,2531625),(895,3547433),(897,76171513875446857948405780),(900,3481901),(901,3547437),(904,4722929499896832999453),(907,3547445),(908,2547993),(910,3449143),(913,3547447),(914,3383611),(917,4390811533834141073428),(918,3547451),(919,1148533916007063722),(920,1711436585126092892),(922,136904567423016),(923,1121519456074702885),(928,76471679358095995268432018),(929,3547457),(930,1657456063102681136),(932,3763523139640452431888),(936,3481929),(937,3514697),(939,1751958534398509122),(940,1769972932907991106),(941,1783483731790102594),(942,855784546461098147),(943,3481959),(944,1837526927318548546),(946,98960542998536),(947,3449173),(951,3383639),(957,109412279795844),(963,756693807639068712),(965,3416421),(966,3449189),(967,1607853794636169308),(970,3383655),(972,3481969),(973,7121289989798757638278),(975,139648849559684),(976,1026909785281298532),(977,38690238409138051903684656),(978,8707908163811694452905),(980,1031423832416788613),(981,38690238400125902631862304),(983,3394597271413702696980),(984,729668911339962396),(986,1523770),(987,15237560108916392214578),(988,963859390498111574),(989,810737003167514676),(990,864780198695960640),(992,136350314676356),(993,729666712316706840),(995,123156175143044),(997,547226928240431270665586376838),(999,3416445),(1000,1396149973036736550),(1005,169328750534681),(1007,103366375415972),(1009,980563363789814059693632929821),(1011,846776247359053957),(1018,140203169390785),(1019,1116992224732946578),(1035,229252738228249),(1050,574474000815766656490729963654),(1072,13134568224770857803817),(1079,3394597271413702696985),(1108,982954919004746136508650536964),(1120,119997251088368065889673222),(1121,75264118804708954087825541),(1125,7969817686545936883848),(1126,10330573033780631773206),(1134,1035945574925262912),(1173,1441222253865320493),(1174,1612345298024587311),(1175,9334894773944026603654),(1177,1013405584475791494),(1178,3416373),(1179,1607814207385141268),(1180,1711438235534458939),(1181,3449141),(1182,262466865186185459019685085188),(1183,864796144299327633),(1184,3416405),(1185,77076068507949713904205980),(1186,1535763211222384672),(1187,169328482099220),(1188,3481957),(1189,2924853),(1190,554002134572900388),(1191,14647012050793696116740),(1192,1116981778567078037),(1194,25942680003081725013854013281011702741382419578886),(1196,1026915284316102803),(1197,3383607),(1198,26296534919090384597680153),(1199,2941285),(1200,15168061587),(1202,2924865),(1204,169328750534676),(1205,3514709),(1206,3121461),(1207,1116992224263086229),(1208,37783433354950488090910740),(1209,102767254987908162347794452),(1210,1441222253865050129),(1211,1387164214124494893),(1212,1387137825644060713),(1213,869290396399902854),(1214,8707732492637753811089),(1215,139103590686893),(1216,1711438235534573597),(1217,1044961022799282308),(1218,127558718095523),(1219,2793781),(1220,3121467),(1221,3726634151792984924182),(1222,140203236270255),(1223,16980082797),(1224,1031423831544316038),(1225,11806492703663296061465),(1226,104465887043734),(1227,9335070417629304078470),(1228,11585253403306211369010),(1229,1121526064956645539),(1230,855784546460967059),(1231,13135468948546837192740),(1233,16711999717),(1234,11843341154166113714198),(1235,9335016377732713341080),(1236,115154538146259425812856854),(1237,9298190461722250543268),(1238,262466865186185465617560240134),(1239,125908175700131),(1240,1022574139008421547254860931097),(1241,136904701681880),(1243,17047691288),(1244,1535783004847767588),(1245,7047412931614827815060),(1246,139102986444981),(1247,1026909235994984512),(1248,292184378116679264721718345798),(1249,74959378268336154930716808),(1250,8412530542063915925548),(1251,38689352762739087250989101),(1252,9187519006130461655208),(1253,7121258459103539544200),(1254,2531629),(1255,103366240968851),(1256,1711436586065690653),(1257,1711438235534458909),(1258,1531272257656619028),(1259,1139540463130779692),(1260,139103590424749),(1261,125906699329699),(1262,9408708775686597656730),(1263,103366241099939),(1265,869292046204256390),(1266,163281033789465),(1267,100616656674966),(1269,4501446951832549498916),(1270,1031430429688086701),(1271,869295345141883030),(1272,2924885),(1273,30528992813381748808515604),(1274,140203706032311),(1275,1387138925356941332),(1276,38690238463185095924400196),(1277,100617461989397),(1278,1711438235534327867),(1279,1711436582240083997),(1281,13135613059886018568212),(1282,140200484544671),(1283,1139510223473844388),(1284,125355868856364),(1285,1148518522240098457),(1287,19647332203718386087362580),(1289,139100369035427),(1290,5030582332148796657468059751227538),(1291,139102986444973),(1294,102816350781572),(1295,8707705475438841536675),(1296,3726638664740071948293),(1297,7010586999660775391376),(1298,106115422937238),(1299,1044931881915932808),(1300,1148524020670529670),(1301,9408708775684785438854),(1302,88521223381056),(1303,139102986444957),(1304,139102986346653),(1305,139103321890973),(1306,139103321948317),(1307,37782178859238444448849940),(1308,139102986395805),(1309,102815948365981),(1310,119686534126683053747314694),(1311,1441222253865263151),(1312,140202833797310),(1313,1148522920890466438),(1314,1387141124380196884),(1315,10805829785),(1316,31133308239327158769999913),(1317,233652999266340),(1319,11585104753182225391642),(1321,855787295844180131),(1322,316950432383413983513506349088),(1323,67706782689437599757664402),(1324,196266382737444),(1325,3726481021160390950932),(1327,783714856385847430),(1329,7969961814379738636420),(1330,58337570675921678262050950),(1331,1603340847884836900),(1332,169328750534692),(1333,1076457628526428294),(1334,140202632290487),(1335,316950432789363953623858864169),(1336,9408879909723054481552),(1337,69520245237368733740368022),(1338,255042247670868609510366560278),(1340,8264988121268499980420),(1341,193137688850243785514731831302),(1342,103366643851428),(1343,106115422920868),(1344,869299193029795985),(1345,169328347742233),(1346,1031424932129906845),(1347,1711438235534458979),(1348,114861087521699731826581540),(1351,38690238400111058822291504),(1352,8523427183136846692498),(1353,881488572200419183259267137589),(1354,562985691509088301),(1355,11437445230550093021225),(1356,968374537145335961),(1357,1387141124380270633),(1358,2629913),(1359,3712121714295909716684660910792724),(1361,3514649),(1362,11437512782895236112425),(1363,12544182331974244278297),(1364,8707903660214080315556),(1365,968378385771675801),(1366,16711950489),(1368,1261030437799796756),(1369,16711868569),(1370,454911394811650068),(1371,6936754982421794029701),(1372,1603338098971156525),(1373,195720318328868),(1374,1445706063826821140),(1375,195720318345317),(1377,69822587350213336656715910),(1378,11806492703664504168489),(1379,118209782268051),(1380,32644723813299024409706564),(1381,31132238197548901296578568),(1383,1031427680909017257),(1384,1040435979809603753),(1385,11843273600171703156777),(1386,855784545655709849),(1387,1603350193599430724),(1388,869292046472691846),(1389,1612345298226176038),(1390,9372067513856114532461),(1391,11437373172956055093273),(1393,4722929492202869096496),(1394,4722929499900524232752),(1395,16711950551),(1397,37783433354950490037305364),(1398,1878051628054388756),(1399,576529479968268324),(1401,1582191373794443236556237485244420),(1402,1531291499445813268),(1403,31133492661725849324666884),(1404,1144039660952395801),(1405,486444291670597652),(1406,23575750731575332442406921),(1407,4612172462718655553572),(1408,869294244891959444),(1410,11437512780696078565398),(1411,26598323611591230288461832),(1412,626454483118562971411246653481),(1414,1035913682041233436),(1416,27808540847417753757581332),(1417,3394597271413300019220),(1418,118761685827734),(1419,1391681011112968228),(1420,84628054247692739853574152),(1421,61147084221944954860115995012903403526),(1422,66497856833785376866992273),(1423,66497856896837421186056339),(1424,68311208692245968312369315),(1425,17114570942),(1426,12618104419557713690646),(1427,1148522920622030982),(1428,702645108310474773),(1429,1387138925357015081),(1430,1026913077574344741),(1432,6752228991040648011912),(1433,57430728741759516167766150),(1434,1531274456747139092),(1435,999917878961709203),(1436,1391638675888324644),(1437,9408708775136103604384),(1438,1026913082406707240),(1439,11437445230550093045801),(1440,140202833567927),(1441,193132549993065123368197554182),(1442,1657456068538499120),(1443,9408663734191557648528),(1444,106115691372688),(1445,8191327264457341984921),(1446,38690238463176298958831636),(1447,58337423101966889293914246),(1449,968378385771675807),(1450,3345258794723617902105299819091628498043928580),(1451,855787295844049043),(1452,855787295844155549),(1453,10920936398135492943908),(1454,8449410519962276364451),(1456,140203706007647),(1457,7121204412059384684677),(1459,119997251088368065889599494),(1460,1148524020133920928),(1461,11400664367030457794580),(1462,131403183644834),(1464,62870636635070970534658181),(1468,2398342472200383283220),(1469,76170739197792748142100620),(1470,1117018613012013202),(1471,12949965645805820968966),(1472,30529029751918534737313796),(1473,1603336999258103813),(1474,1139516820744978580),(1475,49849214274198931265674694322282496021),(1476,10920927381589718278152),(1477,797232803100295327),(1478,11400551744051941285924),(1479,195719848108073),(1480,103366241132707),(1481,2393542230325143549682491213422614),(1482,103366241001619),(1483,17114194087),(1486,1042400828112655258590902427656),(1487,1121523316177535108),(1488,38690238463185092702781476),(1489,13577380158381530390569),(1491,734172511370125458),(1492,1531274456746590213),(1493,9408960997608910413984),(1494,69520282108335583481053334),(1495,102816485318825),(1496,139103590645933),(1498,454911395080085529),(1499,17114316895),(1500,94912114086816707875545129),(1501,1441222253865320489),(1502,462830544142482101376589985987655431782416),(1503,2509049957139282599958),(1506,11806492703664705478697),(1507,10920711208807604494361),(1509,90673421170501635002310673),(1510,1477295582648778760),(1511,138553028739158),(1512,169328347856921),(1513,16040902833),(1514,6235706646178032681105),(1515,1121526065091354788),(1516,2150128559605231365866450237669382),(1517,815249400096039045),(1519,69519986951421555606069398),(1521,963857191877664917),(1522,7896030720147173081237),(1523,9297974253752610160668),(1524,13134644787066249257001),(1525,127246194837970612620959769),(1526,17114603710),(1527,17114710231),(1528,37480611536674782240587804),(1529,1531272257321148436),(1530,1072111389055504385188481409032),(1531,107606942186564821218172948),(1532,35667112104275344477175830),(1534,35666780080896968118288404),(1536,1391638675888308249),(1537,238717171281461273),(1538,169881324855332),(1539,38688024543115987095158816),(1540,571996911368631905544590999686),(1541,105564995911839),(1542,463918594066268185),(1544,1139514621720625180),(1546,103366375415956),(1547,1139514621720789020),(1548,1008905833407086636),(1549,2251535652839837332216208691347460),(1550,1333091880732508165),(1551,6896326311549690777703366558711828),(1553,107606942218116410043301908),(1554,1603340847750127651),(1555,69288605738226593967955128176624058372),(1556,2393542227302386202213211216969736),(1557,105564659392553),(1558,869294795788623926),(1559,262469585527588075253608267780),(1561,84628054184644544429195281),(1563,1148524020133937302),(1564,1148524020133961894),(1565,127246379305422348389908548),(1566,11437512782895235981337),(1567,732949363068065809792615391240),(1568,1333091880732483592),(1569,1582191373794258791636246970105860),(1570,1062975419295498403),(1571,119686534126683053747281926),(1572,1148524020469522592),(1573,140200484675759),(1574,9408695258839394877584),(1575,186923755429908),(1576,462801633068475551309783847059577274155012),(1577,15168364722),(1578,68912682878179236649353232),(1580,8449478081104518152220),(1581,1008895387510186133),(1582,1008905833206161436),(1583,777463219085680584994119172119),(1584,869298635421351964),(1585,1008910232526880796),(1588,8264618768366909505552),(1589,63140926257728309453024777087800705030),(1590,1008905833676054674),(1591,15385039469417393758213),(1595,463918594066292761),(1596,92369782382724),(1597,1603340848153272388),(1598,84628054148616846921859080),(1599,792376530542399082087926087711),(1600,1711438235534057501),(1601,1008909682772091033),(1602,8338788606713825362083),(1603,1715922041469288516),(1604,15053106174029034176557),(1605,15168086163),(1606,869298093786661009),(1607,1531274456679522324),(1608,136351590015108),(1609,6752301060730723270792),(1610,100617461989524),(1614,56826192017950459277180956),(1615,779215655408902277),(1616,1008912432087007260),(1617,1044928033423917201),(1619,13135225789351465885749),(1620,36890438121090866031442423431178674322),(1621,100617462005910),(1622,12544348967906618581012),(1623,1261043632543342617),(1624,3501383072076678909896677029285106715099103250),(1625,4828285573015055189520772096381924221338755078),(1626,37783433354955438108115012),(1627,26307452958),(1628,26599393603808450243100680),(1629,136904768757975),(1630,4722929483404561260569),(1631,3911137628477079437342),(1633,69822587350213885338714246),(1635,33249260383967548939845673),(1637,3468379733113528795161),(1638,50583440891923),(1639,9298280533160209621017),(1640,4612235493320216125472),(1641,9335083931726855446697),(1643,1040457421292904614),(1644,13208400242012389695558),(1645,972865490711134341),(1647,16980385980),(1648,16711983273),(1649,495452589698367510),(1650,1531279404146532377),(1651,127005875265686),(1652,2393557092557860895820887300947988),(1653,188023401332823),(1654,1613973),(1655,32644723813301223969931332),(1656,195719982784548),(1657,983017481026650213604162478086),(1659,16980082845),(1660,1607811458002092057),(1661,28682839465138519396635840648196246532548089479174),(1662,238717171549937689),(1663,869298093518225553),(1664,279253417023709206),(1665,1139538814198841509),(1666,17114644702),(1667,17114644705),(1668,1333090231465050137),(1669,186926976770135),(1670,869297543762387078),(1671,815246651317002393),(1672,2150170650171398972037977946062854),(1673,13577380159482451468333),(1674,17113669727),(1675,16711999657),(1676,1139511323186798761),(1678,485940335558613326882307766339218662539268),(1679,846776247694631065),(1680,292187098531859827510028582980),(1681,12618104422856315822150),(1682,13208400242012121128998),(1683,1603350193733672996),(1684,9408708772936878891142),(1686,869298094726373552),(1687,12101528031499435769864),(1688,292763115588976665),(1689,4722929499900054347793),(1690,4706088540011570805344040878407813),(1693,208915800236139),(1694,7707625157974313791026465851293702),(1695,1148557005751247005),(1696,869295345544437908),(1697,1026926279700283441),(1698,1035933478955040817),(1699,963875884916981809),(1700,16980082781),(1701,9408816876921464217778),(1702,4722929499896967241757),(1703,4722929483406507417625),(1709,1144013822497169554),(1710,940909692462844517304478179436),(1711,8560320671284265549957),(1712,1040432131183288470),(1713,7261949424761281316156492445171734),(1714,104465886945443),(1715,1044930232648343685),(1716,4722929499900188860452),(1717,37178269378793631952191510),(1718,1148518522240229545),(1719,77076917049169904617586839),(1721,12282380423),(1722,38992211600618577722015814),(1724,1148546013588078791),(1725,11363649242107862163476),(1726,99516809420947),(1728,74960411421128766241579052),(1729,140203169136814),(1730,463926292795072537),(1731,3800484171886946000916),(1732,2924887),(1733,68010305578557651431817352),(1734,7268809891495854506117),(1735,140203169398967),(1736,17114644695),(1737,37783433354948290946506777),(1738,9408708775685859287174),(1739,123158188269693),(1740,140203705983159),(1741,38688024583650032539172889),(1743,100617260679327),(1744,3800484190578979143705),(1745,208915800236109),(1746,999917328065290387),(1747,138554371449009),(1748,463926290647785517),(1749,8560158537849054044293),(1750,1135032457738616877),(1751,15975497387372452298788),(1752,140200014782623),(1753,106115422937254),(1754,1531279404549423124),(1756,1040457421293019305),(1757,136351724232836),(1758,13577380159482920968209),(1759,1144020420372275357),(1761,534854781218009700555769921681),(1762,38690238368600704434978861),(1763,815249400431583365),(1766,7969682547217141522468),(1767,8449617691592382234770),(1768,2474746156628341608175289424560169),(1770,139100771754132),(1771,71947061670375303459125108978225487878),(1773,8523251546600273944726),(1776,119988322805682997972582406),(1777,4722929499899114528788),(1778,1117018613817319570),(1779,38688024583651132856049689),(1780,169328482099225),(1781,56826413396900891879309452),(1782,37782916774040687840886804),(1783,4612235513113439043629),(1784,8449455562006669320340),(1785,11363649245406598373396),(1786,119997251088368066158075910),(1787,9408708775686597656746),(1789,103366643851412),(1791,76473007690308537896304796),(1793,136903761911961),(1794,11437373172956055117849),(1795,123156577132593),(1796,810740296265924657),(1797,138555109965933),(1799,136349642825749),(1800,139650862686333),(1801,127006345191587),(1802,9187519006129723457704),(1803,307647164981960973384654319580393866657932),(1804,1148548761964486873),(1805,124830962640911667932078121),(1806,1139514620110077996),(1807,1026904284635504661),(1809,130303470641315),(1810,196266785415204),(1812,1139513522210021539),(1813,65289041676625739242455173),(1814,8052849493102201698138316947390470),(1815,1855533629917773892),(1816,1387137825308483604),(1817,824256599484997779),(1818,7933050311282644942999),(1819,2150128559605231365870299602108422),(1820,9150409318807816732700),(1821,1711438235534573613),(1823,103367511472574634463518802),(1824,195728975372324),(1825,9335119972063175688236),(1826,56826413392396192471875724),(1828,1711436586065633345),(1830,3984960646213722873881),(1831,123155772317789),(1833,4722929499900658679856),(1834,8412489945887474524185),(1835,1031427680908771461),(1836,16980353052),(1839,119997251088368065553940484),(1840,17114521790),(1841,963875885588340800),(1842,1035927980323299356),(1843,75264155698220191250882669),(1844,1008909132882002052),(1846,1148520721598955670),(1847,1270060726664527899),(1848,126458199982199),(1849,1035945573583085612),(1851,1333091880732508185),(1852,1035953272983052388),(1853,123159664582759),(1854,125906632220845),(1856,1878068670753341460),(1857,11400574281844173340708),(1858,1035945572509343772),(1859,9298185902037932515353),(1861,1026943871617507353),(1863,124258908332215),(1864,123157517099111),(1865,7221379650771432452732586714931206),(1866,999920077649633427),(1867,8560329682332482404521),(1868,139653413519479),(1869,16979959965),(1870,136354878636151),(1871,139654957080604),(1872,1603407926483746924),(1873,9334921796641772249222),(1876,292180448849430001262786674696),(1877,20669964307),(1879,13134644785966536564804),(1886,54709981492775205646696476),(1887,1116992224464355368),(1888,195721459196005),(1890,9150431836807632273561),(1891,9335169493522370109593),(1892,1116992225001382034),(1894,4722929499900054536212),(1895,1531345374844321812),(1896,1445725857519714333),(1898,1032480683002272152885223694342),(1900,119997730703713982338015238),(1901,9335169491871423954988),(1902,1531278305306116116),(1903,6494015113553259995281),(1904,1139516820744904867),(1905,1441220604597878825),(1906,11806492703663296061457),(1907,124825944770734302314553426),(1909,69521130654045622073786393),(1914,9150409312211687325828),(1915,9335169494622082179121),(1916,13134568224770857787428),(1918,89070643503128),(1919,169328347742237),(1923,7707632599819501670756302887043078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c19f83711a79 0x353c23584690a6a 0x23b4408851b034e 0x228c340800311f6) (w 0x219402e8764834f 0x2f441b583d68453 0x227c3c68ec0847f 0x38247838ce10fa6)) (q (w 0xc235846903b6 0x1a0444b87ed1132 0xac6760889e849b 0x9f436b42e999c2) (w 0x17462082b30d22 0x1d84174885d1c12 0x1be46d18d3b0eb2 0x1cf43c587cf0d9a))) (q (q (w 0x1fb444c824d0e76 0x3a4a126c681112e 0x22642df889f0bce 0x368c34088970fda) (w 0x1e2c3e786f90f32 0x1cec39e873f1282 0x228468b885d1dc6 0x9360018681049a)) (q (w 0x151c09f8bcd0ad9 0x1dc43a68ceb0a06 0x4fe25084df03aa 0x313c24988f7184d) (w 0x4fc4a08817090e 0x7c09c857f0bea 0x14d42998ce101e2 0x27469e42e99a9e)))) (q (q (q (w 0x2034482833f013b 0xc060ed88eb11f2 0x11a46a7853505d2 0x144c340800308d6) (w 0x21a2174cae70c9e 0x3b5409f430d9dc6 0xc342fa8ee310ce 0x2b9c29985350602)) (q (w 0x7c28d82291a9e 0x11ac12682e901e2 0x69c340800308d2 0xcb46b7413f8036) (w 0x1554265860b047e 0x114452086790cf6 0x1cec49a87db01ba 0x69c1268139027e))) (q (q (w 0x27209fc01b0032 0x3b8c19f886710ca 0x14d45d5830d0bea 0x7c28d8d4f0a66) (w 0x7542348d1701e2 0x1a04001846b03b6 0x37204ec1a7049a 0x1cec49a87db1682)) (q (w 0x69c126813f013a 0x19ea00cc0190036 0x1964120409d8ab2 0x33cc28d8aa6827f) (w 0x24ec3b38bd10c6e 0x76c19f80c3188e 0x239c001846b08d2 0x30e340880511ea))))) (q (q (q (q (w 0x1a040618ed50e75 0x227447388f5100a 0x249200cc01b0032 0x22ec124890915ce) (w 0x2422061c8a50006 0x39b20d3cae70e06 0xacc06e810d04ea 0x1b3437c87db0292)) (q (w 0x3c439d873d126a 0xc2c2288d828453 0x37e3ed80df01ba 0x1dbc3a9896b00a1) (w 0x242406f870d0e2a 0x23f440a892115ce 0x34c411d822b11de 0x8a423381e303b6))) (q (q (w 0x69c439834d00ba 0x268c00180f1124a 0x24940d388731d0e 0x30c4928ccf01e2) (w 0x6c00c8913114a 0x142f58abe8033 0xa0407080ef0f12 0x3684606860f1362)) (q (w 0x214c42685130942 0x2b9c32788511cca 0x21241518ce11a2e 0x3baa00dc8430fc2) (w 0x4e40dc89c907e6 0x304466f40c3907a 0x30c0e5885081bf 0x37c001801b107a)))) (q (q (q (w 0x2c3409d401b9466 0x345c42888531d0a 0x144c426834919c2 0x14442940c38c9e) (w 0x1ddc39e89a308ce 0x2e7442887550eda 0x20f402e81cb17ea 0x193c42685130186)) (q (w 0x37c00d834915ce 0x640018a3310aa 0x14618880188037 0x213a061c1c508b5) (w 0x136a00dc01b00a2 0x19ec028c56d127e 0x332c4ae854703aa 0xc22f8ae71136))) (q (q (w 0x228c449889106ea 0x151451a8e1d0692 0x6c00c88410676 0x24cc154861c81bf) (w 0x2fb433b84570bfe 0x1cfc3cc85450a9a 0x151433685db0fde 0x4ee51a8e1d0692)) (q (w 0x227c32184a11ae9 0x69e68b8ce11142 0x19dc0dcc9a30c15 0x21740e5889f0a9a) (w 0x2fb428b8457034e 0x11a40ea8bab1136 0x176c001813b08ce 0x38741a485450cda)))))) (q (q (q (q (q (w 0x6406f88a3146a 0x6c44e801b1082 0x29042a880508037 0x37e0ce890680a3) (w 0x19dc09dc33308b5 0x29042a88051038a 0x6761218aba80a3 0x136c22d81c50ad9)) (q (w 0x2fb433b893f0666 0x117c2a2833b0a9a 0x22140ce890c834f 0x19ec0bb813a8397) (w 0x2fbc27285570a62 0x924480413b9472 0xc22f88b30276 0x33a09dc543034e))) (q (q (w 0x4ec42188550492 0x33e00d80190006 0x2fc209dc65b183d 0x4ec3db83df0bae) (w 0x26640d54177846e 0x15442b585130276 0x23b447d85450cba 0xb4c1678bbc834f)) (q (w 0x145c5f9813b07be 0x78c0d3890709be 0xd2423381d503b6 0xc44588fb11da) (w 0x14f458941a78cba 0x1ad436c87791cde 0x4ec1ef83e1059e 0x78c073813b86de)))) (q (q (q (w 0x220c6a3846703b6 0x117c40088f311ca 0x3c400c865d0006 0x1c544b5870d0e4a) (w 0x6c3ed893b0e7a 0x2fcc24381768357 0x6ac26f8517191e 0x25ac39e81a715ce)) (q (w 0x24ec392876f1546 0x1f6c1b7870d0e2a 0x28d419d841b0f6a 0x6432e80030272) (w 0x5de00d80f1003e 0x313a0d3c4510d6d 0x1c5442881ab92d6 0x211420e87db0bee))) (q (q (w 0x19b4573884d034e 0xe3c22f81390ce2 0x5dc42a853f01e2 0x5de067801b0032) (w 0x76c0f1851b0275 0x1c94078834908ce 0x239c38a896b0e1a 0x24ec39e880511ea)) (q (w 0x221209dc0030fb6 0x37409d81db9d36 0x6432e8d3f1222 0x213c0bb80cf0036) (w 0x3b44235401982ee 0x7600e814c8037 0x33e2338a9d195d 0x764ad86a10039))))) (q (q (q (q (w 0x139429883e90ce1 0x14fc028413b8a7e 0x44436d817280a3 0xef43578da3022a) (w 0x19644ad86dd0f9e 0x1cec31886250cae 0x1a04235801b0e72 0x23ec47689250a72)) (q (w 0x5ce0ef80031172 0x154422f813b00a1 0x14600c81731482 0x25042008d49191d) (w 0xdd436587b50277 0x4643238b93119a 0x22e406f89070a2e 0x5cc02880eb0006))) (q (q (w 0x129c28840518032 0x36942dc8c5281bf 0x139429881830712 0x5de2a68d8e82e7) (w 0x376c736837d0839 0xdf46b041e38526 0x64a0f1c1e31286 0x25043da8c8f08a2)) (q (w 0x11ac00d873b0cb2 0xc49285390d02 0x1420c9c0eb03be 0x11640b9417782ee) (w 0x154433b8a4108a2 0x2ed448c41738a7e 0x228c20e8871068e 0x61422f8ef7069a)))) (q (q (q (w 0x32bc43842298f6a 0x228c086841703c6 0x24d436687db119a 0x8a4233873b0e7a) (w 0x153433d84510f6a 0x5cc483845f0ce2 0x77c028819302ee 0x14fc0018019030a)) (q (w 0x146c00c80510326 0x8441ef40519222 0x6c740873a82e7 0x6e340853908d6) (w 0xc326817785ca 0x21ca0c9c0eb03be 0x3ac00d41e38036 0x8a6001801903be))) (q (q (w 0x64e02881930031 0xc1ba81191725 0x2414020838c846f 0x22c447988e51136) (w 0x227a020ce7101d6 0xc08c82491316 0x38a42c38996847f 0x163c6a386968483)) (q (w 0x19b433885db082e 0x743b6428188be 0xa0429984f90ec6 0x124412087b506ea) (w 0x239448289030aea 0xc45888f31006 0x39c400c80eb03be 0x1dbc282880e803b))))))) (q (q (q (q (q (q (w 0x233406e86c90482 0x22d2120c119046e 0x7412088b70c1e 0x39c400c80eb19c2) (w 0x7602881930dca 0x9fc1a6805d00e1 0x1c6458890510d2 0x46467485471a09)) (q (w 0x90626f80eb03be 0x217c067c34d019d 0xc00e80710482 0x1b94738801903be) (w 0xfcc6bc8cba803b 0x8b448140718aa2 0x200447988e510d2 0x1b2c09d80dc8483))) (q (q (w 0x46432388cd046e 0x8b445a413b81d6 0x22b43f888af10be 0x1c4120813b045b) (w 0x4e400e8d171392 0x760c980510032 0x119c4bf834910ed 0xc0f28249047e)) (q (w 0x37d410b407183be 0x1dbc49a86cd19d6 0x119c39c873b0e7a 0x22d44bf88790692) (w 0x1c445688910c1e 0x77c02085f502de 0xfcc73880eb0006 0x740c98019094e)))) (q (q (q (w 0x240a020c13900a2 0x335c3a484b10922 0x21a413a830f0c2e 0x16402e87d108ce) (w 0x4544ad87530e7a 0x1c3438a893b160e 0x379c1c6836d1a02 0x77c00188b11136)) (q (w 0x16616385ab01d6 0x345c4e4823f0459 0x740208ae700b2 0x325200ec0510032) (w 0x4400582190212 0x26541e98457053e 0x259455f404186fa 0x220c6a385eb08ce))) (q (q (w 0x117c6708d191206 0xf2c1a68a9e80b3 0xd2c02c804110d2 0x4e4482801b05ca) (w 0x3ac0ef81850006 0x2b9c1be864d0032 0x314202cc051003a 0x15f42bd811300a6)) (q (w 0x1b342d88b25029a 0x9d43b787951282 0x128439c873b0e7a 0x245c47b8467153e) (w 0x20244748d431cf2 0x3ac0ef800308be 0x35144a2405389be 0x117c029860f189e))))) (q (q (q (q (w 0x346407581df0006 0x1902029c37d19c2 0x4cc64a80d50b36 0x14c2e8804117c6) (w 0x8a4172834b08b2 0x640c2813900b2 0x1441be864d15ce 0xc0bb4053803a)) (q (w 0x33a02cc0eb03be 0x216a038c1df0006 0x362c336867105fa 0x386419b8349009e) (w 0x16dc233814d0cee 0x1db41e987430d42 0x21b44c58c4f021a 0x3ac0ef800300e2))) (q (q (w 0x35cc02c834b164e 0x171c573824106fa 0x193c0298d170c9a 0x14e00c8051003a) (w 0x1ed455f894b0fb5 0x119c23586490c2a 0x205c5df873b021a 0x240c44d89050922)) (q (w 0x77c0018ce115ce 0x14c00e80510032 0x2b9c038886880b3 0x16602c80510032) (w 0x21b2067c0eb1959 0x227a06ac85d176a 0x24d44a087db189e 0x3ac06a8caf0d96)))) (q (q (q (w 0x93455e82e881ab 0x14400c80eb0a72 0x183c44f413b80a6 0x1a3c076416f9142) (w 0x2a8c39e8ceb08ce 0x24ec48b88f70ede 0x2ed42fa870d0e2a 0xc0b7801f0fb6)) (q (w 0x69c3da80eb03be 0x3384326813b05ca 0x7402880190272 0x3b602c84fb00a6) (w 0x77c001807103c5 0x14cc6ff413b81d6 0x1ed4038885d0f5e 0x117c09c813b034e))) (q (q (w 0x7400c80eb030a 0x16426f84fb00a6 0x4ec00c416f81da 0x3543da419381da) (w 0x3b40b78193034e 0x6409c805909f6 0x2f3a02cc053003a 0x5dc325401b8036)) (q (w 0x3ac0ef80030036 0x390a00dc0510032 0x168444d8869141e 0x16044d985c70a3a) (w 0x113a076c0030b12 0x77c00d80ed15ce 0x345c029801901d6 0x35200dc05100b2)))))) (q (q (q (q (q (w 0x4ec0d387b51346 0x16468b801b09f6 0x6409c801d00a6 0x6e02880e700a2) (w 0x364468b807110d5 0x6600d80510032 0x12fa00ec5330f5d 0x14400d80190272)) (q (w 0x19bc1138e408033 0x15200dc417140e 0x1e4c3c687430fa6 0x179c75040518006) (w 0x2bec3168ecc80a7 0x16ac30540558bce 0x9ec36b869080b3 0x64573892681ab))) (q (q (w 0x310406a82b281db 0x23c447f881900ba 0x146c5f540d5869a 0x3b8c3688d9a8277) (w 0x2064001845f1c22 0x3c400c88f111fe 0x1c411a80d682df 0x6443a8af91a62)) (q (w 0x23445d7888e81af 0x6400180450852 0x2164542888e82ef 0x11ac23481df0692) (w 0x16c20c9c0190006 0x1cec3ca894112e6 0x325406d81930e72 0x1a413085cd04ea)))) (q (q (q (w 0x1a600c89270272 0x12840348ec11239 0x22f468b89231d32 0x117c708805102ee) (w 0x145c47888ff1032 0x6449380ed1216 0x24746c2892280a3 0x28cc6708d1710b2)) (q (w 0x242c49380511252 0x22f2028c01901da 0x1d643b080d50276 0x1b3437c8da31a76) (w 0x3b8c39d873d0f9e 0x23fc001845f1c22 0x14443a834d11e2 0x1c442c40038032))) (q (q (w 0x21d400189291466 0x2472001c01900a2 0x345c491860f19c2 0xc45380f1124e) (w 0x14600c80ed1216 0x21d40b780d71251 0x6400188a700a2 0xea001c019122a)) (q (w 0x32e200cc06304b6 0x41c64e40518922 0x1a60be819e80c7 0x1c608380ff0f3d) (w 0x186a06ac2471151 0x35e1a48d131b5a 0x1a22076c20f0d05 0x389455c413b8486))))) (q (q (q (q (w 0x25b44b4416f8486 0x3a44a3417793fa 0x2b4431e85c08327 0x17bc33441df8526) (w 0x10b419c846883c7 0x85e1be83ce83cb 0x4a10cc1c30265 0x892114c37d1ae6)) (q (w 0xa44277422d85be 0x21f411c8862846f 0x17cc544423f91b6 0xb60168d348483) (w 0x4b2124c28b049d 0x27c4627412d868a 0x93e2908654849b 0x2f9213dc0031075))) (q (q (w 0x2f1a01fc37d007e 0x1e92140c87d1856 0xc41b42918b9a 0x7ec16c843c8553) (w 0xdbc4bb42e98806 0x11ac0ec8d3c8603 0x3362185c68108d2 0x5b44a7430d8c02)) (q (w 0xd4419f8b42861f 0x9fc59c83948627 0x236218cc23506da 0xcf44d64339955a) (w 0x369c165433b869e 0xcfe4dc8c4e867b 0xd1e35f8723077d 0x2f7a1a5c0ef1751)))) (q (q (q (w 0x14345ec437186fa 0x14d42bb85790736 0x32d43db871712d6 0x14543c487930f22) (w 0x179c00f84911576 0x9fc1a3437789be 0x8d415643478aea 0xee6095864886f3)) (q (w 0xf0602d834f0565 0x9f6302827d0b65 0x15a44a686350c51 0x22fc203884687af) (w 0xe541ce836f01d2 0xa1e153828687e7 0x11aa153ca8f0f69 0x1d0c6eb8c7f0626))) (q (q (w 0x1b4c3e687d90e4a 0x10a61b68659151e 0x14ec4d68d3d03c1 0x257c53341e19a76) (w 0x1254757443995b6 0x1e3a21ec4e3185e 0x80421f444f8be6 0x2fa222cc48108f2)) (q (w 0x111c4ce444f889e 0xe6c4e682ea88c7 0x36aa232c235068a 0x1bc4143426384c6) (w 0xc6c051808d0942 0xe640a481470336 0x1a8470283bf164a 0x1db44ad876f0e2e)))))))) (q (q (q (q (q (q (q (w 0x3c41b6801f0ec6 0x5c3ad41478232 0x160455440178986 0xa1e755893c8337) (w 0x1f3c3c582390481 0x100c17481a48483 0x119e2f383d68733 0x11be1f089890cc5)) (q (w 0x48c1c48bd5168d 0xa2c76f8b46890b 0x2eb41e84487870e 0x12261be80110246) (w 0x12564918d07121d 0xb7224fc0fd1661 0x278c6b283eb16f6 0x11144f144a396a6))) (q (q (w 0x193225fc48108f6 0x93405644c38ba2 0xda60b68368849b 0x822263c37f1bed) (w 0x2e8a265c091012e 0xdbc1f244dd8bde 0xb640ca830487cb 0x357a0cac1fb05d2)) (q (w 0xfec69642e980ca 0x138e1fd8670860b 0x13be1c5843b0eb9 0x120423d835d087d) (w 0x310437d8a688a7b 0x155e3ad893d1bc2 0x1d6a2acc4271dc5 0x14e457645699182)))) (q (q (q (w 0x15e632c8e3a8aef 0x15a22bfc6811255 0x15a669d853b126a 0xa9477187d90e76) (w 0x145402a42a58d02 0x163e29a8b808b0f 0x9322d0c6f30c0d 0x111c40d45b98486)) (q (w 0x1fcc025804907aa 0x204c55687c68093 0x16fe0078007001a 0x3c2df80031df9) (w 0x16fc02487fa8b7f 0xdfc1fa89dc8093 0x170622086788b7f 0x9141188d1d157d))) (q (q (w 0x1fac6d084910bd6 0x33844e584951016 0x1ff43ff803d1a2e 0x464409804b008e) (w 0x11e00187fb0092 0xa8c63b829d101d 0x204c02483b1009a 0x1364d184948097)) (q (w 0x173a253c5ab094d 0x160424a45cf8b56 0xa862d582a08b03 0x125214fc5ab053d) (w 0x172424a45cb8b96 0x171e2e384948b93 0x12522dac5b50929 0x161424a42938526))))) (q (q (q (q (w 0x174630484948b0b 0x12522dbc5b70929 0xa3424a42998532 0xa6e14d8494851b) (w 0x125214bc2970929 0x2f5c24a45d39366 0x17d666184948baf 0x1fd2303cd170929)) (q (w 0x16ac68246098b56 0x187e5cf84948c17 0x1252312c98d0929 0x16ac19446299522) (w 0x18ae70984948653 0x12522e2c5c50929 0x20d424a410b8216 0x9b613684948c97))) (q (q (w 0x125232dc5ab1d09 0x16ac739465f9d2e 0x19ae2d58ea08ccb 0x1252347ce670929) (w 0x16ac74e418b8316 0x1a5e2d588dc8d23 0x125234eca710929 0x2b0c24a46938d26)) (q (w 0x1a9e67384948d47 0x125214ec29d0929 0x16ac53946a99c2a 0x25604a84948d5b) (w 0x1252357c5ab1185 0x2b4424a46b79b72 0x1b2660484948d8b 0x1252366c5ab1dd5)))) (q (q (q (w 0x16ac02041df83be 0x14e2d580528083 0xb206fc5ab01bd 0x16ac01f402d8b56) (w 0x66e0cd8494807f 0x12521b8c5ab06e1 0x16ac1114237846e 0x12262d584888447)) (q (w 0x2f4a24ac5ab0985 0x16ac68344c38b56 0x292468a8cc68b57 0x1b4632788128d9f) (w 0x51c6728ce10f41 0x1ffc01e80470f76 0x1ee426f85130092 0x1b4429187c30a3a))) (q (q (w 0x204c007800d000e 0xecc17b8528807b 0x2c0420581ff04de 0x1eec06d80eb0f62) (w 0x1e84248810f1972 0xf43c3804b00ba 0x46400184df0f7a 0x147429187b90f86)) (q (w 0x1c00686d10a26 0xf64098049001e 0x109455887190775 0x11e240847903aa) (w 0x1c007803d0f8d 0x18dc5754007801a 0x2bd4333400d8c62 0x24ec4b587d3001f)))))) (q (q (q (q (q (w 0x3dc006839b0e2a 0x1c009403d8a72 0x12605083ee8027 0x10fa025c0070131) (w 0x1c5154099800e 0x71e00381c685ef 0x1f2a1d9c00714d5 0x1c59943ef800e)) (q (w 0x1b460038a28887f 0x2c9a36ac0071485 0x1c53246d7800e 0x1b760038a1c8db7) (w 0x602372c00715b1 0x1c0374181800e 0x17d600385f480df 0x1a121edc00707b5))) (q (q (w 0x1c0fd4685800e 0x1bc60038d2883f7 0x110a0acc00702b1 0x1c5a74443800e) (w 0x70600381c08de7 0x278a381c0071b29 0x1c6864705800e 0x42e003810a8e1f)) (q (w 0x4a2325c0070c95 0x1c4bd4129800e 0x1a8e00386a28e33 0x1b2238fc007125d) (w 0x1c22c46c9800e 0xe6003803888b3 0x2642390c00714bd 0x1c1cc4727800e)))) (q (q (q (w 0x128e00384a28733 0x1e6a0cac0070329 0x1c29e473f800e 0x1d1e0038ea28a7b) (w 0x1b92003c007097d 0x116629e845903de 0xc8c0e180bb0095 0x1e546b144bf88f6)) (q (w 0x362455f47498ede 0x1d3e2508643164a 0x2c041d3838118b9 0x3e45c04755909e) (w 0x230451e450d8a1a 0x1d6a3aec7171966 0x34ec29d81e11db2 0x10bc216875d0fb2))) (q (q (w 0x38c2152cd97054a 0x1d9611a83451802 0x1dae0748ce110d6 0x1a6c3bac3450569) (w 0x1cd23bcc05d0e26 0x14545888735846a 0x292c3b4477f89be 0x90c248851509e2)) (q (w 0x1e0e559890109be 0x19c4208855b13e5 0x124427180dd06de 0x90c4eb455b8aea) (w 0x252433585930bb6 0x156c29984f90ed2 0x146c74586070aea 0x3c448688d90922))))) (q (q (q (q (w 0x2214427876b0ab7 0x22cc1b184110826 0x1de44fb436391b2 0x1dae078886b046a) (w 0x3a2a2adcce10ab5 0x156c3b5888513b2 0x245446c883106c6 0x181c43543639226)) (q (w 0x12443048b090ab7 0x10444ec8671121a 0x2a4c07b89368ed7 0x104c2ed836f109e) (w 0x138c338866d01ba 0x124412187830a66 0x3442271c8850c9a 0x140c186827d1796))) (q (q (w 0x1e5438485db09fe 0x1c34389866d0ede 0x1dfc1cd85330a6e 0x374427836f01ee) (w 0x239c47a83fb0826 0x137c289801f100a 0x193c02684a10e6a 0x19c23bccab31202)) (q (w 0x13443587790c12 0x2214271890d19c2 0x144c48084df0ed6 0x24541b1864f1566) (w 0x2caa1b1c91311b2 0x2dfa271c235171a 0xad40de854900b6 0x1a6c27f850304fa)))) (q (q (q (w 0x1c34389876f0f2a 0x16e250880511ea 0x29a44278d3f0f69 0x22cc02d86099dfe) (w 0x144c48084df09c6 0xd0411a864f1566 0xc4188ce110d6 0x16e026801f122a)) (q (w 0x22ca3b5c2431809 0x24543b5813b0c12 0x244c02d890d0486 0x180c3b1405b86c6) (w 0x15d42508c4f0106 0x2acc303890d1202 0x3b3c336408399c2 0x165c2c985db0c66))) (q (q (w 0x1c4c4b589490922 0x3dc11e8eff0e2a 0x2acc26f89008c07 0x182632785130f5e) (w 0x82c33680dd0a66 0x21ac301890d0bee 0x76c42780f70106 0x2454418805b110a)) (q (w 0x244c00f83630006 0x20e093804a80b7 0x243444285eb0395 0x76e1c58e688397) (w 0x11fa1b1c34506f1 0x1644fa43799692 0x180e04c83ec8717 0x11aa02dc05b1221))))))) (q (q (q (q (q (q (w 0xfb20ecc42b03b2 0x2bca0c0c1db0302 0x5360a6814903ba 0x36320edcb49087d) (w 0xd5c0e040398072 0xc1421d827308f6 0x41453c430587f6 0x1ea2215c05b113a)) (q (w 0x276c215476b86fa 0x227448984011baa 0x1604320477980b6 0x30545c8842a8eff) (w 0x16c44e8913082e 0x22744de89128f07 0x10ac52b478580b6 0x1f1c2158e568f0f))) (q (q (w 0x227420689cf13b6 0x1e1a3c7c91300b6 0x244a3c3c8851426 0x33e455d45438a86) (w 0x244c2a18a308f37 0x1d022a1c05b113a 0x1e9620683a712b2 0x1f1c2cf82650bf5)) (q (w 0xebc1c083830cde 0x2274489840d170a 0x149c06f47a780b6 0x252400d47a9809a) (w 0x256424884f90ed2 0x33406887a9121a 0x14cc01a83a30212 0x213c07585130f0a)))) (q (q (q (w 0x149432687a70a86 0x2444489805b113a 0x30940a6401b9062 0x256c3508949154a) (w 0x1cac3b1876d0ed2 0x174075849109f2 0x129c65480de829b 0x149c0a6890d009a)) (q (w 0x19bc08485db002a 0x18fc1c180dd1166 0x6c1d38a7d0fbe 0x239c47a886b0f4e) (w 0x14cc2a1884f081a 0x149432685130f0a 0x244c02d889d1062 0x263c55f401b9222))) (q (q (w 0x124427c87691292 0x6c2e685cb121a 0x2444489840d0c9a 0x1e14299805b113a) (w 0x213c41880eb0a26 0x1934488401b8a86 0x244400d864e81bf 0x25245c787868037)) (q (w 0x124426f84f10ed2 0x2434480864f0a26 0x273c3c78ab310d6 0x1e14299801b1906) (w 0x244c02d889d081a 0x26ec22d401b9222 0x284c215871f075e 0xc30388310f06))))) (q (q (q (q (w 0x2c8c30586770666 0x227420b86710a4e 0x2364489891500b6 0x213a0a6c9110036) (w 0x14cc51882eb031a 0x1e44385896b09e2 0x8e45c7824d0f26 0x53444283490bd6)) (q (w 0x2acc48084df0a26 0x227432784911226 0x2364001883100b6 0x1e220c6c9110036) (w 0x182c33585471dce 0x63443586071cf6 0x193c480851309be 0x245400188311566))) (q (q (w 0x17ac488801b11b2 0x536486814d110a 0x88464a81511955 0x1dac24487c704ae) (w 0x182c3278ce106fa 0x16c44e8915009a 0x292202dc911029a 0x151c02d88b30d56)) (q (w 0x240443585130c16 0x2acc670864f009a 0x6c46c89150ef2 0x20c202dc14d1222) (w 0x6c46c805b0006 0xe041c187c68037 0xebc113859080b7 0x6361be8d4a829b)))) (q (q (q (w 0x11fc23c840b0995 0x141c33e84c300b2 0xe8e29c8dee8443 0x374427842b8cb2) (w 0x236400d83f50816 0x3ac27c44898006 0x122403b884f0a72 0x25ac0c68159110a)) (q (w 0x179c248866b0f22 0x6c32785130a4a 0x21ac00188d90272 0x243203bc9150b12) (w 0x181c435807719c2 0x14e465a407790d6 0x6c32785130922 0x2bbc30b82b482b3))) (q (q (w 0x1e4437f8753096e 0x124402e8abb0f26 0x89c03b864f0a26 0x564427840b0eaa) (w 0xc46c801b0bce 0x11e40e0847a82b3 0xdfc1fa844113ba 0x196448a87b50c4a)) (q (w 0xc46c801b02b2 0x86c1768b6c82b3 0x110426384790cf2 0x1ed41fa818d94fa) (w 0x71c33d41c18cb2 0xf344428355038f 0x11e423d827f066e 0x170a090c01b0242)))))) (q (q (q (q (q (w 0x31bc2488abf0be2 0x2a5c270871b0f16 0x22cc74883751ba2 0x3740908425088e) (w 0x201447388f5031a 0x193c289807702b2 0xc46c89150382 0x14e422741218036)) (q (w 0x102c204884f110a 0x6c48a81c10242 0x56403b800311b2 0xdd45dc83428243) (w 0xd406687c682b3 0xa8c60a87df06e2 0x48448689db00ee 0x111c11080408437))) (q (q (w 0x193c0ac88b3122a 0x1bfc3b380cf1202 0x1f643e9895b0e4a 0x23d42f786670f9a) (w 0x1dc151813911ce 0x37432c8409110a 0x102c427853907ea 0x56600d800311b2)) (q (w 0x30cc24685df1779 0x2a8c55284f90cce 0x1bf44ad89410f9e 0x45415986f50dee) (w 0x3ac0238c29066e 0x11e02e83750a72 0x213c3aa8b951b9d 0x70428980dd008e)))) (q (q (q (w 0x9fc48a864f031a 0x276c10d88b31d22 0x236400d88f502b2 0x48448680770006) (w 0x11e090890d009a 0x2fe203bc12306e1 0x193c090c27f0a26 0x21ac08681251202)) (q (w 0x13403b8e911166 0x496023883104c2 0x5660b08c7902c5 0x1a0429c8a2d109d) (w 0x58e00d86630cce 0x17fc46c84750cf9 0x33ac2d98b5b0a8e 0x1f643b787950dfe))) (q (q (w 0x86e250827f0f9a 0x23643ce86ff16b5 0x6c31681c10b62 0x86c0b1422184fe) (w 0x198c3088d2e8437 0x1e543e787530b66 0xabc37a86f70dfa 0x88410d815d009e)) (q (w 0x89c48a85ef068a 0x6c13f85891832 0x2404250886b0a26 0x98413581590a42) (w 0x4940238831074a 0x20c403b8e911166 0x1f1c130804d008e 0x368c634407784d6))))) (q (q (q (q (w 0x35d4053874f037a 0x124428a8ceb061a 0x31b427389010942 0x20c4322892d092a) (w 0x1dbc2ba85e7008e 0x1e443a987890f2a 0x89c693878d0fa6 0x1082053c01b121a)) (q (w 0x48c23184850c92 0x6c32e825918da 0xe7c1d280471062 0x245405388b3092a) (w 0x366421040a780ee 0x17fc26a80c103ea 0x9043d680d709ba 0x197446c8d9706c2))) (q (q (w 0x21ac442890d0036 0x213c28983a2824b 0x566205864f0382 0xc40158885024a) (w 0x1dc486801b04ca 0x20c448a869d0c0e 0x4961cf80a7008e 0x365c06e865915dd)) (q (w 0x6c137840907fa 0x70603b890d044e 0x4960538607024a 0x56648a81590035) (w 0x5740e78521026d 0x7542ff867f02ce 0x11a423880d7084a 0x365c12084ad0f5a)))) (q (q (q (w 0xd1448a815911b2 0x24132802b110a 0xe9432e886b0382 0x243402388310036) (w 0x393a03bc12500ee 0x181c03b41259aba 0x31c60d4077814e 0x33442378231035a)) (q (w 0x34cc5778e531d9a 0x23646cb83490d56 0x14d44278c630816 0x144c2488cb50a72) (w 0x325400a880511ce 0x37432c836b020a 0x35f43e38bdb06fe 0x179c023883100ee))) (q (q (w 0x84400240a78036 0x29e053864e82b3 0x1734032833d0335 0x380c14e41c18d5e) (w 0x109452441cf8ba6 0x245433b86790a8e 0x73c29089010a26 0x243432e81c110d6)) (q (w 0x3254459801b014e 0x20c46be87c7020a 0x29ba0fac077008e 0x102429c88d91b2e) (w 0x86e00d888518c6 0x1e5c0ae87cf02c5 0x128409085b3021a 0x14840fa89010bfe))))))))) (q (q (q (q (q (q (q (q (w 0x17bc13f8e910cb2 0x70443581cf0436 0x374053890d0cba 0x32544598bdb06fe) (w 0x20c46be87c7020a 0x48600d8077008e 0x23643688c4d08fd 0x13c030815b1596)) (q (w 0xd1448a864f0242 0x21ac0e7821b05c6 0x1974053890d0382 0x41464a88b30036) (w 0x1f1c5ed837f01ba 0x11c41880771afa 0x1de092866880c3 0x6a053c2a30929))) (q (q (w 0x2cd4480407780ee 0x193c090cab30a26 0x17bc33387d30ece 0x102406e88850cb2) (w 0x213c29c80db07ea 0x29c12b83ab0206 0x11c41880610702 0x2acc48041258036)) (q (w 0x213c06d8de302b7 0x29c12b83ab0206 0x365c02388310702 0x70609280610036) (w 0x1d9c57a84ab09ed 0x17bc0f18ae30fa6 0x19643da83fd110a 0x365c70381c10c5e)))) (q (q (q (w 0x213c29c812511b2 0x95c1d580db0206 0x11c418801b014e 0x29e03082a30702) (w 0x179c2ba8afb02b5 0x11c418801b121a 0x160c2e68982824b 0xeac06d800b024a)) (q (w 0x44053886b18da 0x2212053c0610702 0x102406e884f0856 0x144c00d83f50816) (w 0x29c026890d0c9e 0xeac1138aba824b 0x1543e980db0f1a 0x179c0928d9700ee))) (q (q (w 0x1344808513121a 0xe0400d8ab30c9e 0x29c023883100c2 0x213c0b181a880c3) (w 0x30ec29985390fa6 0x193c28984911bde 0xdfc2f980dd0cb2 0xc41d4890d110a)) (q (w 0x6c082826b04ca 0x1de023883100c2 0x25ac3e985e509ed 0x12442cb87910f1a) (w 0x221429c80a78be6 0x2e4442780db121a 0x1f1c68f83a913b6 0x6c113807700b6))))) (q (q (q (q (w 0x11c4188061139e 0xebc082805a80ef 0x20c40308077074e 0x1a641cd4047808e) (w 0x186670891080b7 0x25e44358977121a 0x221438d893500ef 0x2a5c026412586da)) (q (w 0xdb4488806110d6 0x19342488a9280c3 0x252400d85f31222 0x24341b680770e26) (w 0x186442812500c2 0x1c3c1bb8659118d 0x148401e8901109e 0x23d447388050a26))) (q (q (w 0xdb42e586530036 0x1de00d85ef11b2 0x196431c84eb0ccd 0x3dc427870f118e) (w 0x252438b87d31af6 0x15d469387930f1a 0x23641b6801f00ee 0x2434121801b0bde)) (q (w 0x31aa03bc88519c2 0x1f4c1758471013e 0x1c4c49d87090e7a 0x3384486824312ee) (w 0x1a041a4842f085a 0x23d4473880500ee 0x22142f7806106da 0xc6402640618036)))) (q (q (q (w 0xd1438989490396 0x2214030886b1656 0x342443540619222 0xe54389869b19c2) (w 0x1de418836d0e6a 0x25245338d090ab5 0x25dc092c7130d36 0x244403b890d0486)) (q (w 0x22142f780611062 0x28da030c36d0036 0x494418407781ee 0x496121801b0bde) (w 0x49439b8a831061 0x21ac1a28c02824b 0x20c4092890d0b9a 0x221448880df0e6e))) (q (q (w 0x31241fc884e81bf 0xc040b189d1118e 0x1e4c3c687170fa6 0x253448a8d970396) (w 0x37c03088b307ae 0x90c2c4801b0bde 0xe140a14125910a 0x58e2508d6a82b7)) (q (w 0xa6474782dd0e5d 0x9d40b185810536 0xe143248143021a 0x240400d8659118e) (w 0x1b0c5f98cbe82c7 0x231c1b787b70afa 0x140c08681bd0c92 0x1342508ceb061a)))))) (q (q (q (q (q (w 0x1f4c3b787950ece 0x137c0b186630f9a 0x239c40289010a2a 0x22cc09c801f11ea) (w 0x22142f780df00c2 0x2454092890d0036 0x33aa0e0c0df1566 0x2bda0e5c447176e)) (q (w 0x199c07280f90a6a 0x1c5c3e786bb148a 0xdbc0e587770ee2 0x7dc62483f9118e) (w 0x137c0b1803d109e 0x1cdc026864f0a26 0x2acc48081c11b2e 0x22cc00f88f5100a))) (q (q (w 0x22142f780df00c2 0x2454092890d0036 0x102c221403d9222 0x37e023891080c3) (w 0xf3a01ec03d113a 0x14e40074125853e 0x706724801a82c7 0x7020e5c3891c65)) (q (w 0x2434534893b0fa6 0x89c12c825d113a 0x6c4638659007a 0xe5407180d4839f) (w 0x19c5a340e3872e 0x7de340801a83eb 0x84439683e70189 0x1afc36089eb0d8e)))) (q (q (q (w 0x368c57b868d127a 0xdbc00f86591a76 0x31626f80f901ca 0x2c942be8c7f0d85) (w 0x1c943b787b70e86 0x137c06287cd0fb2 0x144c29089010942 0x23d447388050ca2)) (q (w 0x6c00f86591062 0x316023889d06de 0x1edc3c6830d0879 0x8411984a10f2a) (w 0x15d448087cd0fa6 0x243455981c11ad2 0x23d440280c50b9a 0xdbc00d801f0cb2))) (q (q (w 0xec44638047113a 0xc418860703ee 0x122c4ea40219222 0x195414889010a26) (w 0x7042ed890d1566 0x24ec4b587d30cc6 0x231c32c89690e2a 0x7dc00d8047113a)) (q (w 0xf400188311222 0x179c21440218042 0x6ec0d68312818b 0x6b632c8a8f08de) (w 0x1afc08e872d1961 0x122c2b986c106e6 0x1a3c14885a30942 0x137c0d685db0bda))))) (q (q (q (q (w 0x173448085130e22 0x314486824f0caa 0x23d447388050d02 0x20c40e78659007a) (w 0xdbc00d801f0006 0x231c4888047113a 0x8601086ab1166 0x3912062c1230c91)) (q (w 0x2d5c3e381e900fe 0x100c51d8bd50daa 0x391439041bb807a 0x1f1c0e0c07f156e) (w 0x316c58e86d516ae 0x14cc4278a3b0806 0xf400d866913a6 0x1dc3188de2839f))) (q (q (w 0x12720fbc4df01ee 0x316c0dd8155156e 0x144c0fb884f0806 0x19544cd82911202) (w 0x179c486825d049e 0x1a04010803d0bb6 0x20c448a89110036 0x84606f889d0006)) (q (w 0x2adc59284a10c3d 0x1f3408681550ede 0x7c12e81cf0376 0xf451d8c5b0806) (w 0x163c56b41558a2a 0x1f4c3b3878d09e2 0x3941eb8227039e 0x201402a849101f2)))) (q (q (q (w 0x6c340802111ea 0x22740018831122a 0x145426f821101be 0x24340aa865480ab) (w 0x6c340802100aa 0xc41889151222 0x15610880df113a 0x3643e3825b0381)) (q (w 0x100c62d80551202 0x20c4010803d1476 0x14c48640558006 0xdac32a81430526) (w 0xe341cb81211166 0x1f4c38b87670f1a 0x3dc29c89d30fb2 0x24441088055109e))) (q (q (w 0x245400d86810042 0x37c44e80031062 0xd6438189148043 0x8446c803d081e) (w 0x11e4220891480a7 0x236401e83f706b2 0x261c4b440218042 0x14e407b849109f2)) (q (w 0x231c029884f0036 0x2434023889d0042 0x2444073891119c2 0x13dc3198ad68043) (w 0xc7414240538922 0xc341c985ad0eb6 0x252456b40558aea 0x27ba06cc7690c5a))))))) (q (q (q (q (q (q (w 0x48638c828f02a6 0x16a0a9c06706f1 0x4446f0405b95fe 0x15c28d82fb0292) (w 0x2a9461e8c690676 0x34ec3ad86f11166 0x256c551869b0fa6 0x1c3438a87131276)) (q (w 0x1f6c07888d90a6a 0x239c4028003197a 0x21ac00f803d11ea 0x1964388884f0042) (w 0x6c06f889d06de 0x28b465082f680af 0x213c01e82e311b2 0x1c940da8a8e82ab))) (q (q (w 0x19642ac84270e72 0x328464641bb86de 0xb8c46c8a2d02aa 0x26920aac84f007a) (w 0x7c2ac84270376 0x3aac6f041bb86de 0x33ac61f41c194d2 0x11c435c85490146)) (q (w 0x1a6c39e8c7f158a 0x1c4c49d87250ede 0x1bbc3be81c10e1a 0x19643ad87610eb2) (w 0x175472941c186de 0x70469d85df0f9a 0x6ec559890109be 0x7c47a88e7100a)))) (q (q (q (w 0x20c40aa802110d6 0xdbc32c871100ae 0x6ee00d80df113a 0x31fc56280ab15c9) (w 0x1f343ec87250e86 0x17b46d185350f56 0x1c4440281550376 0x22741b7802110d6)) (q (w 0x20c400d865901be 0x24440aa8e0700ae 0x8438880571062 0x22741b7801b0cb2) (w 0x3dc304405781be 0x37c44e81550a72 0x6c02b89110d02 0xd2c666855682ab))) (q (q (w 0x177c30a851b00ba 0x201429c89d10bda 0x8443588f511ce 0x1c544b580570cb2) (w 0x20c43ed893b0fa6 0x37c44e801b02aa 0x4443458c5e8377 0x146c0a48c410566)) (q (w 0xdbc17d823b00ba 0x1c54551872501e2 0x7c61e87130d36 0x2a43ed870d12b6) (w 0x239c4028ab103ce 0x3c4340865911ea 0x21ac55287151546 0x1bc44598c3d0042))))) (q (q (q (q (w 0x365c01e81bb109e 0x1c344ad801f00ae 0x6c0aa88310fb6 0x15e48a80df113a) (w 0x15c46382f116b1 0xbb436d40a9807a 0xfdc0ca806881bf 0xf401a80df00fe)) (q (w 0x294c5ab87c70152 0x245401e83f70882 0x37aa034c057118e 0xfdc0f581fb0dca) (w 0xfdc36d82fe8153 0x2a41778b3a81bf 0x1f1c03f806901be 0xfdc2208a5316ae))) (q (q (w 0x15c463803d122a 0x169c74588308223 0x227431e8c5b006e 0x5d42df89dd033e) (w 0xb64088897d0096 0x1fc03480a901be 0x294c0108b570f8e 0x245401e83f70882)) (q (w 0x14f2034c057118e 0x15c463803d07ee 0xb6448a8441038e 0x2a602b88c7007a) (w 0x146c02e800d160d 0x8443583090bb6 0x15c463853907ee 0x3dc00d80a9007a)))) (q (q (q (w 0x243206fc069109e 0x89c1348a83162e 0x281410480af01be 0x2cec0ea87191062) (w 0xb6429c89150882 0x2a402b88c7007a 0x6c034884f113a 0x1a405085be80d3)) (q (w 0x15c46389150882 0x110401e83f70092 0x60402b88c7122a 0xf41fb844114a6) (w 0x12602b88c7122a 0xab40fb8de10dc5 0x3aac0d883c10a2a 0x1c5c37f8bbb08e2))) (q (q (w 0x21ac47388050e86 0x22740108e071b2e 0xee4480801b008e 0xc41883cf04ea) (w 0xe14228804911b2 0x24544888057118e 0x152428a850080d3 0xab2050c4df0362)) (q (w 0x24d437c8eab1bc2 0x20145dd873b0e7a 0x9d40108e0710d6 0x231c1c28451079e) (w 0x34ec3ad891500ae 0x365c03487d91b46 0x6c4888047113a 0x239c47a804911b2)))))) (q (q (q (q (q (w 0x378407c8e5e8153 0x24d475580af96ce 0x2a405084710e76 0x34ec3ad868d0f02) (w 0x1a43bb87d91b46 0xee43248901021a 0x23d447388051166 0x245402b88c710d6)) (q (w 0x20c40108e071b2e 0x11c44e801f0006 0x12446c801b1222 0x368c69d8e3680d3) (w 0x24d43e78eab0d12 0x1fc1f781a88143 0x10940ea8b570f8e 0x28439d8bbb08e2))) (q (q (w 0x213c51d840318b6 0x11c44e8069054a 0xc70388311222 0x231c02488d91b2e) (w 0x23d4473880500ae 0x84435803d0036 0x863e785688037 0x7643ae87d903c1)) (q (w 0x86010873b158a 0xf5a01ec5191a5d 0x1162023c5e7047a 0x11c48e404987ee) (w 0x133c26985ac80af 0x6c2d588fe80d3 0x13fc31980688153 0x12d43a5876f0f2a)))) (q (q (q (w 0x134426784cd00ba 0x37e556801a80d3 0x13342ba84911a41 0x11a088c4d3099e) (w 0x148c00d41558d02 0x44608888f68303 0x181a0cac1810ca5 0x137c4e0419f8152)) (q (w 0x1c4c3cc861c8377 0x144c0dd88f28383 0x171c32788f71566 0x133c266801f0c9a) (w 0x20b20e3c0a909a2 0x13447b81c7021e 0x23ec0cf88670152 0x67e29f801a8153))) (q (q (w 0x6a0e3c1ff0035 0x157400d41cf8a3a 0x7ae2a2801a83b3 0x6a0fbc1fd0035) (w 0x154400d41f983f2 0x7f62a6801a83f7 0x6a0ffc54f0035 0x154c00d42098aaa)) (q (w 0x86e2b2801a8423 0x6a110c55f0035 0x158400d42318a3e 0x816102801a849f) (w 0x6a134c5630035 0x152c00d426f8a82 0x7ce0f9801a850b 0x6a0f6c1ed0035))))) (q (q (q (q (w 0x80c00d4207840e 0xa462b8801a8407 0x6a152c5670035 0x15b400d42af8ad6) (w 0x6e2b7801a85db 0x38fa0cec5eb0339 0x7c09f42ef8c86 0x10e02186ec827f)) (q (w 0xd1a178c65908dd 0x1a0405042f78c8a 0x78634081e08143 0x19c218cc19f1379) (w 0x7ec5a5433d833e 0x103400188d48687 0x2a60548899067a 0x2a441680df11f5))) (q (q (w 0x133c26681ba8153 0x73c32741bb89a2 0xd861998058868f 0x2f615780bd0549) (w 0x39c03480df1059 0x181c670811080d3 0x189c2f38ac88223 0x133c26681bb0922)) (q (w 0x1d2054c0a911fa 0x13462a41bb839e 0x23cc32180a9054b 0x21c32780e7039e) (w 0x12ec25c808b0112 0x2a41a3807486e3 0x12e40458089010e 0x1a40dd40758976)))) (q (q (q (w 0x22c04480870c9e 0xa941b884bb0972 0x22c044808700ea 0x44443384bb0972) (w 0x35f2034c0e706e2 0x1a447d407584c2 0x21e0f9804a80d3 0x1422044c2611389)) (q (w 0x21f2045c1fb0462 0x39e41080a98006 0x3fc3e184151721 0x4460818003020e) (w 0x39a0ddc2d70095 0x33da088c1030222 0x10544ef42a5882a 0x39c07f81070f7a))) (q (q (w 0x6ea1b8c1030222 0x314a05dcc0b0176 0x127462241bb8702 0x2ec18343778f7a) (w 0x2b7a05dc1990612 0x22ac1ba84250dc2 0xa5c2c64309917e 0xc2404981d30096)) (q (w 0x2ec05281a500fa 0x17e417b826f0b0a 0x22ac09a83750232 0x10540c280db0fbe) (w 0xe0412a81031052 0x196426f84fb10c6 0x22fc46d82a511c2 0x3fc08387bd1476)))))))) (q (q (q (q (q (q (w 0x12c16b8e168127 0x2ee0cc81ed03ee 0xdd408c86e1077d 0x9d43ef88ab1cc6) (w 0x2940d282f5044a 0x160c1bb826f0176 0x61406d84fb0126 0x9540818829082a)) (q (w 0x1ef451d88bf0702 0x24e43180ff020e 0x3fc08381bb0f79 0x17e40cb40a591ae) (w 0x160c2c282230a62 0x1ef412a8415014a 0x9bc27280ff020e 0x9bc33888d7050a))) (q (q (w 0x14c2049c093082a 0xdc404940a5850a 0x24e08180e70222 0x1f7a05dc0971715) (w 0x48c13640e7881a 0xa4c56382c6820f 0x1a44aa41118d6e 0x65e0348a7a826b)) (q (w 0x2bda0ccc06915e5 0x1a43f141bb80d2 0x7b6034869483a7 0x2320fbc0690eb5) (w 0x1a4358408d80d2 0xa9603486b48447 0x1d6216bc0690d71 0x1a434642f580d2)))) (q (q (q (w 0xc26034875685ef 0x2ef21b8c0690979 0x1a45aa437780d2 0xe4e03489ac86f3) (w 0x10d20f3c06903cd 0x1a4617439f80d2 0x6d603481b48773 0x33ea1e6c0691885)) (q (w 0x1a451e43d780d2 0xfbe0348b8087cf 0x2bf2079c06901e5 0x1a46eb442980d2) (w 0x10d6034893c8857 0x170a21ec0691911 0x1a45f8444380d2 0xc2e034830a889f))) (q (q (w 0xcea0f0c06903c1 0x1a400b433b80d2 0xc4e0348312802f 0xa1a0a3c069028d) (w 0x1a4286428780d2 0x6b603481ac88b3 0x28202ac06900a9 0x1a401040a180d2)) (q (w 0x1a60918caa8043 0x118e26f851509e5 0x9e421880a303cd 0x256c61e8adf08c2) (w 0x7c1b783970e1a 0x79e20683ae8147 0x1d9213cc37d0c81 0x73c163439781d2))))) (q (q (q (q (w 0x11e410380988863 0x165204cc3f70a7a 0x24ec4a487d3150e 0x25c2230c6890e26) (w 0x103c39f446f8cb2 0xf541c3829e88eb 0x7cc103804a890b 0x123602c86768913)) (q (w 0x11e224ac4170679 0x7cc10386e50da2 0x109c5698ee28957 0x1c144ac44ad86ea) (w 0x11ec0e381f30e82 0x1c1225cc7df08f2 0x12ee23c847b03e6 0x1a25ec16d0869))) (q (q (w 0x11fa265cb49040e 0x100419e44cd8e0a 0x13462058702899f 0x19f2269c37d1415) (w 0xc8c1988b69049e 0x10c414e4323888e 0x67c33644dd8ba6 0x19ec06182ec89cf)) (q (w 0x42c091809489ff 0x42e0e78508812b 0xe243cf450783f6 0x3aac117450d870e) (w 0x14760c08654845f 0x249a0edc50d03b5 0x138421a450d81be 0x14e44de89288a3f)))) (q (q (q (w 0x148607584f90a66 0x20ec0018dbf11c5 0x148442c45238a1a 0xc47189410a46) (w 0x242a290c50d1076 0x249c1a386070a0a 0x1dc4286883b117a 0x249a290c4910a42)) (q (w 0x148448e852399c2 0x144c32789268a43 0x2b746c945218a42 0xd1c32685131216) (w 0x20ec32c89270c9e 0x149646888590a1a 0x334c68c84cb0971 0x238c290850d081a))) (q (q (w 0x128c01783ae8973 0x7240698d5b0f3e 0x13bc1e7828f144a 0xfd4567850d04e6) (w 0x1494290837d0876 0x18447184b91252 0x20ec001852111c6 0x7c58240618a1a)) (q (w 0x72619e892881a7 0x1f403f86dd0c05 0xfdc137817d0732 0x72632e81c880ff) (w 0x3d424c8edd1705 0x1e7c1358b0081eb 0x9ce4ed8b9500e2 0x1a921ccc2931b65)))))) (q (q (q (q (w 0x30b442143098612 0x1c1423c44999122 0x7ce00384cb03e6 0x4a251c5810b45) (w 0xd5c38c44b9851a 0x3af408281e68997 0x273c41e8ee10f62 0x71402541e7881a)) (q (w 0x14860fe82ae89df 0x1b5c36a83330185 0x12a061c6770cf6 0xb8c20e45258406) (w 0x1f3c11780168a4f 0x80c523804a802f 0x14f617185fa845f 0xb0c0a9c12102a5))) (q (q (w 0x1a8c102847e8a7f 0x18322a1cb490a83 0xa4c2e28541088e 0x150631e85430122) (w 0x4ac0ae80350025 0x8041c483870a82 0x172c49342018a86 0x3dc12645418c96)) (q (w 0x241c44588550a87 0x15022a2c8a31232 0x80610086c5088e 0x19c160865f0be9) (w 0x1a8c29f86a30402 0xaec37942018526 0xd7c0ed415382a6 0x24746c3888e83b7)))) (q (w 0xdc2d282bb914e 0xdac31e820103b6 0x1bcc15e835906fa 0x54c093815d01b6) (w 0xedc70503de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,532505),(2,1338767792904755849467804898082820),(3,869298094457823392),(6,4612172457770584793108),(7,114860497212369227316133908),(9,10872832132),(11,1032535084775046944822829359110),(12,59243748495756043683463301),(13,122060287901856),(14,8153857242430767013908),(15,974901),(16,2596457934226909525446454394724358),(18,129659803073003585993244677),(22,574463724540408509378176524391),(28,59546090631134039979999365),(30,12101528030949209743368),(31,529893651848868175432467521639),(32,631404735070269354675660832871),(33,163424407381515613989675089924),(34,4612077865683789471769),(35,576529478558588969),(36,106115422855321),(37,11678236816),(38,16711983206),(40,30528623941535274358702088),(41,13135613073080762204180),(42,59485346390754392483509385204353794082),(43,9371972880536625913897),(44,16040444007),(45,37782916814591226429079572),(47,9740061028098951421956),(48,17047134377),(49,465520165011050176149608300572),(52,824258248752439443),(53,92370050875529),(55,1139516820879155360),(56,1144013822027341973),(58,1031423831812808851),(59,4612082380278130425885),(60,69218235057809073017856133),(63,106115422855325),(65,824254399589310608),(66,9408960992109137420469),(67,106114550341776),(68,815244452360388652),(69,1148536116573946009),(70,1823983139865886726),(73,864790644794761260),(74,8449433037409784758374),(76,106115422879917),(78,17114316959),(80,1032479774131133088373145935878),(81,1764728109676409075428661418688518),(82,120960709181594),(83,4612140932570307395604),(84,105564659351577),(85,24482445096286304323436550),(86,195719848108068),(87,119997251088368065889583110),(90,7969817696441138856084),(93,97318323159199),(94,122060556402833),(97,1148539963656380560),(98,1148520721598849171),(101,130869245464505973024653331),(103,1531292598621413401),(105,1396146124611698710),(106,119989614136321549866778630),(107,111230473590450124854140973),(108,1535796200665292868),(110,16711630906),(111,2039961),(113,983017482207241834321506705414),(115,1139516820879220900),(118,2028404381750012643538557139468292),(121,6247232241761881723086555094056966),(122,107606942186586261694947333),(131,74960411403097873044242534),(133,1121518367436062918),(135,55528894308377),(136,1031424931324387430),(143,10256632915856673923090),(144,58337423097463289532391577),(146,57430728741762265953615975),(148,65289927142860925175013524),(150,1333121018059104294),(151,968374536876777616),(152,819742003801809042),(153,963857191877664914),(154,3166831053069703132748883200831401373210902534),(155,963870386419851410),(157,1387164214258737197),(159,4612127416274806808596),(161,1148520721599053990),(163,103064173140947517732757510),(166,17631460016741704888839048825183794398667223539720),(169,7121267464103435378825),(170,563005483121025065),(171,1477295582648778820),(172,1338767792904866543444695304945668),(173,140200283398310),(177,114860497212369227047215124),(183,463926290916220973),(184,68627115124944209421714900572740681747),(185,94905178124557991190765603),(187,4722929483404561260564),(192,16711884953),(197,8449464570304831619174),(198,1148524020469555381),(201,1387138925356883993),(202,16712007833),(203,19042721724462630468452358),(204,163424709612943488351884935172),(205,1062975417483559014),(206,195719848173613),(207,2072797),(211,9408979005957891088536),(213,235852022865940),(214,174245343241615820743776593765341340041222),(218,52174673558423494105301199908495392791),(219,128108406833255),(220,136905238552750),(221,3800475177329927176196),(224,1391672765245423664),(227,12953329821),(228,17047724220),(229,100616455266451),(231,16711885015),(233,119697676243873786583597085),(235,85837127659277656353087508),(236,14967087321),(237,628931877380084158135551688857),(239,8560181067393338253414),(240,7708107968794144530410048858595334),(241,1711438235534327853),(242,11806492703664235733037),(243,76471679349075051916099612),(244,6420228132309881241733),(245,16980353181),(246,1783450743219552262),(248,139654688612505),(249,106115490046121),(250,9408663734191557648521),(251,217710416461890),(252,10805813401),(253,17114587351),(254,2089183),(255,1826975),(256,869295344739098726),(257,10805780625),(258,12953329817),(259,12953329809),(260,17114587295),(261,139103590375597),(264,14967038111),(267,104465887043750),(268,963858841145106578),(269,14564335777),(272,14967054545),(273,1765436344710070278),(276,824258248483946628),(278,559605119375428575655932231843),(279,11678261401),(280,14564384921),(283,9408857408767146664038),(287,8412580083309285474341),(288,15385161086952324571177),(292,6752287546632903573640),(294,454911394140422164),(295,14967054497),(305,8560320680630114459781),(308,14832836769),(310,9150440845104250912870),(311,1810589),(313,9371977419874610094237),(316,124258908299445),(317,17046896705),(318,13208400238161615511593),(320,89467594975861187232997401),(322,1827031),(323,762603103538216402929588420612),(324,74959784150756118626443400),(326,92919941062758),(328,120960776274080),(329,100616656707686),(331,96218475946086),(332,100616522457190),(333,100617059360870),(334,9187509981885890887782),(335,783718705347706983),(336,819750800901554279),(338,1805968741356404742),(339,56219773541572457680789552),(340,16644243521),(341,824258248953725061),(343,122060556402848),(344,13135108700160677175348),(348,108208269226468290463522886),(349,76775202071569061988679700),(354,1044931881915957381),(355,1753287),(363,1841997538375368710),(370,9298280537558255640601),(372,8560320671284265689221),(374,122060556337312),(375,12618036868861905264722),(376,38690238400109409554808858),(378,216061149020226),(379,220459195531330),(381,1333091880732491801),(384,1387164214527172653),(386,1139516821147672745),(388,145692404842562),(389,7708107968794513469805570184945670),(390,1612353544966168646),(391,982944340645484518681075564548),(392,16980025501),(393,19646852498292229881921542),(396,16980123829),(400,102266461061291),(401,9408816864826165158055),(404,94019519832167),(412,136902083813440),(413,32039338422151393174601734),(414,2072764),(415,3726683703486131240980),(417,9408812373322172391577),(419,2040023),(421,1531274456746631173),(432,16040583271),(433,1333094629780037670),(436,15237276347500620619795),(440,222658218786882),(441,48383075459091),(443,56497869158017834566774926693795790864),(444,408356786424695808316473282158346184556548),(453,1148524020133904487),(454,169328482099229),(457,32039338422149743168847878),(459,238715522013962265),(460,869297544702009446),(463,19345137664821423367127046),(465,4612235513113170255901),(473,131403519107230),(476,32039744327097051387052036),(480,162730472685585),(486,163424709428498568361369796612),(491,3501320452976240419227020895364778458119012358),(493,1148524019999678624),(498,11585104749883287748634),(499,14610114065644726231046),(503,3726688201035088969732),(505,762647535842285814455130685465),(532,1697249090063535636489),(533,8782600301559042559174714501341190),(536,16711884999),(538,32039338422143145293692932),(540,3984960646214058295332),(542,1837537374759305261),(543,7010587004609315938448),(545,59153181363716072838296355213930446852),(550,102816619552937),(551,4575269962972861579292),(556,6896269359053664595687598647844870),(558,1031423831544315944),(560,316950432973871928406599704612),(561,186923151450132),(562,32642952709671524061315084),(563,576529478558588964),(567,4612172457768638652436),(570,106115154419869),(574,7121298993149721706653),(578,57430728746265865580888167),(579,77075773301490041740353689),(580,12953436321),(582,140202632134759),(586,16980025517),(588,869294787264938012),(591,6752323570481449033864),(593,1062977070777532518),(594,64684468149412624390660248),(595,1630311),(597,1148524020469440673),(598,4612149924927094841385),(604,761200156045508710),(605,106115624304809),(606,2150123604822501335320604474130436),(607,7121298999747059966103),(609,16040468583),(610,1891572323883548720),(611,9408708775686597681322),(613,869292046204280985),(614,869299193029853342),(615,16980074677),(616,1148524019999703197),(617,1148518522441425049),(622,1121522213511823462),(625,3800322043400073617449),(627,2072812),(631,105015038714000),(639,631416523536036798838045327534),(642,1540287703248461849),(643,1148554808607260870),(646,2080921),(654,136904566972569),(655,32039596721613766760906756),(656,140202498261152),(657,17047527593),(658,95668317438105),(659,7084401006900703100973),(660,846764701413179532),(661,316950432973880953747661856788),(669,1711438235534204957),(670,15906668589),(671,58337423097463289666633881),(673,3726634145196988989469),(674,74961813495273908235108388),(699,15385147555809255989268),(700,1711438235534057517),(703,1441220604597878829),(704,15369789542),(706,15235047526),(707,576529478558867476),(720,1328622920084013102),(724,16644759742),(730,131407277514854),(731,131407277252710),(732,454911394677366804),(733,812168458122246272192233013252),(734,1044928033289469991),(736,140203706032315),(738,1071980970490773606),(739,136904835899494),(740,128108473950310),(741,136904835407974),(743,136355080077415),(744,140203772993638),(745,136904567357542),(747,1121526064956604518),(748,15495746963707577983021),(752,486445391383552038),(771,16711491686),(775,463926292795039764),(780,463926292795146260),(786,140200685985894),(788,8449401512213265662054),(789,104465886896230),(804,140200283398294),(813,963856090151051292),(816,38690238463181247029641298),(818,963864886244073516),(826,1860053724232704050),(833,2028404381750012634529708617285636),(834,869298094457856160),(835,14499438098204019703812),(836,169328482099236),(840,136353804116071),(841,963870936511217766),(843,963875881360351296),(845,3481897),(847,11400664367030457630740),(848,3547417),(851,100616253915238),(852,9187509990681983909990),(854,57430913249740347497693287),(857,11806492703663564595232),(859,1031433178601300070),(862,14056968488198980911154),(866,855784546461098086),(868,68613218786218541195608166),(870,64684246666843660593889305),(871,5172269491178846826719908070834217),(872,140200686117008),(873,1711438235534573669),(875,140200551833744),(879,3547421),(882,106114751766686),(883,855787295844221085),(884,3252517),(885,139104060186811),(893,2531625),(895,3547433),(898,106114751733918),(900,3481901),(901,3547437),(904,4722929499896832999453),(907,3547445),(908,106114550341785),(910,3449143),(913,3547447),(914,3383611),(915,125906229436562),(920,1711436585126092892),(929,3547457),(930,1657456063102681136),(931,1139516820879122589),(932,1022574139561828382412160417814),(935,3984960646214125805590),(936,3481929),(937,3514697),(943,3481959),(947,3449173),(949,1031424932129742981),(951,3383639),(954,1333090231465050120),(957,109412279795844),(959,125908175700070),(965,3416421),(966,3449189),(970,3383655),(972,3481969),(973,3984951609874658394137),(975,139648849559684),(976,1026909785281298532),(977,38690238409138051903684656),(978,42041460233987767260366803636269056152),(983,3394597271413702696980),(986,1523770),(987,15237560108916392214578),(990,864780198695960640),(992,136350314676356),(993,729666712316706840),(999,3416445),(1000,1396149973036736550),(1005,169328750534681),(1007,103366375415972),(1011,846776247359053957),(1019,1116992224732946578),(1035,229252738228249),(1072,13134568224770857803817),(1079,3394597271413702696985),(1120,119997251088368065889673222),(1125,7969817686545936883848),(1178,3416373),(1180,1711438235534458939),(1181,3449141),(1183,864796144299327633),(1184,3416405),(1187,169328482099220),(1188,3481957),(1189,2924853),(1192,1116981778567078037),(1196,1026915284316102803),(1197,3383607),(1200,15168061587),(1204,169328750534676),(1205,3514709),(1207,1116992224263086229),(1210,1441222253865050129),(1212,1387137825644060713),(1216,1711438235534573597),(1218,127558718095523),(1219,2793781),(1225,11806492703663296061465),(1231,13135468948546837192740),(1235,9335016377732713341080),(1236,115154538146259425812856854),(1237,9298190461722250543268),(1239,125908175700131),(1243,17047691288),(1245,7047412931614827815060),(1246,139102986444981),(1247,1026909235994984512),(1249,74959378268336154930716808),(1251,38689352762739087250989101),(1255,103366240968851),(1256,1711436586065690653),(1260,139103590424749),(1261,125906699329699),(1263,103366241099939),(1266,163281033789465),(1267,100616656674966),(1270,1031430429688086701),(1271,869295345141883030),(1273,30528992813381748808515604),(1276,38690238463185095924400196),(1277,100617461989397),(1278,1711438235534327867),(1279,1711436582240083997),(1281,13135613059886018568212),(1284,125355868856364),(1289,139100369035427),(1290,5030582332148796657468059751227538),(1291,139102986444973),(1295,8707705475438841536675),(1296,3726638664740071948293),(1297,7010586999660775391376),(1298,106115422937238),(1299,1044931881915932808),(1303,139102986444957),(1304,139102986346653),(1308,139102986395805),(1309,102815948365981),(1311,1441222253865263151),(1314,1387141124380196884),(1315,10805829785),(1319,11585104753182225391642),(1321,855787295844180131),(1322,316950432383413983513506349088),(1324,196266382737444),(1325,3726481021160390950932),(1329,7969961814379738636420),(1332,169328750534692),(1334,140202632290487),(1338,255042247670868609510366560278),(1343,106115422920868),(1344,869299193029795985),(1351,38690238400111058822291504),(1354,562985691509088301),(1356,968374537145335961),(1357,1387141124380270633),(1361,3514649),(1362,11437512782895236112425),(1365,968378385771675801),(1368,1261030437799796756),(1369,16711868569),(1370,454911394811650068),(1372,1603338098971156525),(1373,195720318328868),(1375,195720318345317),(1378,11806492703664504168489),(1380,32644723813299024409706564),(1386,855784545655709849),(1387,1603350193599430724),(1397,37783433354950490037305364),(1399,576529479968268324),(1405,486444291670597652),(1411,26598323611591230288461832),(1417,3394597271413300019220),(1418,118761685827734),(1420,84628054247692739853574152),(1421,61147084221944954860115995012903403526),(1423,66497856896837421186056339),(1424,68311208692245968312369315),(1426,12618104419557713690646),(1428,702645108310474773),(1429,1387138925357015081),(1430,1026913077574344741),(1435,999917878961709203),(1437,9408708775136103604384),(1438,1026913082406707240),(1439,11437445230550093045801),(1442,1657456068538499120),(1443,9408663734191557648528),(1444,106115691372688),(1445,8191327264457341984921),(1446,38690238463176298958831636),(1454,8449410519962276364451),(1456,140203706007647),(1457,7121204412059384684677),(1461,11400664367030457794580),(1464,62870636635070970534658181),(1468,2398342472200383283220),(1470,1117018613012013202),(1475,49849214274198931265674694322282496021),(1476,10920927381589718278152),(1479,195719848108073),(1480,103366241132707),(1482,103366241001619),(1483,17114194087),(1488,38690238463185092702781476),(1491,734172511370125458),(1496,139103590645933),(1499,17114316895),(1501,1441222253865320489),(1506,11806492703664705478697),(1512,169328347856921),(1517,815249400096039045),(1521,963857191877664917),(1522,7896030720147173081237),(1523,9297974253752610160668),(1529,1531272257321148436),(1531,107606942186564821218172948),(1534,35666780080896968118288404),(1536,1391638675888308249),(1539,38688024543115987095158816),(1546,103366375415956),(1547,1139514621720789020),(1549,2251535652839837332216208691347460),(1550,1333091880732508165),(1553,107606942218116410043301908),(1554,1603340847750127651),(1557,105564659392553),(1561,84628054184644544429195281),(1563,1148524020133937302),(1564,1148524020133961894),(1567,732949363068065809792615391240),(1573,140200484675759),(1575,186923755429908),(1577,15168364722),(1580,8449478081104518152220),(1584,869298635421351964),(1591,15385039469417393758213),(1595,463918594066292761),(1597,1603340848153272388),(1598,84628054148616846921859080),(1599,792376530542399082087926087711),(1600,1711438235534057501),(1602,8338788606713825362083),(1603,1715922041469288516),(1605,15168086163),(1607,1531274456679522324),(1608,136351590015108),(1609,6752301060730723270792),(1610,100617461989524),(1615,779215655408902277),(1617,1044928033423917201),(1619,13135225789351465885749),(1626,37783433354955438108115012),(1627,26307452958),(1628,26599393603808450243100680),(1638,50583440891923),(1645,972865490711134341),(1648,16711983273),(1649,495452589698367510),(1650,1531279404146532377),(1653,188023401332823),(1654,1613973),(1655,32644723813301223969931332),(1656,195719982784548),(1659,16980082845),(1660,1607811458002092057),(1662,238717171549937689),(1663,869298093518225553),(1664,279253417023709206),(1665,1139538814198841509),(1669,186926976770135),(1671,815246651317002393),(1681,12618104422856315822150),(1682,13208400242012121128998),(1693,208915800236139),(1696,869295345544437908),(1702,4722929499896967241757),(1703,4722929483406507417625),(1715,1044930232648343685),(1716,4722929499900188860452),(1718,1148518522240229545),(1719,77076917049169904617586839),(1725,11363649242107862163476),(1726,99516809420947),(1728,74960411421128766241579052),(1730,463926292795072537),(1731,3800484171886946000916),(1732,2924887),(1737,37783433354948290946506777),(1740,140203705983159),(1743,100617260679327),(1745,208915800236109),(1748,463926290647785517),(1751,15975497387372452298788),(1752,140200014782623),(1753,106115422937254),(1754,1531279404549423124),(1757,136351724232836),(1758,13577380159482920968209),(1761,534854781218009700555769921681),(1762,38690238368600704434978861),(1763,815249400431583365),(1766,7969682547217141522468),(1776,119988322805682997972582406),(1777,4722929499899114528788),(1778,1117018613817319570),(1780,169328482099225),(1782,37782916774040687840886804),(1783,4612235513113439043629),(1784,8449455562006669320340),(1785,11363649245406598373396),(1789,103366643851412),(1797,138555109965933),(1799,136349642825749),(1800,139650862686333),(1805,124830962640911667932078121),(1807,1026904284635504661),(1809,130303470641315),(1813,65289041676625739242455173),(1814,8052849493102201698138316947390470),(1815,1855533629917773892),(1816,1387137825308483604),(1818,7933050311282644942999),(1820,9150409318807816732700),(1830,3984960646213722873881),(1833,4722929499900658679856),(1834,8412489945887474524185),(1836,16980353052),(1840,17114521790),(1851,1333091880732508185),(1854,125906632220845),(1857,11400574281844173340708),(1859,9298185902037932515353),(1866,999920077649633427),(1871,139654957080604),(1876,292180448849430001262786674696),(1877,20669964307),(1879,13134644785966536564804),(1887,1116992224464355368),(1890,9150431836807632273561),(1891,9335169493522370109593),(1892,1116992225001382034),(1901,9335169491871423954988),(1905,1441220604597878825),(1906,11806492703663296061457),(1914,9150409312211687325828),(1916,13134568224770857787428),(1919,169328347742237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c0f7c09d0e09 0x11fa0edc705088a 0x76c1618121078a 0x232c38241db82a6) (w 0x2d1c2238a80857b 0xaf423f41db83b6 0x4862658120857b 0x49c1e58a810095)) (q (w 0x1c142398ad4878b 0x1e09080070a7e 0x1e003828f0789 0x1c0b28181124d) (w 0x1e0a9812103b6 0xf52090c23102c9 0x1c15b80671692 0x36ec61b892682a7))) (q (q (w 0x54c0ae80350302 0x59400389ef0e32 0x76e4f7871902a6 0x193c3e082530b9d) (w 0xd40ed81230402 0xaf41e582c9000e 0x59c0ed81270e0a 0x19446dd843e856f)) (q (w 0xac03382c11692 0x81415b402b800e 0x3624678402b8056 0xaa15bc4a1164a) (w 0xadc48c42bd8302 0xaf4483869116fa 0x434091802b0a26 0x1c113820103b6)))) (q (q (q (w 0x54c38c8120800f 0x1e003812b13de 0x361a015c447124d 0x329c453412186de) (w 0x76e101815c82a7 0xaaa100c3531925 0xc845ae42b7820a 0xb061188342857b)) (q (w 0x241a164c20302c9 0x19644fc432181be 0xd0e2ba86810bce 0x38ac0e2828f0a49) (w 0x8441018a22838b 0x8c4531850b19b6 0xc840958aab0c7e 0x4ac0e28cda86a7))) (q (q (w 0x716190823106a6 0x2d2a164c0670591 0xb2402581d1094e 0x298c54c828f0526) (w 0xc840958231038a 0x18c41f141c586a6 0x18b41f041d187ba 0x5ac1c943538c6a)) (q (w 0xf2e17a8cb6878b 0x359a1eec0df1145 0x193c00983e38b9e 0xb24091808f0492) (w 0xa4c64f8012887f 0x48c0478249087e 0xc2402f443f8592 0x1d2c3b184b517e6))))) (q (q (q (q (w 0x1804060874909aa 0x5403d84a10a2a 0x23b43e084df19c6 0xb0c16582750b9a) (w 0x36c21f825d012a 0xb240b3810d0246 0x7c0e281390546 0x9241ad809b07ba)) (q (w 0x122c0ab405f811e 0x1f0403d80190182 0x9241ad812302a2 0x32a00cc513011e) (w 0x2fcc24981bb097a 0x36c3da885509ea 0x640ae86491386 0x1d7c2d886350afa))) (q (q (w 0x1dcc300874b0ec6 0x2c9467187490eee 0x23b4289808f0492 0x71425084df1022) (w 0xd6c12e82c304ea 0x14e45d889248033 0x412540958a66 0x7b436386e9023e)) (q (w 0x29142be8605054a 0x1e5438b85b10b66 0x118c0de87630eda 0x1ed442a809517fa) (w 0x57432489c301b6 0xb0c13a8019021a 0xec4151858904ba 0x26c171801f0272)))) (q (q (q (w 0x144c047824906b6 0x71425089271022 0x36c30c40018302 0x48c0e5815d04ea) (w 0x41f189190f82 0x6040478249038a 0xa4c0e582888003 0xf7402f81810002)) (q (w 0xf5411b80828003 0x13ec5a386d70c7a 0x1f0200cc293038a 0x924100825b01be) (w 0x17e09181270096 0x249c36b809d1445 0x402f81650302 0x1b5c0e5879e8003))) (q (q (w 0xa3c124805f1446 0x291c025820104b6 0x1432000c0010406 0xdf405a405f89a6) (w 0x7f40cf82ec812b 0xa2c1448b46813b 0x205ac011070e 0x25bc15540cb80ca)) (q (w 0x2d2065c7c10196 0x2d6493838703ea 0x19c0ae80fd0001 0x32c1c48123168e) (w 0x2d1a000c0b5124e 0x249c1c480cb8406 0x8ba07ec8710002 0x1f04032825b0402)))))) (q (q (q (q (q (w 0x21c405a800101fa 0x118c29985208003 0x43459287711282 0x128427d86910592) (w 0x249205ac5150406 0x3f629985390ce2 0xd4c302830f03d9 0x16c42d981bd0afa)) (q (w 0x1d8c39287950e92 0x3f426f84f317fa 0x1ed420e842504ea 0x54432483d107a6) (w 0x254442a8515016a 0x204447680db020a 0x540058007124e 0x128427d86910136))) (q (q (w 0x2cc04e411f838a 0x14e424589250076 0x137c07b846309ea 0x16ec26b8308813b) (w 0x215403c848b0962 0x23b455c8919013a 0x1e6250801510e2 0x1d7c1868dc707ba)) (q (w 0x1dcc4a0878b0ea2 0x144c0868b250ee2 0x4e408f816702ba 0x1a44032888b124e) (w 0x40e284a109f6 0x1e204ec20310e2 0x1e2c3a8875f061a 0x2c943b887731282)))) (q (q (q (w 0x19409c810d02a2 0x128427d869110e2 0x123203cc5150406 0x36c07e8bfd0a8e) (w 0x7a40ae8855083a 0x13ec3488065124e 0x14541c280070942 0x2d208fc37d038a)) (q (w 0x47c03c816701b6 0x1944458927038a 0xf7410180910002 0x1e6438809d06fa) (w 0xec1ee80db0b71 0x2464058849b056e 0x1e414986b70586 0x416380651116))) (q (q (w 0x1e643881c509f6 0x107407e8bb717f9 0x2c06d895110aa 0x128427d86910dae) (w 0x71428a83850032 0x1c4938b4706fa 0x17ac2de85e0813b 0x57205ac9190b9e)) (q (w 0xa3c1e4804b1b62 0x312c1b240fd968e 0x19404e80fd0586 0x1e400389270dae) (w 0x8b203cc00110e2 0x3bd40a1409d8b0a 0x3f66dd8927018a 0x2d208fcd7d0f81))))) (q (q (q (q (w 0x36ec5a380670b12 0x2d60e2888b124e 0x249c14582bd090d 0x2d448c80fd1b76) (w 0x2d3428982c8816b 0x137c34086590a72 0x49c19e8924824f 0x215420e80f7024f)) (q (w 0x47c09183dd1386 0x19c0e280b50f82 0x1ed44938dbb168e 0x2d600388df01fa) (w 0xa4c0e5809d0f81 0x36ec6b680fd016a 0x4438892700f2 0x7ac711866c80f3))) (q (q (w 0x394a04ec2270a8a 0x249205ac6810cb2 0x1ed41a480b5013a 0x222c48c85eb11be) (w 0x71427d85c50bfe 0x1c10e828b16fa 0x144c2f5874e813b 0x2d41018166816b)) (q (w 0x43404e812101b6 0x19c3da81c513ce 0x24641ee8927168e 0x249a04ec88b16fa) (w 0x132422740cb8196 0xb9c17584f105a6 0x107c385896b0cba 0x61429487930f22)))) (q (q (q (w 0x151426f8abb0922 0xd406581670a26 0x17ac04e87c10062 0x23b475f8b7d1232) (w 0x89c1a481c509f6 0x444587b500f2 0x237c4938b4700ce 0x76a04ec871000e)) (q (w 0x242c4827112de 0x49a004c0110246 0x1074101815d01b6 0x2154004891904c2) (w 0x27400881231386 0x249c0e28b4700ce 0x1c46f87b500f2 0x1312004c00110e2))) (q (q (w 0x17fc5b8878d09aa 0x77c2e282bf033a 0x4341e483c7016a 0x80c0ae8167058e) (w 0x18f41a481c509f6 0x1c46f837d07ba 0x36ec01a803100ca 0xe245be89190bd6)) (q (w 0x10e407280428063 0x1c2c17382cf05a2 0x6455c81210f26 0x5448c85eb0062) (w 0xe246dd83dd16fa 0x23b43da800906fa 0xd2449381c50762 0x222c438800711be))))))) (q (q (q (q (q (q (w 0x2603c82270002 0xa4c48c85eb0871 0x3140a18b7d04ea 0x1e41138009070a) (w 0x222c4388927038a 0xac1e740018002 0xa4c64f8dbb0013 0x11fc2d482188033)) (q (w 0x2d2436283d50712 0x6614983590032 0xdbc1218e0f14b5 0x25ac4a48c228063) (w 0x1b12021c7150e26 0xc4451837d0056 0x6444583990f6a 0x328a00cc00110e2))) (q (q (w 0x17240888b4916fa 0x2462015c2930316 0x21c4000802b0032 0xae00188de8033) (w 0x6600088370032 0xc646f80010551 0xc41ab838b124d 0xe8a03cc01910e2)) (q (w 0x30e4493409d8a36 0x81c23f40b58062 0x36ec5be8b62818b 0x75423f40cb8712) (w 0x199c3ec86a1028a 0xb0c2d3804f0bb6 0x249432c85cf16fa 0x18f41ea810d033e)))) (q (q (q (w 0xe416283850f6a 0x146c1c483871b76 0x3f629988371c1e 0x89c2ba849113e5) (w 0xdac0658b631232 0x103c0d440cb9b76 0x44629c8855038e 0x11dc2ff82f30669)) (q (w 0x4bc10781d50b5e 0x1e544838683028a 0x18cc26f84e11546 0x199c57587d70f9a) (w 0x249432c81111bda 0x2044476888b0bee 0xf540868015003e 0x9c014804f0b12))) (q (q (w 0x2df42d385db0586 0x2d2407e85cf0c7a 0xb1441b851b0196 0x470783850f6a) (w 0xe400c80b51146 0xc41c483871b76 0x292013c87100f2 0x11fc0e182190306)) (q (w 0xb8c2fe81f30826 0x173c5be85a7004e 0x32c5a483d501fa 0xe1c6dd82c50072) (w 0x18f431f8389070a 0x21c401880790032 0x2d445180011c1e 0x11fa004c0310012))))) (q (q (q (q (w 0x111c00cc0c5010e 0xc4004828f124e 0x1922004c87100f2 0x181c44540279ade) (w 0x208406f888a8063 0x13e327888a8073 0xbbc17a8117196d 0x1e628c84a10a06)) (q (w 0x1aa2043c0a90071 0x29615184fb18ee 0x71c24083370299 0x36c075883f18c2) (w 0x21dc26f81191972 0x31840318d408153 0x1cc2031c877107e 0x3ac3b38afb0fa6))) (q (q (w 0x1a4c03180cf0a72 0x2a443c864d036e 0x4e4151805d021e 0x220c28980870072) (w 0x179c4458a09039e 0x318460a4063910e 0x393406d80eb10ee 0xe430380b58c1e)) (q (w 0x73c44184df010e 0x51c67240c59116 0x4643a786068197 0x18c42d80c510f2) (w 0x144c01c88870bce 0x18e44581cf1106 0x38b2062c88b19c2 0x14d419d81f70d36)))) (q (q (q (w 0x25a4589857b0e26 0x289443d836f027e 0x3aa408681170226 0x137c43f87e901e2) (w 0x29b444740fd8c86 0x14e40758bfd0a8e 0x21e407e887718b2 0x31442d805d18ee)) (q (w 0x18c02686430942 0xe428981cf1106 0x222c327888b010e 0x216c670888680c7) (w 0xe408c8c770e9e 0x13c0e788830a26 0xdda062c5db1116 0x2a8c4b5830d04fa))) (q (q (w 0x77438687150f2a 0x2c1c5e88537022e 0xdbc41f87af1d52 0x19c443b841301e2) (w 0x216c0cf80e700ba 0x19942898ce10b3e 0x193444184df0942 0x18c44689a710f6)) (q (w 0x4e40628879010e 0x222c02781cf0072 0x3f405a888681fb 0x21c01c80c510f2) (w 0x13c0e7888309be 0x21da05ac5db1116 0x19b4206853310de 0x2d4375887b0cde)))))) (q (q (q (q (q (w 0x144c0e7888309be 0x22340438039009e 0x395205ac88b00c6 0x323c44181cf0ba6) (w 0xdbc5e8871512d6 0x1034299887701e2 0x216c01c866f0cda 0x1bac43d80b50062)) (q (w 0x222c031888d010e 0x21e41be87a4818b 0x21dc4de80a903d6 0x4e44438a09021e) (w 0xc442d803900ba 0x18c4468087016a 0x220c28980c50bb6 0x134445804f039e))) (q (q (w 0x39a018c88b016a 0x34a01cc40d1a06 0x7f433d404f84fe 0x21e18d819680c7) (w 0x14ec4608d3b03ed 0x2d60fe8a6c8153 0x66a062c4bf08f1 0x3abc22140898112)) (q (w 0xa1a069c63309c2 0xeb207ecda31a76 0x16044d541118e4e 0x28fc21780f28227) (w 0x1c5c3a1842b12ea 0x45e21783bc81e7 0x188a08fc3cd077d 0x2445c412189b2)))) (q (q (q (w 0x4be2fb84e6824f 0x50e1fb8411119d 0x1c120a2c1531239 0x53623d84810896) (w 0x207442680f10c1d 0xc20a8c181039e 0x17ac33781538822 0x54432741578bb6)) (q (w 0x215442888410c0e 0x146c08c874e82a3 0xd1c0f9884d1086 0x117c60b88510bb6) (w 0xa8c0f3881d0c0e 0x215422f8c170cde 0xed410a80548307 0x1d3c3db879509ae))) (q (q (w 0x145426f87891592 0x12842f08491157e 0x181c42685750cb6 0x215c2f38659068e) (w 0x214442a81510306 0x11e202ac2a31092 0x53438c844906ae 0x54636b83ce829b)) (q (w 0x67c0c1c53d0cd9 0x13c406c86608317 0x36628a84df0922 0x21020ddc3f70061) (w 0xc20e1c0eb145e 0x21745c781cb942e 0x183c3b486071292 0x144c45281c31b6a))))) (q (q (q (q (w 0x226c26f81811046 0x22940cf864f039e 0x37c00188228387 0x22520e1c1c3112a) (w 0x121461b41db8006 0x151c26a82ec83bb 0x1dbc3a98501096e 0x14d422187890f22)) (q (w 0x124426f84f10a66 0x136431a811e83bf 0x52c25b8ad70366 0x1a843a889490a02) (w 0x1d8c3b687690ede 0x3ac42081c703be 0x17465c80ef01c2 0x46426f88970fda))) (q (q (w 0xa7444f84910c8e 0x10c4289860710ba 0x76c0e7889b0762 0x33843c582b0823f) (w 0x31dc282885d0ee2 0x47e0e7889b023e 0xec467080a510b9 0x38429a83ee8297)) (q (w 0x313c2788ad701de 0x124426f89410f16 0x3bc38d811e81df 0x1fb40a5889f0386) (w 0x47e0e7889b0a26 0x76c08f80b51121 0xae4675411f8c9e 0x190c250876f0f2a)))) (q (q (q (w 0x47c06f88228297 0x31bc06984f0823f 0x146c24889410f16 0x47e08f88a681a7) (w 0x228a037c06f0061 0x7bc00c41b3823e 0x76e2bd85d88387 0xc20efc3391051)) (q (w 0xc41741e784ba 0x7be2c2801283d3 0x3aa20fac0031065 0x37941d742018a2e) (w 0x83e2f78ba08407 0x7be3e081ef1641 0xc210ac2e30bf9 0x99c01842199426))) (q (q (w 0x176c2f785a7043b 0x2afc0a58788845b 0x90c2a1881c846f 0x26f433888230826) (w 0x67c32781cf105e 0xf2a0e5c19f0396 0x33ac0ed8503037a 0x137c415804d0942)) (q (w 0x1cc386893b0ede 0x207c11a84650736 0x20bc28985db19c2 0x3dc2088031039e) (w 0x193c00f8413103a 0x209c206882306de 0x72c419833d07f6 0x138c40f407389ce)))))))) (q (q (q (q (q (q (q (w 0x69c2e385cd104a 0x20ec19e841d0c9a 0xe3c17180731052 0x69c2dc8832834f) (w 0x69e27d818501ee 0x6f60ce894b0601 0x19ec33b83330371 0x209c0de883303fa)) (q (w 0x69c40e81eb1472 0x1642e941a79076 0x4ec41240598666 0x1e4c3da871708a2) (w 0x164419819d037a 0x73c0fd8e610cee 0x16641d81a7105e 0x2e1a0d3c575046d))) (q (q (w 0x25ac27885331462 0x9343c987910e16 0x181c40f8239171e 0x20bc26f8515034e) (w 0x20cc24885eb068e 0x1cc41483491076 0xfa0dcc0591046 0x16641d58961174e)) (q (w 0x73c273837d0b3e 0xcf420c864d0c9e 0x128436741cb809a 0x73471a41db8a2a) (w 0x7ec73085070a1e 0x109c0ed882f039e 0x129c0e5882506ea 0x100440f8827009a)))) (q (q (q (w 0x208c0dc833d19c2 0x1cc414883b00b2 0x1ce097803080b3 0x101419e412f80b2) (w 0x1eba0dcc0590062 0x72e29981eb1652 0x207407b804312d1 0x19b433885db0836)) (q (w 0x209c02c80310396 0x137c24885130372 0x4bc41981cf105e 0x6e624a8030825f) (w 0xccc277405980b2 0x19ec33b82af017a 0x208c097819f03fa 0x16641b883b00b2))) (q (q (w 0xc2097c285055d 0x87c14f41cb882e 0x56c6cc80270662 0x56e1c08df0804f) (w 0x2a20e6c0591071 0x2ec00c40a98f9e 0x59a00cc0970896 0x143a04bc165019a)) (q (w 0x1b9423e40cd894e 0x76e74f8a2e82cb 0xc20f5c2ff0061 0x17c428f41fb85b2) (w 0xdbc4e887b70bc6 0x8cc123801f0cb2 0x87e3b387d30ec6 0x87e10f858b13a1))))) (q (q (q (q (w 0x60411bc4db0035 0x1f4c10f8a448493 0x13e43b687670e2e 0x1b2210fc6590a72) (w 0x136c176424b8c7a 0x97650f803084b7 0x70a024c0490061 0x38458c42718c4a)) (q (w 0xa1e14d848881c3 0x36cc51283f50189 0x99c4fd42898876 0xf6432c84211bc6) (w 0xa2e204803084cf 0xc2147c4150061 0x103c01842938806 0xa761ae80308537))) (q (q (w 0xc212cc2590061 0x954018426584ca 0xa7e1fe803084ab 0x108a152c5f70061) (w 0xb8c21042ab85c6 0xade18180308563 0xb7a15cc3070061 0xb8c16e42bd85c6)) (q (w 0xb161ac8030857f 0xc2163c41b0061 0xbe401842d985b6 0xb7617e803085b7) (w 0xc216fc3550061 0x1f4018407b80f6 0xbbe59d803080fb 0x30aa179c6e50061)))) (q (q (q (w 0x27b401842f585c6 0xbf61ed803085f3 0xc217fc6850061 0x294c018430393b2) (w 0xc2651d8030860f 0xc2187cec70061 0x39f401843319a1e 0xcee7648030866b)) (q (w 0xc21a9ca150061 0xb8c11f420b8416 0xa061718280847f 0xc21aac2e312b1) (w 0x1f9c01843579722 0x2ee17180ba86b3 0xc21adc4750061 0xb8c15d40998132))) (q (q (w 0x1fe03f80308577 0x5121aec4ab0061 0xb8c089414585c6 0x50e0a180308227) (w 0x620f7c1ef0061 0x594018401985c6 0x193c0c0827a8063 0xe0c132879e82cb)) (q (w 0xb8e1ab83a9075e 0x29408c80511239 0x14602e84df117a 0xbfc01f828717c9) (w 0xb8c06d805106fa 0x60448583571076 0x193c1a3828b0a26 0x59403088e310ea)))))) (q (q (q (q (q (w 0xa1e248833e80a3 0xb8e41c82e517cd 0xa2c17ec35d05f9 0x364c42342ff80a2) (w 0x236a19fc00311ae 0x3bc36541f583ea 0x1fe446b88631562 0x179c57540ef8006)) (q (w 0x137c14385390c5a 0x3bc143c82f103a 0x89c06d809305c6 0xbfc10e81f504b2) (w 0x30c04884fe81df 0x9a460a8dfb0123 0x30e327821b049e 0x1f7c1d3837f0121))) (q (q (w 0x86c33880c301de 0xbfc0ea8269049e 0x73c28983570c9a 0x246028864f0302) (w 0x30e195832503d5 0x19e4193832d03d5 0x1a0441440c38186 0x7d2077c33f1ca6)) (q (w 0xcdc07785e7045a 0x12c33c80c10bfe 0x144c110820908b6 0xd9c26186068183) (w 0x19dc49f82e103d6 0xb8c32c80c10cf6 0x2440e783570c9a 0xdfc3da863d0fbe)))) (q (q (q (w 0xbc0618029006e 0xbfc04983830212 0xe9c1d7864f0302 0x33a017c1b900a2) (w 0x2e543c8884712d6 0x23843de85e71576 0xa1a01bc00311ae 0xe0c5ca83a901b6)) (q (w 0x6e401b87c31072 0x89c10e826503ea 0x144c0e78181005e 0xbe17f864f06ae) (w 0x31ec29a80e10869 0x34c6378aa3184a 0x146c37b86fd0f16 0x36201bc49100ba))) (q (q (w 0x20e402681f50d02 0x52c71740918006 0x24e26f85750922 0x1a0425682671049) (w 0x24c4198ce1103e 0x144c0e7882f0122 0x20e440e85390c9e 0xa3c0e582ff0006)) (q (w 0x37c017829f0f6a 0x174431405180a2 0x175c6708751007a 0x236c3b48613043a) (w 0x176c2f380cf1bc6 0x144c0e7833f11ae 0x1ed40e588e10cb2 0xa3c42380eb053e))))) (q (q (q (q (w 0xbfc02881df005e 0x2c415c402f8c9e 0x1b3440e405184ba 0xdfc14f83a68123) (w 0x441c481248127 0x30e22381dc8183 0x32a069c0f7043d 0x3732065c51909be)) (q (w 0xc41c40ef8302 0x9e04280268213 0x181a042c11d022d 0x313c3b1876f0a0a) (w 0x242443988bb01d6 0x18dc72641179072 0x124412185f313e6 0x28a092c0f10aea))) (q (q (w 0x3be46bd40a381e2 0x1db43b487171292 0x35ea0a5c2430be6 0x339431b86331d06) (w 0x124407882430296 0xb5c21e414b8be6 0x22f463b88748373 0x13e44c38de883bb)) (q (w 0x234210dc0f10a72 0xe744b4823500fe 0x254458f835280ff 0x17ac0d342218612) (w 0x1704193884d0132 0x11040e182711cc2 0x214402a884510b2 0xb1404c405599c2)))) (q (q (q (w 0xc06f881c8133 0x7b202ac055108e 0xccc11741a781aa 0xf545cb80c28387) (w 0x12847548447021a 0x73c42686cd01e2 0x20f402e8513003e 0x216432780c380aa)) (q (w 0x211a116c81d009a 0x37c40e822d0006 0x20f4087881c845b 0x8b442880df00aa) (w 0x1bdc3c58b8e845b 0x20f4116811f005e 0x207402e8b8900aa 0x47c017834501be))) (q (q (w 0x97602a883d045a 0x37408689a90af1 0x137c25080270082 0x73c048884d0cb6) (w 0x216406f864f0a26 0x47c0178055107a 0xc8c0604027845a 0x10461c84470266)) (q (w 0x6432780df0122 0x1a044238859068e 0xbc02a883d004e 0x2144026822d023e) (w 0xbec40e401984ba 0x2b43c986ff068a 0x134428802f0472 0x9e06f8055107a))))))) (q (q (q (q (q (q (w 0x47c08781811039 0x1343278851004e 0x47a013c055107a 0xc42380390186) (w 0x73c0db881d0122 0x20f4326864f0302 0x9c00c885700aa 0xcbc150401990b2)) (q (w 0x9e40688726804f 0x1062c080e7182a 0x156082806502cd 0x368c69d80af03ed) (w 0x82417940919d56 0x1104244867b05de 0x128a056c4c703f6 0xe044d740af842a))) (q (q (w 0x36cc19483ea8183 0x2152061c3850876 0x6dc14c40198032 0x350413984a500e2) (w 0x19646c980190816 0x144c06e883b1216 0x193414480df068e 0xbc2f780610c9e)) (q (w 0x8e467c8b8e80e3 0xbc0308875068a 0x1c449440d1924e 0x13448581dd0072) (w 0x18447183470c9a 0x4e4068891d04f6 0xe649389b7124e 0x62030c1c70031)))) (q (q (q (w 0x24d405440718622 0x3460c0883a8153 0x3741b786590e21 0xe4453804d0186) (w 0x59447140c38546 0x24a449380c301cf 0x3dc02d40c38392 0x30c02b405b8a72)) (q (w 0xe445381c91252 0xe402388a680af 0xe407b88a6808f 0x186c18f83e68187) (w 0xd345dd84711182 0x38c40dd80dc820b 0x30c08288e302ee 0x1f543a187170f32))) (q (q (w 0x23c440c86690fb2 0x22f402b8039114e 0x2343994105924e 0xc5c0d8809f086e) (w 0xf941f0818f0322 0x291411d822b097a 0x30c39287170dbe 0x19644fe87cd0fb2)) (q (w 0x238c0dd80dd06de 0x22f402b88f11032 0x17b42f78039114e 0x16ca046c9270bbe) (w 0x174c15986210952 0x65c0f8831b063e 0x11c44c981b11076 0x1bdc3d68ee51776))))) (q (q (q (q (w 0x84054873b0f2e 0x2064082808d069a 0xe4453801f11e2 0x14e44938047123a) (w 0x11e0b289268043 0x23601c8397114d 0x238c0a9864f01a2 0x15c0108929008e)) (q (w 0x29a2010c8bd124e 0xd1467e40579bc2 0x229c06f883b06b6 0x8400c88bd0072) (w 0x242010c92711c6 0x196410740918f9e 0x11c01040c386de 0x346286883a8043))) (q (q (w 0x300403f40dd811a 0xd1401c88a7046a 0x69429682ec80ff 0x3c403f88e2820b) (w 0x20ec02380dd0032 0x11e01c88a70a1a 0x193c03782690ce1 0x11c037c0e702a6)) (q (w 0x242c26f87ae80ff 0xe44538513039e 0x6ec0628a2481bb 0x3744688db30876) (w 0x6407b85390c9e 0x1fc4948e1106b6 0x249c0238039114e 0x2472010c8bd0042)))) (q (q (q (w 0x249c67080990296 0xe445380071076 0x24a40108875117a 0x22023c9291c22) (w 0xc14471807f82ca 0x8443a88bd008e 0x8403f88bc808f 0x338415d860680ff)) (q (w 0x54c02388d106de 0x1d1c00c80e903e6 0x1c41d8039114e 0x8443a807f11c6) (w 0x6203fc927117a 0x3c428d835b043e 0x1c248883b024a 0x3384708891d0c0e))) (q (q (w 0x234403f89290012 0x229c4788819008e 0x8443a88bd0072 0x179c078852a808f) (w 0x11c670891d0c0e 0x8443a8039114e 0x15d457d407f9252 0x24742f381c50b96)) (q (w 0x8443a88bd0a3a 0xee204cc1810ca6 0x123c3ca87b7061a 0x24e432c83430f9a) (w 0x37625085750bce 0x59c0b080670105 0xe4406e4083845e 0x7c40c82470466)))))) (q (q (q (q (q (w 0x19646b48039114e 0x36c041844d11a2 0x238c48e86070132 0x1c0c081c50a3a) (w 0x21d445e807f1076 0x249c49480470042 0x11c03788bc808f 0x238c18288d080df)) (q (w 0x229c03781650602 0x8443a88bd0072 0x11e48e8927008e 0x2403781450c0d) (w 0xe402387131292 0x11e0108875117a 0x84023852310e9 0x11e0a9833c8043))) (q (q (w 0xe445389470041 0x55c55f860680df 0x1fe43a88e3124e 0x1fa041c5e702c5) (w 0x3c4041892917ee 0x146c0018039114e 0x24ec4a487d312d6 0x3c403787150e26)) (q (w 0xc0a037c039114e 0x3a03fc929011a 0x146c73b8b6b0c2a 0x25ac34d87d304fe) (w 0x1c54389893b09ba 0x21d403f85391bd2 0xec4037891d0a46 0x229c07889270042)))) (q (q (q (w 0x1be00188e30072 0x242c10881cf0199 0xd8c08681190062 0x386c13f804f084a) (w 0xec401c88a709ba 0x256c0e389270042 0x2fdc48e403190ea 0x238c07888750062)) (q (w 0x1c3403780190006 0x252434d871512d6 0xe44538de90e26 0x124402140318042) (w 0x338448e85e70a36 0x3c40108de90062 0x864938039114e 0x238c01081db1251))) (q (q (w 0x8603780190006 0x342018c29b0031 0x10bc18540218042 0x1f4c51f853b03c2) (w 0x25c6e140398e7a 0x7e400c404380ce 0x1fe67b801880df 0xeaa041c3710e01)) (q (w 0xa540a8408d88ba 0x37c40f40978096 0x218c066c0030133 0x376438840d01a3) (w 0x262066c0cd10e1 0x199c3e98767019e 0x1ed443485390cb2 0x102c1fa83470032))))) (q (q (q (q (w 0x21cc2f780cd10c6 0x376438802f01ba 0x199c167816b0371 0x1ca43e983df07c2) (w 0x12843a440e78cb2 0x17bc337887281d3 0x14cc08241198bb6 0x2fc29480db15d6)) (q (w 0x71c23d86d10162 0x137c6c9801909a2 0xd1c0c08869103e 0x144c01781190cb2) (w 0x840c687b50c9e 0xc6443940dd81ba 0x33443140dd81ba 0x2b401040cd81ba))) (q (q (w 0x18e0318020815b 0x8206ec1fd0041 0x3458941058cf6 0x36078851709be) (w 0x2b2200bc935002d 0x218a08cc5750922 0xb3c1e2411f8006 0x1202092c3df07c2)) (q (w 0x8c40944133840a 0xa341124129845e 0x14d42f88666828b 0xf7c04182d482a3) (w 0x7e413782208107 0x23b407980190526 0x7e411040f39022 0x24ec07141538526)))) (q (q (q (w 0x54c00c803903a6 0x3cc3ec86690a66 0x1a041b6881111da 0xaa432e85891c16) (w 0x10ac3ec40e391be 0xdb42138939035a 0xe4c04f82ea81e7 0x301c32b84c10e12)) (q (w 0x1184389842f085a 0x271c1a48dc5041e 0x1ed407182430d12 0x1a04705800301e6) (w 0x2044476858911be 0x11ea04fc36d0cba 0x42447040e387ea 0x586253850882af))) (q (q (w 0x1f020b1c26f0031 0x273c6f2416596ba 0x5920c6ca7f07ea 0x3b120b2cc911bca) (w 0x87464a418f93b6 0x6a400c41919232 0x14e47058cb4834b 0x38e40c885890922)) (q (w 0x249414f87b50cb2 0xdf460a838f1db6 0xcec09180950a26 0x11440104191992a) (w 0x11da0dccd810353 0x30dc22382f3029e 0x53e145837d09a6 0x280c1bd816b1835))))))))) (q (q (q (q (q (q (q (q (w 0x1e341ef81d101ea 0x1f343e987250ece 0xb341a686d31ca6 0x89421286811c16) (w 0x23b42c282990c56 0x83406d80011022 0x162449286590a72 0x118c16089068003)) (q (w 0x3d63e98767094e 0x26c00089ff01b6 0x237c010805f012e 0x25bc12a80190a72) (w 0x6e43da81910206 0xe3c1be8edb124a 0x40a780208003 0x378c48340018322))) (q (q (w 0x1a9c340812b00bf 0x1964081801901b6 0x3b6c49281b90f6a 0x237c0c8896f071e) (w 0xdf4000891905f2 0x1a0407a8980812f 0x40c00c853901b6 0x24940dc87b50cb2)) (q (w 0x237c010838f1db6 0x644000891905f2 0xc1a000c09706fa 0x109421387b5053e) (w 0x17e4028804a812f 0x7bc14b83f102fe 0x4414f833505b2 0x95410c83810016)))) (q (q (q (w 0x4604b8ee28017 0xf7c43882cd0289 0x1f6439287430022 0x25c34089810f9a) (w 0x19641d3828b11be 0x6400587b506ea 0x9542c289250662 0x445c83810432)) (q (w 0x22416d82e88017 0x2bba008c9190b92 0x5b4438801102b2 0x1d0c52783df1dc6) (w 0x32043e687d90e4a 0x1a0440888ed071e 0x22e42138659002a 0x1f041b587b50002))) (q (q (w 0xebc1d580930032 0x2c4b783311afa 0xd3414f82a68017 0x87443889cf1c16) (w 0x22e400582590676 0x237c340865d0002 0xa2c17e89268017 0x3242005c00b0023)) (q (w 0x560e5830f06b2 0xd64648833b074d 0x4446f4051939e 0x5cc00240118d02) (w 0x8c3e6816d0e4a 0xd0c6b486d305e2 0x241a002c6590bce 0x13e427b84fd18a6))))) (q (q (q (q (w 0x314c02f40238b06 0x36c1d0896f0b06 0x12b400289190cb2 0x445c842706ea) (w 0xa2c46f829f0f6a 0x44028828f0032 0x204400a89250016 0xea02fc38f11da)) (q (w 0x32442d3806505ba 0x21c412c83ab0c7a 0xdd425680051232 0x1ed400088b9084e) (w 0x6414588df053e 0x2c0088051051e 0x23b44088015124a 0x378a01dc05f071e))) (q (q (w 0xcdc4838a55030e 0x129c2ce82b70116 0xe04648802d0066 0xec29c80210c7e) (w 0x23b440880051232 0x12b44388259071e 0xf8414780190016 0x1f3439283df059a)) (q (w 0x196414588df084e 0x1ed400088b906ea 0x24940088051053e 0x8c1e1402d802a) (w 0x1f040b280db04ea 0x19140168bdb011a 0xec29c848b00ea 0x23b440880051232)))) (q (q (q (w 0x12b44388259071e 0x256c14780190016 0xf7c16687d30ece 0x237c21387cd0e4a) (w 0x22e41ba86590516 0x14414f87b50002 0x320400a89250022 0xa3c14f80190f6a)) (q (w 0x54492801100a2 0x164ff89248003 0x62005c1530031 0x1cec23440118dce) (w 0x22e200ac3410482 0x82011c8df151e 0x534010402d8b82 0x11ac18984688067))) (q (q (w 0x198a01dc6810e72 0xdbc33a40518d7a 0x172a02fc01f0cb2 0x9e16582c3004e) (w 0x62032c3ff0031 0x109c1dd40758526 0x22e05a80208113 0x237c293833d0009)) (q (w 0x291449d87d30116 0x2411a838f0f6a 0xf42002c0f7030a 0x2361be8217018a) (w 0x82049c00300b1 0x24204bc5ff16c2 0x120c01c4091926a 0x1a041c6893b0d3e)))))) (q (q (q (q (q (w 0x3b201cc53901ee 0x6d2044c089152a 0x196449c83bd0bda 0xdb4340801f084e) (w 0x1f4c386872512b6 0x293a05ac6891276 0x1c9404483bd0192 0x109c1b6801f12b6)) (q (w 0x1c741de40898cb2 0x11ac63f81af0e52 0x196404487390076 0x1a04001801f084e) (w 0x2cc26d403b86da 0x601780008113 0x15da059c51b0695 0x14543a740c581ee))) (q (q (w 0x3b631f81108193 0x212020c40d0081 0xc14040858c8e 0x44628b814681eb) (w 0x3a2095c5171b25 0xc1f940e98c86 0x2961d880a4828b 0x1e2051c0030145)) (q (w 0x111c01040798c86 0x5362208020828f 0x820a7c5d10041 0x1124010415388ae) (w 0x596225802082b3 0x820b5c4550041 0x19f4010416d88a6 0x5fe33c802082e7)))) (q (q (q (w 0x62010c6770041 0x5ec00c417982f2 0x5d60ba801882f7 0x620bec17d0031) (w 0x3fc00c41038206 0x3ee07d801881ff 0x620c3c40b0031 0xfe400c41918826)) (q (w 0x6e62038018835f 0x62080c1010031 0xb1c00c407d80fa 0x68e0d180188377) (w 0xaaa00cc1a10031 0x61415841a1830a 0x71e2f580c8830b 0x72607a823513c9))) (q (q (w 0x325432781cf17c5 0x22ac1be8d9f07a6 0x1340e5c27504fe 0x4e417d82b3044e) (w 0x1a5c69241d180ba 0x235a0e9c34711ae 0x76e2a3828519d6 0x72c0e985ff0042)) (q (w 0x1e540e481b3009a 0x72e09c86f50ede 0xbd40e481d10365 0x4f425941cb8396) (w 0x146c250860f038e 0x2afc3c887530922 0xd1c46b413d8bd6 0xbc46d813d038f))))) (q (q (q (q (w 0x322c114413d83be 0x193413582570b36 0x235c05288ab192a 0x42a0e8c1df068e) (w 0x95c0e5410b850a 0x235c05288ab007e 0xbc19c834703a2 0xfe151813d03be)) (q (w 0x29601083610209 0x4f401f8ce110c5 0x4f602688da807f 0x8fc2f5879b03bd) (w 0xfc303886305ea 0x1320e5c8db005e 0x181a01fc1cb007e 0x3c41a388d70c1e))) (q (q (w 0x338446d803f112a 0x13640d341cb83be 0x46408d811d0506 0x3bc25080c90bc2) (w 0x43c44a41198a2a 0x77c0e58863007e 0x74629783ec834f 0x190209ec1a70279)) (q (w 0x31f455841d183a2 0x7420e9c51b00ba 0x73c58a41dd8352 0xe1403a81dc83c3) (w 0x24d40628969117e 0x146c01f889501e2 0x1e2062c0df1052 0x128401e830d09ae)))) (q (q (q (w 0x7c46988d709be 0xf40e7850e807b 0x1d340ed8149021a 0x3143cb87710d96) (w 0x3c402e81c90a36 0xfc44a80df1052 0x4f425381cb10c6 0x17fc0b9403d91c2)) (q (w 0x33ac04b85b280f3 0x4340f088d70942 0x1dc459f804f084a 0x225400f871b0f2e) (w 0x218c13f84a7007e 0x118a027c13d0396 0x2e4299815f01b6 0x60400d8249055e))) (q (q (w 0x7b402b839e812f 0x1d7c59f83c104fa 0x1ddc3b987230dfe 0x234c3fc809703b6) (w 0x13c4a08935003e 0x29d408e811b021a 0x20a4037827f0942 0x72c431813d18ee)) (q (w 0xdb428a84df00ee 0x42a027c03f112a 0x129c02788d709ca 0xf445588e1027a) (w 0x13e2ff817e807b 0xa9445f801d0cd9 0x1bec0a2401d8416 0x71a02bc23501ea))))))) (q (q (q (q (q (q (w 0x146c02b801d09be 0xcf406f882901e2 0x218c01f8895007a 0x760d388db0396) (w 0xf60d3807311b5 0x4fc29c8075117d 0x151c26f84a117fa 0x7c08580a511ae)) (q (w 0x129c00e863b0ae6 0x3c401e88e1027a 0x15e28d803f112a 0x22fc08681a90d59) (w 0x31dc09f82011156 0x42c46b84df0942 0x7431d8573003e 0x2254078813d094e))) (q (q (w 0x72c431805d007e 0x77c01e88e100ae 0x37c0e48828803b 0x218c01f8895003a) (w 0x6a40bf401d8396 0x374052403d8bfe 0x8f452c8860807f 0x7600e88de80af)) (q (w 0x4da039c1470209 0x1de0b3815d0462 0x25e0b281590095 0x29603081870901) (w 0x34a033c067012d 0xa1401040c58922 0x24ec3c6899e81a7 0x42e0dc867081eb)))) (q (q (q (w 0x249208ec1fb07d5 0x1094031413781be 0x1d40ba83ec827b 0x51629981a4827f) (w 0x4fa08ec16d0239 0x1094027413f82d6 0x52606f8918809f 0x57612f82510f41)) (q (w 0x7d20afc1a907a1 0x5d622f816b8292 0x5fe0ba831911b5 0x1ed2013c7df004d) (w 0x4ac25d8659029a 0xea407f83471206 0x5fc48d85ef0706 0x236c0198833005e))) (q (q (w 0x9c23c403382ea 0x5743d083af0052 0x5d446d89df0066 0x240c0678832804f) (w 0x5fc48d834701be 0x14e433387d30ece 0x19640c3802f0bde 0x5d446d83f51192)) (q (w 0x25a014c17f1236 0xa401384bb06be 0x2322013c17511b6 0xce212814d008a) (w 0x2ec12783b302e5 0x22d4019847908f6 0x20cc32783471206 0x246c017802701be))))) (q (q (q (q (w 0xa40ba88db02fe 0xd41aa87a08067 0xcc60a87df0d26 0x37c32681b70052) (w 0x9e0178027068e 0x2462014c20719fd 0xb7c2444027804e 0x25a019c47908f6)) (q (w 0x23201ac481053a 0x7fc082408d828e 0x1ae05b806a8177 0x11a05bc111191d) (w 0x412067c4e70a7a 0x37415740ff829a 0x2de07880b68223 0x5aa03fc1bb00fd))) (q (q (w 0x6a403140f1819e 0x3b8c050873a82bb 0xc403080348143 0x6d201ac0310066) (w 0x25a45bc870d0e4a 0x6b401d85ed01f2 0x19641b780a1016a 0x1cea01dc6810006)) (q (w 0x2863408ee30122 0x5aa01dc4270075 0x6bc1f540b5806a 0x6bc23d416b829a) (w 0x4ba0b9c061029a 0x23240518903039e 0x146c007853302e6 0x236c03088090bde)))) (q (q (q (w 0x1c544b58e1f0006 0xdb45e8893b0fa6 0x227c078891b016a 0x52448c8833004e) (w 0xf406b412f916a 0x30c04888c90f5a 0x246c47488090d02 0x2cb4436812f01e2)) (q (w 0x236c013889f016a 0x1840c08110807b 0x52417d88328293 0x1a6c3e986670a66) (w 0x196454d87131276 0x17bc0b983451192 0x2cb443680f11236 0xf405a8027113e))) (q (q (w 0x6fc58d403d9232 0x348c2bf84710c0a 0x1cec3b887ad01ae 0x181c00b85150942) (w 0x20242f783490d02 0x246c05a801f11d2 0x9c44f800301e2 0x2464097803d038a)) (q (w 0x1c1205ac8db03ea 0x1840a3847f0176 0x4bc01e80b50177 0x43413a80e8807b) (w 0xe140d4815f079e 0x35e32c88c9016b 0x23a4404813d0141 0x9c44f80f11236)))))) (q (q (q (q (q (w 0x3532050c86d11b6 0x227c02488c90cb2 0xf4078891b004e 0x14e428d8d4e81d3) (w 0x22d405080e91066 0x246c013889f007a 0xa1407f40e981e2 0x23243a2802c81ff)) (q (w 0x2cb42f783450186 0x202405487ad01d2 0xf4078891b11d2 0x9c44f80a110da) (w 0xf3430a82b2805b 0x2cc0708c33001e 0x20cc02e851b03a6 0x23a423189031566))) (q (q (w 0x3dc29c802d10da 0x1a6c38a896b1546 0xe3449d87d30e26 0x22d401e80f11236) (w 0x3e48c8027113e 0x3a016c28500e5 0xe2007c0a10116 0x246c013889f1012)) (q (w 0xb22050c03d01e2 0x151c5928249021a 0x1dbc2e58ceb0942 0x1d8c4df8181032a) (w 0x2dc23185151066 0x14e407b83471206 0x246c00f88090142 0xf4013889f01e2)))) (q (q (q (w 0x28645a8919001e 0x14546f180d70ec5 0x7d434081c508c6 0x3c448d853911b6) (w 0xf4013889f01ee 0x2ff42a380728153 0x20cc481851b0942 0x3dc0548007005a)) (q (w 0x246c00f86070a72 0xf4013889f01e2 0x3e48c80a1001e 0x11c4234804f1b79) (w 0x21451f81ed06a2 0x1f544ad87430f32 0x35407e87cd0fb2 0x8cc2f3836d1d56))) (q (q (w 0x46c0b84027848e 0xbdc21a86d901ca 0x1f4c0428da31a76 0x9c386893b12b6) (w 0x137c2338233048e 0x554438402786da 0xf600780df11be 0x186c0d8831d0851)) (q (w 0x1eb4238812d056a 0x90400a873b0dee 0xd0411c85f30d02 0x37c46f8871002b) (w 0x3c01e81b30002 0x58c0d2403d8272 0x36c025c04b00fa 0xe7403a811d027e))))) (q (q (q (q (w 0xdac1b787170f6a 0x124455d80570f26 0x4fc025404f847a 0x36c3da836b023a) (w 0x8f41ce8a69072a 0x69468589088097 0xa441578089050a 0x58c33989250302)) (q (w 0x176c025871512d6 0x1bc00081b3009e 0x6040b181108097 0x1bc02581bb124a) (w 0x21ca025c03d001e 0x12e01e804b00fe 0x6e41f483cf1175 0x1ed413a81a50032))) (q (q (w 0x29a4096836b01b6 0x1bfc09d8979073a 0x672027c2390e2e 0xbac036804f0f26) (w 0x8e42f580f50e0e 0x13e03781630682 0x6cc06f80711249 0xf4025800f009e)) (q (w 0x39640c1404f803a 0xf4025804f10e6 0xbc0aa81b2807b 0x740018157106e) (w 0x74049800f0097 0xc00a404f807a 0x42400e804f001e 0x5601e801d0126)))) (q (q (q (w 0x5401e811f103d 0xabc0e18104802b 0x67c01ec28501a6 0x18b4677404f8462) (w 0x1b62f984911bde 0x25ac07b8c4f0641 0x3c11e8eff0e2a 0x3bfa038c0150366)) (q (w 0x14cc01e407d847a 0x12442c9863309ee 0x1c544b580f70462 0x1f43898949047a) (w 0x1c400a800f0366 0x1f4c3c68b8e807b 0x1c629c868103c6 0x1f626f851500d9))) (q (q (w 0x5400780710001 0x2050c03d003a 0xf406f89250316 0x1c4025403d8142) (w 0xf400181cd00b2 0x5600e8015001e 0x5600a887101a2 0x14e41d1862f00d9)) (q (w 0x12e04f88b8807b 0x1b600081b301be 0x8cc2ee85e90869 0x3bc08c83731442) (w 0x194c2e584910a2a 0x249426f836d0302 0x205447789091176 0x1b600081b300da)))))))) (q (q (q (q (q (q (w 0x22025c04b1249 0x286151807181be 0xe4013406d80da 0x179c34081b301e6) (w 0x20ac0e68837005e 0x7a400188250fba 0x1e2405a87b4804f 0x124428a8abf0686)) (q (w 0xa8c00485e70c0e 0x9c054c003039a 0x6ca013c06d03d2 0x445c8925013e) (w 0x9c27d81c501be 0x1b60078015003a 0x9c0018347106d 0x1b400e800f002a))) (q (q (w 0x36a407788b0804f 0x90c025864d0b96 0x68c0bc87f680db 0xfba04fc065075e) (w 0x2bbc02880c7048a 0xdd432c842705e2 0x14cc29a809f0f6a 0x1bc081807d0b0e)) (q (w 0x2044340800f0be6 0x14632384df01be 0x22e4028853901b1 0x1b40d980df120e) (w 0x7400780150d02 0x1b6643866680a3 0xa8c0388051026d 0x18b43d14051802a)))) (q (q (q (w 0x32143e040719ca6 0x15602a81291922 0x1fdc118806f0206 0x75406d8054813f) (w 0x1d9c3c6846d00a6 0x78c3ec87d30e86 0x1fdc118809f0a72 0x15621286810692)) (q (w 0x2cdc31d81610495 0x15403c8070813f 0x2cdc06f83490d02 0x8c404f84910be6) (w 0x249402581b3050a 0x71406f801d001e 0x9c028801509f6 0x20941db84688097))) (q (q (w 0x2a42f080c90e86 0x73c55f81e90f26 0x181c1a486810c9e 0xc0e685f3106e) (w 0x5400780270096 0x2ad44834027803a 0x6cc06f88b901ee 0x164050807f0002)) (q (w 0xc02c804f0006 0x54013801d001e 0x20da00ac0270316 0x5200ec02f0002) (w 0x6f43da4027806a 0x9c00a800f02e6 0x36c0a2404b8366 0x1e6c417824d00fa))))) (q (q (q (q (w 0x13e1a285eb0472 0x2c4027879b0399 0x8e42f58345012e 0x37c1a380a508f6) (w 0x13e0c38061019a 0xd544dd806b00ed 0x40c1d780a508f6 0x1dd2028c18700c2)) (q (w 0x2044476805d006e 0x3c49285f30472 0x13c4388051106e 0x5400783b10096) (w 0xdac0b54037804e 0x12440de80570f6a 0x3d438382e7059a 0x12e1a285f30486))) (q (q (w 0xde43db808108b1 0x199c07c84eb09da 0x25ac3e98df302a2 0x1e3402f87170e16) (w 0x2e3c3c487930f22 0x17cc121801f0922 0x13e32c836f068a 0x262028c0df0399)) (q (w 0x5400780510096 0x3a025c1b3004e 0x1460d9804b021e 0x12c028814b10e5) (w 0x12e0d98027001e 0x5cc3da804f001d 0x12c4928871002a 0x1262013c0270366)))) (q (q (q (w 0x9c1c78187011a 0x16a013c015006e 0x6cc007823d0bce 0x1d9c3c68052806f) (w 0x19644e8804b8fa6 0x3dc29c80490f6a 0x21a407f87b48093 0x12440f800d08de)) (q (w 0xdc59e853901ee 0x360d98015001e 0x3c5598ab51211 0x9c07b88390093) (w 0x13e439800f021e 0x50c52281ab0e29 0x51c01680331212 0x8f407b804f1176))) (q (q (w 0x54007800d10e6 0x16a006c1b3004e 0x3400785f30486 0x22ea006c0270366) (w 0x3dc00a80490116 0xb474381cc805b 0x9c0d9800d10e6 0xf417281cc801b)) (q (w 0x37c327864d0a26 0x9c007800d005e 0xb601b8870801b 0x2aea019c14d01c5) (w 0x196433387d30f1a 0x17cc10280330f6a 0x3c00e88370472 0x2b2019c539002a)))))) (q (q (w 0x12c33340378516 0x19640758539007b 0x3c01b87b51c16 0x24940168033002a) (w 0xde013800d10e2 0x3ac01b8239014d 0x249429c802d0066 0x9c007800d10e2)) (w 0x1b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12147957804),(1,532505),(2,9150422830699499593757),(3,106115154387097),(4,16644497448),(5,9150575955292564324380),(6,16913301672),(7,1867876),(8,855787295844220956),(9,10872832132),(10,1867968),(11,126035239624294201970499590),(12,8117288053044910587932),(13,122060287901856),(14,12147064856),(15,974901),(16,1949918),(17,614076294640081490859656699952),(18,129659803073003585993244677),(20,106115489931409),(21,16644571161),(23,16711589932),(24,106115556016156),(26,12952371228),(28,4611978782643293757446),(29,2535548808413990245161968001581062),(30,4612235516962333753364),(31,103),(32,9335083931726855446630),(33,65289890285401574774874257),(34,4612077865683789471769),(35,16980123692),(38,16711983206),(48,12953329692),(49,190),(50,103916399665180),(51,869299742785609865),(52,824258248752439443),(54,37783433354950490037305412),(55,10805780508),(57,14899749047),(58,103916398542876),(60,14899724399),(61,79724056453164),(65,427414925729758034899672418378553712017442),(66,11437373174605322534943),(67,19042721724458782177755142),(68,1712269),(69,1581239),(72,126035239624294201970466822),(73,16979787841),(74,7969817698090406297748),(75,12953575568),(78,4612235513110284443673),(81,26296313540146000719716358),(82,106115020226588),(85,24482445096286304323436550),(87,9298203974168252039213),(89,186923150942213),(93,106115154386972),(94,122060556402833),(96,125908175724707),(97,4722929465262216683556),(98,309515538445214565098879950854),(101,3726634146297037398022),(103,16980410561),(110,223),(111,2039961),(115,571695147480755868290649956702293539815430),(118,8449559148646590742674),(125,84122639949852),(128,84122639835164),(129,99516071190556),(130,1818814),(131,74960411403097873044242534),(133,139102986395676),(137,9298190445227428069421),(139,5111783778944031715052418071068701),(144,1657395038864670737),(146,3501383071578177821898116451357111458084290566),(147,16643440680),(148,968369588738924692),(149,4612235516961393713177),(152,819742003801809042),(153,106115489988761),(154,3166831053069703132748883200831401373210902534),(163,12953575607),(165,563005482315653145),(166,12953575611),(167,16040452198),(168,1711436586065633357),(169,12819292335),(172,12953575599),(173,1031427680908894356),(174,1532087),(175,102816619577494),(177,1810460),(178,12953575583),(182,12819325103),(183,463926290916220973),(185,12953542684),(187,4722929483404561260564),(188,102814740275228),(189,10403078172),(190,12550627356),(192,16711884953),(194,9298023808194400591901),(195,106115557138460),(198,9150616490990028365977),(199,9150616488240846618777),(200,139101174472732),(201,1387138925356883993),(203,19042721724462630468452358),(204,163424709612943488351884935172),(205,1062975417483559014),(207,2072797),(208,9298010295745848385565),(212,12819325111),(217,1474612),(222,55529297059885),(224,1391672765245423664),(232,1017917982008369330),(235,85837127659277656353087508),(236,14967087321),(241,1711438235534327853),(242,11806492703664235733037),(243,125905424130092),(245,6936768498718703976492),(255,1826975),(257,9150616488240846373010),(258,12953329817),(259,12953329809),(266,16913375277),(269,37782178796189149378617369),(273,1765436344710070278),(279,11678261401),(280,14564384921),(283,122060287508624),(292,1121518363744608400),(301,122060555944080),(305,8560320680630114459781),(310,9150440845104250912870),(322,1827031),(325,106115557138476),(332,100616522457190),(338,139104127590444),(350,102266259726381),(351,95668988559405),(354,106114751733804),(372,8560320671284265689221),(374,122060556337312),(377,106114751643692),(396,16980123829),(419,2040023),(433,1333094629780037670),(436,15237276347500620619795),(441,48383075459091),(454,169328482099229),(457,32039338422149743168847878),(459,238715522013962265),(465,4612235513113170255901),(491,3501320452976240419227020895364778458119012358),(532,1697249090063535636489),(538,32039338422143145293692932),(567,4612172457768638652436),(591,6752323570481449033864),(604,761200156045508710),(614,869299193029853342),(615,16980074677),(627,2072812),(700,1711438235534057517),(704,15369789542),(720,1328622920084013102),(730,131407277514854),(731,131407277252710),(740,128108473950310),(771,16711491686),(788,8449401512213265662054),(835,14499438098204019703812),(845,3481897),(857,11806492703663564595232),(879,3547421),(898,106114751733918),(914,3383611),(915,125906229436562),(929,3547457),(947,3449173),(949,1031424932129742981),(957,109412279795844),(959,125908175700070),(972,3481969),(986,1523770),(992,136350314676356),(1000,1396149973036736550),(1005,169328750534681),(1035,229252738228249),(1181,3449141),(1183,864796144299327633),(1187,169328482099220),(1197,3383607),(1205,3514709),(1207,1116992224263086229),(1210,1441222253865050129),(1218,127558718095523),(1255,103366240968851),(1256,1711436586065690653),(1299,1044931881915932808),(1357,1387141124380270633),(1362,11437512782895236112425),(1370,454911394811650068),(1378,11806492703664504168489),(1421,61147084221944954860115995012903403526),(1429,1387138925357015081),(1442,1657456068538499120),(1506,11806492703664705478697),(1550,1333091880732508165),(1567,732949363068065809792615391240),(1605,15168086163),(1610,100617461989524),(1638,50583440891923),(1654,1613973),(1664,279253417023709206),(1730,463926292795072537),(1751,15975497387372452298788),(1778,1117018613817319570),(1797,138555109965933),(1836,16980353052),(1866,999920077649633427),(1905,1441220604597878825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xdd404184330725 0x23b440880c4804f 0x20ba016c0430302 0x81c28980430a2a) (w 0x124410d80308067 0x22c401780290366 0x4ac0184037920e 0x196404b85e70052)) (q (w 0x181a024c14d0f6a 0xc405281b302de 0x20bc55a88248097 0xba027c02d01ee) (w 0x12c02781b30746 0x59438283470066 0x196404b8029040e 0x6ca017c14d0f6a))) (q (q (w 0x1c1401880a50296 0xbc04b802902ca 0x12428d80368097 0x2740178097068e) (w 0x1ed432c802f0096 0x604021402f829a 0xbc0824037840e 0x14cc01e402f80e6)) (q (w 0x4a405e80db1c16 0x1ed432c81590462 0x3740178097029a 0xf60078015001a) (w 0xc405281bd0365 0x5343da81650e0a 0xa2a018c00f002a 0x14e40d9806d0be6)))) (q (q (q (w 0x137c2488031005a 0x4cc01e89070066 0x3740178009106e 0x59438282a3001e) (w 0x196404b8207001a 0xb600a814d0f6a 0xf7c0a8831507ad 0x1c6c39287d30776)) (q (w 0xdcc386893b022a 0x12443ed8d01102e 0x196440888ed0a36 0xc604d801f06ea) (w 0x84c18a85e30105 0x29401881b28067 0x27440a880328063 0x1c943e983bb07be))) (q (q (w 0x64c386893b12b6 0x23b40d981a1003e 0xce3da83750cb2 0x13e412281410049) (w 0x88c0c484970d0e 0xb4c1678135024a 0xf7c1f081d705a2 0x1f5c39283690dbe)) (q (w 0x199c3b387cd0fb2 0x1964075853901ce 0xcc14585f306ea 0x204447680290062) (w 0x1ed4151802f024e 0x25c382802d0136 0x374212814d02ca 0x18c006800f002a))))) (q (q (q (q (w 0x32c05281b2804b 0xdc3828839022e 0x51c0b280971176 0xd1c48488150546) (w 0x28c41c4029924a 0x7fc0c382490366 0x133423d87b5011e 0x242440a806102e6)) (q (w 0x45a016c925068e 0xa8c45d802d01be 0xa60148925068e 0x1c3038d851071) (w 0xd1c48480290176 0x540068025124a 0x140d94007801e 0x21c41cb81b2800b))) (q (q (w 0x540678006801b 0x3e0d48010800f 0x4608080fb0f81 0x5628a84df00d9) (w 0x1a012c34f0241 0x2bc00340298b12 0xb2c033847e805b 0x1c2e481e7058a)) (q (w 0x1c4e78202805f 0xce13080068063 0x1a01bc5a7000d 0x167c003403d84a6) (w 0x1262d280068087 0x1a025c985000d 0x3794003404f8c52 0x14e131800680a3)))) (q (q (q (w 0x1a02ac727000d 0x66c00340578b02 0x16e2e4800680b3 0x1a02ec76b000d) (w 0x1dfc003405f85d2 0x19e089800680c3 0x1a035c0ed000d 0xa94003404d809a)) (q (w 0x1c6060800680db 0x1a020c041000d 0x634003407382b6 0x1e0c7800680ef) (w 0x62014c0290075 0xac41b401982f6 0x17c25c804e8057 0xcc02c403b80b6))) (q (q (w 0xfc40b682be8067 0x1cc035817903a2 0x15c320810300ca 0x9dc11582ac809f) (w 0x13e1bf804e80b3 0x2e40b38ced00cd 0xa1411882370036 0x39640c886708037)) (q (w 0xf601e804a80bf 0x4c2748e9500c1 0xf40cf80dd00a6 0x4e02d8063012e) (w 0x139a01ece590215 0x40c018404b80da 0x14cc0594031830e 0x84c0b481990a62)))))) (q (q (q (q (q (w 0x1f441ef83e1062a 0x13944ad872512d6 0x3404483870d0e2a 0x26c32c80450fb6) (w 0x10940a680970f6a 0xdb447680dd020a 0x14e0d988371172 0x289c01d80110031)) (q (w 0x25c05c80bf00b6 0x3740b182ed020a 0x7045954011840a 0x21c401a85ef068a) (w 0x17fc26a80890022 0x3740b1802105da 0x14c10281b31172 0x1c140d081328023))) (q (q (w 0x5940a68205005e 0x2a9402c80268033 0x17b44ad87250d36 0x1c4c30a85ef0bbe) (w 0x251c23781770e1a 0x26c32c801910e2 0x4140a680970f6a 0x22e4476881101ba)) (q (w 0x3dc29c8053003e 0x4649281b30022 0x1ec14582f303d5 0x16d4170877b005a) (w 0x241c272851100e2 0x25c3da8131008a 0x53c212814d02ca 0x322c010810500a2)))) (q (q (q (w 0x20dc492805701ba 0x5200cc0111172 0x6c01b89070916 0x15c645821500a2) (w 0x14e400085ef040a 0x1dc3da86590062 0x649280110032 0x79423880851635)) (q (w 0x5c39d871b0f5a 0x241c00585ef0692 0x1ed40be853109ca 0x20440d9836d0052) (w 0x249434088b911da 0x446f8003106e 0x1ed2005c16301ba 0x17bc1a4804f0046))) (q (q (w 0x2494340800b003a 0x446f8003106e 0x204401c81b28017 0x186c21280788023) (w 0x1d0c3cc8871178a 0x8543ec87d50066 0x742f7834903c6 0x37400585390022)) (q (w 0x237c34080031172 0x96a000c9250002 0x24c49f806f01ba 0x17c01e88df00c6) (w 0x32005c0011cb2 0x20dc01580470026 0x2a6a006c00b0002 0x21c43da83450382))))) (q (q (q (q (w 0x4140d98013029a 0x17fc336806d0bb6 0x53c11782ed09aa 0x67c06e800d0042) (w 0x7041c640118002 0x135400888df0692 0x17fc0a7822f05da 0x19b401085db00da)) (q (w 0x2c000819f01ba 0x2e00688b90366 0x53c26d822f05d9 0x3740828021127e) (w 0x237c0018837033e 0x40058319099e 0x3a005c08b0003 0x892006c38500ea))) (q (q (w 0x612007c299057a 0xdf409189cf02be 0x12464580548023 0x25409180548027) (w 0x273c02a4015992a 0x7640104019874e 0x1a400a866d0b6e 0x6402a83a50086)) (q (w 0x177c2d0401586fa 0x2ac58d8c3f0c42 0x343da8ac50852 0x11c400188110762) (w 0x4004834d0d02 0x8ac6668434801b 0xab42ef85ed095e 0x186c3108c1d0566)))) (q (q (q (w 0x5dc0cb831f0636 0x3407b853912ea 0x1eb42388ee30362 0xd34048873b0dee) (w 0xec400588df0d02 0x400488ed1022 0x21a006c9250366 0x2f141b180250362)) (q (w 0x1cec37b87ad0d66 0x1a042f780c3002e 0x3411a800b11be 0x23b440883b1124a) (w 0x360d980010012 0x1e645a240178096 0x374389802105da 0x19b43da85db1536))) (q (q (w 0x3964015806f007a 0x661a281b300be 0x5c00c815d0009 0x160008009001a) (w 0x127c3ec82751b5d 0x89c028857900d2 0x1bc0328c950f6a 0xd1449286810206)) (q (w 0xdf40038009003a 0x2c46f8003106e 0x9b2004c001000a 0x2400881850352) (w 0x20dc00e805d000e 0xdf400588df0006 0xf42004c001000a 0x20dc02e837d020e))))))) (q (q (w 0x2402088df0006 0x25ba005c001000a 0x4c00a8c95001e 0x10040058153093a) (w 0x20dc00e805d000e 0x2402088df0006 0x15c000800506fa 0x3f009a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h42 h48 h52 h56 h58 h60 h63 h92 h100 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u106 := (R u42 Z2117 42)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3923,(R u1 Z5 1),(R u1 Z5 1)⟩,Z801,Z1533,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z303 7),Z4006,(R u7 Z303 7),(R u7 Z303 7)⟩,Z932,(R (R Z1658 u92 92) u128 128),(R u56 Z3279 56)⟩,⟨⟨Z477,(R Z4140 u48 48),Z477,Z477⟩,Z1124,Z2193,Z3524⟩,⟨(R u109 Z644 109),(R u121 Z1270 121),(R u121 Z2516 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z853 65),Z1550,(R u56 (R Z2884 u52 52) 56)⟩,⟨⟨(R u7 Z338 7),Z4029,(R u7 Z338 7),(R u7 Z338 7)⟩,Z969,(R u36 Z1773 36),Z3339⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,(R u71 Z1158 71),Z2259,Z3578⟩,⟨Z700,Z1320,(R Z2588 u122 122),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z881,Z1583,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,Z1012,(R u37 Z1910 37),Z3410⟩,⟨Z564,Z1193,(R u109 Z2359 109),Z3618⟩,⟨(R u71 Z733 71),(R Z1366 u28 28),(R Z2644 u123 123),Z3841⟩⟩,⟨⟨⟨Z178,Z3983,Z178,Z178⟩,Z905,Z1614,(R Z3179 u58 58)⟩,⟨⟨(R u42 Z444 42),Z4077,(R u42 Z444 42),(R u42 Z444 42)⟩,(R (R Z1075 u69 69) u117 117),(R u57 (R u42 Z2074 42) 57),Z3469⟩,⟨(R Z595 u92 92),(R Z1230 u120 120),Z2468,Z3670⟩,⟨Z772,(R Z1470 u30 30),(R u56 Z2757 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,Z1537,Z2850⟩,⟨⟨(R u7 Z315 7),Z4012,(R u7 Z315 7),(R u7 Z315 7)⟩,Z943,(R u37 (R u1 Z1678 1) 37),Z3321⟩,⟨⟨(R Z488 u106 106),Z4145,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1128,(R Z2217 u123 123),Z3531⟩,⟨Z654,(R u121 Z1277 121),Z2541,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3945,(R u65 Z63 65),(R u65 Z63 65)⟩,Z865,Z1555,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,(R u36 Z1825 36),Z3373⟩,⟨⟨Z526,(R Z4167 u63 63),Z526,Z526⟩,(R u71 Z1167 71),(R u109 (R u101 Z2311 101) 109),Z3593⟩,⟨Z704,(R (R Z1337 u92 92) u122 122),(R Z2593 u122 122),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z885,Z1588,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1021 u92 92),(R u37 Z1914 37),Z3432⟩,⟨(R Z570 u28 28),(R u56 Z1197 56),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3651⟩,⟨(R u71 Z742 71),Z1381,Z2677,Z3866⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3991,(R Z189 u100 100),(R Z189 u100 100)⟩,Z909,(R (R Z1628 u28 28) u30 30),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z452,Z4091,Z452,Z452⟩,(R Z1100 u30 30),(R u121 (R u109 Z2109 109) 121),Z3491⟩,⟨Z599,(R Z1234 u120 120),Z2483,Z3712⟩,⟨Z785,Z1476,(R u56 Z2765 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3933 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),Z1541,(R u56 Z2867 56)⟩,⟨⟨(R u71 Z321 71),Z4017,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,(R u42 (R u36 Z1726 36) 42),Z3327⟩,⟨⟨Z496,(R (R Z4150 u48 48) u60 60),Z496,Z496⟩,(R u7 Z1137 7),(R Z2222 u123 123),Z3566⟩,⟨(R Z677 u30 30),Z1296,(R (R Z2563 u52 52) u58 58),Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3953 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z871,Z1564,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z994 u28 28) u52 52),(R (R u36 Z1839 36) u52 52),Z3384⟩,⟨Z540,(R u71 Z1174 71),(R (R u109 Z2325 109) u125 125),Z3610⟩,⟨(R u7 Z713 7),Z1341,(R Z2618 u52 52),Z3829⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,Z892,Z1592,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z422 65),(R Z4064 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),Z3437⟩,⟨Z576,(R u56 Z1202 56),Z2414,Z3656⟩,⟨(R u71 Z751 71),(R (R Z1390 u92 92) u123 123),(R (R Z2696 u100 100) u120 120),Z3875⟩⟩,⟨⟨⟨Z264,(R Z3996 u60 60),Z264,Z264⟩,Z915,(R (R Z1632 u28 28) u30 30),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u42 Z456 42),(R Z4101 u63 63),(R u42 Z456 42),(R u42 Z456 42)⟩,Z1109,(R (R u42 Z2138 42) u58 58),Z3505⟩,⟨(R (R Z623 u5 5) u45 45),(R u57 Z1244 57),(R Z2487 u128 128),Z3718⟩,⟨Z791,(R Z1498 u125 125),Z2770,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3937 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),Z1545,(R u56 (R Z2880 u52 52) 56)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4023,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z958,(R u42 Z1732 42),Z3333⟩,⟨⟨Z503,(R Z4155 u60 60),Z503,Z503⟩,(R u7 Z1145 7),(R u36 Z2232 36),Z3572⟩,⟨Z689,(R (R Z1312 u28 28) u58 58),Z2568,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z877,(R Z1579 u63 63),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z367 71),(R Z4047 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1000,(R u37 Z1873 37),Z3390⟩,⟨Z546,Z1184,(R u42 Z2348 42),Z3614⟩,⟨(R u7 Z720 7),(R Z1362 u28 28),Z2632,Z3835⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3979 u63 63),(R u36 Z159 36),(R u36 Z159 36)⟩,Z901,Z1598,(R u57 Z3112 57)⟩,⟨⟨Z436,(R Z4072 u48 48),Z436,Z436⟩,Z1051,(R u56 (R u36 Z2030 36) 56),Z3446⟩,⟨Z583,Z1219,(R u109 Z2424 109),Z3663⟩,⟨Z761,Z1447,Z2722,Z3879⟩⟩,⟨⟨⟨Z284,Z4000,Z284,Z284⟩,Z921,(R (R Z1654 u92 92) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u42 Z460 42),Z4122,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1117,(R (R u42 Z2143 42) u58 58),Z3510⟩,⟨Z631,(R u57 Z1251 57),(R u57 Z2497 57),Z3746⟩,⟨Z797,Z1529,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,Z802,Z1534,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z304 7),Z4009,(R u7 Z304 7),(R u7 Z304 7)⟩,Z935,(R u37 (R u1 Z1666 1) 37),Z3317⟩,⟨⟨Z478,Z4141,Z478,Z478⟩,Z1125,Z2194,Z3527⟩,⟨(R Z646 u69 69),(R u121 Z1271 121),(R u121 Z2523 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),Z1551,(R u56 (R Z2885 u52 52) 56)⟩,⟨⟨(R u7 Z339 7),(R Z4031 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z970,Z1791,Z3341⟩,⟨⟨Z522,(R Z4161 u63 63),Z522,Z522⟩,(R u71 Z1161 71),Z2268,Z3579⟩,⟨Z701,Z1322,(R Z2589 u122 122),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z882,Z1584,(R u57 Z3013 57)⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,(R Z1017 u92 92),(R u37 Z1911 37),Z3424⟩,⟨(R Z567 u28 28),Z1194,(R u109 Z2365 109),Z3619⟩,⟨(R u71 Z736 71),Z1367,(R Z2645 u123 123),Z3853⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z906,Z1615,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z446,(R Z4078 u63 63),Z446,Z446⟩,Z1076,(R u57 Z2080 57),Z3471⟩,⟨(R Z596 u92 92),(R Z1231 u120 120),Z2474,Z3707⟩,⟨Z775,(R Z1471 u30 30),Z2758,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,Z1538,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 Z316 7),(R Z4014 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,Z945,Z1712,Z3322⟩,⟨⟨(R Z491 u106 106),(R Z4146 u63 63),(R Z491 u106 106),(R Z491 u106 106)⟩,Z1129,(R Z2219 u123 123),Z3534⟩,⟨Z667,(R u121 Z1279 121),Z2548,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z866,Z1556,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z991 u28 28),(R u36 Z1829 36),Z3375⟩,⟨Z529,(R u71 Z1169 71),(R u109 (R u101 Z2313 101) 109),Z3594⟩,⟨Z705,(R (R Z1338 u92 92) u122 122),Z2594,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z887,Z1589,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z410,Z4060,Z410,Z410⟩,(R Z1022 u92 92),(R u37 Z1915 37),Z3433⟩,⟨(R Z571 u28 28),Z1199,(R u109 Z2409 109),Z3652⟩,⟨(R u71 Z745 71),Z1384,Z2682,Z3868⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3992 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,Z910,(R (R Z1629 u28 28) u30 30),Z3204⟩,⟨⟨(R u42 Z453 42),Z4093,(R u42 Z453 42),(R u42 Z453 42)⟩,(R Z1102 u30 30),(R u42 Z2124 42),Z3495⟩,⟨Z602,Z1235,(R Z2484 u128 128),Z3713⟩,⟨Z787,(R Z1495 u125 125),(R u56 Z2766 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z3934 u60 60),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u1 Z823 1),Z1542,(R u56 Z2873 56)⟩,⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,Z952,(R u42 (R u36 Z1727 36) 42),Z3328⟩,⟨⟨Z497,(R Z4151 u48 48),Z497,Z497⟩,(R u7 Z1139 7),Z2223,Z3568⟩,⟨(R Z678 u30 30),(R (R Z1309 u28 28) u30 30),(R (R Z2565 u52 52) u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z873,Z1565,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),(R Z4043 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z995 u28 28) u52 52),(R (R u36 Z1842 36) u52 52),Z3385⟩,⟨Z541,(R u71 Z1175 71),Z2329,Z3611⟩,⟨(R u7 Z714 7),Z1352,(R Z2619 u52 52),Z3830⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3975,(R u36 Z156 36),(R u36 Z156 36)⟩,Z894,Z1594,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),Z3439⟩,⟨Z577,Z1209,Z2415,Z3658⟩,⟨Z754,(R (R Z1391 u92 92) u123 123),(R u37 Z2710 37),Z3876⟩⟩,⟨⟨⟨Z267,Z3997,Z267,Z267⟩,Z916,Z1634,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z457,Z4116,Z457,Z457⟩,Z1111,(R (R u42 Z2140 42) u58 58),Z3506⟩,⟨(R (R Z625 u5 5) u45 45),(R u57 Z1245 57),Z2488,Z3721⟩,⟨Z794,(R Z1499 u125 125),Z2771,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3938 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),Z1546,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,Z961,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z3335⟩,⟨⟨Z509,Z4156,Z509,Z509⟩,(R u7 Z1146 7),(R u42 (R u36 Z2238 36) 42),Z3574⟩,⟨Z690,(R (R Z1313 u30 30) u58 58),Z2571,Z3791⟩⟩,⟨⟨⟨Z87,(R Z3959 u63 63),Z87,Z87⟩,Z878,Z1580,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1002,(R u37 Z1880 37),Z3397⟩,⟨Z547,Z1187,Z2349,Z3615⟩,⟨(R u7 Z722 7),(R Z1363 u28 28),Z2639,Z3837⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3980,(R u36 Z160 36),(R u36 Z160 36)⟩,Z902,Z1600,(R u57 Z3123 57)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,Z1054,(R (R (R (R Z2060 u100 100) u102 102) u103 103) u120 120),Z3449⟩,⟨Z590,Z1220,Z2427,Z3665⟩,⟨Z764,Z1461,Z2753,Z3881⟩⟩,⟨⟨⟨Z285,Z4001,Z285,Z285⟩,Z922,(R (R Z1655 u92 92) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z467,(R Z4126 u60 60),Z467,Z467⟩,Z1121,Z2170,Z3512⟩,⟨(R u109 Z632 109),(R u57 Z1254 57),(R u57 Z2499 57),Z3750⟩,⟨Z798,Z1530,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3925 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,Z1535,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z305 7),(R Z4010 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,Z938,(R u37 (R u1 Z1672 1) 37),Z3318⟩,⟨⟨Z480,Z4142,Z480,Z480⟩,Z1126,Z2195,Z3528⟩,⟨Z652,(R u121 Z1274 121),(R u121 Z2529 121),Z3757⟩⟩,⟨⟨⟨Z61,Z3943,Z61,Z61⟩,Z859,Z1553,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z340 7),Z4032,(R u7 Z340 7),(R u7 Z340 7)⟩,Z971,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3351⟩,⟨⟨Z523,(R Z4165 u60 60),Z523,Z523⟩,(R u71 Z1163 71),(R (R Z2271 u100 100) u106 106),Z3589⟩,⟨Z702,Z1331,(R Z2591 u122 122),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z883,Z1585,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1018 u92 92),(R u37 Z1912 37),Z3425⟩,⟨Z568,(R u56 Z1195 56),Z2371,Z3620⟩,⟨(R u71 Z739 71),Z1378,(R Z2646 u123 123),Z3854⟩⟩,⟨⟨⟨Z181,Z3985,Z181,Z181⟩,Z907,Z1616,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u42 Z450 42),Z4087,(R u42 Z450 42),(R u42 Z450 42)⟩,(R Z1097 u30 30),(R u121 (R u109 Z2102 109) 121),Z3475⟩,⟨(R Z597 u92 92),(R Z1232 u120 120),Z2479,Z3708⟩,⟨(R Z780 u48 48),(R Z1472 u30 30),Z2762,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1539,(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4015,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z947,(R u42 (R u36 Z1723 36) 42),Z3324⟩,⟨⟨Z493,(R Z4147 u48 48),Z493,Z493⟩,(R u7 Z1132 7),(R Z2220 u123 123),Z3563⟩,⟨Z670,(R u121 Z1280 121),Z2560,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z868,Z1558,(R u57 Z2923 57)⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,(R (R Z992 u28 28) u52 52),(R u36 Z1831 36),Z3380⟩,⟨Z535,(R u71 Z1171 71),(R u109 (R u101 Z2317 101) 109),Z3596⟩,⟨(R u7 Z707 7),(R Z1339 u122 122),(R Z2615 u52 52),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z888,Z1590,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4062 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),Z3434⟩,⟨(R Z572 u28 28),(R u56 Z1200 56),(R u109 Z2411 109),Z3653⟩,⟨(R u71 Z748 71),(R Z1388 u92 92),Z2688,Z3873⟩⟩,⟨⟨⟨Z247,Z3993,Z247,Z247⟩,Z912,(R Z1630 u30 30),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z454,(R Z4097 u60 60),Z454,Z454⟩,Z1103,(R u42 Z2130 42),Z3500⟩,⟨Z605,(R u57 Z1239 57),(R Z2485 u128 128),Z3715⟩,⟨Z788,(R Z1496 u125 125),(R u56 Z2767 56),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,(R u1 Z825 1),Z1543,(R u56 Z2874 56)⟩,⟨⟨(R u71 Z328 71),Z4019,(R u71 Z328 71),(R u71 Z328 71)⟩,Z954,(R u36 Z1728 36),Z3330⟩,⟨⟨Z499,(R (R Z4152 u48 48) u63 63),Z499,Z499⟩,(R u7 Z1141 7),(R u42 (R u36 Z2225 36) 42),Z3569⟩,⟨Z680,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2566 u58 58),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z875,(R Z1577 u63 63),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z996 u28 28) u52 52),(R (R u36 Z1843 36) u52 52),Z3386⟩,⟨Z543,Z1177,(R u42 Z2346 42),Z3612⟩,⟨(R u7 Z716 7),Z1355,Z2626,Z3832⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3977 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,Z895,Z1595,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4068,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1046 u5 5),Z2011,Z3443⟩,⟨Z579,Z1210,Z2418,Z3660⟩,⟨Z758,(R (R Z1392 u92 92) u123 123),(R u37 Z2712 37),Z3877⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3998 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1635,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u42 Z458 42),(R Z4118 u48 48),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1112,(R (R u42 Z2141 42) u58 58),Z3508⟩,⟨Z628,(R u57 Z1248 57),(R u57 Z2490 57),Z3722⟩,⟨Z795,Z1527,Z2773,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3939,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z847 65),Z1547,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z335 7),(R Z4027 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,Z964,(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z3336⟩,⟨⟨Z512,(R Z4157 u63 63),Z512,Z512⟩,(R u7 Z1148 7),Z2255,Z3575⟩,⟨Z697,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2579,Z3792⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z879,Z1581,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z369 71),(R Z4049 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1003,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3401⟩,⟨Z548,(R u56 Z1189 56),(R (R Z2353 u45 45) u48 48),Z3616⟩,⟨(R u7 Z723 7),(R Z1364 u28 28),(R Z2641 u123 123),Z3839⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3981,(R u36 Z161 36),(R u36 Z161 36)⟩,Z903,Z1603,Z3158⟩,⟨⟨Z441,Z4074,Z441,Z441⟩,(R (R Z1072 u69 69) u117 117),Z2064,Z3452⟩,⟨(R Z593 u92 92),Z1222,Z2462,Z3666⟩,⟨Z769,(R Z1468 u30 30),(R u56 Z2754 56),Z3895⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z924,(R Z1656 u128 128),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z469,Z4128,Z469,Z469⟩,Z1122,Z2174,Z3514⟩,⟨(R u109 Z635 109),(R u121 Z1265 121),(R u57 Z2503 57),Z3752⟩,⟨Z799,Z1531,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3926 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1536,(R Z2832 u63 63)⟩,⟨⟨(R u7 Z306 7),Z4011,(R u7 Z306 7),(R u7 Z306 7)⟩,Z940,(R u37 (R u1 Z1677 1) 37),Z3319⟩,⟨⟨Z483,(R Z4144 u60 60),Z483,Z483⟩,Z1127,Z2203,Z3530⟩,⟨Z653,(R u121 Z1276 121),(R (R Z2537 u97 97) u117 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3944,(R u65 Z62 65),(R u65 Z62 65)⟩,Z864,Z1554,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z341 7),(R Z4033 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z973,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3372⟩,⟨⟨Z525,(R (R Z4166 u60 60) u63 63),Z525,Z525⟩,(R u71 Z1165 71),(R u109 (R u101 Z2304 101) 109),Z3591⟩,⟨Z703,(R (R Z1336 u92 92) u122 122),(R Z2592 u122 122),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z884,Z1586,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z392 1),(R Z4058 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1020 u92 92),(R u37 Z1913 37),Z3427⟩,⟨(R Z569 u28 28),Z1196,Z2382,Z3645⟩,⟨(R u71 Z740 71),Z1379,Z2675,Z3861⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,Z908,(R (R Z1627 u28 28) u30 30),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z451,(R Z4089 u48 48),Z451,Z451⟩,(R Z1098 u30 30),(R u121 Z2106 121),Z3488⟩,⟨(R Z598 u92 92),(R Z1233 u120 120),(R Z2482 u128 128),Z3710⟩,⟨(R Z782 u48 48),Z1473,(R u56 Z2764 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z814 1),Z1540,(R u56 Z2862 56)⟩,⟨⟨(R u71 Z320 71),(R Z4016 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,(R u36 Z1724 36),Z3325⟩,⟨⟨Z494,(R Z4148 u48 48),Z494,Z494⟩,(R u7 Z1135 7),(R Z2221 u123 123),Z3564⟩,⟨(R Z675 u30 30),Z1288,(R (R Z2562 u52 52) u58 58),Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z869,Z1559,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z993 u52 52),(R u36 Z1836 36),Z3382⟩,⟨Z538,(R u71 Z1172 71),(R u109 (R u101 Z2320 101) 109),Z3609⟩,⟨(R u7 Z710 7),(R (R Z1340 u92 92) u122 122),(R Z2616 u52 52),Z3828⟩⟩,⟨⟨⟨Z141,(R Z3973 u48 48),Z141,Z141⟩,Z891,Z1591,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4063,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),Z3436⟩,⟨Z573,(R u56 Z1201 56),(R u109 Z2412 109),Z3654⟩,⟨(R u71 Z749 71),(R (R Z1389 u92 92) u123 123),(R (R Z2694 u100 100) u120 120),Z3874⟩⟩,⟨⟨⟨Z261,Z3994,Z261,Z261⟩,Z913,(R Z1631 u28 28),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u42 Z455 42),Z4099,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1106,(R u42 Z2135 42),Z3501⟩,⟨(R (R Z621 u5 5) u45 45),(R u57 Z1242 57),(R Z2486 u128 128),Z3716⟩,⟨Z790,(R Z1497 u125 125),(R u56 Z2768 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3936,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z830 1),Z1544,(R u56 Z2879 56)⟩,⟨⟨(R u71 Z330 71),Z4020,(R u71 Z330 71),(R u71 Z330 71)⟩,Z956,(R u42 Z1729 42),Z3331⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,(R u7 Z1143 7),(R u42 Z2227 42),Z3570⟩,⟨Z683,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2567 u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3957 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z876,(R Z1578 u63 63),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,(R (R u36 Z1844 36) u52 52),Z3388⟩,⟨Z545,Z1182,(R u42 Z2347 42),Z3613⟩,⟨(R u7 Z719 7),Z1358,Z2627,Z3833⟩⟩,⟨⟨⟨Z158,Z3978,Z158,Z158⟩,Z899,Z1597,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z430 65),Z4071,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1050,(R u56 (R u36 Z2023 36) 56),Z3445⟩,⟨Z581,Z1213,(R u109 Z2420 109),Z3661⟩,⟨Z759,(R Z1393 u123 123),(R u37 Z2719 37),Z3878⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,Z919,(R Z1653 u92 92),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u42 Z459 42),Z4120,(R u42 Z459 42),(R u42 Z459 42)⟩,Z1114,(R (R u42 Z2142 42) u58 58),Z3509⟩,⟨(R u109 Z629 109),(R u57 Z1250 57),(R u57 Z2493 57),Z3724⟩,⟨Z796,Z1528,Z2797,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z849 65),Z1548,(R u56 Z2883 56)⟩,⟨⟨(R u7 Z336 7),Z4028,(R u7 Z336 7),(R u7 Z336 7)⟩,Z966,Z1765,Z3337⟩,⟨⟨Z514,(R Z4159 u60 60),Z514,Z514⟩,(R u7 Z1149 7),Z2256,Z3577⟩,⟨Z699,Z1319,Z2580,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z880,Z1582,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1009,(R u37 Z1909 37),Z3408⟩,⟨Z551,(R u56 Z1191 56),(R u109 Z2358 109),Z3617⟩,⟨(R u7 Z725 7),(R Z1365 u28 28),(R Z2642 u123 123),Z3840⟩⟩,⟨⟨⟨Z162,Z3982,Z162,Z162⟩,Z904,Z1606,Z3166⟩,⟨⟨Z443,(R Z4076 u60 60),Z443,Z443⟩,(R (R Z1073 u69 69) u117 117),(R u57 (R u42 Z2067 42) 57),Z3458⟩,⟨Z594,Z1225,Z2466,Z3668⟩,⟨Z770,(R Z1469 u30 30),(R u56 Z2755 56),Z3896⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,Z926,(R (R Z1657 u92 92) u128 128),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z472,(R Z4130 u63 63),Z472,Z472⟩,Z1123,Z2191,Z3515⟩,⟨(R u109 Z641 109),(R u121 Z1268 121),(R u57 Z2506 57),Z3753⟩,⟨Z800,Z1532,Z2806,Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
