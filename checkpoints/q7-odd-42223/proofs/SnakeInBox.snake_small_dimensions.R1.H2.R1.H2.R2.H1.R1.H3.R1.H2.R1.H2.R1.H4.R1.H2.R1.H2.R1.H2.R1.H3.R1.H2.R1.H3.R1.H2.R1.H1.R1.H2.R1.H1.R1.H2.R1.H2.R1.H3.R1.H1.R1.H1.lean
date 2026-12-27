import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126457259802696) (lf 286725) (lf 286725)) (lf 1035923583015338118) (lf 53331750395921) (lf 974899)) (node (lf 1695889) (lf 12148170899) (lf 123159866671304) (lf 9445881518900173848766)) (node (lf 18143619751945) (lf 106115691372703) (lf 436900846807679008) (lf 3293515)) (node (lf 123705863954589) (lf 57729259970569) (lf 57731273269289) (lf 15033663584))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 15771984035) (lf 14295916691) (lf 1859763)) (node (lf 10805715085) (lf 1499191) (lf 14967070875) (lf 3178761)) (node (lf 10537361555) (lf 35738289045536) (lf 7181475939) (lf 3244399)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 16040960235) (lf 17046683688))) (node (node (lf 22541666164741) (lf 4228243495) (lf 52232641470535) (lf 16577781943)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 123709890928845) (lf 3326229)) (node (lf 2214846487) (lf 1630403) (lf 486444291670442020) (lf 1695879)) (node (lf 6778298403) (lf 1925339) (lf 1957999) (lf 12214460470))) (node (node (lf 1207006482650996740) (lf 4362477609) (lf 5973401673) (lf 884828)) (node (lf 30238650343447) (lf 1564735) (lf 105784551419033653416149022) (lf 3244351)) (node (lf 12819095703) (lf 117111478853765) (lf 4353900032388126785574) (lf 116558433779736)) (node (lf 125356406513796) (lf 13758931085) (lf 17248936169) (lf 126456722931776)))) (node (node (node (node (lf 1335429) (lf 704591) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 14027432137) (lf 811091)) (node (lf 1695919) (lf 1466531) (lf 1794139) (lf 141304358772929)) (node (lf 396334361072533512) (lf 12819292335) (lf 123710025212065) (lf 3342673)) (node (lf 106113677893785) (lf 3837319128084159971336) (lf 7047028777) (lf 12080021544))) (node (node (node (lf 4630683653) (lf 15301640278) (lf 4630683653) (lf 4630683653)) (lf 7315169293) (lf 51133264076821) (lf 1040503)) (node (lf 11879456905) (lf 34638307581975) (lf 1810525) (lf 3195149)) (node (lf 14698143899) (lf 141300197744825) (lf 13060772241828668530722) (lf 3252619)) (node (lf 11476967587) (lf 745551) (lf 16846250155) (lf 109963242962996))) (node (node (lf 40134926016521) (lf 11879702695) (lf 4353854988144777773126) (lf 1007707)) (node (lf 46732801122323) (lf 106115288719513) (lf 1008927827197329612) (lf 3326231)) (node (lf 6375596059) (lf 55530505183301) (lf 1062977070778040516) (lf 15301927012)) (node (lf 29139809902597) (lf 6241787981) (lf 13503584176538449985582) (lf 123157516910646))) (node (node (lf 112159850864772) (lf 12953460911) (lf 6510288981) (lf 572024230805094494)) (node (lf 47832447049751) (lf 69823350956079) (lf 123710025195679) (lf 3350935)) (node (lf 1318945) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 126454038577176)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 17248919761) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 15301640271) (lf 1335443) (lf 1335443)) (lf 3837138962656239321096) (lf 15101206673) (lf 2056439)) (node (lf 5435957261) (lf 3557179412) (lf 6376087635) (lf 3187075)) (node (lf 972865490711134344) (lf 17114325151) (lf 9445746397716005191888) (lf 3342685)) (node (lf 123708011454621) (lf 110514274869385) (lf 15638241481) (lf 13422362664))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 59376849469452) (lf 396363501956268052) (lf 8523800679)) (node (lf 7674638256168252833928) (lf 531454995955236886) (lf 53332555767885) (lf 3244303)) (node (lf 121506840682651) (lf 141300197630113) (lf 15772475619) (lf 1278087)) (node (lf 15235080355) (lf 1695949) (lf 7315742821) (lf 12080300084))) (node (node (lf 9740205152083120300036) (lf 12819226795) (lf 1777753) (lf 17114816731)) (node (lf 46732801122309) (lf 105565532897432) (lf 1826911) (lf 3277089)) (node (lf 3468267126628559306774) (lf 55531042086981) (lf 1062977070777794724) (lf 10200875032)) (node (lf 6778429477) (lf 7315628109) (lf 16040911023) (lf 13087801408))) (node (node (lf 647185) (lf 3691421747) (lf 5973385241) (lf 572022031244836926)) (node (lf 10256777044239291965458) (lf 11732417495893667069982) (lf 1008928926708908190) (lf 3342661)) (node (lf 35736342700049) (lf 1468220762757857351) (lf 9076870068535266164902) (lf 12215091254)) (node (lf 10846928735012546469922) (lf 778319) (lf 1153052362330144976) (lf 15436636262)))) (node (node (node (node (lf 1089541) (lf 17046683727) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 5704933395) (lf 2056419)) (node (lf 3288604689) (lf 12349513906) (lf 16846135515) (lf 3260675)) (node (lf 1269787) (lf 1581121) (lf 9445746397715736690848) (lf 3342687)) (node (lf 123708011454609) (lf 128107668906181) (lf 7315742763) (lf 704552))) (node (node (node (lf 1237127) (lf 139653412798566) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 120960776315090) (lf 7986798647)) (node (lf 5570207763) (lf 7010591510958326464662) (lf 12839366271999406669900) (lf 3178773)) (node (lf 990879889489084556) (lf 1153027620231053472) (lf 59930162274341) (lf 12886007872)) (node (lf 2751766563) (lf 1794255) (lf 893005) (lf 139650057355316))) (node (node (lf 684626317392527492) (lf 1450033) (lf 48934106603545) (lf 8188166236)) (node (lf 10182981059645284720644) (lf 137451705614490) (lf 53332690001951) (lf 3326247)) (node (lf 14966595743) (lf 11953940565911115702276) (lf 56631493189671) (lf 13087473688)) (node (lf 125906229436549) (lf 15906513101) (lf 9372022478413690945710) (lf 116561118134336))) (node (node (lf 1216014783430770704) (lf 3691405331) (lf 123709622493385) (lf 9445881521099734106334)) (node (lf 711652314142883974) (lf 12953575599) (lf 53332690051105) (lf 3162443)) (node (lf 10625612834976808763408) (lf 1035941177349128326) (lf 57731273498697) (lf 1278031)) (node (lf 100617059360931) (lf 1827023) (lf 1153052362061512880) (lf 116561655005256))))) (node (node (node (node (node (lf 141839281831940) (lf 139651399532616) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663461) (lf 53331750363153) (lf 1007715)) (node (lf 1302663) (lf 1499315) (lf 123159866671256) (lf 9408965512754617893054)) (node (lf 396334361072549908) (lf 140200686117047) (lf 436899747296051232) (lf 3342667)) (node (lf 106113677910169) (lf 3837319128084159971396) (lf 7047258185) (lf 15302099044))) (node (node (node (lf 1409392645) (lf 126458065109076) (lf 1409392645) (lf 1409392645)) (lf 128654538793122) (lf 14698569875) (lf 1728691)) (node (lf 11879456909) (lf 34638307680295) (lf 14698569883) (lf 3211529)) (node (lf 120407060603027) (lf 4362469408) (lf 6778806307) (lf 3285391)) (node (lf 3422871587) (lf 8560262142083443769480) (lf 16846266603) (lf 100067638165556))) (node (node (lf 40134925950981) (lf 7449468967) (lf 52232641470487) (lf 2056315)) (node (lf 945853788618670227) (lf 9076653868811560468630) (lf 123709890928797) (lf 3211543)) (node (lf 4228128799) (lf 1728707) (lf 486445941139210276) (lf 14228185172)) (node (lf 3557105701) (lf 1053962173398220994) (lf 69826438324327) (lf 13893025846))) (node (node (lf 86321394720901) (lf 3288670225) (lf 48934106505241) (lf 2089087)) (node (lf 47830836387863) (lf 35738356211759) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 14966579351) (lf 125907571875973) (lf 4353927054535982366758) (lf 10201251864)) (node (lf 1368103) (lf 15906611405) (lf 16040927409) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 1695830) (lf 1597573) (lf 1597573)) (lf 57727112241161) (lf 15101206733) (lf 811059)) (node (lf 927837191354318982) (lf 1466515) (lf 6376104027) (lf 17248821441)) (node (lf 119309428007063) (lf 12819292319) (lf 123710025179297) (lf 3195229)) (node (lf 123705863938201) (lf 3837319128084159954952) (lf 15638257893) (lf 12214255656))) (node (node (node (lf 4630814725) (lf 15435874390) (lf 4630814725) (lf 4630814725)) (lf 26391097933836) (lf 51132995510293) (lf 974951)) (node (lf 14026940553) (lf 279253416822489110) (lf 53332555817045) (lf 3326221)) (node (lf 14698111123) (lf 106115288670369) (lf 15504023779) (lf 3187075)) (node (lf 15235063971) (lf 876623) (lf 9224444023324234498218) (lf 12080242740))) (node (node (lf 40134926082057) (lf 12819243183) (lf 4353854988144777773078) (lf 8523833451)) (node (lf 29138736029701) (lf 106115288703129) (lf 1008927827197329564) (lf 3277083)) (node (lf 4228112407) (lf 55531042054213) (lf 1062977070778040484) (lf 15436144742)) (node (lf 55528894308389) (lf 7315529805) (lf 16040943847) (lf 125356540198966))) (node (node (lf 112160656171140) (lf 12953460881) (lf 53332287332377) (lf 572024230805094462)) (node (lf 10256632915856673923090) (lf 69823350956063) (lf 140202833862815) (lf 3178821)) (node (lf 35736342749209) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 139648178307096)) (node (lf 56628003282983) (lf 1695823) (lf 17248919729) (lf 1597526)))) (node (node (node (node (lf 1597587) (lf 15302516836) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 1728595) (lf 2023651)) (node (lf 2214731785) (lf 29140413874196) (lf 8255168603) (lf 3195139)) (node (lf 972878685320454294) (lf 140200551833775) (lf 8302034753247350751392) (lf 3211615)) (node (lf 106113677861009) (lf 128107668906183) (lf 128108541542600) (lf 647208))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 59376849420300) (lf 414379549934518292) (lf 8523800663)) (node (lf 1204243) (lf 531458844581478422) (lf 6510321749) (lf 3260687)) (node (lf 87971467575436) (lf 869299194036617376) (lf 15504007331) (lf 1105960)) (node (lf 15235113123) (lf 1679555) (lf 893035) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 16040452267) (lf 53332287348821) (lf 2089211)) (node (lf 10182836929063844724740) (lf 105565532881048) (lf 53332690034775) (lf 3211559)) (node (lf 10805829787) (lf 55531042021381) (lf 1892455) (lf 98966247473176)) (node (lf 6778298373) (lf 7315496973) (lf 17114718383) (lf 109964048269376))) (node (node (lf 385055) (lf 3557187619) (lf 6510288969) (lf 141304358756543)) (node (lf 100615582834835) (lf 11732696719620923834398) (lf 1144036915530023070) (lf 3211591)) (node (lf 53328528744465) (lf 1468229558850879559) (lf 9076870067985174806694) (lf 12886179904)) (node (lf 10847144907794660253730) (lf 909391) (lf 1153052362330144944) (lf 17047249022)))) (node (node (node (node (lf 872488965) (lf 17047347326) (lf 872488965) (lf 872488965)) (lf 1342130966160039970) (lf 6107619411) (lf 2056403)) (node (lf 5436088337) (lf 101167217918116) (lf 14832853147) (lf 3285391)) (node (lf 155037179559963) (lf 35738356162593) (lf 9445746396616225063072) (lf 3195235)) (node (lf 8265006124671624773776) (lf 128107668971721) (lf 7449960547) (lf 15033172008))) (node (node (lf 1368199) (lf 7449485359) (lf 118761551708356) (lf 7986667575)) (node (lf 3422740499) (lf 9076653869361651925158) (lf 123709890978005) (lf 3195157)) (node (lf 120956816408716) (lf 9445602264933327044768) (lf 486445941139456068) (lf 1597575)) (node (lf 29139809902627) (lf 1925327) (lf 15906726117) (lf 105565330604086))) (node (node (lf 900799099506311300) (lf 3288719401) (lf 53332287348809) (lf 999532)) (node (lf 1237015) (lf 137451705548954) (lf 69825498701855) (lf 3309867)) (node (lf 10671579287) (lf 117111747322053) (lf 61029808136231) (lf 109961363914776)) (node (lf 98967120789636) (lf 14027432077) (lf 16040960233) (lf 12885606464))) (node (node (lf 1187975) (lf 12282405043) (lf 123709622493337) (lf 9445881521099734106302)) (node (lf 819742003734659206) (lf 12953575583) (lf 53332555735073) (lf 3195211)) (node (lf 10625756950164884619280) (lf 1646665) (lf 57731273498665) (lf 1695900)) (node (lf 127005875298467) (lf 1958095) (lf 1153051262549885104) (lf 13422477384))))) (node (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 12396576851988690042896) (lf 1007699)) (node (lf 1433735) (lf 12282388643) (lf 119311240331416) (lf 17249067233)) (node (lf 396330512580509704) (lf 140200686117039) (lf 123710025212113) (lf 3178833)) (node (lf 123705863954585) (lf 3246987285079943315464) (lf 7047258153) (lf 15436316774))) (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (lf 7315267627) (lf 981901281160872082) (lf 1126035161941164210)) (node (lf 14026940557) (lf 34638307680279) (lf 16846119067) (lf 3227913)) (node (lf 14698127515) (lf 106115691389105) (lf 7181492323) (lf 3309935)) (node (lf 3615787041520735256611) (lf 8560262142083443753096) (lf 15906726059) (lf 105565196386356))) (node (node (lf 22541666230281) (lf 7449600047) (lf 47834326425623) (lf 1040507)) (node (lf 29138736029715) (lf 106115288719541) (lf 123709890863261) (lf 3227927)) (node (lf 6375612447) (lf 1859779) (lf 128108474179749) (lf 1106006)) (node (lf 2751766533) (lf 1679437) (lf 69826438291503) (lf 116560447045686))) (node (node (lf 112710479126669) (lf 4362477585) (lf 5973401625) (lf 69827243663423)) (node (lf 47832447000599) (lf 35738356211743) (lf 105785658223678075989245982) (lf 3309887)) (node (lf 14966841503) (lf 125908377247941) (lf 135805324288167) (lf 123155503644696)) (node (lf 30239321546787) (lf 14832738445) (lf 16040730801) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 15033172047) (lf 1204359) (lf 1204359)) (lf 216195324652584968) (lf 15101206729) (lf 679987)) (node (lf 1187857) (lf 1482805) (lf 6241869907) (lf 141304291655872)) (node (lf 119309428072601) (lf 17114325175) (lf 123709890961617) (lf 3244381)) (node (lf 106113677893777) (lf 114912455614661) (lf 128108608659657) (lf 12885426216))) (node (node (node (lf 11074084997) (lf 17046683734) (lf 11074084997) (lf 11074084997)) (lf 59376849469476) (lf 414379549934633028) (lf 974935)) (node (lf 11879587985) (lf 531458844581576742) (lf 6510321755) (lf 3162383)) (node (lf 981871590655615122) (lf 141300197695665) (lf 15772459235) (lf 3219847)) (node (lf 11476983971) (lf 876635) (lf 1941613) (lf 13893009460))) (node (node (lf 9740061028098951421956) (lf 16040468655) (lf 4353827965996922093590) (lf 8523833435)) (node (lf 46730922074117) (lf 105565532897460) (lf 995415378645057692) (lf 3178785)) (node (lf 6375596055) (lf 46734143692805) (lf 1044961022799544484) (lf 17046757502)) (node (lf 55528088969221) (lf 6241755205) (lf 17114718443) (lf 126456051843126))) (node (node (lf 253969) (lf 105564995960976) (lf 5973385289) (lf 572024230804963390)) (node (lf 10256777031044749778962) (lf 69823216672815) (lf 140202699612319) (lf 3195205)) (node (lf 53328528793625) (lf 1630279) (lf 8781695141208057757862) (lf 1277992)) (node (lf 56628540153895) (lf 663631) (lf 17248886961) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 15435874383) (lf 1597603) (lf 1597603)) (lf 468400752277372936) (lf 5839167571) (lf 2023635)) (node (lf 3288473609) (lf 3557064724) (lf 4501428942933745877018) (lf 3227907)) (node (lf 972878684850667656) (lf 140200551833759) (lf 9445746397716005191840) (lf 3277151)) (node (lf 123705863905425) (lf 119310502125705) (lf 1925227) (lf 1695784))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 119311307530437) (lf 8523800631)) (node (lf 1543675923) (lf 101717107957927) (lf 6510321741) (lf 3293455)) (node (lf 990879889489084556) (lf 1153027620231119024) (lf 15772442787) (lf 12080701492)) (node (lf 8338730055520019054755) (lf 1794253) (lf 7315693645) (lf 125356405981236))) (node (node (lf 110511187370117) (lf 12819226791) (lf 48934106603593) (lf 2056427)) (node (lf 10182981044251920580612) (lf 104465551409306) (lf 69825498701915) (lf 3227943)) (node (lf 10805829783) (lf 11953868503918762827780) (lf 61029942616135) (lf 100065759117336)) (node (lf 55528894275589) (lf 14027432133) (lf 140203773485287) (lf 12885549120))) (node (node (lf 647199) (lf 3557187603) (lf 6510288921) (lf 140204310257855)) (node (lf 100615985504407) (lf 11732696719070564040734) (lf 1843297) (lf 3227975)) (node (lf 53330676293657) (lf 1468229559387799623) (lf 1908841) (lf 1597596)) (node (lf 10847144912193109426215) (lf 1712335) (lf 1071986469257216176) (lf 13422420040)))) (node (node (node (node (lf 1409359877) (lf 14227783764) (lf 1409359877) (lf 1409359877)) (lf 11745452195) (lf 5839151123) (lf 2056371)) (node (lf 5436219409) (lf 12148162724) (lf 14967070931) (lf 3326211)) (node (lf 10671595675) (lf 4362584112) (lf 1859683) (lf 3309923)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 8255299691) (lf 15301640232))) (node (node (lf 1630343) (lf 4228243499) (lf 120960574963908) (lf 17114783975)) (node (lf 3025491222364862709779) (lf 9076653869361651925142) (lf 123709890977949) (lf 3227925)) (node (lf 120957017759884) (lf 1153027619828400288) (lf 486445941139456036) (lf 13422878792)) (node (lf 55528088969251) (lf 1794243) (lf 15906676941) (lf 13087719478))) (node (node (lf 900803497552822404) (lf 4362477615) (lf 6510288983) (lf 999516)) (node (lf 30238247673875) (lf 137450900242586) (lf 69825364451415) (lf 3326251)) (node (lf 12819095707) (lf 125907840344261) (lf 4353927054535982596166) (lf 10201194520)) (node (lf 125356406513826) (lf 14832738501) (lf 17248936173) (lf 123158187999296))) (node (node (lf 1302673) (lf 1482931) (lf 119311307448473) (lf 9445881521099733975230)) (node (lf 1253401) (lf 17114341567) (lf 436900847076180048) (lf 3244363)) (node (lf 10625756967207516225552) (lf 44535120453701) (lf 7047274569) (lf 14228357204)) (node (lf 127005875364007) (lf 1712209) (lf 1007735) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 14228774996) (lf 1204357) (lf 1204357)) (lf 57727112241189) (lf 12396644407632502292496) (lf 1007667)) (node (lf 1433759) (lf 12282388627) (lf 123159866572952) (lf 17249067201)) (node (lf 396334361072549896) (lf 140200686117023) (lf 141302345490653) (lf 3211601)) (node (lf 123708011454623) (lf 3837319124235667931144) (lf 57731139051561) (lf 17046929534))) (node (node (node (lf 2483200005) (lf 15033172054) (lf 2483200005) (lf 2483200005)) (lf 7315267621) (lf 1744981) (lf 2023543)) (node (lf 10805715081) (lf 30239992635415) (lf 9224371956933029675162) (lf 3326217)) (node (lf 10671579283) (lf 106115691389089) (lf 6913024035) (lf 3342703)) (node (lf 11208532131) (lf 647245) (lf 16040943787) (lf 13087703092))) (node (node (lf 40133852274697) (lf 11879702699) (lf 52232641372183) (lf 1007723)) (node (lf 46730922074131) (lf 101717107974297) (lf 121510330736797) (lf 3277079)) (node (lf 2080595991) (lf 1613893) (lf 130307497435301) (lf 15033491552)) (node (lf 6778331173) (lf 5436448837) (lf 13503516619794991923246) (lf 12214517814))) (node (node (lf 112710479093893) (lf 35737416572945) (lf 53332287332425) (lf 69826438225983)) (node (lf 47832446984211) (lf 69823350956087) (lf 140202833862875) (lf 3326271)) (node (lf 8191210140627843104918) (lf 125908377182341) (lf 135805726941351) (lf 125354526933016)) (node (lf 56627600613411) (lf 15906480269) (lf 17248919785) (lf 1597519)))) (node (node (node (node (lf 1335431) (lf 15034081376) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 14027399313) (lf 549504032302579762)) (node (lf 2214731789) (lf 3557179428) (lf 8255152219) (lf 3162371)) (node (lf 828750302635278472) (lf 17114325167) (lf 141302345474257) (lf 3277149)) (node (lf 123705863938193) (lf 119310502125765) (lf 15638257865) (lf 1597480))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 486415150853947404) (lf 414379549934632980) (lf 974903)) (node (lf 14027202705) (lf 531458844581576726) (lf 6241869909) (lf 3211535)) (node (lf 88521223397517) (lf 141300197695649) (lf 15369789603) (lf 10201653272)) (node (lf 12013854883) (lf 1486246157188972620) (lf 7315742821) (lf 116560312827956))) (node (node (lf 9740205143287027277828) (lf 11745452199) (lf 4353854988144777674774) (lf 17114816747)) (node (lf 46732801155093) (lf 101717040857240) (lf 1008927826794610844) (lf 3244321)) (node (lf 6375858207) (lf 55530236715013) (lf 1062975421309026468) (lf 10470227992)) (node (lf 3557072901) (lf 7315497029) (lf 17114718439) (lf 139650191573046))) (node (node (lf 385041) (lf 1466419) (lf 48933972287513) (lf 572024230268092478)) (node (lf 10256777044239291973655) (lf 69823216672799) (lf 1144037465621479630) (lf 3227973)) (node (lf 53330676293663) (lf 56630687899719) (lf 9076843046387410583718) (lf 12080873524)) (node (lf 56628540203047) (lf 647239) (lf 15638077617) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 15436734566) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277356552) (lf 6107603027) (lf 2023603)) (node (lf 5435957257) (lf 101167217918116) (lf 14967087323) (lf 3252619)) (node (lf 972878685320454280) (lf 9371810785588483047582) (lf 9445746397716005126304) (lf 3318163)) (node (lf 123708011454617) (lf 128107132035269) (lf 7449976939) (lf 14227767336))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 990910679573217476) (lf 7986798679)) (node (lf 3422724115) (lf 105015777091735) (lf 6241820749) (lf 3326223)) (node (lf 120957017759898) (lf 1153027620231119008) (lf 1876069) (lf 12214919222)) (node (lf 1351717) (lf 1925325) (lf 893029) (lf 126455917625396))) (node (node (lf 110511187435657) (lf 16040452263) (lf 5973401685) (lf 2056411)) (node (lf 10182981059645083369476) (lf 137451705614506) (lf 69825498701911) (lf 3309863)) (node (lf 12819112095) (lf 11953940561512800755716) (lf 61029808365639) (lf 105563317338136)) (node (lf 125906229436579) (lf 14832771277) (lf 140203773452463) (lf 13893107776))) (node (node (lf 647215) (lf 3691405347) (lf 5973286937) (lf 140203773386943)) (node (lf 100615985488019) (lf 12953575607) (lf 53332690051153) (lf 3342663)) (node (lf 53330676293649) (lf 927851487757353094) (lf 7047274597) (lf 13423050824)) (node (lf 10847144912193109418018) (lf 1695943) (lf 1153052362329948336) (lf 13893173320)))) (node (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 15772016811) (lf 14698586323) (lf 1859795)) (node (lf 2951695242168969035784) (lf 12349513892) (lf 16846151899) (lf 3350935)) (node (lf 120407194837147) (lf 4362584096) (lf 6913040483) (lf 3211631)) (node (lf 1335331) (lf 8560226109437932765320) (lf 7449960491) (lf 15435874344))) (node (node (lf 1122313) (lf 7449468971) (lf 120960776315076) (lf 17114783927)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 121510733455517) (lf 3277077)) (node (lf 1302559) (lf 1614019) (lf 468429893160960036) (lf 1105999)) (node (lf 3557072931) (lf 1925315) (lf 130307833233612) (lf 109963377180726))) (node (node (lf 1155085) (lf 35737416622121) (lf 53332287348761) (lf 8188166236)) (node (lf 47830433718291) (lf 1126004372394033306) (lf 69825364418591) (lf 3211583)) (node (lf 14966579355) (lf 125908377215173) (lf 4353927054535982596134) (lf 13892780056)) (node (lf 125355399856260) (lf 15906480325) (lf 16040960177) (lf 125357211287616))) (node (node (lf 1433745) (lf 12148170915) (lf 123709622395033) (lf 9445881521099197104318)) (node (lf 18143619768341) (lf 106115691372719) (lf 436900847076180000) (lf 3260747)) (node (lf 106113677910173) (lf 40136939708425) (lf 7047274537) (lf 1278038)) (node (lf 819750800901554310) (lf 53331750395977) (lf 974947) (lf 125357748158536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee3e3845d0f91 0x207a41ec35f086d 0x1d8a41fc81d08ba 0xaba420c45d08ea) (w 0xb94421c44b0c1a 0x1132422c0e909b2 0x211e31d80e508be 0x7b42af860b0559)) (q (w 0xefe1df80169093 0x22a425c1a90446 0x10f2426c18f0302 0xc44045484f8952) (w 0xc34f869c8623 0x214e2d6865a90a3 0xebc34a87290df9 0x215e1a888558006))) (q (q (w 0x1a5242cc2710521 0x1aba34ac0030d2e 0xc03c86930e5a 0x1c00881de8d2f) (w 0x21760e3853c90b7 0x108c312485f8a3e 0x218e208851690c3 0xa3a432c175063d)) (q (w 0x18e442448678396 0x21a612c85fa9093 0xab2435c1b7051d 0x16b432f486d83da) (w 0x21c60e8828e90df 0x1ada439c1c3051d 0x1bdc34fc0790d3e 0x21d62db865a8d6f)))) (q (q (q (w 0x198243bc4a90cb1 0x21ee2d688798952 0x18e42af860b0561 0x1ab439586a090fb) (w 0x152a43fc07900a2 0x177c440c20f036e 0x2002441c2590bc6 0x9f414b48858afe)) (q (w 0x22262108438910f 0xf0a445c4650ff5 0x157a446c4c5097a 0x574253488f83da) (w 0x224e26886689123 0xa6244ac4d709fd 0xb9c18e48978502 0x226e26184389133))) (q (q (w 0x227630f84350a99 0x1bea44fc3470875 0xebc450c6af0e5a 0x57c09648a380f2) (w 0x229e165878c914b 0x22a63c681970f35 0x30a455c5910f69 0x201c04548ad8842)) (q (w 0x187c21b48af8e86 0x22ce1af85491163 0x77a3f4c7e9002d 0x187c21d48b58352) (w 0x22e620f8438916f 0xb6245dc27f052d 0x55c04548bd85fa 0xb02125c24b117f))))) (q (q (q (q (w 0xbec04542c18c2e 0xa4e13882929183 0x230e181863f0cf5 0x231628f85770a7d) (w 0x1f7a463c35f0a99 0xb62462c7e1118a 0x232e15e88c98c22 0x21d2466c4210875)) (q (w 0x194c16f48758c8a 0x18fc18a82bc919f 0x234e173866a91a3 0x22a46ac52b0a91) (w 0xb8416c48d784a2 0x236e17b82bc91b3 0x237618283070115 0x237e206847f0a35))) (q (q (w 0x86a470c61f0871 0x86e11582330b32 0xaf2119c5b70cc1 0x55c46b4599861a) (w 0x19b246bc2d905ba 0xbe446048e389ae 0x47418588ca9183 0x62c08848e58506)) (q (w 0x23a600e829491cf 0xc42475c40d0a25 0x18fc15e4311861e 0x23be37d83ae91db) (w 0x22b2478c52f0a95 0xd7c2a448f38242 0x47418582d891eb 0x23e6303865c91ef)))) (q (q (q (w 0x1f72473c47f11cd 0x19b247dc1890316 0x19ba47ec6010c0e 0x10c2337c6710bfa) (w 0x11bc338c2910c1a 0x25c1c148ff819e 0x10542254901870e 0x165c2cd853a9207)) (q (w 0x241e322865a920b 0xeba484c51f0a79 0x22a348c6910df2 0x22a37cc0ad049a) (w 0x9a4045490b881e 0xc0c33d490d84d6 0x16ec2968548921f 0x1a2c0cb851a9223))) (q (q (w 0x245607a808a9227 0x245e2e585310ad1 0x15a248cc2fd0cf5 0x246e2e7863d06ee) (w 0x14ac1af858d0a99 0x247e1b28436923b 0x354347872b0d71 0x1c8c37149218006)) (q (w 0x1e417a89238d66 0x249e1658886924b 0xf4425685b3075d 0x782494c65d0cb6) (w 0xb62004c1dd0012 0xa520eec28305ee 0x160410941e1819e 0x56c096492b83da)))))) (q (q (q (q (q (w 0x24b631282df083e 0x24be2bd81ed041d 0x24c629e86030cb5 0x14f2436c63910d9) (w 0x24d632f89338c06 0x158249bc3630a99 0x1a6c37f493983da 0x1bfe387869b875e)) (q (w 0xc8a49dc1c5042d 0x33c218493d82d2 0x25060258108927f 0x1824218446f88de) (w 0x13e408149438a7e 0x1bf637e83ae928b 0xa724a3c62f0f9d 0x162c2a549498c3a))) (q (q (w 0x253613082169297 0x253e1ae85910a91 0xc8a4a8c415085d 0x1abc03c495384c2) (w 0x25561b785608d5f 0x255e072863b055d 0xa4a4acc60d085d 0x37434b495b8396)) (q (w 0x9c4147495d81c2 0x2586302842e92bf 0x21524b1c4b3085d 0x197a4b2c5250a4e) (w 0x188c21d49678c0e 0x7724b5c29b12d3 0x95445f496d8caa 0xe2245fc2bf057a)))) (q (q (q (w 0x11e421f496f8806 0x9c415849718986 0x25d60f182c292e7 0xeba4bbc27d0539) (w 0x121c21f49798e06 0x2286450807892f7 0x25f631e85cf0ad1 0x412352c7290d49)) (q (w 0x50c450497f81ba 0xb8415648a1875e 0x1bbe39486ee9303 0xa4c1c6090891) (w 0xeba347c72b0d1e 0x19b24c2c6490c8e 0x134c22449878c8a 0x23e414849898836))) (q (q (w 0x263609081369317 0xa424c7c5a70445 0x256623880cf12b2 0x14ac4be49918952) (w 0x2656322865c9327 0x132e26783b50995 0x132c0c48687066d 0x1f22265c2fd084e)) (q (w 0x70c26582c912be 0x26443ee87650f36 0x133e47c88728997 0x13224cbc8f9051d) (w 0x105422649998782 0x2676302842c9337 0xbf419c499f8cba 0xfec1fa85f89343))))) (q (q (q (q (w 0x19842dc89849347 0x1a7437487031252 0x34406481bf0006 0x133c3c9898b132e) (w 0x152a265c4cb0952 0x19fa34ec5bb0a5a 0xf0a33fc6810c22 0xce2340c3e30b9a)) (q (w 0x1424381c4eb121a 0x24a6344875f0e5e 0xc0c49486530cf9 0x132c4c887570d12) (w 0xc0c19b49298c7e 0x261634481970592 0x17341e184c50ee5 0x19ec24b87d70fa2))) (q (q (w 0x2614329863f0cfa 0x1a1418684cb1252 0x70c4af49298996 0x24a43c687bb130b) (w 0xdc01e83a2932f 0x11fc28c84eb121a 0x1cf24d2c1970d12 0x19fa4d3c7330b12)) (q (w 0x237433f49a989d6 0x221644287909357 0x26b619f83410739 0x22142c4857d0f3d) (w 0x1e3c446876c910b 0x49426283c2911b 0x1dc417e865305b2 0x21cc4af826f0f7a)))) (q (q (q (w 0x17344d7c88d0386 0x14144d549b187f6 0x1e742dd85f10822 0x21c43ca8733111a) (w 0x19fa438c68910e6 0x16b417e85f10a0a 0x12a443886070cbe 0x474486465f8d12)) (q (w 0x9bc17e82d90672 0x1dc44d788730c9e 0x1a243e187370f16 0x13ac48685f690e3) (w 0x19fa282c6890a0a 0x16ec28289ab85fa 0x21cc3ca8733111a 0x65c43845058d12))) (q (q (w 0x164c28282710eaa 0x246a282c9b10cbe 0x25f401d834107ee 0x18f42c5852b0ad6) (w 0x70c3ce465f8b9e 0x259c147487183a2 0x257c3e585b7111b 0x12a4282865f10e2)) (q (w 0x17ec24b86808a0b 0x11fc4d285190bf2 0x1d443c788a90b22 0x13d40e188710f2a) (w 0x146232fc40d0d12 0x65c23f82fd0e06 0x9c43aa87c30e6e 0x1414206865f051e))))))) (q (q (q (q (q (q (w 0x265c34489291322 0xbfc04544cb8996 0x170444945058602 0xf741eb839c8cbf) (w 0x1c0e06d844a8d03 0xb84449c5c10cd5 0xf8c2d083c29153 0x43a48dc5f90bf6)) (q (w 0x21cc3d0492981e6 0x12a447c865d0c8a 0x264617b833692cf 0x12a44ca49978592) (w 0x26be2e085f8934b 0x10b2265c4cb12cd 0x219a4b3c41508ae 0x5a419c49b184e2))) (q (q (w 0x163c2e785f89367 0x1cc4473872e936b 0xce2473c039006e 0x230419c49b785c2) (w 0x246e4d6891a9373 0xb844c3874d1181 0x26ee13882ac935b 0x126624c849b05b1)) (q (w 0x26f62348457104d 0x261a4dfc27110d9 0x47409949c189ae 0x11a423887649387) (w 0x251e3148946938b 0xb5616d861d05a9 0x1f3216dc2cf0665 0x111c2b049c78b1e)))) (q (q (q (w 0x272e154844c9393 0x1e2359c7230d65 0x273617989239246 0x1baa4e7c03f0221) (w 0xd1c4b349d18d22 0x27562ea867a93a7 0x275e356872b0d99 0x11224ecc07902f2)) (q (w 0x1e24edc4fd06fa 0x173c2f949d793ae 0x263c33d49dd8d0e 0xb5416c86170512) (w 0x9a4343890d023a 0x21624efc65305fa 0x185c16b49e1819e 0x27964ef89a093c7))) (q (q (w 0x279e13584110bed 0x16842d289e30cf5 0xf8c2fb45a18caa 0x173433d49e387ae) (w 0x187c30d85aa93d3 0xe401d82b893d7 0x6434a49ed8506 0x27c62c287de93df)) (q (w 0xec3a6863f0585 0x11c43b149f38072 0xb2419b49f588ae 0x239607a88e493ef) (w 0x23aa4fcc3b70445 0x1cb438f48eb88fe 0x1bee1d785c70df6 0x15424fdc65505ad))))) (q (q (q (q (w 0x179433f49fd8b16 0x19624ffc4eb0a2e 0x182c29e4a018c8a 0x281606782909407) (w 0x150a125c0ad0495 0x12cc32c4a078696 0x282e2e0855e9413 0xe1a506c1ed0425)) (q (w 0x1a2c28b4a0f8696 0x284e3228a089423 0xa50ac5ad1411 0x184c2a746938d26) (w 0x286607282b0942f 0x1a52491c92305e1 0x286e13a82730392 0x287631f86530d05))) (q (q (w 0x112a359c6b300f1 0x197250fc41501ca 0x147c2af4a2192c2 0x263e129898e9447) (w 0x176202ec03700b9 0xd041bb45d987f6 0xde61a0837886ef 0x13c2277c3f909dd)) (q (w 0xfe427944f187f2 0xdae19f836a89e7 0x20fa212c3430849 0xec0ff483f937a) (w 0x80601d820083ff 0x3e207dc03901f5 0xdc02c40f98072 0x16e01b805a80b3)))) (q (q (q (w 0x1be21b4c33f06d1 0xc3450e46f987f6 0x101e1f68406937b 0x1382271c3f109c5) (w 0xfc427244e187e2 0x171e1f985c689cb 0x1722202c3ed0809 0x15dc48445c987e6)) (q (w 0x232e14188ca9213 0x217a50ec459143d 0x115c4a8485f8af6 0x1bee1f986fa943f) (w 0x246a422c63b1089 0x116c4ed491b9346 0xe34c800293b7 0x1e234cc6b100f1))) (q (q (w 0x1ad403c46ad8d5a 0xebe38083ae80f3 0x14a2358c71b0a51 0x1cac35645298e3a) (w 0x1aa639686a88d5b 0x1bb235ac72d0d75 0x1cb438546bb8e5a 0x1a4e39686928ddb)) (q (w 0x1ac2380c72d11dd 0x1ca437a46b18e5a 0x1af639486bc8deb 0x1b52362c7290d89) (w 0x1c8c00146d58e52 0x1e638b80788007 0x1a9a1d7c717075d 0x1ba435546a78dd2)))))) (q (q (q (q (q (w 0x1b0637486c08d57 0x1b62364c6e90d91 0x1ba436e46d98dd2 0x1b9e37486e68dbb) (w 0x5a1a2c345002d 0xecc00b433f867e 0xd0e1a180168767 0x5a1a0c341002d)) (q (w 0x1f9c00b43bd877a 0x1c2e3f280168dd3 0x5a38bc78f002d 0x1fbc00b471b8fe6) (w 0x1c8e3ba80168e3b 0x5a394c7f1002d 0x1e9c00b472b8fd6 0x1dd63e880168e5b))) (q (q (w 0x5a3c7c7bd002d 0x1fb400b47598eb2 0x4e00983c2802f 0xf0a005c00b0785) (w 0x1cec1e14015802a 0xdc61f783708787 0xdd21b9c3ef06e5 0xfdc1bb437587de)) (q (w 0xde61fb837886ef 0x1ba21a0c03d0681 0x1d041e146e98e7e 0x1c2e39e870a8787) (w 0x1c6a38bc7330e2d 0x1d2438e471b8e9a 0x1c8e39887228e3b 0x1caa394c74b0e51)))) (q (q (q (w 0x1d0c3f4472b8e8a 0x1cb639a872c8e63 0x1e3a39dc7390ee9 0x1cbc3ac47418e6e) (w 0x5e3a380168e87 0x27923acc63b1439 0xcfc21e47758d0e 0x1e9e31182890f1f)) (q (w 0xb8417e89c11035 0x1f4600987308f7b 0x15c23f2c12b0779 0xaba2b6c56d0c26) (w 0x188c21e457184e2 0x1fa607d810e8fcf 0xb523f5c61b0875 0x1fb6460808b023a))) (q (q (w 0x23223f7c28b1159 0x194c45e47f18c2e 0x232632982d68fe7 0x23be32b87e505b1) (w 0x27061f183df0879 0x1a524f2c3e10879 0x77250ec27304ea 0xef2512c1250cae)) (q (w 0x233a513c28b0512 0x1892467c283061a 0x11cc3ad4a298a5a 0x11dc3fe4a2b88ea) (w 0x1d8a516ca2b0eca 0x1d6a517c46108ee 0x200a445ca2f1116 0x129a517c76b08ee))))) (q (q (q (q (w 0x11943b244a78cae 0x1d52518c841104e 0x1caa519c7c908ea 0x203a51ac74308ca) (w 0xb6251bc7f708e6 0x131c09080130caa 0x1d7a51cc28b0932 0x1c6251dc80f08ea)) (q (w 0x122c27080990d3e 0xc7c18e865d028a 0x1a5a38cc645130e 0x186c21c4a3d901a) (w 0x56c05f80fa947f 0x20bc2c2879a9483 0x18f42ea85689487 0x291e0e38216948b))) (q (q (w 0x15342a583df06d1 0xfbc35b83749493 0x7940dc82128d6f 0x29361a684329497) (w 0x1d6417084d10cf9 0x1c542704a4f92ae 0x1f4600a87d089c3 0x294600a80130e45)) (q (w 0x1cea507c587141d 0x294e00a80130016 0x54009800b0e59 0x295e20c842e94ab) (w 0x296602281730211 0x296e26a84db1145 0xdca52ec1ab0c49 0x238a52fc6990dea)))) (q (q (q (w 0x34442a48e38c66 0x298e12a820094c3 0x5400580130e81 0x5d43c04a658f86) (w 0x29563d68a5494cf 0x29a620286910e09 0x29ae17482eb0d31 0x29b61b685c10ad1)) (q (w 0x205a528c00b14a1 0x1f5c5294a6f8ae6 0x78c06d82c294a7 0x1f4600587d094e3) (w 0x83c28e81e30ad5 0x16342a44a738a7a 0x12ac2174a7586ba 0x1b540fb4a77882e))) (q (q (w 0x29ee180890c94f3 0x2c00a80130e2d 0xfc43344a7d8f2a 0x275c0be4a7f87e6) (w 0x50c0a2866c9503 0x12ac26a84949507 0xf342184495882e 0xfc42804a85885e)) (q (w 0xd143124a8787da 0x1040844a898686 0xa7c13d82d09517 0xb1414c4a8d853a) (w 0x149c2b04a8f84f6 0x2a4e02582129523 0x2a56107801f0429 0x40a4bac2e112e9)))))))) (q (q (q (q (q (q (q (w 0x2a660b68a978296 0x2a6e13d82c5052d 0x1bf254ec1bd0a79 0xbb43574a9f943a) (w 0x18bc3d14aa185de 0x2a960ba83229547 0x145a553c2590671 0x18b44814aa9881a)) (q (w 0x2ab620585169557 0x1f42557c263042d 0xc0c15e47d1900e 0x2ac631f827b058a) (w 0x9ec16283030575 0x68410a4ab38c7e 0x5ac18f4ab5842e 0x2ae60b88698956f))) (q (q (w 0x2aee0dc81e5041d 0x27fe19c89ff1219 0x1a5449dc0411275 0x29ec19b4abd9576) (w 0x152a53dc2c5067a 0x2a7255fc52b0b1a 0x1041ab4a9d8a46 0x274423781090866)) (q (w 0xa043a0443394ee 0xfb41f884fc93a3 0x2b06025838894ef 0x12e2476c30311d9) (w 0x11dc3fc46ff8dfe 0x2b1602583869587 0x2b1e0b680e1020d 0x2b264178685106d)))) (q (q (q (w 0x99c565c1710645 0x105e20b842c959b 0x250a567c597120d 0x228a4a1c353039a) (w 0x7ec2b54ad1848a 0x163c569c6410a66 0x97c174831c95ab 0x5ac175831e95af)) (q (w 0x2a9256ccad71146 0x12cc4ca4adb84c2 0x1bf4291869495bb 0x173432786788a47) (w 0x2b86304856095bf 0x83a571c23b0df5 0xd5a572c2430476 0x122c4c34ae78de2))) (q (q (w 0x215e54e885695d3 0x2172575c2790c1d 0x12c5254aed8a42 0x25e4375885106ae) (w 0x2b3456c4aef8d22 0x106620c843095b3 0x228a578c4b30cb9 0x17043344af3901a)) (q (w 0x18a432f85f095eb 0x2bde034813c8cbf 0x4f257cc38d0be1 0x3fc27f4afb87c2) (w 0x18cc26b89630896 0x183a57ec4b3082a 0x11644a84aff8b36 0x2c06257865c92a3))))) (q (q (q (q (w 0x217212bc25703fd 0x29b43344b038b6e 0x19a2536c6330892 0x19b2582c63309ae) (w 0x1914583c2e70c6a 0xc3431f89e89613 0x1532585c6550d0a 0xaca586c35f116e)) (q (w 0x9e43494b0f81ca 0x37c34b4b1184ee 0xa1c19f40df81c6 0x8840da4b13850a) (w 0x106c20e8854962b 0x9ec16382be962f 0x16c62d88aec9633 0xaec15e81fd1229))) (q (q (w 0x19aa48ac2c90a0a 0xf7451f4aed8c0e 0x188c44d4b1b8fd6 0x10341d24b1d88f6) (w 0x2c8637a86fc963f 0xaba46dc28311b5 0x88a591c27105ce 0x48416c4b25835a)) (q (w 0x93c5924b278516 0x1a4c3798370964b 0x52c36380ec9653 0x2cae15882ad0006) (w 0xb94596c16f063d 0x153c1b3833e965f 0xa74310828104fe 0x2cce23e843a9663)))) (q (q (q (w 0x10e259ac04b0715 0x7b450c4b378c46 0x2cee0ba83209673 0xda259ec36f0ab9) (w 0xdb42274b3f806a 0x17c412685d89683 0x1834225424d8bf6 0x39422f89570bb3)) (q (w 0x2d161b0843a9687 0x18925a3c64d0cd1 0x18242ae4b498a62 0x2d3632688a29697) (w 0x11225a7c0bb01d5 0x192c5a64b51882a 0x2cfe59f8548969b 0xa725a9c1c3042d))) (q (q (w 0x7ec1614b55836e 0x24825abc2850c82 0x180c32c4b598052 0x2d7636280ea96b7) (w 0xa425afc0b501d5 0x10f250dc2951436 0xbac4514b61868e 0xd7c21f4b6385d2)) (q (w 0x18740b188d096cb 0x24342f1890f0cfe 0x280c14748d18606 0x28740628290921f) (w 0x2d9e35786990d26 0xa5414780cb1439 0x2dae254843896d3 0x228a5b6c6030a75)))))) (q (q (q (q (q (w 0xc8a5b7c4d909a6 0x228a5b8c26702ee 0x2cbc1718b7382ee 0xa3a5bac31d0646) (w 0x1bf2101c2ad0406 0x196c1e88b77895a 0x192432e4b798cba 0x10ea5bec4ad16f7)) (q (w 0x6240894b7f8c2a 0x2e0e52081369703 0xc725bdcb7b16e9 0x228a101c2710406) (w 0x3343494b85878e 0x2e260828b87818e 0x18e4072836f1335 0x16bc0de88549717))) (q (q (w 0x2e36306844c837b 0x13fa5c7cb110d5d 0xac2235c46b0966 0x118c1b7844d0c1a) (w 0x19725c8c63901ca 0x8140824b9396d6 0x2d862548b60972b 0x2e5e0f481e50d2d)) (q (w 0x41a5ccc71309c5 0x16e44514b9b82da 0x197433086470c92 0x191c2d9865a973b) (w 0x12b425a8979173f 0xb8c172869f173a 0x2e860d0828e973b 0x255a5d1c36f0891)))) (q (q (q (w 0x2b842244ba58c0e 0x25c0498500974f 0x19e40b2867a9753 0x2dd25d5c5cf0c7a) (w 0x2dea5d6c4ad096a 0x197433086470b72 0x196a5bdcb9f175a 0x162c4c94b6d96da)) (q (w 0x2eb601083589327 0x242e4da8bab1215 0x22a5d7c3e106d1 0x18142254bb182fe) (w 0x172c298856a9767 0x2ec60c68bb0976b 0x2ede147860b0a7d 0x1a62433c60b10cd))) (q (q (w 0x53c34c4bb98daa 0x8e428184ff013a 0x45c0aa81149777 0x175c182867a977b) (w 0x1a3c37583548baf 0x24563208914977f 0x16dc14786070cb5 0x18f42eb4bc183a2)) (q (w 0x148629085228baf 0x148e2db81d1121d 0x2f0e34383030669 0xac25e2c9610cb1) (w 0xb2c14c4b95972a 0x75c45d4bc78502 0x157430186689177 0x2f261b7863309ae))))) (q (q (q (q (w 0x294215cc2c10571 0xe541bb42c18ef6 0x139c328867c872b 0x294623e843e8ef7) (w 0xe4e2b583930ae5 0x19e20adc15b01f1 0x19b25e5c3fb07f2 0x18d455086af09b6)) (q (w 0x2f3e2688702979b 0xc145e8c5d30cf5 0x2f5617b833497a7 0x1a0a5ebc2510445) (w 0x17143354bd9931e 0x56a5edc63105d2 0x2b8422640bf817e 0x2b8605f88ce82b7))) (q (q (w 0xafe01c803b057d 0x19ec33c816509e1 0xcd41828bb097bb 0xc3433d4bdf867a) (w 0x19143344be18ca6 0x238c302844897c7 0x147c4aa4be589ae 0x48409d45798af2)) (q (w 0x100c0bb850292ab 0xdde01e837697cf 0xaea5f4c3470705 0x152a5f5c2f70506) (w 0x2d2c2264bed8c26 0x23bc5eb82dc9697 0xa2c00880070782 0x6a4111412b8256)))) (q (q (q (w 0x2f5e17c82dd11df 0x226a5f7c4b312b1 0x4c38d4bf18c2a 0x14fa5f9c81b002a) (w 0x1a5a0eac34f03aa 0x10ea5fac0490086 0x744904bf786be 0x2fee053805a97f3)) (q (w 0x13ca5decbbd01f5 0x1045c74bfd892e 0x6b41004b8f808a 0x2c7e23f8b1e97ff) (w 0x2fce40d800b17e5 0xde2600c1210e35 0xf41ca4379807a 0x29162988a44872b))) (q (q (w 0x2aaa5f8c47b17e1 0x16f44a74aab88ae 0x29d62958a74929f 0x2c5224ac64d0929) (w 0x14ac4a54b158512 0x2f4e3438bd29297 0x1e9a095c6570255 0x192458047a78516)) (q (w 0x2e2e22a8b8a9603 0x228a15fc2bf117d 0x206445148bf8ef2 0x2d2e31b8b4a9807) (w 0x19a252dc3f114b5 0x11d454c4c058c66 0x2c3e31d8b0e9533 0x210a5a1c63b1685))))))) (q (q (q (q (q (q (w 0xfc45b748438c76 0x2f963198be496df 0x2bf24ffc68b13fd 0x17b44684afd88a6) (w 0x2eee5438bba91a3 0x301e1fb83fb0ad9 0x302601d803d0ad9 0x4aa29ac5351629)) (q (w 0x18fc468412b801a 0xd7c23e88b691a3 0x152258ac8f5116f 0x4942534c0b8c3e) (w 0x303e0af8132981b 0x2c8a608c1250275 0x7b41584b238c6a 0x291a609c2710c72))) (q (q (w 0x23f44364a478b0e 0x275e4eb817a982b 0x1a5260bc2c90579 0x198260cc1c90376) (w 0x15ec5814c1b896a 0x307e0c5898c983b 0x2802610c27f0531 0x18c09e4c238952)) (q (w 0x27ea613c18d184b 0x271c4bd49fb8b4a 0x1e2c2fc87c510be 0x271e3e4832f1412) (w 0xb62614c4f10cfd 0x21da615c657024a 0x132c3e248778b5a 0x131c25f8a64985b)))) (q (q (q (w 0x2992616cc2d185f 0x30b2618c4bd098a 0x8843a04c2d8632 0xb52619cb2705ae) (w 0x30b461ac8c1043e 0x1f0c5d88131031a 0x26943e74c2d8e6e 0x30b439b87c30eea)) (q (w 0x27a632789e8985b 0x1efa61bc6190cf9 0x15d41a38397166a 0x238c3e3439787fa) (w 0x1f243e78b358c8a 0xc40344c3985c2 0xc940ae829f0266 0x30e62618c3882bb))) (q (q (w 0x195461981d91661 0x16b42db87cb04fa 0x12a439b8c391402 0x1f3c6178c2d0f46) (w 0xcdc13588dc9663 0x1dd45984c39867a 0x30d2598c7370f86 0x2cc45d8818d0262)) (q (w 0x4c661787370f86 0x2cc617c821f05ad 0x1e43924c2f8caa 0x1f2c2db86589877) (w 0x1e8c254897703b2 0x1140834c3d985a 0x9143344c3f82e6 0x5cc4504c418cda))))) (q (q (q (q (w 0x2742450c4ff0cda 0x2bf43e349d184fe 0x274414c82cb0eaa 0x1f1461687a3187a) (w 0x27463e486450262 0x2f7c61c817f1219 0x1f0c4ef4bdf8d0e 0x278c2644c438e6e)) (q (w 0x2ec42e9867f092e 0x310c17e86870672 0x1cdc3e189d10f9e 0x1f0c3ba41318262) (w 0x274609881910e6e 0x19ac2e089e71181 0x251c3228a010b5a 0xce417089d10f9e))) (q (q (w 0x1a2c25487370f86 0x270a4e8c1310322 0x24341358c3d00d2 0x13144e887c30e6e) (w 0x1f3c32281310322 0x270c2e689a89387 0x2744486826b02ba 0x1a2c26281911862)) (q (w 0x1f0c61687a30262 0x173433f41318e6e 0x47409b415d8d0e 0x1f124e1c1311353) (w 0xb5c3f389d195e2 0xcc4608655043e 0x1cdc0458131027a 0x191434587c90f86)))) (q (q (q (w 0x29924f1c6870f9e 0x4c409b89e3024a 0x1a44e1890d1372 0x4c409e87370f86) (w 0x270e0eb89769373 0x1f2430d843d13a1 0xa2410e868b05ae 0x22c3a086450672)) (q (w 0x47409087cf121a 0x1cdc3e187751182 0x4f403383e1026e 0x241a4dcc9b90262) (w 0xb844c349d18b5a 0x218c19c84d113c7 0x1f3a4f3c26b0d16 0xb8459a4c2d8eea))) (q (q (w 0x299432a8c32966b 0x1e9c59a8c31824a 0x309c39b8af10f8a 0x1943e486450262) (w 0x26e40988137027a 0x2cd44a389e6966b 0x30b433189b90262 0x30c24dcc7370f86)) (q (w 0x241c3e749e78f4e 0x19544fd861717a6 0x17443e64b358b5a 0x309e2ba85770bf2) (w 0x180c3e685d1138d 0x1e2c0e38b031212 0xa624e3c32f184e 0x21d43e74c2784fa)))))) (q (q (q (q (q (w 0xf643e589c717be 0x2cd453285bd07be 0x6440c481310b5a 0x1f0c5d8817f121a) (w 0x271e4dc81250e6e 0x25ec59ac5911815 0xd9c4f34c2d887a 0x2f043e58c2d06ca)) (q (w 0x1f2439b8af10f8a 0x309c3d149e78c8a 0x4c45ef87cf13ce 0x1cdc3e181910312) (w 0x30fa4f3c9c71372 0x136c52d86c701e2 0x228434d8afd018e 0x16e42d984950866))) (q (q (w 0x280432286290b6e 0x174c61440f18966 0x10fc1cd897a8867 0x1d542fb85f3072e) (w 0x2c143e343979466 0x3c43e283970b82 0x5a43e08a330f16 0x243411a87c90eaa)) (q (w 0x1f3c32281890232 0x1f0c5d881250866 0xcbc0bf81910e6e 0x4c44e389b913ce) (w 0x17e41ec85f281e3 0xe6e3298bd28233 0x1f1409d80330fcd 0x2c9c3a0864515e2)))) (q (q (q (w 0xf6639b87c311ae 0xe5e3e289c1072d 0x4ec2d683db0bed 0x29943c583971412) (w 0xf6430d86430cae 0x1f240c48131065e 0x263c0c68c350322 0x5fc48682d5043a)) (q (w 0x3c43f8839b0f9e 0x1cdc3e189b91762 0xd940198068872f 0x241c3e585ad185a) (w 0x2bc409d87c51782 0xe5c3228c270f46 0x3c43f8839b0f9e 0x1cdc0c68bb10262))) (q (q (w 0x6443e481890f86 0x26e40c688c11372 0xb52078c7370f86 0xbf4464413185f2) (w 0x1a4c36981f685f3 0xf660638a56872f 0x2662219c0cd1285 0x2840344495876e)) (q (w 0x1122450c1370276 0x15842b186090cce 0xdbc31d846110da 0x25ba464c58103da) (w 0x12a4446496f8092 0x26661388956911b 0x29aa4dcc64511c5 0x17fc15649c794f2))))) (q (q (q (q (w 0x8ec10845ff8c16 0x161441042118486 0x180415549e78f2e 0x16143c442ab8566) (w 0x12cc33042b38f6a 0x295e483881a9467 0xeec1d881890581 0x18f45e54a798772)) (q (w 0x9e406e82b09797 0xfe41fd89aa97bf 0xb040c885169357 0xfe41d886590952) (w 0x19141dc83bb07ea 0x30c6170831c9853 0x206a18bc663062d 0xc7448382e10cfe))) (q (q (w 0x1d7a619c3f907f6 0x228a61ac80f10ca 0x2d41584c3d84ca 0x3116181867e9887) (w 0xfec32289bd1035 0x104c21e4c4787f2 0x312e34389aa9893 0x22624c0c98105ad)) (q (w 0x312c40d4c4d84c2 0x2dec3e14c4f920e 0x1a14407865b188e 0x268c52b826107d6) (w 0x20462787d704da 0x268e3ca85ad0112 0x184416b87bd1015 0x7fc0d881af0ad2)))) (q (q (q (w 0x18a41fb808907f6 0xfec62241af980e 0x2a6c3d641b187f2 0x295e0db89768f7b) (w 0x84a4d5c9ab1035 0x112c22482a906fe 0x182440584d711c6 0x150c3fb8a370c06)) (q (w 0x242440b858f10ba 0x18bc0e38575101e 0x31460258a46989f 0x30ca629c62d1015) (w 0x241c4d54c3384c2 0x268c2f38c330fae 0x26424d1c5ad0f2a 0xeec1d882c10312))) (q (q (w 0x29e419949918772 0x26ae32288e305c2 0x1a1c40d8c339016 0x17b640782c90bda) (w 0x26e41708a79066d 0x6c440d880f0592 0x26422f6c5ed1016 0x17b616485ed0d16)) (q (w 0x85c0db81c30f79 0x204c2c887f70096 0x206c12c8c290b6e 0x1d7c2ba868b0362) (w 0xfec34585f70bda 0x202a0d8c3f51346 0x12d454f47bd88ca 0x133c4398b9f095a))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c622499187d6 0xa5253cc3f907f6 0x70c4c88c458196 0x296454c892298ab) (w 0xfac4914a9987d6 0x205c2e187009247 0x1fdc202858f0e0e 0x41c25684b50096)) (q (w 0x5b407184ff0a02 0x1c1e26b83eb1246 0x1b8404e8c19042d 0x1140b982f10a02) (w 0x135c2ba870700da 0x2f8c6208a99018a 0x2a3c3d68c471372 0x18b453c881b09ae))) (q (q (w 0x1ef40d8880f1016 0x1f5c15085ed0ebe 0x2e3c493875e8363 0x1eb41078215036e) (w 0x17b61f582710546 0x249c3fb804b0ebd 0x70c40987ad0b22 0x83c10a81b7038e)) (q (w 0x313a370c2590aea 0x205c2c588130b6e 0x312c40d86e103da 0x248e1658c328e0f) (w 0x2c0a53cc04b0ebe 0xfdc1fd85730a3a 0x10744f7836a9533 0x30fc225843b0d32)))) (q (q (q (w 0x2bf426b80e5100e 0x2a6430a880b090e 0x29e4491875f158e 0x1f0c31783eb0762) (w 0x1fdc4098c4b1036 0x1eb2491c4f5146e 0x163c40989230a46 0x7b40f488170b16)) (q (w 0x15d438381e303ca 0x1f5c0d887c309ea 0x26ae16589aa9247 0x15d42c585231025) (w 0x28de222856093df 0x1644409851f0c1e 0x27bc40b88c90fee 0x26ac3d682710562))) (q (q (w 0x206c32285750c5e 0x1f5c27a87071896 0x26ae25984ce8e0f 0x202a4f7c2cb184d) (w 0x1c1e0d887c30e0e 0x2c4410980270209 0xbb41778bcd171e 0xfac15882ab187e)) (q (w 0x29e4072880a94f3 0x248c383875f1476 0x15d4625881b0c8a 0x6c43e1862f0fae) (w 0x7b4370470789ea 0x248e3e1858b102e 0x205c5e58c291035 0x204c2db81c7125e))))) (q (q (q (q (w 0x96434587c31246 0x78c0f68a6e9247 0x184430c83f707f6 0x17dc3e189230dc2) (w 0x6c4383880f0d16 0x1f5c4d183f507f6 0xb1c14c41b18f2a 0xa72383c27d0dc3)) (q (w 0x204136492384f6 0xaaa497c3190112 0x24bc2fb4a3b83da 0xfd41fd86630d1a) (w 0x13d40d883191346 0x12cc1a5899e925f 0xd41cc836a94df 0x29e621e84390a8a))) (q (q (w 0xb8454cc2610639 0x29e430a861b0d06 0x1e541fc83b107f6 0x264c2da88129797) (w 0x5dc12f88171146 0xfac18f831d10da 0xb5a1fbcb2f07ee 0x9f41fb82e111de)) (q (w 0x23e432186490c8e 0x2f2c25486610cba 0x206c3ca80890776 0x23be0d887c3125e) (w 0x25da5e5c1770d3d 0x99c34f48ef91de 0xfdc5ba897905c6 0x23e43248647079e)))) (q (q (q (w 0x12cc578899f0cc2 0x2cbc477880708d2 0x206c3ca83eb0f86 0xa721fbc1b1125e) (w 0x201c32e84a914f2 0x311c13d83b115e2 0x1b8461a48ef8c36 0x18fc477868305c2)) (q (w 0x24bc40d83f704f6 0x6c41fc83fb09ea 0x19fc12c8c3087ef 0xfe41fd86850bee) (w 0x85a477c9a307ea 0x1d7c3fb804b16aa 0x5a4289847b08f2 0x9841fa83f90646))) (q (q (w 0x1974254827b101e 0x1d7a497c575188e 0x12bc5cf8ad90dc2 0x23bc40d892f100e) (w 0xfac32d865d07a2 0x1e54623827b101e 0x2c9c15b80c28dc3 0x1b840d842b78242)) (q (w 0x26445146e187ee 0x8ec1e8848b1506 0x241c4ca831f0b2e 0xb9c44c866d0cd6) (w 0xfac477881b0c8a 0x203c62986e10f86 0xa3a1fbc1b107ee 0xb8443246e1943a)))))) (q (q (q (q (q (w 0x42400f8294925f 0xbac5fa4a798196 0x9cc13a831d042e 0x2b5c0e1887304c2) (w 0x204c2c887950fee 0xfac4778bc11036 0x10c10b48ef8aea 0x1fdc0e182611322)) (q (w 0x2f0440985910f2a 0x1eb4477880f0aea 0xa720d8c1b107ee 0x8521fbc2230352) (w 0x180c2af481383d6 0x2b660e1829491df 0x2644198801915ed 0x22404083b104da))) (q (q (w 0x197425482c10f2a 0x203c1dc83bb0762 0x1c1c3d64019988e 0xfac5bd40198032) (w 0x1eb24c8c80f04b2 0x2bde26787ad984e 0x12a41608b831701 0xee41dd83b115ee)) (q (w 0x301c59281ae8763 0xbbc2f688c9102e 0x1fdc4dc858905da 0x1f0c1dd847d1016) (w 0x201c2598af6835f 0x206c40783b1035e 0xcc419686870f2a 0x643e189910fae)))) (q (q (q (w 0x6c42f885f504b2 0x661fd83f51346 0x6be13d82c70535 0xc8c25481690a25) (w 0xcc61fa83f9132a 0x20400c868b04d9 0x6c42f885f50112 0x661fd83f51346)) (q (w 0x19a4224836f0b8d 0x1234245880b0fee 0x201c25c8479075a 0x12bc388872709ea) (w 0xba42dc88a30d3e 0x5ac18e8907173e 0xcc44ca832302e2 0x1f5c40d86450f7a))) (q (q (w 0xfac3458c530d0a 0x6c42f885f504b2 0x1d7c1fd83f51346 0x96455240818032) (w 0x1e5462a87ac8113 0x1d7c04487d7065a 0x17c42fa8081101e 0xfec1fa89a30362)) (q (w 0x36c22740198032 0x2260d681fe8103 0x75c0ec84210685 0xcb660c86fc8363) (w 0xcca198cbb903ed 0xb621d6c2c90312 0xca444343b197ae 0xeee07386928773))))) (q (q (q (q (w 0x1a5a1f5c3470a85 0xdfc2ae43f58342 0x314065885087f3 0x17b642886f687f7) (w 0x238234bc6f506e1 0xf242804711892e 0x63c09e475f89fe 0x1eb61a3838a8f2b)) (q (w 0x10fa24fc49f0c49 0x1c022a0c541068e 0x6442647bd895a 0x22e00c808a8f87) (w 0x235a3ebc0191181 0x6448647f78032 0xafe00c82be900f 0x1dd2405c0191359))) (q (q (w 0x644ef47758032 0x205e00c88dc901f 0x92a188c0190621 0x64282424b8032) (w 0x5600c80148a0b 0x28e23f6c0190fd9 0x64009481b8032 0x2e00c800a8027)) (q (w 0x27fa426c01914f5 0x6448a48878032 0x235e00c8bb09183 0x242a468c01911a1) (w 0x6461c48dd8032 0x140c24584e48033 0x1dfc31b87849217 0x24562e7856a921b)))) (q (q (q (w 0x264612c83fd0bf5 0xae24d1c1a703fd 0x2d9a4d6c1e305c2 0x12a409a49df8472) (w 0x28e60a5810693ff 0x189253dc361087d 0x543854af78506 0x2bde3298af68e17)) (q (w 0x17c25bdc58f12f9 0x16625c0c5cf0b1e 0x161429145998506 0x5400587289707) (w 0x5419f4bb18026 0xd941e18bb98026 0x101427e4bd786ce 0x301e00581da97eb))) (q (q (w 0x30a62c485850ffd 0x4c0058015002d 0x4c00a872a9863 0xd9c21d4c338016) (w 0x30e65eb854c986b 0x311e18682830585 0x10f2625c3cd0705 0x2f82627c439071e)) (q (w 0x3c43b84c538b82 0x1754298857298ab 0x2b0e2388ac298af 0x83262cc59715c5) (w 0x1eea4bac31d12ea 0x1a0a62dc7e30c6a 0x14c08b4c5d89e2 0x1704268867e80a7))))))) (q (q (q (q (q (q (w 0x28a45eb4c5f85c2 0x318e0fd856e98c3 0x2be2f880af0be5 0x1c72632c4bf17ad) (w 0x319e0058013002a 0x22a634c0130e85 0x2c9a635c1930306 0x193c4ea4c6d8ca6)) (q (w 0x1806300887293ab 0x31be32786510029 0x31a6005801518d1 0x1e62032c0650279) (w 0x132300c62d0c02 0x318a480c3871202 0xc241614c638a66 0x22a638c64103fa))) (q (q (w 0x23ca638cc7111ee 0x3032479c28301e6 0x1bec3344c73883e 0x2b743cb4c759882) (w 0x31e6016805a98ef 0x31ee03e8157021e 0x31d263ec8670a79 0x31fe25684b50b2e)) (q (w 0x1b6a640c4d7160a 0x4f402f821b00f2 0x5a40b7817714fe 0x21cc191860704e6) (w 0x2b5c4d282610386 0x5dc12089248db7 0x254c18e820f02de 0x200c2c482610386)))) (q (q (q (w 0xa8436d88191907 0x241c64087988db7 0x1e84640c645132a 0x241a36dc5530db6) (w 0x135c582899518fe 0x1b6c3dc86450f62 0x5dc4e346db8aa6 0x2b5c18e820f04e6)) (q (w 0x9840e1887312a6 0x1ddc3b687790b12 0x98410749c78aa6 0x1dbc4e3878698ff) (w 0x1bea36dc6db0542 0x271e25684b50b2e 0x19341b983c71641 0x2f944b384fd0c96))) (q (q (w 0x297a590c4d711c6 0x135c5a84a5f87de 0x3ac05d8290990b 0xbac59640bb96be) (w 0x1a84027820c81d7 0x2494068868f0482 0xc7414a827304ea 0x5dc13081c310e6)) (q (w 0x271c5f14b2d82de 0x135c56b8995120e 0x271e56e881d0f2e 0x3241e7832d051d) (w 0x19843238649065b 0x2bc44c5899f11f2 0x20643d088250966 0x1b6c23e8553138e))))) (q (q (q (q (w 0x2d3c30749c788a2 0x2c14471859b05d6 0x12ac3804b4f8c96 0x297a255c4ff0ebe) (w 0x12ac0b7817715ae 0x1bcc37b86c9169e 0x10546428aab06e6 0x1e243d887af09ae)) (q (w 0x11f44e387ab0f72 0xa8407e86db06f6 0x2982255c55308a2 0xa5436dc27304ea) (w 0x271e0e18873173e 0x29864ca84b7095e 0x1ecc3cd8b4f901a 0x27f44174c879066))) (q (q (w 0xe2c0db81cb068e 0x99c024809b042e 0x241c54185ad13ae 0x1ff42c4880d0c8a) (w 0x3f44a9883315ae 0x321c40f847d0f36 0x12ae22884ab0f66 0x12ac3ee8add0fc5)) (q (w 0x112c05a8c1893fb 0x18143678291051e 0x1bc62081790c0e 0x2640248b52990f) (w 0x321e64389d896a7 0x321c0a08bb31505 0x162426b87d516a6 0x2ece303887296a7)))) (q (q (q (w 0xa3c0e481bb1241 0x321e306841d0522 0x1b1c35986451881 0x2ecc4714c898176) (w 0x321c2258c890296 0x135c5a985010806 0x1f6423e87db0fa6 0x1f5415080fd13fa)) (q (w 0x1f8c3c687a508a2 0x12ae38384ab0fba 0x1cea4fec1b718fd 0x8025a9c1d703b2) (w 0x2ece16182d7049e 0x6b616181ad05ad 0x2c263fc2610429 0x29aa2f4c5eb0bd2))) (q (q (w 0x13fc5af81770d8a 0xbac26b8a1f1556 0x99c53445eb94ee 0x322e190875f0a02) (w 0x2d7a646c2650645 0x2d343598a850d8e 0x1bea5afc16f02ee 0x1d7c645825f06de)) (q (w 0x17145af83ef0642 0x238c337864b0c9a 0x2d7e1f7841509ae 0x1e14645c36f0eed) (w 0x2ece0d68bb2991f 0x5bc0bb81eb1249 0x2a640e18953041e 0x275a648c57f04c2)))))) (q (q (q (q (q (w 0xbac10b8c938126 0x70c64ac95315ae 0x3f464bc2611532 0x20c464cc57f101a) (w 0x326e41987b30f36 0x183a0bcc6cf02f1 0x254a367cb050aae 0x12d42568b9f16e6)) (q (w 0x259c196866096e7 0x262c30386470c92 0x20644168af10966 0x1b0c05d432d95ba) (w 0x12b422585c30e02 0x321c0758b05096a 0x2014322899509ae 0x2e8a64ec823103a))) (q (q (w 0x265264fc4d7190e 0x135c2244b7396e6 0x3ac56b8b729943 0x32965d482169947) (w 0x20544048bc90fe9 0x11f44428ca307e6 0x114415080fd193a 0x158a5e4c4ab065a)) (q (w 0x7ac18e8ca7848a 0x2ec36386b304be 0x1124226896f09b2 0x321c23e880306de) (w 0x20e441688250afe 0x3f41968bc91032 0xcb622884ab0542 0x2ee5bc86c50175)))) (q (q (q (w 0x2c141b785c3089e 0x11f43cc879109ae 0x3ac3228add0f2e 0xcb43d0879f0f26) (w 0x12ac22882a101fa 0x17ae25985ea865b 0x113c20e8b5d14d5 0x1ea41b7844912de)) (q (w 0xbac2f587af08fa 0x15fc3d884d71372 0x1eac3dc87b70f12 0x114415080fd065a) (w 0x99c4eb432d8956 0x326a5aec31d063e 0x2762196c4ab065a 0x13f45418bc98136))) (q (q (w 0x1f4a64dcc4109fe 0x1f6423e87db193e 0x1e343ee87e115ba 0x3f419687a50fc6) (w 0x2ffa196c4ab08a2 0x1c1c19644ab849e 0x2ffe27c831e865b 0x5a531ca631631)) (q (w 0x1e3a58cc1d903ae 0xdbc1c3478f8686 0x1dfc647844e993f 0x19b44d68560991f) (w 0x26b622486050c12 0x7c2654c4d70fb5 0x275a655c6930da6 0xc7c18e809904ba))))) (q (q (q (q (w 0x107405a844c995b 0x32c638f85c8995f 0x31fa659c1a71511 0x16b442f4c7f83c6) (w 0x2ece1418bb2996b 0x25d44e7c169139d 0x25d613081c312a6 0x70c4a989cf042d)) (q (w 0x273e196857f04c2 0x1dfa65bc36114a1 0x9d45fc4cb988ba 0x21cc10b829504e6) (w 0x3f45fcc2610386 0x112a65ec57f1977 0x2b7465e4cbf990e 0x330604e8500997b))) (q (q (w 0x170c45181770646 0x12b45ed8be301d6 0x135c22e8995096a 0x1e4c3cc8cc38c8a) (w 0x1ec265eccbd198b 0xb1c65e87ab1986 0x2efe1e78bbe997b 0x1012663c5911629)) (q (w 0x52c280844f06de 0x1b8c178806d1506 0x12b4348869b0e0a 0x310464d85c3096a) (w 0x135c22e89b9160a 0x1f5415080fd0fb6 0x32f665e82f18c8a 0xafa664c4d70895)))) (q (q (q (w 0x29e08a8113014e 0x20fc56e8c9d0f2d 0x17ac4dc42bf8aa6 0xa8407e87070f62) (w 0x327638387ae8bd7 0x3f415f883f0bd6 0x2fe43d842bf8542 0x15fc21380fd0bd7)) (q (w 0x273c06d8cbe907f 0x20fc26b842701fa 0x273c3d58cc2939f 0x11742f5483f907e) (w 0x15fc21380fd107e 0xafc66282830532 0x16441ce42bf997a 0x147c60e45eb86be))) (q (q (w 0xafe15f82f0907f 0x1eca178c2631949 0x1f743cd8c990e0e 0x219c29f42bf857e) (w 0x2fe64048ca2939f 0x321c2cb80bb0895 0x19144838be301d6 0x20543db8add0177)) (q (w 0x176260ec45d09ae 0x135c4ba887301b6 0x3074320828308ba 0x2dca2ecc0fd0542) (w 0x26e462082eb0f56 0xafc19685d90c8a 0x17663838bf909ae 0x17662ec82bf1901)))))))) (q (q (q (q (q (q (q (w 0x8524bac4a30849 0x2e7c63a4b739752 0x12b425a8bf98c8a 0x1f6c26b845d1936) (w 0x30763ea80fd0c8a 0x3072640c14b0895 0x1ff215fc5d9057e 0x325c2c48a4316ca)) (q (w 0x203407e89950952 0x1ecc5a7881f0f36 0xafc3ee879b065a 0x104c22442bf8e0e) (w 0xdbc04089ac8bb3 0x3cc08a49ad8afa 0x30762098438969f 0x3242643c0370229))) (q (q (w 0x1e8441c87e31032 0x324615f88330542 0x320e40c82a11905 0x320c1bd8b2d12a5) (w 0x1e8440c82a101fa 0x2cb615f87e31066 0xafc59687070f71 0x320e2598966965b)) (q (w 0x2cb615f8b2d1049 0xa54139827516b1 0x109c65d4b59851e 0x2cb440185890fc6) (w 0x21ec58a4c97857e 0x2efa58ac58d16ca 0x14f413982750052 0x219c14782950a7e)))) (q (q (q (w 0x2c5441b85850396 0x109c1968c9706f6 0x1e8464882bf165a 0x1c1c15f87b9057e) (w 0x1acc1338a94857f 0x3b436186c71622 0x23f41f985c509b6 0x21b451d884904f2)) (q (w 0x2d4c14e426783da 0x1b1e0ec8740865b 0x219e0ec81d70e2d 0x99a58acadd0f89) (w 0x1f1c3cc857f05ce 0x20ac15f87db01fa 0x112c5af87c484cf 0x2f9447e860510da))) (q (q (w 0x19ba596c4d711c6 0x181c1568c850ab6 0x3f45964b53960e 0xb9c58a4b2d88a2) (w 0x2cb615f8b2d162b 0x1e2c3cb82e716a5 0x11441338b2d09ae 0x186c0614b2d857e)) (q (w 0x157a5a9c121164e 0x147c5afc60f0cca 0x9f45a9832d0fbe 0x305448182e1054a) (w 0x1f640f6857f082a 0x114459687bb0f1a 0x135c15f82cd0216 0x7a437d4b2d84ce))))) (q (q (q (q (w 0x1934258866f055a 0x2c1c59086070c96 0x1f8441187cd05ce 0xdec59688150f3e) (w 0xafc13384d70902 0xd4c29f426788a2 0xafc58a8a988963 0x17040f1856c9643)) (q (w 0xabc0738b96965b 0x2c8463b4be5855a 0xab40f485c69643 0x238c47e866f0c96) (w 0x2646604c9189ae 0x85419689f0992f 0x2ea464b827d16a6 0xb8417682a914be))) (q (q (w 0xdcc37a87211922 0x135c4818c8501d2 0x1f6424087db06f6 0x154c59087bb0f1a) (w 0x114415f82cd04ce 0x6dc29f42678216 0x2722481c29d0a3a 0x15fc60a8a3b0bfe)) (q (w 0x26c4eb49c983da 0x15a40d3825693e3 0xf442a142578ade 0x1e6c62687dc9933) (w 0x329615f8ca38f92 0x1afc069426784ce 0x17b41b94cbb8006 0x1bd43908c908bdb)))) (q (q (q (w 0xdec3ed8c8506e6 0x1e943ec89bf0902 0x114415f8a990f76 0x2c52133c267184e) (w 0x1f62133c267057e 0x2f2427e448195ba 0x99c24049bf89fe 0xdaa133cca518ee)) (q (w 0x2f5c21e44818066 0x112c0758c88962b 0x1e8c26b80ba9793 0x114407e87c10f8e) (w 0xb9c10187b08177 0x2c2626b8b0898ef 0x2ee21380bb18ee 0x1f2a363c1d70d8d))) (q (q (w 0x2d4c3638c7790ea 0xb8414c829d0216 0x31343e389b904fa 0x2c243cc40bb8176) (w 0xafc05d8b098f16 0x23245fc40bb84ce 0x326c25684b504e2 0x3f43ea84d70c8a)) (q (w 0x16c44514bf98fa6 0x2d4c19687df05e2 0xa6414e810b036e 0x12b45fc87a504fa) (w 0x326c17082ef096a 0x162432289b91882 0x1e343ed87d309ae 0x3f405d87d50f76)))))) (q (q (q (q (q (w 0x99c23e8451057e 0x1dc205dc2bf1946 0x42e05d82bf189a 0x1db2133c16f1795) (w 0x2ec3b980bb0216 0x42e0f685788177 0x1ca2178c6c70539 0xa742bcc1d703b2)) (q (w 0x7360e684b09797 0x26fa258cca9130d 0x1f5407e84b31952 0xbb417787d908d2) (w 0x2c8415f87bb0962 0x26fe0f68a228963 0x2182511c2e70405 0x269421c48618516))) (q (q (w 0x26545ff8b069643 0x2f22583c64505ce 0x20ec5b8841309ae 0x3f43e08b210f8e) (w 0x2ec15f8b091446 0x21d441a483b8962 0x1c9c200869e9447 0x2c82200c5c70df6)) (q (w 0x9f414e86c70842 0x20ec58387a318ee 0x1c9e25880bb057e 0x1f7a011c0231241) (w 0x11745fc835f1362 0xcb401a88b49077 0x9f4593829d05ae 0x28fc21f883b0f4a)))) (q (q (q (w 0x26e464d82e10952 0x19143ed84d708ba 0x1f5425880bb01fa 0xafc393878d0f76) (w 0x2e9a05dc7270ee6 0x116e22d858106de 0x2ee15f80bb1945 0x12c650e81bf051d)) (q (w 0x1c9e0df81cf1241 0x20ee1f983f10cdd 0x257a20cc0c90831 0x160c48248b583a2) (w 0x10a62148994920b 0xdca583c6210535 0x8dc1fa4b098de6 0xc7418f89bb0132))) (q (q (w 0x26ee0248b9687eb 0xa72584cb091335 0x27f60f6827d13fa 0xd7c48e81b10875) (w 0x2c860ec829e8363 0x2d41fa4ba78e36 0x2dd21fac0270ae2 0x2f265978b9f187a)) (q (w 0x186c32b86551629 0x2dd412e8bc8962b 0x191c32485b917f3 0x20cc40c865d0cc2) (w 0x2ec3f182bf0f9e 0x2e7c1308b7497ff 0x12d425688190f42 0x1f8c15f87cf17fe))))) (q (q (q (q (w 0x1d8205dc0bb1066 0x326215fc475138a 0x2e7c37e49c5879a 0xa5449f802b143a) (w 0x256430684af096e 0x12bc54f49598522 0x2bca54fc98b0522 0x2e7c54f4af3895e)) (q (w 0x2ffe5d48106953f 0x157a61ecb9f1879 0x1c245fa4c778482 0x291a384c69f14b6) (w 0x15f41ba4bf584c2 0xb5a1c2c3850716 0x91c2fa4c8984fa 0x309a648c98f0446))) (q (q (w 0x7a45c74c9985a2 0x328e2da86589937 0x85a2d7c5af0cb1 0x2a2a652c04b0b12) (w 0xcc1b44a8b819a 0x32f62cd86fa9953 0x2b345cf84b715e5 0x1d9417582e9132a)) (q (w 0x2b7433183190176 0x32fe4bb87b295e7 0x2a32478c1d711e1 0x2bcc54c4cc1836e) (w 0x330e0b886ae95e7 0x2bce56e8af30f35 0x115620a84551745 0x2d720d5c1ab0689)))) (q (q (q (w 0x2d7656b831f028a 0x832662c04b0429 0x5ac55c4ccb83c6 0x33360a289d69573) (w 0x20241f983f11809 0x333e12c85f2980b 0x1c2e009800b0e15 0x328a661c16b1985)) (q (w 0x29c40834ca3896e 0x2d765ae866c94e3 0x30f2668c6410575 0x19ac18e84df0476) (w 0x12bc25b8645130e 0x8ec38c4cd3932a 0x2bcc27a8cd3063a 0xaba38cc6450cd6))) (q (q (w 0x9d41484cd39622 0x222064c0c919ab 0xf842404089849e 0x318e3208c628903) (w 0x275262bc63d18ad 0x18fc2cc49d58c7a 0x311e31f8c468b33 0x15c215fc4f5057d)) (q (w 0x18fc57b45718c02 0x2d3e1638b4e95ef 0x23da5a2c47d1689 0x18dc22a48f78506) (w 0x66343801888ab 0x2d4a4b9c60112e5 0x18ec0854b538516 0x32163198c848217))))))) (q (q (q (q (q (q (w 0x29ba2bdc57b137d 0x58463d446788ce 0x6b614281ac82c3 0x2e6a4dfc3ed13e1) (w 0xa1c15b49f181c6 0x29be1418c70856f 0x116a101c6010405 0x18cc4e4445b8c6e)) (q (w 0x10061f984009393 0x1c225cdc63b17c9 0x114c642470994ee 0x15ee31c857a97cb) (w 0x281a31cc45f13e1 0x97461e49f18b06 0xc7404c8ccc940f 0x23f41574c3d863e))) (q (q (w 0xaba0a3c149028e 0x5260a08a830c0e 0x2a2600580151511 0x297a060c0c112e9) (w 0x266c083804b008a 0x2bb44ab497588b2 0x47409c4aed8c6a 0x15f42bb87fe8273)) (q (w 0x324c66582ba98e3 0x254c56b82e105d6 0xa6a63dc2611532 0x10c4dd429b83b2) (w 0x195c5eb84369377 0x2152642c61b0caa 0xd8c58f4ccb837e 0xcfa58fc59100aa)))) (q (q (q (w 0x15246318ccd806a 0x318e295858b1296 0xaaa66bc367087d 0x2cb60728aed165a) (w 0x3366245841b0891 0x112a66dc4810279 0x2e344ab4cdd8836 0x30640628a1a971b)) (q (w 0x3945c64a1b96d2 0x306632b8624971b 0x101a66fc5bd0a91 0x25e2203c6ad0e0a) (w 0x1bfa670c5b90b66 0x26545cf8ce387a2 0xd3454f4ce5920e 0x338247fc0cf11fe))) (q (q (w 0x131c21e4a9f895a 0xf442458c5899cf 0x154262cc907132a 0xcc09e4ce98b7a) (w 0x2ecc47b80f88067 0x2c3207cc61b0842 0xe740558059005a 0x2d0a02cc35f0742)) (q (w 0x117c44a40ab89ae 0x16142c187908743 0x22560e589ce88bf 0x273e3e587070ecd) (w 0x12bc40889c70f39 0x273c3da8995096e 0x271e17388751042 0xc6405d8af30ec1))))) (q (q (q (q (w 0x1d0a4e7c6290cc6 0x1d9a579c00d000a 0x18a438c4ceb90ea 0x33b611d8c3c8e33) (w 0x3032677cc270ea5 0x12bc20b4c0d8952 0x19ac676831c882f 0x18a441d8ced930e)) (q (w 0x273c27a883b8c8a 0x330410b49c7938e 0x4f40ec80689983 0x1d6c3b4894b14ea) (w 0x23466085890afe 0x324c4eb85ad0952 0x254c483899502d2 0x271c4e784f50632))) (q (q (w 0xba4175874f0eba 0x190463d4cc184c2 0x70c64a857f0ed2 0x984660875305a6) (w 0x1d744e784f50632 0x31ee17387550506 0x1a5264ac35d19d1 0x73c10d44b18962)) (q (w 0x1b7404784b10002 0xc8c67088a30dfa 0x281c0648907173e 0x86e4ca84af096e) (w 0xa5236ecc7b0ea1 0x12c40688c7b839e 0x1d7436e87189983 0xba4175821a8dbb)))) (q (q (q (w 0x33a611082d68e33 0x33b6322862919d9 0x18a43228a7f0e31 0x156c2bf82148e33) (w 0x13445a8866918ea 0x254c0c58c9311d6 0x13d43c4876f04c2 0x18a453f82e905d6)) (q (w 0x12bc25487070f62 0x2e7c3228995096e 0x307c478874091d7 0x1c6447587710f46) (w 0x265425489070b5a 0x273c4e38b1f0b22 0xa5238cc2e70dba 0x115c3cc81c30852))) (q (q (w 0x1c1c3d844298e32 0xb9c3e386dd11d7 0x20ec38c84570852 0x1f1a214c9cf09ea) (w 0x1c1c3c4471991d6 0xbac174878b0436 0x13d43c98ced05ce 0x19146028a608437)) (q (w 0x7de1b781f691d7 0xe2410a8ab50db2 0x29863d4858919c2 0x9f43b88c1f05e1) (w 0x241c4df8a610e0e 0xc8c25484af1926 0x271c22b8c05132a 0xbac17382610c8a)))))) (q (q (q (q (q (w 0x10a410d88eb05d2 0x1c6436e89cf09ea 0x1b7410d82e711d6 0x273c27a883b139e) (w 0xbc659f854a8437 0x14ea214c3e11951 0x105c290853f037a 0x29ac55c8c8c837b)) (q (w 0x20ee3228a7e8e33 0x18a441d8a070645 0x23ae4ca84b7095e 0x2e7c47581711145) (w 0x20ec4ca84af096e 0x23ae17482eb0c52 0x12dc11d85971145 0x2654483866b095e))) (q (q (w 0xc7404c883b0c8a 0x18a4475831f02d6 0x191c1e7869a91d7 0x2c0432e8661133e) (w 0x23e40d28854939f 0x13443ac41a59602 0x29fe11c832294c3 0x281a55ac4b7140d)) (q (w 0x2ad44cf8661079e 0x2ad623882e51602 0x1a1433d863f0f8d 0x67c4c787a10f36) (w 0x9f416b86fd0d2a 0x2c0406380cd173e 0x11c408184b70966 0x2cfe32987a0963f)))) (q (q (q (w 0x52c0a78aab163d 0x2c7e59f82e1124a 0x7d42e4838107f1 0x1b5c39286ef06ae) (w 0xebc37e801d034a 0x52c083810307b2 0x89c1128925133e 0x17f430185b90b6e)) (q (w 0x2e7c58f865d0cc2 0x98455a84711602 0x29fc19188eb04ca 0x7d62dc8660834b) (w 0x1d6427187010e25 0x2c92112c8eb05ca 0x9403043818b4e 0x1892012c231045a))) (q (q (w 0xb5c212898f0366 0x194c6158b270cf6 0x1314032808a8463 0xfe625b81f480cb) (w 0xb8c5808b9f1146 0x10960d2817102d6 0x88c00b84951849 0x18c283813c8b4f)) (q (w 0x22c4de867b00c7 0x6b411a898f0e56 0x2fc4f9863f124a 0x2c9c08e87c7104e) (w 0xb8416b82d901fa 0x5a4475877f04fa 0x6940ba817102d6 0x76414e4507884a))))) (q (q (q (q (w 0x17f44258a8c8bfb 0x1aac01285b7106e 0x2c045cf83f912f2 0x1e1c4928b27046a) (w 0xb5c10c85070e9a 0xb84475831901fa 0xc6c0b8816b04fa 0x8c2212c425034a)) (q (w 0x1a143638347142e 0x16dc07f87cb0862 0x138c0128aab0b5a 0x1c044bc87130d56) (w 0x2c0420a827d084e 0x141e23883f9173e 0x26f433d8063077d 0x6b4045898f0446))) (q (q (w 0x5a428389f30c7e 0x2c9c07e80bf05ae 0x18e13e82d9023a 0x22c31f81ad0b4d) (w 0x47403187470f92 0xb5c0b48427164e 0x3f413e82d9017e 0x6b4585822280c7)) (q (w 0x18c53387710c7e 0x5d40b8816b11d6 0x9f416c80bf05ae 0x285c5d9406381fa) (w 0x17f463183471096 0x3fc1b688370862 0x2aac5a885ad0b6e 0x1c4c35584e3004a)))) (q (q (q (w 0x1e1c3808979164e 0x2fc031874d0f9e 0x23ac07e82d905ae 0x5d40b8816b04fa) (w 0xfe45cf8b01082a 0x8d411e84710c5a 0x2e7c1fc8225124a 0xb8447584251602)) (q (w 0xc6c0ba817102d6 0x2e7c3804063834a 0x6b617186af1602 0x200c112c5891989) (w 0x196c2db8837129e 0x6b44928241167e 0x195432b8bf3078a 0x18c30c86430ca6))) (q (q (w 0xc6c0b8816b11d6 0x1f0c0324063834a 0x19610e8221002a 0x2d420d2c4a11149) (w 0x11c440481ad8c5a 0x2a1a18dc3ef07e2 0xc6c031442582ea 0x281c56588a280c7)) (q (w 0x191c5c24507973e 0x2c0432e899f013a 0x12cc2388503154a 0x173c341409d82ea) (w 0xbd44e786e28b4f 0x1c4e259847111d6 0x8e4389814f08d5 0x1f0a389c175154a)))))))))) (q (q (q (q (w 0x131433f85170ba6 0x202445147478816 0x1e8c5f787c89097 0x273c6068a54914b) (w 0x1c543a386150b9a 0x138c3b7867d0cfe 0x1ec40728aab09a2 0x1cd43d586530d0a)) (q (w 0x23ac17289e11602 0x13d4238806305c2 0x1f04067895889c7 0x11c403184e30f46) (w 0x1eac04e87b289c7 0x229417182e513c2 0x215204ec06309c6 0xb4c2cc44e39602))) (q (q (w 0x1ec42688aab01b6 0xc6407e86850cfa 0x18c04e863f05c2 0x36c16982bc914b) (w 0x1d1c3d884d11556 0x187439a863f0d0a 0x1dbc328864f14aa 0xb8418c80fd114a)) (q (w 0x2a5a3a3c063013a 0x1dc47f48a58286 0x1b7c37582f506ae 0xac29c86930d1e) (w 0x78445286710cb6 0x181c1398275096e 0x23ac23882911316 0x1d1c067809d0542)))) (q (q (w 0x27415087128dd7 0x18c37587b30f56 0x1c4e2388958813b 0x1d1e5f7880d019e) (w 0x272012c23d0049 0x13c204ec6eb0e8e 0x1c4a375c15f0942 0x23ac389c0cf1032)) (q (w 0x23ac04e80630f72 0x2760e3820e80c7 0x1d1e1e180131511 0x13fc0af815913fd) (w 0x475c4d109e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220454363217924),(4,15302295717),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,1148524020200898694),(17,3099206139966084235277),(18,81002014753208285486506000),(25,990900230655549573),(41,7969822190145161535621),(44,70126147119328882098487448),(45,109960827576452),(46,109961364447364),(49,46733606772761),(50,68010120903944185524232326),(60,1824000733125787664),(64,5571448186699267104838),(68,12215214247),(69,95668115996806),(78,468429889805295654),(83,74356907728502485467472022),(85,4685909891718998056985),(87,1153052362330144913),(93,1144037463540572278),(95,10403119255),(96,14228807835),(100,5704687635),(111,215425142586392244015402713092),(117,69825498456095),(120,106115087179830),(124,609136020422298275815445733528),(125,100066162565266),(133,3800484190580187258921),(140,1153052362061488304),(149,1794195),(152,106114617524378),(156,990879889623326860),(163,4686004453566807531547),(164,4686004453566807547935),(173,292185285143085369019565654038),(174,1148547112495489214),(176,7379557918178792431769),(188,14610109554898071912464),(210,122606016749714),(213,1022407834921386116),(214,423386749323616326),(215,100617461989529),(216,69823915664425224804671622),(222,17282012686477014632390436164749901828),(230,3837377684775725506565),(234,3837377684774920298501),(238,137451906982042),(240,46732801245209),(250,753741),(251,727935039929924639850274021410),(255,100067236438178),(256,126455515504802),(257,292768064330965033),(264,4095645584566042001416),(269,954832945695694872),(274,328789163828887577),(280,77380661402815928370348189),(281,827484),(293,105015240040582),(294,77380624464303882124443856),(299,74357498236005667501949093),(307,15089873544343584096289),(329,30240126828564),(333,1031425481885761669),(341,34088551759894),(345,125356406022196),(347,9224317894493631389843),(348,855785096552431766),(351,116558433886297),(352,128657491853468),(362,12752076954),(365,58337681378907967349588120),(376,71335183677961896250147016),(380,140200686010538),(392,140200551514246),(395,7084410011900531949695),(397,5704900633),(406,8449473576405178662976),(408,252563344060155608334577418256),(415,887298196832829572),(416,109412279795844),(417,950348591616016516),(418,1022406185653944452),(436,954875284611965060),(437,1026932878649892996),(440,179226167279687),(441,179227241021511),(442,179227241136199),(443,1638599),(444,1884359),(448,16040419495),(450,98530701312902803938115592),(457,74357719596934553291792550),(458,14564253833),(459,30829600855720030204215300),(461,140204242903215),(464,4685909894469454659609),(470,7121298996998213705881),(471,1824016129241759820),(472,9224425985282399314074),(473,923326993851793540),(476,1157531219925573796),(477,14499532685342140456964),(478,986377388634980484),(479,1058434982672908420),(481,128657491853447),(492,414379549934166035),(501,887268507200036900),(506,2393517471524357842078643035291669),(507,1053941830553813163),(508,696397),(509,1842001386934575125),(512,274854729019146898384798203934),(514,1513254010118275088),(515,29017208394613596604317712),(523,50033685340228),(524,396363501016621075),(530,436897547668693017),(532,116561655931021),(537,31435797948646747076239365),(554,463922444504834121),(557,31133418946813199529615398),(559,13422633061),(563,55531847458889),(565,436900846605959193),(567,3136275277845557878804),(576,125357748953229),(586,129207650459860),(588,121510733267122),(591,9076816020391130185906),(595,999920078253867162),(597,15436439719),(600,218256615030788),(613,121501739647029),(615,6174449705),(624,14757827656764711682078),(625,32039670517602758412091396),(626,12913288357382577635358),(631,139653010940122),(632,123160269373598),(633,139652943790238),(642,869299743725060230),(643,27203708975713964016255001),(656,30529029805962833669799940),(657,6980149301),(660,14905446649199623692322),(666,129203757678755),(672,66498890031570548171751460),(694,1071984270166769830),(696,34088551882774),(700,8486533697737938059366),(701,495452590638030889),(716,140200082071702),(720,1153061708246114494),(723,9408965512754148131006),(727,67077390770268),(728,58830852235305),(739,1648378493627318318),(740,1648386740300103726),(747,9445881521098727104687),(748,7785057475544413298758),(756,9482693894969058492552),(757,8449581680390435315910),(758,3763460089244863840260),(766,125906229543045),(767,54429986775078),(768,974901),(796,436896994691325960),(815,77379960363496781145694330),(823,69826371108926),(824,396363501016621076),(831,1153061708313116862),(832,8560284664479895593158),(839,213857293451268),(840,1751958535203831884),(841,216056316706820),(842,218255339962372),(843,218258830065735),(844,1783468336479453200),(845,1806001730732277836),(846,129208187396260),(847,1842015131635269648),(850,3252489),(851,3350793),(852,3219725),(853,3350797),(854,1751943139087859728),(855,1765453937969971216),(856,14499618279578013556770),(857,1805986334616305680),(858,3219733),(859,3763523139640452431888),(861,3219781),(862,3252501),(864,3350805),(866,3252503),(867,8449428540408032542774),(868,3350807),(871,2576168112700459921436119235354674),(874,3252519),(876,3350823),(877,262470492295739762521602940949),(878,7822104104220903350296),(880,218256615178244),(883,3350847),(884,89070240825423),(885,15034212507),(886,3219805),(887,3252549),(890,3252551),(892,1076457628526428294),(893,4095654622005155168302),(894,1783483732595425356),(895,32040076413534074370113612),(896,1769972933713313868),(897,5571448186699267104850),(899,12282405017),(900,21103644608691702721597055422102224912),(901,1053962173263970376),(904,1022439725658210517),(905,1143983580289343513),(907,89070240825384),(908,119688341966159519813058585),(909,1144003375592931454),(910,1026909785281298532),(913,89070912028804),(915,3099291715506031206418),(916,1035916984536039526),(917,89070240825430),(918,810737003167514676),(920,954852191243370580),(925,864780198695960640),(928,819744202422255670),(929,729666712316706840),(931,9224480051020600803506),(940,423386199433338905),(943,436900846807654432),(954,1148524018590261382),(957,9445881518899301408958),(967,8117526748223073468548),(970,1013430872974696588),(979,990909028023451780),(982,7268485587786690797576),(990,14499618276828764553292),(993,1013405584475791494),(1000,1053962173800874068),(1003,106115691053190),(1010,986377389238960260),(1011,120960574849203),(1012,55617303037778584379998344),(1013,138003206545604),(1014,7121226932256075022470),(1015,117108324352147),(1016,16577446042),(1017,140200686010522),(1019,9224173766109469737094),(1027,106114751643782),(1029,9371815289185559822430),(1031,1148524019731112070),(1033,3837386664484639416328),(1035,1148524020670529670),(1037,995412628389208211),(1053,8523792463),(1054,8449599696438547857609),(1055,6913040425),(1056,10201342041),(1057,3468384250457521315862),(1058,3579064714899979952159),(1059,3579060208551909056537),(1060,4058752127206357917737),(1061,32039855021072293331976208),(1062,9445602261084834889862),(1063,117112082825309),(1064,224852409729028),(1065,1941626),(1066,32039854985043495507607556),(1067,147019596890410256223170415900510231085060),(1068,3691421716),(1069,15302172819),(1070,486445941139456041),(1071,59380540940329),(1072,1126035161941237907),(1073,9445746397716004733073),(1074,53330676531225),(1075,1031423831544315944),(1076,1153051262549884977),(1077,11073396786),(1078,463904850171019305),(1079,15905800284),(1080,15301255205),(1081,3557179433),(1082,1040485),(1083,15906611322),(1084,1810540),(1085,1941725),(1086,4058752127205888016406),(1087,193140408490553001469529890820),(1088,584377824689863794697106169894),(1089,72241767348670681707782182),(1090,15436677225),(1091,77077323026163812831330438),(1092,120960776315027),(1093,13423018073),(1094,121503283060772),(1095,35667370430758769427669033),(1096,75566055071195379099230367),(1097,1076430138118160446),(1098,468429891147571241),(1099,12349513875),(1100,69823350890544),(1101,1013428677710069917),(1102,8560320693827207323812),(1103,118761551708229),(1104,990904078744895620),(1105,32039854985043496313012240),(1106,396351403905458196),(1107,833265447134036008),(1108,1076465322825826422),(1109,1049449226176331828),(1110,959364587500781715),(1111,954858789118541908),(1112,1022438076189417668),(1113,71335183677958597983772873),(1114,6778445877),(1115,1031449123533430937),(1116,120960977666261),(1117,125906430894243),(1118,1148555356886417562),(1119,47152018080079915230937104),(1120,69822587350213885338714246),(1121,9445881521099196866743),(1122,8486529200179114410020),(1123,8560320698775009566884),(1124,38387195193896963911598121),(1125,855785096552333462),(1126,118761551593619),(1127,140200014856346),(1128,77077618052466853973205126),(1129,4686022498755333857335),(1130,1062977070912282820),(1131,869290396399935622),(1132,137450900111423),(1133,1107991623554752662),(1134,633902378359527612239668691078),(1135,9445746396615218036889),(1136,124809335472341),(1137,572024229395619902),(1138,828762947421708441),(1139,123708548112408),(1140,29139474128901),(1141,554664543257781436982483419168),(1142,9408708773487305965718),(1143,4538430527368699109414),(1144,1062977070777671843),(1145,959367336481202323),(1146,8707908163813708046537),(1147,137451235696797),(1148,753715),(1149,725165861937872960),(1150,69825297104947),(1152,5354813653491273922465216791248900),(1153,8375637058860205514820),(1154,499958389288804420),(1155,1040492),(1156,59380540940324),(1157,7099155351487940967603626408411166),(1158,15436316791),(1159,486445941139087396),(1160,129208187396292),(1161,8302025743848535761049),(1162,9408947490659057287334),(1163,1108014716520554694),(1164,9445881521099734106305),(1165,633895425966095133300089233584),(1166,1040457422299799716),(1167,8449599696438547857613),(1168,3099206139966084235268),(1169,12282405028),(1170,38084041293692784118841360),(1171,106115020128409),(1172,6789226065828122878088),(1173,3800358072196287201288),(1174,41543364900654399406619107127794524306),(1175,105009870544921),(1176,59380608049188),(1177,554002134774620196),(1178,486445941139406884),(1179,8560320698774203957381),(1180,35667149065323534627561513),(1181,468400752277266437),(1182,10805059632),(1183,3247009808025748152345),(1184,3246955742287815188500),(1185,31435797948646747076198405),(1186,29319956425911907836411924),(1187,17047142519),(1188,16845807780),(1189,129757876101284),(1190,468410098126192648),(1191,125909249663177),(1192,414379000178352148),(1193,4362412064),(1194,120956816351372),(1195,391847256133091353),(1197,454893802491289620),(1198,193135270555792614949463916548),(1199,3691421732),(1200,553993337607725076),(1201,436897548071485460),(1202,31133492715770148257153028),(1203,50583374045252),(1204,118761551593651),(1205,7969952814327645249700),(1206,129205569773722),(1207,31435650374687562276347921),(1208,1013427027637207197),(1209,30240126844950),(1210,19608181959034339802322495421376831510),(1211,1482916),(1212,1837526928123871308),(1213,8265132254051312369816),(1214,1148545463832297670),(1215,3246874668697624141832),(1216,75564431532481375549931558),(1217,4353877509441516658758),(1218,3691421737),(1219,69826907979838),(1220,4353868500592994476102),(1221,6174449684),(1222,120957017759891),(1223,16040419490),(1224,1153051262548844593),(1225,140203236565190),(1226,1040476),(1227,1153027619761160345),(1228,391847256133115929),(1229,4353827965997123420182),(1230,553993337607725124),(1231,50583441154116),(1232,1153061705292841120),(1233,100067236438181),(1234,1810559),(1235,13422878825),(1236,120957017776285),(1237,53332018634793),(1238,3732416491514034475475223639154761),(1239,1153049061915754607),(1240,55529028624425),(1241,1153027620231053345),(1242,9445881510651823202480),(1243,1153027619291398207),(1244,69825498636350),(1245,193140711054053807001964789769),(1247,3542139679013033197592),(1248,130306423800013),(1249,15369412771),(1250,468429892825489444),(1251,1026937271796375576),(1252,4685936913316762279977),(1253,292180448849484069200078495783),(1254,38084041298201331548536848),(1255,1805994034016723022),(1256,1941631),(1257,108308070064213),(1258,1153061708111863998),(1259,29017097570010325697363984),(1260,23576414872910430543740944),(1261,292183169190877664491053064261),(1262,9408902454662783312048),(1263,1582183945549855294934464673742852),(1265,105011884245086),(1266,990909030104408205),(1267,125358553505876),(1268,1153061708850094270),(1269,1071986469458567338),(1270,104465954168967),(1271,12953493657),(1272,486444290798067748),(1273,855784546460819582),(1274,10201276501),(1275,9445602264933259804825),(1276,112711620190370),(1277,130307900031154),(1278,6678189785673315573801),(1280,8523710556),(1281,486445941139071012),(1282,46732801359897),(1283,3320765255824458522654),(1284,67077457846357),(1285,8818075149170713051174),(1286,3837386668332527419400),(1287,30528623955072464741277704),(1288,8302034753246813757600),(1289,69826236915797),(1290,130300315967573),(1291,1112518865702125732),(1292,4353823444802960932889),(1293,218256615219225),(1294,218256615301124),(1295,50583374045204),(1296,50583441154068),(1297,126459139055718),(1298,120409476751517),(1299,120408536825988),(1300,9224480051571094864050),(1301,109961364119641),(1302,123158725328985),(1303,1144024266716463193),(1304,15033630809),(1305,7248552021),(1306,729666712316706905),(1307,292185285143130405016711774231),(1308,3246910701343672049672),(1309,463904850170945558),(1310,554626153516774707917492453380),(1311,138003475005653),(1312,12215083159),(1313,125359358812256),(1314,1148547113166889158),(1315,454903697760395272),(1316,70126147164364328548991108),(1317,468404600568045576),(1318,3394597273063909392389),(1319,5192928283521803088329183917916185),(1320,990909029500354713),(1321,1053962173263904832),(1322,1053962173263806516),(1323,1482789),(1324,3579064689608527872017),(1325,38387305919409498479771664),(1326,9224480037823776596131),(1327,3763460089245669244944),(1328,1004350551364132889),(1329,609136019610515430833447444630),(1330,1053962173263822902),(1332,32039854998555396720361488),(1333,14610393306415957008400),(1334,40878466961410817424006821977403351122),(1335,75566386945921430771073158),(1336,4989943235028163053393220659781640),(1337,40878588658345829868817308748528033828),(1338,1062976521022054601),(1339,53332488683599),(1340,396345906414428165),(1341,990910679573143685),(1342,128657491853352),(1344,29017097651082266016989200),(1345,572024230804463647),(1346,396363501956341780),(1347,53332220174368),(1348,619044377214654560520776073350),(1349,3247009785483343634437),(1350,105565264314520),(1351,12953510069),(1352,4353900032386247475235),(1353,3837251552646923583513),(1354,468400752277372933),(1356,4362584105),(1357,106115154485412),(1358,486445941138989091),(1359,1837528577861197902),(1360,14462819353826146312208),(1361,100067638698036),(1362,53330676416537),(1363,1153027620230922289),(1364,9445746397716005068960),(1365,51682885672982),(1366,9445746397716005101728),(1367,468396903650959368),(1368,1148524020133961878),(1369,1148524020133961894),(1371,35738288906265),(1372,14610172622886114959385),(1373,468404601037856803),(1374,119989724767243647712436242),(1375,1062976521022021796),(1376,31435318297265438485454873),(1377,116561655046169),(1378,31435318265738591692202009),(1379,3579064697305511960584),(1380,1157550457016320096),(1382,35736879570961),(1383,8523735147),(1384,274854728576339464525059440656),(1385,1071984270166646947),(1386,1071983718397567139),(1387,69823350825001),(1388,3557105684),(1389,53330676359193),(1390,8523620437),(1391,1153061708850094302),(1392,1148518521703170199),(1393,4095654622005155168305),(1394,499956736397221924),(1395,15052993565896005427204),(1396,572022030103961662),(1397,4501537032622733451283),(1398,4685968438514153873433),(1399,1182081069603937694219589158913201813185511428),(1400,8188076117),(1401,89070643503128),(1402,1076430138118160478),(1403,140202900865207),(1404,77380034168492421826535621),(1405,990904631185113245),(1406,572010484829167641),(1407,4501537039771236974642),(1408,745557),(1409,57181383442473),(1410,572024230268117079),(1411,124806919266468),(1412,970580657874948922719985008662),(1414,8560320693277451428004),(1415,391847256132993049),(1416,216057726263300),(1417,887309743919513732),(1418,138004079018197),(1419,32039744327098153717481476),(1420,8449617691592382103648),(1421,138003206545613),(1422,1013427026160492697),(1424,125906430894213),(1425,571992890495377430),(1426,15704875175),(1427,137451705442451),(1428,3173164278886158188548),(1429,2393537275542229060697059556999172),(1430,574474000999981850562608422937),(1431,53330676473887),(1432,1126029112412356783),(1433,959382182841319577),(1434,1062975420302434500),(1435,120960776315059),(1436,35667112099754152328241177),(1437,436884902143983641),(1438,35667370430758769427931209),(1440,7342335617775384059926),(1441,3579091736497542848537),(1442,959382182840967301),(1443,572022031244836955),(1444,9224480051571229081778),(1445,33249297426088779860983830),(1446,38387933023129164310626320),(1447,7969817698090406273160),(1449,104464141959315),(1450,12148162597),(1451,1040435979809480854),(1452,378340305407344664),(1453,7248568412),(1454,2576168112700201581438598411264024),(1455,2576158204948905274243567503949862),(1456,117112081981509),(1457,314468809833471633321965903888),(1458,1031445275444158665),(1459,193134666092882810383789850628),(1460,218256615178265),(1461,118761551708253),(1462,59380608049220),(1463,32040113316027771239383056),(1464,53330676359185),(1465,257520848090868980952139612177),(1466,262472608100391528860559532080),(1467,14610298741271021862988),(1468,1783492529762345038),(1469,1148544913740734662),(1470,794715),(1471,135804183290052),(1472,9445881513402145833161),(1473,6778429481),(1475,1769961385082691605),(1476,118780208786918950998032392),(1477,3800421139085892444185),(1478,35666558697440188184322073),(1479,193135270740314107678650736649),(1480,3800421132487614578713),(1481,118761551708282),(1482,2393542227302386215730607370190868),(1483,193135270371347694958948777988),(1484,14462814860124271362078),(1485,1764762772904203417283678754177028),(1486,3579019666808944123920),(1487,107),(1488,29140413898787),(1489,35667112131297494145056841),(1490,553990587083579417),(1491,76775238983076559679799422),(1492,436900846807162889),(1493,1153061709118496927),(1494,11953940565911115702281),(1495,954873085386924164),(1496,1053968771273293926),(1497,9224480048819698327702),(1498,1108014716520554662),(1499,468429891147571236),(1500,8634058123378244501636),(1501,119687235224578136406892576),(1502,65288783480748355504717960),(1503,32946327961800136819097604),(1504,827445),(1505,1148524020201087152),(1506,486439343197167636),(1507,106115020038291),(1508,29319771890910581945196590),(1509,8486533697738810474598),(1510,970583378695953346030840692752),(1511,8227927965295285297234),(1512,9445881521099733713071),(1513,1148555360443310255),(1514,1153027619828457648),(1515,1053968221517553861),(1516,77078245480477031539237026),(1517,572024229798092847),(1518,77380661420849021799104730),(1519,531454995149824019),(1520,1153061708850118839),(1521,69826908110942),(1522,572010484829167686),(1523,3579082729848782200849),(1524,7268485587786690797638),(1525,1107991623554752678),(1526,1112518865903722660),(1528,1112512817314111641),(1529,1144042962843959422),(1530,454903698901245960),(1531,1031443076219551945),(1532,32040113293504825300361271),(1533,109961968427140),(1534,139652943814814),(1535,29319919509874975954878481),(1536,9371675658906151977086),(1537,628911625031406149845175746576),(1539,8634058123377103904930),(1540,130857454854279),(1541,1062977070777917636),(1543,1004390688505438348),(1544,120960977182860),(1545,463901001746030614),(1546,4685936917165052977193),(1547,74356059205296692592320662),(1548,1108009767845642418),(1549,7248552013),(1550,120960776314963),(1552,12349513891),(1553,14832099436),(1555,1507509),(1556,125357748199465),(1557,120409275383965),(1558,71335072974976157388144792),(1559,129205569732783),(1560,1053965472738410592),(1561,128657491853398),(1562,1031443076219551877),(1563,9445881518899435651262),(1564,70730720768154582065520804),(1565,1652863947285708816),(1566,29017724903441614231683096),(1567,3579064689608527888401),(1568,572024230804963375),(1569,4353679326865300561939),(1570,29139474259973),(1571,140200014823574),(1572,120960574849107),(1573,31435502800738821360656454),(1574,69823350890537),(1575,990909030104375495),(1576,454903697760395289),(1577,1153061708849668207),(1578,12953501750),(1579,1148547113099509926),(1580,572018182417276977),(1581,1144019870683160640),(1582,631424986976139918658319663262),(1583,1153061699789250623),(1584,619044377030187124733630783666),(1585,71335146784458353721622662),(1586,8634107672321068671133),(1587,1053967671761666148),(1588,1053962173263577112),(1589,869290396399902854),(1590,140200484511891),(1591,140204578537635),(1592,125357748199527),(1593,999920078253891741),(1594,314473646569893875051563532364),(1595,35667370430758769427734575),(1596,109962236919945),(1597,3556933637),(1598,3984965149811403989028),(1599,752158316737929224),(1600,35666780062882019517390879),(1601,53332153114692),(1602,1130529415317094613),(1603,972878684850667655),(1604,137451705639082),(1605,900805694293991495),(1607,69520614028097080731041814),(1608,8707917172661021925538),(1609,29017097570010325697363977),(1610,1044961021390299300),(1611,436900846807425041),(1612,105565331562648),(1613,193135270740291588581002256393),(1614,954863736584831028),(1615,31435871735624143573909512),(1616,38387748641263419956805702),(1617,67076987985997),(1618,328789163828871193),(1619,35667149065308140994945062),(1621,16322195845417702990692356),(1622,3542126178661457707032),(1623,4353827965996116385811),(1624,1765480330611736622),(1625,619044375148389519241686073476),(1626,130299040931881),(1627,990909029500002437),(1628,10469777497),(1629,1918614519248672931844),(1630,4095636605957378244654),(1631,123156308951092),(1632,218258762801170),(1633,14462598670296438546457),(1634,3837251556495415623705),(1635,1062975420436652185),(1636,38387748641263419956805654),(1637,262470492037476325644956745732),(1638,887299847174111366),(1639,1153052362330144817),(1640,8523251547150365376678),(1641,14499672300780288917508),(1642,3556933651),(1643,1031445275444158597),(1644,4353850486194484994118),(1645,8412706199493961580701),(1646,4353854989794112364566),(1647,1044961022799618244),(1648,224307687669838),(1649,32947139726638968994431054),(1650,572009935274672206),(1651,959382183109755037),(1652,1126029112211030179),(1653,125354527154200),(1655,101165270728728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe4580831b0a0d 0xc7c18e816b04ba 0x1314556406380c6 0xc6e33c85cd0e8e) (w 0x141e55484850a29 0xc6e18d84bd10c5 0x218e2de85910be1 0xc6a47fc30d0575)) (q (w 0x19f42e983110f86 0x1d1a18dc6530cf2 0x134422a47c38b9a 0x26f6113865a92b3) (w 0x2e324f0c4ed0cf9 0xc445e849ff8c76 0xc341684a678116 0xb5c129868294ff))) (q (q (w 0x28409b4a97861e 0x12f41e140a18276 0x88c16e413b898a 0x3142584aad861e) (w 0x12b432e4ab58522 0xa3c5b486070dfa 0x287650e8ab49597 0x2ad637e864916f1)) (q (w 0x2c2e26384bf1861 0x10e258fcbd719bd 0x304259fc43b18ca 0x49409b4b51897e) (w 0x9945ce8864970b 0x332a5c6c1750646 0x2b2c06580c5095a 0x53c452875f09fe)))) (q (q (q (w 0x21945cf892502ea 0x5d4191826504ba 0x97418e4acb88ea 0x73c5b44b9d85c6) (w 0x2e43074a1d943a 0x2ade1728ab697a3 0x2fbe1f98c3b0b91 0x85a51cc1431471)) (q (w 0xb1415d4c058396 0x15f42b04c0d84f6 0x2ea608c62d06de 0x45a60fc19518d6) (w 0x193c5a44c2588f6 0x75c0ec83409693 0x125c21e4c3b923a 0x1a0c26387c298cb))) (q (q (w 0x29766378a5c8f87 0xc343e1c4bf0f85 0x130c278827b0c7e 0xc46594c6f897e) (w 0x58c09988ad0586 0xc543e1815902be 0x18fc3298c6f0106 0x2f623e1c27b053a)) (q (w 0xb5c47b81a909e2 0x248c31f827b061a 0xa72491c61b083e 0x121c1b0827b03be) (w 0x248c3e1843d0872 0x297414e4c6f858e 0x121c1ad827b18de 0x248c3e1843d0872))))) (q (q (q (q (w 0x6aa491c63f058e 0x2bdc59389f3006a 0x198c186865312ee 0x6ae3e1843d04f6) (w 0x1e343ab8c510fa5 0x16dc4984a5d8fbe 0x1614637c1c718a3 0x29bc0188794991b)) (q (w 0x3e403280bf0f1e 0x23dc61581ab13e6 0x25dc16b82d9164e 0x198c491830d0ca6) (w 0xb1c3e1863f04f6 0x3e60eb834280cb 0x2c9c0d585fd13e6 0x198c186865312ee))) (q (q (w 0x2a643cf41ab84f6 0x12c64f47958fc2 0x1960d580648f87 0x3e20d5c4790871) (w 0x19414c40f983b2 0x18f412b48f784f6 0x27ce2e785729247 0x29be3ef81c70f19)) (q (w 0x452643c039190d 0x18f44f94bbd977a 0x2c9c0908aac93e7 0x191c4514aad8ca6) (w 0x140c330865d0796 0x11d427f814f150e 0x2dc30743cb82ea 0x41c00e80d70172)))) (q (q (q (w 0x161c58140b78206 0x327e5cf8b788b0f 0x112c22480e914bd 0x112407385ec9953) (w 0x17b622b84151556 0x1bd407383730899 0x17b426e86fd10aa 0x16fa2f6c457082a)) (q (w 0xb622dfc3b50782 0x1864296822304a2 0x253c2dd8a5284a3 0xd7c30f841f1816) (w 0x245631e89149967 0x1bf2665c7d713f5 0x337e5cf8661096a 0x23fa676c1431925))) (q (q (w 0xa0c66848ff8c7e 0x1b7636e876099a3 0x281c63a84f90645 0x19140758629173e) (w 0x33c64ca84ad096a 0x33ce2a987650eba 0x1d3a67ac4d7089d 0x1cbc0d84cf78986)) (q (w 0x316418e4ceb99d6 0x191431489870cd6 0x1144675888a98b3 0x2d944454ceb8dba) (w 0x1d4c2288bc10ece 0x1502675c6dd19d6 0x33aa2a0c28f0c16 0x33ae36e8cf319ee)))))) (q (q (q (q (q (w 0x17e2679c6550c49 0x191c2d74cf7881e 0x316e62d80ba8b5f 0x33e644b88bb0e75) (w 0x113a67dc4d70eb1 0x3944ff8b4b18be 0xac41228b8e99fb 0x33fe0f68a3b0af6)) (q (w 0x2932662c5811989 0x2e243794a4d819a 0x53c52f8373008a 0x255c0f281ed03d2) (w 0x105422687590562 0x199c1794b8981ca 0x28ec2bd814f048a 0x2c4437986df06e6))) (q (q (w 0x10cc3ac844d1712 0x394232862f0b0a 0x17f467c4433882a 0x2452681c26f1a03) (w 0x78c0f687e10a56 0x9c468187a49a0b 0xb4421987df1712 0x11943dd862f01fa)) (q (w 0x9c414c87a48867 0x2efc29f4d0384de 0xdcc22686090a7a 0x7940f686930de6) (w 0x256c06280cb0562 0x119431785850396 0x308c21e453f81ca 0x1f8c46a85ad12b7)))) (q (q (q (w 0xd7c0f68d050fc2 0x1f7c15885911966 0x340c61387a50a7e 0xb4407284330fb2) (w 0x1eec3e9862f01fa 0x14fe2e78be08867 0x2ee61b0835b1771 0x3b25f0cceb0ed1)) (q (w 0x3b615882ad0296 0xcf419a81930fad 0x764583854e9847 0x10c1c44b0786ce) (w 0x228c35783ff0d26 0x71442a4cb392de 0x2c0436d4ceb8372 0xa3c5cf829507f2))) (q (q (w 0xfe458086fc8db7 0x34162588d03973e 0x1b6a683c0c901a2 0x73c68246db8faa) (w 0x34263ea80c90db6 0x342e26584c30fb1 0x314a686c5b7121d 0x182c3dd855d0c7e)) (q (w 0xdbc300828f12be 0x1f6c1bb89930fc2 0x342c34288df0fa6 0x16aa47dc4f511f6) (w 0x8844ca848b15ea 0x10fc470873b17ae 0x11ec4798a3f19ae 0x1f6424487bb0b5a))))) (q (q (q (q (w 0x1b6c672895f120e 0x1f5447d87e30c8a 0x1f7c27a8d0b0c02 0x1b6c3ec48fb9782) (w 0x1f4c685847f16ca 0x2f043ef88fb0b12 0x23ee22b81ac8db7 0x1b6a271c0c909c5)) (q (w 0x335236dc7570386 0x2ba46724c53818a 0x23fc51c87e3132a 0x98c11b81e316ce) (w 0x11dc0258ca50426 0x3f416986010faa 0x9bc4af87bb051a 0x25c2574c1c3051e))) (q (q (w 0x1624574497186be 0x2f043ef89710fa6 0x2ba63ec86db09ea 0x33560dd8273051d) (w 0x335457481c91889 0x1f6a36dcd090db6 0x84c10b823703ee 0x331c3e98589070e)) (q (w 0x32c00e80290eae 0x196c42a86d30b5a 0x181c13982750e02 0x257c1478295173e) (w 0x1f5426784b5095a 0x1f744d587d90386 0x2ba622e87da83ef 0x1f745e087df03ee)))) (q (q (q (w 0x18f45a441f78db6 0x23165aa88c48db7 0x13642ff83ff15a1 0x25bc4c483830ac6) (w 0x1f4c1b7845b1822 0x15fc0f688c506be 0x165413e86db0fc2 0x131c25f834714a6)) (q (w 0x1eec3ea84390876 0x2ba40fb87a511ee 0x32ca36dc7db0c5a 0x17fc158824501ce) (w 0x136430585270a4a 0x116c60889890ac6 0x162431681ed06de 0x4342958cda918b))) (q (q (w 0x194421e8c270c4a 0x25be31e847d097e 0x309c1f0810d0279 0x16aa568c4c7087a) (w 0x315c5ee80890bce 0x193c29885d5148a 0x1cea522c63d14a6 0xa0413f810d0066)) (q (w 0x12fc4b7843d184e 0x23143f08ad1148a 0x1b6c23e87d306ee 0x18b405d88f70f76) (w 0x1e9427a87d50fb6 0x77a36dcae903ee 0x4f44f98067034e 0x434263829d065a))))))) (q (q (q (q (q (q (w 0x309c21086230c3e 0x23dc1bb841f148a 0x13d43ed862d0176 0x4362db854280cf) (w 0xd1c1b287df14de 0x29142638067087e 0xddc2c488c50fc2 0x1eec20f87d50fa6)) (q (w 0x1e9427a80bb11ee 0x1f6c3168ae903ee 0x16dc49a40678db6 0x6c43ef8a6f0b0a) (w 0x11f40fb87a50e72 0xcb43ef496f80ce 0x12a44b787e1107e 0x19c210862314a2))) (q (q (w 0x1b6e0fb87a50db6 0x1f7c53785850219 0x19c36d834706be 0x1f8c1b98ca080cf) (w 0x1c0416880650de6 0x24d41e684ad0532 0x20fc2db85b10a86 0x1f543ef8a6f0b0a)) (q (w 0x104c31181f70f4a 0x19c57487db0c5a 0x7dc3d2837b065a 0xcb2086c4210c46) (w 0x1ef236dc4210c46 0x96c49a86af138a 0x29bc2db85b104c6 0x18e436d87df14ba)))) (q (q (q (w 0x4343e985890096 0x7dc3d287d50fb6 0x150a086c0670eae 0x29bc2db893516c2) (w 0x23dc3f146398fbe 0x28e43dd89870db7 0x18a436d47bd958e 0x1b6e56387bd0f76)) (q (w 0x28042548b15056d 0x33e416880650fc6 0x2a340eb81d90e76 0x12b436d88a28f7b) (w 0x1943f1899514b6 0x33e4131825b05a2 0x2a340db81d9194a 0x16e42d9804b0faa))) (q (q (w 0x16243ab86390f7a 0x1e945748067021a 0x23d2032c7d303ee 0x1ef62d686db8b22) (w 0x28043f188f70865 0x1f6c529852d0f7a 0x10f425484c7097e 0x1d5c0fb87a506be)) (q (w 0x161431c443386f6 0x43403284330fbe 0xd2c0de406580ce 0x31b419640679946) (w 0x1f8c3dd827b061a 0x2c0456e899f15de 0x1f543ab83d9149a 0x12cc23481f70f4a))))) (q (q (q (q (w 0x16e42d980650fb2 0x4362c485b70fbe 0x1afc19680b301a5 0x10b44e7802904fa) (w 0x3f43ea860512c2 0x12cc234865d0f4a 0x16dc3ef80650fb2 0x2282086c1f7021a)) (q (w 0x2ab409083b7092a 0x9f462d832d0bfa 0x19427a84338e0e 0x4343e9859111e2) (w 0x16dc3ef81f70f4a 0x186415b44958b5a 0x259c1a385491816 0x340439d82d10fb6))) (q (q (w 0x23c424a827d0bfa 0x1f7c08687d30b22 0x7dc3d285ad0b6e 0x43603287d90966) (w 0xcb46808a7f18d9 0x161442b42b784fa 0x10b406682b70fbe 0x191c3248bc507b2)) (q (w 0x28043f18a090c0a 0x7dc3d287d50eae 0x1943ec84b308d2 0x2d6c58142b7821a) (w 0x43431cc585092b 0x43603287d90966 0x9f414e81d70865 0x19415b810d0fbe)))) (q (q (q (w 0x1960fb87a509ea 0x18ac2be836f19f9 0x2ae41138322821b 0x1c620fbc815143a) (w 0x7dc174881516d2 0x7de62c82e9120e 0x85c0a182411925 0x196a15bc31d041e)) (q (w 0x2a219c65d153e 0x2ec238cc5bb0b7a 0x86a42bc6570caa 0x273e213896f80c6) (w 0x2916328864f1761 0x440798a630579 0x20d2526c2c704f6 0x1e1252ecc8d0af2))) (q (q (w 0x323441a4a6391ee 0x25dc2bc8a7f8f3e 0x2a7e38387688af3 0x20e2556c21b1045) (w 0x2c545934ad19446 0xb844ca84a90f0a 0x1f8403188230f2a 0x20e42bc8a9f15a2)) (q (w 0x18c54f457994c6 0x15e63f085791046 0x15e2531c5b716d9 0x91c1114579951e) (w 0x2a7e3ba8838848f 0x1e12568c2690669 0xbf441c4ae98322 0x8dc35b4aef8c8a)))))) (q (q (q (q (q (w 0x2db63098c3696c3 0x2a025e2c14f0895 0x11944154c378132 0x311661382cb0ed2) (w 0x12a462dc5ad1401 0x1b440be810698db 0x23426f86b3171e 0x7a417e87d71072)) (q (w 0x1d2c4ab82ab1086 0xb840728319102a 0xfda0bec4f50f3e 0x1fb408e82d90caa) (w 0xce4134826b100e 0x5f4345874b0322 0x1da44158c4504fa 0x309c2bc87cd0596))) (q (q (w 0x12645d8417d8f0a 0x2bbc41c827d0b42 0x16b425486591402 0x9f461587848933) (w 0x1b462d6865915de 0x22f613e81251179 0x9f414e85470b7d 0x12cc411841f087a)) (q (w 0x12640be88310da2 0x168441c45bf9762 0x16b432c8a0115de 0x1b4613e82f88b43) (w 0x8fc12d805f045d 0x6dc5e6813d0cd6 0x25dc046818d05c2 0x191413e8ccb05ae)))) (q (q (q (w 0x12b438086d11072 0x16943c285a1096a 0x12642df85950b46 0x20c43cf88150e96) (w 0x15e43e6862f02fa 0x394664405f8b5a 0x208c4e084131056 0x20c423a86451412)) (q (w 0x18bc165876902fa 0x16b42bc87cd184e 0x186c2788a96847f 0x1f9c0bf88d70c2a) (w 0x208c3c2813d1382 0x5f4418874b0966 0xf7c1f383e3076a 0x20d211fc23f1072))) (q (q (w 0x1e7c59386391796 0x196413e8aef0c86 0x17c3c285ad047e 0x20c426b882a80bf) (w 0x201a11fc83902fa 0xf5c1ed832b0272 0x4e61db824d0be6 0xff42f789b30a01)) (q (w 0x9ac1fb87ec849b 0x4e412685f704d2 0x2f8c17085c104fa 0x11d43a5823f130e) (w 0xb2c3b4817d1062 0x15e43e68c270c5e 0x20e43c283b700be 0x94c475867e8273))))) (q (q (q (q (w 0x1fcc0b488d7025e 0x9f43ba82f905fa 0x8fe268824c825f 0xed43c2812f0271) (w 0x5f441884750e96 0x4be61382cb0ed2 0x17cc2fb823f0cfd 0x4e619c88d70ba6)) (q (w 0xc9416c811d100d 0x215c13e8c270e96 0x6dc108423f825e 0xe241a386b70a9e) (w 0x164c025838b0a5a 0x15d41fe840f1002 0x136c2e085f30bee 0x2344c3866b1372))) (q (q (w 0x2bbc17e87d71072 0x2cc446b833905c2 0x20c423a879f0e96 0x18bc165876902fa) (w 0x17c2bc87cd184e 0x8fc097885704fa 0xb844dc882a80bf 0x2ec445e8c2b1072)) (q (w 0x20c413e885700be 0x17e3c2812f02fa 0x1614097c5b70929 0x1924256865882fb) (w 0x1a1c4ca88388423 0x263452e423f80be 0x8fc254878512ee 0x17c613832f0f3e)))) (q (q (q (w 0x8fe14088ac80bf 0x8643248ce10459 0xb8434f82d70866 0x2a645978b9d16e2) (w 0x25dc0db824d84c2 0x205405d86530f3e 0x18bc02f87e104fa 0x94e27a85790f9a)) (q (w 0x20541298b8d0ed1 0x17c3f085790f9a 0xf5e17082ae84a7 0x32621edc2d10531) (w 0x29721efc05f0af2 0x130c4bb879f1112 0x1e14129883108f6 0xb843ca425387be))) (q (q (w 0x1e143cf8a5d164e 0x94c55688390ca6 0x17c3f083df01fa 0x94e2db89f080bf) (w 0x17e13e805f0539 0x2d4409280311141 0x9c443543df876a 0x17c4af87b687ef)) (q (w 0x12660e1879e892b 0x17c3db8495892a 0x168622e882a8af3 0x52c04a801f13bd) (w 0x40c084831f0646 0xa44139829502ea 0x17c24c87b6803f 0x1e7c442894c8b4b)))))))) (q (q (q (q (q (q (q (w 0x16b45e08835198e 0x248400e86070cb6 0xa3c13980fd04ea 0x1edc2d28295084e) (w 0x6fc27145a580be 0x19841478027079e 0x181c3238961133e 0x16944118af10966)) (q (w 0x168402f87b7102a 0x1edc40a8aca89c7 0x15e4271876900be 0x138c40a8cf089c7) (w 0x15e623e8b0c89c7 0x1a1c09cc80f0271 0x198441c8aef0b5a 0x1f843a589950cba))) (q (q (w 0x1d2c09c45a189c6 0x1f8417e84e30fc2 0x31ea09cc78509c6 0x287464f45a58196) (w 0x20e42f7c6450b7f 0x1edc40a81390c73 0x4e63b4847500be 0x205409c86870c71)) (q (w 0x1f843b4805f0f6e 0x287466f413989c6 0x168425681390b5a 0x17c3db881508ea) (w 0x2e5a09cc7690f0a 0x41415880cb018a 0x2b1c1388601187e 0x12b456786fa8b43)))) (q (q (q (w 0x2c144ca8245096a 0x20ac54f864511c6 0x138c3f081890e96 0xeb209cc7850272) (w 0x161449843ad85ee 0x9ac3eb44e38b6e 0x2b4231cc337067a 0x18e40c688d70fae)) (q (w 0x19c401582948d6f 0xa0c16b467181a2 0x24c1c4479585ee 0x203e17089568fe7) (w 0x20c4345874b0d6d 0x1eda42bc7850272 0xc6a435c05f0386 0x1664415888b179e))) (q (q (w 0x9bc30689710c7e 0x21ac4af828f0f9a 0x20e434286010e96 0x1f843c2876903ee) (w 0x4e44188a7f10ae 0x7de3cf805f0f6e 0x208c03188570fc1 0x7820fbc76903ee)) (q (w 0x1da402f87b70932 0x20c43a588868637 0x230c16744998272 0x12ec5228bb10b9a) (w 0x208c0fb805f0982 0x4e4418868b0636 0x215c574849890af 0x126617e81391062))))) (q (q (q (q (w 0x165c2e38a1d0e41 0x1da43008c410cd2 0x20e4322805f0f6e 0x137467247698932) (w 0x191432d876910af 0xc6c24c8839102a 0x7da18dc82b0272 0x7de02f831b05a6)) (q (w 0x11ec66b88890e51 0xc6e0fb81391062 0x4414481a505b1 0xb5414581a48933) (w 0x19f424c898f05ae 0xc8a0d2c6530cf6 0x274c1ce4499856e 0xde441588230e53))) (q (q (w 0x103446f84a90986 0x12642ba888508fe 0x1e140c580fd102a 0x4e4418868503ee) (w 0x17c3db81c304c2 0x215c33447698f3e 0x16ec11089eb0b82 0x2224415841f1512)) (q (w 0x1d2c18d83650872 0x109c3228601102a 0x28fc21f8b1d17e2 0x20e455684c308f6) (w 0x17c3db80fd0ed2 0x1e1409c883103ee 0xc6e3b488391446 0x34123b4cd070521)))) (q (q (q (w 0x19c440a87858192 0x4e4418847b1046 0x17c3db845103ee 0x1edc439879e902b) (w 0xb243e6483980be 0x20e40b182710226 0x17c3db874b100e 0x1f840cb868b0a2a)) (q (w 0x20c440a81f70636 0x12543e648398272 0x1f5c41c833b0592 0x1d2c489868b0822) (w 0x20c40fb87e1032e 0x1edc26588150272 0x1eda24ac31b00be 0x1e7c254805f099e))) (q (q (w 0x44423087028f9b 0x10e402d882b0826 0xd1c44a883519ae 0x104424a8823087e) (w 0x145426888011226 0x1f3446f8885102a 0xc6c3f081970d16 0x1e7c0fb81391062)) (q (w 0x17e02f87b70c02 0x22ba09cc58518f9 0x1cd20fbc4cb0986 0x1d3439f82c50bde) (w 0x1cdc01c803b188e 0x29a464b8aa48637 0x14043af85c3095a 0x117439f8be30742)))))) (q (q (q (q (q (w 0x1439d817509ae 0xdec18d800f001a 0x190402f8627090e 0xec623874d13da) (w 0x1400680170072 0x3f439b8745001e 0x5d45b583a08637 0x1400682c50e76)) (q (w 0x22bc3a28615001e 0x125603d80850106 0x2bf424a85bf0e69 0x27b439f831b0c8a) (w 0x3c002800d002e 0xe401d8c470e9a 0x2ea18dc7370e8a 0x311c18d872f0592))) (q (q (w 0x27b431380390076 0x86c398431b8e6e 0xb2439d872317e2 0x3c002800d0e5e) (w 0xe401d8c470e9a 0x34391421b93da 0x1f0a24ac00f000a 0x11e421e873d068e)) (q (w 0x15fc24a84c31136 0x1cec03188af0e66 0x1ec0078005001a 0x17c30a80850106) (w 0x1d1410d84650c82 0xe241fe8a108b7f 0x1c0e0c8836f0096 0x1cf43cfc68b1551)))) (q (q (q (w 0x1d1410d84650e06 0x190402f87330afe 0x311c51284f30322 0x1cdc2df80390076) (w 0xc640fb80830636 0xc6c2df82c50e6a 0x27b4041807b010a 0x1400687230e6e)) (q (w 0x170c67141f7801e 0x19b4335890709ba 0x189c39f89cf132a 0x17c27a86450e8a) (w 0x86c4dc80168437 0x7dc17082f70e76 0x1400686410e8a 0xec623874d001e))) (q (q (w 0x241a0fbc7370072 0x18c39f899519c6 0x170c33684dd11c6 0xbdc39d86290cd6) (w 0x1914007800d000a 0x1d3414182c305c2 0x316401c803b188e 0x1cec3a282e115e6)) (q (w 0x1414182c305ee 0x311c3a6800f001a 0x1cca10dc0390076 0x3f405d84f516ba) (w 0xb8439f86450436 0xb0c17b873b0c52 0x3c00680050506 0xe401d8c470e9a))))) (q (q (q (q (w 0x1c8a0fbc73703ee 0x2d9210dc1110316 0x624391431b8952 0x3410d45bf821e) (w 0xdc00780050072 0x140068a3508a2 0x11743a24627801e 0x140068627002e)) (q (w 0x2d42254627801e 0xa840c482cc8e07 0xdc01c8111190e 0x14006872303ee) (w 0x254c3994737801e 0x44416581690e76 0xe40068737190e 0x1cde01b800f000a))) (q (q (w 0x25123dbc4b3002d 0x112a3e1c75901ca 0x40c45784f9183a 0x20c03d80e50f86) (w 0x12a40fb862f010a 0x1f3617087f08f87 0x19f23f0c4b30e61 0x112c26b871b0d0e)) (q (w 0x12cc45784390826 0x1ec0078005001a 0x200625480850106 0x3c002800d002e) (w 0x20c27882e10e8a 0x1d14072807b033a 0x1cdc57986270106 0x6760fb862f001e)))) (q (q (q (w 0x173409e83e10785 0x10fc173871b0d06 0x200439188af0e76 0xb84042807b0966) (w 0x39404184f1033a 0x18bc31384a90e8a 0x5c0fb873715e6 0x6760078005001a)) (q (w 0x12a40ce88b90fc1 0x3c002800d002e 0x3451f87e0833b 0x2006254800f000a) (w 0x3c002800d0f6d 0x7400186bf01ae 0x9dc13c84f9020e 0x3944ab8b431332))) (q (q (w 0x3400b874503ee 0x1f82001c00f000a 0xc0ce86150872 0x12a43a287c31002) (w 0x2bcc002800d002e 0xe313800f0e6e 0x1d6426b86870e35 0x7dc0078005001a)) (q (w 0x33820cec0630e72 0x181c13b865910a2 0x1cca27cc1f70e7e 0x18f402f86bf83da) (w 0x13e41588a4f0f6f 0x31c06680e5033a 0x135c38d895109a6 0x340fb862f0eb2))))))) (q (q (q (q (q (q (w 0x7da066c00f000a 0x33400b419d8f6e 0x2bcc0018005001a 0x17a066c00f0e6e) (w 0x151439e856f06de 0xa7442381df16ca 0x10e431184130c2a 0x3c00288e1087e)) (q (w 0x13e60fb803d0076 0x1ccc51d82e102b9 0xec62b805f03ee 0xf0c278815d807a) (w 0x1c8c27c84c7097e 0x394002800d002e 0x3c39b8af303ee 0x21404180cd115e))) (q (q (w 0x165420044f980f6 0x126c263855b0786 0x1c8c21c82b1160a 0x1834302841b05b2) (w 0x112c13e82e10826 0x33d417782ed09fa 0x13e43a684d70156 0x189c002800d002e)) (q (w 0x7dc07280030c5e 0x22bc007873715e6 0x1ec0428083019a 0x13e62c587488937) (w 0x297c604837d120a 0x17042ad874b0802 0x5cc302841b160a 0xbbc1d084fd0896)))) (q (q (q (w 0xac412084d719ea 0x189c4cc80e504e2 0x13c21d0c1f70c5e 0xec34185730e22) (w 0x173c31e8083007a 0x21404180cd115e 0x7dc4cc82e100f6 0x126c39a83a10e36)) (q (w 0x1cdc57980030e72 0x3c002800d002e 0x9c435f82b0819b 0x33402f81f701ca) (w 0x18bc39c849b0e6a 0x3c39b8af303ee 0x7dc17183ca819b 0xc8411b86ae8743))) (q (q (w 0x25c1d082ab19a6 0x13fc281801d09a6 0x5d44228103020e 0x5c39f80e5019a) (w 0x1cdc5798005001a 0x7dc3178627001e 0xf0a001c7450006 0x1d6445786571636)) (q (w 0x214041807b09ae 0x25e3a2865503ee 0xc04b86530e35 0x3400b873715e6) (w 0x1c8a001c00f000a 0x19441e1835b19ce 0x186c0078005001a 0x17c2ad82b0812f))))) (q (q (q (q (w 0x170422583930c1a 0x1d3458284d719ea 0x18443218655012e 0x7dc072803b0c32) (w 0x297c61f8732812f 0x18141588b050ab6 0x112c17682ef0c1a 0x39426b80ab19ea)) (q (w 0x3192066c37b03ee 0x1a0c60484f10732 0x1d2c2e7863d0106 0x14ea190c2e10006) (w 0x2ffa1adc9090056 0x1afc190439382e6 0xc04b80cd0e36 0x3c002800d002e))) (q (q (w 0x255c07282b10826 0x7dc31786270c1a 0xe661af843c8643 0x231a1d0c57f0e65) (w 0x219c3098a170bce 0x1cd4341867f171e 0x21f413885c1048a 0x7dc317873f0562)) (q (w 0x3c002800d0e36 0x25c35f835f05c2 0xe8422584d909a2 0x3400b80cd0642) (w 0xc2438483000a 0x7dc317862701ca 0x1cca1d0c00f15e6 0x1cfc1d0874919fe)))) (q (q (q (w 0x120c190844b09b2 0x2bcc0728003090e 0x5c0fb862f0c4e 0xe860078005001a) (w 0xe843a5863d0b4d 0x25c066871b05c2 0x120c190844b09a2 0x2bcc0728003090e)) (q (w 0x5c0fb862f0c4e 0x25e0078005001a 0xe860fb873f1935 0x25c4ab82ab0e66) (w 0x120c190844b09b2 0x2bcc0728003090e 0x5c0fb862f0c4e 0x25e0078005001a))) (q (q (w 0x1cd40ae82230da1 0x5d439c87330b42 0x112c2688097020e 0x394042873f0642) (w 0x121c066871b0906 0x189c00b8af30006 0x1400681f70c5e 0x2d841094003801e)) (q (w 0x25e0258ca51256 0x1d12066c04b1419 0xb2c2df40038006 0x3c00180370072) (w 0x9320aec005001a 0x6dc39981f70e7e 0x2ec13e8653053a 0x3400b873b0006)))))) (q (q (q (q (q (w 0x18bc0ae800f000a 0x21cc399400383ee 0xc0aec73504e2 0x254109400383ee) (w 0xb2c087424d841e 0x62401b80390e6a 0x126e33887848643 0x15b22d0c79f134d)) (q (w 0x4ec2d3c74b0b96 0x15d439985a10afe 0xc0c8803d0076 0xc84579875909a2) (w 0xa34002800d0e46 0xe7a2dfc1f7001e 0xe7e01e8037081a 0xe7c39e8b8b0b4d))) (q (q (w 0xe7e0fb803d0076 0x2e2c1a584f90e95 0x182c58144f983ee 0x1d2439981f71712) (w 0xe7c27c873d0b22 0x12a409d8967068e 0x1c8c1908af30b7e 0xa340078005001a)) (q (w 0x7dc31786270006 0x109c28380028277 0x3c579875909a2 0x4ec0c8868b03ee) (w 0x3c391828d0642 0x4ee0018005001a 0x158a190c06311cd 0x115443681ed18be)))) (q (q (q (w 0x1a144c9805f06de 0x24e21cfc1f7007a 0xe7c02f860b06de 0xc8439e803d1326) (w 0xc39981f70c5e 0x14006871b0e76 0x9f4481439f801e 0xd2c085874b13e6)) (q (w 0xf401d839f0e92 0xc39983210e7a 0x1c6c09d873b03ee 0x273c0078005001a) (w 0x1cec0018321134e 0x3c00680050276 0x16a4111410b8e8a 0x21400782d505b2))) (q (q (w 0x6444f2813c8277 0x195409683c30986 0x22bc006861b094a 0x4b603d80850106) (w 0x64409e89f900d1 0x1ec00780050986 0xb5c3918321810a 0x9f4405813b025a)) (q (w 0x18bc0078005001a 0x42c457800303ee 0x4ee03d80850106 0x2bcc08681ab0e79) (w 0x189c0fb800f032e 0x214041810b115e 0xc344874500f6 0x2bcc59c87328357))))) (q (q (q (q (w 0xe7e0fb800f0596 0x309419b880f15e5 0xdc00781ab073e 0x42c45781f70c5e) (w 0x1d1403d80850106 0x30920d5c0030d12 0x2f5a1cfc1970596 0x1d2c240877b18ae)) (q (w 0x11e40d5843d033a 0x226c2618191027a 0x1a2401e803b092a 0x210c17084130276) (w 0x189c225860d0562 0xe7c57980e50c5e 0x214041810b115e 0x3c01b800300f6))) (q (q (w 0x85a01dc74503ee 0x2b941d08107186e 0x137c4ab8aed0556 0x1ccc2d0874d05c2) (w 0x4b40db86d105ae 0x1cfc13e89770642 0xec09b84d10c4e 0xe7c579874501ca)) (q (w 0x7dc27a800f006e 0x125426187390322 0x214041810b115e 0xf6a01dc00300f6) (w 0x3f418c81f70542 0x86a01dc03b04fa 0x22bc01d872f08f6 0x1401c800d0216)))) (q (q (q (w 0x20c03d8037001e 0xc7a001c003010a 0xc0ae40058282 0x16ec2f8400383ee) (w 0x3e2c5805e801b 0x17a01bc55306f1 0x14c402f40398a56 0xf62b3805e8077)) (q (w 0x17a03dc5cf00bd 0x15bc02f40838ad2 0x42e2b5805e810b 0x17a096c56d00bd) (w 0x154c100413b8ae6 0x6762c7805e82bb 0x17a0d5c58d00bd 0x154c2c941f78c82))) (q (q (w 0x86e31e805e8403 0x17a190c56500bd 0x172c02f43798a66 0xe862ea805e873f) (w 0x17a1e1c5d100bd 0x7f402f41fb83f6 0xf6e48e805e83fb 0x17a24ac97d00bd)) (q (w 0x154c44244f9936a 0x14ae539805e8a0f 0x17a298cad300bd 0x277402f453395aa) (w 0x159e55f805e8acb 0x17a2b4ca7500bd 0x29b402f456b9182 0x15be4c9805e8adb))))))))) (q (q (q (q (q (q (q (q (w 0x17a2b9cbab00bd 0x2ed402f458b9296 0x163e5ab805e8b1b 0x17a2c9c8d500bd) (w 0x175c02f45a191ba 0x12ae2a984aa8b4f 0x17a2d4cb7b00bd 0x275402f45bf9702)) (q (w 0x173e2a9890c8b97 0x2eca12bc25700bd 0x6c402f45d18aa6 0x1756631805e8363) (w 0x17a2ebcb2d00bd 0x154c64745e7922e 0x18f648a805e8c4f 0x17a320cb4900bd))) (q (q (w 0x248c02f46719876 0x14fe29f805e8d7f 0x293202fccd100bd 0xc1433f45538aa6) (w 0x26943c746d18ba6 0x1c4600180630e62 0x23e415881ed0e2d 0x2a2410d872b01ca)) (q (w 0x1e3c254865304fa 0x2bdc3a080630e62 0xefc1d983bd0686 0x1c721d9c003068a) (w 0x6dc2d6854f0b6e 0xecc396895f0cc2 0x2bdc25487410c5e 0xd0c1a2833f0f1e)))) (q (q (q (w 0xc38d80630e62 0x2a0c27f43b38e22 0x31543dd471189b6 0x1cce1b88a908e5f) (w 0x7fa39ac1c713e1 0xc04547378492 0x1ce600187d68117 0x201a39ec0030fed)) (q (w 0xc37c473f8006 0x1d1600187748df3 0xc423a4c003102d 0xc12543118006) (w 0x141600185048497 0xd0a3a5c0030fd9 0xc1df43438006 0xef600183bc877f))) (q (q (w 0xcfa1a2c0030689 0xc3d3433f8006 0x1dd60018a268e9b 0x21323bdc0030fc9) (w 0xc2b547858006 0x1e7e0018b128ad7 0x23423d3c00311ad 0xc2d047b78006)) (q (w 0x6600180188b43 0x1e3a3e1c00318d5 0xc0d8478f8006 0x175600185d48363) (w 0x299a3ebc0031511 0xc61147e18006 0x1fb60018ccc8fcb 0x3e23fbc0031771))))) (q (q (q (q (w 0xc60f40f98006 0x18e600186389003 0xb0a001c0030d6d 0x121c21b46b783ee) (w 0xe4c52f841306f6 0xbb4177844f0896 0x135c27a80ab01ca 0x554056808a900f)) (q (w 0xaea056c3370492 0x202e0fd85311152 0xada002c00507e9 0xae21fac3230386) (w 0x1aa4351480f81ea 0x1f0a351c04f00c2 0xbfe4cb833505fe 0xc42354c73905b1))) (q (q (w 0x212057c67b015e 0x96419d481586ee 0x78c0fc820f0f86 0x278404541f98592) (w 0x1ec33c48178e92 0xb1c13d829a9047 0x20ae07c829c8537 0x1cfa2a9c63f0aa5)) (q (w 0xbfe17f88318306 0x20d613f8281002d 0x20e621080f91139 0x211610d807b0cf5) (w 0xd7c586889d0879 0x16f42638c2c908f 0x18f2426cc3117ae 0x1e6a42bc00f0072)))) (q (q (q (w 0x9142e4486b930a 0x221e25f884c910b 0x40444ac2410419 0x2a6450e82951572) (w 0x70c40682610646 0xd9c11083be9137 0x30b4090884d05ae 0x1e042d681dd144a)) (q (w 0x196c25482f7162a 0x9bc30388f9103e 0x3234417887303c2 0x1d9444d87dd0386) (w 0x22763d387449137 0x21ac3e4889b0f35 0x22a614188fe9137 0x1f743cd826107e9))) (q (q (w 0x22be07e880d0592 0xaec1cd81f902b9 0x70c2bf887304de 0xb2431f86870f36) (w 0x21ac3e483031136 0x15fc130849883f3 0x3f4406879b0386 0x7e60fc87dd1136)) (q (w 0x114423e849b103d 0x22bc2cc449b901a 0x1a0c37582d8915f 0x1ec2cc82b50c7e) (w 0x7e443587c910ae 0x21ac3e48653061a 0xad452188ae856b 0xad643587c91136)))))) (q (q (q (q (q (w 0x22c207849b0749 0x67442b836303fa 0x1ec299801700aa 0x343200bc0f301ea) (w 0x70c00b882f1486 0x343441740178f36 0x1ff41bb85890ade 0xad43cd81c3002e)) (q (w 0x226c43587c903f2 0x7e61d68780802f 0x126e07a82b58e7e 0x180405d82b50f91) (w 0xb240fb88da856b 0x10c13a8a3c915f 0x21cc0cf824d04b6 0x5740e1820f0426))) (q (q (w 0x78c457857d0f36 0xc04164849b0572 0x2ec15a8087027e 0x22be3fe87c90c02) (w 0x21ac44d80170569 0x22f623e8112856b 0x1da42bf826f0ad5 0x207c0fc8259041e)) (q (w 0x22bc40681c3117a 0xae40f1818300fa 0xb2424d82b50602 0x1f2430080170176) (w 0x5e3cd889b10d6 0x1eca0c1c875105d 0x31720fcc017151e 0xad659283810782)))) (q (q (q (w 0x57441f88f1105d 0x1ec3cd80170f66 0x1a0c2ee85e10ba6 0xad446786eb0cfa) (w 0x194c2cc830d01ea 0x18fc00b87b3058e 0x1ecc13d82c711fe 0x18a405d42b5802e)) (q (w 0x7e60fc82b51066 0x1f2431789ef0175 0x2ee00b87b303f2 0x2ec16581890031) (w 0x8aa15ac0170f66 0xb5c047821916aa 0x2e7417082e513ae 0x194c13e8a9912a6))) (q (q (w 0x203415a87dd04c2 0x1f243cd80bb01fa 0x2ee00b87b303f2 0x15942a582491345) (w 0x16820fcc8570072 0x2f4c2b982b58e7e 0x253c61886510703 0x16ec1bb80390436)) (q (w 0x3c01c849503f2 0x2ee05d878083f3 0x6419a81930e91 0x12562c888468327) (w 0x126e30d841f17b9 0x231a1f5c1c707d5 0x121c59f45658b22 0xe2c1fe85f5073e))))) (q (q (q (q (w 0x151e00783470a8e 0x151c488888712f5 0x16240258ca504b2 0x2ec3b287fd145a) (w 0x10840db800f0f36 0x151e00b87b31632 0xd7c48888870879 0x2ec58c84210a8e)) (q (w 0x151e00780170f66 0xa742a683671069 0x1ecc01c800f0a8e 0x5c65f4547802e) (w 0x178606687fc8b43 0x21342dd852d0db6 0x2ec3b2843d097e 0xd7c2f048358afe))) (q (q (w 0x6dc58c8421106a 0x1e6c2a3857f0b42 0xc643c08a8f0e5e 0x2ec3b280170f66) (w 0x16dc42f879a8a8f 0x10f22f0c547105e 0x126c3208b0b07d6 0x1784343821b00f6)) (q (w 0x16dc521827d0f36 0x1ecc3c08547105e 0x15b441343eb802e 0x18540ce8a310916) (w 0x271421e897b0dfe 0x147430483470952 0x21742d885430cb2 0x290c1f588330c8a)))) (q (q (q (w 0x2ec213880d0f36 0x17842a3882f0b6e 0x209a1f5c5a1036e 0x71c50187351712) (w 0x7e44178a430b6e 0xfac40f84710d0e 0x18bc05d87650f36 0x1cd45c441f98f92)) (q (w 0x151e3178a030937 0x48412b87cd0bad 0x1d9458c8039001e 0x5c3d987c90176) (w 0x16dc52185468b43 0x11341b685a1105e 0x11c420a80e50f02 0x18bc05d87650f36))) (q (q (w 0xa7441381b70f92 0x207c0fc883304fa 0x5c3d98a8f07d6 0xe6c44e81a483f3) (w 0x11434c439b8d0e 0x19fa2a3cabd042a 0x170433388330d0e 0x134451d887d05c2)) (q (w 0x7b4413875901ca 0x2a3c3e481f90afe 0x1ecc1f5881f0f36 0x7e605d8765002e) (w 0x1ff21f5c2e718b1 0x98405d8765044a 0x26522d0c1f90fba 0x6c41af8839109e))))))) (q (q (q (q (q (q (w 0x1f74031881f0b42 0x1ecc05d876503f2 0x178600781e3002e 0x30c4320c6510c49) (w 0x19c448888390502 0x207c1af894f0362 0x1d940fc87dd00c6 0xe400b87b30176)) (q (w 0x16842b7821b001e 0x1e6c0f185e11066 0x20bc646879a8b43 0x295c10745a18b42) (w 0x16840f182610afe 0x7e43ee80170f66 0x7e464c45a18f36 0x178605d80170f66))) (q (q (w 0x25dc58a8b271631 0x23dc41989950952 0x2a6441782e10bc2 0x1e6c2bf8c6f0f02) (w 0x18c40f80170f66 0x2ec3b281f90fba 0x1634095884c8bc3 0x20cc0c1800f1632)) (q (w 0x168416888f703ee 0x207c4bb8c270bc2 0x1d940fc87dd00c6 0x1e0400b87b30176) (w 0x2ee01c86da802f 0x257c1488005055d 0x4da002c2710c02 0x232a050c0a10e7a)))) (q (q (q (w 0x205a0a9c15502a6 0x1a1c0c941558ca2 0x11bc06380668307 0x21dc2a740679516) (w 0x64e31083670fce 0x1a0a0fcc4090b7d 0x3ac50342af8622 0x3ae4ca84ad096a)) (q (w 0x140a237c91117e5 0x2dda2d0c3ff096a 0x17865438bbb096a 0x1cd61f783f30ab9) (w 0x2b023b2c4611745 0x15fc39a447788ee 0x11d421247818c02 0x1e063c08792884b))) (q (q (w 0xfc41f7845d0891 0x182c43987928f37 0x182439a47818f02 0x11da3e4c4490f67) (w 0x20ec40c44778b12 0xfb442784fc8f9b 0x1f7640484490826 0x1ba23fec3770add)) (q (w 0x203600a80130016 0x185c0c686eb0d51 0x1e9c368865317a6 0x1b463a281910d0e) (w 0x1bae043807d0e95 0x5a23cc479002d 0x1a2400b41918322 0x11ee23d80168d13))))) (q (q (q (q (w 0x5a345c68b002d 0x62c00b418f831e 0x130e26180168317 0x5a342c685002d) (w 0x130400b44c5898a 0x102e20580168983 0x5a273c4e7002d 0x13ac00b44e989d2)) (q (w 0x1426284801689d7 0x5a206c40d002d 0x143400b44118822 0x143e28780168a1b) (w 0x5a23fc47f002d 0x65c00b450b8a16 0x12ee25d8016832f 0x5a25ec4bd002d))) (q (q (w 0x61400b4187830e 0x6060c08016830b 0x5a0ccc199002d 0x146c00b4195832a) (w 0x144628880168a37 0x5a28ac515002d 0x144c00b45178a2e 0x5e28c80168a27)) (q (w 0x13c2277c4f509dd 0x13d424344f189ea 0x132627a84c8890f 0x120a0cdc4f50335) (w 0x13d4346448389ea 0x146603f880089eb 0x218a346c4bf18e5 0x55c0a947458812)))) (q (q (q (w 0x55e3198cf482a7 0xbfa319c6371745 0xbf41cd42ff8592 0x51e31a81468737) (w 0xf7a31ac3b5163d 0x160406643df897e 0x1d2e31b8764819b 0x189a0a4c1430291)) (q (w 0x118c08645cf8b9e 0x189e31d8ca8821b 0x692400c6311359 0x65c28d42318462) (w 0xf0c2fc481788fe 0x13f240fc08b0e7e 0x209e1f883ed0952 0x18ca417c8f7117d))) (q (q (w 0x1ece31b83f10f66 0x20ce2be880908c2 0x18dc1f883ef0f91 0x1ece2be87b28f93) (w 0x1f320d8c4790361 0x1ece3d9862d0ade 0x160c1c4804b0f25 0x1fd41bb87b31022)) (q (w 0x11ec23c88090eba 0x1ece1f783ed08a2 0x11241c18413113d 0x11841f883ef07da) (w 0x211e3d98583106b 0x213620584c10a21 0x1d403888471095 0xeac1d483a700ee)))))) (q (q (q (q (q (w 0x212a423c7f51022 0x1c4423884f8c5a 0xea41d3807700ea 0x18b43e648478756) (w 0xe7c12588090cfe 0x5c25d880d1236 0x211c0ce840d0a22 0x1cd23e6c7b3109a)) (q (w 0x1f342bb851f0c56 0x18a441d47cd9022 0x244425d880c908f 0x10341af85910a22) (w 0x14463e687b3109a 0x107c3e6c4bb0871 0x2b7c419821a90bb 0x211c40c885d101a))) (q (q (w 0x14443fa87b3109a 0x1d4038884e8a23 0xeac1d483a700ee 0x11843e4856e9067) (w 0x20ec40c880906ee 0x1e4c2c4837b1066 0x125c24e84368f93 0x1304458894e909f)) (q (w 0x1644488884f101a 0x1fd2406c47906be 0x1446288880d0f92 0x1f023e4c73f1235) (w 0x36c07288191562 0xfc41f7844f1076 0x147c39a480d88ca 0x1e4c0e3852a8e6b)))) (q (q (q (w 0x86c03d82590b5a 0x1cd40ce84f90b7e 0x2044206883b1032 0x1fd2295c8330a22) (w 0x2024419852b106a 0x16143c9452b8f66 0x1444408852b0b7f 0x211c34288188a23)) (q (w 0x15f43fe45118a22 0x20641c1835f0fea 0xd7c3fa84731076 0x14441f783ed068e) (w 0xfc41f787dc8a57 0x117442547938a22 0x1dc03a80710f67 0x14441d583a9074e))) (q (q (w 0x14ac419c7930fbb 0x20d653b85108a57 0x1cd2423c4a914a1 0x1b443bc47358aee) (w 0x206428884250faa 0x211c41a483b9076 0x1f763ee883b0eba 0x202421c84130f35)) (q (w 0x1fd425485a9071e 0x2f8c1c184fd1032 0xfcc1f783ed0e6a 0x14ac408851107e2) (w 0x20442df8833068e 0xea428887b30a56 0x1c403b8075074e 0x209c444438f8756))))) (q (q (q (q (w 0x22b21f9c51108fa 0x1fdc3bc81230102 0x1e041bc803b0dd2 0xe3c31083f107de) (w 0xd84288880908ba 0x20343ea40818fba 0x1ba41f9875d084a 0x2043d5873506f2)) (q (w 0x202422e87dd06c2 0xe3c29588110a22 0x160c5f487928103 0x204404087f508e6) (w 0x14441f783ed0a56 0x206441787c08103 0x1804314862f0f56 0x1dc03a80710102))) (q (q (w 0x1c61d583a9074e 0xfc41f788fb1011 0x1532038c071100a 0x13ac33f4075801e) (w 0x11342ac82b080ef 0x11c420a80e50c1e 0x129431240818c5e 0x127424f43618946)) (q (w 0x1cfc2ef8076871f 0x265a03bc68b0672 0x5460342ff85fe 0xea60cc8504874f) (w 0x1e003801103b5 0x5720edc40b0a35 0x1c443f43ab834e 0xfbe038892487db)))) (q (q (q (w 0x25921f8c07112b9 0x1c434c43f380e2 0x127603886fc884b 0x1e224fc0710d59) (w 0x1c4357407980e2 0x129603886b28947 0x25e2288c0710d3d 0x1c4380452b80e2)) (q (w 0x16a6038869a8ab3 0xeba2dfc0710d21 0x1c437f43af80e2 0x1a6603888a28d23) (w 0x29aa34dc0711541 0x1c4540469f80e2 0x37e03880de8d5b 0x2c5a357c0711399))) (q (q (w 0x1c45ba46b380e2 0x1bf60388b668dd3 0x2de237fc071172d 0x1c45e6470180e2) (w 0x1d760388b8e8e6b 0x27623bcc07113ad 0x1c4133478180e2 0x1e4e0388b9a84cf)) (q (w 0x2d32290c0710a41 0x1c4656479b80e2 0x1ece0388bc88f57 0x281a3e0c07117f1) (w 0x1c464947d580e2 0x1fd60388c3c8fbb 0x330a402c0711571 0x1c44dd480980e2)))))))) (q (q (q (q (q (q (w 0x20460388b62901b 0x3392203c071080d 0x1c442a481980e2 0x20be0388ce0904f) (w 0x33aa0dec0710379 0x1c4534483380e2 0x20ee0388cec906b 0x337a425c0711a05)) (q (w 0x1c42f6484f80e2 0xcc603883308bdb 0x7a42ac0711189 0x1c424c401f80e2) (w 0x17be03885ee8933 0x10ca15bc071056d 0x1c41fa443380e2 0x1da6038876887eb))) (q (q (w 0x122a3c0710a8d 0x1c4033400580e2 0x3ae03880ea80cf 0x1ab2038c0711569) (w 0x7ac5b748638126 0x21de377849c90d7 0x86c411487f86aa 0x66413583389047)) (q (w 0x361cf800c910f 0x222613d81f70c49 0xd1c2d6800f0b25 0x1e1a44dc99f0cc2) (w 0x12ec5f9489d8986 0x12ec41e489f8982 0x24441d388a3883e 0xd7c0d883db129e)))) (q (q (q (w 0x1a7461c48ad8072 0x6640c3881e915f 0x253c5f9481f8d16 0x5c28d84971163) (w 0x22f63f1868b081a 0x22f245fc1910f09 0x10340ce8039001a 0x227644e8824917b)) (q (w 0x1f8c0cb868b1179 0x6a43f648c188fe 0x19542d580071187 0xe7c34e89110b76) (w 0x286c34f48c58072 0x144421948c7959a 0x316417482eb16e2 0x195432b87d09197))) (q (q (w 0x232e32288ca919f 0x23562bf88d18fb2 0x297c1e88cd90971 0x20240b889070dda) (w 0x316419182e905d6 0x2d3a376c62908ca 0x23142f387ed0722 0xb9c3e281f70a66)) (q (w 0xc74488869d073e 0x2654376876108fe 0x16ec40e85f504b2 0x1fe446a840d073e) (w 0x15fc4f385750b12 0x2a643ec43918fb2 0xb7c21188c291ab 0xa0c32b83610c4a))))) (q (q (q (q (w 0xb8417387c503ee 0x16b42a5854911aa 0x1f443ec8575120e 0x16243fc894f0722) (w 0xb7e2bf89e70072 0x265413086ed1039 0xd1c2c9439186f6 0xf442d684070716)) (q (w 0x191432e8907159a 0xe443fc8ac30096 0x316400782e905d6 0x195c09280a08723) (w 0x1bb646387d88143 0x1b741c888751041 0x162a1c8c2df0fb2 0x9844a982b7036e))) (q (q (w 0x271c322865b0b5a 0xb7c3ec839101fa 0x230e39085c68723 0xebc413852917a1) (w 0x16ec2de87d08a53 0x64425e8516918f 0x235e0c8833891ab 0x225c2fe88bb0e61)) (q (w 0xfc246dc27d0596 0x292c0e2825b04c6 0x7b402580cd198a 0x15fc46d876111bb) (w 0x237e4c287af0ff2 0x1d8414e81b70199 0x9bc13887af11b6 0x7b431588df0562)))) (q (q (q (w 0x96404e48df8ff2 0x15ec2e08cb50be6 0x15fc46f88210402 0x99c348409d83da) (w 0x8062d985b9105e 0x9843b083f51939 0x12c3a5838491bf 0x1cc21c2c7f91586)) (q (w 0xe142c888f1131a 0x1aec37a85fd06b2 0x202440284070f5e 0x237c566893b0dda) (w 0x12b4245848d0722 0x5a43e282830402 0x254c56b889905d6 0x16b42dc88211532))) (q (q (w 0xb7c130890710ea 0x139a100c4a90632 0x19444118845125e 0x101e3d3877c870b) (w 0x1aee0c381990115 0xcd2376c629130d 0x13ac33e47a78e92 0xf742664315862a)) (q (w 0x194432787d0899b 0x1ec0ce81f9015e 0x118426b8800815f 0x237e1308ca483f3) (w 0xce2473c09d0f2d 0x2af2475c17f05f6 0x29641318c3f016a 0x1e5a47dc699093a)))))) (q (q (q (q (q (w 0x23fe4f3882118de 0x253c2dd83850fa1 0x86c47f8039015e 0xe1411287f8870b) (w 0x98447f885703c6 0x20944658390844b 0x2072112c319044a 0x18a42568c7509ae)) (q (w 0x2654322865b07a2 0x102c4344385904a 0x6dc3fc82f1194a 0x23fc00780390a96) (w 0xbec46782d690d3 0x17c42fd898f0e7e 0xe144348569081a 0x164c47887ed0502))) (q (q (w 0x196c5cf85ad0a96 0x1f6447f8039001e 0x1e5c4128645044a 0x3c57c859285f7) (w 0xad21c2c07b0ade 0x1f4432885730b4e 0xe44a783850b76 0xbec2b7837711fe)) (q (w 0x1e5c47f82250fb2 0x17c41ea82f0844b 0xe400780af0b26 0x1cc2057c07b11fe) (w 0x23fc0ec81d7112e 0xad611287610596 0x249a17dc4e71045 0x8961128761056a)))) (q (q (q (w 0xe3a15ac8d10721 0x86c328882304fa 0x162c46382b5104a 0x23fc3cb82250072) (w 0x231c21186408723 0xa0401c821b015e 0xe440ec81d70e62 0xad441240af91fe)) (q (w 0x2be1128797015e 0x1e5c4ca82010ef9 0x17e2112c7d90403 0x231c47842b58822) (w 0x89416288968723 0x25dc0ec81d70e62 0x1ce416b442391fe 0x263c20788cf0ae7))) (q (q (w 0x1fe42f985fb0812 0x231c10780cd04b2 0x7b446d812b0ec2 0x1cc414084230f8a) (w 0x25dc0db81d703b2 0x2bc3cb857f11fe 0x239c0574423844a 0x23fc2118591044a)) (q (w 0x2f540a9873e8847 0x1f140a9c2c50f0a 0xe42211c2250846 0x9ac3db815d02aa) (w 0xb1405788ff04d2 0x2094181863f181a 0x20941628bc30846 0x6343be41558846))))) (q (q (q (w 0xe4621188250f4e 0xe461c88269080d 0x62203cb6d1101 0xe4621188250722) (w 0x9642758077080d 0x2db444140778e7e 0x10241d144078cfe 0x13b401b84830fa2)) (q (w 0x331401f87f9080e 0x83c0db869d042a 0x23fc211882500ee 0x7b42bf82cb0ec2) (w 0x5543e280af0f2e 0xe44192873f04b2 0x3944db8a3a80ef 0x2742c88077103a))) (w 0xe443cb82cb0ec2 0x23fc05781550f8a 0xef 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,140750441873565),(2,35738289102901),(3,12080947347),(4,15302295717),(5,128657491853445),(6,9445791439210440949862),(7,15638241382),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(12,140200686059680),(15,3579064702804546494484),(17,3099206139966084235277),(18,81002014753208285486506000),(25,990900230655549573),(27,1630311),(28,15369789542),(29,15772442726),(30,135805726416998),(41,7969822190145161535621),(44,70126147119328882098487448),(45,109960827576452),(46,109961364447364),(47,855785096552431718),(49,5704785945),(50,864777446627999785),(51,2474711493702299105891206469779481),(56,217710416633932),(58,1031448572636463206),(59,9445687834975313068116),(60,222654191878160),(61,17114718310),(64,36876037919385274512982041),(65,9076870068534930620518),(66,9076843043636752203878),(68,12215214247),(69,11678236816),(75,17281708413190526589696146536373886992),(80,120960977354909),(83,74356907728502485467472022),(85,4685909891718998056985),(86,77378373754333815217905815),(87,1153038064986931284),(91,45860840600734714319908656366332616726),(93,1062975420436652134),(95,10403119255),(96,14228807835),(100,5704687635),(102,3800358072196287201305),(111,26295833830209098598187012),(117,69825498456113),(118,688330328327437770552456183826),(120,106115087179830),(124,1031440325292630162),(125,100066162565266),(133,9076870068534930358374),(134,77380660758732454326886425),(140,1153052362061488304),(149,1794195),(150,1071984267951915110),(151,57181383393321),(152,106114617524378),(156,486444288650321956),(157,9076870065234516426854),(163,571991241227755547),(164,572022027553349663),(169,140750441865397),(170,9445687834975447457876),(171,4685909892270431715350),(173,292185285143085369019565654038),(174,95668720124007),(176,7379557918178792431769),(188,14610109554898071912464),(190,6778748969),(192,88521357631584),(193,1148524020201029785),(194,88521357598816),(195,106113677910112),(197,88521223381088),(199,88521223315552),(200,106113677893728),(201,8449568150896902185082),(202,88520954880096),(203,106113677860960),(204,106113677795424),(205,7084274890716363227233),(206,15638012006),(210,1153061708849725596),(213,128108474212454),(214,423386749323616326),(215,100617461989529),(216,8449568162992670687328),(222,2109620689267213691231374051262468),(230,3837377684775725506565),(234,3837377684774920298501),(237,9445723876418326364256),(238,137451906982042),(240,46732801245209),(250,753741),(251,16577388646),(252,55617339782617703767531593),(253,100616522457190),(254,100617059360870),(255,100067236438178),(256,116556756058177),(257,292768064330965033),(264,7248552027),(269,17114783846),(274,116561118486612),(280,9445881518898428756146),(281,827484),(287,959366236768223379),(291,128654740119714),(293,12819243169),(294,468396903785332753),(296,8449631200742399557786),(297,55531042054180),(299,74357498213472275128426598),(307,1842025578270933025),(329,30240126828564),(333,1031424932129742981),(341,34088551759894),(343,9408965512754617893008),(345,125356406022196),(346,9445804950005765775456),(347,257520544789322773185970839576),(348,855785096552431766),(351,116558433886297),(352,128657491853468),(362,12752076954),(365,58337681378907967349588120),(367,7822284248207340503081),(376,71335183677961896250147016),(380,140200686010538),(381,9445881521097921052768),(383,140750441865369),(392,17114325136),(394,77380661420849018107584608),(395,7084410011900531949695),(397,1031443076219478109),(400,135805323763814),(406,8449473576405178662976),(408,30829600855720030204313616),(415,108312768168068),(416,109412279795844),(417,116009349562500),(418,124805442584708),(429,3984965150914137309189),(432,1108009767845380251),(436,954875284611965060),(437,1026932878649892996),(440,179226167279687),(441,179227241021511),(442,179227241136199),(443,1638599),(444,15235047526),(448,77380661420849019315822694),(450,9445881513402011557990),(455,1108009768114151602),(456,9445687834975514566740),(457,3579091737044815364113),(458,14564253833),(459,30829600855720030204215300),(460,1031445275242807497),(461,17114775745),(463,16040943718),(464,140203773485158),(467,1053962173263806629),(468,869299743725199456),(469,95668720148583),(470,869295345208893593),(471,222658218901580),(472,9224425985282399314074),(473,729663412841750553),(476,1157531219925573796),(477,14499532685342140456964),(478,120407396073604),(479,129203489095812),(481,16040452198),(485,240188176235921611682650202128),(491,860252403705200662),(492,414379549934166035),(493,1031441426146426982),(495,120410818781341),(501,69825834000439),(502,21762362033678585266511876),(503,4648863263041232551952),(504,16624427273292065200537604),(505,3800475185030400983044),(506,31435613377605626835050520),(507,11073413173),(508,696397),(509,1842001386934575125),(512,274854729019146898384798203934),(514,1513254010118275088),(517,14027432032),(518,14027399264),(520,14026940512),(523,50033685340228),(524,396363501016621075),(529,1153038064987136084),(530,217706389553168),(532,116561655931021),(537,27381416033),(554,463922444504834121),(557,31133418946813199529615398),(559,13422633061),(563,55531847458889),(565,436900846605959193),(567,76775349866223328952877182),(571,360328107062009881),(572,119311307448416),(573,119311307055200),(575,119310501748832),(576,125357748953229),(579,119310434631777),(586,1031445275242733732),(588,31435613377602877586178072),(589,19608303688155191019531582847454617625),(590,217710416576588),(591,213858098855952),(593,215507366297616),(594,220455168622608),(595,999920078253867162),(597,11476983911),(600,218256615030788),(605,121510733455456),(606,121510732996704),(608,121510330736736),(609,121510330343520),(610,121509793472608),(612,995415378645057633),(613,121501739647029),(614,995415378645000348),(615,6174449705),(624,14757827656764711682078),(625,6778331172),(626,12913288357382577635358),(627,140202699612256),(628,122610244640864),(629,140202699120736),(631,139652943790177),(632,122610177523809),(633,139652943790238),(634,141304291393633),(636,9445881498006969516134),(642,106115691372688),(643,13422633063),(644,122610378874976),(645,122610110439520),(646,121510599204960),(647,141302076940384),(648,224853215133712),(649,8191345279406278180960),(650,9445732885817342558304),(651,9445732885816805687392),(652,1144002826306986102),(653,9445723876418527690848),(656,3726688208735562776580),(657,6980149301),(660,166077403320543785660809668695388919603204),(661,224307486343244),(664,1071984266945257574),(665,1071967224515027046),(666,129203757678755),(671,1153061708849668198),(672,66498890031570548171382820),(675,2109506786692902236419561869221906),(681,9408663735839751299175),(684,216061149134924),(690,1031448573777617060),(691,1062975419631042662),(692,1062975419899781222),(693,7121267469050499432550),(694,40878466949001495932560044426695204946),(695,140203102093414),(696,34088551882774),(697,1126006021661474960),(700,8560320691627378376857),(701,495452590638030889),(707,55531914469417),(709,129757741351014),(710,1108014716520022118),(711,855784545454309478),(713,1062977070777794662),(716,140200082071702),(720,436897547534540832),(722,3556974597),(724,220459195646028),(727,7181475932),(728,58830852235305),(735,213862125879372),(739,1648378493627318318),(740,1648386740300103726),(741,1153061708111528038),(743,7379400247656848228374),(744,9224480026828995739751),(746,8707894635969509474406),(747,574464024742419781414476505113),(748,7785057475544413298758),(752,119687567288489461315674144),(755,1108014716520284262),(756,9482693894969058492552),(757,8449581680390435315910),(758,172883050658962551000883779667838407819268),(759,69825498357785),(766,125906229543045),(767,54429986775078),(768,974901),(787,2069038538899434169059723526389776),(793,3800452665933491224649),(794,8634121187518869840077),(796,140750441873568),(798,1148545463496261734),(815,77379960363496781145694330),(823,69826371108926),(824,69218862391245859177250918),(831,1153061708313116862),(832,8560284664479895593158),(834,17249067104),(836,141304358510688),(837,17248559200),(838,122060489269405),(839,213857293451268),(840,3911142140323983687756),(841,216056316706820),(842,218255339962372),(843,218258830065735),(844,3911115109377417396240),(845,1765480877145907216),(847,1783495275789672464),(849,22972247011919756517253124),(850,3252489),(851,3350793),(852,1126006021661343888),(853,3350797),(854,3542063117819367899152),(855,4648867771588662247440),(856,14499618279578013556770),(857,3911101602428839280644),(858,3219733),(859,7010587004609114587238),(861,106114550341728),(862,3252501),(863,77077581307605190771515494),(864,3350805),(866,3252503),(867,8449428540408032542774),(868,3350807),(871,2576168112700459921436119235354674),(872,17114341533),(874,3252519),(876,3350823),(877,1062975421309165769),(878,954846692409614360),(880,218256615178244),(883,3350847),(884,32040113293503725050454064),(885,106114281889949),(886,8523595838),(887,3252549),(890,3252551),(892,131403519107230),(893,4095654622005155168302),(894,16019964363487499526471684),(895,16624242828372074685399044),(896,217711490449505),(897,35666780062882019517046803),(899,12282405017),(900,21103644608691702721597055422102224912),(901,1053962173263970376),(904,38387896309796549945917471),(905,1143983580289343513),(907,89070240825384),(908,130307497607301),(909,1144003375592931454),(910,1026909785281298532),(913,89070912028804),(915,3099291715506031206418),(916,574469467897426504574728593493),(917,89070240825430),(918,810737003167514676),(919,12214337590),(920,954852191243370580),(921,807172572763133256171920867363),(922,118479416344720865891827728),(923,100067437764770),(924,12953575568),(925,864780198695960640),(926,1125997774183284880),(927,12953460894),(928,819744202422255670),(929,729666712316706840),(930,1153052361860161737),(931,9224480051020600803506),(932,140200686117008),(933,463922444504809545),(934,120960574709892),(940,423386199433338905),(942,16624611794784794387357705),(943,436900846807654432),(946,4353895523839958990921),(948,5704687666),(954,14698307716),(956,3541982045879048273936),(957,120407396147332),(960,2361390425161636970512),(962,1153027619761332384),(967,990909026882699396),(969,215420307215227245216076529668),(970,137451906982058),(973,4686026979260921790480),(975,108314177724548),(981,432381302516465688),(982,7268485587786690797576),(985,3579073716051920740398),(990,1031448573777617005),(992,3911146642273403936823),(993,106114550341785),(996,5192871329514251331994331001659550),(998,986407079945846880),(1000,1053962173800874068),(1002,405365752267677726),(1003,75566940577960761782321298),(1006,3541982045879048273929),(1008,9445881521099733450896),(1010,1153027619828400281),(1011,120960574849203),(1012,55617303037778584379998344),(1013,138003206545604),(1014,108312969625746),(1015,117108324352147),(1016,16577446042),(1017,31435318297265438485389329),(1018,3542202739855123136536),(1019,1053962173867958469),(1022,140203102109798),(1024,455617247499204227614418591817),(1026,1783461189653897241),(1027,2453371924984154322602430798942474561223319577),(1028,1765446791144415257),(1029,40878466845031459660372780120577851494),(1030,22064925534484117701410825),(1031,7010591510957521100953),(1032,38387305887873854989656080),(1033,3837386664484639416328),(1034,9076843043636886421606),(1035,77379369959587935748825184),(1036,69825431552084),(1037,995412628389208211),(1039,8560226105037402456160),(1041,1153061709118423142),(1043,3911115109376611991556),(1045,1031440325292736658),(1047,27381309530),(1048,106114751668377),(1049,3911115109377081909266),(1050,3911115112128210075664),(1052,8560320693827207323829),(1053,3542058614219740479497),(1054,8449599696438547857609),(1055,6913040425),(1056,10201342041),(1057,3468384250457521315862),(1058,1153061709118160998),(1059,959377234703097949),(1060,4058752127206357917737),(1061,3244117),(1062,9445732883618118344800),(1063,217710550851674),(1064,224852409729028),(1065,1941626),(1066,31133418919791601765507113),(1067,140203101831270),(1068,3691421716),(1069,15302172819),(1070,120411020501088),(1071,59380540940329),(1072,1126035161941237907),(1073,3542063117819367899145),(1074,53330676531225),(1075,1031423831544315944),(1077,2150190462955126252158751932211216),(1078,463904850171019305),(1079,15905800284),(1080,15301255205),(1081,3557179433),(1082,1040485),(1083,178677753790540),(1084,1810540),(1085,1941725),(1086,4058752127205888016406),(1087,32039855012065095822385156),(1090,1648386740300103743),(1091,1153027620230799456),(1092,9224389965831564861542),(1093,13423018073),(1094,121503283060772),(1095,35667370430758769427669033),(1096,75566055071195379099230367),(1097,1076430138118160446),(1098,2324505951910792298504),(1099,12349513875),(1100,69823350890544),(1101,1031380395935596629),(1102,1144035809843478612),(1103,9371999953267587006560),(1104,990904078744895620),(1105,8449595192838920413280),(1106,396351403905458196),(1107,833265447134036008),(1108,140200082071718),(1109,1049449226176331828),(1110,70126147119328882097700960),(1111,8560320698775345209508),(1112,76775423653204022777159806),(1113,71335183677958597983772873),(1114,6778445877),(1115,1031449123533430937),(1116,120960977666261),(1117,125906430894243),(1118,42540448164198462860484627257728172096),(1119,9445602261084834865248),(1120,628942758376426354819312910400),(1121,1783486482448433198),(1122,1058473471150293094),(1124,38387195193896963911598121),(1126,118761551593619),(1127,138002938036308),(1129,4686022498755333857335),(1130,77379443796107674778837088),(1131,9445602264932790018144),(1132,137450900111423),(1133,8449563654994997223508),(1134,31435871668052554829471767),(1135,328798509677707289),(1136,124809335472341),(1137,572024229395619902),(1138,828762947421708441),(1140,29139474128901),(1141,1153027619291390109),(1142,9408708773487305965718),(1143,4538430527368699109414),(1144,1062977070777671843),(1145,959367336481202323),(1146,8707908163813708046537),(1147,1148535015250239645),(1148,753715),(1149,144297005506039699775274166959535303147545),(1150,69825297104947),(1151,15302557780),(1152,5354813653491273922465216791248900),(1155,1040492),(1156,59380540940324),(1157,7099155351487940967603626408411166),(1159,486445941139087396),(1160,129208187396292),(1164,9445881521099734106305),(1165,633895425966095133300089233584),(1167,8449599696438547857613),(1168,3099206139966084235268),(1171,106115020128409),(1172,6789226065828122878088),(1174,41543364900654399406619107127794524306),(1176,59380608049188),(1177,554002134774620196),(1178,486445941139406884),(1179,8560320698774203957381),(1181,468400752277266437),(1182,10805059632),(1183,3247009808025748152345),(1184,3246955742287815188500),(1185,31435797948646747076198405),(1187,17047142519),(1188,16845807780),(1191,125909249663177),(1193,4362412064),(1194,120956816351372),(1195,391847256133091353),(1196,1004359347591618633),(1197,959382182505209964),(1199,3691421732),(1201,436897548071485460),(1203,50583374045252),(1204,118761551593651),(1205,7969952814327645249700),(1206,129205569773722),(1207,116556756066369),(1209,30240126844950),(1210,19608181959034339802322495421376831510),(1211,1482916),(1215,3246874668697624141832),(1216,75564431532481375549931558),(1217,4353877509441516658758),(1218,3691421737),(1219,69826907979838),(1220,4353868500592994476102),(1221,6174449684),(1222,120957017759891),(1223,16040419490),(1224,1153051262548844593),(1226,1040476),(1228,391847256133115929),(1229,4353827965997123420182),(1230,553993337607725124),(1231,50583441154116),(1232,1153061705292841120),(1233,100067236438181),(1234,1810559),(1236,120957017776285),(1237,53332018634793),(1239,1153049061915754607),(1240,55529028624425),(1246,8187682853),(1247,3542139679013033197592),(1249,15369412771),(1250,468429892825489444),(1251,1026937271796375576),(1252,4685936913316762279977),(1253,292180448849484069200078495783),(1256,1941631),(1261,292183169190877664491053064261),(1265,105011884245086),(1267,125358553505876),(1268,1153061708850094270),(1271,12953493657),(1274,10201276501),(1275,9445602264933259804825),(1277,130307900031154),(1278,6678189785673315573801),(1279,3247018808627530489881),(1280,8523710556),(1281,486445941139071012),(1282,46732801359897),(1284,67077457846357),(1285,8818075149170713051174),(1287,30528623955072464741277704),(1289,69826236915797),(1290,130300315967573),(1292,4353823444802960932889),(1293,218256615219225),(1294,26642653209),(1295,50583374045204),(1296,50583441154068),(1298,120409476751517),(1300,9224480051571094864050),(1301,109961364119641),(1303,1144024266716463193),(1305,7248552021),(1307,292185285143130405016711774231),(1308,396351403905458184),(1309,463904850170945558),(1311,138003475005653),(1312,12215083159),(1315,454903697760395272),(1316,70126147164364328548991108),(1317,468404600568045576),(1320,990909029500354713),(1321,1053962173263904832),(1322,1053962173263806516),(1325,38387305919409498479771664),(1327,3763460089245669244944),(1328,1004350551364132889),(1329,6980149316),(1330,1053962173263822902),(1335,125357210992677),(1336,4989943235028163053393220659781640),(1340,396345906414428165),(1341,990910679573143685),(1342,128657491853352),(1345,572024230804463647),(1346,396363501956341780),(1349,3247009785483343634437),(1350,105565264314520),(1351,12953510069),(1353,3837251552646923583513),(1354,468400752277372933),(1356,4362584105),(1357,106115154485412),(1358,486445941138989091),(1361,100067638698036),(1362,53330676416537),(1363,1153027620230922289),(1365,51682885672982),(1367,468396903650959368),(1369,1148524020133961894),(1371,35737819144217),(1373,468404601037856803),(1374,119989724767243647712436242),(1377,116561655046169),(1378,31435318265738591692202009),(1379,3579064697305511960584),(1380,1157550457016320096),(1382,35736879570961),(1387,69823350825001),(1388,3557105684),(1389,53330676359193),(1390,8523620437),(1392,1148518521703170199),(1393,4095654622005155168305),(1394,499956736397221924),(1395,15052993565896005427204),(1397,4501537032622733451283),(1398,4685968438514153873433),(1400,8188076117),(1402,1076430138118160478),(1403,140202900865207),(1405,990904631185113245),(1407,4501537039771236974642),(1408,745557),(1409,57181383442473),(1410,572024230268117079),(1411,8707894644215914078341),(1412,970580657874948922719985008662),(1415,391847256132993049),(1416,216057726263300),(1418,138004079018197),(1424,125906430894213),(1425,571992890495377430),(1426,15704875175),(1428,3173164278886158188548),(1429,2393537275542229060697059556999172),(1432,1126029112412356783),(1433,959382182841319577),(1434,1062975420302434500),(1435,120960776315059),(1437,436884902143983641),(1438,35667370430758769427931209),(1440,7342335617775384059926),(1442,959382182840967301),(1443,572022031244836955),(1445,33249297426088779860983830),(1449,104464141959315),(1450,12148162597),(1452,378340305407344664),(1453,7248568412),(1455,2576158204948905274243567503949862),(1458,1031445275444158665),(1460,218256615178265),(1461,118761551708253),(1463,32040113316027771239383056),(1464,53330676359185),(1465,257520848090868980952139612177),(1470,794715),(1471,135804183290052),(1473,6778429481),(1474,120960977207453),(1475,1769961385082691605),(1476,2393542236975084184354286167466009),(1477,3800421139085892444185),(1480,3800421132487614578713),(1481,118761551708282),(1482,2393542227302386215730607370190868),(1484,14462814860124271362078),(1486,4362526767),(1487,107),(1488,29140413898787),(1490,553990587083579417),(1491,76775238983076559679799422),(1492,436900846807162889),(1494,11953940565911115702281),(1495,954873085386924164),(1499,468429891147571236),(1502,7969822202239789449352),(1503,32946327961800136819097604),(1504,827445),(1506,35666558697446785321000982),(1507,106115020038291),(1511,8227927965295285297234),(1515,1053968221517553861),(1516,77078245480477031539237026),(1517,572024229798092847),(1519,531454995149824019),(1520,5608382211641445982232),(1521,69826908110942),(1522,572010484829167686),(1523,3579082729848782200849),(1525,1107991623554752678),(1526,1112518865903722660),(1527,4649079464410648657936),(1529,1144042962843959422),(1530,454903698901245960),(1531,1031443076219551945),(1533,109961968427140),(1534,139652943814814),(1536,9371675658906151977086),(1537,628911625031406149845175746576),(1538,3837377660034230853640),(1541,1062977070777917636),(1542,9076667383459068944550),(1543,1004390688505438348),(1544,463924643527991334),(1545,463901001746030614),(1546,4685936917165052977193),(1547,74356059205296692592320662),(1548,1108009767845642418),(1549,7248552013),(1552,12349513891),(1555,1507509),(1556,125357748199465),(1557,120409275383965),(1559,129205569732783),(1561,128657491853398),(1562,1031443076219551877),(1567,3579064689608527888401),(1568,572024230804963375),(1569,4353679326865300561939),(1572,120960574849107),(1573,31435502800738821360656454),(1574,69823350890537),(1575,990909030104375495),(1576,6980149284),(1577,3556974611),(1578,12953501750),(1580,69825834000446),(1581,15905841244),(1584,619044377030187124733630783666),(1587,1053967671761666148),(1588,1053962173263577112),(1590,15906611327),(1592,125357748199527),(1594,314473646569893875051563532364),(1595,35667370430758769427734575),(1596,109962236919945),(1599,752158316737929224),(1600,35666780062882019517390879),(1601,53332153114692),(1602,1130529415317094613),(1604,137451705639082),(1605,900805694293991495),(1606,827433),(1608,8707917172661021925538),(1610,1044961021390299300),(1611,436900846807425041),(1612,105565331562648),(1617,67076987985997),(1618,328789163828871193),(1619,35667149065308140994945062),(1621,16322195845417702990692356),(1623,4353827965996116385811),(1624,1765480330611736622),(1627,990909029500002437),(1628,10469777497),(1629,1918614519248672931844),(1630,4095636605957378244654),(1632,218258762801170),(1634,3800358068347996520473),(1635,1062975420436652185),(1639,1153052362330144817),(1642,3557105699),(1643,1031445275444158597),(1644,4353850486194484994118),(1646,4353854989794112364566),(1652,1126029112211030179),(1655,101165270728728),(1657,1108014716117729458),(1659,9445804950007443751057),(1661,4685909891720541560857),(1664,8449473578054647693376),(1668,105558821044277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18341228bc50eb9 0xac4155887d020e 0x5a440e846501ca 0x1d842bf81ed00ee) (w 0x1f141c882cb0f2e 0x1de057862b02aa 0x2fbc25183bb10f9 0x2aec5cf82e50126)) (q (w 0x2a645ce8215152a 0x9842bf81ed0646 0x108c0578797013b 0x306a057c0770fb2) (w 0x2bc40e4155905e 0x15241ea85f08723 0xf5626287d08777 0x18fc13d830d0461))) (q (q (w 0x108c41283910f8a 0x225c59087308463 0x63c04543919176 0x108e2be8b3c880f) (w 0x279c16f88571049 0x13b647c87688907 0xa52064c0c91981 0x32c22d3c02b0052)) (q (w 0x11fc28d46418ab2 0x2fca34ec40d0316 0x209a3d3c4c7097e 0x180c29d81cd06a2) (w 0x7362d78a9d0cb2 0xa2c35481270115 0x22ec44b8ba6824f 0xfc437a87328517)))) (q (q (q (w 0x1cce07280e1084a 0x1ede0e480cb0525 0x28ba1b4c40b06d1 0x1382205c451117a) (w 0x412270c14d0b52 0x10f2431c10310c6 0xb9c00247ad8f5a 0x220626b8c9690d3)) (q (w 0x1bea441c4d716e6 0x230a45ec38b079a 0x192c22483730dea 0x1174471866f0c0a) (w 0x26c27e48c389ae 0x23c0488500918f 0x230c5d488bc811f 0x17041b6812d0aea))) (q (q (w 0x156c20084fd03c6 0xab412186050892 0x192c42180e911fa 0x1174471864d0cde) (w 0x7ca048c4d70c5e 0xe2c406804d0002 0x1e6c35086d7079a 0x24424f80790c4e)) (q (w 0x4b4200857509fa 0x78c121836d0ab6 0x192c2e082ad0892 0x3a407386050c9a) (w 0x210c471866f11fa 0x2ac26b845d0c5e 0x180c2ab8b048003 0x24651b8b5e809b))))) (q (q (q (q (w 0x135c304804d0891 0x24604882b08157 0xa9630682a50895 0x7b42bf80ab0122) (w 0x193601c854a855b 0x78c1548b410259 0x13f404d87808cdf 0x231c27f46a189fe)) (q (w 0x1e6e45387508daf 0x105421689db0c4d 0x201c3a946278dae 0xd7c22e862f14a2) (w 0x117431782ac900f 0xab63c4800109ae 0x6ac4038c6d11e9 0x297a156c2ad0072))) (q (q (w 0x1b3c22e81ad0dae 0x105425982a517ca 0xbbc26b845d0c5e 0x1b3e322800105da) (w 0x280436b85b50e11 0x3943c048078b5e 0x10141b9850102ae 0x1a6438286f70b86)) (q (w 0x101626b849f0a22 0x29443fb874d0141 0xac40728753196e 0x16542e1819d0cde) (w 0x113a050c5c1054a 0x15dc04882a90ab6 0x135c00082a50156 0x1bea24fc62f08ba)))) (q (q (q (w 0x1dbc24f82ed0142 0x201c25484ad096a 0x135c22e862f160a 0x191400082ed05de) (w 0x1b3c3d782ad0f6a 0x337434c40a186f6 0x165c3c083ff01ca 0x280427f86d709fa)) (q (w 0xb9c26b845d0c5e 0xab600082ed05de 0x3c3c485870f69 0x166c2e182b10cde) (w 0xb9c3c0869901ca 0x170415282ed05de 0x1ed4007866e87ff 0x23242c48a471106))) (q (q (w 0xffc5d488810f12 0x12b42e084d7054a 0x2c1400082ad096a 0x1ea4317845d0c8a) (w 0x3c2fa43ff8142 0x295439f87b507ce 0x49408e85890b62 0x62409e81370f12)) (q (w 0x2da1f3c5950f4a 0x170c1f3875301ca 0x1a6c34c86b50b36 0xffc28083fd0806) (w 0x1dbc2e082e709ae 0x12cc25a84ad0952 0x417782ed055a 0x18bc22e8645160a)))))) (q (q (q (q (q (w 0x2f8a050c0a10f52 0x2daa05bc4d70c5e 0x89422582ad0826 0x1d5c24380e519f6) (w 0x1dcc0328c27114e 0xb9c26b845d0c5e 0x89600080b706f6 0x104c3a58cbd0c1d)) (q (w 0x12a425684b50872 0xa9433282ed055a 0x18bc22e84d70002 0xb2c24380b707cf) (w 0x1bfa1ffc37b044a 0x13ec20e838b0052 0x41c1c9844b0562 0x162402580e5020a))) (q (q (w 0xbbc3cb8761055a 0x117426b8001054a 0x12cc31345878c5e 0xb2c1ff858708aa) (w 0xbb426b845d0c5e 0x309c11280b70002 0x259c1be84fc816f 0x242112c45d035a)) (q (w 0x297c05585550ab6 0x135c15282ed05de 0x3941c9844f07ff 0x714349439389ae) (w 0x165c11781a103e6 0x1bdc2ac86d90b3e 0x10742ad83730de6 0x12720f9c44b0562)))) (q (q (q (w 0x1342cd83730dea 0x12b40f984450c1e 0x1b5c0478881096a 0x28405b82ed07fe) (w 0x2f8c00082a50c8a 0x13631784d708ba 0x1d0a032c0650ee5 0x1012047c5fd03ae)) (q (w 0x201c2c284b51106 0x25dc5a9808f0ece 0x194165874f04fa 0x262406d82a90f36) (w 0x2f8c1c9804d02ae 0xbb4170845d0c5e 0xb9c17780a1016e 0x28461384d70002))) (q (q (w 0x104c2438b6a809b 0xe4c225837b055a 0x135c5f1800101ca 0x1012047c62f08ba) (w 0xffc3c089890ebe 0xbb417782e709ae 0x10042cb865a8143 0x22c12482da816f)) (q (w 0x14040b48137023a 0x1704146812d016e 0xdb42ec8c4e816f 0xbbc0ce80b683e7) (w 0x12b4170864505da 0x1d5c3a7808d03e6 0x28436b84a905ce 0x1d6c00082a117c6))))) (q (q (q (q (w 0x117426b804d011e 0x104c1cc40b78c5e 0x2ac24f860f0ece 0x28436b84a9016e) (w 0x2f8c32282710eb6 0x23c000862f09ae 0xf9a047c04d08ba 0x2f8c047837b090e)) (q (w 0x1b3a047c62f09ae 0x28626b84b3044a 0x2843b085870725 0x426b8be3011e) (w 0x1d2a047c62f08ba 0xa445cf85290d66 0x22d44af81cf037e 0x9c415684b5095a))) (q (q (w 0x18bc26b8be30c8a 0x70c3cb40a1809a 0x28436780ab92be 0x2e438140a1809a) (w 0x165c29586c101aa 0xa3c1488907004e 0x2f8c35084b5095a 0x23c07e80a1084e)) (q (w 0xbbc176804d04e2 0x117426b800105ce 0x6ac45640018c5e 0x185c3088980816f) (w 0x4b404181e30112 0x9c431782a1001e 0x2dc1bb80390b82 0x17c205cc00108f6)))) (q (q (q (w 0x9c43b440d5881a 0x2e605c877d03e7 0x2bfa112c8b50f05 0x2e4112422f8c96) (w 0x115c2f5877c8173 0x11243c1847f081a 0x18242ab851f0eee 0x21b433380911192)) (q (w 0x2e401b857f03da 0x24613880010c5e 0x21f430184470cd1 0x15fc0f685630abe) (w 0x12ec16040b98c5e 0x3c4268515118a 0x13443b981970d16 0x18bc335866905ce))) (q (q (w 0x89404880b9051a 0x180c000877d08f6 0xab634580168493 0x25cc406838907fa) (w 0x10742208443032e 0xbbc30784d10ee6 0x19ac124866905ce 0x1ddc23085890c8a)) (q (w 0x11ec11280b9016e 0x9c4000862f0efa 0x2463b681f30122 0x17140a480990ef1) (w 0x316444c831f0cd6 0x191405bc62f05ce 0x89631c87728173 0x1dcc16581970d16))))))) (q (q (q (q (q (q (w 0x1dbc07e80010172 0x9dc41340918122 0x137424d86908173 0x280c4e286090896) (w 0x16140e38b030b62 0x18bc2db8a010eda 0x1d3c07284650002 0x98c35642498122)) (q (w 0xbb4652897505b7 0x18bc4ab80811712 0x137c23280e50002 0x206048874f0eb2) (w 0x96c13186ad020d 0x2bb21c9cca50096 0x85a1ccc2ed15ca 0xe643ae810705b6))) (q (q (w 0x119407280010102 0x1d3c3ac84df0c8a 0x207c28b40818122 0x15fc345840d05b7) (w 0xe4c04087770aea 0x1d6426884df16aa 0x1db44d284650002 0x2443a780e504fa)) (q (w 0x164402c40818ee6 0x6c423c80370733 0x5245aa839287cf 0xf9c3bb804b020e) (w 0x1e0c3b680810efa 0x1194000862f0492 0x2443a780e504fa 0xaac2ad8c588103)))) (q (q (q (w 0x20417389ff15da 0x2443a780e508ca 0xdfc04983ec8103 0x414081802b172a) (w 0x24fc067899b0526 0x1194072862f082a 0xf3c1ac402b84e2 0x1ddc1c586450cb6)) (q (w 0x1e0c08383db0136 0x26c402281ed040e 0xfec37886fd0eda 0x1df44b981b70342) (w 0xbb443180cb0056 0x1194591857105de 0x2443a7800101ca 0x9c414780810ede))) (q (q (w 0x13ca015c0810ede 0x1ce42088517170a 0x130c0c888eb0672 0x26a439f40818d16) (w 0x130c0c880810207 0x52625081368103 0x11e40d0c40d0a35 0x1ce408188d68493)) (q (w 0x145a081c68b0322 0x1f4208812509e6 0x1a2c0c88103026e 0x104439c41038cc6) (w 0x40e000810287cf 0x145c28a840d0909 0x99412e842487db 0x100625984ec87ff))))) (q (q (q (q (w 0xd0a064c0c91095 0x61404544058842 0x14141994185832a 0x110612185c8832b) (w 0x10fa180c301101d 0x15645cc444388f6 0xaf41d581f6888b 0x9ec18582970572)) (q (w 0xa5e07a8087058e 0x29e163827b014d 0x5a0cdc5190335 0x1aec19d42b989a2) (w 0x2b842cc43ab8d16 0x114c26b856c890b 0x13c45ec4453882a 0xb6416b811d0352))) (q (q (w 0xec679449b8ca6 0x127e34288448077 0x11e40d880370bd5 0xc342e844dd881a) (w 0x14a61b78b4a8a33 0x9cc13a85a7177d 0x15561478bb7121e 0x314c65582731741)) (q (w 0x158412181f08aaf 0x8ec18e45718aba 0x1a1427c423b848a 0x165e329849e8b0f) (w 0xce211dc23b0b91 0x130c12445998e7e 0x1cfa2cdc68b0322 0x2b419a4187830e)))) (q (q (q (w 0xcdc0c38334815b 0x1a1c05641878d16 0x17662c48a928b3f 0x223a313c73f11ad) (w 0x144a325c62f0afe 0xf9c28b466589a2 0x19be170898709a2 0x84a350c2791885)) (q (w 0x1272013c01d004e 0x1d2359c6470c92 0x21dc1ab40758072 0x1a0e03d86828d6b) (w 0x1b0626889e31855 0x1b3e29782890c49 0x271a378c58d0fed 0x8408446fb80c6))) (q (q (w 0x542084c3550052 0x51e070814709b6 0x144a0a8c4791145 0x1a721aac51b0ce6) (w 0x57c27844db8d0a 0xa9415844a18942 0x3ea278cb0f054b 0xbbc0a340fb8842)) (q (w 0xa24674414782da 0x121c21f42ef8caa 0x1bfe02687b08ce7 0x134428b47038f46) (w 0x207405087c48e0b 0x1d3609283b08143 0x1dac047c08f0ec5 0x44c5fd81148ebb)))))) (q (q (q (q (q (w 0xda62068368822b 0xa3a0c0c181080d 0x12c43038407839e 0x31da3cdc84f0cb6) (w 0x16dc29d4807848a 0x1902406c51f0b06 0x16dc43a8211173e 0x5bc0bb84a28c83)) (q (w 0x203e24585008947 0x210e390869f0b91 0x190640683490c81 0x13f226ac4d5168d) (w 0x7c2249c493091e 0x13f20d1c1a31622 0x1562248c491091a 0x1562249c4930c8e))) (q (q (w 0x68c3078491173e 0xdfc5fa855f069e 0x19042ae837d0926 0x160c28f880d0692) (w 0x140a0d1c4730c56 0x5dc212434f901e 0x2e7c295834f02de 0xd240d186d50db2)) (q (w 0x147c320855d06fa 0x18ac2c18473101a 0x1ecc0e081f082ef 0x128c1a785b71262) (w 0xdfc5fa81770da6 0x19042ae855f06fa 0x147c2c1862b08e6 0xc720bbc80d0692)))) (q (q (q (w 0x5dc12e851f100e 0x1a620bbc62b0b06 0x18cc227841b01c6 0x26c08340e386de) (w 0x1f8a023c0470712 0x68e3dd87db0002 0x12cc1ec82110399 0x7c634b8424839b)) (q (w 0xd2636b8c410e11 0x1ebc1a7c0630ea5 0xf66292886a86fb 0x2952248c6531231) (w 0x11943d84493898a 0xabe32982ae89fb 0x287c4b3802901a5 0x7d625a81f48c83))) (q (q (w 0x1a5e5be8b9d0f66 0x16e42d98b7d0f81 0x11ec1aa46d39466 0x255c20881690ea6) (w 0xc461708311063e 0x1f520c2c185002d 0xc7c54185b90916 0x241c3768899132a)) (q (w 0x1b6631782e70c8a 0xdf623f847906f9 0xc7c19182e50fa9 0x50455584b88ddb) (w 0x136c3dc4141828a 0x5043ea88990ede 0x1c3c37688090ea6 0x1ec434b85590b52))))) (q (q (q (q (w 0x12a43d28b9d173e 0x1ed445588b28283 0x1ebc32d85ad0b6e 0x136e2548b01091e) (w 0x2114384c09d0f11 0x1ec434b86850622 0x181c32187b90f4a 0x16e43d788190cb6)) (q (w 0x12a426d8141096e 0x5063d2869706fa 0x1ed434287090709 0x19843dc85ad0b6e) (w 0x1ec434b8141132a 0x272c60841418f4a 0x118431786030c0a 0x26c3f9431186de))) (q (q (w 0x16e434c86ed0137 0xc4432e865b19b2 0x1a14422857d06de 0xb9c17287b90ca6) (w 0x18bc5cf8b9d05c2 0x1a5c0a087a908c2 0x1e220a0c7a50f62 0x5063d281411532)) (q (w 0x92188c4d91901 0xc44179806f0472 0x12d429586ab0dce 0x2e7c32d86610c0a) (w 0x18ac47740258422 0x6c1e986a28623 0x1ba200dc22b045a 0x556219864902aa)))) (q (q (q (w 0x70c21288e90dc1 0x984191816f16e2 0x83c2c4801a845b 0xc74120823d0386) (w 0x8b41308aa516e2 0xc744c283ee8037 0x984191816f16e2 0xdf61bc8344845b)) (q (w 0x20a20aacb9f02a9 0x18c3b3438590ae 0x2c009834087a7 0xf8c3eb44db802a) (w 0x2d943118421083e 0x11e445643e397ee 0xe7c1bb812c8c87 0x17043f8810a8d47))) (q (q (w 0x13444c38be305c2 0x1cfa370c68d024a 0x207c2fd851709d2 0x103440b46e98d16) (w 0x39422c81048ddb 0x30cc370877e820b 0x20744a786db0b76 0xe14416862f0ff6)) (q (w 0x16240f180390b0a 0x235222cc57503da 0x1a2c206877f0d82 0x16b42dd8a091866) (w 0x9ac2fa46c18c8a 0x4b4093838d0e13 0x4ac619839f1662 0x2fb447885930fda)))))))) (q (q (q (q (q (q (q (w 0x18443fd894f0d82 0xe14416862f0c2e 0x78c22c80390b0a 0x1c3e2ba81ed0b12) (w 0x195c1b088d90cd5 0x253c619864504fa 0x16141c2882d0c5e 0x1c3c08585c10b1a)) (q (w 0x15d40f6803903c6 0xb5409087768f67 0x7640eb8341131e 0x9f4335829d05c2) (w 0x42c2e087b30c8a 0x15d401c870f010a 0x16141c2882d0c5e 0x1c3e0f181ed0b12))) (q (q (w 0x1c3e38785851051 0x81c387895f0f61 0xe14626882c8e1f 0x1f6c0f681e30b0a) (w 0x257c3d443858e1e 0x1bb424b80168e1f 0x1ece206847f103e 0x1f56322862f11a5)) (q (w 0xb5c2ef88f1131d 0x18bc33582e10672 0x1f4c35d868b0c8a 0x41e185c10faa) (w 0x185c308870f1006 0x81c1bb812d010a 0x15d431e83850b12 0x1c3e0f6803903c6)))) (q (q (q (w 0x164c03b83471905 0x1d3414e40778176 0x2fcc32b827d0f0e 0x1ee44a780770b76) (w 0x1de01c800112be 0x4141b98b870de5 0x1dac20580e51336 0x82c0f288c1104a)) (q (w 0x18f41c285890c5e 0x1c3c321803903c6 0x2c22105c1ed0aea 0x212a205c0e5170e) (w 0x18bc4cd83730dea 0xe1422b81ed0b12 0x171c358871e8deb 0xa9c335860f045e))) (q (q (w 0x8be322862f0552 0x7940f484150dea 0x183e1c2858503da 0x183c057895f0f5d) (w 0x190c206881f0416 0x18f41c2820700ee 0x7b401c81e30aea 0x19c203bc3190e1e)) (q (w 0x4b44af87b90256 0x253c2dd85dd17e6 0x2be01c863d0db6 0x1d744af89ef0f71) (w 0x209420a89630816 0x1a2c22e8001015e 0x18bc10381e500ee 0x15d431e83850b12))))) (q (q (q (q (w 0x1c3c0f6803903c6 0xaa42228aaa80ef 0xfe45cf8b0105ca 0x1dc27a87e31532) (w 0xe40f185750c7a 0x129a057c38503da 0x294c4b381290952 0x253c04582e7068e)) (q (w 0x1854046866b0b26 0x17041e1839f0bba 0x137c096808514be 0x266c555836d09a2) (w 0x78c0578645045e 0x18bc2ba81e503d2 0x7b401c85850b12 0x115c20a80770e1e))) (q (q (w 0x11fc0c240af870a 0xb9c1518b890eae 0x4b42e083c30cd6 0x266c555836d09a2) (w 0x4322840d045e 0x7b40f281e903c6 0x16142c4862f0aea 0x81e1c28457082a)) (q (w 0x23404581290fe1 0x7a417082e514be 0xe7c45881ed0b12 0xdb409680850786) (w 0x1f8c54c82a91336 0x18bc22b80af040e 0x78c2ba863d070a 0x1dc38781ed0072)))) (q (q (q (w 0x190c34b81a2815f 0x1c3c03b80af0906 0x15d40f182a10c7a 0x259a03bc1ed0072) (w 0x12cc4b187930052 0xb8404682a701d2 0x1a0c157899b0d0a 0x115c0d684d11046)) (q (w 0x86c1c2862f082a 0x4b41b6863d0c32 0x78c2ba81ed00f6 0x2be1548a98811b) (w 0x134430683d70d05 0x18bc057844f089a 0x18f430c821b070a 0x7b403d812d06da))) (q (q (w 0x4a057c1e30aea 0x92c1aa84e70982 0x13e4422882306fa 0x1d9c2068685168a) (w 0x2bc228846508ba 0xe142c2808d13ce 0x186410d858d1852 0x7b42ba863d0c3e)) (q (w 0xe02046c07703c6 0x1f7a057c21b0d0e 0x18f430c80af011a 0x16142ba81ed03c6) (w 0x279a046c0771852 0x185437840af8df6 0x78c45c8439087e 0x2bc23c857503da)))))) (q (q (q (q (q (w 0x23441b80011852 0x3a61c2858500ee 0x3a400084c30055 0x1dc0468837015e) (w 0x279a057c3850b0a 0x92428b876714c2 0x4345840d0dda 0xa42d985ec81d3)) (q (w 0x28044b383cf143e 0x166c01541298c5e 0x3a4254812913ce 0x103405787df103e) (w 0x30a404688370002 0x16242c2838500ee 0x1de0f681e50aea 0x2361c48bad0705))) (q (q (w 0x1ad2057c40d0309 0x288432383cf0052 0x2c0432e8661133e 0x158c1ec855c81d3) (w 0x6161af888a8253 0x68e63484bf0e9d 0x114421b8b351115 0x26542d684a9030a)) (q (w 0x61632286dd0cb6 0x1d440c2883f0ecd 0x11e441e418597c2 0x1d6c2c487ac835b) (w 0x191432e84a9035a 0x26fc36e88750ece 0x2b5c4a9883b05d6 0x1d6a0f2c1851532)))) (q (q (q (w 0x1d8c1bb85d50c66 0x79430f84210db6 0x1d4440c848b091a 0x16b4322865d084e) (w 0x61443a8767120e 0x2dc3aa41858dba 0x316205bc645030a 0x6163228bdb05d2)) (q (w 0x3ac21982670645 0x2dc075c1850c8a 0xd444ce8ca2816f 0x7640d5893683cb) (w 0x2b605682bc840f 0x3c105c5bd0775 0x10340ce881e845f 0x34606889428547))) (q (q (w 0x1d0a153c0b70ead 0x13743b042a983b2 0x15ec3b389f51116 0x270c3a142e99082) (w 0x10f43f3882a86a3 0x1ef45ad43558952 0xd561af851d06aa 0x108421e84a90cb9)) (q (w 0xd561af860306aa 0x1b5c013869502f1 0x1d84259842f09fe 0x39c223875b06aa) (w 0x1d9c18c876310aa 0x158c29386090af6 0x21b40f682b10296 0x15fc174864b0c16))))) (q (q (q (q (w 0x1a8465d41798c5e 0x1824146842f004e 0x1a2c19c43558c5e 0x39c4138a9504b2) (w 0x1d3c379819106e2 0xd5425784b70ab2 0x18bc30582b106f6 0x8e4131869881cf)) (q (w 0x2d4218837f042a 0x12dc2ac86c301da 0x7b4158814b095e 0xdbc317857f10da) (w 0x9c3508b2a86ab 0x7b41b78355085e 0x1d6a1aac62f0afe 0x149c304835501ce))) (q (q (w 0x21b40f682e10a4a 0xe62073c57f0c16 0xdbc3b1435588f2 0x39c3b083550eb6) (w 0x192c2b1836d02f2 0x18bc2bd876705d2 0x33ba073c1ed0afe 0xa8407382d1051a)) (q (w 0x9c350892081cf 0x39c4c2875282f3 0x331454a8b2881cf 0x237413181f085d3) (w 0x39407082e90472 0x212443e85630a4e 0x15fc3178bdf0c96 0x1a62073c0e703da)))) (q (q (q (w 0x2df432e8b7107a2 0x21f40a582e30cb6 0x192c292860303da 0xba62bf884903e3) (w 0x13541b885a10d31 0x1b8c17987810002 0x3f428884a50dee 0x52c317856301ce)) (q (w 0x15fc42481ed10fa 0xd56174864b0a4a 0x20dc3ef86d10f05 0x21c43da42ed85da) (w 0xd5412681b7124e 0x21240f680e705da 0x15ec17487df0afe 0x22ec583878e85db))) (q (q (w 0xd5616588db178e 0x21543d4835f108d 0x16b41aa87af0f62 0x197432d80650952) (w 0x192c30180e715e2 0x6dc12642ed85da 0x182c43982ec86ab 0x242c28042ed8c96)) (q (w 0x21240f882ec86fb 0x15fc42441f18afe 0x25ac07c843a85db 0x6dc2b2437f8596) (w 0xd7c1bf87b10526 0x20a43ed881d0ff6 0x15ec174846908a2 0x3b405a80b30a3a))))))) (q (q (q (q (q (q (w 0x158c1b886f70d92 0x18bc07380fd08e6 0x7c422e864b0c16 0x3b60f6857f10fa) (w 0x158a0f8c2310f5d 0x1ec43d4829386de 0x1dcc34e87d285d3 0x16442fd43818996)) (q (w 0xb2c0c34385881a 0x39c076884905c2 0x1f7410a43898afe 0xb8c2bf826112a6) (w 0x52c07e83890fb6 0x39c076884910fa 0x26143d8857f03da 0x13cc0b281868733))) (q (q (w 0x1a2c20680170032 0x10343768017092e 0x15ec3ff83bb88fe 0x7b41cc82930596) (w 0x39c0cb862f0afe 0x1ed21ebc0ed0d16 0xf5e4c283d70af6 0x133439f8069181d)) (q (w 0x246c340805500ae 0x5c1d1839d092e 0x10342c886ed09ba 0x1eba1d1c1970d16) (w 0x17ac254834712ce 0x11fc20686ed073a 0x1a2c1c482e91156 0x15fc31783d70a6e)))) (q (q (q (w 0xdc07680e703da 0x502174c399130a 0xfca1c4c2e9130a 0x1a842168417096e) (w 0x10543258431004e 0x7b42bf862f08ae 0xbb4173882487af 0xf5c11887d90d0a)) (q (w 0x164426e839d068e 0xe6401b80ed081a 0x2721c4c38905d2 0x1f4c176809d85ce) (w 0x18bc2bf81ed0526 0xa4c23f83888527 0xba41cc80ed01ce 0x15ec04e87de81db))) (q (q (w 0xe6417480ed05da 0x1d3c072877e813b 0xdfc1b3833e81db 0xb2c1c88bc71176) (w 0xba627e87528527 0x1112176c33f0875 0x1e6a1c4c7f5029e 0x6fc06283fb105e)) (q (w 0x9c41478b7d0522 0x16b460581ac8723 0xd7c4ca89070952 0x16e425886b2835b) (w 0x41402086928733 0x9e41b9840b0de6 0x3945c4899b04ee 0x31e063897e820b))))) (q (q (q (q (w 0x12c2ec89bd0429 0x1a5451c842484f3 0x71451d826304b6 0x33446e8cc51496) (w 0xbca1b9c1ed0096 0xdc43ac8667029e 0x1bcc031860b0ac2 0x151a1cec2450dbe)) (q (w 0xac407083f104c6 0x7143498245073a 0xf5e0dc81ed17be 0xaac2b080e506e1) (w 0x1a4c37983d70bfe 0x7b45ef81c50372 0xac4588839c8373 0x2b9402087331476))) (q (q (w 0xdcc0dc8213049a 0x15fc5ef809d08e2 0x2aba0dcc62f03da 0x97c10b41c5808a) (w 0x1a9428184a3009e 0x20d429c83530ab2 0x267c5b88b0100e2 0x16bc0f284670cc2)) (q (w 0xf4c3ef41e58966 0x2c1d987428427 0x84c410424d8026 0x1f1403187548427) (w 0x11b40de43538f76 0x9320dec5850696 0x103c4d7424d802a 0xb6405f851886e3)))) (q (q (q (w 0x18c3fc43738506 0x160459e439d8eb6 0xf5e00d821687a7 0x1f921ecc7ed0a91) (w 0x1ce21fdc3371062 0xfee1fd87e504d6 0x18e20aac26702a9 0x1cba133c7390332)) (q (w 0x1402205c31904e2 0x20b220bcb6f106a 0x16f42b4442f88ca 0x5444888bf3006e) (w 0x10342c8835f0bd6 0x9843d0443388f2 0x2043c344378646 0x10de21b87e3088f))) (q (q (w 0x10de21b87131049 0x2e7c25883990e01 0x2b6406584678f36 0x1782239cb7d18a6) (w 0x119a241cb9f0962 0x10dc6298a7916fa 0x414416442f885e 0x164a21bc1b908e2)) (q (w 0x10ac00786b310de 0xe1c41b83c7068e 0x1bcc1ba8a0f08ee 0x162423886950d26) (w 0x39452587a10096 0x12c4a08107018e 0x1f3c0dc84370b12 0x2a2c3c388bf128e)))))) (q (q (q (q (q (w 0x18c23887e30d16 0x10bc3dc87a1104a 0x200c2cd8c9886eb 0xa8407281070096) (w 0xdd4416846501fa 0xdd621787b90f42 0x1f3c54789530fc5 0x10bc3dc87a106ea)) (q (w 0xdec24343758f0e 0x127421f86ef0212 0x84425484b5068e 0x196441285b10a86) (w 0x11d407e8933039a 0xdd43d081c70b0a 0x329440141098b6e 0x7362c580bb036e))) (q (q (w 0x8245ef80b90561 0x300c0708ac70082 0x75c60083b08173 0x9f414e8b150bfa) (w 0x282432c88250952 0x3862ca85b30c8e 0x20941af868d08dd 0xf1c3028591085a)) (q (w 0x140c32c880309a2 0x12d42d085b90ebe 0x2df405c4209878a 0x2e623a826304b6) (w 0x2b1c02584171059 0x1f3c23a87a10a22 0x9dc15843c58a56 0x1041be882701ca)))) (q (q (q (w 0x20cc652820d106a 0xf1403981e917be 0x1f3c4a384750f42 0x832020c5a90e2a) (w 0x20cc55e846b08b2 0x30fc07280dd09ca 0x1c54020806d008a 0x2e423a849d0b52)) (q (w 0xb144a387cf01c2 0x1e844a987e30516 0x13fc269882c8083 0x1e1c1048041095a) (w 0x10bc3dc8109106e 0x1f3a020c37508ea 0x132c44e406d9536 0x18c44e40738632))) (q (q (w 0x7341cf8cce8173 0xe2a06ec5bb001e 0x6dc1a38ca51322 0x14b42dd88af1222) (w 0x1412070c5890096 0x10ec19d850d0162 0x17420287cf058a 0x75c2a280cd00d6)) (q (w 0x1e8407e81b703b2 0x17640184c10986 0x1f3c2fb85c101cd 0xd1c1c58a9b07fa) (w 0x16ec0b4805d0a9e 0x3742c4804b0a5a 0x200c07e8a2f01c2 0x1e8425d889f0866))))) (q (q (q (q (w 0x1f8c34580730f72 0x1b202ec0410172 0x331410b81ed036e 0x162406e805d04b2) (w 0x10cc44f88030096 0x1cc3dc87a10d16 0x1f3a02ec0b90fc6 0x1a2c45f8947086e)) (q (w 0x1ee43c3806b8f42 0x209405c87e300e6 0x3c178406d80ba 0x1f3c2dd852d0372) (w 0x131425e88bf17e6 0x2094036837b0f0e 0x1cc3dc87a100ba 0x17605c87e30d16))) (q (q (w 0x3c2c98afb05e1 0x48c38d406d8072 0x1ce0ec81d71142 0x1cc524803300e9) (w 0x1b42de85bb17e6 0x1f3c0dc800f0072 0x1040b488bf0f42 0x1f8c345842700ba)) (q (w 0x2b643d0403380c6 0x1ce38987b880db 0xce3c3837b0066 0x1e1c019806b00e5) (w 0x2092019c0630fc6 0x80a035c033088e 0x1edc0dd86fd05c6 0xb4461387b912be)))) (q (q (q (w 0x1e843f182a101fa 0x1ac3f1817102d6 0x31fc042406b8082 0xdbc007803903ee) (w 0x10cc4018589105a 0x16241a3838706da 0x14a2039c4331006 0x9041988bef01be)) (q (w 0x2a645cf82151276 0x1624025819f04c2 0x153c0db88de8163 0x1084058871b0e32) (w 0x20b421e861f083e 0x5ac3d0804b00e6 0x200c02e804102e2 0xcc4128433145e))) (q (q (w 0x17603587cf01fa 0x18341c981450895 0x1b443981c301fe 0x1ac3e78a8f0f72) (w 0x1743f1882d0c5a 0x10cc40180fd145e 0x1e840208033104a 0x1e8464688368067)) (q (w 0x83a019c03300bb 0x2a3c12d87cf03d2 0x150c49a83cd1806 0x16140e385b70b62) (w 0x1ae3f184730f72 0x5d403585b70421 0xcc020816d02e6 0x28ec06e406b8f42))))))))) (q (q (q (q (q (q (q (q (w 0x36c3d382e10652 0x48411f898d1036 0x25dc0ec81d70e36 0xa2c16287cf02d2) (w 0x1ee43c3806b106e 0x5d43f187a108e6 0x226a036c0330082 0x1b441284b30372)) (q (w 0xa2c16287cf08ea 0x11cc3dc806b106e 0xcc0ba87e30f42 0x6e43b640338082) (w 0x1d3a035c7710083 0xb2c3b687710372 0x3243b7806d858a 0x2acc181859e80e7))) (q (q (w 0x1cc3b8827b11da 0x1e1c064876f0082 0x6441881828083 0x1043a780730f0e) (w 0x1062db87828033 0xa640ec82810e45 0x16dc3c188bb053e 0x1c8a039c0c90ede)) (q (w 0x28240c340b183ae 0xbdc03980190c8a 0x18e2035c74f00d6 0x191450481970d16) (w 0x6603580730032 0x62035c68b0dd9 0x66064876f00da 0x1c8a036c14d0889)))) (q (q (q (w 0xa6c0d781d70aa6 0x172404e876c80e7 0x1dbc0398771173a 0x1e0c2ac871f0192) (w 0x12dc25785b70b66 0x25bc3c380630e9e 0x1ce00c8773084e 0x1b4c5ce83890b9d)) (q (w 0x1dcc213896f00c6 0x2c40d740b98032 0x2d405c87710536 0x1af41bd80d30166) (w 0x1acc51080e9069a 0x1d3c32e899f0c92 0xa3400c877300c6 0x16dc2dc85b30f06))) (q (q (w 0x13b43b740b180e6 0x1dfa039c0730162 0x1d3a039c07308ae 0x643b980630e0e) (w 0x221443640b18ede 0x15643b6871f013a 0x2c0425b86070c8e 0x1dc404886610cb6)) (q (w 0x18c3a7877f0162 0x32403980190ee6 0x1ce31f83148033 0x24a2048c25f1025) (w 0xac3bf40b1858e 0x86c05cc787016b 0x376342853e819b 0x112407484b30889))))) (q (q (q (q (w 0x1dfc22b84150c5a 0xdec1bb40df9602 0x1e1c2b7836d01be 0x254c1fc896f0286) (w 0x109c29b8b9f1532 0x11a40f240df8032 0x1e0a070c58500c6 0x37e3b980df191a)) (q (w 0x39e2c284b3025d 0xce2084c1c704a5 0x6408487770546 0x3b405e41098d16) (w 0xb2c3b885210236 0x1e1401086cb0856 0x85c2d48543030e 0x1aec09f860b0c12))) (q (q (w 0x2c0c0e385b10b6e 0x42412c82690e7e 0x12bc25b868b0b0a 0xc9412582248043) (w 0x1c144c341098632 0x268439c87870822 0xb843c287710c5e 0x19a084c68b0212)) (q (w 0x1ddc23887870c8a 0x664151874f0e92 0x840848169032e 0x64073817d0952) (w 0x161406f80c90ede 0x172c32882c08043 0x268c4bb4067908a 0xa84066810b04aa)))) (q (q (q (w 0x19ac2e080190072 0x39e32282e10c52 0x1e1c07382f70ee1 0x39e00c800f05fa) (w 0x2d654780b50ee1 0x1ec343822f00cd 0xe407380b50f0e 0x6406f80210f06)) (q (w 0x663b680c90ede 0x8617e86890349 0x1e1c3298155093d 0x254c1308899173a) (w 0x1dc2033ca9905c2 0x138c3c140b5819a 0x32940ba87770362 0xb1c14e874f036e))) (q (q (w 0x254c033877104f6 0x1dcc613876d04c2 0x19a2033c0190efa 0x1e424587250b8e) (w 0x6144ca82eb1022 0x8a03cc6450c52 0x864169822b01fa 0x1dc40fd81b500be)) (q (w 0x2a644c2827505c2 0x70c56c887304c2 0xa241bc819f0032 0x1dcc033876f0eda) (w 0xe9c32b892c8047 0x1dc431a858f03ee 0x261400788c505c2 0x643be80091532)))))) (q (q (q (q (q (w 0x1db414483790022 0x6a43b980670ede 0x40449040098046 0x254c10b801d04ea) (w 0x460e18ad910e6 0xf62011c1f70169 0x1894007858b0842 0x12a42d68039162a)) (q (w 0x2f0447c865b0f06 0x9bc01180190efa 0x2d63b7828f0c0e 0x2405a81c30ed9) (w 0x42004c0670ede 0x28743d5406799aa 0x287421240b587fe 0x120a06fc779019b))) (q (q (w 0xc7c191801f0196 0x7e629817508ea 0x39e004857f0ed9 0x1db4080c26100cd) (w 0x39e07387730032 0x1dda084c4d70e95 0x1dfc26e812f8eca 0x4fe31580190efa)) (q (w 0x265440c848b091a 0x1dbc00c8009028b 0xf24625414d81ce 0x11320b6ccd90d22) (w 0x16e409f806d80da 0x197433086050c92 0x322c2be846102da 0x1df43bf84dd0eee)))) (q (q (q (w 0x4fe5cf862b0032 0x39c3b78009029a 0x2c414b819a829b 0x35c45240b18aa6) (w 0x1a5434784250d72 0x11d40e28b3b1276 0xfc05980b10e9e 0x85c39181eb03ce)) (q (w 0x6dc0eb81d9041e 0x1dbc0a6862b0032 0x984004857f01ce 0x9ec14e87730eda) (w 0x27f201fc0e70ede 0x39c3b780090afe 0x1db401f87710ee6 0x5e456683f0807f))) (q (q (w 0x304c17181bb0392 0x21644af81ed000a 0x102002c57f0c56 0x123c32d8041807e) (w 0xf345cf887e8163 0x14f429d81d301af 0x15dc3b9801902ee 0xfc3c180090a3e)) (q (w 0x167420e8aea81cf 0x108c36a86950ae2 0xdec3bf870d1916 0xf3406b86910972) (w 0x14f429d835b0382 0x15dc315801910be 0xfc3c180090a3e 0x8cc058804101ce))))) (q (q (q (q (w 0x133a004c03f0f06 0x1014599403f8636 0x1dbc14d896b03ae 0xb2423e876d007e) (w 0x643be835f0012 0x10621080f8807f 0x119a058ca8f0011 0x1dbc06bcc530b4a)) (q (w 0x2df401f874f0162 0x2c64c2876c807f 0xd7c23e88cd06fd 0x53c12082f281cf) (w 0x255c158844b0dce 0x198447c8605105e 0x221404e414d8cba 0x5ce2d680bb1476))) (q (q (w 0x5cc32d80251749 0x12d41d787250eda 0x39c3a780ed029a 0x643be80b10ede) (w 0xc6401f87710056 0x965be8b9f0012 0x1e1c2b788550ed9 0x260c1e9403f8056)) (q (w 0x134422d40b18252 0x17042e4867f0486 0x234201876d0162 0x1a1c2b7857d1916) (w 0x2400c87870606 0x2361bb87770a6e 0xb2420984871725 0x135c63a88010c66)))) (q (q (q (w 0xfc3b8808d0c8a 0x12741d786ef0e4a 0x643be80090b72 0xddc3bb8b9f16fa) (w 0x1104211403f804a 0xebc392856f1822 0x19843c38603096a 0xddc01f89070cb6)) (q (w 0x2e7c5be80250eee 0x18d416040258efe 0x8c01c800f0076 0x9201dc0190efa) (w 0x2a3c3b840259972 0x1804317876f007f 0x84004408d8012 0x86011808d004a))) (q (q (w 0x187430d86570075 0x164c4628bd68077 0x20642d68489001e 0x9400c877d120e) (w 0x2c60108787011a 0xa0439181d90325 0x39e00c877d04fe 0x3e40158a9b0ee1)) (q (w 0x39c312877f0842 0x1df4004803b0162 0x191401c80230032 0x6b2010c0210f0e) (w 0x51409f40238b22 0x23401080250032 0x9d4439876c8057 0x1a2c13381868077))))))) (q (q (q (q (q (q (w 0x1dfc36d812e8163 0x643be839b0c26 0x1d2c3bf40e78012 0x39c3c380230eee) (w 0x1df4348848b091a 0x16e42d985ad0042 0x8e00c808d004a 0x197447c84070731)) (q (w 0xac3b7803b0046 0x1dc408687768047 0x18fc3bf84951242 0xe6c0db81cf037e) (w 0x1e1c01d8291051e 0x241c3b786070952 0x1a2c015865b0cc2 0x9400480190efa))) (q (q (w 0x660118021011a 0x165a010c6bb0671 0x643c182fd107e 0xb62011c76d0012) (w 0x124433f86170942 0x24343865305fa 0x15ec3b640238046 0x1e0c011807b0b82)) (q (w 0xb241b940258032 0x943b8863f17d6 0x78c00482fd0ca6 0x1dfc316851f0abe) (w 0x8c03d85770b82 0xfc05c80190f06 0x1e0c0048bc10ede 0xcc3b540098032)))) (q (q (q (w 0x8e0c880088033 0x9623c82a30341 0xae02d807d01f5 0x55201dc28b00b9) (w 0xfe4a98b9d04c2 0x16e3d087070f9e 0x1e8402d8adb0ed5 0x1f8c165803a80b7)) (q (w 0x6201dc01900b6 0x1dc15b405b8e0e 0x9840db883b041a 0x25dc4a98a99173a) (w 0x1f3c00c80fd0076 0xa2a01dc7a100b6 0x6401d87e30596 0x239439f403b80ba))) (q (q (w 0x1dac1648009075a 0xce3e787e30066 0x16b42c48cc71005 0x9cc41b865b0022) (w 0x20944398bc10c0e 0x1ee401982610192 0xdbc0b640118076 0x4600880188067)) (q (w 0x2200cc18b0011 0x17621c805b8986 0x1e844c280110f41 0x10e2008c03b0f72) (w 0x2ff400b403b880a 0x43cc408d8a36 0x39e17d80108173 0x42076c40d0b0d))))) (q (q (q (q (w 0xc7412c80ed10ea 0x3b62c187910aee 0xb8417385970021 0x3b62bb878b01da) (w 0x77c3f680550749 0x29c0d7880b01e6 0x1560fb827b058e 0x7dc43a80dd0021)) (q (w 0x22053c57701da 0xe5408740dd91ee 0x1042bc40ed8226 0xdbc0ad404197ee) (w 0x436230879881f7 0x18c16880dd0f2d 0x2206ec7510632 0x37606e878d0da2))) (q (q (w 0x1e2c146804d0f31 0x44075878d058a 0x1943c6404d81ba 0x43e3008aa281bb) (w 0x1f12094c1410f45 0x1da43ec412f8d2e 0x5163458626827f 0x1baa055c0ab0f89)) (q (w 0x5360a282690446 0x1d020aac4bd0925 0xd0c1a28af703e6 0x56e213896f0022) (w 0xcfc39884c30885 0x15d42bf86be82e7 0x9844b784990022 0x25dc38b81b7084e)))) (q (q (q (w 0xd041a280fd0e0e 0x56e0b9815b0e5a 0x1cb20bbc2cb0161 0x1cec0b981770192) (w 0x3243ec415b82b6 0x1f4a0bcc7a502e7 0x604004417d873a 0x1e3403187968303)) (q (w 0x15dc2bf879c8307 0x1f7c37d88208323 0x66e0c780088327 0x146a0cfc4e91121) (w 0x220c7c411031e 0x130448f41a58b36 0x6d607e888a835b 0x25a20ddc1890011))) (q (q (w 0x14c08b856b005e 0x25bc16f40538592 0x244461941bf8632 0x7061af894f083e) (w 0x5420e6c4bf0011 0xfac3e541d381d6 0x79600885850afe 0x29920f3cc4d0021)) (q (w 0x2ec4a785bb03a6 0xe40f387bf037e 0x442bf858903ca 0x7964e880ba83a7) (w 0x30620f3c6451609 0x1c2c0f9c41f0506 0x7941bb85e70c6a 0x74c0fb85890aea)))))) (q (q (q (q (q (w 0x6fc008857f0072 0x2b3403c41bf8022 0x196c4ca876707a2 0x18a454c8055173e) (w 0x440c984790c8a 0x44075840d0632 0x56c57a853280ab 0x11e453d864511e6)) (q (w 0x1e20adc0090986 0x1e662c85b90b66 0x5ac0b8818501bd 0x13444a9815b0ece) (w 0x24261893d0a26 0x18a423c840d04c2 0x1ed400883190326 0x1ffc00880eb00aa))) (q (q (w 0x15fc2c281d3037e 0x1c7202ac5750b12 0x624089805301e6 0x1d9a029c2c908fa) (w 0x4402980f38bde 0x14e3e587df0ffe 0x14c4029840113cd 0x79c3e585c10012)) (q (w 0x16242ba88290002 0x442c280550afe 0x62654782b280a7 0x1f2c0dfc0011051) (w 0x1f7c029818903a7 0x14e008858500aa 0x5c04681630225 0x1034345847f0596)))) (q (q (q (w 0x22fc08280f0802f 0x5c3b3808d8012 0xa8c34580110c52 0xacc41484570ffe) (w 0x14c0d289e70192 0x162402a87ff0fbe 0xe8a00bc5850afe 0x253c23f87b309b6)) (q (w 0x1a2c206800d0072 0x4140a9874080a7 0x18a400a801318d2 0x232078c4570022) (w 0xd42046c4570d16 0x81c314808d0256 0x14c34582310072 0x8c4008805301e2))) (q (q (w 0x3401c894f040e 0x22029c68b081a 0x9f436040f1897a 0x14c61980f10dd2) (w 0x253c11880110c52 0xe4345840d001a 0x5c2bf85890aea 0x54e4f7875a80a7)) (q (w 0x1a2c1188629011a 0x79607885168313 0x4402981890ff5 0xbc2029c57f0b12) (w 0x19143fc8039142a 0x1fb44aa80088313 0xf742c988f10c9a 0x19342c981d9175e))))) (q (q (q (q (w 0x62600881890b7a 0x93c2fa838d0259 0x103c384420384d2 0x16ac10181268413) (w 0x4c32a839f0412 0x81c4788593067e 0x42101c039129e 0x16b42dd87d11426)) (q (w 0x80e01c894f0406 0x20740008a8f0f89 0xef2106c5ad1426 0x5c01c82070256) (w 0x440e42118afe 0x83447882108433 0x15d402981890406 0x15fc00b85890022))) (q (q (w 0x626512800880a7 0x15aa101c5ef0ec1 0x80c14183ad04d6 0x4410c87c50012) (w 0x191422942038f5e 0x1c0c0fb80390f62 0x15fc00885751356 0x14c2bf8203002e)) (q (w 0xa3c306856c8407 0xc0e182cf03ee 0x145c22884d1103a 0xa8c01c851b0dda) (w 0x24322868b081a 0x12f41ea420d8f5e 0x1a2c0068009041a 0x80c06487f9081a)))) (q (q (q (w 0x16242bf801700a6 0x512106c5750022 0x13a4004898705c2 0x2954078851709a2) (w 0x3415186290b7a 0x516008868b081a 0x534001858f059d 0x145c376816302ca)) (q (w 0x1cfc345840d0546 0x5141c2800902aa 0x1ea4206868b001a 0x15d40298203041a) (w 0xe00b857f0b12 0x11fc0c581490a25 0x14e00484bd081a 0xb840fb88930215))) (q (q (w 0xb7461582d1164a 0x9f46808657024a 0x14c32280390c52 0x253c52980110012) (w 0x2282029c0650072 0x244b384a90242 0x1f6c47883470e76 0x253c02985bb1222)) (q (w 0x5e43ec8039040e 0x1542ba80030fa6 0xe00b857f0b12 0x244452980dd02a1) (w 0xe43e9835f129e 0xe44e888f480a7 0x442bf80170006 0x43fd41458aea)))))))) (q (q (q (q (q (w 0xc0298a8f0f7e 0x5c00880550b12 0x5262ba81450afe 0x4c20a6c8530b15) (w 0x289437089a30112 0x231431a870b024a 0x18a40a48009029a 0x5c00180530072)) (q (w 0x15d402a85890afe 0x4c60a280110c8a 0x14c09880810011 0x5c00180550b12) (w 0xeaa001c5750afe 0x95c1678611033e 0x3dc1b080c2802f 0x5c0fb879f0baa))) (q (q (w 0x13a428a847b06ee 0x1ba420885e50116 0x1aec5eb841f0976 0x193401c83c3073e) (w 0x5e345859306ce 0x1a2c3c283a9030d 0xdc43354053858a 0x1561708739064a)) (q (w 0x442061c13d0011 0x11ec3e640f79482 0x3243da4111883e 0x51634588868263) (w 0xbe40a4c1bf0021 0x556018871d0352 0x7140258097070d 0xc3ff8001028e)))) (q (q (q (w 0xbbc17c87f70022 0x6dc1a387ed0352 0x126c0a4409788ea 0xc9c04b843d0c2a) (w 0xb2c3b38155027a 0x309c13e83df10b6 0x1e7454787cb12ee 0x1b444ca8010812f)) (q (w 0x1ed209ec4a90fbe 0x25c3da4149930a 0x4436c87df12be 0x1b6404087de812f) (w 0x4f40db8011012e 0x1b644c287b512ee 0x2b7400840818022 0x32940828828812f))) (q (q (w 0x20840dc84710c5e 0x12a40818828820b 0x208434a884a8207 0x31c1028bde827b) (w 0x11c449d8105027a 0x20840018abb0c5e 0x2b8c34d866a8007 0x1d9a063c55904c6)) (q (w 0x31c04b800302ee 0x19144c287b50c5e 0x208400886d90fbe 0xb2c57880b08007) (w 0x191400181b90ece 0x4436c87df1042 0x1962001c9850f6a 0x2204bc4b70b72))))) (q (q (q (q (w 0xe00180818102 0x25c040c0811041 0x202063c0110c8a 0x40c00440819602) (w 0x191400185b30cb2 0x31c00886d90fbe 0x24c10a40038102 0x2740f6819117de)) (q (w 0xb8417286630b2e 0x254c18e8b9d173e 0xe01f800304c2 0x136c31a861f0359) (w 0x10342c885eb1222 0x2060a8847906be 0x8e40a582650199 0xa3a049c31f0646))) (q (q (w 0xc44305865b044e 0x196a063c6010abe 0x1a9c302841b105e 0x15f43fd80510896) (w 0x254c4218557018e 0x442b78a1d173e 0x33455b82eb029e 0x8e40498107012a)) (q (w 0xddc0658323063e 0x180407e80811116 0x112c5eb8c488127 0x27a433e84d109ce) (w 0x443df86850c7e 0x287406f869f05c6 0x20430087fb162a 0x5ac0b880090986)))) (q (q (q (w 0x1e6204ac2e101fe 0x37c080824101f6 0x3f4040888b00c6 0x15f40b581710c02) (w 0x20444580ff012a 0x2d418e409581fa 0x241a04ac16b012a 0x2542b7801100f2)) (q (w 0x24c0b8808106ee 0x24e342801080f3 0x286c402869f063d 0x37a04ac185159a) (w 0x1a7a05ac31f02d6 0x1a1205ac0b5143a 0x70c1eb40c7825e 0x37e3298010819b))) (w 0x1ec00840ff8402 0x8043fe80108203 0x10391fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,1026875694984388649),(2,3800407617290686079017),(3,12080947347),(4,156),(5,128657491853445),(6,9445791439210440949862),(7,15638241382),(8,2080894),(9,128657491853459),(10,128657491853475),(11,39715473597214220588024473991319961696),(12,10805780576),(13,436884901539946505),(15,53330676457497),(16,9445602264932790157408),(17,12953329760),(18,77379369982105933885259872),(19,468396903785209861),(21,64383085321298100150673540),(25,19608263130768157755804011729968070729),(27,1630311),(28,15369789542),(29,990910679572824196),(30,135805726416998),(31,53330676473897),(32,70126147119328882098348185),(35,31435318265738588806365201),(38,833265447067197480),(41,106115154485344),(42,5192871323468699784114859615928438),(44,70126147119328882098487448),(45,14832803936),(46,118761551708256),(47,855785096552431718),(49,5704785945),(50,105559626350633),(51,3837301105437970923561),(53,990902431893364832),(54,171521921191263944284595017396251668348998),(56,217710416633932),(57,9445881521095505600608),(58,125907236061286),(59,57728051781671),(60,69218861918294222433361941),(61,17114718310),(64,125908377215072),(65,9076870068534930620518),(66,9076843043636752203878),(68,12215214247),(69,11678236816),(70,32071296806634036808067719755785904153),(71,684616968858689560),(72,3837386673830488252424),(73,17248010336),(74,571992890361061401),(75,8187977805),(77,3837319124235667644433),(78,60480052191273),(80,954863185084293204),(83,472933492654088232),(85,116560447045685),(86,633899656173319997991035486375),(87,77379443782593026330927200),(88,12953518176),(90,38386936840389744455262224),(91,83571407069208),(92,69825498374184),(93,1062975420436652134),(95,10403119255),(96,14228807835),(97,14765260940),(99,9482774988352136052801),(100,696373),(102,3837359652233126740009),(104,31435797948646747881676805),(106,9445804952208547586144),(107,53332354179097),(110,12885696576),(111,2056318),(112,454916894383153193),(113,160630891546948053393114602613965475487760),(115,9445858986051112845408),(116,450410546178203720),(117,8523620417),(118,896317491655155862),(120,14832853088),(121,8412399914580615897141),(123,7969813182946041077896),(124,1031440325292630162),(125,292185285143085369019766980630),(127,138002937053249),(128,16040050790),(129,954873079011115073),(132,4685936918815998361673),(133,9076870068534930358374),(134,5973286952),(135,12215287927),(136,120410818682976),(138,7969894260933339037828),(140,1153052362061488304),(147,1126006021392851088),(148,105565331554356),(149,1794195),(150,1071984267951915110),(151,954863183070920769),(152,125356405981269),(156,486444288650321956),(157,9076870065234516426854),(159,954868678414213170),(160,105565196312628),(162,106115623952480),(163,572010482681241625),(164,1026919677798309929),(166,125905088233574),(169,900826040493473816),(171,4685909892270431715350),(173,4320650952787600046249144545443934),(174,95668720124007),(176,7379557918178792431769),(182,19608263130766042024916703138560942150),(185,116561117970485),(187,106115020038240),(188,116561118920768),(190,954873085051469896),(192,11678261344),(193,116561117773849),(194,8523358255),(196,14698422455),(199,9445723876415105015904),(200,15301681255),(201,1026937276158959716),(202,7121271975400449507472),(203,106113677860960),(204,106113677795424),(205,10805715040),(206,15638012006),(208,9445723876418057928800),(209,8634071639125398847512),(210,117111478820960),(213,128108474212454),(215,100617461989529),(216,8449568162992670687328),(218,13422501913),(220,463917494554664985),(221,12953329817),(222,30528513234075623891288068),(224,70126147164364879043305558),(226,468396903651024913),(230,14832853205),(233,1026920779122245729),(234,3837377684774920298501),(237,9445723876418326364256),(238,137451906982042),(240,46732801245209),(242,9445732885267049873504),(243,69826371133527),(248,140751716122676),(249,1108009767845666999),(250,794701),(251,16577388646),(252,55617339782617703767531593),(253,100616522457190),(254,100617059360870),(255,100067236438178),(256,116556756058177),(259,8449626709787826757734),(260,8781713156154645291153),(261,9445804950009323208909),(265,1026937276159164516),(269,17114783846),(278,4649016391476346994729),(279,9445804948359854268518),(280,140751716917332),(285,1648386740300103745),(291,128654740119714),(292,9445723874768790487136),(294,1053962173263577153),(296,8449631200742399557786),(297,55531042054180),(299,74357498213472275128426598),(316,4501473968481303314457),(329,8449581669393506705492),(333,1031424932129742981),(337,905329638778912864),(338,292182262275129493440568803350),(339,105563317854232),(340,69217681637475212269338648),(341,34088551759894),(342,8191327260608715554912),(343,1148553160883421328),(346,9445804950005765775456),(348,9445705857618749947999),(351,116558433886297),(362,12752076954),(365,633895426002997624247709122656),(372,98966247776308),(374,7969952822022749962372),(375,15772139683),(376,71335183677961896250147016),(383,140750441865369),(384,7121271975399778410649),(392,554003234286264358),(395,7084410011900531949695),(400,135805323763814),(406,8449473576405178662976),(415,108312768168068),(417,116009349562500),(420,172883715516359265245601222197226005659678),(423,810731501515186228),(425,954868686333870134),(426,743151115872550929),(436,954878033189175392),(437,1026932878649892996),(443,1638599),(448,633883334198592281802164404277),(450,9445795941158921568352),(455,1108009768114151602),(456,53330005368857),(459,30829600855720030204215300),(460,554002681107202052),(463,16040943718),(464,140203773485158),(467,1053962173263806629),(471,222658218901580),(472,9224425985282399314074),(473,729663412841750553),(476,1157531219925573796),(477,77378668915749792311877728),(478,120407396073604),(479,129203489095812),(481,16040452198),(485,240188176235921611682650202128),(493,1031441426146426982),(497,619044377325407096303517343945),(499,114911918678112),(502,77379443800613471214829664),(503,4648863263041232551952),(505,3800475185030400983044),(506,31435613377605626835050520),(507,11073413173),(508,696397),(509,140750441873561),(512,6510256181),(514,117112149655684),(517,106115086327859),(518,14027399264),(520,14026940512),(524,396363501016621075),(529,4353927053985891147849),(532,116561655931021),(546,38085074460002242498494494),(554,463922444504834121),(559,13422633061),(572,119311307448416),(573,119311307055200),(575,119310501748832),(576,125357748953229),(578,1148519072331546776),(579,119310434631777),(588,31435613377602877586178072),(590,217710416576588),(592,14966546529),(593,1765464384605634593),(595,999920078253867162),(597,11476983911),(605,121510733455456),(608,121510330736736),(609,121510330343520),(610,121509793472608),(612,995415378645057633),(613,121501739647029),(615,6174449705),(621,128657491853511),(624,32040076422541273759055895),(627,140202699612256),(628,122610244640864),(629,140202699120736),(631,139652943790177),(632,292182262275129489041381335062),(633,139652943790238),(643,13422633063),(644,122610378874976),(645,122610110439520),(647,141302076940384),(649,8191345279406278180960),(650,9445732885817342558304),(651,9445732885816805687392),(653,9445723876418527690848),(657,6980149301),(661,224307486343244),(664,1071984266945257574),(665,1071967224515027046),(666,129203757678755),(671,1153061708849668198),(672,66498890031570548171382820),(681,9408663735839751299175),(682,3837377677078271795236),(684,216061149134924),(691,1062975419631042662),(693,7121267469050499432550),(697,1126006021661474960),(709,129757741351014),(715,140200484061280),(716,1153027620230922398),(723,4630945797),(724,220459195646028),(735,213862125879372),(744,9224480026828995739751),(747,574464024742419781414476505113),(748,328785315336847385),(752,119687567288489461315674144),(755,1108014716520284262),(756,9482693894969058492552),(759,69825498357785),(766,125906229543045),(767,54429986775078),(768,974901),(794,8634121187518869840077),(800,83419276146178875927494674),(815,77379960363496781145694330),(818,8117540284311662231647),(823,633891798155496993303129145440),(824,69218862391245859177250918),(825,8117526769117149986913),(831,1153061708313116862),(834,17249067104),(836,141304358510688),(837,17248559200),(843,6510092343),(844,3911115109377417396240),(845,1765480877145907216),(847,1783495275789672464),(849,1058473469204021350),(850,3252489),(852,1126006021661343888),(853,3350797),(854,3542063117819367899152),(855,4648867771588662247440),(859,7010587004609114587238),(861,106114550341728),(862,3252501),(866,3252503),(867,8449428540408032542774),(871,1126035162142490787),(873,53332018733111),(877,1062975421309165769),(887,3252549),(892,131403519107230),(895,810717758425063476),(897,819754096751550516),(899,12282405017),(901,1053962173263970376),(904,38387896309796549945917471),(907,89070240825384),(908,130307497607301),(915,3099291715506031206418),(916,574469467897426504574728593493),(917,89070240825430),(918,810737003167514676),(919,12214337590),(920,954852191243370580),(922,118479416344720865891827728),(923,100067437764770),(925,864780198695960640),(926,1125997774183284880),(927,12953460894),(930,1153052361860161737),(931,9224480051020600803506),(933,463922444504809545),(954,14698307716),(956,3541982045879048273936),(957,120407396147332),(970,137451906982058),(985,633895425892231583163510210656),(992,3911146642273403936823),(993,106114550341785),(996,5192871329514251331994331001659550),(1000,1053962173800874068),(1008,9445881521099733450896),(1012,55617303037778584379998344),(1013,138003206545604),(1014,108312969625746),(1015,117108324352147),(1016,16577446042),(1026,1783461189653897241),(1027,4353900032388126728239),(1034,9076843043636886421606),(1036,69825431552084),(1041,1153061709118423142),(1043,3911115109376611991556),(1045,1031440325292736658),(1052,8560320693827207323829),(1055,6913040425),(1056,10201342041),(1057,119687751796449950673780752),(1061,3244117),(1064,224852409729028),(1068,3691421716),(1069,15302172819),(1070,120411020501088),(1071,59380540940329),(1072,1126035161941237907),(1074,53330676531225),(1075,1031423831544315944),(1076,69823350890549),(1080,15301255205),(1081,3557179433),(1082,1040485),(1084,1810540),(1085,1941725),(1090,1648386740300103743),(1092,9224389965831564861542),(1093,13423018073),(1094,121503283060772),(1098,2324505951910792298504),(1099,12349513875),(1106,396351403905458196),(1108,140200082071718),(1109,1049449226176331828),(1111,8560320698775345209508),(1114,6778445877),(1115,1031449123533430937),(1116,120960977666261),(1122,1058473471150293094),(1127,138002938036308),(1136,124809335472341),(1140,29139474128901),(1144,1062977070777671843),(1148,753715),(1149,144297005506039699775274166959535303147545),(1151,15302557780),(1152,5354813653491273922465216791248900),(1155,1040492),(1156,59380540940324),(1159,486445941139087396),(1160,129208187396292),(1165,633895425966095133300089233584),(1188,16845807780),(1191,125909249663177),(1193,4362412064),(1196,1004359347591618633),(1197,959382182505209964),(1203,50583374045252),(1206,129205569773722),(1207,116556756066369),(1211,1482916),(1218,3691421737),(1221,6174449684),(1223,16040419490),(1226,1040476),(1228,391847256133115929),(1231,50583441154116),(1240,55529028624425),(1246,8187682853),(1249,15369412771),(1252,4685936913316762279977),(1256,1941631),(1271,12953493657),(1274,10201276501),(1275,9445602264933259804825),(1277,130307900031154),(1279,3247018808627530489881),(1280,8523710556),(1281,486445941139071012),(1282,46732801359897),(1285,8818075149170713051174),(1292,4353823444802960932889),(1294,26642653209),(1296,50583441154068),(1300,9224480051571094864050),(1301,109961364119641),(1305,7248552021),(1308,396351403905458184),(1309,463904850170945558),(1311,138003475005653),(1321,1053962173263904832),(1322,1053962173263806516),(1325,38387305919409498479771664),(1329,6980149316),(1335,125357210992677),(1336,4989943235028163053393220659781640),(1342,128657491853352),(1345,572024230804463647),(1346,396363501956341780),(1350,105565264314520),(1351,12953510069),(1354,468400752277372933),(1356,4362584105),(1362,53330676416537),(1363,1153027620230922289),(1374,119989724767243647712436242),(1377,116561655046169),(1378,31435318265738591692202009),(1380,1157550457016320096),(1389,53330676359193),(1390,8523620437),(1395,15052993565896005427204),(1400,8188076117),(1403,140202900865207),(1408,745557),(1409,57181383442473),(1418,138004079018197),(1435,120960776315059),(1450,12148162597),(1452,378340305407344664),(1458,1031445275444158665),(1460,218256615178265),(1464,53330676359185),(1470,794715),(1471,135804183290052),(1473,6778429481),(1477,3800421139085892444185),(1480,3800421132487614578713),(1486,4362526767),(1487,107),(1499,468429891147571236),(1502,7969822202239789449352),(1504,827445),(1511,8227927965295285297234),(1515,1053968221517553861),(1519,531454995149824019),(1523,3579082729848782200849),(1538,3837377660034230853640),(1542,9076667383459068944550),(1546,4685936917165052977193),(1547,74356059205296692592320662),(1552,12349513891),(1555,1507509),(1556,125357748199465),(1559,129205569732783),(1561,128657491853398),(1562,1031443076219551877),(1567,3579064689608527888401),(1574,69823350890537),(1576,6980149284),(1577,3556974611),(1578,12953501750),(1581,15905841244),(1584,619044377030187124733630783666),(1587,1053967671761666148),(1588,1053962173263577112),(1592,125357748199527),(1596,109962236919945),(1602,1130529415317094613),(1604,137451705639082),(1606,827433),(1608,8707917172661021925538),(1610,1044961021390299300),(1612,105565331562648),(1618,328789163828871193),(1619,35667149065308140994945062),(1623,4353827965996116385811),(1635,1062975420436652185),(1642,3557105699),(1643,1031445275444158597),(1659,9445804950007443751057),(1668,105558821044277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3408181ab1189 0x31c411410591fe 0x1dd4398838f0a62 0x1f44430807b0356) (w 0x3fc081894f020a 0x4410d88ff0072 0x17a415740c78402 0x1ee03d821b1046)) (q (w 0x139c1c78283025d 0xc4191816900f6 0xd8c03a8549005a 0x1f443cb8261018e) (w 0x6ac07f821b020a 0x23fc0818039129e 0x1a12016c2010022 0x4401681f10d2e))) (q (q (w 0x30416c407b8402 0x1ec3e2830d04fa 0xb43d7827d0c4a 0xe410080110436) (w 0x7c2016c0ff11fe 0x1ee10080110d0a 0x1ec060c26107e9 0x31e016857f01fa)) (q (w 0xb4c45484ab0909 0x8040088319018e 0xb43cb807b051a 0x1f14002802c818f) (w 0x1603d8797018e 0xb42bf80670f5d 0x75c0d7406784c2 0x19c14d85530e62)))) (q (q (q (w 0x441308aa50ec2 0x1e5c00288ff0402 0x16002812f005a 0x97c016c4010f11) (w 0xc7c18e85590946 0x28cc4cf8647079e 0x12cc234865d16fa 0x6dc007855080cf)) (q (w 0x3a42c4822b0622 0xd1c2d680e10f6a 0x1aac510802900c2 0x8f41208b710a56) (w 0x98419184a3048a 0x28cc4cf83cf0ab2 0x12cc5be865d0c8e 0x1e24002806708d2))) (q (q (w 0x18d2030c0050802 0x2b46064067876e 0x1f8203dc2c504f6 0x194c039818f0c7e) (w 0x2e740088ac90f96 0xc8c0b888050d3e 0x287403180050986 0x1e72039c31d0012)) (q (w 0x1972039c07304c2 0x108c1b7860302da 0x26643e540ad98e2 0x86c2cb853f05c2) (w 0x1ffc342823b015a 0x18c002882908f2 0x114450e8721173e 0x1ce331860100e6))))) (q (q (q (q (w 0xc7c33482651085 0x2064402848b0646 0x440c28645132a 0x18c50e8b9f00e6) (w 0x1ce5e0801f0c02 0x1423a80810369 0x2d92056c07300c6 0x1402d807308f2)) (q (w 0x2543c840c780c6 0x4204acaf70022 0x282c0fd40e189ce 0x88429a85ab03c6) (w 0xd9c3858575080a 0x10e445c854b06ca 0x1cc64288e1087e 0x182c031800500b6))) (q (q (w 0x21643df8295036e 0x181c32d85ad018e 0x153a074c6010522 0x129a07fc61f086a) (w 0xcfc3bd87ef179e 0xd9c309852f18c2 0x16c58a843d012a 0x21643df860d04de)) (q (w 0x3a407f80c70ff6 0xa44303865b0b5a 0x18040568295036e 0x1e4031800500e6) (w 0x256031800500e6 0xa4430389bd0529 0x18c002807300f2 0x201c05a83ee815b)))) (q (q (q (w 0xc8c18e817102d6 0x6dc0a6857d015a 0xa5442c86070c16 0x1cc04a80790522) (w 0x7c3008063000a 0x119407284f0803f 0x1e600287d880e7 0x91a04ac96f0009)) (q (w 0xb2418040ad8352 0x31e2c88c94816b 0x81a006c00f0019 0x11f402040e98072) (w 0x3fe32b88608083 0x19aa081c1b304a1 0x188c41541058c8a 0x2be23f80ae825f))) (q (q (w 0x29a09ec039045d 0x3c46240a78b0a 0x54634587b28297 0x70207dc63701f5) (w 0x1a2c16d41558c3e 0x596314866882c7 0x1ca0b5c63b0549 0x7c06040738c76)) (q (w 0x5c631f80108183 0x420c2c64f0021 0x86c00841878ca2 0x63e34380108317) (w 0x420cfc30d0021 0x173400841ad8cee 0x6fe2e980108367 0x420e0c6750021)))))) (q (q (q (q (q (w 0xbf400842018606 0x81618980108407 0x42103c3050021 0xc3c008420d860e) (w 0x8661d080108423 0x4210dc6890021 0x19fc008422189d6 0x89633d80108447)) (q (w 0x42113c67d0021 0x198c27940118cf2 0x8be33184ee8457 0x22090c1210011) (w 0x47400441238246 0x47e08f8008823b 0x22092c1250011 0x6340044233898e))) (q (q (w 0x5fe0bf8008831b 0x2211cc4c50011 0x4d40044137826e 0x260998008826b) (w 0x892099c9090201 0x25643ed423b837e 0x7960cd81e4847b 0x59a11fc23914a5)) (q (w 0x10fa0b3c30b023a 0x67c112424380b6 0x92e0e688b8848f 0x93e1b78463070d) (w 0x7fe108819f03fd 0x9462c281cb121d 0x294c032890701cd 0x9443ef85bd0b76)))) (q (q (q (w 0x241c0c342558b5a 0x21c409c87de84bf 0x16b412f8a530b7a 0x17209cc2550b46) (w 0x474115405d88f6 0x82c28b81350202 0xd41b483e1076a 0x642c5854905e2)) (q (w 0x132c2138039001e 0x19409c838106f6 0x2f5c1bb85e6806b 0x90c36d824b0c2a) (w 0xd403c847b00ba 0x19409c800f0072 0x4e624080c2806b 0x11ec121805b0492))) (q (q (w 0x82e01a80650032 0x16d420c80d10379 0xe04128846d0696 0x1f7c2c2820b00f2) (w 0x294a01ac065006a 0xa3403381110296 0x1e2068c039001e 0x34606881bd8192)) (q (w 0x2edc32e842b16b1 0x1f7c2c281cb052a 0x24c32280fd01a2 0x1f6a01ac065006a) (w 0x2b9a068c75708ca 0x18344288431150a 0x33c0f08a050392 0x20403c40cf98a6))))) (q (q (q (q (w 0x1943ab837b019e 0x9443ef80d119aa 0x2052067c0350b5a 0x1eec0f181f7001e) (w 0x1d5c0e189850bb2 0x3463e98039006a 0x33c2d682510fbe 0x5cc05d80d0819f)) (q (w 0x8dc1cb40cf819e 0x9d460285d903aa 0x12c4d88cd50c16 0x161401a8757051e) (w 0x34606787df0396 0x1e20b9c4270aa9 0x72c068817303c2 0x1d5c06787df0b0a))) (q (q (w 0x67406a4035806a 0x3460ce8cf6819f 0x3560ac818d0115 0x62c0b9c2030449) (w 0x72606f8101031e 0x6140e5c4db0105 0x7560c58619030e 0x2242b9826b0569)) (q (w 0x184430b8321007a 0x89a01ec68b03ee 0x22220f0c1710402 0x5c4008420b8072) (w 0x9361268a52846f 0x8da128c1bf0445 0x62c0e542378126 0x39e04981d501ce)))) (q (q (q (w 0x72e10682070115 0xbb2103c0230679 0x2c00a80130686 0x1d6a005c4bb08f6) (w 0x1aea009cac308da 0x946345850904a2 0x1d2a123c171048d 0x814112406d80da)) (q (w 0xc3ef425582e2 0x88439f40038f96 0x18c002425f8446 0x1e3205bc0b7000b) (w 0x143c2fa4035806a 0x4da133c87b0be6 0x4e4121426f8242 0x4040c782248273))) (q (q (w 0x9ac0c7833a84ef 0xa061bb808284ff 0xa2e3ed801f0f61 0x7c18c82830251) (w 0x1e40ba805a8523 0xa42031c31900c6 0x75413b429184fa 0xa5e0c581010396)) (q (w 0xab214dc7110691 0x6428942a5832e 0xabe34582fe855b 0x19ba0b3c0f502cd) (w 0x47409b42b18c52 0xace01183390e7e 0x8b2158c0230562 0x2a64130801b112a))))))) (q (q (q (q (q (q (w 0x9ec001879c8037 0x1c1c001422d8632 0xb0a15ac3190f3a 0x11e40d384390c2a) (w 0x2fc01887ff03be 0x6dc09b80c3194a 0xb843ce8767053a 0x2b6c19181691532)) (q (w 0xad43b38213045a 0x1e7418c800304c2 0xc03183228007 0xad43b3879d04c2) (w 0x5c40cf82bc8007 0x8040b8807a8063 0xc10187de80c7 0x69e21c882080f7))) (q (q (w 0x962bf80251851 0x17e408c8411052d 0x18bc50c41df8202 0x1aa408e808a8427) (w 0xad60908008845b 0x319a15bc4a10445 0xb140e942bd8caa 0xb0600187df184e)) (q (w 0xace00182b30fbd 0x280425482c10d16 0x1662161c0030fbe 0x69a163c11d0046) (w 0x18540c5850b0372 0x9440df82250446 0x1f7c06f818f0d76 0x27408041a78006)))) (q (q (q (w 0x69c2cc42518b82 0x94411182b70442 0x9f40c780df05b2 0x25220d3c0030fbe) (w 0xb6e32a82d5015a 0x98c0228229013d 0x1162808a5b038a 0x17dc2e0809d0785)) (q (w 0x22c11a804507fa 0xce40b4818d02fe 0xb6a022c4750b5a 0x1cfc135822d023a) (w 0x16e413e804504d2 0x1e740d382c30b66 0xc3ef82c50f96 0x8e415e4045984e))) (q (q (w 0x9f4159822d01e2 0x11400187df028a 0x5160118338813f 0xc3ef809f04d2) (w 0x11d447d4045808a 0x7a45ef8abc813f 0x18bc24e809f04b6 0x1a2c0a38b7d013f)) (q (w 0xb0c2dc85b3008a 0xb143e5879d034e 0x11600187df184e 0x5fe02282c100f5) (w 0x71628b887b0bed 0xc3ef82030089 0xca41f381c483d3 0x17040bf8327064a))))) (q (q (q (q (w 0xb8433684d1020a 0x18bc0f48645008a 0x1f7c61382c50f96 0xae40b540458006) (w 0x23441082ab08f2 0xa8c414846501ca 0x30a4317868b081a 0x1f2c3ce80770b12)) (q (w 0x309c0228191058a 0xb140e980030fbe 0x11600187df184e 0xb143e5879d034e) (w 0x1ec00187df184e 0x83439f4045808a 0x1de0dd8337067a 0x1d9a03dc18f0596))) (q (q (w 0xc3ef804513de 0x1160cb83ba8007 0x782046c0a918f1 0x80c11340a981c2) (w 0x16c23d813882d7 0x4c600181308273 0x1f2c3ce80030291 0x5fe10d81de8293)) (q (w 0x16c56482490271 0x1d9c00c81311042 0xc3da87df003e 0x37c16381dc8263) (w 0x524098821b0402 0x21c43ce801b0263 0x52209cc0030f6a 0x1f7c0c781a785fe)))) (q (q (q (w 0x2e7c03841398272 0x1d9c26784b516d2 0x1ed43ce88710272 0x3ea098c1310006) (w 0xc415d80db03c6 0xc60b88283033e 0x644206866502b5 0x6423d80c11852)) (q (w 0x64c00f805b0ece 0xc3da86010fbe 0x3ee3ce81310292 0x85a09cc68b034d) (w 0x1ffc02582f7154e 0x208402d8249004a 0x1a2c09c87670192 0x1e740a480fb0046))) (q (q (w 0x9600187b510e2 0x9409880eb0fbd 0x7e40f1805e81f7 0x20a417b8295004e) (w 0x2df42dc85b3104e 0x21cc483827304ea 0x21c43ce87ff1852 0x9407d81490592)) (q (w 0x9e09880030f6a 0x3d402b873f0329 0x9c23e8113022e 0x3ec0a481bb0592) (w 0x4c40128add1042 0xc3da802501e6 0x88405740038262 0x34408c8296804b)))))) (q (q (q (q (q (w 0x8ea013c18f033a 0x33a02bc0df0422 0x21ec52981b310be 0x103428d80f10472) (w 0x24c12987d308fe 0x17e00185b70032 0x22c07b81b304a9 0x384208802f14a6)) (q (w 0x145428d836b0442 0x120409a809303b6 0x90c02d8a3f0032 0x24c124402f88f6) (w 0x17c03c805b005e 0xbe00c878d14de 0x126202fc0df048d 0xa057c1c704c2))) (q (q (w 0xd2c53140cf98a2 0x103443c851a81e7 0x24c079879108fe 0x29c05785b70032) (w 0x3ce00180fd005e 0x11ec59b8b55019d 0x1e24079807900b6 0xbc0538523015e)) (q (w 0x88a017c0fd0006 0x323400140af840a 0x6dc0538c50819f 0x7c1488789053a) (w 0xbc067878d0ea2 0x11fc0d0402f8006 0x960438024814f 0x2a043c1bf015d)))) (q (q (q (w 0x674085400b8982 0x58404687e8815f 0x81c022833710b6 0x11601182cb053e) (w 0x80c13e82c705b1 0x5aa046c21b01be 0x37c64440f381be 0x3ee101802e81ef)) (q (w 0x62c0c282190449 0xce4128825e8227 0xbc07d80230436 0x11445a8788822f) (w 0x86c00181170ea2 0x305a08bc2a1005e 0x3d405a815d050a 0x11602287a2816b))) (q (q (w 0x11207acb830005 0x45c10d80f513ee 0x11607d802f032e 0x1143c5820113ed) (w 0x45c017821b032e 0x3d65c18750808b 0x1d5407a80630ea5 0xbc10d8003008a)) (q (w 0x17fc3df4045822e 0xddc09d81e30bb2 0x217c581851d004e 0xb840e385850b6e) (w 0x1cfc10081ad0382 0x1cfc0e240f5841a 0x3d442f84110202 0x86c10681cb0332))))) (q (q (q (q (w 0x84c3fd40f58b6e 0x186409d81e30bb2 0x62c013822506ee 0x86c128885f1406) (w 0x3d40e385850b6e 0x4ec0f185d881f7 0x8941bb87bf0c32 0x217c0c58101004e)) (q (w 0x86c110873f01f6 0xbc07a81c70b6e 0x217c08040278006 0x86c01380fb8446) (w 0xc01780f50b6e 0x4ec0fe8020804f 0x9dc0ce861906ee 0x1cfc42f817f0202))) (q (q (w 0x3d42db821b0442 0x9c0b88003005e 0x86c07a80fb008a 0xc2db8045005e) (w 0x22d404687888043 0x15d42bb817e804f 0xc013802e808b 0x1cfc022890e804f)) (q (w 0x4cc11140458442 0x18c3c481d1008a 0x84013878b0402 0xbc10d80030b6e) (w 0x9e03080dc8043 0x28ca017c0dd0041 0x1e401080030b6e 0x11f44468540808b)))) (q (q (q (w 0x7442db852308be 0xc3a880450f12 0x1a5c0104045819e 0x1d4402287070f16) (w 0x1762017c02f019e 0xa62022c04b14e2 0xa443c480f5809a 0x3f4067878d003e)) (q (w 0x1e8a017c021005e 0x19ca067c755003e 0x2d404540fb868e 0x8040b887c304fe) (w 0x9a419d40b58592 0x15dc2918788822f 0x1ec08cc003107e 0x3541134131805e))) (q (q (w 0x37c10180570672 0x56437c4057831e 0x5cc1138337066a 0x263a06ac0df0406) (w 0xb5c15b822d043a 0xce430b87f1031a 0x63c10180df00ae 0x4ce0268c2680af)) (q (w 0x4c608c81310042 0x15dc107825900ad 0x18c39781ed038e 0x4640988319031e) (w 0x8601780210006 0x15aa031c40b051d 0x37c0b941198c3a 0xbc0c781010263)))))))) (q (q (q (q (q (q (q (w 0x27a010c0210316 0x185c098402f896a 0x1de0c78076813f 0xce416c811d0e7d) (w 0x4e616381368263 0xe01088750005 0x1e2a010c08f0ea9 0x4e2047c7510e0e)) (q (w 0x4e6011868b05c2 0xeca09dc1330f11 0x2ba0a4c73d0242 0x2be0fb81fd0786) (w 0x68a0acc68b03e1 0x14dc001415b8466 0x58607e813a82bb 0x5ae345805b0561))) (q (q (w 0xdda0b0c1c902c2 0xa5c041826b01a2 0x19c0c58101031e 0x3460018039001e) (w 0x5aa0b9c68b0561 0x5ae3d180d10dfe 0x6ac2d6815512b5 0x556001835f0176)) (q (w 0x9e461981e30d45 0x121c3fd824b0b12 0x3f401c800f00ce 0x191400081550006) (w 0x55618c872f01a2 0x1fec16382e10bad 0xc345800f06ee 0x1fb40918bd682ff)))) (q (q (q (w 0x185c30a829d087a 0x9e40f186a3010a 0xe4007817f0b12 0xddc01181371386) (w 0xc0d8864500b6 0x55418c872f01a2 0x192091c16102d6 0x3f464c415595b6)) (q (w 0x20a091c1230252 0x179c07341618202 0xe400780670202 0x5ae1bb80030316) (w 0x18941bb84210ce1 0x40403381d50106 0xc0c58039001e 0x61c0c28a5482ff))) (q (q (w 0xddc00785e6831b 0x2d9430a836514aa 0x16c02e824310ba 0x1e8c37f800308f6) (w 0x5861bb81608323 0x1d4c094819101a1 0x48415441918246 0x270c09b800312ee)) (q (w 0x84001805b0046 0xa7c0ec872a8327 0xc16588971386 0x48c0c98c550002) (w 0x11ec14941958322 0x48c2138193032a 0x64e06880030322 0x656153827d02fd))))) (q (q (q (q (w 0x3720ccc0eb0f19 0x1eea0ccc199189a 0x6660cc819f81d6 0x1a8c1cf873704cd) (w 0x7640eb803b0016 0x11ec01c800f115e 0x66400181110362 0x6440918193032a)) (q (w 0x40402082808017 0xc0c58039001e 0x6440c981950016 0x7cc1d3400b8246) (w 0x7dc1af83db1222 0xc007803900ce 0x1a8c0f98a548077 0x1ea42c4827903c6))) (q (q (w 0x1e240fb86450076 0x3c01c80670ea6 0x61c05440418006 0xec1bb40a98436) (w 0xe400781010106 0xee020800303ee 0x162c0f9814b074d 0x3c03389070b5a)) (q (w 0x10600181f70072 0x2ec23e891107c5 0xddc001800f06be 0x19c080818d0106) (w 0xc0fb8039001e 0xee005803b0082 0xa020c35f0005 0x14b4001412386ba)))) (q (q (q (w 0x64e29780028323 0xa0cac5510005 0x152c00141998a9e 0x68e2a480028343) (w 0xa0d3c3670005 0x16f400141ab8a8a 0x6c60ae8358835b 0xa0e0c15d06ad)) (q (w 0x164400141c586c6 0x72e0eb8002838f 0xa0e8c1d90005 0x16ec00141d38a9a) (w 0x5760ae88aa83af 0xa0ecca290005 0x2f5c00141db929e 0x78661a800283bf))) (q (q (w 0xa0f4ccc70005 0xcb400141f18d8e 0x816478800283fb 0xa103c8670005) (w 0x164001420d99ae 0x846178800280b3 0xa109c7450005 0x3e400141038206)) (q (w 0x85e58a800281f3 0xa10cc7190005 0x3c001421d8b16 0x88e5b28002801f) (w 0xa112c3db0005 0xe400142278ace 0x8a636d80028073 0xa11ac5fd0005)))))) (q (q (q (q (q (w 0x20e4001423b9222 0x52e0a58002848f 0xa006c00d0005 0x2ec0014249915e) (w 0x1d603a80028177 0xa097c12f0005 0x3a400142518d9e 0x94e1f1800281d3)) (q (w 0xa09ec13d0005 0x22dc0014255870a 0x97e4e1800284b7 0xa00bc0170005) (w 0x19c00140818102 0x5360a6800280cf 0xa063c0c70005 0x2a3c01d40038416))) (q (q (w 0x7440e9420b8016 0x9ec07a41a7834e 0x85a0aac2a702aa 0x69c202800300b6) (w 0xe0aa8039001e 0xe40e581f30491 0xa0aac00f03ee 0x9ec0bf81550e0e)) (q (w 0xe005803b0416 0x872005c65704a1 0x18a01dc9070b5a 0x556001803b036e) (w 0x554153801f0069 0x21a43ed417f8006 0x67c00181550002 0xddc12b400182aa)))) (q (q (q (w 0x90c30a82230356 0x11ec01c805d00b6 0x60bf80010076 0xc4c283910ea1) (w 0x35e5be80d68077 0xee001803b0eaa 0xec000822502d5 0x33c06887ba8077)) (q (w 0x346040816a819f 0x401d83f7019d 0x2b1201dc003051a 0xe9c12440cf8b12) (w 0x19c0f981558296 0x35c001416b801e 0x19c0a58c6882ff 0xe40bf81f3001e))) (q (q (w 0xc146803b03ee 0x14c400387ec8297 0x5c0a680078346 0x2ec1468039001e) (w 0xd40a6c9d10c8a 0x52c001803b003e 0x67c0a682a6833f 0x52e001803b0296)) (q (w 0x3c00b80070439 0xec14680bb0072 0x5e1d38074800f 0x77c00b81ad000d) (w 0x2a4100821b0226 0x5fc146803b0296 0xc00f80350006 0x9dc09e81d4800f))))) (q (q (q (q (w 0x8040c78101001e 0x70c00d401783ee 0x1d5c3a880d10037 0x52c01d8007002e) (w 0x19c0aa40078006 0x5aa01dc039001e 0x40fb8003051a 0x7841de40018072)) (q (w 0x2e20f80ff0016 0xec005847d06ed 0xe4080800f0106 0xc146818b000e) (w 0x2e43c540018002 0x2ef401581148007 0x1c0a003c20d0872 0x1d82005c02101ae))) (q (q (w 0x282010c0c901ae 0x843d7402b95ba 0xee0ed8a548043 0xa7a015c0010055) (w 0x2b7403c4075840e 0x47c09a40a18002 0x722045c0690116 0x1bbc0e040a98056)) (q (w 0x2ee00781a28173 0x1eec3d28271027d 0x2a6054800100c2 0x22407b825f03fd) (w 0x404007810a8113 0xac044818b0072 0xd1c0d1402b8152 0x2a61a787a48113)))) (q (q (q (w 0x3460c5803902c1 0xac07bc2cf0161 0x3411c8a5481ff 0x1a2c035840d02a2) (w 0x44e01580ff033a 0x405584cb00d5 0xac08980ff0632 0xd604a80348157)) (q (w 0x405580ff8252 0x20c01e812c8157 0x68201ec00f0072 0x5143f885df04ae) (w 0x170408282e1058e 0x3c3458377007a 0x2ac087802b0072 0x4a201ec00101fe))) (q (q (w 0x722055c03d0392 0x405581bd007a 0x84c00680e6807b 0x3c04980d1081a) (w 0x1e2055c0390202 0x346146800102b2 0xb1c0a280ad05a9 0x1a2c2068055001a)) (q (w 0x48409a400d8162 0x8443f684290472 0x2b600080390346 0x49408e822b02c5) (w 0x30c09b8069014a 0x34056887b035a 0x72c01186450c52 0x296007897703a2))))))) (q (q (q (q (q (q (w 0xf2056c0950f19 0x225c39d40c392ee 0x259a073c0b705a2 0x9bc254887b0112) (w 0xe4044c73b0fb6 0x3fe0008095001e 0x72c0e880e70032 0x406880a50186)) (q (w 0xac055803d0056 0x38407885148057 0x2b740008020807b 0x4c40ed88ce814b) (w 0x8c00080390d16 0x89a061c2f70506 0x18a4322819d001a 0x27ec0d68a54801b))) (q (q (w 0x62417b8283001a 0x29401580c30192 0x1a2c5538ca4801b 0x1fe43b087970386) (w 0x30e17b80230f5e 0x11c33582410d59 0x214085836d0b82 0x3c54181e30072)) (q (w 0x78c35b80db020e 0x19142c4804b04f2 0x7dc3a987890f52 0xbdc14180b70c52) (w 0x32400080c30026 0x1ab2009c0010186 0x329402280991506 0x3400940458c52)))) (q (q (q (w 0x2dc0bc80a50056 0xac00b800d8002 0x5e0c187508027 0x2ac0008013004d) (w 0x36c076400d801a 0x1704041836d02ae 0xe440e845d03ce 0xac16481f70002)) (q (w 0x340078add0376 0x4e006802b055e 0x7dc13b827f0231 0x6ec00982010592) (w 0x1e92006c02b001a 0x401a8001012a 0x9c0554013801a 0x360098001001a))) (q (q (w 0xac0068a8f0141 0x22c1c781e48027 0x14d400a887b0bba 0x72c0fd8533040a) (w 0x2bc0ed818101fe 0x9ec0fb8039081a 0x674547800100f2 0x6dc022401581d2)) (q (w 0xd1c170824103a6 0xdb42e080cf020a 0x9e40f180850216 0x9ec0fb8039001e) (w 0x5f42c486450c52 0x11c400980ad002a 0x2dc5478079054e 0x1c1c006802b0002))))) (q (q (q (q (w 0x2ea007c02b001a 0x28cc2d6899f068e 0x1e401c82bf0966 0xac0068a8f0002) (w 0xac383800f0156 0xbdc0984001801a 0x18840c88746801b 0x914357400f8c32)) (q (w 0x1cc61f8a3b09b2 0x1ec40f6809d01ca 0x43d187530f12 0x1d544c287508027) (w 0xc64005801301ae 0x864114400b9082 0x187c20f84050027 0x28042dc829a802b))) (q (q (w 0x4315864509ae 0xa1c00983be804f 0x9c0b8818d03b2 0x73452a81910b2a) (w 0x5421e84a90466 0x2104020837b0f62 0x77405f85d08027 0x85c30a80158002)) (q (w 0xe62013c2f7087a 0x19743a880c50196 0xae267898b0cc2 0x9e01584a9004d) (w 0x52009c0410026 0xbbc01d401581be 0xd60c982f70312 0x4c01a8041004d)))) (q (q (q (w 0x316c02b40138016 0x7b410782590452 0x42bf83190e5e 0x9c309800e804f) (w 0x10f42548233039a 0xa740db81d1080a 0xa34020827d0276 0x4ba007ca8f04be)) (q (w 0x3c00940278842 0x4e30c81da801f 0xb6201ac00f0041 0x195c09283b10772) (w 0x1cc201cc27d0782 0x309c0e8832f04de 0xee13e8231053a 0xca417780c70fa1))) (q (q (w 0x1ce11881cb1842 0x74419782b50e61 0xa7461384c907ca 0x8c401c827d0076) (w 0xd4118803900e6 0x263c104400f801e 0x1d4c0dc8788806b 0xaa01cc0010f46)) (q (w 0x3c01c802b8966 0x1cb40e281948077 0x25b417789fb0242 0xbdc14180c714aa) (w 0xd411640738312 0x195461789fb0f2a 0xd617b828305de 0x4c3ca81a91921)))))) (q (q (q (q (q (w 0xd41d381ad0812 0x624015815d00e6 0x81a015c00f0076 0x13201dc0010372) (w 0xa7401d88970372 0x9f400083190e5e 0x96456e80568077 0x15fc14e81b7041e)) (q (w 0x1d440f6800104fa 0x2a3c000803b0eaa 0x13619581308077 0x15c0c7820301be) (w 0x3c01d802a80e7 0x1fac5bf8252801f 0x10423e81e90476 0xee0e387970057))) (q (q (w 0x19c11d824b14a9 0x1ebc020847d04b6 0xc640e3872f130a 0x59c39f403b8076) (w 0xbdc0c4822f0666 0x19e16480770376 0xea015c1c70055 0x27c039403b80ce)) (q (w 0x265403bc077031e 0xb462a809d0b82 0x45a016c0010966 0x80416480b5031e) (w 0x6ec0168add0002 0x68a016c00f0076 0x188414481a10fda 0x6fc2ef826b024e)))) (q (q (q (w 0x1dc02b80df00e6 0x3c4f7802c8077 0x3240d28796801f 0x1ec2016c00f0f12) (w 0x1ce00080370e52 0xd4006801314a9 0x1ebc01c81890506 0x8c0ae80810d16)) (q (w 0x70c0314039801e 0x3400987d080c7 0x71c0c48283006a 0x1a2c04080630046) (w 0x3c01680390192 0xb609183e8801b 0x195c32a801314f9 0x23432280550262))) (q (q (w 0x18ac011827d0162 0xd600081c70d16 0x13a409a821900d1 0x1cfc135851702be) (w 0x84c2f885f910f6 0x71c397809d0b82 0x8c18c840d0d16 0x3402980350002)) (q (w 0x21ec32f400d801e 0x103434581c7054a 0xd6322847f00d6 0x10340e380250f91) (w 0xf410d847f00d6 0x11fc01180350436 0x212a006c00f001a 0x10f2007c3f90172))))) (q (q (q (q (w 0x2f41f94025804e 0x102c4398002806b 0x35c3ad40038e06 0x156c27b81648073) (w 0x402580cf0716 0x9e44ca84a901f6 0xba43c485070c8a 0x400687a90ea6)) (q (w 0x14e2f78750807b 0x21cc3b1860d0211 0xe400080530bde 0xc033803d001a) (w 0x2072010c0210073 0x1fe401082c903f2 0x4001800d0072 0x13406a400395ba))) (q (q (w 0x80406f80570506 0xc005818f02e2 0xfec2f1803a8017 0xc0c7807700ae) (w 0x12a40b940038016 0x852005c003132a 0x7b434d82630092 0xc07b40218002)) (q (w 0x5c410080148073 0x3ca00ac00b0072 0x1cfc09882210c2e 0x65c10d80df028a) (w 0xc00a800b0406 0x2654256802e8007 0x141c04e85c3028e 0x54c000800d0f22)))) (q (q (q (w 0x343df8003001a 0xc44b80748017 0xbe0998002802b 0xbc00ac2cb0029) (w 0xd544bb40398006 0x12b425a85590e6a 0x2744ca85c50b86 0x7b400585810c8a)) (q (w 0xe400183190e5e 0x343c8400b8002 0xdbc09c89fe8073 0xe4086805b0f32) (w 0x2e2c3cc403b8002 0x31543a8803b0f2e 0x5400080390016 0x1fb421e40158006))) (q (q (w 0x9bc12f8027053a 0x1d6a01cc27d00b6 0x138201dc0010372 0x8451d8c151392) (w 0x12bc04b85590076 0xc34589950462 0x170c006857f0c8a 0x1cbc01c8001013a)) (q (w 0x2c00183190046 0x5dc001400d802a 0x1aba005c00b001a 0x113c02381ef029e) (w 0x360728b9113fe 0xbc00ac08d0005 0xadc16c40218016 0x63c13e820301be))))))))) (q (q (q (q (q (q (w 0x2742e0800b0006 0x2c00a80010042 0x1ec001401598aa 0xc54780150016) (w 0x1ea400f87d28007 0x35c3d2400b8006 0xc15380eb0006 0x2e7c019828a802b)) (q (w 0x2c2be8427132a 0x404081b50c62 0xc15380150006 0x2dc68480a88017) (w 0x2e001800b00f2 0x3ac00ac00301b9 0x93c1a380248043 0x12c4ca84a90fb6))) (q (q (w 0x2c3e9857d0f1a 0x415380210102 0x66c0a440238006 0x85c01c81cb03a2) (w 0x9602d8291053a 0x840058003054e 0x40c16e40238046 0x222009c1db0026)) (q (w 0x195416e821f0302 0x4840098a530322 0xc0e3827b0256 0x2a3412f81fd03a2) (w 0x840dc835304f6 0x2dc03c8017054e 0xc000800b0046 0xc243f880448027)))) (q (q (q (w 0x9ec090826f0302 0x9ec54681fd036e 0x265425481b906a6 0x5f413c81eb08e2) (w 0x1914005857f0026 0x2dc0108079054e 0x40018023002e 0x15f4315800c8017)) (q (w 0xc2006c00106de 0xc2be800b05a6 0x176c00840138002 0x1d2c07c84d10332) (w 0x104c30d8421048e 0x4c21e843f0c3e 0x16c3c680cf068e 0x343dd817106de))) (q (q (w 0x2040da87d30fb6 0x2c3ab80150126 0x792006c0030002 0x8e4016401181c2) (w 0x9b4051801114a6 0x9542f881b3037e 0xc20681c70126 0x145c0df81808023)) (q (w 0x9340c380e1046e 0x4443d81ad03ae 0xc0058093081a 0x6cc0c282368023) (w 0xc078823e8027 0x60400983ed002f 0x440be823d010e 0x1d5c3c681b90f76))))) (q (q (q (q (w 0x54049800d00f2 0x3600080030016 0x1a9402880e30515 0x53c25a85e1003a) (w 0xf2c5cf8a39114a 0xc8c12e826507de 0x21940a08b7d12a6 0x2c00f847502ea)) (q (w 0x4001800d0c56 0x1d4c00d87508023 0x46006800b0022 0x181432485b900d9) (w 0xdbc0b6865d0cc2 0x2e7c3d4857d0f62 0x18ac00582e90102 0x4e0008011084e))) (q (q (w 0x262c1478caf0e4d 0xdbc5cf816d11f2 0x222c3ad857d0ec6 0x34009801f0102) (w 0x400884270c56 0x1e406480a88023 0x3d2008c0030022 0x34148817512a6)) (q (w 0x56c21e40138022 0xdc02c823b048e 0x40088041038e 0x3bc06c80348037) (w 0x10c08d860b0c12 0x1b14365880706de 0x1a641c1838b0d7a 0x12d427d80710b52)))) (q (q (q (w 0x340b78011051a 0x201c1f7401d8002 0x7200fc0010c06 0x7c32e84a901f6) (w 0x2dc401f8a9902de 0x15f45cf875112a6 0x6c515875b16fa 0x34213862b0016)) (q (w 0x42009c0010026 0x460068013004a 0x50c04d88070ef1 0x19744a98a990c06) (w 0x18ac5cf816d0ea2 0x1d6c3b1836f0afa 0x4c00684270102 0x222a008c0010022))) (q (q (w 0x4600980110102 0x254c54c816f003d 0x3c2be8be70ea2 0x267c51080290da6) (w 0x1e400584b315e2 0x343158011000a 0xbd2007c0030002 0x5ec442806f013a)) (q (w 0x16fc366800f0016 0x2e7c1d787250dca 0x50c03c83f91602 0x143a889531532) (w 0xc0008011001a 0xc008807913ea 0x1e32005c0fd000b 0x73c474400d8006)))))) (q (q (q (q (q (w 0x3e00583871202 0x1a9400785a70361 0xdbc3cc400f8dde 0x1e440fa8071001e) (w 0x109c5cf87890a0e 0x3e00280010056 0x3e007845d0f31 0x329a008c2610199)) (q (w 0x1ec434c836f03d6 0x2e7c0b780110f52 0x2a640fa8b7116fa 0x15fc01580dd12a6) (w 0x1400180010c56 0x1a5c047400f801e 0x46005800f001a 0x1f1a009c00300ca))) (q (q (w 0x6dc02781af06de 0x9141078a950ac6 0x1434c809103d6 0xfc352800b0002) (w 0x2dc40fa8a9900e2 0x254c0b78b7d173e 0x42bf862b04c2 0x3e00780110026)) (q (w 0x17402d8421000d 0xa84002800f08f6 0x3c04082a1059a 0x134415640078006) (w 0x104c1c1874b07fa 0x11ec21f8439068e 0x41b78461001e 0x6cc02f4011800a)))) (q (q (q (w 0x13044ca8a530126 0x1eec3ed80110952 0x15fc04087d3000e 0xc0078111001a) (w 0x42003c001000a 0x1e443cc800f00b6 0x400780810a0e 0x144c0b489528023)) (q (w 0xdbc268838307fa 0x1ea43d8874b08c2 0x204008857f000e 0x10e4209843f068e) (w 0x4002800f08f6 0x42bf80c08027 0x3c00880070026 0x172003c00f00b6))) (q (q (w 0x14003800f004e 0x1c0018078800f 0x3a008c0c9001f 0xc3d280031a12) (w 0x29c25480728027 0x24c206847f038e 0x1ec200dc005001e 0x111400d87a908aa)) (q (w 0xfe45cf8b010286 0x98419181691532 0x404a80610f12 0x4c0088007001e) (w 0x4e2bf80008023 0x3a00dc00b01a5 0x11a4007401d8966 0x864cf800e803f))))) (q (q (q (q (w 0x7f2011c5070001 0x288400740258006 0xae425800e804f 0x12016ca33001d) (w 0x1904007402f88fe 0x274000400f8016 0x6600c80048003 0x1262001c003062d)) (q (w 0x29c002400b8016 0x1e00380948063 0x24a002c7070009 0x28c16c85f70006) (w 0x195403f807d0822 0x5c11c85c100d2 0x9bc000800910f6 0x14012872f0242))) (q (q (w 0x64008827d046a 0x6a000c00d002a 0x1f0435e81f10166 0x16cc013802900e2) (w 0xb45be80210b72 0x44146801f003a 0x2405180688007 0x4ac09082391236)) (q (w 0x1c5c206802f0062 0x8d42ba80130046 0x64008825f04fa 0x12a400787988013) (w 0xac059826f0d7a 0x9f411a828d0e2e 0x3600c801104be 0x2400682610015)))) (w 0x400380030126 0x4413e829d036e 0x11000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h94 h107 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4109,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z966 u84 84),Z2026,(R u57 Z2922 57)⟩,⟨(R u71 Z322 71),(R u121 Z1271 121),(R (R Z2270 u107 107) u124 124),Z3262⟩,⟨Z557,Z1585,(R (R Z2460 u64 64) u176 176),Z3668⟩,⟨Z788,Z1834,Z2657,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1067 93),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨(R u71 Z362 71),Z1341,(R u101 Z2317 101),Z3351⟩,⟨(R u93 Z631 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3821⟩,⟨(R u1 Z814 1),Z1868,(R u101 Z2729 101),(R Z3998 u84 84)⟩⟩,⟨⟨Z155,(R u7 Z1146 7),Z2181,(R u121 Z3040 121)⟩,⟨(R u65 Z431 65),Z1392,Z2366,Z3420⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3920⟩,⟨(R u22 Z871 22),(R u101 Z1901 101),Z2806,Z4039⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u22 Z1193 22),(R u60 Z2231 60),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z499,Z1553,Z2404,Z3609⟩,⟨(R u71 Z748 71),Z1753,(R Z2618 u179 179),Z3951⟩,⟨(R (R Z916 u84 84) u86 86),(R u101 Z1938 101),(R u120 Z2890 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨(R u71 Z332 71),(R u121 (R u93 Z1279 93) 121),Z2276,Z3300⟩,⟨(R (R Z572 u28 28) u140 140),(R u93 Z1590 93),Z2465,Z3696⟩,⟨Z796,(R Z1843 u164 164),(R u60 Z2667 60),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4141 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1095 22),Z2130,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z366 71),Z1358,Z2329,Z3373⟩,⟨(R u93 Z641 93),Z1639,(R Z2511 u33 33),Z3854⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),(R u101 Z2746 101),Z4022⟩⟩,⟨⟨Z160,(R u71 Z1161 71),(R Z2191 u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z450,Z1426,(R Z2376 u126 126),Z3430⟩,⟨(R u7 Z720 7),Z1724,(R Z2588 u122 122),Z3928⟩,⟨Z878,(R u37 Z1907 37),(R Z2830 u56 56),Z4043⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u120 Z1217 120),(R u60 Z2235 60),(R (R Z3232 u64 64) u191 191)⟩,⟨Z512,Z1562,Z2412,Z3613⟩,⟨Z758,Z1760,Z2641,Z3955⟩,⟨Z922,Z1957,(R u120 Z2899 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z993 u148 148),(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨(R u7 Z338 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),Z3318⟩,⟨(R Z594 u74 74),(R u93 Z1595 93),Z2482,Z3749⟩,⟨Z800,Z1848,(R u120 Z2685 120),(R Z3987 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R Z2141 u58 58) u170 170),(R u57 Z3010 57)⟩,⟨Z386,(R (R Z1365 u28 28) u155 155),Z2340,Z3385⟩,⟨Z682,Z1652,(R u121 Z2525 121),(R Z3898 u14 14)⟩,⟨(R u65 Z853 65),(R u101 Z1889 101),(R u22 Z2760 22),(R Z4026 u107 107)⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1169 71),Z2223,(R u121 Z3143 121)⟩,⟨Z460,(R (R Z1445 u84 84) u124 124),Z2382,Z3472⟩,⟨(R Z728 u143 143),Z1729,(R Z2593 u122 122),(R Z3940 u84 84)⟩,⟨(R u22 Z882 22),(R u37 Z1913 37),(R u120 Z2839 120),Z4066⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1239 57),(R u60 Z2239 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z519 u3 3),(R Z1574 u29 29),(R Z2430 u107 107),Z3641⟩,⟨Z775,(R (R Z1787 u3 3) u33 33),Z2645,(R Z3963 u14 14)⟩,⟨(R Z938 u3 3),(R u37 (R u7 Z1973 7) 37),(R u120 Z2906 120),Z4094⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,Z1023,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨(R u7 Z342 7),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u101 Z2310 101),Z3323⟩,⟨Z599,Z1606,Z2486,Z3757⟩,⟨Z804,Z1858,(R u37 Z2710 37),(R (R Z3991 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R (R Z2166 u74 74) u122 122),(R u57 Z3014 57)⟩,⟨(R u1 Z396 1),Z1388,(R Z2351 u14 14),Z3412⟩,⟨(R Z702 u94 94),(R Z1656 u94 94),Z2560,Z3910⟩,⟨(R u22 Z865 22),(R u101 Z1895 101),(R u62 (R u22 Z2773 22) 62),Z4033⟩⟩,⟨⟨(R Z188 u84 84),Z1182,Z2227,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z466 u14 14),(R (R u93 Z1496 93) u94 94),Z2389,Z3506⟩,⟨(R u71 Z740 71),(R Z1737 u33 33),Z2610,Z3947⟩,⟨Z910,(R u101 Z1934 101),Z2858,Z4070⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z1251 57),Z2260,Z3258⟩,⟨(R Z541 u107 107),(R u93 Z1581 93),Z2439,Z3661⟩,⟨(R Z779 u14 14),(R Z1817 u107 107),Z2650,(R Z3969 u14 14)⟩,⟨Z954,(R u101 (R u71 Z1999 71) 101),(R u120 Z2910 120),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4113,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z971,Z2029,(R u57 Z2923 57)⟩,⟨(R u71 Z327 71),(R u121 (R u93 Z1274 93) 121),(R (R Z2272 u107 107) u124 124),Z3263⟩,⟨(R (R Z569 u28 28) u140 140),Z1586,(R (R Z2461 u64 64) u176 176),Z3670⟩,⟨Z790,(R Z1839 u164 164),(R u60 Z2661 60),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4135,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1072 u69 69) u86 86),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R u71 Z363 71),Z1352,(R u101 Z2320 101),Z3352⟩,⟨Z632,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3823⟩,⟨(R u1 Z825 1),Z1869,(R u101 Z2734 101),Z4017⟩⟩,⟨⟨Z157,(R u7 Z1148 7),Z2183,Z3105⟩,⟨(R Z436 u74 74),Z1393,Z2368,Z3424⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3922⟩,⟨(R u22 Z875 22),(R u101 (R Z1904 u69 69) 101),Z2817,Z4040⟩⟩,⟨⟨Z284,(R u22 Z1194 22),Z2232,Z3211⟩,⟨Z500,Z1558,Z2406,Z3610⟩,⟨(R u71 Z749 71),Z1754,(R Z2619 u179 179),(R Z3952 u107 107)⟩,⟨Z917,(R u101 Z1939 101),(R u120 Z2892 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4117 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 (R u93 Z1280 93) 121),(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨Z582,(R u93 Z1591 93),Z2468,Z3743⟩,⟨Z797,(R Z1844 u164 164),(R u120 Z2674 120),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),Z2135,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z367 71),(R (R Z1362 u28 28) u155 155),Z2330,Z3380⟩,⟨(R u93 Z644 93),Z1649,(R u121 Z2516 121),Z3866⟩,⟨(R u65 Z847 65),(R u37 Z1880 37),Z2748,Z4023⟩⟩,⟨⟨Z161,(R u71 Z1163 71),(R Z2193 u171 171),(R u57 Z3116 57)⟩,⟨Z454,Z1432,(R Z2378 u126 126),Z3446⟩,⟨(R u7 Z722 7),Z1726,(R Z2589 u122 122),Z3930⟩,⟨Z879,(R u37 Z1908 37),(R u120 Z2833 120),Z4044⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u120 Z1228 120),Z2236,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z514 u3 3),Z1563,Z2418,Z3632⟩,⟨Z764,Z1761,Z2642,Z3959⟩,⟨Z924,Z1958,(R u120 Z2900 120),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z994 u28 28) u148 148),Z2064,(R u121 Z2936 121)⟩,⟨(R u7 Z339 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3319⟩,⟨(R Z595 u74 74),Z1597,Z2483,Z3752⟩,⟨Z801,Z1852,(R (R Z2697 u84 84) u124 124),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),(R (R Z2143 u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z387,(R (R Z1366 u28 28) u155 155),(R u62 Z2341 62),Z3386⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1653 u94 94),(R u121 Z2529 121),(R Z3900 u84 84)⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),(R u62 (R u22 Z2762 22) 62),Z4027⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2224,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R Z461 u14 14),(R (R Z1446 u84 84) u124 124),Z2383,Z3500⟩,⟨(R u71 Z733 71),Z1732,Z2594,Z3942⟩,⟨(R u22 Z883 22),(R u37 Z1915 37),(R u120 Z2841 120),Z4067⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1244 57),(R u60 Z2240 60),Z3247⟩,⟨Z522,(R Z1577 u29 29),(R Z2434 u107 107),Z3644⟩,⟨Z776,(R (R Z1788 u3 3) u33 33),Z2646,(R Z3965 u14 14)⟩,⟨(R Z940 u3 3),(R u37 (R u7 Z1974 7) 37),(R u120 Z2907 120),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1049 u5 5) u29 29),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R u7 Z343 7),(R (R Z1338 u74 74) u122 122),(R u101 Z2311 101),Z3324⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1614,Z2487,Z3767⟩,⟨Z808,Z1861,(R u37 Z2712 37),(R Z3992 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1139 7),(R (R Z2167 u74 74) u122 122),(R u57 Z3015 57)⟩,⟨(R u1 Z401 1),Z1389,Z2356,Z3413⟩,⟨(R (R Z703 u74 74) u94 94),Z1657,(R (R Z2562 u58 58) u178 178),Z3914⟩,⟨Z866,(R u101 Z1896 101),(R u120 Z2780 120),Z4035⟩⟩,⟨⟨(R Z190 u84 84),(R u22 Z1183 22),Z2228,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z493,(R (R u93 Z1497 93) u94 94),Z2392,Z3524⟩,⟨(R u71 Z742 71),Z1749,Z2613,Z3948⟩,⟨(R (R Z911 u84 84) u86 86),(R u101 Z1935 101),(R u120 Z2886 120),(R Z4071 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1265 121),Z2262,Z3259⟩,⟨(R Z545 u107 107),(R u93 Z1582 93),Z2450,Z3663⟩,⟨(R Z780 u14 14),Z1818,Z2651,(R Z3970 u14 14)⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),(R u120 Z2911 120),(R Z4106 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z973,(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨(R u71 Z328 71),(R u121 Z1276 121),(R (R Z2273 u107 107) u124 124),(R u120 Z3298 120)⟩,⟨(R (R Z570 u28 28) u140 140),Z1588,Z2463,Z3689⟩,⟨Z791,(R Z1840 u164 164),(R u60 Z2662 60),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4139,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z1080 22),(R Z2112 u107 107),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z364 71),Z1353,(R u101 Z2322 101),Z3353⟩,⟨(R u93 Z635 93),Z1637,(R u57 Z2499 57),Z3824⟩,⟨(R Z833 u145 145),Z1870,(R u101 Z2736 101),Z4019⟩⟩,⟨⟨Z158,(R u7 Z1149 7),Z2185,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z443,Z1421,Z2370,Z3425⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),Z2583,(R Z3924 u107 107)⟩,⟨(R u22 Z876 22),Z1905,Z2824,Z4041⟩⟩,⟨⟨Z288,(R u22 Z1196 22),(R u60 Z2233 60),Z3226⟩,⟨Z503,Z1559,Z2408,Z3611⟩,⟨(R u71 Z751 71),Z1755,Z2629,Z3953⟩,⟨Z919,(R u101 Z1940 101),(R u120 Z2895 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z991 u28 28) u148 148),(R u120 Z2054 120),(R u57 Z2928 57)⟩,⟨Z334,Z1288,(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z591,(R u93 Z1592 93),Z2472,Z3745⟩,⟨Z798,Z1845,Z2676,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R (R Z2138 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z368 71),(R (R Z1363 u28 28) u155 155),(R u62 Z2332 62),Z3382⟩,⟨(R Z647 u69 69),Z1650,(R u121 Z2519 121),Z3868⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),Z2753,Z4024⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1165 71),(R Z2194 u171 171),(R u57 Z3117 57)⟩,⟨Z455,(R (R Z1442 u84 84) u124 124),(R Z2380 u126 126),Z3469⟩,⟨(R u7 Z723 7),Z1727,(R Z2591 u122 122),Z3938⟩,⟨Z880,(R u37 Z1910 37),(R u120 Z2834 120),Z4045⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1229 u84 84) u86 86),(R u60 Z2237 60),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z515 u3 3),Z1571,Z2424,Z3633⟩,⟨Z765,Z1765,Z2643,(R (R Z3960 u14 14) u84 84)⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),(R u120 Z2903 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨(R u7 Z340 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3321⟩,⟨(R Z596 u74 74),Z1598,Z2484,Z3754⟩,⟨Z802,Z1853,Z2700,(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2145,(R u57 Z3012 57)⟩,⟨(R u1 Z389 1),Z1369,(R u62 Z2343 62),Z3388⟩,⟨(R Z700 u74 74),(R Z1654 u94 94),(R u121 Z2532 121),Z3904⟩,⟨Z859,(R u101 Z1891 101),(R u62 Z2770 62),Z4028⟩⟩,⟨⟨Z182,(R u71 Z1172 71),Z2225,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z462 u14 14),(R (R u93 Z1494 93) u94 94),Z2385,Z3501⟩,⟨(R u71 Z736 71),(R Z1734 u33 33),Z2600,Z3943⟩,⟨Z884,(R u101 Z1932 101),Z2843,Z4068⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1245 57),(R u60 Z2242 60),Z3256⟩,⟨Z525,(R Z1579 u29 29),Z2435,Z3645⟩,⟨Z777,(R (R Z1791 u3 3) u33 33),Z2647,(R Z3967 u14 14)⟩,⟨(R Z942 u3 3),(R u101 (R u71 Z1988 71) 101),(R u120 Z2908 120),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4132 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1060 93),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R u7 Z344 7),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u101 Z2313 101),Z3327⟩,⟨(R u93 Z628 93),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2488,Z3773⟩,⟨Z809,Z1865,(R u37 Z2714 37),(R Z3993 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1143 7),(R (R Z2168 u74 74) u122 122),(R u121 Z3036 121)⟩,⟨(R Z410 u137 137),Z1390,Z2359,Z3415⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1658 u94 94),(R (R Z2563 u58 58) u178 178),Z3916⟩,⟨Z868,(R u101 Z1898 101),(R u120 Z2791 120),Z4037⟩⟩,⟨⟨(R Z191 u84 84),(R u22 Z1184 22),(R u60 Z2229 60),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z496,(R (R u93 Z1498 93) u94 94),Z2394,Z3525⟩,⟨(R u71 Z745 71),Z1750,(R Z2615 u179 179),Z3949⟩,⟨(R (R Z912 u84 84) u86 86),(R u101 Z1936 101),(R u120 Z2887 120),Z4072⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u93 Z1268 93) 121),Z2264,Z3260⟩,⟨Z546,(R u93 Z1583 93),(R (R Z2456 u64 64) u176 176),Z3665⟩,⟨(R Z782 u14 14),Z1819,(R u60 Z2655 60),(R Z3971 u14 14)⟩,⟨Z961,Z2011,(R u57 Z2919 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,Z974,(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨(R u71 Z330 71),(R u121 Z1277 121),(R (R Z2274 u107 107) u124 124),(R u120 Z3299 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1589,Z2464,Z3690⟩,⟨Z794,(R Z1842 u164 164),Z2663,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4140 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1089 22),Z2117,Z2999⟩,⟨(R u71 Z365 71),Z1355,Z2325,Z3359⟩,⟨(R u93 Z637 93),Z1638,(R u57 Z2503 57),Z3825⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),(R u101 Z2742 101),Z4021⟩⟩,⟨⟨Z159,(R u71 Z1158 71),Z2188,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z444,Z1423,Z2373,Z3427⟩,⟨(R u7 Z716 7),Z1712,Z2586,Z3926⟩,⟨(R u22 Z877 22),(R u37 Z1906 37),(R Z2829 u56 56),(R Z4042 u107 107)⟩⟩,⟨⟨Z291,Z1199,Z2234,Z3231⟩,⟨Z509,Z1560,Z2411,Z3612⟩,⟨Z754,Z1758,Z2638,Z3954⟩,⟨Z921,(R u101 Z1941 101),(R u120 Z2896 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u148 148),(R u120 Z2056 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z336 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3317⟩,⟨(R Z593 u74 74),(R u93 Z1594 93),Z2475,Z3746⟩,⟨Z799,Z1846,(R u120 Z2679 120),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u22 Z1099 22) u150 150),(R (R Z2140 u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z370 71),(R (R Z1364 u28 28) u155 155),(R u62 Z2335 62),Z3384⟩,⟨Z680,Z1651,(R u121 Z2523 121),Z3896⟩,⟨(R u65 Z851 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u62 Z2758 62),Z4025⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1167 71),(R Z2195 u171 171),(R u121 Z3142 121)⟩,⟨Z456,(R (R Z1444 u84 84) u124 124),(R Z2381 u126 126),Z3471⟩,⟨(R u7 Z725 7),Z1728,(R Z2592 u122 122),(R Z3939 u14 14)⟩,⟨(R u22 Z881 22),(R u37 Z1911 37),(R u120 Z2837 120),Z4049⟩⟩,⟨⟨(R u7 Z305 7),Z1235,Z2238,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z518 u3 3),Z1572,(R Z2429 u107 107),Z3635⟩,⟨Z768,Z1773,Z2644,(R Z3962 u14 14)⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),(R u120 Z2904 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨(R u7 Z341 7),(R (R Z1336 u94 94) u122 122),(R u101 Z2304 101),Z3322⟩,⟨(R Z598 u74 74),Z1604,Z2485,Z3756⟩,⟨Z803,Z1856,(R u37 Z2703 37),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R Z2164 u122 122),(R u57 Z3013 57)⟩,⟨(R u1 Z395 1),Z1373,(R u62 Z2346 62),Z3390⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1655 u94 94),Z2541,Z3906⟩,⟨Z864,(R u101 Z1892 101),(R u62 (R u22 Z2771 22) 62),Z4029⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R u60 Z2226 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z465 u14 14),(R (R u93 Z1495 93) u94 94),Z2388,Z3505⟩,⟨(R u71 Z739 71),(R Z1735 u33 33),Z2606,Z3945⟩,⟨Z899,(R u101 Z1933 101),Z2850,Z4069⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1250 57),(R u60 Z2243 60),Z3257⟩,⟨Z531,(R u93 Z1580 93),Z2437,Z3651⟩,⟨Z778,(R Z1813 u107 107),(R u60 Z2649 60),(R Z3968 u14 14)⟩,⟨(R Z943 u3 3),(R u101 (R u71 Z1997 71) 101),(R u120 Z2909 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1064 93),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨(R Z360 u136 136),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2316 101),Z3328⟩,⟨Z629,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3820⟩,⟨Z811,Z1867,(R u37 Z2716 37),(R Z3994 u84 84)⟩⟩,⟨⟨Z141,(R u7 Z1145 7),(R (R Z2169 u74 74) u122 122),(R u121 Z3038 121)⟩,⟨(R u65 Z424 65),Z1391,Z2362,Z3417⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3919⟩,⟨(R u22 Z869 22),(R u101 Z1899 101),(R (R Z2804 u86 86) u126 126),Z4038⟩⟩,⟨⟨Z247,Z1187,Z2230,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z497,(R u93 Z1499 93),Z2401,Z3608⟩,⟨(R u71 Z746 71),Z1752,(R Z2616 u179 179),Z3950⟩,⟨(R (R Z913 u84 84) u86 86),(R u101 Z1937 101),(R u120 Z2889 120),Z4073⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1270 121),Z2267,Z3261⟩,⟨Z547,Z1584,(R (R Z2458 u64 64) u176 176),Z3666⟩,⟨Z787,Z1822,(R u60 Z2656 60),(R (R Z3972 u14 14) u107 107)⟩,⟨(R Z964 u84 84),Z2022,(R u57 Z2920 57),Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
