import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478555 : Store4 := (node (node (node (node (node (lf 1204357) (lf 120960776315090) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1062977070777794724) (lf 123708011454617) (lf 123708011454617)) (node (lf 864788446912512144) (lf 2056419) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 17114325167) (lf 126455112319016) (lf 17114325167) (lf 17114325167))) (node (node (lf 11678236816) (lf 123709622493385) (lf 11678236816) (lf 11678236816)) (node (lf 125906229436549) (lf 7047258185) (lf 125906229436549) (lf 125906229436549)) (node (lf 101167217918116) (lf 2056427) (lf 101167217918116) (lf 101167217918116)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893))) (node (node (lf 972878685320454294) (lf 123709890928845) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 101716705222823) (lf 15906726059) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115288719513) (lf 17249067201) (lf 106115288719513) (lf 106115288719513)) (lf 119310502125765)) (node (node (lf 14966841503) (lf 9445746397716005126304) (lf 14966841503) (lf 14966841503)) (node (lf 11879702699) (lf 16040960177) (lf 11879702699) (lf 11879702699)) (node (lf 532541) (lf 1572928) (lf 532541) (lf 532541)) (lf 1712209))) (node (node (node (lf 11074084997) (lf 6308954194) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 9076870068535266394310) (lf 11476983971) (lf 11476983971)) (node (lf 12148170915) (lf 1728691) (lf 12148170915) (lf 12148170915)) (node (lf 35738289143856) (lf 116560312827956) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 10403111059) (lf 123159866671304) (lf 10403111059) (lf 10403111059)) (node (lf 127005875314855) (lf 128108608659657) (lf 127005875314855) (lf 127005875314855)) (node (lf 450610) (lf 8188035132) (lf 450610) (lf 450610)) (lf 125907840344261)) (node (node (lf 1269907) (lf 1826911) (lf 1269907) (lf 1269907)) (node (lf 8560081976655523119240) (lf 893035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101716973658265) (lf 3227973) (lf 101716973658265) (lf 101716973658265)) (lf 181426532859980)) (node (node (lf 12953329823) (lf 15504023779) (lf 12953329823) (lf 12953329823)) (node (lf 12819226795) (lf 1071986469257216176) (lf 12819226795) (lf 12819226795)) (node (lf 12953575607) (lf 1867876) (lf 12953575607) (lf 12953575607)) (lf 14027399313))) (node (node (node (lf 110512261111941) (lf 6510288981) (lf 110512261111941) (lf 110512261111941)) (node (lf 6778331173) (lf 9076870068535266164902) (lf 6778331173) (lf 6778331173)) (node (lf 12282388627) (lf 16577781943) (lf 12282388627) (lf 12282388627)) (node (lf 141300197744817) (lf 109963377180726) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 86871620378770) (lf 1810525) (lf 86871620378770) (lf 86871620378770)) (node (lf 1384489) (lf 15638241481) (lf 1384489) (lf 1384489)) (node (lf 9076653869361651925142) (lf 69827176546366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 125908377247941)) (node (node (lf 120957017735308) (lf 139653010940122) (lf 120957017735308) (lf 120957017735308)) (node (lf 129204361715875) (lf 130307833233612) (lf 129204361715875) (lf 129204361715875)) (node (lf 864792845495894168) (lf 3277149) (lf 864792845495894168) (lf 864792845495894168)) (lf 15705260236)) (node (node (lf 123708011454623) (lf 15772442787) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362477609) (lf 1007699) (lf 4362477609) (lf 4362477609)) (node (lf 106115691372719) (lf 98966247473176) (lf 106115691372719) (lf 106115691372719)) (lf 745555))) (node (node (node (lf 110512261243017) (lf 729113) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229436579) (lf 57731273498665) (lf 125906229436579) (lf 125906229436579)) (node (lf 32988906012708) (lf 1007707) (lf 32988906012708) (lf 32988906012708)) (node (lf 1153027620231119008) (lf 126456722931776) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 88520954929289) (lf 12839366271999406669900) (lf 88520954929289) (lf 88520954929289)) (node (lf 6979715113) (lf 7449976939) (lf 6979715113) (lf 6979715113)) (node (lf 106115288719541) (lf 9445881521099733975230) (lf 106115288719541) (lf 106115288719541)) (lf 1638599)) (node (node (lf 14966595743) (lf 123710025212113) (lf 14966595743) (lf 14966595743)) (node (lf 4094042149) (lf 17114718443) (lf 4094042149) (lf 4094042149)) (node (lf 137451705548954) (lf 1245208) (lf 137451705548954) (lf 137451705548954)) (lf 14832738501)) (node (node (lf 15100813457) (lf 486445941139210276) (lf 15100813457) (lf 15100813457)) (node (lf 106114751733905) (lf 2056439) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200686117023) (lf 100066832859176) (lf 140200686117023) (lf 140200686117023)) (lf 1744981)))) (node (node (node (node (lf 1335429) (lf 118761551708356) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1892455) (lf 123708011454609) (lf 123708011454609)) (node (lf 3691421747) (lf 2056403) (lf 3691421747) (lf 3691421747)) (node (lf 17114325151) (lf 100067638165556) (lf 17114325151) (lf 17114325151))) (node (node (lf 10805715081) (lf 123709622493337) (lf 10805715081) (lf 10805715081)) (node (lf 810740302977712260) (lf 7047258153) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12148162724) (lf 2056411) (lf 12148162724) (lf 12148162724)) (node (lf 55531042054213) (lf 139652204838996) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 972878684850667656) (lf 15101305045) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97318121808009) (lf 16040943787) (lf 97318121808009) (lf 97318121808009)) (node (lf 101717107875993) (lf 141304358772929) (lf 101717107875993) (lf 101717107875993)) (lf 8560262142083443769540)) (node (node (lf 8191210140627843104918) (lf 9445746397715736690848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11879702695) (lf 15906709681) (lf 11879702695) (lf 11879702695)) (node (lf 499765) (lf 1638472) (lf 499765) (lf 499765)) (lf 14027432137))) (node (node (node (lf 13221568645) (lf 6308954194) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 9076870068535266394278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12148170899) (lf 1126035161941164210) (lf 12148170899) (lf 12148170899)) (node (lf 35738289143840) (lf 125356405981236) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 46732801155093) (lf 123159866572952) (lf 46732801155093) (lf 46732801155093)) (node (lf 819750800968704162) (lf 128108608659625) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 105015642742935) (lf 7248511036) (lf 105015642742935) (lf 105015642742935)) (lf 125908377215173)) (node (node (lf 1794203) (lf 8523620447) (lf 1794203) (lf 1794203)) (node (lf 8560118009301034123400) (lf 893029) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115288604825) (lf 3195211) (lf 106115288604825) (lf 106115288604825)) (lf 1794253)) (node (node (lf 15100813471) (lf 15772459235) (lf 15100813471) (lf 15100813471)) (node (lf 16040452267) (lf 1153052362061512880) (lf 16040452267) (lf 16040452267)) (node (lf 12953575599) (lf 1884262) (lf 12953575599) (lf 12953575599)) (lf 15101206673))) (node (node (node (lf 92919001391241) (lf 729173) (lf 92919001391241) (lf 92919001391241)) (node (lf 6778429477) (lf 1908841) (lf 6778429477) (lf 6778429477)) (node (lf 1466531) (lf 2056315) (lf 1466531) (lf 1466531)) (node (lf 106115288670369) (lf 116560447045686) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 100066162565266) (lf 6510321755) (lf 100066162565266) (lf 100066162565266)) (node (lf 3221561380) (lf 15638241449) (lf 3221561380) (lf 3221561380)) (node (lf 9076626847213796245654) (lf 69827176415294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125908377182341)) (node (node (lf 14765260954) (lf 123160269373598) (lf 14765260954) (lf 14765260954)) (node (lf 15772016811) (lf 1957999) (lf 15772016811) (lf 15772016811)) (node (lf 104465551409306) (lf 3211631) (lf 104465551409306) (lf 104465551409306)) (lf 6241755205)) (node (node (lf 12953329817) (lf 1876069) (lf 12953329817) (lf 12953329817)) (node (lf 106114751783081) (lf 1007667) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691372703) (lf 100065759117336) (lf 106115691372703) (lf 106115691372703)) (lf 14698586323))) (node (node (node (lf 900812294115631236) (lf 6510288981) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 99517145063557) (lf 7047274569) (lf 99517145063557) (lf 99517145063557)) (node (lf 32988906012692) (lf 17114816747) (lf 32988906012692) (lf 32988906012692)) (node (lf 1153027620231053472) (lf 116561655005256) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 119307817394327) (lf 123709890978005) (lf 119307817394327) (lf 119307817394327)) (node (lf 57177826205732) (lf 16040960235) (lf 57177826205732) (lf 57177826205732)) (node (lf 101717107974313) (lf 9445881521099197104318) (lf 101717107974313) (lf 101717107974313)) (lf 1884359)) (node (node (lf 10671579287) (lf 123710025212065) (lf 10671579287) (lf 10671579287)) (node (lf 7315267621) (lf 17114718439) (lf 7315267621) (lf 7315267621)) (node (lf 137450900242586) (lf 1376296) (lf 137450900242586) (lf 137450900242586)) (lf 15906480325)) (node (node (lf 15101075617) (lf 1062977070778040516) (lf 15101075617) (lf 15101075617)) (node (lf 12953460905) (lf 2023651) (lf 12953460905) (lf 12953460905)) (node (lf 12819292335) (lf 105564391079976) (lf 12819292335) (lf 12819292335)) (lf 414379549934633028)))) (node (node (node (node (lf 1335443) (lf 120960574963908) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 6980165730) (lf 11208532131) (lf 11208532131)) (node (lf 12282405043) (lf 2056371) (lf 12282405043) (lf 12282405043)) (node (lf 140200551833775) (lf 105565196386356) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11879456905) (lf 119311307448473) (lf 11879456905) (lf 11879456905)) (node (lf 96218610196643) (lf 7047028777) (lf 96218610196643) (lf 96218610196643)) (node (lf 12349513892) (lf 8188166236) (lf 12349513892) (lf 12349513892)) (node (lf 1459212463857270853) (lf 139653278580836) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 972878685320454280) (lf 15101305037) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 6789194545579406164104) (lf 9224444023324234498218) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288703145) (lf 17248821441) (lf 106115288703145) (lf 106115288703145)) (lf 8560262142083443769480)) (node (node (lf 1318945) (lf 9445746396616225063072) (lf 1318945) (lf 1318945)) (node (lf 16040468655) (lf 1153052362330144976) (lf 16040468655) (lf 16040468655)) (node (lf 1564735) (lf 1736788) (lf 1564735) (lf 1564735)) (lf 15101206733))) (node (node (node (lf 13221601413) (lf 720978) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8781695141208057757862) (lf 1351717) (lf 1351717)) (node (lf 1499315) (lf 17114783975) (lf 1499315) (lf 1499315)) (node (lf 35738154827808) (lf 139650057355316) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 100615582834835) (lf 6376104027) (lf 100615582834835) (lf 100615582834835)) (node (lf 1035923583082487970) (lf 15638257865) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7010591510958326464662) (lf 2089087) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 117111478853765)) (node (node (lf 14698143899) (lf 140202833862875) (lf 14698143899) (lf 14698143899)) (node (lf 8560118009301034107016) (lf 15906726117) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 864792845495992488) (lf 3244363) (lf 864792845495992488) (lf 864792845495992488)) (lf 1925325)) (node (node (lf 106113677910169) (lf 15369789603) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226791) (lf 1153051262549885104) (lf 12819226791) (lf 12819226791)) (node (lf 12953575583) (lf 2080894) (lf 12953575583) (lf 12953575583)) (lf 1728595))) (node (node (node (lf 110511187435657) (lf 794713) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517145063587) (lf 7047274597) (lf 99517145063587) (lf 99517145063587)) (node (lf 1466515) (lf 1040507) (lf 1466515) (lf 1466515)) (node (lf 869299194036617376) (lf 109964048269376) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 1253401) (lf 6510321749) (lf 1253401) (lf 1253401)) (node (lf 57177826205732) (lf 128108474212521) (lf 57177826205732) (lf 57177826205732)) (node (lf 9076653869361651826838) (lf 9445881521099734106334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1026932878649892996)) (node (node (lf 10805829783) (lf 1843297) (lf 10805829783) (lf 10805829783)) (node (lf 15771984035) (lf 201218077835366) (lf 15771984035) (lf 15771984035)) (node (lf 137451705614506) (lf 3252619) (lf 137451705614506) (lf 137451705614506)) (lf 7315628109)) (node (node (lf 15100813465) (lf 486445941139456068) (lf 15100813465) (lf 15100813465)) (node (lf 11879702697) (lf 811091) (lf 11879702697) (lf 11879702697)) (node (lf 140200686117047) (lf 109961363914776) (lf 140200686117047) (lf 140200686117047)) (lf 14295916691))) (node (node (node (lf 1302673) (lf 5973385241) (lf 1302673) (lf 1302673)) (node (lf 125906229469349) (lf 7047274537) (lf 125906229469349) (lf 125906229469349)) (node (lf 101167217918116) (lf 17114816731) (lf 101167217918116) (lf 101167217918116)) (node (lf 9445602264933327044768) (lf 125357748158536) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 828750302635278472) (lf 15101305051) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318121824421) (lf 15906726115) (lf 97318121824421) (lf 97318121824421)) (node (lf 101717107974297) (lf 9445881518900173848766) (lf 101717107974297) (lf 101717107974297)) (lf 1646665)) (node (node (lf 14966579355) (lf 8302034753247350751392) (lf 14966579355) (lf 14966579355)) (node (lf 7315365937) (lf 17114718383) (lf 7315365937) (lf 7315365937)) (node (lf 4362575925) (lf 1474612) (lf 4362575925) (lf 4362575925)) (lf 13758931085)) (node (node (lf 106113677861009) (lf 1062977070778040484) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879653521) (lf 2023635) (lf 11879653521) (lf 11879653521)) (node (lf 12819292319) (lf 109962437656616) (lf 12819292319) (lf 12819292319)) (lf 121510330785989)))) (node (node (node (node (lf 10872832132) (lf 120960776315076) (lf 10872832132) (lf 10872832132)) (node (lf 11476967587) (lf 7382827111) (lf 11476967587) (lf 11476967587)) (node (lf 1482931) (lf 1859795) (lf 1482931) (lf 1482931)) (node (lf 140200551833759) (lf 109963242962996) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 11879587985) (lf 123709622395033) (lf 11879587985) (lf 11879587985)) (node (lf 100617059377319) (lf 15638257893) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 8188166204) (lf 1499191) (lf 1499191)) (lf 117111747322053)) (node (node (lf 1302683) (lf 14832804045) (lf 1302683) (lf 1302683)) (node (lf 8560118009301034123428) (lf 1941613) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288703129) (lf 3285391) (lf 106115288703129) (lf 106115288703129)) (lf 8560262142083443753096)) (node (node (lf 53330676293657) (lf 6913040483) (lf 53330676293657) (lf 53330676293657)) (node (lf 11745452199) (lf 1153052362330144944) (lf 11745452199) (lf 11745452199)) (node (lf 69823350956087) (lf 1835104) (lf 69823350956087) (lf 69823350956087)) (lf 15101206729))) (node (node (node (lf 13221798021) (lf 770136) (lf 13221798021) (lf 13221798021)) (node (lf 3557105701) (lf 9076843046387410583718) (lf 3557105701) (lf 3557105701)) (node (lf 12282388643) (lf 17114783927) (lf 12282388643) (lf 12282388643)) (node (lf 106115691389105) (lf 105565330604086) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 100615985504407) (lf 14967070875) (lf 100615985504407) (lf 100615985504407)) (node (lf 1035927981531652258) (lf 15638257833) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076653869361651925158) (lf 69827176546398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 125907571875973)) (node (node (lf 14698111123) (lf 140202833862815) (lf 14698111123) (lf 14698111123)) (node (lf 11745452195) (lf 15906676941) (lf 11745452195) (lf 11745452195)) (node (lf 833265998702641304) (lf 3260747) (lf 833265998702641304) (lf 833265998702641304)) (lf 1925339)) (node (node (lf 123705863954585) (lf 15772475619) (lf 123705863954585) (lf 123705863954585)) (node (lf 1450033) (lf 1007715) (lf 1450033) (lf 1450033)) (node (lf 17114341567) (lf 92369177608216) (lf 17114341567) (lf 17114341567)) (lf 696403))) (node (node (node (lf 110512261177481) (lf 729161) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905424130211) (lf 57731273498697) (lf 125905424130211) (lf 125905424130211)) (node (lf 1482805) (lf 1007723) (lf 1482805) (lf 1482805)) (node (lf 1153027620231119024) (lf 125357211287616) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 5905842201) (lf 6510321741) (lf 5905842201) (lf 5905842201)) (node (lf 6979657764) (lf 15638012073) (lf 6979657764) (lf 6979657764)) (node (lf 9076653868811560468630) (lf 9445881521099734106302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1026937276964839556)) (node (node (lf 12819112095) (lf 123710025212121) (lf 12819112095) (lf 12819112095)) (node (lf 128654538793122) (lf 16040943847) (lf 128654538793122) (lf 128654538793122)) (node (lf 137451705614490) (lf 3219847) (lf 137451705614490) (lf 137451705614490)) (lf 15906513101)) (node (node (lf 12953329809) (lf 486445941139456036) (lf 12953329809) (lf 12953329809)) (node (lf 12953460911) (lf 811059) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117039) (lf 98967321215016) (lf 140200686117039) (lf 140200686117039)) (lf 14698569875))) (node (node (node (lf 1433759) (lf 6510288921) (lf 1433759) (lf 1433759)) (node (lf 125905424130181) (lf 57731273269289) (lf 125905424130181) (lf 125905424130181)) (node (lf 12349513906) (lf 2089211) (lf 12349513906) (lf 12349513906)) (node (lf 1153027619828400288) (lf 126457259802696) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 972865490711134344) (lf 14832853205) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 92919941079177) (lf 16846266603) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288719529) (lf 17249067233) (lf 106115288719529) (lf 106115288719529)) (lf 468422745127460932)) (node (node (lf 12819095703) (lf 9445746397716005191840) (lf 12819095703) (lf 12819095703)) (node (lf 7315365925) (lf 16040960233) (lf 7315365925) (lf 7315365925)) (node (lf 4362575925) (lf 1490998) (lf 4362575925) (lf 4362575925)) (lf 15906611405)) (node (node (lf 123705863905425) (lf 1044961022799544484) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460881) (lf 2023603) (lf 12953460881) (lf 12953460881)) (node (lf 17114325175) (lf 116559507521576) (lf 17114325175) (lf 17114325175)) (lf 990910679573217476)))))
set_option maxRecDepth 65536 in
private def p2478555 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a1d3c1ab03fd 0x1a1d4c2af0152 0x9da1d5c0950136 0xc2a1d6c2670122) (w 0x19c0c541f783ee 0x58c04981188317 0xec60478118875f 0xcaa1d9c2cb064d)) (q (w 0xa741cf43b58462 0x4460888006873f 0x47a197c249065d 0x59c0c443b78216) (w 0xe2e158838a8773 0x821ddc3070405 0x29c06543bd81e6 0x5c409643bf81e6))) (q (q (w 0xf0e17f81348783 0xf0605383c102e2 0x55a1e2c16d0041 0xc541d943c785f2) (w 0xf2607480208767 0x3321e5c0a70041 0xcaa042c0cb010a 0xf22066c1610596)) (q (w 0x15e0ab815b00ae 0x4421e2c16b0789 0x3ec0ca4111821e 0xf360d5827a8793) (w 0xca2076c0ed0195 0xc5419343cf85e6 0xf4e133827687a3 0x39601380e50041)))) (q (q (q (w 0xf5607f80f70041 0xf5e166826b04f5 0x8207ac0f50041 0x9bc14443d9805e) (w 0x6cc13f43db85ae 0xaa413f43dd813e 0x6721efc2690356 0xf8603e80f90296)) (q (w 0x55a1f1c1630231 0xc9a1f2c10d02d2 0xd3a1f3c27705de 0xd1e1a881c9068e) (w 0x7221a7c0390189 0xa9c13e434d869a 0x6a4158827a86a3 0xfae054812e87d3))) (q (q (w 0xf8a1f6c0f10319 0xc841f243ef8206 0xfce081812887e3 0xf021fac1070245) (w 0xb6c14443c1827e 0x6406543f7861a 0xd261aa834887f3 0x14a199c3150665)) (q (w 0xb0c06b43558092 0xfde13483f68587 0xec21fdc3150651 0x4621d8c163079e) (w 0x7bc10643cf879e 0xbc617881fa83df 0x9f21fec3b106b5 0xacc1ffc2cd04d6))))) (q (q (q (q (w 0xcf417c833a8803 0x6140c3802085f3 0xcf607c83bc8677 0xdf21dec1030231) (w 0xa6c1c0439f873e 0xf521c0c39f054a 0xe7e0ab819b008e 0x5c60b981710041)) (q (w 0x742197c2d3065d 0xbac17681df0576 0x100e0b481988577 0x4c4097802f0795) (w 0x101616982ea8797 0x101e15682db05d5 0x54e0ac830502a5 0xb541a5835706a5))) (q (q (w 0xc840aa41598392 0xb5618a83248393 0x46a17bc2f704ed 0x68c13c402b8056) (w 0x9e611a83248237 0xd040ce434b858e 0x3ac161435382ea 0xb0e09f83be81d7)) (q (w 0xeb21abc29507a5 0x50c1e542998532 0xefe0898006875b 0xa421e5c04f000d) (w 0xf1a146c28d05f6 0xf2c0ab429185fe 0xc8c1f242fb8646 0x4541df43c78096)))) (q (q (q (w 0x85c10c8374877f 0xf2e18182008433 0xf4e02d80290065 0xaa60d482a904f5) (w 0x100a0c6c0670319 0x4a41af44038272 0x102e08580068813 0x63211cc3470471)) (q (w 0x8d41fd418d81e2 0xa1617a8284868f 0x7ea197c32f05c9 0x9fa0fdc27505ea) (w 0x3d217ac1ab0776 0x22406b40f581fa 0x89410140fd81ce 0x103e1848200881b))) (q (q (w 0x48a147c269051d 0x5840c44411811a 0xc9617783248313 0x462209c1ab040d) (w 0xbbc13a441585ee 0x8cc18c832885df 0xc5c16483268467 0xbbe17783268593)) (q (w 0x82194c2a707ed 0x9bc145406980d2 0x1dc03443f785ae 0x11402a804280d3) (w 0xf8c1798326882f 0x4d220cc0930596 0x3cc0b88021005e 0xf8a09ac14b01f2)))))) (q (q (q (q (q (w 0xf8e165809305ee 0x1a096c3c30259 0x106e04f83c3812e 0xcda018c05b0061) (w 0x35a02dc17705ba 0x5841d940e981d2 0xa60148030883b 0x32a018c2850419)) (q (w 0x6d2004c0c70012 0x31e101820103b2 0x766123823f03a1 0x83618f817f066d) (w 0x17e099805f025d 0x434053817b025d 0x5ee155828e8267 0x5ea147c2b504f5))) (q (q (w 0x56a0bdc0a90622 0x40e782fb01d2 0x13e0278115000a 0x5ac0ad808701ad) (w 0x99c14b827681d3 0xbee0d58202852f 0xca011c0230035 0x26c0904417882e)) (q (w 0x10860248006883f 0xaa21f4c2cf07d1 0x9a41a842a984d2 0x16e1a0805a86a3) (w 0xeea027c323009d 0xf34211c1ab044a 0x109e0a08130884b 0x5520e4c2c10391)))) (q (q (q (w 0x34e190816b01a6 0xfd2214c04700a5 0x58c1e8442b8132 0x10be083811e885b) (w 0xb9a1d9c1630765 0x16a0ebc2eb03ae 0x5ac0a9405b860a 0x9dc046812482d7)) (q (w 0x41408f4125864a 0x5841dc42778276 0x2341fa42e781e2 0x51e0a3842e860b) (w 0x47a192c2cb06ad 0x1a08fc107027a 0x264050813d83ea 0x10c6014812c8773))) (q (q (w 0x742074c0e902ad 0xa8c1ce41b18362 0x6cc1014433854a 0x10de0d8827e886b) (w 0x70610081c10409 0x44221cc2a107c5 0x562004c0a90012 0xcec1d641118572)) (q (w 0xae607a83a882b3 0x1b603e806d0041 0x31a09ac0a90269 0xdfa063c1210136) (w 0x284003433b868e 0x2b21d6c099068f 0x39e09b815501ce 0x39c09b808902a9))))) (q (q (q (q (w 0x39e125820e8113 0xc209bc2850411 0x43404440318536 0x83e15884248113) (w 0x70a073c21501cd 0x4da0e1c1ab0562 0x25400341378536 0x48a142c121083e)) (q (w 0x340da441f875a 0x10960d88204801b 0x10ba08ac11503ed 0x24c1de41f78292) (w 0x48404e80c6877b 0x482063c28503ea 0x5741de410b8216 0xf7c1dc820282bb))) (q (q (w 0xc8421242038356 0xeba142c3030646 0x9dc1b943038206 0x35c07082e884ef) (w 0x54421740e181d6 0x2ee15280ba82a3 0xeb21d7c31107d5 0x4c02243bd876e)) (q (w 0x360ee800c87bf 0x56209ac3110269 0x58c20c4159861e 0x46e150811a83bb) (w 0xe721f5c13b075d 0x1a14dc29b052a 0x6cc103400f801e 0x109615a82f48833)))) (q (q (q (w 0x7c611681f10411 0x9ea104c3230615 0x75411c427b859e 0x10ee1e883fb0592) (w 0xfec0ea822d0221 0xb3c140411187a2 0x8b6160815a83ab 0xdc2160c2b705d5)) (q (w 0x3c405a43d1885e 0x10fe151843d8122 0x5520eac1a903a9 0x84c0f740d581aa) (w 0x8b6190822c8427 0x22a220c0950245 0x8740f74443814a 0x111618f836c843b))) (q (q (w 0xa5a06dc0db064d 0x9ea14bc2cb0126 0x8741b2427b8362 0xd7c1f9835c888f) (w 0xde033803687e7 0x19e0828139025d 0xdea224c2cb07cd 0x10a225c3970122)) (q (w 0x23c1f74417882e 0x10c6218829087df 0xc5419981110661 0x1136190830a8223) (w 0x1a227c1e905d5 0xb6c10644518212 0xe6414c8396841b 0xf741e1439786f6))))))) (q (q (q (q (q (q (w 0x7421ccc425056a 0x241d741a7834e 0xac41e64009855e 0x37406f80ba875f) (w 0x37406f80b48177 0x37e084844081bb 0x4260b082cb05dd 0x67c0cc81730679)) (q (w 0xf0e16382d485df 0xb2c08d43cd8462 0xbd611282f48237 0xf84036805b02b1) (w 0x3ec1a08353061e 0x3fc1e2405b827e 0xf020acc199033e 0x55201dc06d0076))) (q (q (w 0x82a1a9c169021a 0x5841f6420b842e 0xfb60a2842e87c3 0xdaa153c2a706d5) (w 0xa0c0dd43a98752 0x9a6134836a8377 0xdaa137c26f06d5 0xa241b542db85b6)) (q (w 0xa2e145836a8513 0x2ba146c28d06d5 0xa0c05640af8506 0xab6156836a815b) (w 0xdaa188c31106d5 0xabc1b542ab8556 0xc36186836a855f 0xdaa054c0a906d5)))) (q (q (q (w 0x101c1b542d785ae 0xe061418380880f 0xdaa154c2a906d5 0xd441b543298652) (w 0xfde1fb836a86a3 0xdaa15cc2b906d5 0xa0c0444135826a 0x80e101836a8113)) (q (w 0xdaa0bdc17b06d5 0xf6c1b543eb87d6 0x26004836a87b7 0xdaa141c283072d) (w 0x5140cf420d841a 0x2dc06c80b886d7 0x44c067844281b3 0x1540138020872f))) (q (q (w 0x4b2013c19901c6 0x64419e8055805e 0x5d402d41918296 0x24009817080b7) (w 0x10961e281568013 0xa321ccc2250731 0xb6c19a4441855e 0xc3416d83368887)) (q (w 0xfe60a583f888a7 0xb2c049829507cd 0x23c05b445582c6 0x1f603e83de88af) (w 0x4421efc29d016d 0x241d4411182ce 0x29c1a783c08013 0x3ec1fc434f80da))))) (q (q (q (q (w 0x88611083668753 0xd9a03dc07b06cd 0x88c1b343438686 0xd161a283668447) (w 0xd9a12bc25706cd 0x1d41b3407980f2 0x90e121836680eb 0xd9a19fc33f06cd)) (q (w 0x9041b34245848a 0x7960f283668483 0xd9a126c24d06cd 0x9641b3424f849e) (w 0x96e12d836684b3 0xd9a0f3c1e706cd 0x89c1b341eb83d6 0x2060408366844f))) (q (q (w 0xd9a11dc23b06cd 0x1c41b3423d847a 0x1be037836680e3 0xd9a035c06b06cd) (w 0x1fc1b340838106 0x996132836680ff 0xd9a12fc25f06cd 0x9741b3426184c2)) (q (w 0x98e131836684bb 0x94a128c25504a1 0x954115425384aa 0x8a612a82288457) (w 0x1f212ac13f05dd 0xadc1d4407d8296 0x6360b0818c85df 0xd3a004c14b0011)))) (q (q (q (w 0x72c13d434f8296 0x89c04082648397 0xbb60f382ec84f7 0x802101c2210405) (w 0xea60f983678476 0x42a1fcc3d50575 0x20c0b8410b813a 0x6a60d4828e88b3)) (q (w 0x600080050145 0xd32002c1e504c9 0x110a051c1a50692 0xc4418541a5861a) (w 0x8ec1d341e5820a 0xffc21b423b83e6 0x4043800e851f 0xf5c1668321058a))) (q (q (w 0x613482d707fe 0x322162c0f505d5 0xadc17642d7802e 0xd2603d819a85db) (w 0x820e2c1e70389 0x9521a6c0710106 0x4da1d3c1710106 0xcaa09bc2170496)) (q (w 0x9340d2424b82c2 0xffe03c8020834b 0xfda085c1490215 0xae21fbc2af0152) (w 0x17e08280a900be 0x65a15cc345074d 0x4fc07d82b9068a 0x3ce079806c8573)))))) (q (q (q (q (q (w 0xb921d3c14b0791 0x1340a942e583ce 0x54e1a28262809b 0x992214c42907a9) (w 0xf1221bc22103ce 0x1bc010444383d6 0x4d4004406f80fe 0xec0b483a68013)) (q (w 0x1fe0b881948077 0xd3c06281358026 0x102062c1430322 0x1b40a1807d07b2) (w 0xee01d80c5014e 0xd3a03ec2170061 0xee01d825501e6 0x2fc00981710259))) (q (q (w 0xf2009c03b0286 0xf60a183c100da 0x16c1d083b30739 0xb6016803c817f) (w 0x25405fc0bf070d 0x2fa062c03b012e 0x314003809b013e 0x11205fc03b005a)) (q (w 0x22062c0810446 0xa5c1d240f3826e 0xec04f805b01e6 0x4dc1c6412d8012) (w 0x26c02d80c5025a 0x2405f803b0286 0x50c07980c48137 0xa5c1c640c5817e)))) (q (q (q (w 0x25c04a805b074a 0x31400380090076 0xb605f802d0136 0x16c1d181370571) (w 0xadc05f802d0012 0xb60b980548013 0xcf4065812b0329 0x1b40a1803d005e)) (q (w 0x652004c0090586 0x29c036803b017a 0xae201ec1690286 0x240fc82ef0452) (w 0x1cc0224009807a 0x4d2004c0090286 0x30c0a180130072 0x7ba004c03b0012))) (q (q (w 0x89c0e240138422 0x113201cc2b70032 0xcfc229403b84de 0x15619f8406807b) (w 0x10da01ec31f0079 0x16e1a2807b0486 0xf5204ac34505d9 0x9c0cb407180e2)) (q (w 0x6640388196804f 0xa9405b4071868a 0x2de1ea83488137 0xccc124844304c1) (w 0x3bc05a40bd82ca 0x9b4089830a817f 0x316110823a8187 0x176117805d04a5))))) (q (q (q (q (w 0x352019c1f50065 0x81a06ac3210226 0x8c02140f38456 0x1ac1ff40238082) (w 0x1be03782628087 0x2ca042c085015d 0x742059c0f1011e 0x104c0f980f183be)) (q (w 0x79c13d412b85f6 0x4d607f82e8825b 0x1ba026c16d0099 0x9c098406f83ce) (w 0x4c614e8286804f 0x9c405280d10115 0x2e406c80da8117 0x77c0ff40a58136))) (q (q (w 0x8741b940b983b6 0x7a420240d18726 0x21604280ca81b3 0x32e1ba821d0735) (w 0x20e1e2808302b1 0xaa206dc10306bd 0xf5c0e881bb059e 0xac40d581c3018a)) (q (w 0x81a062c22103ce 0x90c10041038486 0x4b61a2812c826f 0x6e20a1c33f0419) (w 0x24408d4159837a 0x5c60e9823882db 0x74c05181610591 0xd14041807082e7)))) (q (q (q (w 0x6c00e80328107 0xe640fa840c8037 0x6941b6401d8356 0x1560f380548067) (w 0x3bc02a841d06d9 0xa841be82950312 0x59c01e836c80ab 0xa541bc805502ca)) (q (w 0x10740a1836c807b 0xf614a803d0622 0x15617d83b905e9 0xd920a1c0350431) (w 0x58408841678426 0x7cc08682088223 0x4d60f481348313 0x1c20c8c2cd03a1))) (q (q (w 0x4e41a2840308b2 0x63c06c833080e3 0xfa06cc165078a 0x88c1b3403f87a6) (w 0x1f41b1418f83e6 0x7c41fd407d818a 0x1f4194836d0876 0x8640dc815f043a)) (q (w 0xdb203ec035018a 0x8cc0b9415f867e 0x5ce0b08109019a 0xd920d2c2db06d9) (w 0x7340e540138026 0x41401380668387 0x7741b440278272 0x87c062814280cf)))))))) (q (q (q (q (q (q (q (w 0x4e6033821d06ca 0x19a0a1c24d06d9 0x1f610e836500fa 0x1f603e8139006d) (w 0x7209cc1b902f5 0x4141f5401d8846 0x71618883f682f7 0x752016c1410059)) (q (w 0x3ec04a41cb8562 0x1561128054812b 0x17a08ac3230229 0xc2420f405f8276) (w 0x1be113806e839b 0x201ec2a30079 0xc3c1b64001854e 0x75618d836c83a7))) (q (q (w 0xdb20edc31d06d9 0xd041b641e9861a 0x5fe0bf836c83df 0xdb20f8c2d906d9) (w 0x5d41b641ff85ba 0x5be0b7836c82eb 0xdb20c3c18706d9 0x5dc1b64185830a)) (q (w 0x5e60bc836c82ef 0xdb20c1c18306d9 0xd0c1b641818302 0x836127836c8413) (w 0xdb2108c2f906d9 0xce41b64213866e 0x8a619a836c8433 0x692117c32d04a1)))) (q (q (q (w 0x7fc109423386ae 0x3d607a82c08473 0x18e0be804700c5 0x2aa0bec17f0425) (w 0x4da055c18102fe 0xab4172417f8446 0x9360d284408477 0x82127c2ad089d)) (q (w 0x132128c05900ee 0x1360e7801f01ae 0x7a406bc16f0425 0x94e22281a503de) (w 0x7560ed81d503a1 0x71e0f382ad038d 0x8420edc26903c9 0xcc0e841e583fe))) (q (q (w 0xb1212ac15f03aa 0x8a4109825900c2 0x82030c2af03d2 0x67a0bbc17902ee) (w 0x8f40e8425980f6 0x3ec12c426383be 0x5ba12cc345028a 0x7941a6426f879a)) (q (w 0xea0f2c34504b6 0x940e381b703fa 0x95c05581010006 0x8a4109828b01c6) (w 0x41c15681e905d6 0x74c0be400383ce 0x8c40fd8364804b 0x68c1b2403b858e))))) (q (q (q (q (w 0xd8c12182170076 0x754030837c8077 0xa6c1508433034a 0xda40af81df0076) (w 0xec16682628077 0x1860ef81908077 0x57c13781e50335 0x61410940ab85c6)) (q (w 0x92c14140e383a6 0xab415b80ab0203 0x18401d82c70462 0x5f6125837a8157) (w 0x3d410681830421 0x8c40f3815f02fa 0xe120bec03b058e 0xcac0b181610006))) (q (q (w 0x57c0ef82c70462 0x2c415e82bf0076 0xb1c11881008007 0xe0be80030162) (w 0xf540bb820d0421 0x2ac175800301fe 0xec0f3815f01e2 0x8341ea400380c2)) (q (w 0x8f400140618422 0x79c0af82ba8007 0xc17082df0076 0x111c1ac4003847a) (w 0xe1e680028077 0x2ae05384310265 0x3c60d281ef0425 0x40607f81ef0339)))) (q (q (q (w 0xd72099c1b90511 0x60e083817d80fa 0x7a40bb81d501e1 0x54e040815281e3) (w 0x18a0c8c07504b9 0x10a40cd4063805e 0x2f603d80bd00f6 0x9a097c185025d)) (q (w 0x3c2013c17503a6 0x69417581d703d6 0x10940238020830b 0x17602e8210836f) (w 0x692023c047016d 0xf5205bc2d30262 0x1cc0cc819f02f2 0x67e0b7821882f3))) (q (q (w 0x1fa0c2c2090309 0x114017801507aa 0x1ba00ac2250082 0x60411c4041841a) (w 0xa6411d4045888a 0x91400181d103e2 0x89c0f38265047a 0x1d40af811b072a)) (q (w 0x38a037c3690596 0x744010803f03e2 0x8340a181eb0016 0x1412f8265036a) (w 0x1d4006805102be 0x88c08182430796 0x2e0af8436800b 0xd941218005800a)))))) (q (q (q (q (q (w 0x1d41bd844b00de 0x962228024801b 0x1612180750009 0xda401fc1610891) (w 0x1be0d1810880a3 0x89c0f383b504c9 0x1d40af806f06fa 0xf421e81610596)) (q (w 0x14203ac369001a 0x90c111840f0822 0x10f41bb807506ca 0xda4006803d07c6) (w 0xab405f82ea801b 0x5b41ca81e700a3 0x2441b28299034a 0x1d60af82cb0546))) (q (q (w 0x1fe048809b0729 0x840ff828300a1 0x79c21b806b00f2 0x57c03a824300fe) (w 0xda415180910596 0xfa028c369087e 0xddc091808d007a 0xdec1b7807d0306)) (q (w 0x361b4800d00a2 0x8200fc01f0081 0x904103403d830e 0x8841d481d1034e) (w 0x74c053812e807f 0x3d40dd81a48083 0xe60f3801f0072 0xd8c028c2a100dd)))) (q (q (q (w 0xd84006815f0072 0xe601d836506d2 0xabc1ed81d703a1 0xce01981e9034a) (w 0xda2002c0050071 0xc141f3406f82ba 0x58416583750542 0x1ac0f880f480eb)) (q (w 0x1d40f38437007e 0x1bc1ae815f0486 0xda401c8361001a 0x2e4168406b800a) (w 0xa2c110823b060e 0x2a40e2815f06ea 0x115414982a1034a 0x1ac1b981d307c6))) (q (q (w 0xda40068039000a 0xdc409d83d080df 0x1ac1b9800d00de 0x5c40844005800a) (w 0xc9c18c80cd0592 0x10ba035c1610596 0xa5412680330182 0xc9c189815f00d6)) (q (w 0x58416581f90372 0x1f41b4800d06ba 0x2a019c03906c2 0x6b4003808b0086) (w 0x4dc10381f50756 0x90c0198221007e 0x1f4006835d0306 0x16002803906c2))))) (q (q (q (q (w 0x5bc083804702ad 0x67a005c209088a 0x5bc002400d888a 0x66c05b80608067) (w 0x14019807b0412 0x2b408784268073 0xdda016c02f005a 0x612017c3030016)) (q (w 0x1201fc293052a 0x1052017c369005e 0xfe10683d5007e 0x58c01f82330421) (w 0x5d401383770126 0xb2c01c802f06f2 0x9e002820906d2 0x1407d82090691))) (q (q (w 0xda2002c0270066 0x9e1ad8361087e 0xbe06f840b0245 0x702019c0a304e9) (w 0xc1c0ac838703b2 0x714054828b051a 0xd9403e82af034a 0xd7201cc1d3043a)) (q (w 0x9c1b481f703ba 0x10e181835c807f 0x5f41b8843906e9 0xe40ee8370808f) (w 0xdcc03e83828073 0xc5c11b803280c3 0xa54193832b0632 0x6f4030803904ce)))) (q (q (q (w 0x4c0fc8043008e 0x4a2009c1610596 0x584165832705e6 0xd9402880ca8067) (w 0x8c40d080f28073 0xe415080cd0212 0x4ec11580c68087 0x10c1ba83910306)) (q (w 0x5c01e40398072 0x10414a805f02f6 0x74c082813b024a 0x5e1b280d1046a) (w 0x62c0b2817b06bd 0x5ca01ec27702c2 0x5c0fc803d052a 0x4c0198039037a))) (q (q (w 0xda41b0803f0596 0x212009c027000a 0xb4010401781da 0x5d40e9806d0202) (w 0x3dc0ce40218282 0x66c1288218804f 0x7bc222816f008a 0x65c02c80e4805b)) (q (w 0x5bc06b82190332 0x33c0754033888a 0x1dc0aa805d036e 0xb40cd82ff0522) (w 0xb60f7816f088a 0x2441bb803981f6 0x141b48455064a 0x1dc0bb403d8026))))))) (q (q (q (q (q (q (w 0x51407d836b032e 0xf400981ef06b6 0x2d4077802c807b 0xda401e8091052a) (w 0xe4a002c013000a 0x46201ec37f0012 0x111406b403f81b6 0x4c0f781a50083)) (q (w 0x1022002c00503d2 0xbfc020401385ee 0x10e0f781788083 0xf22022c14506b5) (w 0x4fc0b480ab00d2 0x1460738004808f 0x10ba02cc06706b9 0x10741b0405f808a))) (q (q (w 0x4a002c369000a 0x1c41ad80910546 0x1412c83690596 0xdda002c05100b2) (w 0x108402b401380be 0x15e139800480a3 0x39c1a282430179 0x93c0dc405984a6)) (q (w 0x7bc078828901fe 0xa9c0e181e9034a 0x2f2030c00504d2 0x2740174067868a) (w 0x1413482ab07ba 0xdec0888378805f 0x6341b04069805e 0x1a4058815080d7)))) (q (q (q (w 0xd602c835d006a 0x952017c02f06b5 0x9a415381c307b6 0x80c0dc800503d2) (w 0xd4002802f00d6 0xd1a017c05906ba 0x14c00283f50092 0x14121807b0856)) (q (w 0xd6030835d01ce 0x27408584510241 0x9a415583dd0292 0xb9c1b04053800a) (w 0xd641af805306b6 0x14e1ae802f006a 0xa9c0d280550265 0x14c00281e904d2))) (q (q (w 0xbe017835d06b2 0x12029c3bd0009 0x6ac0024055856a 0x1a6159800480c3) (w 0x12036c26b0009 0xa04002406f84da 0x1d613e800480e3 0x1203bc1b30009)) (q (w 0x6bc002407f859e 0x22e1588004810b 0x12048c0990009 0x27c00240938142) (w 0x25e04b80048133 0x1204dc27f0009 0x15c1c5409d859a 0x27e1f4800480af))))) (q (q (q (q (w 0x12050c1b10009 0x83c00240a3886a 0x2a61d68004814f 0x12055c41b0009) (w 0xa1400240ad8832 0x2e61a88004816f 0x1205ec2a70009 0x6a400240bf84d2)) (q (w 0x31e1d780048183 0x12065c3d70009 0xa3c00240018002 0x33e0e68004819b) (w 0x12061c0c30009 0x7400240d18256 0x35e2158004803b 0x1206fc4010009))) (q (q (w 0x31400240e38272 0x3960e18004818b 0x12076c1cb0009 0x24c04d400583b6) (w 0x4ec1ad407780ee 0x3c4029811c81e3 0x14e1ac806b020a 0x4f40028243016d)) (q (w 0x14c05f80bd00ee 0x2440c480cc800b 0x14e05e8311017e 0xd4029811f0009) (w 0x30a002c02f06ba 0xb1c05c402f8646 0xfa01ac005085a 0xd4046803f82c6)))) (q (q (q (w 0x40e84035800a 0x2f407281890003 0x1f402c836080a7 0x3940004059800a) (w 0x1641ac4001817a 0x16400e80e280b3 0x605f800080d7 0x1408b806b00a5)) (q (w 0xd605f80350622 0x45401780a3000d 0x740dc402f83e6 0x7605f828900b2) (w 0x401782250371 0x69405e8289003a 0x45c0f48059017e 0x8a000c035000a))) (q (q (w 0x2b410084170036 0x8d41788278800b 0x1d40d082c70436 0x40b3401b8136) (w 0x7601583588003 0x72011c14f0105 0x8f412f401d81b6 0x5a41cf402b8286)) (q (w 0xd60738038805f 0x22201cc06d03a1 0xa600083e50052 0x5a410280b705fa) (w 0x1841ae83fd0462 0xa6222802880a7 0xd601a805307e5 0x3bc06383c30059)))))) (q (q (q (q (q (w 0xe4000829d016a 0x8141188247047e 0x48c0468093027a 0x45c03081070026) (w 0x33a009c3ed01ae 0x4c01a403983ea 0xd6180809e8027 0x56a009c01306c9)) (q (w 0x6dc07c82d701fa 0x15403783970226 0x14e0258323039e 0x32405780fd02d5) (w 0x134003833d0022 0x13c0e7805500a6 0x13c05580010096 0x744036801a8023))) (q (q (w 0x6e00880ed00aa 0x56c025c0eb0269 0xc84069822d036e 0xc4c1a580c0809b) (w 0x1340e880e90602 0x15400383bf0092 0x6c04c80970022 0x13611a83fc8037)) (q (w 0x6e009801b06ba 0x124003808500e1 0x7441f880d50392 0xf1c0b4810d01da) (w 0xd4c02581b68093 0x35419080d30392 0x382025c169021a 0x78c01a8353010e)))) (q (q (q (w 0x12402581d100fe 0x11c1e3804d00ae 0x112009c0130036 0x23405483b707be) (w 0x6e08380010246 0x1114022c193073d 0x11e01681ef02de 0x5a009c01b0025)) (q (w 0x52c00c83a701f6 0x34200bc0010116 0x18411280a70196 0x22c00b837f0033) (w 0x5401e401b80e6 0x1cc00d81270282 0xfbc00c8388802b 0x5600a808b06be))) (q (q (w 0x8bc0ca806307a9 0x10c0398169078e 0x22c00c401b8282 0x5600d80148033) (w 0x5e039801706b5 0xa741fd80dd05a9 0x104023401b8002 0xb4c00d804303de)) (q (w 0x411a80170262 0x840f78026802f 0x40ba81410012 0x241bb81630676) (w 0x241d8835c8013 0x7e40398235002e 0x4c0a38013002a 0x1fc00881d08013))))) (q (q (q (q (w 0x241bb8095013a 0x4600483770572 0x9840e8842d0285 0xb1c001809d00fe) (w 0x1ec04a81e7068a 0x4c02d837e8027 0x4c0b1801c8027 0x4c15c835a8027)) (q (w 0x742008c0090022 0x12c0178013806a 0xfa00ac3c7021a 0x22c00a4017811e) (w 0xd741a2801700f6 0x4a008c0090022 0x3641cf83230642 0x41c041800b062a))) (q (q (w 0x44045834500f6 0xc19740118012 0x79c1a2808b02a6 0xe18a8227025a) (w 0x79c045801f07f1 0x8240158209025a 0x44113807b0006 0x2ec1fd40038012)) (q (w 0xc54052400985aa 0x43402280328023 0x74c0ba8445005a 0x4e07383f303de) (w 0x5600982b907e5 0x8c4033401786b6 0x5c1c380130012 0x5c14e84570006)))) (q (q (q (w 0x4c01140098002 0x5d40144017802a 0x2400a801703a6 0x83417f800c802b) (w 0x11141a483d5073e 0x240b780810412 0xd8a004c013002a 0x17c00440038006)) (q (w 0xc14f8010801b 0x812001c001001a 0x35c01c8123001e 0x3e083824306aa) (w 0x55a005c00b0011 0x41c0b7844500ba 0xb4c001800903de 0x2c000800d0262))) (q (q (w 0x261b080038006 0x22005c35902fa 0x361ac821f006e 0x244049807900a1) (w 0x60c09180b7001e 0x24006800b0486 0xd8a004c03b06b2 0x2400080190062)) (q (w 0x25c06f400b842a 0x7d405680a1000e 0xdec0bf82430206 0xc005818f0446) (w 0x2841dd40078012 0x63c11180df019a 0x3603480090016 0x5fc12181f50009))))))))) (q (q (q (w 0x49c004800b0446 0x2c4093814d0162 0xc00580c5000e 0x7841248190800b) (w 0x6840f681bf0416 0x2c11182070402 0x92007c009042e 0xfec0e8815f03e2)) (q (w 0xe3c00782310482 0xa740628395000a 0xe140b1818f000e 0x400480030016) (w 0x80411883ce8007 0x2641ae8163027a 0x88c006808d012e 0x3a002c0090016))) (q (q (w 0xe041be800b0486 0x400580c5000a 0x97403283e0800b 0x85c12481bf03c2) (w 0xa7400183870416 0x81c0d080c5000a 0x2c111820103da 0xc05980010012)) (w 0x60058243000a 0x4005803902fd 0x1670012 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2478555 : (runProg 5 (evenMask 217) (s2478555,get4 s2478555 0) p2478555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h14 h22 h28 h56 h58 h60 h62 h64 h74 h93 h94 h107 h120 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u86 := (R u22 Z1076 22)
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
  have u78 := (R (R u3 Z3897 3) u14 14)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u43 := (R (R u3 Z3923 3) u107 107)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2478555 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2166 u74 74) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,(R Z2593 u122 122),Z803,Z803⟩,⟨(R Z1229 u86 86),(R u121 Z2939 121),(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R u93 Z1594 93),Z3994,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2260,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z910,(R u60 Z2661 60),Z910,Z910⟩,⟨(R (R Z1338 u74 74) u122 122),(R u121 (R u93 Z3149 93) 121),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z1712,Z4113,Z1712,Z1712⟩⟩,⟨⟨(R Z595 u74 74),Z2366,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1001,(R u101 Z2736 101),Z1001,Z1001⟩,⟨Z1426,(R u120 Z3299 120),Z1426,Z1426⟩,Z1846⟩,⟨⟨(R u71 Z751 71),Z2485,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z1158 71),(R u120 Z2889 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R u3 Z3909 3),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,Z2011⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u43 (R Z2191 u35 35) 43) u59 59) u171 171),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z2641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z1270 121),(R u121 Z2944 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z4025,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2270 u107 107) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z952,Z2676,Z952,Z952⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,Z1750⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z2382,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1019,(R u62 (R u22 Z2762 22) 62),Z1019,Z1019⟩,⟨Z1434,Z3635,Z1434,Z1434⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨(R u78 Z787 78),(R u121 Z2516 121),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u71 Z1169 71),(R u120 Z2908 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u93 Z1580 93),(R u3 Z3927 3),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u120 Z2056 120)⟩⟩,⟨⟨⟨Z183,(R u43 Z2224 43),Z183,Z183⟩,⟨(R u22 Z877 22),Z2645,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u121 Z1277 121),(R u121 Z3040 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1641,Z4038,Z1641,Z1641⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z2329,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z970,(R u120 Z2685 120),Z970,Z970⟩,⟨Z1390,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1390,Z1390⟩,Z1755⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R (R Z2429 u103 103) u107 107),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1062,(R (R Z2804 u86 86) u126 126),Z1062,Z1062⟩,⟨(R Z1445 u124 124),Z3746,(R Z1445 u124 124),(R Z1445 u124 124)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨Z794,(R u121 Z2532 121),Z794,Z794⟩,⟨(R u22 Z1193 22),(R u57 Z2924 57),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z1584,Z3942,Z1584,Z1584⟩,(R u57 (R u43 Z2076 43) 57)⟩⟩,⟨⟨⟨Z187,(R u60 (R u43 Z2233 43) 60),Z187,Z187⟩,⟨Z899,Z2651,Z899,Z899⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 (R u57 Z3111 57) 62),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R Z1655 u94 94),Z4074,(R Z1655 u94 94),(R Z1655 u94 94)⟩⟩,⟨⟨Z577,(R Z2351 u14 14),Z577,Z577⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u37 Z2703 37),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1421,Z3260,Z1421,Z1421⟩,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩,⟨⟨(R u71 Z740 71),Z2463,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u22 Z1087 22),(R u120 Z2834 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R u93 Z1497 93) u94 94),(R u3 Z3895 3),(R (R u93 Z1497 93) u94 94),(R (R u93 Z1497 93) u94 94)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u78 Z799 78),(R (R Z2567 u58 58) u178 178),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1225,(R u121 Z2935 121),Z1225,Z1225⟩,⟨Z1589,Z3982,Z1589,Z1589⟩,Z2117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2167 u74 74) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z2594,Z804,Z804⟩,⟨(R u57 Z1239 57),(R u121 Z2940 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u93 Z1595 93),Z4017,(R u93 Z1595 93),(R u93 Z1595 93)⟩⟩,⟨⟨(R u71 Z365 71),Z2262,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z911 u86 86),(R u60 Z2662 60),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R u121 (R u93 Z3150 93) 121),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z1726,Z4139,Z1726,Z1726⟩⟩,⟨⟨(R Z596 u74 74),(R u78 Z2368 78),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1008,(R u101 Z2742 101),Z1008,Z1008⟩,⟨Z1428,Z3300,Z1428,Z1428⟩,Z1865⟩,⟨⟨Z754,Z2486,Z754,Z754⟩,⟨(R u71 Z1161 71),(R u120 Z2898 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u22 Z1518 22) 62),(R u3 Z3915 3),(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,(R u120 Z2049 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u43 (R Z2193 u11 11) 43) u59 59) u171 171),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,Z2642,Z859,Z859⟩,⟨(R u121 Z1271 121),(R (R u121 Z2945 121) u122 122),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z4028,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z456,(R (R Z2274 u107 107) u124 124),Z456,Z456⟩,⟨(R Z964 u67 67),Z2677,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1384,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1384,Z1384⟩,Z1752⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R u43 Z2388 43),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1021,(R u62 (R u22 Z2771 22) 62),Z1021,Z1021⟩,⟨Z1437,Z3663,Z1437,Z1437⟩,(R u101 Z1891 101)⟩,⟨⟨(R u78 Z788 78),(R u121 Z2519 121),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u71 Z1171 71),(R u120 Z2910 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u93 Z1581 93),(R u3 Z3929 3),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2057 120)⟩⟩,⟨⟨⟨Z184,(R u60 (R u43 Z2226 43) 60),Z184,Z184⟩,⟨(R u22 Z882 22),Z2647,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3105,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z1649,Z4041,Z1649,Z1649⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R u62 Z2332 62),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u120 Z2686 120),(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1391,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1391,Z1391⟩,Z1758⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R Z2430 u103 103) u107 107),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u93 Z1064 93),Z2806,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R u93 Z1494 93) u94 94),Z3820,(R (R u93 Z1494 93) u94 94),(R (R u93 Z1494 93) u94 94)⟩,(R u37 Z1910 37)⟩,⟨⟨(R u78 Z796 78),Z2541,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1213,(R u57 Z2925 57),Z1213,Z1213⟩,⟨Z1585,Z3943,Z1585,Z1585⟩,(R u121 Z2096 121)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u60 Z2235 60),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z904,(R u60 Z2655 60),Z904,Z904⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z3142 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R Z1656 u94 94),Z4105,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨Z579,Z2356,Z579,Z579⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u101 Z2729 101),(R (R (R Z996 u4 4) u28 28) u148 148),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨Z1422,Z3261,Z1422,Z1422⟩,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩,⟨⟨(R u71 Z742 71),Z2465,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u22 Z1089 22),(R u120 Z2837 120),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R u93 Z1498 93) u94 94),(R u3 Z3899 3),(R (R u93 Z1498 93) u94 94),(R (R u93 Z1498 93) u94 94)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u78 Z800 78),(R Z2588 u122 122),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u120 Z1226 120),(R u121 Z2936 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u93 Z1590 93),Z3984,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2138 u58 58) u170 170)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2168 u74 74) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1265 121),(R u121 Z2941 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1597,Z4019,Z1597,Z1597⟩⟩,⟨⟨(R u71 Z366 71),Z2264,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z944,(R u60 Z2667 60),Z944,Z944⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z1734 u2 2) u33 33),Z4157,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩⟩,⟨⟨(R Z598 u74 74),(R u78 Z2370 78),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1017,Z2748,Z1017,Z1017⟩,⟨Z1431,(R u120 Z3310 120),Z1431,Z1431⟩,Z1869⟩,⟨⟨Z758,Z2487,Z758,Z758⟩,⟨(R u71 Z1165 71),(R u120 Z2906 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1553,(R u3 Z3921 3),Z1553,Z1553⟩,(R u120 Z2051 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R u43 (R (R Z2194 u11 11) u35 35) 43) u59 59) u171 171),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z2643,Z864,Z864⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u121 Z3036 121),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z4033,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z522,(R u37 Z2278 37),Z522,Z522⟩,⟨(R Z966 u67 67),(R u120 Z2679 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1388,Z3211,Z1388,Z1388⟩,Z1753⟩,⟨⟨(R u93 Z641 93),Z2411,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1022,(R u120 Z2780 120),Z1022,Z1022⟩,⟨(R Z1442 u124 124),Z3665,(R Z1442 u124 124),(R Z1442 u124 124)⟩,(R u101 Z1892 101)⟩,⟨⟨Z790,(R u121 Z2523 121),Z790,Z790⟩,⟨(R u71 Z1172 71),(R u120 Z2911 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u93 Z1582 93),(R u3 Z3937 3),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2064⟩⟩,⟨⟨⟨Z185,(R u60 (R u43 Z2229 43) 60),Z185,Z185⟩,⟨Z892,(R u60 Z2649 60),Z892,Z892⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u62 (R u57 Z3106 57) 62),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z1653 u94 94),Z4067,(R Z1653 u94 94),(R Z1653 u94 94)⟩⟩,⟨⟨Z546,(R u62 Z2341 62),Z546,Z546⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2689,(R (R (R Z992 u19 19) u28 28) u148 148),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨Z1392,Z3258,Z1392,Z1392⟩,(R Z1761 u97 97)⟩,⟨⟨(R u71 Z736 71),Z2435,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1067 93),(R (R (R Z2829 u23 23) u39 39) u56 56),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u93 Z1495 93) u94 94),Z3854,(R (R u93 Z1495 93) u94 94),(R (R u93 Z1495 93) u94 94)⟩,(R u37 Z1913 37)⟩,⟨⟨(R u78 Z797 78),(R (R Z2562 u58 58) u178 178),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u120 Z1215 120),(R u57 Z2926 57),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1586,Z3948,Z1586,Z1586⟩,(R u121 Z2100 121)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u60 Z2239 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z905,(R u60 Z2656 60),Z905,Z905⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 Z3143 121),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z1657,Z4108,Z1657,Z1657⟩⟩,⟨⟨(R Z593 u74 74),(R u78 Z2359 78),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z997,(R u101 Z2732 101),Z997,Z997⟩,⟨Z1423,Z3262,Z1423,Z1423⟩,Z1818⟩,⟨⟨(R u71 Z746 71),Z2483,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u22 Z1091 22),(R u120 Z2841 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u22 Z1511 22),(R u3 Z3903 3),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u101 Z1938 101)⟩,⟨⟨Z801,(R Z2589 u122 122),Z801,Z801⟩,⟨(R u120 Z1227 120),(R u121 Z2937 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u93 Z1591 93),Z3987,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2148⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z2169 u74 74) u122 122),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z843 65),(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2942 121),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z1598,Z4022,Z1598,Z1598⟩⟩,⟨⟨(R u71 Z368 71),Z2267,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z948,(R u120 Z2674 120),Z948,Z948⟩,⟨Z1341,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1341,Z1341⟩,Z1749⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R u78 Z2373 78),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1018,Z2753,Z1018,Z1018⟩,⟨Z1432,Z3324,Z1432,Z1432⟩,Z1870⟩,⟨⟨Z777,(R u57 Z2490 57),Z777,Z777⟩,⟨(R u71 Z1167 71),(R u120 Z2907 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1560,(R u3 Z3925 3),Z1560,Z1560⟩,(R u120 Z2054 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u43 (R (R Z2195 u11 11) u35 35) 43) u59 59) u171 171),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z875 22),Z2644,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u121 Z1276 121),(R u121 Z3038 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1637,Z4035,Z1637,Z1637⟩⟩,⟨⟨Z525,(R u101 Z2317 101),Z525,Z525⟩,⟨(R Z969 u67 67),(R u120 Z2680 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1389,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1389,Z1389⟩,Z1754⟩,⟨⟨(R u93 Z644 93),Z2418,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1060 93),(R u120 Z2791 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1444 u124 124),Z3666,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u101 Z1901 101)⟩,⟨⟨Z791,(R u121 Z2525 121),Z791,Z791⟩,⟨Z1182,(R u57 Z2923 57),Z1182,Z1182⟩,⟨(R u93 Z1583 93),Z3940,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u57 (R u43 Z2067 43) 57)⟩⟩,⟨⟨⟨Z186,(R u60 (R u43 Z2231 43) 60),Z186,Z186⟩,⟨Z894,Z2650,Z894,Z894⟩,⟨Z1288,(R u62 (R u57 Z3110 57) 62),Z1288,Z1288⟩,⟨(R Z1654 u94 94),Z4073,(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R u62 Z2343 62),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u120 Z2692 120),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨Z1393,Z3259,Z1393,Z1393⟩,(R Z1763 u97 97)⟩,⟨⟨(R u71 Z739 71),Z2462,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u120 Z2833 120),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R (R u93 Z1496 93) u94 94),Z3868,(R (R u93 Z1496 93) u94 94),(R (R u93 Z1496 93) u94 94)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u78 Z798 78),(R (R Z2563 u58 58) u178 178),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u120 Z1217 120),(R u57 Z2927 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1588,Z3981,Z1588,Z1588⟩,(R u121 Z2109 121)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u60 Z2242 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z906,Z2657,Z906,Z906⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R u121 (R u93 Z3144 93) 121),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R Z1658 u94 94),Z4109,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩,⟨⟨(R Z594 u74 74),(R u78 Z2362 78),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z999,(R u101 Z2734 101),Z999,Z999⟩,⟨Z1425,(R u120 Z3298 120),Z1425,Z1425⟩,(R (R Z1839 u35 35) u164 164)⟩,⟨⟨(R u71 Z748 71),Z2484,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u22 Z1094 22),(R u120 Z2886 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u62 Z1513 62),(R u3 Z3905 3),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u101 Z1939 101)⟩,⟨⟨Z802,(R Z2591 u122 122),Z802,Z802⟩,⟨(R u120 Z1228 120),(R u121 Z2938 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u93 Z1592 93),Z3990,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2164 u122 122)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478555 ok2478555)
