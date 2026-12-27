import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2477452 : Store4 := (node (node (node (node (node (lf 155653) (lf 22542605918217) (lf 9076770979996205891734) (lf 17114833137)) (node (lf 385041) (lf 12282388643) (lf 15101305041) (lf 3178861)) (node (lf 100615985504407) (lf 97926090784102505085681668) (lf 57731139051561) (lf 13423370312)) (node (lf 53328528744465) (lf 647239) (lf 508967238281003056) (lf 53328528744465))) (node (node (lf 4630683653) (lf 8560118005452542083208) (lf 6241869907) (lf 3260675)) (node (lf 11879587985) (lf 135802505322663) (lf 1876069) (lf 13422878792)) (node (lf 17593863929864) (lf 56630687899719) (lf 1080992018976014504) (lf 2080847)) (node (lf 11208532131) (lf 132506252353681) (lf 2007251) (lf 11208532131))) (node (node (lf 1122439) (lf 1062946280693858444) (lf 139103053766869) (lf 3277077)) (node (lf 1677893651) (lf 67074370387994) (lf 9003056068993060733092) (lf 1695900)) (node (lf 6107160603) (lf 114912455598217) (lf 1941613) (lf 17047617648)) (node (lf 125905692565667) (lf 14698569875) (lf 138554908639444) (lf 125905692565667))) (node (node (lf 79791760605869319544422404) (lf 62125695688745) (lf 140202833862871) (lf 3227973)) (node (lf 954846693886673028) (lf 869299194036617376) (lf 9076870067985174806694) (lf 16912924726)) (node (lf 4228128799) (lf 1925339) (lf 62129856929839) (lf 4228128799)) (node (lf 88858040197222780681601030) (lf 9003002018649834406036) (lf 1007707) (lf 88858040197222780681601030)))) (node (node (node (lf 1335429) (lf 468400752277372936) (lf 119311441764553) (lf 17114603713)) (node (lf 1433759) (lf 294932) (lf 7181475939) (lf 3244399)) (node (lf 118209782145171) (lf 112713432342661) (lf 7047028777) (lf 15435874371)) (node (lf 106113677910173) (lf 1695943) (lf 16175145169) (lf 106113677910173))) (node (node (lf 13221568645) (lf 7181033515) (lf 14832853203) (lf 3178761)) (node (lf 1543675923) (lf 9076626847213796245654) (lf 486445941139456068) (lf 15301927012)) (node (lf 88520954929289) (lf 127008023060679) (lf 8255283307) (lf 17047388244)) (node (lf 15235113123) (lf 8855446076609906933904) (lf 2023635) (lf 15235113123))) (node (node (lf 1122313) (lf 7449485359) (lf 139103322218653) (lf 3326231)) (node (lf 46730922074117) (lf 106115691372719) (lf 61029808365639) (lf 12886278184)) (node (lf 86871888846994) (lf 8560262142083443769540) (lf 139104127639781) (lf 86871888846994)) (node (lf 125905692565637) (lf 51132995624981) (lf 974903) (lf 125905692565637))) (node (node (lf 110512261111941) (lf 97318524526761) (lf 140202699579551) (lf 3293511)) (node (lf 47830433718291) (lf 811075) (lf 57731273498697) (lf 13423345736)) (node (lf 6375858207) (lf 7315529805) (lf 140203907735783) (lf 6375858207)) (node (lf 127004935774371) (lf 1761367) (lf 17114816747) (lf 127004935774371)))) (node (node (node (lf 1335443) (lf 128104447402149) (lf 123709622493337) (lf 16175079617)) (node (lf 3288473609) (lf 64875347238950) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 1253401) (lf 125908377247941) (lf 132506789404873) (lf 2080963)) (node (lf 106113677893777) (lf 53331750395977) (lf 974931) (lf 106113677893777))) (node (node (lf 11074183301) (lf 95669055742114) (lf 14967070875) (lf 3326221)) (node (lf 10403094675) (lf 106115288719513) (lf 130307766132963) (lf 2080903)) (node (lf 119309428007049) (lf 1646665) (lf 7449960491) (lf 16913268832)) (node (lf 55528088969251) (lf 5704933395) (lf 2056371) (lf 55528088969251))) (node (node (lf 40134925950981) (lf 11879702695) (lf 139103053652125) (lf 3211559)) (node (lf 86321931657363) (lf 140200686117023) (lf 4353927054535982366758) (lf 1573036)) (node (lf 121506840682637) (lf 8560262142083443769480) (lf 132507057823949) (lf 121506840682637)) (node (lf 30239321546787) (lf 50583239802900) (lf 17114783975) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 106114751766697) (lf 53332690051153) (lf 3244363)) (node (lf 47832446984211) (lf 1859779) (lf 62129454243881) (lf 14362869846)) (node (lf 12819095707) (lf 14832771277) (lf 9372026984762366017742) (lf 12819095707)) (node (lf 100617059360931) (lf 531476438915366934) (lf 16980599005) (lf 100617059360931)))) (node (node (node (lf 1089541) (lf 128104447385737) (lf 1008925627905540248) (lf 3187075)) (node (lf 5436219409) (lf 105015642841255) (lf 15772475619) (lf 12214255623)) (node (lf 18143619751945) (lf 8412634141899923931268) (lf 128108474212521) (lf 16913072200)) (node (lf 1335331) (lf 62128917192721) (lf 67078128943186) (lf 1335331))) (node (node (lf 73735) (lf 792728653582860428) (lf 1810525) (lf 3260687)) (node (lf 12013756563) (lf 516139) (lf 128108474179749) (lf 16912678936)) (node (lf 7969822186296669536392) (lf 468418346611146760) (lf 16846282987) (lf 17047519332)) (node (lf 55528088969221) (lf 14698586323) (lf 9224480056518695862450) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 12819226791) (lf 53332690034775) (lf 3178801)) (node (lf 117108525703317) (lf 12953575585) (lf 9076870068535266394278) (lf 16107536496)) (node (lf 990878240020267148) (lf 1794253) (lf 130307497500845) (lf 990878240020267148)) (node (lf 56628540153895) (lf 121510330785989) (lf 16577781943) (lf 56628540153895))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 53332622934096) (lf 3244383)) (node (lf 84023517546408279781031942) (lf 55531042054213) (lf 7584161893) (lf 16107700336)) (node (lf 14966841503) (lf 13758931085) (lf 62129856946225) (lf 14966841503)) (node (lf 8486285992611741450374) (lf 119311441649815) (lf 17114718399) (lf 8486285992611741450374))))) (node (node (node (node (lf 9518817198302440767492) (lf 26940786647049) (lf 9076798002144061472918) (lf 17114833121)) (node (lf 9961593105864873607174) (lf 12282388627) (lf 15101272273) (lf 3195245)) (node (lf 118208171548823) (lf 97926681079912863791333380) (lf 7584161865) (lf 14228676692)) (node (lf 1297054836638023696) (lf 778319) (lf 508967238012370992) (lf 1297054836638023696))) (node (node (lf 4630814725) (lf 8560118009301034123400) (lf 8255152219) (lf 3285391)) (node (lf 14027071633) (lf 7010591510958326464662) (lf 59930162520133) (lf 1695879)) (node (lf 88520954929301) (lf 98530627489893313900199942) (lf 1925227) (lf 2080975)) (node (lf 11476967587) (lf 8855446076609906966728) (lf 2007219) (lf 11476967587))) (node (node (lf 1237127) (lf 1433647) (lf 121510733455517) (lf 3211543)) (node (lf 46730922074131) (lf 1564735) (lf 9003074083391570215076) (lf 14228357204)) (node (lf 87421711769747) (lf 119310502109321) (lf 62129722712165) (lf 2081020)) (node (lf 95119098552453) (lf 8043744303020015894674) (lf 2023543) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 62125695639569) (lf 140202699612375) (lf 3211591)) (node (lf 1237015) (lf 565315) (lf 1908841) (lf 17047142454)) (node (lf 2080595991) (lf 1053962173398220994) (lf 62129856897071) (lf 2080595991)) (node (lf 88859811084653856798556166) (lf 9002984002601856041108) (lf 17114833147) (lf 88859811084653856798556166)))) (node (node (node (lf 1597573) (lf 468400752277356552) (lf 119311441764505) (lf 16980517089)) (node (lf 927837191354318982) (lf 1499191) (lf 6778806307) (lf 3285391)) (node (lf 118209782210711) (lf 125908377215173) (lf 132506789404901) (lf 2064451)) (node (lf 106113677910169) (lf 1827023) (lf 8892402629997261095088) (lf 106113677910169))) (node (node (lf 10000375941) (lf 96218878664867) (lf 14832853147) (lf 3211529)) (node (lf 5570224147) (lf 9076653869361651826838) (lf 486445941139456036) (lf 2064391)) (node (lf 119307817394327) (lf 7896134315035445444742) (lf 7315742763) (lf 125358687682646)) (node (lf 8338730055520019054755) (lf 1728595) (lf 2023603) (lf 8338730055520019054755))) (node (node (lf 22541129293829) (lf 4228243495) (lf 139103053717709) (lf 3178785)) (node (lf 5704458261) (lf 106115691372703) (lf 4353927054535982596166) (lf 117659019165736)) (node (lf 119857371898002) (lf 7969930299079227113608) (lf 130307900350637) (lf 119857371898002)) (node (lf 1026913085091496068) (lf 46734814781461) (lf 7986798679) (lf 1026913085091496068))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 8265145767599913156766) (lf 3342663)) (node (lf 30238650343447) (lf 1614019) (lf 57731273498665) (lf 1572943)) (node (lf 10805829783) (lf 6241755205) (lf 140203773485287) (lf 10805829783)) (node (lf 100617059377319) (lf 52232641470487) (lf 17114816731) (lf 100617059377319)))) (node (node (node (lf 1597587) (lf 97318121824393) (lf 119311307448473) (lf 139654890127584)) (node (lf 5435957257) (lf 64875347238934) (lf 15504023779) (lf 3219847)) (node (lf 18143619768341) (lf 125907840311429) (lf 132506789404841) (lf 117661166649416)) (node (lf 106113677861009) (lf 62128917192781) (lf 1007715) (lf 106113677861009))) (node (node (lf 13221666949) (lf 128654404575394) (lf 14698569883) (lf 3162383)) (node (lf 14161191059) (lf 101717107875993) (lf 128108474425541) (lf 92369177608216)) (node (lf 6789122479188201341064) (lf 44535120437257) (lf 4501501009324950700074) (lf 17047486560)) (node (lf 6778298403) (lf 6107619411) (lf 1859795) (lf 6778298403))) (node (node (lf 22541666230281) (lf 11745452199) (lf 9298167940976811344076) (lf 3227943)) (node (lf 117108257235091) (lf 140200551833775) (lf 131407277777063) (lf 1597612)) (node (lf 720662262378037388) (lf 876635) (lf 132507057823917) (lf 720662262378037388)) (node (lf 56627600613411) (lf 46734747664404) (lf 17114783959) (lf 56627600613411))) (node (node (lf 6198790635083801870468) (lf 97318390276241) (lf 53332690051105) (lf 3260747)) (node (lf 47832447049751) (lf 1613893) (lf 7047274569) (lf 15033958496)) (node (lf 14966579355) (lf 15906513101) (lf 8855513644349823500462) (lf 14966579355)) (node (lf 127005875298467) (lf 531472590289027094) (lf 1139548161054703836) (lf 127005875298467)))) (node (node (node (lf 1409359877) (lf 6789194545579406164104) (lf 1008925627771322520) (lf 3195139)) (node (lf 2951695242168969035784) (lf 105015642841239) (lf 15504007331) (lf 1572871)) (node (lf 17593863946260) (lf 8412670170696942895236) (lf 132506789159081) (lf 17047289928)) (node (lf 2617548835) (lf 123709085556937) (lf 2023669) (lf 2617548835))) (node (node (lf 188423) (lf 1062946280693907620) (lf 53332555817045) (lf 3293455)) (node (lf 14161240211) (lf 1007679) (lf 9003074085041039229124) (lf 17046896664)) (node (lf 7969822190145161576584) (lf 119310502125765) (lf 16040943787) (lf 16913317990)) (node (lf 6778298373) (lf 14295916691) (lf 16980549861) (lf 6778298373))) (node (node (lf 79790579942186610048679940) (lf 16040452263) (lf 53332690034719) (lf 3309873)) (node (lf 117108257235077) (lf 12953526449) (lf 8781695141208057757862) (lf 2064556)) (node (lf 990879889489035404) (lf 1925325) (lf 139104127393965) (lf 990879889489035404)) (node (lf 30239724199971) (lf 121510599237829) (lf 16577650871) (lf 30239724199971))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 53332622934048) (lf 3277151)) (node (lf 87421443301523) (lf 55530236715013) (lf 62129454227497) (lf 2064576)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 62129856716849) (lf 8191210140627843104918)) (node (lf 8486322024707295297670) (lf 9076798002144061571270) (lf 17114587327) (lf 8486322024707295297670))))) (node (node (node (node (lf 1106053) (lf 468400752277372964) (lf 9076798001593970114710) (lf 17114833089)) (node (lf 1302673) (lf 100067571941522) (lf 1859683) (lf 3342701)) (node (lf 118209782161559) (lf 117111747322053) (lf 7584161833) (lf 14362894422)) (node (lf 1297089471455674384) (lf 909391) (lf 508966138500743216) (lf 1297089471455674384))) (node (node (lf 10000343173) (lf 8560118009301034107016) (lf 4501428942933745877018) (lf 3326211)) (node (lf 14027202705) (lf 9076653869361651925158) (lf 55531981545509) (lf 14228185172)) (node (lf 84122774184073) (lf 98531217785703672605851654) (lf 7449976939) (lf 125358553464916)) (node (lf 12013838499) (lf 8265082710607389065360) (lf 2056439) (lf 12013838499))) (node (node (lf 1368199) (lf 3288719399) (lf 139103053766813) (lf 3227927)) (node (lf 5704425491) (lf 4228309039) (lf 9003074085041038983332) (lf 2064540)) (node (lf 120407194837147) (lf 128107668971721) (lf 62129722662989) (lf 120407194837147)) (node (lf 125905692598437) (lf 1744981) (lf 974951) (lf 125905692598437))) (node (node (lf 92919001325701) (lf 1369121227842846736) (lf 122610245099679) (lf 3227975)) (node (lf 17044108140563) (lf 581699) (lf 62129454243941) (lf 1572931)) (node (lf 4228112407) (lf 5436448837) (lf 13503521126143666798638) (lf 4228112407)) (node (lf 88859811120685952352403462) (lf 9003002017000365523092) (lf 16980599019) (lf 88859811120685952352403462)))) (node (node (node (lf 1204359) (lf 97318121824421) (lf 123709622509721) (lf 16980517057)) (node (lf 1187857) (lf 34638307581975) (lf 7181492323) (lf 3309935)) (node (lf 6715326495144419672198) (lf 117111478853765) (lf 128108608659657) (lf 2064579)) (node (lf 88521223381137) (lf 1958095) (lf 1007735) (lf 88521223381137))) (node (node (lf 11074117765) (lf 129204361732267) (lf 14967070931) (lf 3227913)) (node (lf 369309464572100627) (lf 9076653868811560468630) (lf 468429893160960036) (lf 2064519)) (node (lf 101715631349897) (lf 8486430125394151096454) (lf 7449960547) (lf 16913186902)) (node (lf 1351717) (lf 5839167571) (lf 2056419) (lf 1351717))) (node (node (lf 22541666164741) (lf 7449468967) (lf 121510330736797) (lf 3211553)) (node (lf 5704425477) (lf 140200686117047) (lf 4353927054535982596134) (lf 16912810024)) (node (lf 86322065875085) (lf 8560226109437932765320) (lf 139104127639725) (lf 86322065875085)) (node (lf 1368103) (lf 51132995510293) (lf 7986798647) (lf 1368103))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 9371954918371161129118) (lf 3162443)) (node (lf 47832447000599) (lf 1630403) (lf 7584161895) (lf 1695936)) (node (lf 12819112095) (lf 7315497029) (lf 140203773485231) (lf 12819112095)) (node (lf 127005338443943) (lf 52232641372183) (lf 1144052860663447770) (lf 127005338443943)))) (node (node (node (lf 1597603) (lf 101716168335497) (lf 123709622395033) (lf 139654084690112)) (node (lf 3288604689) (lf 64874877337622) (lf 15772459235) (lf 1278087)) (node (lf 13745439023113) (lf 125908377182341) (lf 128108608430249) (lf 125357748158536)) (node (lf 123708011454617) (lf 62128917192777) (lf 1007699) (lf 123708011454617))) (node (node (lf 13221798021) (lf 128654538793122) (lf 16846119067) (lf 3211535)) (node (lf 10403111059) (lf 106115288604825) (lf 130307497681093) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 468418346611163204) (lf 16040960235) (lf 131956697071716)) (node (lf 2751766533) (lf 5839151123) (lf 1859763) (lf 2751766533))) (node (node (lf 40133852274697) (lf 12819226795) (lf 9298167940976811278492) (lf 3309863)) (node (lf 117108525670547) (lf 140200551833759) (lf 131407143297191) (lf 13423181896)) (node (lf 990879889489084564) (lf 12175328519692063703106) (lf 139104127590605) (lf 990879889489084564)) (node (lf 30239724216359) (lf 50583239688212) (lf 17114783927) (lf 30239724216359))) (node (node (lf 7379382255801213173892) (lf 132503030833321) (lf 53332689952801) (lf 3342667)) (node (lf 84022336846697872777953286) (lf 46734412161093) (lf 7047274537) (lf 15302393956)) (node (lf 12819095703) (lf 14832738501) (lf 9372026984762365821102) (lf 12819095703)) (node (lf 127005875364007) (lf 531476438915268630) (lf 17114816735) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 8560118009301034123428) (lf 1794139) (lf 3227907)) (node (lf 11879456905) (lf 100617327796375) (lf 15772442787) (lf 1572999)) (node (lf 13745371906056) (lf 8412670172895966150788) (lf 1080992019110461640) (lf 2064463)) (node (lf 6644080675) (lf 123709085524113) (lf 2056437) (lf 6644080675))) (node (node (lf 319495) (lf 1062946280693907596) (lf 53332555767885) (lf 3326223)) (node (lf 7748434236364146507923) (lf 1007659) (lf 9003074085041039229092) (lf 1573020)) (node (lf 7969822190145161560200) (lf 110514274869385) (lf 15772442795) (lf 17047535718)) (node (lf 95119098552483) (lf 14698602707) (lf 16980549845) (lf 95119098552483))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715651750) (lf 53332690001951) (lf 3350935)) (node (lf 117108525670533) (lf 12953526433) (lf 9076843046387410583718) (lf 2080940)) (node (lf 1302559) (lf 1794243) (lf 1957999) (lf 1302559)) (node (lf 56628540137507) (lf 9003002018649834406084) (lf 2056315) (lf 56628540137507))) (node (node (lf 95118293049477) (lf 132503030800529) (lf 53332622835744) (lf 3318163)) (node (lf 100615582834835) (lf 55531042086981) (lf 7047258185) (lf 2080960)) (node (lf 1318945) (lf 8707854109071898083468) (lf 62129722499121) (lf 1318945)) (node (lf 1384489) (lf 8191327264458147414166) (lf 140204578824415) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 468396903785332744) (lf 123709622509781) (lf 17114734785)) (node (lf 1433745) (lf 303125) (lf 6913040483) (lf 3211631)) (node (lf 100615985488019) (lf 125907840344261) (lf 62129453998121) (lf 15302418532)) (node (lf 88521357631641) (lf 1712335) (lf 16175194345) (lf 88521357631641))) (node (node (lf 11074084997) (lf 1400875) (lf 14967087323) (lf 3350935)) (node (lf 7674638256168252833928) (lf 9076653869361651925142) (lf 59930162274341) (lf 14362402902)) (node (lf 119307280507029) (lf 98531217821735768159698950) (lf 7315742819) (lf 16913170516)) (node (lf 11476983971) (lf 8855446076609906966672) (lf 2023651) (lf 11476983971))) (node (node (lf 1630343) (lf 4228259887) (lf 139103322218709) (lf 3277079)) (node (lf 1677893637) (lf 4228309023) (lf 1892455) (lf 2080924)) (node (lf 120407060603027) (lf 128107668906121) (lf 1639370194860933196) (lf 120407060603027)) (node (lf 125905424130181) (lf 51132995625029) (lf 974935) (lf 125905424130181))) (node (node (lf 110511187370117) (lf 1369155862660497424) (lf 140202699612319) (lf 3260743)) (node (lf 30238247673875) (lf 680003) (lf 7047274597) (lf 1597632)) (node (lf 6375596055) (lf 6241787981) (lf 13503516619794991923246) (lf 6375596055)) (node (lf 100616656707747) (lf 9003002018649834291348) (lf 16980599003) (lf 100616656707747)))) (node (node (node (lf 1335431) (lf 92919941079177) (lf 119311441666201) (lf 16980385985)) (node (lf 2214731785) (lf 65425170161703) (lf 6913024035) (lf 3252619)) (node (lf 7895918115861830975622) (lf 125907571875973) (lf 128108608659625) (lf 2080835)) (node (lf 106113677893785) (lf 1712209) (lf 974947) (lf 106113677893785))) (node (node (lf 13221601413) (lf 129204227498147) (lf 16846151899) (lf 3326217)) (node (lf 10134659219) (lf 106115288719529) (lf 486445941139210276) (lf 2080775)) (node (lf 119309428072601) (lf 8486466157489704943750) (lf 8255299691) (lf 17047404630)) (node (lf 2751766563) (lf 6107603027) (lf 2056403) (lf 2751766563))) (node (node (lf 40133852209157) (lf 7449600047) (lf 139103053717661) (lf 3326241)) (node (lf 10182981044251920580612) (lf 140200686117039) (lf 4353900032388126785574) (lf 17047027752)) (node (lf 121506572230797) (lf 8560262138234951729288) (lf 139104396091621) (lf 121506572230797)) (node (lf 25841275035683) (lf 50583239802948) (lf 7986667575) (lf 25841275035683))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 1843297) (lf 3195211)) (node (lf 30238650327059) (lf 1728707) (lf 62129454243913) (lf 14228652116)) (node (lf 10671579287) (lf 7315628109) (lf 140203773452463) (lf 10671579287)) (node (lf 127005875314855) (lf 531476438915366982) (lf 16980599021) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 97318121808009) (lf 1008925627905638600) (lf 3162371)) (node (lf 5436088337) (lf 101717107859607) (lf 15369789603) (lf 1409159)) (node (lf 18143619768329) (lf 7822338331541218279556) (lf 132506789388457) (lf 131954818023496)) (node (lf 8265006124671624741008) (lf 53331750363153) (lf 811091) (lf 8265006124671624741008))) (node (node (lf 7231862348606289805445) (lf 95119232770189) (lf 9224371956933029675162) (lf 3244303)) (node (lf 12013723795) (lf 101717040758936) (lf 130307766132933) (lf 12886147096)) (node (lf 7969822190145161576596) (lf 468418346611163144) (lf 15906726059) (lf 16913301604)) (node (lf 6778331173) (lf 14430150867) (lf 1728691) (lf 6778331173))) (node (node (lf 40134926016521) (lf 16040452267) (lf 1826911) (lf 3326247)) (node (lf 86321931657349) (lf 12953575601) (lf 9076870068535266394310) (lf 14228488276)) (node (lf 990879889489084556) (lf 1679555) (lf 139104127590573) (lf 990879889489084556)) (node (lf 56628003282983) (lf 119311307530437) (lf 16577781975) (lf 56628003282983))) (node (node (lf 147339658502148) (lf 106114751766673) (lf 53332555735073) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 55530505183301) (lf 57731273269289) (lf 15436611686)) (node (lf 14966579351) (lf 15906480325) (lf 1974385) (lf 14966579351)) (node (lf 6715398561535624495238) (lf 119311441748167) (lf 17114718431) (lf 6715398561535624495238)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 6376104027) (lf 3252619)) (node (lf 14026940553) (lf 105015642742935) (lf 8634112179769926238370) (lf 1597575)) (node (lf 17593863946248) (lf 1630279) (lf 1080992019110232232) (lf 2064591)) (node (lf 441375855776923683) (lf 132505178546321) (lf 2007267) (lf 441375855776923683))) (node (node (lf 581639) (lf 1062944631225090188) (lf 139103322218715) (lf 3178773)) (node (lf 1220629) (lf 1007643) (lf 8707908163813707907236) (lf 1597596)) (node (lf 1269787) (lf 128107668906183) (lf 9224444023324234498218) (lf 16913399920)) (node (lf 125905424130211) (lf 14430134419) (lf 16443547861) (lf 125905424130211))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 12913148743045081579550) (lf 3178821)) (node (lf 702645114753925252) (lf 12953460897) (lf 9076870068535266164902) (lf 12886392886)) (node (lf 2214846487) (lf 1925315) (lf 62129856929895) (lf 2214846487)) (node (lf 56628540203047) (lf 8117540287063797563540) (lf 1007723) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 8855301943827497287824) (lf 53332488618016) (lf 3228003)) (node (lf 118207768879251) (lf 55531042021381) (lf 7047258153) (lf 13422362691)) (node (lf 53328528793625) (lf 663631) (lf 508967238281003088) (lf 53328528793625)) (node (lf 26940786663461) (lf 9076798002144061571222) (lf 9408965512754617893054) (lf 26940786663461))))))
set_option maxRecDepth 524288 in
private def p2477452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8218ec2eb063920fe1d683ce907b200c37a483b8b2e0f2c25644bf838a124c25f479d854e0a94080879c907307ac15248378852109c1fd483585960b24045478184f21e02419c2d305aa022a418c105027520be1d6832107e520b603580a6905704fc0a944c5898a167c25f4829875a0fca413c3950b091f2e03487ca904b01bc11147bd8b36167c3de43b3876611641f7482380f606340ad46178d22185c00146618d1e1982410c0cb0305207e076811c903b01c4111481b8b36167c28684d68c5b1a3c31648198ba215a426b4789855e1e2240bc40108060ef423648158b7a113c33ac3e507be0edc20c43558cea0d5227dc1b709f6082a409c5410be520462d483dc901f113c1f0480d854e08541564397888210da12cc397066d05b615482a704b205b21f3c0cb02410f7e1ef85a107cd202e1d682f907a52026038834e900f123424787508ffb01243fe480581d6039c30f4803836e0a22400c39506711ffe22b84048ffb073410447c9836e1ce20bac1e702e91e8607685cf0525196613b826b01150996132865901050b7e2f187230e221d4c39c80bf0bde1e8436386fd05be0a223a9c5ef0bc61c8c2f2871101c21ca43a987a10d6216bc2d6859d0622130c1f287fd0f921b723fec0d50d8d18d631a80828fcb156c3f247fb83de0a923fcc3ad07a11fde28584bc8feb0e5423f47f382120aa23f6c5c90dc519c633883548fc3041420047df839a08123d9c0b50fbd1dde256859707a51d2617c83d48b4b0bcc1ea43a980b20482070c5e30e221c8c3d085e50b5a16743f6874901c21bf42f783a9035a0b7c3bb873887530a2405f80cb0dba1aec03f818f02b50b7e0d681b70dba1b3c03f82710481055e2e2873c824f16b42ce8519097903862f187110e461fb40ab872f078a1ac438d81270e7a0cb427982df01c21bf216fc5e30e221c8c3d085550752121c39c41278bde178c38d87ed02ae1cbc2ce87110e4617943a486fd0c1a1d0428183c50f4216b43078733072a1f84070831f066a0bcc17c873909860b7c0d683cb051103862f1871b0e221c8c2f287490c1a1d043078733072a049c0c485a508ae1ecc23e815501c202fc3f8c1ad051116962d785a507f61014081841a824f179c2f185af0b4a11b41fd84050836049c09580ff029605523f0c5e30e4617942d685a50fc20cd418f84dd09ae096c2ba47e18b5a167417982f90fc11fbe28784bc8973032c1e943a98bc61c4439187a10a82155439c82f909510b7e39186dd00fe0ea41be82f309720f4c12080bf05be056a1d4c3a9010e02943aa47ed8bc61b1a0abc5e30d8e17bc2f187ed017e0eb42e385dd0b5a16742cc82890ee606b417981568fdb17c42f785e30e221c8c3d086fd0dba01fc0ad82df031e090435d87eb835a1fa606582888fcf04a410d47e189761ce20abc4a509861ce2070c71102fa02fc35880e10d76036406b80d10e52005c0ab86dc8fb3079c15241578b3a1c44391860d0e821f8430787330f4216b42d2807f047e09040d3825f04e21b3c14481b70e7212f426182f3060e0f5438d851f08ee1f62070c59d0e22179439187490f4202fc2d6811105121b7403f823f02ae0904058827104d61b3c11a81b700121ce407086738622130a311c3550c4619ca3f0c5ad0b3a138c27c87e08fcb01fc12047e383aa0b1414847e1897a1ce23efc16f02951f7602c811c8fb70c3c26047d98b060cd42ae831f09c11f5e3e081c7044212f4260837700520c5a3eac507072a0cda3e9c10505511f4624985d70652143426e47cf807600f414a47cd89d6076410247c788821f1a3e5c1c7044118fe00180cf0c2e1a4431f47c98392070400b47c787720f923e2c49306161f0e28684c08f8316fc0e3831509811efe080808a8a7314e42dc426f84de022a3dec1ef09b919b606d83e280cf019c186834e8c33186433683548f77041419484008f73121c25547b78d26186a3dac32f0a2a0caa3d9c173086211b23d8c3ad07e11e9e13887a68f5f0c2c25d47ad8b5a17ca3d5c329080919be33783548f53175415347a7837a086a3d2c0d9089e16f41db83e08f47104c06c81348f4317942f383628f3f088c0d082248f3b07ac045479b876e174c20047998aae12f2333c68b0ccd1e5e19485d70801135626a85fe8f2b16fc18584c08f271dd437a479183ce0a04154478f85960b823c6c01705d60bb41a7478b8b920a423c4c1eb0f0b1e1416487878b560aaa0b6c16d01151e1616482a28f0709b40f582228f0309b4045477f8ba60ffa3bec32909b91dee0e28519043d1de620980d302711dde18384c28e071c0c00b4775890e139c2564773875a0f4a3b8c6030de51dbe2b1855f0edb020c1aa86350d2619ba0bac2a5055205d4087476b85e60f8a1ebc5b307ae13023b4c3b708011d9e249850f09b11d960b780b502191d8e22785f28ec30764266475f876e0fea3aec049023d017e041805f0c661a44314475b8b9a0a523acc07b048118f633586278106189c31e41fb834e07ea3a6c5cd0e991d5e2a984bc8eab090411e81a30469187e00180830c361a4c31a461d8006187c30e47538882112c1b1475180060d5430e868f0ce1189600186270c49196631986910cb11d3e28981ef04450d7e1af80168e9b0764148474b81da0fca3a4c44508a20d8a3a3c1df0ac613323a2c30b07b9) (ReplayFast.packedGroup 6 0xa240db81af036a06b437d86db0aee1c7438586ab08de222440384a50c2608a41218491033a0d5430c86250cbe0ec418184b8833b124438c87370a4615840ce85810b0622ec2a0838f060e01fc1be42438c4e216c2ef83548453032c252880711120a240db8737035e06d40d6871d0e161aac2c6858f0b22171c2e284b90e5a1cec17987c309221c6418182430a1a0ca432f881b098a18642ae8541045214ca3e1c8c30c95090e2e385c50f861cb439d81ad0fbe1f420cec6c50bd6090c356871f0e3a177c2b0819d0b020eac1d685410e5a118c21b81450cb21d6404547c38b2217141e9873b05e6124c3e148c38c7a1c12460c2c70525224644588910a8a18ea072c0c301ca046a45fc6870acd22f62a28543094e0d5431283b101860f4a45dc71f002a002c00980169133226439486050ddd22e62e387b0916f06c425548b582fe059408d4899913222ce35d88b18c0a1ada00ec205003a0822457c059040d22b621d847a9157123c267445b88b611ea454c6050c1e1cca3b8c7710df90e161bf83850b05229e17782f10b7122961bf838308f912961c9843d0b0a0db41ea449184c201641ca8209049a160a0cec261111222841e988a3094a1664130819d092112960268023041506760e7819d04091246248852d0a4e1602248c2610c3219c432f84910b0616041ca84a3060512461308563049a1244252820491470f441b583d291430b9c17183d29133032c0708898913f226c37e889d8c021be244dc6050c1a1d0244cc289036e225c30286d1112a1bd244bc6dd0e7222562ab85bb0be5216e282888910b6220431a86210c96186c33280590fba0e5419c8337076203a417a8327112a16623dbc3ad07621edc07c464b8c6618d432f861b07620f441e9836b060506163258184912b123431d485b85ce216a449c1b1091620ec2cc4891911612bc17e863a8f5b1eb4261488f8a8a19c2446c66b064d222e2a18489095522261d7843b07a1221e183850d097522162f285490be5220e0bf811a8e8b1bb43a2470780161c1a440c03b0072047243dc87b080121fe2a2858490fb02bc087487b82160e2c1fd487985e612b243bc0c5019a1d4243ac2f9095921ce21d843d06a921c618f833490df1884332832490db17340ec84eb090e133a433c50110bf0be43bb480780a60604090480580b2141c10547d7809a081a3c1c3b107a11d1600a801300161a3a388c3fd080217dc2d984d68e1b0e4c3b64707802a004c341470580b21f52381c1d503a21f1a31ec3810c7a0c9a380c4c1097a0ddc18b46e78ba215ac26b46d38b3a16bc1f04215839a0a540718135042a04da35fc56b093214fa354c271056a0b82353c5bf092a16e2352c5bf0e891a8e0ab81f30cf91a8603180a68d3f12242cc469d8916166234bc5bf09851a562d185b707c9136e26d85a709bd1a4e2e78866802f1ab400b468f8d3a1a3a348c6a50e051a2e353868a8d071a54341467f8d5219fa33ec6b10cf919be34b866e8cbb1a8432e43978bce0e5a1c4c3890f050d8e351836285db011c17641fb808a07ea197c389065d0cae1c4832a865b0e24196432787020c9a192c38106490c8e1c08322864f0b94193432585ca0c92191c2e506450d8e34f8362802b00541b1400b80160d8a009c01306c5005e38680168d1f1b9c00b468b8e0a005a341c6bf002d19fe38380168cfb1c4400b466f8da6005a32ec701002d0d761ae801685db0bb400b42ef85de005a1abc357002d0bae175801685e30bc400b46578cba195a327c65d0c9d192632e86488c631974318462f8cba18ba041c67d010519a633e866880071a2c00144918d1e1242329c68f0ca5191634786448ccb1a3c332463b8d2619ba30dc6930c3518de34986828c671a4431944918cfe1242041c63b010518ce31980828c4318dc04140038c42000a3cec2b30f391f1e01d88048f8b002c3eb47b985d2201a02fc03900bd1ed615a885e8e8f17343a344bf8a1e12fa1cbc3b9072d019e209806689cf139c3dc478385da1ed22b9c2af0f05079601e81e483c300f40f040f5807603d20f1c03d03c5124617484908acb0e142b2430385c60c0a2b3c3850acd117e1c1845e86030b8c180405d80720172030c03900c1016e01c805a864f00fc1934325807e0c92191c03f064503e601d80f881ef00ec07b446d8b7e1f121d2c5bd0f8d0c5e175831680e701040394075808201d21c3c38707490e9e1c383a687470e1c1d1410f8086043a086c043021907ee12981fa83f301140fc438d871a15ca0fbc04503ed0e2e1c5846c87870bbc1e1431985d60c6218dc2eb063515c61c685708aeb0e342ba449f85e2127a235c38b08d50cbe176832e86570bb4195432d85da0cb23b2c0430ec921ae24384cc90d3175c19484d690cf0eb407683f090130ca440446398c72020a3dbc0030f6e190a432c0ed0529218e2d3859b0985186e30d800290c3018c10d485f80d61e9a42ec1d9040d216e174859890b308bc11d41ab892e06aa26ac4d50559215e2ed810b054d215602180450d62175415648439086082a429c83b079d214618f87d4909f115c23c464b8c96020a426c0830306192e31986910c95212e2a981c50989100e179883e87fb0ff42d484029093175c1948402908f032c1e8484581c6210e02481348c731a2c31c48418732098c2c142b7856e)) (q (ReplayFast.packedGroup 6 0x31430d423f8382256c11f467383821564339495b8a96256a4aec55b0a9a00524adc5590029256618680dd07c5096602b825892af155c2f385f292ab16cc2d083b9098612f428c8316917b032c13e88bd0511030e0618782900b24942f942fb8a0a0164402820709ca12bc325826105f6079630d865103c9249e27e82f9124d254e03e824081f318e432380f88bdb229c1af835d0bd9252e0da81af0c392516317866a92870ac4153491b8b9a076414a491789f2160a482c2b500d604ca468c05311f50b9e17388d08f77015412c40af8b3e02ba13ac27512091ede17387b68edf176c3dd4385870a1dba468c59711a123c645289168e1b0b8c4a1437f86fe1c321c1c38311e1187e01e861e84db0abc13640af8b6602ba482c50b120921ee171891a8e23174438847b780761eda3e5c5db10f505b649f816c8f8b1f2c3e247bb881e1eea360c50f0d81009e157802689e3098427848e78b76239a483c50d120d1eb62dd87ac90b3152c42c477d84e61df2497c519125d24f62ea893c8fc3176c3f047f789261fda443c493110d18f601f863c8d471a8c3f647078bb61c1a488c5db128922162a7891090eb16ec442477191521dc235fc5e90d7d1b9e24c86e68713011c1c4432f808e0cba196c047065921660e088588a571c8c005894a89d30ebc1d886250cd60d54191852a813f121c274887480e7027c039495186160f8a277c39509de0cd24a7c3210e35252e3918015002619f2499c5a70b3612f2498c1ef0bb2234a430c279126114e62ab8240802317640f782810fb2004424d82c9076e14e4270477d83862182136c5150bb207bc194877d09ba09e4136894a867f101419f83fe8efb07bc28a89330ef91f2e28c87ca926716d42d381ef0a2a24ca4a6c0dd1029234e28788d2917b06cc45e494b8b6a215a013c57303d609b44a5802704390cae023832a9297021c03a857290af20d442b808a9293027403a8220815f0f741f08033015e0bc20bac49b03d21362008c01102e9251e18c83e4928b0efc084840492870bdc17d8750805300a410d49418506043a49fc043008a0aa249ec1eb05a60a9249dc21d004e088a0bac28102e91f6614087d8927316cc1f2488191020fca497c069061e0d3205ac0b5125d24ce49982a5044601bc41a493785020a0c347493586520d3a499c041008a088a272c48709ca12aa498c06f044924be0b7810e925b036420983de804b04dc012813a8fe70a041764787800e00440e5409d843a027411045398a7215d2383c2830fe51b0624981c7037e0bb426e44df8d821c1a151c78705450f062eb85150652137a058c3c1016210da06fc0130016037a47cc8f9052924ae49482890042246a494c1b701820a22493c3d30b2e12a245ec4a7117a0ebc1e9485b8912216a492c5af07c90aae15a827904da20d404581010555248e07e8778924304142ed840b0ed11efe2ec87be923f0f8448ec0bf0511246e30b865f0601246615981010275245e123847f08f602640b48620922b0aa42db877e922706cc30e49118a16243e249890d8b7612ea484c1911211242e05f83d481f703ec09949098312022a483c4930fa2096c43449058926154c0e284bf097a0904481c02f0b7e0de418b49018122024c2c248ff82fa046a3d7c5bf0f5d23f644083ee91f7060408f461f83aa074430f48f98402047247bc1ad098123d614a84cf01c60c7c20048658b9a2192388c3290e2123ce24284a88193047406180c90c35206e40d811e91e3117422c876c91df06dc25744f189e223ba29bc2390a6e08d2477c5630b0503d605480f491db13bc190833691d716cc2d387e091d30a042ec81f30559239e2f985ad097923961ca847c821b10041fd8177015e043240bc44f102505e61fe8401102e16dc0bc885691c70c8426848d991b212ea447c543111d238607183fc91bf036c1f180290271237622083e08e1b0e6438648db863e0fd243bc43b087a21da46cc035062d235e1ca85070b050dd61ba84c491ab07040e4835e91a7124c26e4003852a0a4400181650c8e03da468c591075a0ec426788cf8c36198c191427d83760a22137c27d04dd23361ee83e100660c623dfc2b1106a0a9415381f50f7d232e140828305d523262df830b0982167c2d983e284b7096c0fb48c782120efc3cb452d8a5a16623b7c5850b020e641c9876e918b0b1c16286208eb309dc3ac48c387620f4a45bc15f02ce11ea45ac24d04920812451c4890951228607588c091331f740af83a89103165c267485b8ce2122c30e481b851a0822252c4a505c1196e17f81b90eed099e32d82668fbf025409047d582fe03ac08f47cf85c2215c32c47a9859a1ea23e1c115040d1eae17382e3079d1c0e3e786988c97122c45b45958926143425e4561910222843b6453381561b3436486050d9d14c62eb87aa8a57157c26544a58eb220d2121c2910e060a4a0cec4970985058e2ca85df0bc2228c1aa40ab913202ac28281628157226405581638e7e039637d86070e8502ae44c86b90e4e1c7438586ab01960a240da81af09222224055817f116a0f9c072811b040618740b184a50ce2177c16085310a561602055c0cb051206d40d781b70922201c444871d0e161aac0ce82610406192c310811d0faa187405580e9114618f42e2824289231bec114c7310c121d0a0cec6c50196) (ReplayFast.packedGroup 6 0x14007868e80c7011c03186ef131e01e4008807303de17e41e040638b921b7c039898f008e170c0f786ef00f2145419484dd0b6a215403186bc80f301cc2c886e90e461bd4287849311ed018e03981ef0022170c28a8329078213742b785b509360ab4084810b05e2022c031807901620284052834d00662602058c0cb00e61fc410f4047802202c40238672829315242614047816200443e585c9016200442fe85c300e6004405881490b920f840f782cd008e0abc15182a501c6010c08587810c0e19d2373c5b503de137449d87f28ceb1c542c782e10c0a05f438c87370e7e046c3fa80bf050e10e443c869487c3143c24987c107c217f630286e087c307bc16682af09be0a920a4c0b10022171c034c6050e59011e0f783b708121ef446383290a2a0f0402383fb09ba1b9c23185fd0b6a126c4538069001504fe1f0833b07c902c600886fb113a01cc00886fb0de6170c2e286f70b921b7c2e386f1076e178c2de88150dea07bc088858f0b1a1c5c37483950a06225c2f985410b0a12a42bf84ab04be0bcc2ae81ad0cea1b442ad854d0e8a118c21b80b10bfe04fc0b881490586053416082270471225e22786bc902b143c24987c109be16e238bc3b708120ca41e085f707f51c5638a873509fa1c5a38ac50309f21c5226fc1ef0fe6234a1fcc3c509be110a136c1eb011500463a180110e5203843f686fd00e6055c2e3872f0d6209b438d8591108e1c8c21c889680231d0c03987ed0dfa0abc2e3872f02ae07bc2e180110b5a16c42f282a50552257430682c907f215d427040118dfa18342e3872f0d62055c3f680730dfa09b438d85c3022207bc15787070b7a252439c84fd0e66163c3a083950d8e113c4be85f30a8212a425582f3035a205410d80dd009219f419b831f002123de2dd88f692570efc2dc47f385061fca06fc327066901ce03986cf01be1814366407381be01cc304860f8c1e1d0a44dc6050d89213e21c88468f97181439846738b8a17c6302873a80e701cc1e281110b22211c057c439015501ce05780730bc61c9c05780730bc61b1433980af00e6178c06f87310be21d7e303873e8ce702bc03985e90bd6178c2d7859d0b5a0c4445d844307ca037406a80170ce61b6a039c0af00e6037c302872686230c54188836305f7004c00a82ea80e702bc06f807305f61cc4303873f0d8a17c639b84ff036e171c39683b70b921b842e2873b0b1e170c2bb8803017e12b425586db05e60db42f887190a4201643828207063e073437384dd0886167c1f245f185e606dc1db86ad0d561c2c2e1833108120ca449587970ebe231c1ef819908ae118c21c844306be11ec03e817d0f66054a039c0af01be01cc36282fb8c0a037a039c5bf0b92171c2e281110b86181439886e10e761cb4166849300e60edc2dc87190c0e0a0c140873f002e0e5418a80dd07ca10e4221856b109e17fa057c729015e1d0c2ce85c70e5e0edc2c787530be20b7c39c83e5036e13fc43c40af81be1d0c44d87cb0e7206dc2e187ed02ae171c39780af0e3616f438786af0b92200c06082fb0d8d1f2e36e86c7089e2252057c5bd076e02bc20483290b72231c3e58281088225fc33e491f892e16e240cc3110ab2131206fc0df0dfa180c37d40df81be1bf437786c90df6032c2f1883d0b22211c21c88950da10d3e288881886930c341ef40df81be1bea039c3b70b7e0c2c286840906520d3c1a4895900e5037e36480df102f171437b40df8dfa037c48f85e30dea1ba444f81b70d361b942e485bd1006030435e82fb902e0bea48fc493022217242e385bd0bc6170c37886df076e16e414082830d1e0c544a686bc8d4b1424282871681bf1b242e286f70b921bf44c78409076e04442e183290f2e1d7c23180df0b7a178c2e186f50dbe06dc48f844b0e8a15ac24c84e1053a16e206fc32908120edc2de830b0d4a14341f1844b089e1b9c06f498f8b8e1bc2023c043008e1002022c043008a0a8a4c6c493038a13020fbc1a103ed262e2b484d89313112c3a2498788fe107c22f4757838a124c3ab4985889e17cc4bf83dd0ab60c624aec0e105be17c436987288ddb0edc352426d8dda09b23c0c6ed0f01256e376895c926b1bb44ad423f8dda08fa252c6ed09490aae37682aa81bf1bb406f48578dda215a0bcc6ed02f1242637689088f7f1bb43df426f8dda09ba3e7c6ed0f9d002e376800a80271bb400946598dda196200ac6ed002920d6376883490671bb4419479d8dda1e720b6c6ed02d9022e376808a8613124c2a987ae80d301a4184893493071534295498182a6056c215814a862715640e4831309891ef628a83290f792526287894892ff0f7401983e092fb1bb43c082d702160a8a4a4c4930d821f144a4442f885e16e24bdc2dd05b20a9a352c4090d4925e61b08441088525de18583de86cf11ec1b3847c88871c9c362844d088622ea26fc44f0882112c26f40af893616cc19484090f2e1d7c3e58043084e02ba47bc591019612e414482f311ed1c8e17c84b88e3f199419146ed8dda1c8c38f49758c4a19aa4b9c18f0d5125c617984ae92df187c14a47238c0a1c8a4b6c94b0ce125ae245819e834f069c0fb4969836e082a4b3c0fd055118b602e862d0c41254e0e1895292cb06dc103496381520a524b0c0e705291d2e1d6874a92bf163c14847ab8f56))) (q (q (ReplayFast.packedGroup 6 0xde432a41a784a6069a33ac4930ce915562dd85548217141410440438086042c04547f185e61fc23fdc0e302691fc621c883e8fa7176c3e9410780b2082205ec107028602f23f6c06b02791f2e270831f07e51f1617282e909951ef62ec87fa8f4b008c1ea402f805e0c5a07cc03b01f11e1602c85090415155622885548187032c44480c312d91e0e2ad87448aab15542f947798aae239a3a4c1cd0092087a399c2fd07a91c5621e839308fd1c4624a84bc8de711441b7c55b0be50dae1b5836e8db306f40f4821e829312540a446d58b7a0ee446e419b8336078a365c0cd04f91afe06288c28d63071449946a789ee0c8447e46a5861e1312351c3ad076203da339c0c50f0509be0e8826e8cdb076427a84d10eb60c7c470466983b221aa02ec01d00b9195601783188c1f25c41d2460392ea0c922fac2fd107e0dbe1b784ae8be3137426b81a104b5153e04a854e8b87027c39c458f8ef2036c176458d8b7a03644074565888226221e1c4330785153e04c847c89bf16fc4a844d58b6e1fcc3f044d38d0e15921fbc1bd043609a4139808a87030014032838104d2070c1c4c1eb04350e0603280d706ce04cc0c3808a86cf01ac0c6813284db011413682a2869f11442954333807600fc1fa404180820e22160c98102e2054a137c0a90c7d08c6066861c83e719a432a415788f60d9c21d863a814b0e0443740a187161012023c1b705f212b401288670912122c43b402585f2214c3a440118b8a004401285f102ad009640b80118b920044050834f0dc1004605080250b8600440f7804708c2029408282b3081a2452052c025014218240f9404781420094304898e8023028402380250b8e00442e186b30d960414230840d07fa1dfc2db85af09aa180c16686fa8143172405280a10dc1089e0248132814b029405080250022089c0f78231059a0abc15181050d7108c605086fa844f028402386cc814b02842e3872c8143172405080250c0a1b7a050c0250c0a029402380250b8e171400885c3131e041411382d504620acc0f78707055216d42d185b705021dbc05882c106661bbc379868f0dd21bd4002801900ca0be4419826f011a1be41ca80a08667138c4c5871485830414205892111be0bb2058c5a30b6a07bc05884de8463011c3644227814a263c08280470f321b22052c025002222c2050c33506720c9c4a2805a808f02842e486e1004a011c16682270142171c2e1872d020a250c2d882270b8e011c0508025059a0ac4022872d0b8604144a185b70ede0294170825f0546073430386a5046208140db87368463011c0128607044e171c05082cd0562011439685c3020a250c2db876f0d4a0294170825f054607342d185b50b2208c43938205041206b414383d305e6130c260854109a617fc23486590db2161419986d48463102c1fb42278142004435c40a1804a1814023c0110142263c023840d0d6d011e37d898f0142004435b840f0dd2102c3778227008e1bd2113c98f0142004435b840f0dd2102c37786f3004a16ec24985e30b921b7c2c8858d0b86227c1ca860f0be610e41e883cf0fea11e405f82f302fa115c35e84c30a9e111422887450ad61afc2ff822703460b0c11882c1046e20aa050c0a10df5153e2b782d30bfd0286050834f8c060092050c6fb01421bd427f81f30a9e1bbc1a786e905f219ca1a7c6f301421bd40db84ff03e6171c37885c90dbe0414012858f065221244758457069e1be440180bf0ce612ac1e6847b08f205f42be88428a9f171c37887a50d7902862a7898f0de600940f985c90dbe17d437480a10df6172436f8105113e16ec2c883950c1e17cc21c83d10fea11e405f817d08ae04d41fe804910a1183e2ab86d08beb041428687108a9f07cc01285c90b8e170c37886df0dde0fde1db83f70b7e124c082892107fe1fcc2fa85b887ef16fc33641f380221ada012c7ed00221aec35885c70e5e041401286fd014b0ac40c581f50f09009600886bb0b8e1cbc3f681050d62170c37e82b1004a1b3c0f787230f321c1c1548835050201ac48280a50cf9009600886bb0b8e1cbc012840f0e36102c39487bd00221aec2e3872f0fda170c37e82b1004a102c394840f0e3610343a1849303e60fdc3a041f381c207ca1fbc5090e66004435d85c70e5e1fb408285c3072a1a9c17986dd0e8603842dd8557098607040e4867d02f30a0c49540258fda004435d85c70e5e1bf408282b1004a04dc30780110d76171c39787ed020a170c15881790fe60aa435180d10d8d07ce249850b0b76153c14081f30b720fdc26e454f89261ac42a788850b761d4c3fb80350cfa232c49547bd808e1ce23ccc2b303de0a8a336c3150cd91c8e0f782aa8e2f17ac23185fe8d2f0c540e486968d4f164419c83d3009202fc099418b8326062c0454047836e011a33ac5bb038a1e62339c5910b1e0f4c14384ac84df09bc3a745fd8ade018a2a4c93f10661e721f0c6a706210e26036808a8163143c3e240a58062086a023c58f05f2140425640118022011c304801108de01ce3b8874280c713841c484d8808f1bec00886030df9004600885c500c617c403185c90b8e011c0088073014a1b84008860500c502960f782cd055e0a8c07180430c0a1c9c065872d12fa23fc17040638b8a018c37b40a18bc61bea031c6fb0b92018c36f4079801a) (ReplayFast.packedGroup 6 0x112622487308c171844398441188221cc2223c4470e611826305873086f71824398437586f60dd2300c6010df91c762eb832909b910062df81c508011bae39086eb0c0a1c7247bc27b103923ce23f847b01320e0a475c6a50de6260a3f3c0fd130109ce139826901151d3e0c581eb0fce1e221b1c3630e9d0b0600380d700fa0b02464c28312cd1f6e28c87da8fdb064c3f6425184a207da40ec2b510390f5e2df830b11920f5c1f248e9892616e207fc32901fd1e5e204879691cf214401448e18b7a17ca37bc79d0ded237e0c5813a868f0abc0f3821b043a0d1c28e88dd8936176414085b8827304e4196892091b306dc47782f3123a0e9246ac2f311dd04fe09f82f311e613721b1c36300d61e72398c7710e61234e15a82d785ae1e04465c101054522ae15987bc8f9b0acc0f782208c5b0404045409183b2004414a874d02ca1f344b28247012218b2353c5d90559001600286a68f9700143e5412b800a04aa29bc0050a6d0bae00282ea90a300144284723800a1c8a0c5c00503151e0600287808bdb00142f644a5800a1292155c0050555215e0028856914f001448448a5800a232a41ac00511a91efe00287be8fc300144534659800a1962178c00505e10d76002835c8f1b00143c6435f800a0d7a177c00505dd0d5e00283568f3b001441a46f7800a1e72045c0050115131e19188aa873f10241fd40a18bb61f84082840d01410d3628d839f069906a626381a88a77131c29d416b82d61bda200c4010ded088611086f686c70d8c37b433f898e0cfa277c4c709dd05d60ba86f68a03140437b47bd8f7a1bda443c9310ded19d633a86f68db31b6437b45f18be21bda391c7230ded1d9e3b386f6816302c437b46e78dce1bda3abc7570ded1e663cc86f6905720ac37b480990121bda031c0630ded0c2618486f69107252437b45318a621bda3b7c76f0ded0f061e086f690d3234c37b46c18d821bda13ac2750ded217643486f690ab243c37b483191d21bda408c9070ded1fde3fb86f68f7f1efc37b47fd910e1bda2cac5950ded12fe25f86f688db11b437b47d18fa21bda3cbc7970ded07d60fa86f683db07b437b41e983d21bda194c3290ded15be2b786f68ad715ac37b449b89361bda0f7c1ef0ded17462e886f68baf175c37b450f8a1e1bda28ac5150ded17662ec86f68a1b143437b45118a221bda0fdc4c703f507e626381f8871b131c1c644e189c21bda26dc4db0ded136626c86f689bb137437b44d789ae1bda2b8c4c70ae115a62b486f6893f131c24f449989321bda249c4930ded0cbe263832e8a3b131c28e432d898e0cb23a7c74f0ded142e28586f68a3f131c28f46ad840a0244103427d8c0a19f20f9c05910b901e619281f303c5003e063827c801b03ac441400580f2003c002800d0cfa181435647ef887225da353c071020a1a9c3c4818a8f970ac4170825f0cb2040409987fd05451cf60e484c28e770e6413185848def1cec37b873c8257062c09587888f0721d42df87cb112a0c44492476380e20ad411246f78c0a1bda353c40f10611a962de87628a6f1964045807b0a6e1d62301c07d10a9163e185844f12590fc606c815a833b24d40ce43ef87e20fbc07486028a270604029847f0132082a028c5090b8e076419086a7114a0ecc268845d091e12344af8295049e03c40284103820604d2110c0710a2a0882210c4210b31100624987ee827301c420582b30bb6041449087910b1e04e21c8c5190d490d8e28986e70f790c1613082630c7103fe1df80ff0801014612c876d0c6a0e4430d8051066d03de14a829102ca03da17dc59b10210bae186830505f5032606486d084030d8c00a800b00260bac17783dc833708040cd469380ae05a6131820880ab015447d40c98a9a1e0a052c0ed075a0fcc34982950f4207440ec81d502d2029419280530192198a463c8a112dd041e27b81069187098c130876c90b7157c42d48b98ab2152c00945fd8af21f3227ec3ad11720fbc078860287ef079c1fb402585f213f43bb80c5019a21bc012416b83da17f2087c16b021d22c61638167101d22962e3832109e6133a388c54b0e2122762d885fe912f07140a447ff88ae0fd22a8c3110aa11c263ff88e48dff038c40744ef85ca0b8c37f84ef0e1122160dd891290df10f421d83cd10dd21e60da82888b4b10e42d2433f880a0cfc196434d80de0d32266c4ed099914ee29d8257071921261b1801310911cce21e873290ef17543ec486f8cd212b2017c379005d21ae46c84bc90cf0a4414981df03ba1f1a2a8c5510975216e24684ca90ab03740ad4853807e00e419b434981b60d22428c03505d514f64ad85f2835314f40d4849e878702ec1e1484980160054453481782be0a4a33ac50f0ce913a61d684e88cdb173433647ab819a1eaa275c5cd09d515262ea85489013145440447cb8b76205a2c8c5e312b913a62c884e88a03171c3e540478a02011a0abc8a502ad1a9e2e586a68f9f16f44c24045808a1f3a334c2e910b513ae275866887ef003c1fb454985661522391c5d90e451b9e2d586e69013103c404484380220a52419c35912a902f614180bc814b00fc05243d78b7e0f5a058c5ab01611d5e28587569057143c4c643098a160c2240bc44512ad20560c98904901f004414941498b76052238bc5d30e2d19561e2897884a7)) (q (ReplayFast.packedGroup 6 0xd741af865d056611ac09d80e304260a6430382cd0baa1ea41c6889c8423019c13d8063027215cc0c582b304f2246407187810f3e088c32e868b039a04ea033c06302720cbc13d857303160acc209806712321e343c0879e8403018c01582b304220a6c002851b05420d24209892306c60804177867d055200aa100c063000a0cbc209834b0566248c1ce839b0f3a120417d87d9054a0d7c1ae85a3040109e6159827885df0acc16685d50fb20a941af835d06ae0bbc2d1820107c6181406c845486c70acc491851900560bcc4288363059a21da1b1c063005606b43ba873886931c9c302872885430cbc01a803103861b5c2098349054218541a58371074d0a6e015806305360d8c21f81c7085910fe01580630d2206fc216c51d0c0e1ca21b1c2b3050603f43d487288537018c015827b05360d8c33e86070a3a0714337436380c600ac0de81bf0a3a181c36e429b80c600ac0e3851d0c0e0a6a150c195082204f213dc0fd01a6084a13cc78911bd084e1598789031604ca107c02b0566083c035879d054504ee19084f30b8a220206dc29f05c100ae01580db03d6062c1598279027601ac10980a084f3036c0f5818b0566040414f878105c108a60c582b30c2a18b409b40db8566234c398821b016701ac050c79d05c100ae0158085915208a2015c12b010a0acc1b1802b0f0209e446981010a9220e40f382130266105c06d8298805709ec0318363065a04ac04282b305c21e7416582cd00d611bc10d822503ce0a7c150851d02661d4c2dd802b0fc202cc2dc84b109661eb40698417087e0282015c03300561a841d1837306e21eb213dc36300c604ac04282b304f6236c303860d0f3a0b2c035821b044a079c14f82a10a2e1624099882d00560a6419684170b8217b4059891101420d8424f842c86c701c4095808505660d8c3c0827911a604042a481e7055604ca1b1c07102560acc170821b0f3a0b3414f81e7102a0aae43a86c68533034c33e4085856602140b5821b0e620a64170416b82d609c410cc6050db505ae13886dc810b16ac042821305550216035879d05661cc41704063856617640f7872300c6086c032806b0f7e1e742da879902020414045816b0ded018e39182b300c601ac10c86e70f7d018e04288ab059a018c154c1bd0db9018e0f782b3010a1f4c45582cd0bb20aa407e8667010e1c8c1b180630537070c36e406386be0bc42ba8062810b199c0c98085056616dc1418281053604143cc8133059a00c43f9835d01410a6e14082830b6a199c0c980870e460d8c0f785d90566018c48482cd053615d4099803106bd242633381930e460acc17046678e46176415987bf0f3a16d43cc8101020a022c0b582e1031e1b1a203c407076e174c33343d78a320f5a483c3bb05dd241624d81e90e3923fe07888fd9296188247dc097109a11ea46dc2b504f60b82334c59901e219a23edc1c70fb5025e04b847a8b1b073414688db09b50fd6038841302790de606983bb000e113c0c7858d07e20f940aa841306f2051c1fa8318812f025c23c48f783160b82476c6230cf5231e0da80c70511131e07680eb0c421ebc33284c6918b0a4c14880e703a2186a461c2fd0ea122f60ff85849123075427f82050faf091c3c541b983721f5a0b4c05302d121164b2884505290d3e222834e8c231804308488f8a321e5241cc5db0f3a20e442b436781fa03441b380bd01151bde10586f690eb035c068867c84170a04141867c8097098c025820a906f07343e9443f8bb610fc21383bd106e1014082841a8ccf11841fd4387810e0e1a037c06f043d198630087408aab199c33d43f58ea621d42aa8012873f175c1db839e876b0c043308670809f0c841ca88ed07e60fd402783b508ba187431046eb8aba135a048c6eb012101463758050860b1bac18248738dd6223a437c6eb11850586375816090cf1bac463485b8dd621ba3a8c6eb0ea11546375855081871bac06140f98dd603e2334c6eb0cd12136375884c89d31bac274484b8dd622f2132c6eb04c91c36375870c902f1bac439461f8dd6187a0b1c6eb02c51fb637588c4830b1bac0c242438dd6090a3b6c6eb0ed91f1e37588908ac31bac2b046198dd61862311c6eb0c4518ee375863a86ab1bac1aa46278dd6189a31cc6eb0c7118d6375863481071bac04146338dd618ca338c6eb0ce1188637586208f731bac3dc47af8dd61f1a02fc6eb00bd10be228807f085d10d644381ef0e0e0caa02bc395066a0ce402b863c885f05640ad87b312f510b6216842e886710cc21a85b88f07117c33bc6eb0cf219dc332863b0646216a3a7c50d09261eba1cfc329073d13f62e784fc8aa31734433416182c22132012c6eb004913de0b08816808f1bac02341f389ee07ca1acc3590aa11cc615a874e86c70ad41b14693889e1e0a1f8c18f07e1141e28386928e43146c47b4615856a1fb207fc40f01fd001615880048c27145c425434988260d22300c60d0c0111be2378612882f11bc20b441b88de106a0cbc46f032d1156237845488a711bc229441988de1062308c46f0c290e1e2378386874f11bc1d343a388de0e8a1c5c46f071511ae237846a887f10fc3984195832a1cc2203c4070e6110362068730882b1054398448189021cc21d0c3a10e61120e2418730873b0e74398446188c21cc21cdc39b0e61) (q (ReplayFast.packedGroup 6 0x7cc02c826702c6200401181de85370764432426789ea076401d8381048e03ac13383230cc619ac30d8627009a007c3ef4267848e03ac01d81f3020e058e04a82870751041e041826680330ce400c870b0d5613d41b881d902d217240b189610eb6041c0f980eb04c223f200cc4f506e207640b48577053607f42e485bb0716058c3e281950662041c0f984850a3e09840d687010032077a0b1c4f503b205a42e489610f8a0654268875b091e00fc1c0832301d609840b1438b888e0e2c1c686ed073722a4378438d865a1c4c203871a871715dc0fe833103e6147c0d6877902510ce619c82ef85de1cfa19cc60911521be214dc37106720a6a1c4c6630cd6186c313801f100d0a6e275829a8673076427a85c9071225843ad87c5032a13440b4803b01da03ac247838104c218840ef8665009a0c8c103839500460ce21c4c4eb0e6e22a437a4381820e00744674377822a044c00f881b048e1eba1b8c8b30d710d9e00f89630c7d037e1ca80de86c7033432d434d920e0d2614185b88163018c0584347912a04a21a2c5530251076e16281db0f150c7622385f284931614124857e85f7145c35841c58a3207143b142f18c0a1be2177c60b0df507060e0812885af0e6431a400b802a002c00982ec855b126c17842ab8b9a23d2154c1c5025102c605887bc854f1cf409442a1886a07bc44141df83b217343b0875b091e1eba027c3210f76172c43280ed03ba077c027427190fa0ab20b1c6650c41054630086050d8e0a9c1f486050e82004438786af000a1aec454828b03fa13b40a887390dba121c007829f051206b40d982a10e52222412e873309d216640b185df0cae19c438f812282a304a43a982af04e207140a842a7855e18143a080050d761b1c0948271053e0a240d682a70ea605462ab88950a72054425242a78c0a1b1c00286bb0e5e1d042768129053e0a240d680110e1e1abc39c8487001e06cc1508729075a16640b182bf0c4a03a405642a18c0a1ce413887e50b7a113c15085410bde12a447582f307720f741d2834701ba035433e42a1889e16f42f989530b5e0b7c0df8946853f02fc06582870e521a4c2de844f0e7213943ba854105e6201214dc6f50e6a183439b429988fe107c23e427d88760f3a13dc3cf07620ebc3a842798ea6112444a405b9202016a0dfc5bd0b5e17942f382eb07c9036e0df80da84d30024473422987ca08a41ef425d9096032c49342338f760992114c3b70831086622c84fc836313fc2e481d909d621b44b083230cc6231430d824f03620a5435684c6842f10c40b9c17308d5084e2768384842314bc296420f8ce6186c3d587a50511017602e810a841b1bfc09942018afe092413241ff82fe116a0cdc19b0ca618820f1c541096e12d4375857e83c312a445184870acd069612581e2803f006c00f82068133160404c857e834703b442141a18c86098c0ff863501ee03cc14a41958b9213d43b0413d8a1222ba059c7530165018e0f7851500c504ee1b683690671026604c8264825304a436e412b8502247a094c2190da1048e26584cf049a0782087c5151209036e24b888e816716ec47440a18182187a04fc5cf11020ecc26780f10f71019e2db85a907760edc08782a6806b05bc21b4029806a00a2031c2af05961e743c0882480630ddc2f9402d80620acc2ed81050f22001435e86d1005a0e043474031800a1bc2016c28305661f4c1df81eb06cd00ae1348388800b00ac00282170566083c09480b2800b00ac03182b301b604e40168005020a176c3e98707065a084c13c82a30f2216dc2028031081a0b341ae838a805b00ac016827901fa048c03380310275019e091802d04f203f4159802b027a063c03381c70d05019e03380db00c600ac0d6809f0e42181c050409f805a1854159813d031e08a4015827901fa048c428809f00c60cbc06d81390f02088c28e834b074e0d6c1ab81c311360b242b8823304b9048e04f802d00c60cbc06d82b302721e041118067078a00ac00481a3034a06fc095851b024608a430a82c9127a09742b8835b063a0e9c1a5412381b60acc09c8781005606f4016827902460682095c02b037e068c033802d04f2038c06d82b302721e0411184e300c617140d6851d0c0e161c095813d017e06544a78828832b1cac42f87128257062c16c825c8143170c38d409f813e00ac0de837b0db9027e015802d0566065409e803104f203f4031832f01b604e43c08067035a2144345812b0cfe027c32e834b073a0282095c067005600c407e80e301b60acc09c87810446018c2e28519105e1972016c2b3025600b407e821305061ea4155412b805606f409580db056604e43c081a185c20b3436e402d8256036c15981390f02088c03383c500c600ac09d80a1038e00b41a284170742147209dc27d002d036e159802b041a036c14f81eb11ed00b601686a081b7079c10980db059a21d416686c681b70acc01581eb031608341704067840204ec03380db0d2203f410980d10d85036e10080670ae6062c0158063056600d4018802d042608a408081050f02022c19786a10906105c1a682a080cf04ec2b9818b00560acc0338031042604043c080db044504ee01582b303420b5c3cf41398596232a033c02b00ce0834469406780ce0844208857303160acc11181cd0f1e09ec03181390d16) (ReplayFast.packedGroup 6 0x18821f1c8d110cd0f7e37e86bb000a1b3a1eec49d045e14fa1b4c8b7118109ee44584af0eee12b42a2885b091609ea17dc3610bca0da2094c2fb025107160e28128805700ac094427984f204a214fc29f02510dbe1b7812887a31a5c09443c991d604a2139c27302510b061608128877710bc09443b1880204a21d0c82b02510e7625f812887371b64094438d8d2604a2184c30902510e2e301812887131f2c09443818fca04a213ac27502510dee29b812886ef0fdc0944371917204a21b4c53d02510d9e44b8128867f1c44094433b8c2604a219cc67502510c7637981288627206409442f18eae04a2177c7cf02510ba6189812885cb216409442d78efa04a211fc23f02510b1e41a8128808b011409442b78eb204a2155c6a9025109de32c812884d71ed40944267904604a2126c7a70251091e3bd812880f701ec094422d845a04a211bc237025108ae1158128848309ac094422f845e04a211ec54d025108ee2a5812880fb01f409442398eaa04a2104c23d025101fe03f81288407156409441c98ab604a20e1c23b025106f61208128833b070c0944195837a04a20b1c1c90251055e13b8128811f25cc0944053849a093c3c54051847204a201fc6df005a1b22011c6190d02151a00ec01903b213d42e4828b0fc61d3438182c700ba0a6c0298111011e01a40ab86050046014421d843d0ebe076414d874d058e0a2c38182950fc6157c0b1803f0eda11f400e85070f05014616380690ce611fc303873f0af60e64102894b0fd9008e02e8053011e055c2e484f503b20a6c14587030d8a1c9c0ca871900a2008c205872c832b06542098022832b03640ec829501e21d340c787e305161c0c163811100d20a6c07187a300920824103841305161c0c422894b0e6e1fbc47840238e5a1c9c2e981d9052a038c06c83b700460aac243873682af023c02e86fb0bc61af427a81d90b921f8c14587030e9a0b1c029811100d20a6c1618295003215740ab84570bfe227c2e986f100a20fb41f586e910da1bd400e858f0e2a1bba0b1c55f06fd055e2e487e303b21d34163805d00a613d41458703022201a437d86bd011e178c47d8157087204a444a883c82af172427a81d905360a54071828b0e06006405f81570dde058c35284130daa03220abc47d08760f24108815706fe134a0b1c6ef0b9213d40ec829b065a1ba402886f10816058a047c08f0d8d027e3fc888907a21a8c32386450c7219e422f8096811f07643a1874d0dfa014c08885c909ea0a6c02e82c705161c0c14a87e30032180403487410abe04a404780e10e2a00fc15d8599090e123c39c8895087211fc10782d6803b157c0ec829b0e9a0b1c1458703052a1f8c0ca83b3013e21bc00e41958abe13241f6859908fa17841bf408f8252063c08885c90e5216f422780d906f2180c349867d0e7206641b3880280a7014c3a1805d03b2014c35d85c9052a03b44b084f505361d34163828b0e061f8c00c866102d21fb431c867b011e080c049408f83b205a414d857b072a0652029c0530d6e181435c4069909a023c04a820880a701742e481d9052a03b427a829b01c61d34161828b0e061f8c00c855d033a115c03485d30e2e17fc2d6859d0b5e178c3bf8405067e1bec18f832d0676181c267886d066210242cb848f048e099c029804d098d099e090820706ee06b40b484c10e69091e089811708e602ac1e8820708a61c940d6837480d301a4378419d80ba17240ec896109ea0a6c3a682c305161c0c14a87e30032091c37d860704ce067214dc2e505d2133a0cec4f500ba17240ec829505161c0c3f18019033a1cfa133c6fb03b213d4145817d022e082412f81fd056d091e0ec8605113e1b940b487ed033a080e08b894b040d06760ec816908fa23942bd8195803a131a02ec0850dfa1dc41bd86fa807f0ebc351864906a9006600c805d007e1034336846100e500fe02e819509ea07640ce82090406098413182070e9a17243e284d10eb600fc0b288fe833b0124275832f00ba00640948203033a091c37d86f50dd2155c2dd8753082a17cc18e843909021bbc201834a848f0174042420387361cb20cec1d909ea1724471419580ba0bbc0d0805d0c11058e377879b0df904ee0ce8128820f1cb438c86ed0e4d024e4c3847c80bb065424784f50e9a07643ad8165007617243e28019022201740d68205020e0c14323809301ee02a4144409382ca00ec078813a80bb03940948163032a123c24284f50e9a07643ad81650076172426887c5003204440d0805d01e204ec04982048277091c13186210c3a007c43c405d89ea07f402e825f048e098c313866b06460cc41ca851f0afe150412084bd12061312049c195091a13d43a681d90eb6059401d85c909a213ac00c8111012603c402e824704c6080c313866b0d0a0c8c1ca857f0276151a02ec8d70b060c8c1cc866b0c5e0172049c1b5032a123424784f50e9a07643ad803b0b9213ac3e280190222186c04941a183421d02072c60101c9041e10286ad048e041a0d0c2f10e7d024e2e48093048e06820efc5570251058e275873709d61bd430281628127235c10485810b06024c1b4805d0a8e18dc315416389d61ce2011c40b076e174c3b484df065900660ec84f50eb60dc42e487c5053600642688961007603ac0ca848f0e9a0e0412383890646))))) (q (q (q (ReplayFast.packedGroup 6 0x51e0a3842c80c717fc031431d8ad6018a187c46700c50bee2b6806285a30b4403142cf859e018a169c2d300c50b5616a806285df118c03142e388d2018a16fc56f00c50b36166806285b317ec03142cb8ad2018a164c5f900c50b062fb8062856f181403142ad8ba2018a153c5eb00c50a862f48062853f174c031428f8baa018a13ec5e300c506162038184812306dc048427986660fba134c59709d102962e780a484cf0a3c2c6423184620a82128c5031001093617183b484870ebc13e423f86c208fa036c1c100d902c615780b0804f001401341bf892a06fa094c345025104e61588138838f071c1c84231805a221c108c3e90655082e2de844b06dd00f62df835b06b100ee01d803d10861a620fbc2110ed907d624784cc83e3067401b415b82b610b20e5c3410b1506fe11d83d0834f09441c381f682e3069c29f4137888a10b2084c1f509b1036618782a6818f09cc0ce8050816b0edc20484de8107004445884f711c901a606c842c80c71d0c031810880cf0aa4236406387ee1d0403184f90e7213b428286cf06721d0a031c6c700c6019c35d83f70e8202d43a18289035a01a4367870f0d5e1bf40b58381018e020c0908739026e16941a34121801a0a24007825d109606cc0f080bd0f5e017e02f811c817b060448083e68107018c03386bb07ee1d0405a8743051206b403486cf0dfa05ac1c080c7001a1abc39480bd0d4a1ce42a0800f03c2020c06fc18112020482041c08304ca209a05ac2870169031e2f285e70a5502d603386bb01961ca421680c1018e02fc38786af0e86113c2de80bd0e72037c2d780b507ca198c179861b091612b206fc0bd0e7216f435283c90a82183a05ac0670d760fdc216874101961d0c14f87290b7a113c05f85af0b2206fc1f284190e360bcc1f480de80d3019c35d806307ee1d04008870f0d5e231c03980b500d2187421c8171019610b439482870e8602f414f87391122222c45081aa82e3200c39c874301c31d4c1a340b58022030407388f9051101ce0d781d105121f0c421406980ce1aec03188c70e1e1abc30e80690e52019c35d8063118e004438786af00e6144c3f6824280e710b40db8739017a1d0a034c8c70022032c3f4880711f2090c16287ae80cf02d4394807302e2018c03386cf0e8603840e58739068e10e433986010e820444008870f0d5e10b41a78523003a1f8c1b488fb035619144a5806905120744118406980d203dc35687150705072e3a18073016a1ca40b8806300ce1b3c300874100221c3c35781b70d96200c14a888b018a216c3f1834b038b0da430e81ab8d1218842b3884082e31d0c03386cf0a0a198205ac0670d9e02d439c81b70e8616f414480bf0dfa10b42278379031e0fc41c5867d00fe0bec29583a50daa104c129406780ce1d0a0a8c30f1011019e033877081ff103c2eb80fe811f01ac1064067811e1ca40338739016b1d0c05e842c811f1d0c03387390ea616ec1e28151085a02d418e808f031e05ac16081c5062d0546216874300ce1ce409bc753068e0d9c1a740678dfa10b41fb81a109f2019c39481510e360be44008049026d05462168071026f063c15a8063011e0b0c3c5820d039a093443a40678e86184415a85bd094210b4227837901b2063c04783f102aa0fd40b88253074a052a031c74300ce1b3c371813703960abc0a885d903de145403182a502d61b9a09bc1370e721c6c03980670d9e1b8c38786af035607bc0e582af000a0f7c1fb81a102d60974216872903e210641db8707041616c42f282df0bce14ac2ec83ba841716f437180670d9e07bc1e488dd0cfa09a406e83a483e316f42c882ef07720f220e5c61100e504de2dd813703571bf40a8c0670d9e0544371413780ce1b3c37185d9110e0cac1f4802d05420abc37e410991521bf205ec753089e0d1a05ac61104f101b60f8822b0355019e21686e30e8602d437e818f0562019c39486010e82141438786af0ee202f439c81b7008e0a2438d80bf07121e74165806d00f61f9c09940bd8e52063c15880e10c021d04282834708720d3c05e81ad02c60704163820b10ea03f41c48133026e0b2416580490082081c41b8416817b077c0c782b702921e74179890b071102d6371842d0e86019c39486bb019602ac21c834f0fd20f540d681b705e6052439c40678c021d0428286fd0b7a113c13386bb017a0e3405a8739114e0b7416c81b700ce0a241f2829f05e617640fa88ef054a15042d886a4817b02fc16f8289068e1f2205ac44f0716082c35d85bd0c021d040fe838d02b6055439c807b036e1e74144829f016a20c4353867d120e072c0fa80bd06f502d62ec80b502121ecc156843284cf063c06c82670f3a0e22216c6bd0d8a181436341e180a6160412287d68107099431980830132161432f868d072607820f1c2f310e2078a11fc22f047d107e1a287f683c30c040f04415876e1e5a208c16b038903fe28a8071021e03fc3c6440d916e187a10cc2190ea1101e31e87051099100e2ef869e8803164c2f088c309590d2e44981d1057a25aa14dc459115904b6096834a852b00642fe84e682d305a43d7404d8c0e0fda01cc4f503b2172414d88b5040e1ab401c804d098e0a521c3c3870b1504ee0e0813a8373059c22f41b189fe06c40ec81b887ef18043a143ed845a022a1f5c61d02fe) (ReplayFast.packedGroup 6 0x1b941c586cb004a1ba4038848709f21b2c372869b00c2016c1d684030b32178415d829301e201de3a88401050e1cca02dc4f9090e1d1c37486b70dca1a6c378840f00b605f409a80e305260aec0b085990732025443f826880c3121c0d981dd033e0ae4148405b8e2a121c3a38269080616642f082bb0cee1d4414980ef06fe024a029c1fd0d361b9435b86cb004a1ba428a82ad00e2014c05f834f0332043c0ba839b0de2157412f84fd0ff211c448b40538d6e07f434d86e509f20e2c36580250dd21454038805b02fa018403c821f04be09cc0ae80770de20eb4201809b00a6076c2c1847509f9026e27c884d0732245c2c2855d0ace151426d8687063e0ecc31d407983fa1a6c37284f90d6e0e2c36580250dd206b40ce8289111620ec07f80c510b61bc41b485f504321a740ed85e1109a0dfc3e38095117e245a030c17d03fa1a6c37284f90d6e0e2c36580250dd2073410a88430522103c0af82c505761bc442683ad01e20e6404a84030d3a16142a2821880b707f434d86e509f21adc1c586cb004a1ba438a806100b606b40ce8289111603fc062885b0de20da423f829b0432076c1bf40618d6e07f434d86e507161b2c01286e900e2097c139815d030e01841498843058a0aec03b86f1075a20a434e807880ef103c08140618d6e0e2c38a869b0dca1b2c01286e901c604d420786f1075a0a6c078840304320d540ed86310c5e189c1bf807700c2026a02dc1fd07161c5428a80710d9615dc34d81c9043e0734421829101c60aec02d86f1075a0a6c334405b881e0ca41a880a30269009627c82f9004a1afc12182510366221430b88730c52016a01bc2010b0900a603e819d005200da048c6c906e61bec13e80910b7a0d1c2f98541019213fc46c409186e6024404b86ee8147028c1d34097836e1fa2048c6fb00ba0dcc27f86b704fa024437783470b7a01a42f98541019223541d2409181221a6c0db84ff06c60044144883b0806031437286b7012e216c1e784a30b32100415e896b03a6009417e85e10ce2199419283550c920a2c37480f70b421dbc37880f5105103de13e86b7012e1504147828b09fe0d8c34d81b7004a1ba400886e50be6227c21c83590a860a24339883b04f6128c2cc8401057a17844b587c7039a074c3218499063a138419486f10a0203d645b80f4812f13fc1b1869b036e009437480110dca139c32584af0956200c17e83cd0796164c24480c50f561d44331864d064a0ecc3788105081e0ca41fe8457084a050423d80971041024604884ff06c61a6c0db86df1006031442d883b079e004437284a30b3214a41a58400812313fc1b1869b036e1b7c40180c510b620ec1e782fd004a024437480110dca192c255820f0c3a12142448643043203dc37881cd03aa0da438e81ab0a221be2098c12f0262056c1ed80368503121424382ad0b71027e45b809e83f30a944a082a282730dcc27c81a08203040409c81f90502250a1c8c2a7054222ea1c6c55d00c50b4e14781eb05a50e2e2e385c9007d0e1e24c832902a10dee16f8062811f0b0c047831a86e70dcc39b437982d60abc1704373856e1bd21b3c17d0322062408d80e304d902be06583c50222201c0da81af0c4218740578672839307241b340c7801208d406340a58196029402c881e86830d0403f815a869b064404542d385a60a9200fc07b0115000e27a81d912c6007c1a68323099e123c001434d8cd6192407b430d87b20c5445283e0844312540e083d1069a0b1a0d8c0ed0e5a0edc071870b0d561c640d8879683270374186869482af01641284151855a0c74150817109c1035e06e83f902b5034616682b101a2064c0ab82e081a31efc1408283002e035c3ce818f000a1b34026873f01f60e22033c6cd0e321cdc0a880670a320342033c4930d9a1c6428c871d0e5a171c35c80670e4e1bec05882210dc10546366871902a21cb40f786e103d207b40e6837300e21bec15a818b1086038c1c3813286e707bc37081cd03461ae20a8c7370a320dcc0a880fe84431d2c18f82ad09b903ee28187190a0a1b3427c873709da124c271837b0e3a1cb406886b90b8e1bec05886e101da0ab44348767063e0c7441483f308861c9c1d585bf08da0c2c1f280d50d81034603883790df60ab415a818b103a08843c086c101a203ea1bdc5030e32141436684f90e6e0dec20886fa870f035c1c1c0d1002d0dee27685050d9a140c38c84f90e6e138c1b9c6b903de1b840f481cd0926210c07180ed0e5a2174194837b002e1f6c0e3892f0b4214d41b9853107030bbc45d437b877e0b04298437983da0ab416f876686ef1b3400c86e086370b44167808a82ef0ab42d682a70542002c26b403582ee00d20acc009050904962cf859b09b900ce080812506ed00c6129815900660c6c18c85bd0061006e010801b04a10dbe06a80dd0d1d0d6619983588187032c061828881231a6c36f86cb012106560ca819d0d1d0d9e03f81bc86b304dc3a2434f81ae0344347415382a610b20acc159085905560aa842c830f061c2164189831210b203dc07b085901f603e842c81af035c21640dd81ba10b20c8c191085906360c6842c831f063c2164347889e10b2068c0d10859035606a842c80ff01fc2164341889a10b2199c451085905360a6842c829f053c2164145828a10b20a1c1430859)) (q (ReplayFast.packedGroup 6 0x5f40c48191011609b416981eb01c60a0c08d811f002e02fc024802880270dcc019805300ba010435c8025009a04e439f870b0d56003c0238013072a017c060804b0366186c328804310860694407404381d6010a025c6ab0e160e5402f80c10022003c445806f1086203c02a81cd04960b0c02587f511ca0a641b588b10ed9012e05f86ab02fe04640258627066e023c446406f872a03ac07681150226094414c809305ee23b202fc00f05120034021811d1086203c02a824b0335010e0d980ed01ce221430d86790cc6024c1938117066d004e36687190a2a01bc421880f039a092c04c801302360604021401387f205ac05f80c10096047c0248223043e0e6c16e819d002e0d040aa81470025012e1fc870b0d5605f40c0817f0682056c0aa8635117601f40a3861b0332005a023c03300a60dcc02086b900ba003c012804d02721cfc366816b0e161aac1e284870e8e011c198804f0a3a1cb41db805f035a06cc143804b03021ebc08e87491085017e14f8331065a0e5400787750512222c060806110860774386861d00be0a62030c0e302261c22023c4870e8e003c02381b3012a0304442806100bf060402f4095809606043d7804280c3003c0d982870097046c07387af0c3a037c1cc829910e5011e007801109ce1dd414480610a8a030443d4041804a00cc0298373031e01a402386cd09fe010437082cd071101060198053004a01a402386cd06e6013439f81b709fe063c1a081110e161aac1e2805d05120a5415680410a421c6400d804b0586025c42181cd01320fe445d815b02aa0514153809481330ab424c831d09b1025e14680a902ca081406783050c81012e3c5826f101d010603480470d9a00440db804d0e7e0a5415684ff0512063c1a0870b0d560f142098845008207340e881d501121cb4025808f07f222ec369815b02aa051404ac07b086202461bd808a811f0ab41508499063a1384031831f0ffd012e0db888b0222038c05480f3026a18fc0248021009613ec477884d0c6a15142be82990c750226156839f06520b0417784e1093222ea020c2c305a20b3c40780410ff5011e0c78005056a0aac04786e08067009402e837300a61aac3858727009a1cfc02386b90196025c36680330dc20b34157836706f1011e1b9802500a6013409c818f010e1b340db8047059a24741c44047804a0dcc02e8053009a04e439f87270022021c36681b711160d8c38586ab0dc2200c14a80c51076216c13d82fd0112150425185990bba011c20e834b0ea102260db888b0022192c0f081c4808f017401280530e161c9c1b9804d0272021c36686e106c6200c06281b70d56216c03880bf0e7e0a540238719031e024445d808900fe097c16d827702a613ec0b7822681230ab41ad831d070e114c031817302a902260128053010e063c45d807f02a606f43c382390112052a043c18f000a0ad415586e105860c6c3c5806b039a083413582d7070501c6161831b0f16203c046840c80df038c07684150e5901960c4834c80bf1fb42a8405b809a1cfa029c2b70049010e006805e807f0ab41de82ef06521012018c187028a0552012c6fb113e0dcc02e8031007e121c08886fb004a1bbc2de84f90dca1a6c13e809103fa0d1c2f9854101921394254841d077206b417983a5017e035406e868f01be010c36f828f126e079c2dc81a900a610dc16c830f05de09c2029c145029a09cc02840438e8e00341328212807f0dcc02e8031007e1bc415681110df6009437785bd09f209f40488347041617cc2a080c90772014c28a80430dbe07bc46e836f027e0f92021c5c70b7a13e40fe88a10f42068c16182c50086115c160826680a71064466403f80ba00c401286ef06e613e437d8091076e0ab408885bd0d3609f40fe83470be61504064823d05de0e5c1cf8147028a1ba401f86df11ba1a3c03e80d7018e021c0cb403f872a044414585c90eca101418f88a10b0a092411940318d6e024437d80250dde16f41b984f904fa0d1c034820b0be61504064823d07720e9436a82f3082612a42578253063200c414081ad000e00240328131028a0a1404a80c6804b0dcc02e8091007e0092021c69b04fa0ab4031855d063a02641ac8812807f07f434d86e50066032c3998889002213e401f848701361fa412e81b304d2211c2018599102e18ec3a882bf0cae198c056812301d20c8a01fc1fd0d361b9401986df01961ccc444801109f21fa4007884b04ba06b40d980bd0dd200fc37883ad0ff209e4201847108ba09242b0403f8a2a07bc14783c10e3a157416f85b50b02097c10f806f0592010c4064033819613e4090402580ba0dcc372869b0df602440fe86b700a61b7c01f828f075a009437480710066016a04dc2ff03761dd204ac2d30056067449b4077916e11743d8403380660dcc27c807680670acc1a780330f2101de1b986cb03fa0e2c243859908060acc372869b057a0afc04a8077033206cc0cf8793039a0bcc464868f00fa07c204ac2b3018a02b414480e3035a04cc0158079831a061c04540778bc201da02dc2b303de23240ca87cc804b202c066802480a713e40fe86b70716014c24387470d361b94365802500b602fc1a7828911121ccc0cc8269080616641e986230ea218ec15f84a70cf602b4077821301e206e42a7863480b7014c35b81fd0d36) (ReplayFast.packedGroup 6 0xeb43f18083006100e60058727087a10ec026873f072a142438586ab0fc6020c02b83c70063008401185270a521662010c73b03ee15fa00ac0110e161aac366800b0e4e013439f80150e5a029435c80fb02360ab40c7803f0ce620fc3fc807705e6008405f807100621f8c47d845700720c7416f80430332051c107808f0c6a150439d404380161c9c024831f1052038c11a801f0856053c00b8453041203a41ab814304ed007e0a9817b003d00e608d82ad00c600e42ce809b020500fe38586ab00161c9c026873f0e5a029435c80fb02360cc421c843d0fc600c405f82890ee606b40da81af05e6028c27e808f0cbe22c42a0873b0c6500c60c7815502b6085c03f807b063600e418e82df006222ea00ac11b024a045c42e8115028e0c740e6884301c600fc00b80150083017c047403d872a016438287d50082010a018c031011500e6156817700c500d601783270cd6199432781ab0102060a017c259030a075413088d7049e0a42012c6e1005e00ec01a8025020a15040d081fd010e00e435c80fb072a032c05e81e10b0a0034132403583fa0cc401c402f80161c9a012c00b02ea05ac012815e8053119401a83fe804b00bc0de4007800e0562007c5d7024a046c19485f10241002e05486fb001e0344005400f801e124200bc09b015a22ea007c00b0096049401e873f01f61bec00780170e320e54034818f0682009445d831d054202b40c4815107ba241c18f832b00520cd2012c00b031e01a415682a70caa00c4012815b00f60c6c048403d809604fc089803c8093049426e825b09ad005e156800b024a104c08d8119012a17c40a3816307720bb40698144801f0ab4005804b024a0ad409880c902ea05ac0338225043a0ee4153806b03da07a42dc831b0116062c1ae80b9016e0c3c0bd400b8016005c15b827d0bb2012c070816508821594007819301dd005e35c86fb010a012c00580470d9a026404d80ad002e016c38c88bb02ae0ee4153865505e623740198048802f02b404d85d90096049408c814702c6241c45d8017054e0d2204cc04b008e1b342ec83c5024a04ec0a6805b0e32055c1798093028e005c019890705060f942dc82a10885025e14180b280ab025c06e80488017002c054870a801702a424886b900161c6437d86e1055a013439f80fb072a026436688c70e0a01643ea8041008603b40d1881f00aa0282005c2ad023206b414480bf001502a61a3816504fa238204cc04b02ba061c0a0409582c6051c0ba82ad024a012c2f882ed01ee025407582a1063a05c404c400b82c6051c4838175024a012c02e813b02360f9404d80ad0be219540054067809602a407a80ea801f0c3400740398072019a0c9c221001d06260df800e81b30364007418783c6003a05ac0b5001d060611f800e80db01b4007416382c6003a0bac2a9001d02c6058800e82e71044007416f858e003a0b2c1df001d058619c800e82bf0e7400741298252003a0aec3b1001d05361e8800e82930c4c00740238072008a0a3c1c1001d041e083800e81c30384007414589be003a0a0c3a1001d04fe178800e825704ac00740db81b6003a059c0b3001d04ee3a7800e82730f5c0074135886a003a099c375001d04c6287800e824f221c00741258926003a091c855001d04862ca800e82371434007411988da003a08bc811001d04563e8800e82270c24007410f8276003a085c90d001d041613a800e82071ff400740ff838e003a07bc371001d03d619f800e81e70cec00740f190d6003a077c149001d03ae188800e81d30ba400740e79066003a06fc2e5001d035e499800e81ab1e5400740cf8d82003a066c863001d03263e0800e818f049c00740c5848e003a056c23b001d02a6260800e814700e4181409b8406003a04bc315001d025625d800e8127130c007408f898a003a044c495001d01f61a2800e80df16ec007405f860e003a02ec30b001d014e28c800e809716fc0074049801e16fc1144047801e176405882af046100f600782ad092616fc28583450596107c01e81a709b1010e193863d0cca060433c809280830754130810a80731284007403785c206240fc403381aa037400b402988161daa012c65508620552009c17f030211dc01b400f86e600cc029802500ba010435c801303fa06dc01486e1051e0b3414480bf0072013439f800f066204f40ab87050a420734179831f0132049426e83f91271003e0db84ff0022222c144800f0dc224a438586ab078a1c6402188d1008e0814103811900960124245864b095a15f414c824c80970e4c1b5847e809306dc445887b0ea223bc2be8298808f1c6438586ab078a073402481cf0c3a011c1ad808f01121cb2024c88b03ca122c32584ad0a8a0934180865f0c6607fc2118420808706dc38586ab01c604540898043082a081c4b484390e5a091423f839311e5011e1fc870b04c222d42c18581071e1504439841d05d622ec03f837c8087038c08a8831040e073435382830326005a01cc6b90022003c49481b709fe1c2c35583c509ce1dd41b6804d0e7e222c01c887b0c361d4409e8785072a075c131829902fe18d201cc1d303ea15e410240298d72004449481b709fe1c2c4638029009a1cfc02581b107c500a614581fd06ee07cc01c401380a6010435c80250d9a05ac00986e1051e0b3415787d906f2))) (q (q (ReplayFast.packedGroup 5 0x5600580cb07aa12e421e82688023014c0b58175055e087443081eb0f3a01941bc40098016003c004800d8dc20074366400980160f14029816b02ea005435c80cb0012004400b88bb01fe070c04780d7037a08bc07a835f03f608b4179807b0b420314032808b06860cf40a18155021a1dcc39640098016107406586e10e161aac0ba816b00a607f40108009034213b4006802700160a9c0e180d7037a08ac29d807b01160c6c18780628013002c004817501e601f409482f3018e070c0de80e70ee60f540fd822b00f61cb421c80c501160d0c0144021801610741b080cb0dc21c2c355817500a607f401081a109da003401280278a8207841c280bd04c9009600582a706c2070c04780d7046a14ec179825500c61dcc177872c8043002c0ba805301e601f40e181fb046a031412b81ca801f003c393401582ea014c04d8040801f003c02e804b002a043c1dc8024802b01740258033002a0fe40448189015a241c010828f054216e2012c28f054e04aa007c00b001e017402583310d721b8436681d903461cb408380b50caa043c01940238b5a16d40448848802b012c1f285a900960f9434a85b30b5e0ee4483814d0312026c424400f81b6014c025817501aa052407a85a70b5a16d44248655006604e2005c01502ca0094007802704fa01bc2ec81250ee217cc44f843906b204dc18e853f07ba08b41a7807900161ba41ca847908ae018c16a808b00f6054c0a580bb012d002e00586ef024a046c42e8022804f009400a88b3004e1ba430086f900161bbc34d86e504fa01bc0b281610ee217cc364815708720d6417a85230185009e00586ef002a01bc0b287eb0241009615b80158df60054068800e802b1bec00780850d72009400a86cd00161c9c065871900b2047444c87270d72032c1458289036a06bc05587b7109d009608d802500ca002c39386b90162032c1668289035a14cc21c80110ff210a4213872d0a62045414e8297008900962ec812505be042200ac5d9002900862d1828302de024a00ac1ef0262049c0238027055e0cac2d18857026a033c04e400f801e1dc437d800f010900460998452801f0054010801102c2003c30086f90dd20e54364869b0dbe04940b280e108720d643fa847902a222c4108802e801f002c377811b001e008e378816501c21fc409140218df6005615b8014801f01bc0b2800e802b1b8401280110d9a005438c804d0e7e0e5400587270a121c2c35580310fea11e4458802f075a029441f845905ea1f8c426802104c6008c29288d6805f142401e8035005e0d4c193855508bd00c6026873f072a002c39385090e161aac21d843d0072) (ReplayFast.packedGroup 4 0x101407a81490701005e005805901820a1c030813d11a2047c0e983ea8003000400d83a90fba201c0bf80f8800b008c009802100160e541578005051e0b34004832d02ea05ac170817d0322019423f88e505a607ac015843908ae16dc01b807507f6015420d4013856e004a00ac29f0b71004e00980250029004e0118013002e002c35a801d0d65005e00584ed001213bc00986e106ee1b342b181d91236231c03981688027008435c800b072a05ac0ba81fd09da00ec2bb8009002e0c6c046819100f606f42a0809b0b0a092400983a304ca029c0bf81670eb9005e005839502d605d400484ed09de00ec2bb86e1009e1cb414f80270a82005c2bf82a705de0e32013c00b053e06f40e1807b00fe14ec013839100c5009e17782e307da22ea009c00b072a13b4472801308f10096005816b02ea0ad40c782ab063601ac03d821b03f60142011c2b700b5005636680150015008638c8009856e0022008c5db04fa01bc0bc400d819601bc0b280e1087204dc19987e907aa06b41798093019a008a004c085001600240b980110019005600e86e08023002c0048173031e0ac414782cd001f0b84120810104ed002600580090022003c19886ab0e161ae436684f50fd206d40d7804d0e7e0054010884704d20b9c1b68365117900861e284390a65)) (q (ReplayFast.packedGroup 3 0xd7c03680df030201ec13f40038016006c00985c50032246c0018563013d001e00d800f00020034004817502ca09f403785f308720d64199808901de03d41798053079e20fc18b83ab0de200b400380148037003c00086ee802f000407286f880270444006c001001e1bbc35b800d0df5003e00080a90df5002600086fa800b147c0784001810a0adc009800500020a3c166800b031e0ac400740018016002401180050aee147c009800b00420024277828f05160cb435c800b09da0e54429800101961fa436684f1113202ba000c00b09da0e5442986cd0e0a13c419080010e4e1cb402583b7002e1f7414480e3035a) (q (ReplayFast.packedGroup 2 0x20fc04480bf05e603bc085816302de147c00e86df126e0a3c07e85b9078600140c683a702da0034097812c800b02240a982370a7e0b0416482fb003d000e000800b001e01bc2bb816501c20d641998089000a003400080e106b2022421c857702ca1bc403786c90d361b94198840f01b2000c36f801109aa) (ReplayFast.packedGroup 1 0x48771000e005c00480030036002c000800f001a0fa4197827d00de1b242bb816501c210e41ac83330ff2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477452 : (runProg 6 (evenMask 217) (s2477452,get4 s2477452 0) p2477452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h29 h30 h44 h58 h60 h63 h64 h90 h93 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u30 (R u29 (R u26 Z1501 26) 29) 30)
  have u22 := (R u30 (R u29 (R u26 Z1505 26) 29) 30)
  have u14 := (R u30 (R u29 (R u26 Z1506 26) 29) 30)
  have u62 := (R u30 (R u29 (R u26 Z1507 26) 29) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477452 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z973,Z2220,(R u128 Z3292 128)⟩,⟨(R u7 Z305 7),(R u121 Z1276 121),(R u128 Z2475 128),Z3810⟩,⟨Z525,Z1734,Z2663,Z4080⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184),Z776⟩⟩,⟨⟨(R u1 Z44 1),Z1020,(R u37 Z2281 37),Z3323⟩,⟨(R u71 Z368 71),Z1385,Z2541,Z3916⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1773,(R Z2699 u124 124),(R Z4130 u63 63)⟩,⟨(R u65 Z840 65),Z2057,(R u121 Z2933 121),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1128 u94 94),Z2361,Z3417⟩,⟨(R u26 Z443 26),(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2591,(R Z3970 u14 14)⟩,⟨(R u29 Z615 29),Z1857,Z2753,(R Z4164 u63 63)⟩,⟨Z897,(R u121 Z2109 121),(R (R Z2998 u90 90) u124 124),Z897⟩⟩,⟨⟨Z165,Z1189,Z2414,Z3635⟩,⟨(R Z490 u90 90),(R Z1653 u94 94),Z2646,(R Z4048 u62 62)⟩,⟨(R u7 Z713 7),(R u101 Z1901 101),Z2810,(R u7 Z713 7)⟩,⟨Z938,Z2166,(R u57 (R u29 Z3124 29) 57),Z938⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z995 u28 28) u148 148),Z2251,(R u128 Z3300 128)⟩,⟨(R u71 Z330 71),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3821⟩,⟨Z535,Z1751,(R u60 Z2667 60),Z4093⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),(R u128 Z2902 128),Z787⟩⟩,⟨⟨(R u65 Z65 65),(R u29 Z1038 29),(R u101 Z2307 101),Z3351⟩,⟨(R u1 Z389 1),Z1391,(R (R Z2562 u58 58) u178 178),Z3928⟩,⟨Z577,Z1799,(R u37 Z2708 37),(R Z4139 u63 63)⟩,⟨(R u65 Z856 65),Z2062,(R u121 Z2937 121),(R u65 Z856 65)⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2371,Z3430⟩,⟨Z455,Z1584,Z2606,(R Z3984 u32 32)⟩,⟨(R (R Z646 u69 69) u93 93),Z1865,Z2784,(R (R Z646 u69 69) u93 93)⟩,⟨Z909,Z2124,(R u60 (R u57 Z3003 57) 60),Z909⟩⟩,⟨⟨Z183,Z1209,Z2427,Z3649⟩,⟨Z497,(R u37 (R u1 Z1678 1) 37),Z2650,(R Z4067 u32 32)⟩,⟨(R u7 Z725 7),(R u37 Z1908 37),Z2837,(R u7 Z725 7)⟩,⟨Z947,Z2170,(R u121 Z3142 121),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1000,Z2262,(R u128 Z3310 128)⟩,⟨(R u7 Z340 7),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2511,Z3866⟩,⟨Z546,Z1755,Z2679,(R Z4102 u63 63)⟩,⟨Z798,Z2022,(R u57 Z2921 57),Z798⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1070 u69 69) u93 93),(R u101 Z2317 101),Z3380⟩,⟨(R u65 Z418 65),Z1426,Z2568,(R Z3938 u63 63)⟩,⟨Z592,Z1818,(R u37 Z2716 37),(R Z4151 u62 62)⟩,⟨Z868,(R u57 Z2074 57),(R u121 Z2941 121),Z868⟩⟩,⟨⟨Z157,(R u71 Z1161 71),Z2375,Z3500⟩,⟨Z467,Z1589,(R Z2619 u179 179),(R (R Z4002 u22 22) u32 32)⟩,⟨Z693,Z1869,Z2791,Z693⟩,⟨Z919,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121),Z919⟩⟩,⟨⟨Z187,Z1219,Z2437,Z3665⟩,⟨Z509,(R u101 (R u65 Z1704 65) 101),Z2654,(R Z4071 u32 32)⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),Z2853,(R u71 Z745 71)⟩,⟨Z954,(R (R Z2193 u44 44) u171 171),(R u128 Z3187 128),Z954⟩⟩⟩,⟨⟨⟨Z35,Z1012,(R Z2274 u124 124),Z3318⟩,⟨(R u7 Z344 7),Z1378,(R u121 Z2525 121),Z3905⟩,⟨Z557,Z1761,Z2689,(R Z4112 u62 62)⟩,⟨Z811,Z2031,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z811⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1123 u94 94),Z2329,Z3386⟩,⟨(R u65 Z430 65),(R u30 (R u29 Z1449 29) 30),Z2583,(R Z3958 u62 62)⟩,⟨Z596,(R (R Z1844 u44 44) u164 164),(R u101 Z2740 101),(R Z4157 u63 63)⟩,⟨Z880,(R u121 Z2096 121),(R u121 Z2945 121),Z880⟩⟩,⟨⟨Z161,(R u71 Z1172 71),Z2383,Z3545⟩,⟨Z479,(R u128 Z1642 128),Z2642,(R Z4013 u22 22)⟩,⟨(R Z703 u94 94),(R u101 Z1891 101),Z2798,(R Z703 u94 94)⟩,⟨Z926,Z2148,(R u121 Z3040 121),Z926⟩⟩,⟨⟨Z284,Z1225,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩,⟨Z519,Z1726,(R u60 Z2658 60),(R Z4075 u32 32)⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),Z2863,(R u71 Z751 71)⟩,⟨Z966,Z2205,(R u128 Z3246 128),Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z982,Z2221,(R u128 Z3293 128)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1277 121),(R u128 Z2478 128),Z3811⟩,⟨Z526,Z1735,(R u60 Z2664 60),Z4086⟩,⟨(R (R Z779 u14 14) u32 32),(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u64 64) u184 184),(R (R Z779 u14 14) u32 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1021,(R u37 Z2284 37),Z3324⟩,⟨(R u71 Z369 71),Z1388,Z2547,Z3920⟩,⟨Z573,Z1787,Z2700,(R Z4131 u63 63)⟩,⟨(R u65 Z843 65),Z2058,(R u121 Z2934 121),(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1129,Z2362,Z3424⟩,⟨Z444,Z1553,Z2592,(R Z3971 u14 14)⟩,⟨Z626,Z1859,Z2754,(R (R Z4167 u62 62) u63 63)⟩,⟨Z902,Z2112,Z2999,Z902⟩⟩,⟨⟨Z179,Z1201,Z2420,Z3644⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),Z2647,(R Z4049 u63 63)⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z2813,(R u7 Z716 7)⟩,⟨Z940,Z2167,(R u121 Z3132 121),Z940⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z996 u28 28) u148 148),Z2253,(R u128 Z3304 128)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1341,(R u57 Z2497 57),Z3823⟩,⟨Z538,Z1752,Z2674,(R Z4099 u62 62)⟩,⟨Z790,(R u101 (R u71 Z1999 71) 101),Z2908,Z790⟩⟩,⟨⟨(R u65 Z66 65),Z1050,(R u101 Z2311 101),Z3352⟩,⟨(R u1 Z402 1),Z1392,(R (R Z2563 u58 58) u178 178),(R Z3935 u62 62)⟩,⟨Z579,Z1813,(R u37 Z2710 37),Z4141⟩,⟨Z859,Z2064,(R u121 Z2938 121),Z859⟩⟩,⟨⟨Z153,(R u7 Z1146 7),Z2372,Z3469⟩,⟨(R u26 Z456 26),Z1585,(R Z2615 u179 179),Z3991⟩,⟨(R (R Z651 u69 69) u93 93),Z1866,Z2786,(R (R Z651 u69 69) u93 93)⟩,⟨(R Z914 u90 90),Z2126,(R u57 Z3013 57),(R Z914 u90 90)⟩⟩,⟨⟨Z184,Z1210,Z2430,Z3651⟩,⟨Z499,(R u101 (R u65 Z1692 65) 101),Z2651,(R Z4068 u32 32)⟩,⟨(R u71 Z736 71),(R u37 Z1910 37),Z2843,(R u71 Z736 71)⟩,⟨Z948,Z2183,(R u121 Z3143 121),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1002,Z2264,(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u7 Z341 7),(R (R (R Z1364 u25 25) u28 28) u155 155),(R u121 Z2516 121),Z3868⟩,⟨Z547,Z1757,Z2680,Z4106⟩,⟨Z801,Z2025,(R u57 Z2923 57),Z801⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1074 u69 69) u93 93),(R u101 Z2320 101),Z3382⟩,⟨(R u65 Z422 65),Z1428,Z2570,Z3940⟩,⟨Z593,Z1831,(R Z2722 u181 181),(R Z4152 u63 63)⟩,⟨(R u26 Z873 26),(R u57 Z2076 57),(R u121 Z2942 121),(R u26 Z873 26)⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2376,Z3501⟩,⟨Z470,Z1597,Z2627,(R Z4004 u22 22)⟩,⟨(R Z699 u94 94),(R u37 Z1885 37),Z2792,(R Z699 u94 94)⟩,⟨Z921,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121),Z921⟩⟩,⟨⟨Z188,Z1220,Z2439,Z3666⟩,⟨Z512,Z1712,(R u60 Z2655 60),(R Z4072 u32 32)⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z2855,(R u71 Z746 71)⟩,⟨Z958,(R (R Z2194 u44 44) u171 171),(R Z3209 u94 94),Z958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1017,(R Z2275 u124 124),Z3319⟩,⟨(R Z360 u136 136),Z1379,(R u121 Z2529 121),(R Z3909 u32 32)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1762,Z2692,(R Z4113 u63 63)⟩,⟨(R u1 Z814 1),Z2048,(R u121 Z2930 121),(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1124 u94 94),Z2330,Z3388⟩,⟨(R u65 Z431 65),(R u30 (R u29 Z1451 29) 30),Z2588,(R Z3959 u63 63)⟩,⟨Z597,Z1846,(R u101 Z2742 101),(R Z4160 u62 62)⟩,⟨(R u26 Z884 26),(R u121 Z2100 121),(R u121 Z2977 121),(R u26 Z884 26)⟩⟩,⟨⟨Z162,(R u71 Z1174 71),Z2386,Z3550⟩,⟨Z481,(R u128 Z1650 128),Z2643,(R (R Z4015 u22 22) u62 62)⟩,⟨(R Z704 u94 94),(R u101 Z1892 101),Z2799,(R Z704 u94 94)⟩,⟨Z928,Z2154,(R u121 Z3041 121),Z928⟩⟩,⟨⟨Z287,Z1226,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨Z520,Z1728,Z2660,(R (R Z4077 u32 32) u62 62)⟩,⟨Z754,(R u101 Z1939 101),Z2869,Z754⟩,⟨Z969,Z2217,(R u128 Z3247 128),Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z992 u28 28) u148 148),Z2222,(R u128 Z3294 128)⟩,⟨(R u71 Z320 71),(R (R Z1282 u90 90) u93 93),Z2488,Z3817⟩,⟨Z529,Z1749,(R u60 Z2665 60),Z4088⟩,⟨(R (R Z782 u14 14) u32 32),(R u37 (R u7 Z1974 7) 37),(R (R Z2885 u64 64) u184 184),(R (R Z782 u14 14) u32 32)⟩⟩,⟨⟨(R u65 Z63 65),Z1022,(R Z2299 u173 173),Z3327⟩,⟨(R u71 Z370 71),Z1389,Z2551,Z3922⟩,⟨Z574,Z1788,(R u37 Z2703 37),Z4134⟩,⟨(R u65 Z845 65),Z2059,(R u121 Z2935 121),(R u65 Z845 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1135 7),Z2365,Z3425⟩,⟨(R u26 Z450 26),(R u29 Z1564 29),Z2593,(R (R Z3978 u14 14) u62 62)⟩,⟨Z629,Z1861,Z2765,Z629⟩,⟨Z903,Z2117,(R u60 (R u57 Z3001 57) 60),Z903⟩⟩,⟨⟨Z181,(R (R Z1203 u22 22) u32 32),Z2421,Z3645⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),Z2648,(R Z4065 u32 32)⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R Z2830 u63 63),(R u7 Z722 7)⟩,⟨Z943,Z2168,(R u121 Z3136 121),Z943⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z997,Z2256,(R u128 Z3305 128)⟩,⟨Z334,Z1358,(R u57 Z2499 57),Z3824⟩,⟨Z540,Z1753,Z2676,(R Z4100 u62 62)⟩,⟨Z795,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),Z795⟩⟩,⟨⟨(R u65 Z67 65),Z1053,(R u101 Z2313 101),Z3353⟩,⟨(R (R Z410 u25 25) u137 137),Z1393,(R (R Z2565 u58 58) u178 178),(R Z3936 u62 62)⟩,⟨Z589,Z1814,(R u37 Z2712 37),(R Z4145 u62 62)⟩,⟨Z864,(R u57 Z2067 57),(R u121 Z2939 121),Z864⟩⟩,⟨⟨Z155,(R u7 Z1148 7),Z2373,Z3470⟩,⟨(R u26 Z460 26),Z1586,(R Z2616 u179 179),(R Z3997 u62 62)⟩,⟨Z683,Z1867,Z2788,Z683⟩,⟨Z917,Z2135,(R u57 Z3014 57),Z917⟩⟩,⟨⟨Z185,Z1213,Z2432,Z3661⟩,⟨Z503,(R u101 (R u65 Z1698 65) 101),(R u60 Z2652 60),(R Z4069 u32 32)⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),Z2847,(R u71 Z739 71)⟩,⟨Z950,Z2188,(R Z3155 u93 93),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1004,Z2267,(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u7 Z342 7),(R (R (R Z1365 u25 25) u28 28) u155 155),(R u121 Z2519 121),(R Z3898 u14 14)⟩,⟨Z548,Z1758,Z2683,Z4108⟩,⟨Z803,Z2028,(R u57 Z2924 57),Z803⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1075 u69 69) u93 93),(R u101 Z2322 101),Z3384⟩,⟨(R u65 Z424 65),Z1437,Z2573,Z3943⟩,⟨Z594,(R (R Z1839 u44 44) u164 164),(R u101 Z2729 101),Z4154⟩,⟨(R u26 Z878 26),(R u57 Z2080 57),(R u121 Z2943 121),(R u26 Z878 26)⟩⟩,⟨⟨Z159,(R u71 Z1169 71),Z2379,Z3505⟩,⟨Z473,Z1598,Z2639,(R Z4005 u22 22)⟩,⟨(R Z701 u94 94),(R u37 (R Z1888 u5 5) 37),Z2796,(R Z701 u94 94)⟩,⟨Z922,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121),Z922⟩⟩,⟨⟨Z189,Z1221,Z2444,Z3670⟩,⟨Z514,Z1723,(R u60 Z2656 60),(R Z4073 u32 32)⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),Z2856,(R u71 Z748 71)⟩,⟨Z961,(R (R Z2195 u44 44) u171 171),(R u128 Z3240 128),Z961⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1018,Z2276,Z3321⟩,⟨(R u71 Z366 71),Z1381,(R u121 Z2532 121),(R Z3910 u32 32)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1763,(R Z2694 u124 124),(R Z4128 u62 62)⟩,⟨(R u1 Z821 1),Z2055,(R u121 Z2931 121),(R u1 Z821 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1126 u94 94),Z2340,Z3390⟩,⟨Z436,(R u30 (R u29 Z1456 29) 30),Z2589,(R (R Z3965 u14 14) u32 32)⟩,⟨Z598,Z1848,(R u101 Z2745 101),(R Z4161 u63 63)⟩,⟨Z891,(R u121 Z2102 121),(R u121 Z2978 121),Z891⟩⟩,⟨⟨Z163,Z1177,Z2389,Z3613⟩,⟨Z484,(R u128 Z1651 128),Z2644,(R (R Z4016 u22 22) u63 63)⟩,⟨Z705,(R u101 Z1898 101),Z2806,Z705⟩,⟨Z932,Z2164,Z3105,Z932⟩⟩,⟨⟨Z290,Z1227,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z522,Z1729,(R u60 Z2661 60),(R (R Z4078 u32 32) u63 63)⟩,⟨Z758,Z1957,Z2875,Z758⟩,⟨Z970,Z2218,Z3251,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z994 u28 28) u148 148),Z2250,(R u128 Z3299 128)⟩,⟨(R u71 Z321 71),(R u30 (R u26 Z1305 26) 30),(R u57 Z2490 57),Z3820⟩,⟨Z531,Z1750,Z2666,Z4092⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),(R u128 Z2890 128),Z785⟩⟩,⟨⟨(R u65 Z64 65),Z1023,(R u101 Z2304 101),Z3328⟩,⟨Z386,Z1390,Z2560,Z3924⟩,⟨Z576,Z1791,(R u37 Z2706 37),(R Z4138 u62 62)⟩,⟨(R u65 Z849 65),Z2061,(R u121 Z2936 121),(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1137 7),Z2367,Z3427⟩,⟨(R u26 Z454 26),(R u29 Z1565 29),Z2594,(R (R Z3979 u14 14) u63 63)⟩,⟨Z632,Z1864,(R (R Z2778 u22 22) u62 62),Z632⟩,⟨Z906,Z2122,(R u60 (R u57 Z3002 57) 60),Z906⟩⟩,⟨⟨Z182,(R (R Z1206 u22 22) u32 32),Z2424,Z3647⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),(R Z4066 u32 32)⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R Z2832 u63 63),(R u7 Z723 7)⟩,⟨Z945,Z2169,(R u121 Z3137 121),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z999,Z2258,(R u128 Z3306 128)⟩,⟨(R u7 Z339 7),Z1359,(R u57 Z2503 57),Z3854⟩,⟨Z541,Z1754,Z2677,(R Z4101 u63 63)⟩,⟨Z796,Z2011,(R u57 Z2920 57),Z796⟩⟩,⟨⟨(R u65 Z68 65),Z1056,(R u101 Z2316 101),Z3359⟩,⟨(R u65 Z415 65),Z1425,(R (R Z2567 u58 58) u178 178),(R Z3937 u63 63)⟩,⟨Z591,Z1817,(R u37 Z2714 37),(R Z4146 u63 63)⟩,⟨(R u26 Z866 26),(R u57 Z2070 57),(R u121 Z2940 121),(R u26 Z866 26)⟩⟩,⟨⟨Z156,(R u7 Z1149 7),Z2374,Z3475⟩,⟨(R Z462 u14 14),Z1588,(R Z2618 u179 179),(R Z3998 u63 63)⟩,⟨Z687,Z1868,Z2790,Z687⟩,⟨Z918,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3015 57),Z918⟩⟩,⟨⟨Z186,Z1215,Z2435,Z3663⟩,⟨Z505,(R u101 (R u65 Z1703 65) 101),Z2653,(R Z4070 u32 32)⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z2850,(R u71 Z742 71)⟩,⟨Z952,(R (R Z2191 u44 44) u171 171),(R u128 Z3186 128),Z952⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1008,(R Z2270 u124 124),Z3317⟩,⟨(R u7 Z343 7),Z1375,(R u121 Z2523 121),(R Z3902 u22 22)⟩,⟨Z551,Z1760,Z2686,Z4110⟩,⟨Z809,Z2029,(R u57 Z2926 57),Z809⟩⟩,⟨⟨Z87,Z1108,Z2325,Z3385⟩,⟨(R u65 Z427 65),(R (R Z1444 u90 90) u124 124),Z2579,(R Z3945 u32 32)⟩,⟨Z595,(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101),(R Z4156 u62 62)⟩,⟨(R u26 Z879 26),(R u121 Z2093 121),(R u121 Z2944 121),(R u26 Z879 26)⟩⟩,⟨⟨Z160,(R u71 Z1171 71),Z2382,Z3506⟩,⟨Z477,(R u128 Z1641 128),Z2641,(R Z4008 u22 22)⟩,⟨(R Z702 u94 94),(R u101 Z1890 101),Z2797,(R Z702 u94 94)⟩,⟨Z924,Z2145,(R u121 Z3039 121),Z924⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1222,Z2450,Z3752⟩,⟨Z515,Z1724,Z2657,(R Z4074 u32 32)⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),Z2859,(R u71 Z749 71)⟩,⟨Z964,Z2198,(R u128 Z3245 128),Z964⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,(R u37 Z2278 37),Z3322⟩,⟨(R u71 Z367 71),Z1384,Z2537,Z3914⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1765,(R Z2698 u124 124),(R Z4129 u62 62)⟩,⟨(R (R Z833 u25 25) u145 145),Z2056,(R u121 Z2932 121),(R (R Z833 u25 25) u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1127 u94 94),Z2358,Z3412⟩,⟨Z440,(R u30 (R u29 Z1457 29) 30),Z2590,(R Z3967 u14 14)⟩,⟨Z599,Z1852,Z2748,(R Z4163 u62 62)⟩,⟨Z894,(R u121 Z2106 121),(R u121 Z2980 121),Z894⟩⟩,⟨⟨Z164,Z1182,(R Z2408 u63 63),Z3632⟩,⟨(R Z487 u90 90),(R u128 Z1652 128),Z2645,(R Z4035 u32 32)⟩,⟨(R u7 Z710 7),(R u101 Z1899 101),Z2807,(R u7 Z710 7)⟩,⟨Z935,Z2165,(R u57 (R u29 Z3123 29) 57),Z935⟩⟩,⟨⟨Z293,Z1233,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨Z523,Z1732,(R u60 Z2662 60),Z4079⟩,⟨Z765,(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184),Z765⟩,⟨Z971,Z2219,Z3263,Z971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477452 ok2477452)
