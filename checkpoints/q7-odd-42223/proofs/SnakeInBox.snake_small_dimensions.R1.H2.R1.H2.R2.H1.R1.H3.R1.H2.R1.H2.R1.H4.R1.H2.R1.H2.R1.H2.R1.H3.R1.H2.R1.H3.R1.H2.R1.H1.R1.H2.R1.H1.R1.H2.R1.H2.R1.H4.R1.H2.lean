import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 286725) (lf 3288719399) (lf 14967054487) (lf 9408965512754617893054)) (node (lf 1187857) (lf 9076653869361651925142) (lf 1008927826794610844) (lf 3187075)) (node (lf 7969822190145161576584) (lf 106115691389089) (lf 9076870068535266394278) (lf 12080242740)) (node (lf 3422871587) (lf 1679555) (lf 1153051262549885104) (lf 139652204838996))) (node (node (lf 4630683653) (lf 4362477615) (lf 6510288969) (lf 3326217)) (node (lf 14027202705) (lf 12819194011) (lf 53332689952801) (lf 13422362631)) (node (lf 2214846487) (lf 1630403) (lf 15638241481) (lf 126456051843126)) (node (lf 15369281699) (lf 14832771277) (lf 2056403) (lf 15369281699))) (node (node (lf 1122313) (lf 1482931) (lf 6376104027) (lf 3211553)) (node (lf 10182981044251920580612) (lf 69823350956079) (lf 1859683) (lf 10470227992)) (node (lf 14966841503) (lf 117111478853765) (lf 7315742821) (lf 1597519)) (node (lf 15503515811) (lf 1712209) (lf 16577781943) (lf 15503515811))) (node (node (lf 112710479093893) (lf 101167217918116) (lf 6510321755) (lf 3195211)) (node (lf 6715326495144419672198) (lf 12819292335) (lf 486445941139210276) (lf 12886179904)) (node (lf 123705863954585) (lf 3837319124235667931144) (lf 17114718443) (lf 125357748158536)) (node (lf 15772016811) (lf 14698586323) (lf 67077457805372) (lf 15772016811)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 1108007568621060294) (lf 17248821441)) (node (lf 5435957257) (lf 106115288719541) (lf 12913153249393756454942) (lf 1277959)) (node (lf 10671595675) (lf 869299194036617376) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 15235063971) (lf 1794243) (lf 1007715) (lf 126459138850916))) (node (node (lf 11074117765) (lf 12953460911) (lf 15101272277) (lf 3211535)) (node (lf 3025491222364862709779) (lf 137451705614490) (lf 436899747296051232) (lf 1105999)) (node (lf 6375596059) (lf 55530505183301) (lf 1925227) (lf 109964048269376)) (node (lf 15369281669) (lf 13758931085) (lf 1728691) (lf 15369281669))) (node (node (lf 9731907717) (lf 12282388643) (lf 8255168603) (lf 3309863)) (node (lf 30238650343447) (lf 11732417495893667069982) (lf 6913024035) (lf 10201096216)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 893029) (lf 15033172035)) (node (lf 127005875298467) (lf 123709085556937) (lf 1007723) (lf 127005875298467))) (node (node (lf 253959) (lf 34638307680279) (lf 6241820749) (lf 3342667)) (node (lf 18143619751945) (lf 17114325151) (lf 1044961022799544484) (lf 1278031)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 17114718383) (lf 14228774996)) (node (lf 4093992997) (lf 1744981) (lf 572024230805094462) (lf 4093992997)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 1108007568620961942) (lf 3195139)) (node (lf 2951695242168969035784) (lf 106115288719513) (lf 17114603743) (lf 12214255623)) (node (lf 14698143899) (lf 9445602264933327044768) (lf 7047274569) (lf 12214362166)) (node (lf 1351717) (lf 1679437) (lf 811059) (lf 1351717))) (node (node (lf 73735) (lf 12953460881) (lf 15101272217) (lf 3326223)) (node (lf 29138736029715) (lf 4362575925) (lf 123709890961617) (lf 15033171975)) (node (lf 10805829783) (lf 55531042086981) (lf 16040960235) (lf 123158187999296)) (node (lf 30239724199971) (lf 663631) (lf 974951) (lf 30239724199971))) (node (node (lf 10268844169) (lf 1482805) (lf 16846135515) (lf 3244351)) (node (lf 100615582834835) (lf 12953575599) (lf 15772475619) (lf 13892780056)) (node (lf 53330676293657) (lf 12027736546106338197510) (lf 130307833233612) (lf 15435874371)) (node (lf 1044936280432230564) (lf 123709085524113) (lf 17114816731) (lf 1044936280432230564))) (node (node (lf 9961593105864873607174) (lf 531458844581576726) (lf 121510733455517) (lf 3277151)) (node (lf 396334361072533512) (lf 35738356260913) (lf 4353927054535982596166) (lf 15302099044)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 16040960209) (lf 15302516836)) (node (lf 4093943821) (lf 414379549934518292) (lf 141304358887647) (lf 4093943821)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 53332287332377) (lf 3285391)) (node (lf 11879456905) (lf 12416622745) (lf 17114587295) (lf 548871)) (node (lf 87971467575436) (lf 581699) (lf 15638257893) (lf 13893025846)) (node (lf 3557072901) (lf 6241755205) (lf 2023651) (lf 3557072901))) (node (node (lf 1122439) (lf 3557187603) (lf 119311307448473) (lf 3211543)) (node (lf 46730922074117) (lf 1564735) (lf 9445746397716005191840) (lf 15435874311)) (node (lf 12819095707) (lf 117111747322053) (lf 15772442795) (lf 13422362691)) (node (lf 10847144907794593103878) (lf 1712335) (lf 17114783975) (lf 10847144907794593103878))) (node (node (lf 7379382255801213173892) (lf 29140413874196) (lf 16846119067) (lf 3227973)) (node (lf 12282175639) (lf 106115691372703) (lf 59930162274341) (lf 126454038577176)) (node (lf 88521357631641) (lf 44535120453701) (lf 69826438291503) (lf 13422420040)) (node (lf 1044936280432214152) (lf 1728595) (lf 8255283293) (lf 1044936280432214152))) (node (node (lf 1302663) (lf 105015642742935) (lf 121510330736797) (lf 3285391)) (node (lf 828750302635278472) (lf 35738289143856) (lf 4353927053985891008550) (lf 105565196386356)) (node (lf 8264866511433774596240) (lf 745539) (lf 1153052362330144944) (lf 17047347326)) (node (lf 486421748326416396) (lf 120960574963908) (lf 9445881521099734106302) (lf 486421748326416396))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 14564253847) (lf 17249067233)) (node (lf 2214731789) (lf 9076626847213796245654) (lf 1826911) (lf 3219847)) (node (lf 972878685320454280) (lf 141300197744825) (lf 8781695141208057757862) (lf 13893009460)) (node (lf 3615787041520735256611) (lf 1794253) (lf 1007735) (lf 125359358771296))) (node (node (lf 4630814725) (lf 4362477585) (lf 53332287234073) (lf 3178765)) (node (lf 7674638256168252833928) (lf 16845889691) (lf 436900847076180048) (lf 13422878792)) (node (lf 4228128799) (lf 1728707) (lf 1908965) (lf 139650191573046)) (node (lf 125906229436579) (lf 15906513101) (lf 2056371) (lf 125906229436579))) (node (node (lf 40133852209157) (lf 12148170915) (lf 6241869907) (lf 3326241)) (node (lf 10182981059645083369476) (lf 69823350956063) (lf 6913040483) (lf 98966247473176)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 7315742821) (lf 1695939)) (node (lf 12282355879) (lf 53331750395977) (lf 2023607) (lf 12282355879))) (node (node (lf 112159850864772) (lf 12148162724) (lf 6241869909) (lf 3244363)) (node (lf 1253401) (lf 12819292319) (lf 130307497435301) (lf 1278019)) (node (lf 123708011454623) (lf 3837319128084159971336) (lf 16040943791) (lf 126457259802696)) (node (lf 15771984035) (lf 14295916691) (lf 7248511036) (lf 15771984035)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 999917878626533526) (lf 141304291655872)) (node (lf 3288604689) (lf 12416639157) (lf 12913288357382577569822) (lf 1278087)) (node (lf 10537361555) (lf 1153027620231119024) (lf 1908841) (lf 126455917625396)) (node (lf 11476983971) (lf 1925315) (lf 1007699) (lf 139653278580836))) (node (node (lf 13221601413) (lf 12953460881) (lf 14564368585) (lf 3244303)) (node (lf 10403111059) (lf 137451705548954) (lf 123710025212121) (lf 1695879)) (node (lf 4228112407) (lf 55531042054213) (lf 7449976939) (lf 12885549120)) (node (lf 125906229436549) (lf 15906611405) (lf 1126035161941164210) (lf 125906229436549))) (node (node (lf 10268778629) (lf 12282388627) (lf 4501428942933745877018) (lf 3326247)) (node (lf 10256524826167014998022) (lf 11732696719620923834398) (lf 15504023779) (lf 13087473688)) (node (lf 53330676293663) (lf 8412634141899923931268) (lf 893005) (lf 15033983072)) (node (lf 8486322024707295297670) (lf 15101206733) (lf 1007707) (lf 8486322024707295297670))) (node (node (lf 385031) (lf 34638307581975) (lf 12839366271999406669900) (lf 3178833)) (node (lf 396334361072549908) (lf 140200551833775) (lf 1062975421309026468) (lf 1695900)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 140203773485287) (lf 15033172047)) (node (lf 4094042149) (lf 414379549934633028) (lf 572024230804963390) (lf 4094042149)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 1108007568218308758) (lf 3227907)) (node (lf 9731940489) (lf 12416639129) (lf 15101321375) (lf 12214919222)) (node (lf 14698111123) (lf 1153027619828400288) (lf 7047258185) (lf 13087719478)) (node (lf 3557072931) (lf 5436448837) (lf 679987) (lf 3557072931))) (node (node (lf 188423) (lf 1466419) (lf 14564270233) (lf 3178773)) (node (lf 46730922074131) (lf 4362575925) (lf 123709890896033) (lf 15033491552)) (node (lf 12819112095) (lf 55531042021381) (lf 15906726059) (lf 125357211287616)) (node (lf 56628540137507) (lf 647239) (lf 974903) (lf 56628540137507))) (node (node (lf 110511187435657) (lf 33538661720085) (lf 14832853147) (lf 3277119)) (node (lf 10268893331) (lf 12953575583) (lf 15504007331) (lf 116558433779736)) (node (lf 53330676293649) (lf 15503794375) (lf 1957999) (lf 15436636262)) (node (lf 1044931881714614408) (lf 14027399313) (lf 2089211) (lf 1044931881714614408))) (node (node (lf 1187975) (lf 531454995955236886) (lf 123709890928845) (lf 3318163)) (node (lf 101715631349911) (lf 35738356260897) (lf 4353927054535982596134) (lf 15436316774)) (node (lf 123705863905425) (lf 647245) (lf 16040960177) (lf 15435874383)) (node (lf 7315365901) (lf 990910679573217476) (lf 140204578824415) (lf 7315365901)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 5973385289) (lf 3326211)) (node (lf 14026940553) (lf 12953526425) (lf 9371954918371161129118) (lf 1597447)) (node (lf 120957017759898) (lf 680003) (lf 15638257865) (lf 116560447045686)) (node (lf 6778429477) (lf 7315497029) (lf 2023635) (lf 6778429477))) (node (node (lf 1237127) (lf 3691405347) (lf 123709622395033) (lf 3227927)) (node (lf 46732801155093) (lf 35738356211759) (lf 9445746397716005126304) (lf 15436144742)) (node (lf 14966579355) (lf 125907840344261) (lf 16846250155) (lf 13423370312)) (node (lf 10847144912193109417990) (lf 1695943) (lf 2089207) (lf 10847144912193109417990))) (node (node (lf 1207006482650996740) (lf 32988905898004) (lf 9224371956933029675162) (lf 3227975)) (node (lf 10671546515) (lf 140200686117047) (lf 486445941139456068) (lf 139648178307096)) (node (lf 106113677910173) (lf 40136939708425) (lf 13503516619794991923246) (lf 13893173320)) (node (lf 1400875) (lf 6107603027) (lf 8188166236) (lf 1400875))) (node (node (lf 1433735) (lf 135802505322663) (lf 1008927827197329612) (lf 3309935)) (node (lf 972865490711134344) (lf 35738289143840) (lf 127008828350631) (lf 12080144436)) (node (lf 8265006124671624741008) (lf 876611) (lf 1071986469257216176) (lf 123159530176596)) (node (lf 486421747923714060) (lf 120960776315076) (lf 9445881521099733975230) (lf 486421747923714060))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 14967005383) (lf 17249067201)) (node (lf 2214731785) (lf 9076653869361651826838) (lf 69825498701915) (lf 10200743943)) (node (lf 155033153003538) (lf 141300197744801) (lf 9076843046387410583718) (lf 116560312827956)) (node (lf 11208532131) (lf 1925325) (lf 974931) (lf 126458870415456))) (node (node (lf 11074084997) (lf 12953460911) (lf 6510288921) (lf 3326221)) (node (lf 1204243) (lf 104465551409306) (lf 436900847076180000) (lf 647175)) (node (lf 6375612447) (lf 1859779) (lf 15638241481) (lf 12885450816)) (node (lf 12148056197) (lf 14832738501) (lf 1859795) (lf 12148056197))) (node (node (lf 40133852274697) (lf 12148170899) (lf 8255152219) (lf 3211559)) (node (lf 1237015) (lf 69823216672815) (lf 7181475939) (lf 100065759117336)) (node (lf 1318945) (lf 125908377182341) (lf 893035) (lf 14227767363)) (node (lf 15503581351) (lf 53331750363153) (lf 2056315) (lf 15503581351))) (node (node (lf 112160656171140) (lf 12349513892) (lf 6510321749) (lf 3260747)) (node (lf 18143619768341) (lf 17114325175) (lf 1062977070778040516) (lf 1597596)) (node (lf 88521223381137) (lf 3837319128084159954952) (lf 17114718439) (lf 139651399532616)) (node (lf 128654538793122) (lf 1794259) (lf 2089087) (lf 128654538793122)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 1108007568621060246) (lf 3162371)) (node (lf 5436088337) (lf 101717107974297) (lf 15101321435) (lf 12080021511)) (node (lf 120407060603027) (lf 1153027620231119008) (lf 7047274597) (lf 139650057355316)) (node (lf 15235113123) (lf 1925339) (lf 1007667) (lf 139653412798566))) (node (node (lf 13221798021) (lf 1581233) (lf 14564368537) (lf 3260687)) (node (lf 12013723795) (lf 137450900242586) (lf 123710025212113) (lf 14227767303)) (node (lf 6375858207) (lf 46734143692805) (lf 7315742763) (lf 13893107776)) (node (lf 1026919682161262724) (lf 14832738445) (lf 2023543) (lf 1026919682161262724))) (node (node (lf 110511187370117) (lf 1466531) (lf 14967087323) (lf 3326251)) (node (lf 10256632915856606773254) (lf 11732696719070564040734) (lf 15772459235) (lf 109961363914776)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 15906726117) (lf 15301640259)) (node (lf 12416589961) (lf 14027432081) (lf 8523833435) (lf 12416589961))) (node (node (lf 647199) (lf 279253416822489110) (lf 123709890978005) (lf 3277149)) (node (lf 396330512580509704) (lf 140200551833759) (lf 1062977070777794724) (lf 14228357204)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 9372022478413690945710) (lf 15034081376)) (node (lf 7315267621) (lf 414379549934632980) (lf 572024230268092478) (lf 7315267621)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 1777753) (lf 3252619)) (node (lf 10805715085) (lf 12953526453) (lf 140202833862815) (lf 12885426183)) (node (lf 981871590655615122) (lf 1597507) (lf 15638257893) (lf 109963377180726)) (node (lf 6778298403) (lf 6241787981) (lf 549504032302579762) (lf 6778298403))) (node (node (lf 319495) (lf 3691421747) (lf 123709622493385) (lf 3227925)) (node (lf 46732801122323) (lf 532541) (lf 9445746397716005191888) (lf 15301640199)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 16846282987) (lf 126456722931776)) (node (lf 56628540203047) (lf 778319) (lf 8523800679) (lf 56628540203047))) (node (node (lf 13490069641) (lf 32988906012708) (lf 14967070875) (lf 3350935)) (node (lf 100615985504407) (lf 17114341567) (lf 8634112179769926238370) (lf 123155503644696)) (node (lf 10625612834976808763408) (lf 8486430125394151096454) (lf 69826438324327) (lf 17046683715)) (node (lf 1044936279761125512) (lf 15101206673) (lf 2056427) (lf 1044936279761125512))) (node (node (lf 1302673) (lf 531458844581478422) (lf 123709890928797) (lf 3342687)) (node (lf 119307817394327) (lf 35738356162593) (lf 4353900032388126785574) (lf 17046929534)) (node (lf 123708011454617) (lf 745551) (lf 15638077617) (lf 15436734566)) (node (lf 270242368740163596) (lf 120960776315090) (lf 140203773386943) (lf 270242368740163596)))) (node (node (node (lf 2483134469) (lf 16040583343) (lf 48933972287513) (lf 3350935)) (node (lf 11879587985) (lf 864792845495992472) (lf 1843297) (lf 1105987)) (node (lf 120956816408716) (lf 811075) (lf 1908967) (lf 123157516910646)) (node (lf 6778298373) (lf 7315628109) (lf 2023603) (lf 6778298373))) (node (node (lf 1368199) (lf 3691405331) (lf 1008925627771322520) (lf 3277083)) (node (lf 46732801122309) (lf 35738356211743) (lf 9445746397715736690848) (lf 17046683655)) (node (lf 12819095703) (lf 112713432342661) (lf 9224444023324234498218) (lf 647235)) (node (lf 11745419427) (lf 1827023) (lf 17114783927) (lf 11745419427))) (node (node (lf 86321394720901) (lf 101167217918116) (lf 1810525) (lf 3342663)) (node (lf 12282159251) (lf 140200686117039) (lf 486445941139456036) (lf 12080873524)) (node (lf 123705863954589) (lf 57729259970569) (lf 13503584176538449985582) (lf 116561655005256)) (node (lf 1342130966160039970) (lf 5704933395) (lf 8188166204) (lf 1342130966160039970))) (node (node (lf 1433759) (lf 7010591510958326464662) (lf 1008927827197329564) (lf 3342703)) (node (lf 972878685320454294) (lf 35738154827808) (lf 131407143297191) (lf 13087703092)) (node (lf 1335331) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 125358553464916)) (node (lf 486421748326367244) (lf 14967054547) (lf 9445881521099197104318) (lf 486421748326367244))))) (node (node (node (node (lf 1204357) (lf 4228243495) (lf 14966907031) (lf 141304358772929)) (node (lf 3288473609) (lf 9076653868811560468630) (lf 69825498701855) (lf 10201653272)) (node (lf 155037179559963) (lf 141300197695649) (lf 9076870068535266164902) (lf 123157382692916)) (node (lf 11476967587) (lf 1925327) (lf 974899) (lf 139653010145376))) (node (node (lf 13221568645) (lf 1450159) (lf 5973286937) (lf 3162383)) (node (lf 1543675923) (lf 137451705614506) (lf 436900846807679008) (lf 1695751)) (node (lf 2080595991) (lf 1613893) (lf 1908937) (lf 13087801408)) (node (lf 15369412773) (lf 15906480325) (lf 1859763) (lf 15369412773))) (node (node (lf 9739988966106397196292) (lf 1499315) (lf 6376087635) (lf 3227943)) (node (lf 30238247673875) (lf 69823216672799) (lf 6778806307) (lf 105563317338136)) (node (lf 35736342749209) (lf 8412670172896167502018) (lf 7315693645) (lf 14228676692)) (node (lf 15503646887) (lf 12396576851988690042896) (lf 1040507) (lf 15503646887))) (node (node (lf 647185) (lf 1499191) (lf 6510321741) (lf 3293515)) (node (lf 48930482233367) (lf 17114325167) (lf 1062977070778040484) (lf 13423050824)) (node (lf 106113677893785) (lf 114912455614661) (lf 16040911023) (lf 14227767375)) (node (lf 7315267627) (lf 1728659) (lf 572024230805094494) (lf 7315267627)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 1108004269683425430) (lf 3187075)) (node (lf 5436219409) (lf 12953526455) (lf 140202833862875) (lf 12080701492)) (node (lf 14698127515) (lf 1153027620231053472) (lf 57731273498697) (lf 105565330604086)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 811091) (lf 8338730055520019054755))) (node (node (lf 1105927) (lf 1450129) (lf 15101272265) (lf 3293455)) (node (lf 945853788618670227) (lf 1126004372394033306) (lf 123710025212065) (lf 14228185172)) (node (lf 3468267126628559306774) (lf 55530236715013) (lf 4501501009324950700074) (lf 116561118134336)) (node (lf 1368103) (lf 1695823) (lf 1040503) (lf 1368103))) (node (node (lf 13490004101) (lf 1466515) (lf 14832853203) (lf 3211583)) (node (lf 87421443301523) (lf 12953575607) (lf 15369789603) (lf 10201194520)) (node (lf 53328528744465) (lf 1630279) (lf 15906676941) (lf 15302418532)) (node (lf 828759099600830600) (lf 15101206729) (lf 17114816747) (lf 828759099600830600))) (node (node (lf 647215) (lf 531458844581576742) (lf 123709890977949) (lf 3211615)) (node (lf 396334361072549896) (lf 1581121) (lf 1892455) (lf 15033663584)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 16040960233) (lf 15301640271)) (node (lf 7315365937) (lf 396363501956268052) (lf 572022031244836926) (lf 7315365937)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 6510288981) (lf 3260675)) (node (lf 10805715081) (lf 106115288703129) (lf 17114587355) (lf 12886007872)) (node (lf 121506840682651) (lf 565315) (lf 128108608659657) (lf 12214460470)) (node (lf 55528894275619) (lf 7315529805) (lf 2056439) (lf 55528894275619))) (node (node (lf 581639) (lf 3557187619) (lf 123709622493337) (lf 3277077)) (node (lf 29138736029701) (lf 499765) (lf 8302034753247350751392) (lf 15301927012)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 16040943787) (lf 139650862661696)) (node (lf 10846928735012479320070) (lf 909391) (lf 8523800631) (lf 10846928735012479320070))) (node (node (lf 13490135177) (lf 32988906012692) (lf 14698569883) (lf 3178821)) (node (lf 10671562903) (lf 106115691372719) (lf 1876069) (lf 125354526933016)) (node (lf 10625756950164884619280) (lf 1646665) (lf 69826438324271) (lf 17047249022)) (node (lf 1044936280432230536) (lf 8265082710607389065360) (lf 2056411) (lf 1044936280432230536))) (node (node (lf 1433745) (lf 105015642841255) (lf 123709890863261) (lf 3211631)) (node (lf 119307280507017) (lf 35738221944865) (lf 4353927054535982366758) (lf 100067638165556)) (node (lf 123708011454609) (lf 876623) (lf 1153052362330144976) (lf 17046683727)) (node (lf 486421748326416420) (lf 118761551708356) (lf 9445881521099734106334) (lf 486421748326416420)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 5973385241) (lf 3211529)) (node (lf 14027071633) (lf 12819259547) (lf 53332690051105) (lf 1597575)) (node (lf 120957017759884) (lf 1614019) (lf 15638257865) (lf 125356540198966)) (node (lf 12148056227) (lf 14027432133) (lf 2056419) (lf 12148056227))) (node (node (lf 1630343) (lf 12282405043) (lf 1794139) (lf 3178785)) (node (lf 10182836929063844724740) (lf 69823350956087) (lf 9445746396616225063072) (lf 17046757502)) (node (lf 14966579351) (lf 125908377215173) (lf 1941613) (lf 1695811)) (node (lf 12282290339) (lf 1958095) (lf 2023655) (lf 12282290339))) (node (node (lf 112710479126669) (lf 12349513906) (lf 53332555817045) (lf 3162443)) (node (lf 12282224791) (lf 140200686117023) (lf 468429893160960036) (lf 12215091254)) (node (lf 106113677910169) (lf 3837319128084159971396) (lf 16040943847) (lf 123158724870216)) (node (lf 11745452195) (lf 1745107) (lf 8188035132) (lf 11745452195))) (node (node (lf 927837191354318982) (lf 9076653869361651925158) (lf 995415378645057692) (lf 3252619)) (node (lf 972878684850667656) (lf 106115691389105) (lf 9076870068535266394310) (lf 109963242962996)) (node (lf 2617548835) (lf 1695949) (lf 1153052362061512880) (lf 126458065109076)) (node (lf 1433647) (lf 14967054535) (lf 9445881518900173848766) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x523c7c33f07e5 0x61c0f2838b8716 0x14740e381d68f23 0x5b40ae807e8f27) (w 0x173c2e8838e8f2b 0x1e6622e83f88f2f 0xc4a3cdc2e900fd 0x187430d479d8536)) (q (w 0x8bc2bf461b8006 0x19fc331479f87aa 0x1e86001837d0c26 0x184a3d1c23504ad) (w 0x18a2309c0030c2a 0xc03886110d06 0x13560c484d48c2b 0x8bc0ec809b0b01))) (q (q (w 0xf5425d47a58a46 0x1ea60a882fa8f4f 0x1eae2de82e50bf5 0x1fa3d6c19104a9) (w 0x72a3d7c16302ee 0x66c12a47b18316 0x187431847b3856e 0x18c632e861d80e2)) (q (w 0x177232ec29904c9 0x11742ed47b58a92 0x1ee622e85e28f6f 0x1fa3ddc5230ec1) (w 0x69c13047bd82e6 0x9540c881d88f7f 0x1f0e120825c8f83 0x10223e2c3e307e9)))) (q (q (q (w 0xf7c20647c787be 0x1f2e12580148f93 0x3823e6c4830bcd 0x1402055c1370156) (w 0x97a3e7c4cb0a32 0xf7c20747d1848a 0x1f5615f82f88fa7 0x19823ebc47507e9)) (q (w 0x1c41be86290d06 0x45609d81148fb3 0x149414c81a703a9 0x1f7629087088fb7) (w 0x2ba3efc22d0af1 0x1da403f47e187c6 0x1d1c00a47e38d5e 0xa6414d86f88e8f))) (q (q (w 0x1f9e1a985048fcb 0x16023f4c5bb0819 0xfda3f5c3cf0c12 0x5d407d47ed8b4a) (w 0x1fc61f083f48fdf 0x9723f9c24304b9 0x6140d647f5833e 0x1fa0d6c1d903ae)) (q (w 0x70c0eb47f7844a 0xb5c13e47f9844a 0x1ff6099807e8ff7 0x92413e420f841e) (w 0x167414247ff837e 0x70c3fd82d7050b 0x2006169807e8ff7 0x17e212cc23504b1))))) (q (q (q (q (w 0x137a401c2db0b7a 0x13a2402c4c30a1a 0x165c1544807867e 0x52405c2811013) (w 0x171c3da480d837e 0xd4c2df840e901f 0x204e2e982ae9023 0x1fa40ac4cb09c9)) (q (w 0x70c03f4817842a 0x206e16782809033 0x6160eb818503b1 0x207616e82df00fd) (w 0x77240fc5a507e9 0x7760fa81fd0a5a 0x7d615a85490bc5 0x7f60e182e104f9))) (q (q (w 0x137a296c2e50501 0x4cc40b48218982 0x2002099c2a9055a 0xb8c405480185a2) (w 0x3ea405c2470212 0xf7c1fa481782d2 0x20962d0840c9047 0x17ea3e5c2490f95)) (q (w 0x96a413c4910b76 0x8b41844829802e 0x1e6e173879a9057 0xa02416c22d0625) (w 0x69c131482f8b7a 0x20ce330837c9063 0x1f8241ac4cf09cd 0xcfc27247e18216)))) (q (q (q (w 0x20e610c81d6906f 0x15fa41dc58d0bbd 0x17aa41ec569044e 0x17b241fc5870b1a) (w 0xfba2f6c5ef0b06 0x10742f7c2570b26 0x2241af48418176 0x115424d484386c2)) (q (w 0x171c2ee413b8276 0x211e26184dc908b 0x212606c8353081d 0x183e307865f06f9) (w 0x84604e821100fd 0x140232fc2310fed 0x13923fbc565038e 0x1fa425c54d099a))) (q (q (w 0xad42ee484d844e 0x18240ba84be909f 0x214e1f2840890a3 0x21562af84d109fd) (w 0x13a242bc0d70819 0x13a242cc1a9068a 0x216e265833f0a2e 0x18ca42ec34307e5)) (q (w 0xc060860d0d02 0x4d404e807e8183 0x18b433c86528c67 0x218603882cd10bf) (w 0xaa2431c2b704a9 0x96a432c247059e 0x16242ee48678176 0xd4139486989ba)))))) (q (q (q (q (q (w 0x145c282486b8066 0x21b626585bf06a6 0x3f2437c0d90505 0x5843de487181b2) (w 0xdf430c86648f7b 0x9fa332c66d0c33 0x149c2c0466d837e 0x21d605d83ee90e7)) (q (w 0xa0243bc51909cd 0x1e3243cc0d90526 0x364207487b8b62 0x21fe26184da90fb) (w 0x1c8a331c66306f9 0x37414148818b66 0x22162d182629107 0x221e0d3829504b9))) (q (q (w 0x222619d852109c9 0x1c2445c1c704fd 0x164c1f646298c52 0x21fe195887e911b) (w 0x223e06480c70c29 0xfb2448c23510c5 0x11941f648938b16 0x225e02b836c912b)) (q (w 0xfda2f0c58d0bc1 0x219244cc2610b52 0x8643fe48658baa 0xfd23fec2830502) (w 0x9ca44dc3df0856 0x14fc2f1489d846a 0x22861208262913f 0x1cda334c66906f9)))) (q (q (q (w 0xa5413248a38566 0x229e1ef83f8914b 0x103c20883e50935 0x1fee14787fa9153) (w 0x22ae2dc84d30b55 0x22b62dc856509fd 0x1962457c05703ad 0x183400146598cfe)) (q (w 0x171c2f5460d8d02 0x22ce41d82569163 0x22d6117805503ad 0x1eaa45bc53703c9) (w 0x1eae39b870f0ba6 0x107c05d888d04ad 0x117445cc2b7111b 0x22f611683109177))) (q (q (w 0x177a45fc4cb1159 0x161c12b48c18b8e 0x12041c1847c9187 0x11f40b388bc88fb) (w 0xc4a240c29b07d2 0xb7416f807f0456 0x1db4359829b0902 0xfa423e81670c0a)) (q (w 0x120645d87310daa 0xfaa462c83b04a9 0x23262ef88c78b16 0x1ccc465c19b1189) (w 0xb5418848cd856e 0x11f40b3829b045a 0x1b5a467c60507d2 0xadc46688cf1196))))) (q (q (q (q (w 0xc3a465c45d1176 0xee42bf48cd85aa 0x227c27648cf877e 0x23144648191064e) (w 0x120420b88cb0a46 0x139a240c2b708ba 0x148c44fc54d099a 0x1ecc0c88733118b)) (q (w 0x11bc1c782351122 0x1204396872708ee 0x1b02465c70f0dc2 0x23462b0838f08de) (w 0x1a1c3cb881d0bfa 0xf2c256879d0d96 0x180c1dc83d50966 0x165c2fe44b3845a))) (q (q (w 0x66c36b45fd8bfe 0x23422ffc52304aa 0x17fc2c0857f0756 0x1b2c36886c5046a) (w 0x12cc1168603056e 0x17fe02880a28967 0x8b425981750f39 0x120445d86031196)) (q (w 0xbac176807e8967 0x9fc068880c9197 0x12c3e588cb0502 0x1f2e14985bd00a2) (w 0x168c03f80d50501 0x232c2fe85fb0ad2 0x9e40e7480d8b7a 0x11bc032802901f2)))) (q (q (q (w 0x17ec2fb8561071e 0x8bc2ff83ad0f2e 0x40c25884ab101a 0x1a5c3e582930b7a) (w 0x2032032c7270e5a 0xa4c03284af02e6 0x22f2032c6970e5a 0xa4c032817505b6)) (q (w 0x125432f831080cb 0x1ebc18644ab895e 0x17ec2d1827f0386 0x1b4416d828f0956) (w 0x180c03286c70d0e 0x120445d84b30b7a 0x120611a825480cb 0xda2255c4950bf9))) (q (q (w 0x17da258c31f0642 0x178412a44b38b42 0xb6416b807e8bc3 0x1e5e2a987cc8bff) (w 0x1f2e1d283a106d1 0x10223e6c5af10f5 0x11f2227c44f089a 0xe3a23ec16702ea)) (q (w 0x15fc2c083ab0a62 0x15c11687c0901b 0x1b6c3c585210536 0x177c2f185c70a92) (w 0x1f0615b845d1076 0x21c6219829110e1 0x14fc0c8852309d9 0xcac3c585e310c6))))))) (q (q (q (q (q (q (w 0xadc11a88c9064e 0x35440c487b8836 0xc2240cc28104fe 0xfa423e822d059e) (w 0x1d9443d87230522 0x23043e0845d0db6 0x1cda23ec2b708ba 0x22ec032847d1182)) (q (w 0x17ea032c45d056e 0x16ec248842f104a 0x20742b485fc88fb 0x12be25781770f5e) (w 0x15fa3d7c145061d 0xc3a3e0c51b0aca 0xc7c1a648258572 0x21ee400830e869b))) (q (q (w 0x2002258c4b11019 0x203615c88b10d7e 0xaa245dc23504dd 0x462228c45108a6) (w 0x107c36a44538212 0x16bc44048bd882e 0xaac2d182a49103 0xaae33c862c854b)) (q (w 0xb2e165885f00e1 0x18b62df83530821 0x102e205859b0821 0x10461de83b90979) (w 0x18fe31386810c7d 0x102a42fc07102aa 0x18fc03848d18906 0x93445b85f88c7f)))) (q (q (q (w 0x42415282a90b3a 0xb5411486050cbe 0x2ec3d148d38ba6 0x233646988cc91ab) (w 0x235e11883d50af9 0x23661d083ab0af9 0x40a46dc5610bf1 0xf413e48dd80ae)) (q (w 0x102a46fc2470076 0x16f414348e181b2 0x238e01d803d0d7e 0x37e2e180df0501) (w 0x156c33086830ced 0x1754153455b86fa 0xf3c21784b48cc3 0x37414048e58922))) (q (q (w 0x23a62e385da91cf 0x1402475c59109b9 0x2ec12b48ed8b3e 0x83e04e820e91df) (w 0xd7a478c32b09c1 0x11942ed48f38656 0x23d247bc5c711eb 0x184400148f98a7e)) (q (w 0x16f42e986008c23 0xaae155807091f7 0x13fa44bc353112d 0x12e247ec5bf06a6) (w 0x224c2ef48ff8922 0xb6c30283109203 0x24161e8807e9207 0x4ea055c03b0155))))) (q (q (q (q (w 0x85c45b413b877a 0xd561908354916f 0x13522b6c3bf0ad9 0xc7c1a544d5864a) (w 0xd1e18f83468697 0x72a24dc3bd0935 0x84c3d841cb807a 0x38601d80e08f63)) (q (w 0x1621ebc3b907ad 0xc7c1a440598072 0x18ce1de86328693 0x23ea108c3bf0421) (w 0xcc06548fb85ca 0x33601980cc8197 0x11a1a8c03706a1 0xc5c19a40478062))) (q (q (w 0x12261da8488866b 0xcda245c3b50915 0xec41e34337862e 0x15761db855c878f) (w 0x6e20ddc0350375 0xd40db41b9806a 0x1f6e02b87da836f 0x7f23fcc28f0ff1)) (q (w 0x143442341fd848e 0x22d629388b4908f 0x12ba2adc3b70ab5 0xcc44744af8c12) (w 0x12c646784b0911f 0xa40cc2931031 0x18ac03840038c2e 0x189e31380708c2f)))) (q (q (q (w 0xdf2038c62f00e1 0x1a04313437d8cce 0x184634186108c4f 0x196a315c6831065) (w 0x19fc31a462f8cfe 0x18ee33f863a8c6b 0xa323c67f0c8d 0x19cc03840038cf2)) (q (w 0xdf6339837c80e3 0x1892310c6550c41 0x195432146258caa 0x192e32a864a8c87) (w 0x52326c6550c99 0xc7c00a4325864a 0xe061c08014863f 0x52191c3230029))) (q (q (w 0xc8400a4315862a 0xe261c480148643 0x5232ac69b0029 0x1d0c00a465b8e82) (w 0x19ce39d80148ccf 0x5233cc7570029 0x1b9400a467f8e9e 0x1a0e3a980148d03)) (q (w 0x5234dc6fd0029 0x1c4c00a46e58e4e 0x1b2e36580148dfb 0xe3a00ac74b0029) (w 0x241c740118022 0x4e009838e8013 0xd421c7c69f071d 0x199a1a8c3b30632)))))) (q (q (q (q (q (w 0xeec1aa46678d56 0x1a7e01e87b086ab 0xc8218ac69d0629 0xbc32a4321807e) (w 0x196e354865a8cab 0x19ca1c7c6ab071d 0x1afc33c46738d46 0x19fe35b867e8cf3)) (q (w 0x1a0a340c68b0d01 0x1abc3a346838d76 0x1a6e347869a8d17 0x1bf2355c6970dc9) (w 0x1a1c36546af8d26 0x5635980148d97 0xfe2372c6051199 0x16a412686fd863e))) (q (q (w 0x1c9e008868a8e27 0x141a39dc1130711 0x9c2281c5030b32 0x16a41fc4741846a) (w 0x1fc08482a48e87 0x167440447479002 0x1d3e2e982a68e97 0xaa23a9c24705ca)) (q (w 0xfe239dc5d70e76 0x184a3abc3ab074e 0xe223d8c2370472 0x204a404c24f049a) (w 0x16aa409c24705ca 0x16fc1aa4833899a 0x1b32466c40b081a 0x1d7a483c4250842)))) (q (q (q (w 0x241e48386d5084e 0x242636d84270ec9 0x1b2a485c5d708b5 0x1db2486c015084a) (w 0x1852487c75b0842 0x19d2488c3150cb6 0x1104244808b0c3a 0xbec17c85df024a)) (q (w 0x1602244c5c71162 0x185233ac3d50c06 0x244e3a4876b0d62 0x15ae2dc856b09fd) (w 0x13a427383a70691 0xecc3188350922b 0xfc619683f08c63 0x1c9a48bc4830949))) (q (q (w 0x4434047278026 0x2435549198026 0x1a6a48dc0130022 0x247600980110012) (w 0x2a248fc3dd07d9 0x1f62054c3dd018e 0x13d2490c485090e 0xf0c49049238986)) (q (w 0xcac26f43c3878a 0x249e05e87a0924b 0x1aba494c23f04b9 0x1c6400980090022) (w 0x24b60a886ee9257 0x185a48ec7031239 0x3b2497c2c10586 0x2462498c0330062))))) (q (q (q (q (w 0x1cb448d49198012 0x1c9e00487269237 0x24ce18d831d0b29 0x24d61db83b50bcd) (w 0x24de09181250bd5 0xf6c22f84850895 0xc6c18b83ee8897 0xec41da84a69273)) (q (w 0xc8c19285aa9277 0x8fc144825e927b 0xcc01880ee927f 0x117e22f84a48063) (w 0x9724a0c12b01d5 0x198a4a1c23f0512 0xb1431449458f62 0x5240974947858e))) (q (q (w 0x251c4478629090e 0x25260a882fc911f 0x1c9a4a5c3cb0975 0x154c29e47278ed2) (w 0xa2416d827e929b 0xbea144c5bd047e 0x14841a4494f828e 0x254e0a6861692a3)) (q (w 0x1f624aac3e50b55 0x255e3b7874d0d6a 0x24e649889390fb1 0xfaa4acc86b0d21) (w 0x1aba4adc31b062e 0xed4251495d848a 0xb6c417495f8762 0x11ae332846a905f)))) (q (q (q (w 0x1e2a332c4270eb9 0xbf24b0c7830c06 0x1d243ec4963829a 0x1d543ec49658d62) (w 0xf6c1f549678d7a 0x134c0e4850087b7 0x119446041c98b82 0x1a2437187d892d3)) (q (w 0x198c263861292d7 0x15842e785f692db 0x25c6102855a92df 0x22c21eec3dd0b29) (w 0x120c45849738882 0x25de23285de92eb 0x25924bcc3530ebd 0x154c2f349658ed6))) (q (q (w 0x16bc3cb857692f7 0x25f620c88948f2f 0x25fe06e83e71021 0xfaa4c0c4630bbd) (w 0x17aa4c1c4db0b1e 0x171c4c2c2bf0b6e 0xb942de88da930f 0x1f1a4c4c5d50c06)) (q (w 0x1fb4274498b8922 0x8f4308498d867e 0xa34141498f8476 0x12544824991847e) (w 0xdc2482c4b9097e 0x91c40d4993879e 0x8d415f82709037 0x2136117884c932b)))))))) (q (q (q (q (q (q (q (w 0xaa20c5c18b03c9 0x62a4cbc24f0216 0x52c17d418b8426 0xc7a4cdc2bd1333) (w 0x91412184eb068a 0x22924cec2630b4e 0x132c282499f834e 0x268e26885aa9343)) (q (w 0x37a4d2c3df07e5 0x103c45485a90282 0x64413148a98816 0x26a615a82f8934f) (w 0x176a4d5c32709b5 0x2cc06649ad8b12 0x13da4d7c0f101de 0xb0c3ec44f7835e))) (q (q (w 0x23ac12a49b18582 0x1ec405882569367 0x26d631486170c22 0x9544dbc0b70f61) (w 0x11741fa49b984b6 0x26f62c484da9377 0x1f624dfc15305f9 0xbf44cd82bb02a6)) (q (w 0x118433149c185f2 0x177c2ee839d1387 0x271e2e585de938b 0x271c4e049c988c2) (w 0xafc2db88ba938f 0xe4e1c987d89397 0x273620c84650949 0x26ec2ef49cf82a2)))) (q (q (q (w 0x274609f80e09377 0x1f624e9c4670fb1 0x178c2e485cb0a96 0x15142ee49d58bbe) (w 0x119c33489d78b92 0xaf430e89d508c2 0x21425349d58576 0x5042fc40858112)) (q (w 0x27662b285b90bee 0x276e23084671381 0x178c2e4854b138d 0x271e4eb89db0bbe) (w 0x276e24886030bed 0x22fa4dec9bd0bb9 0x59c3ce48bf8a2a 0x27760ad807e8f3b))) (q (q (w 0x277e2af84d10a01 0x2786116829503a1 0x278e2af84d111f9 0x184a4eec16b13b9) (w 0x8042794197832e 0x4b430b49e5840a 0x80c25484a5011e 0x40c09880fe93cf)) (q (w 0x27ae2c685dc93d3 0x27b60cd854910c6 0x3642e1842d0fa5 0x25b6262896c93df) (w 0x163e1f7858f09b5 0x23ae0cd88eb10c5 0x15042ee49f18a92 0x10c407049f38b92))))) (q (q (q (q (w 0x12442dd84130812 0x4400983230642 0xa5c12f49f5871e 0x68c3f949f7848a) (w 0x16ec25984128fe7 0x12ce1dd83bd077e 0x25562e885bb12a9 0x16fc28f83530a0d)) (q (w 0x9f6142827c8a0f 0x1412142c6eb1231 0x132c0d481a10642 0x220e12588828dd7) (w 0x2660e8809903a9 0xd3248cc2490641 0x17442fd4027804e 0x10c07849f9891e))) (q (q (w 0x1540ec49fb816e 0x27fe298856c93fb 0x28061df83bd0bed 0x17e2501c2450d55) (w 0x281e16e8a058ad2 0x9fc18881c313b9 0xf40eb4a0985b6 0x8540f24a0b8072)) (q (w 0xdb61a9836c842b 0x203a506c9dd0611 0x22dc3004a0f856a 0x1fd612187f49423) (w 0x284e0cf81a50cf1 0x17a250ac1a903b1 0x285e2da82c10ab2 0x1d1c09b886503c9)))) (q (q (q (w 0x6fc506822b00fe 0xb3c140827f0386 0x1542ff4137848e 0x1d1e505827f03ae) (w 0xfe2432c1c70505 0x19b2505c8590b4a 0x940eb466d8492 0xbac13f4a1983a2)) (q (w 0xf41414a1b8386 0xe941a54a1d8076 0xfda50fc3f707ea 0x11c400449ab9356) (w 0xd1450584cd08f2 0x6941914a0b90b2 0xb744ee4a21833e 0x17e2511c3130616))) (q (q (w 0xf5a512c5d305ca 0x15e42bf83a3013e 0x28a62e385e6944f 0x9fa515c1410825) (w 0x1e82516c283027a 0x2712517c329065e 0x54c2544a3193e6 0x3742094a33878a)) (q (w 0x143c4914a3587ce 0x134c0e085009247 0x28e62d48408946f 0x91c0e182e104fd) (w 0x26402c81d485c3 0x17fc06f807e9477 0x1dc02c87f8947b 0x28fc01281d0947f)))))) (q (q (q (q (q (w 0x963fc81c3044a 0xd7a51ec5a71479 0x14644d04a3f864e 0x71c28f87469343) (w 0x147c3f385a70b32 0x89451e4747838e 0xd4c3a385050456 0x89628f85c1038e)) (q (w 0x1d1e167824704fd 0x139a3f3c22b13f9 0xb440f245998b32 0x8541564a3d855a) (w 0x3c003838d0e76 0x792089c113049e 0x61e16882ad030e 0x85623282b31119))) (q (q (w 0x1de400980110cf1 0x11b423980128e77 0x290e19f83f69483 0x2492522c1a504c1) (w 0x1cea492c4c30a1e 0xd5239dc7790012 0x13442b54355807e 0x278e28d89e28ad7)) (q (w 0x220a51ac5c31469 0xdc31848838b86 0x291e2a788888c63 0x21da225c5cd0895) (w 0x170c43e48778996 0x276e2dd89da90fb 0x281a50dc5bd1435 0x143c43f4a078c0a)))) (q (q (q (w 0x44e2eb811290ff 0x2a2389c24f0e25 0x172c4c040a9847a 0x9614780249303) (w 0x2122375c5190dd5 0x28743fe48498866 0x25ae374896a8ffb 0x4da4b3c77712cd)) (q (w 0xa3c1124137851e 0x24861da8920844b 0x2412488c6551221 0xed41e144118822) (w 0x241618b8a2e8787 0x28224f3c93b13cd 0xbc44ea4a098b7a 0x44e005811285e3))) (q (q (w 0x2122054c0b30151 0xa3c50448498b86 0x28260cd84dc93ab 0x20dc19f84390fd9) (w 0x28be2d284e4906f 0x2652524c10f1215 0x18fc0ab49958b6e 0x9544db8a308c7f)) (q (w 0x178a4dbc2b304b6 0xacc4dc4a4b88ce 0x293e22e88e8949b 0x175c0878a3d08a1) (w 0xc0c12f4a3d871a 0x5ac02e811e94a3 0x1986299866080bb 0x1c7447a88a70e35))))) (q (q (q (q (w 0x29562dd8a0694a7 0x294c2e285c70e46 0x18408f816f13ba 0x198429f892b074e) (w 0x1c64349805d1002 0x198615b86f70482 0x294e2eb810f0551 0x90402e88010cc2)) (q (w 0x1a4c38c82b70dee 0x1ede29f87b68cc3 0x24aa52bc0650e35 0x295c52cc47908e2) (w 0x139c1d2895094af 0x11dc495495189d6 0xbbc52b4a5b88de 0xa9c0f186ae94af))) (q (q (w 0x7841524a5d932e 0x5ac52b8a5f9002 0x1a4c38c89dd022e 0x117415b88c094af) (w 0x1a4c38c86e50e46 0x173c46d4a5794ae 0x298614a831291b7 0x99408c802900c5)) (q (w 0x8c417fc2ff0272 0x1a4c38c8a610cbe 0x298623c8a570dee 0x175452e81ab1339) (w 0x14fc2a4871f0482 0x11743498a6111d2 0x1c8c52c8a570dee 0xc34118881c933b)))) (q (q (q (w 0x1b944ce4a618626 0x297a4cec6930e32 0x26744ee816b022e 0x45e52c86930e32) (w 0x175416881e1054d 0x6ac2a4871e933b 0x98c1818a5d11d2 0x298e12085d504be)) (q (w 0x1c8a038c0710cf5 0x296408b860514c6 0x45e52b86f708ba 0x6ac38f85490bb5) (w 0x295c37b845d1142 0x2542532c5c714c7 0x1bda4a8c2630b4e 0x1aba533ca571142))) (q (q (w 0xeb40d181190216 0x11442a4847b0e3e 0x114622e88e90dee 0x29a62f5820b0bcd) (w 0x299c08b8a6508a1 0x90c4ae445194ae 0x2574528845092bb 0x114652b86f714ca)) (q (w 0x198c044863b135d 0x7fc24284871242 0x277425484a50d8a 0x152c228814502ce) (w 0x1a4438888e90a8a 0x117434987190e2e 0x1c7408b871b082e 0x11742a488e88113))))))) (q (q (q (q (q (q (w 0x15f410b82a488a3 0x46432f89dd0602 0x2bc1d683a101b6 0x28f408583e708f6) (w 0x254412f81a30d5e 0x298c4ae84510e3e 0x1a4c38c88e90a7e 0x45c52b86f708ba)) (q (w 0x197a044c5c70112 0x18145118a6102b6 0x1a4c38c88d28603 0x113446c847a8743) (w 0xc3c4ee85690bfa 0x1c8c1d082d50c0a 0x45c34987190112 0x1a4c38c86e48113))) (q (q (w 0x200208bc08902de 0x14fc2f4855311ae 0x1c8c44085c711d2 0x1c6418782b9022e) (w 0x5bc304845d0d26 0x18c22941178112 0x1a4c32f823114c6 0x5bc23b81170e32)) (q (w 0xe8639185c70112 0xbfc1d085610955 0x296c08b865f0462 0x224304847702de) (w 0x1a4c38c8a570dee 0x224084811a8113 0x1c6c3308976822f 0xa9c2d387430a7a)))) (q (q (q (w 0x158c40085d503c2 0x1fc044811f0056 0x182438e87190d26 0x78630287230b8e) (w 0x46c0f0810f1255 0x45c32f887b0112 0x47c349871900c6 0x68c45041178112)) (q (w 0xadc2a486f70e3e 0xfe438d897711ea 0x1824153871d0b42 0x171c187824d03be) (w 0x1c8c32f807f0d5e 0x1b9440081090216 0xea408d86930e32 0x45c044811f00c2))) (q (q (w 0xcac20d858e80c3 0x14fc42241178a26 0x17a42d685aa83c3 0x14f438d855307be) (w 0x1c7c29f8465099a 0x171c40785dd1182 0xe8615c88b085ff 0x18243d3830f0906)) (q (w 0x1b9439144518462 0x12ae2a488f488a7 0x97c37b82b705fd 0xa84151829f1256) (w 0xa7e18482b9021e 0xa8415182ff1255 0x2972151c2b9021e 0xbfe087892b0baa))))) (q (q (q (q (w 0x25dc38d87130546 0x22402e8693056e 0x1bda02ec71d0b8e 0xa7c02e82a3852a) (w 0x47c02f871d0462 0x17603080890236 0x22402e888108a1 0x1c6422985e500c2)) (q (w 0x1c4c17f405d8d26 0xa7e15b884480c3 0x203a17fc24104bd 0xd140304451856e) (w 0x27b438f88a70686 0x1a4c15b89770e36 0x1bda030c5c70e3a 0xc04391806105fe))) (q (q (w 0x1a4c38c816f0112 0x174c52a430180ba 0x14f61aa841288a7 0x114c39180610545) (w 0x5bc349871913ba 0x186044805d0602 0xc062bf83a30af1 0x1d0a1d1c5d3140d)) (q (w 0x25dc38d811d0056 0x1abc37b82b70b8e 0x1c6409989970482 0x148c38f41338d26) (w 0xc04151850b13e2 0xc1c09985d71256 0x297c0b7871d0112 0xa940ef88b702d6)))) (q (q (q (w 0xe8c391815b0cbe 0x1744ee80610e96 0x18a099c6930e32 0x1c7c45383430056) (w 0x25dc08e871b13da 0x171c17f86f7056e 0x1d2c1d187230266 0x5ac4ee808900c2)) (q (w 0x5bc38e87190d26 0x168c503406180ba 0x5ac40080608113 0x176349871900ba) (w 0x1d3a030c2d10549 0x644132413385aa 0x247a151c9ad09ba 0x2ec1f644538166))) (q (q (w 0xf8c52c83f88ac7 0x25604a80628b1f 0x1772330c11b023a 0x11e41f9474f8b06) (w 0x64426e487b8672 0x2366159870e91af 0x9b248fc2b312d1 0x178a136c2750b0e)) (q (w 0x31c139427588ca 0x8b44674951847a 0x271c3b6495d8a46 0xef41df85fd0c06) (w 0xad439f86a7075e 0x281e15c82f8935f 0xad43ea8779135e 0x1db44cd89d2935f)))))) (q (q (q (q (q (w 0x275c3bc85cb0c06 0x15fc42285e30bba 0x26bc10f82210446 0x1a9c1d783b9077e) (w 0x26be29182b50e7e 0x1c0c12088d704c5 0x235e261850d1412 0x235a4e9c29504bd)) (q (w 0x16f450048d78a7e 0x2826145825c9403 0x97a494c28b1251 0x28f61458a23847e) (w 0x211415c85fd0ef1 0x29461de83bf05f2 0x278252ac29f0e05 0x29544f0c523034e))) (q (q (w 0x14fc4ae86050ef2 0x23ec4d7871894ab 0xef41df88450ef2 0x295439682b50a7e) (w 0x26be1c3837f0aa2 0x233e467821f14a1 0x235e28e88d70ee9 0xe1c1bf84d70aa1)) (q (w 0xad429188ce94a3 0x233e29f8a510ee2 0x25742bf88d70ee1 0xefc467872d045a) (w 0x14fc14f48cf8772 0x2576302877911af 0x15444ae899f0e05 0x1f621bfc38706fe)))) (q (q (q (w 0x270415d83878446 0x119c38c826f1336 0x172c301876d11f6 0x275c2f187790b1a) (w 0xad43a788450bba 0x1a9c1d783bd077e 0x6bc396853f0e7e 0xdfe4d788cf06fe)) (q (w 0x1f1a2a8c0a704e5 0x23ec3bc474f8b86 0x233e1de83bf0b8e 0x22824aec2b31089) (w 0x9e428449af8322 0x17f450084b30b3e 0x16cc3bc87750e32 0xefc2d685af0b62))) (q (q (w 0x206a259c3bb077a 0x206e14885c301b2 0x199a500c549108d 0x1f4445287f5034a) (w 0x1cb44f88703052a 0x199e28585230ee2 0x1c0e120828d04bd 0x199c50785230ee1)) (q (w 0xef41df88fa914b 0x1f644f289c094a3 0x177c51985470b96 0x1cfc35383af0bc6) (w 0x28ce4cd89f30986 0x54c047848b094d 0x18ac4f2866f0c3a 0x118423389c10cd2))))) (q (q (q (q (w 0xebc4f9899b1466 0xad4261873f0d4e 0x243c2d88a510e32 0x149c3b887750eb6) (w 0x127428585230a3a 0x54c30e466f8ef2 0x199c452866e8eb7 0x17f410f8a068cdf)) (q (w 0xef41df86030afa 0x1de23bac37f0772 0x12ce2d784b30c06 0x233c29187b50ee1) (w 0x1f623b8c667056a 0xe7422089370116 0x230417d852b040a 0x1f542f585e9108a))) (q (q (w 0x1dd43bc85c7057e 0xad439f86a7075e 0x1db425987710e32 0x952259c6670cde) (w 0x10a43a746678f62 0x96a1ddc3bb077a 0x19be05b80f10032 0x182a3a7c223137d)) (q (w 0xef41df822d11f6 0xebc15a89c68ee3 0x1db410f873f0d4e 0x1ed6116872c8eeb) (w 0x15ec3b887190eea 0xee41bf84b30aee 0x51425b4771877e 0xef446082fd08ba)))) (q (q (q (w 0x1cb410f82b50772 0x182430184310ef2 0x12cc2bb857b0ee2 0xef61df83b906fe) (w 0x1f6423183bb0ed1 0x275c16087190a96 0x51c4d487d5108a 0xad446082fd029a)) (q (w 0x1824301872d0ef2 0x87c39f86a7075e 0xdfc25985770af6 0xef436883bf0772) (w 0x54415a82fc875f 0x1db436887b5043e 0xdfc259857b075e 0xdfe1de83bf0772))) (q (q (w 0xfda1d7c3e30645 0x59c18443b987be 0x170c13f43bb8522 0x61e0c382a8877b) (w 0x30a1dfc3030f85 0x1852259c0030c6e 0x1194446417f82fe 0x1a9e1ad84f08c2b)) (q (w 0x186e05880b70c35 0x21e2368c1a504c9 0x21d238cc5c3048e 0x91c141472d8656) (w 0x12941ca84a68e7f 0x1da61a78360872b 0x1db623783e51491 0xa023b8c42b0f1d))))))))) (q (q (q (q (q (q (q (q (w 0x75a182c307060a 0x1b823bac09b0142 0x93445547798566 0xcf41b647b58ba6) (w 0xacc39a433d809e 0x1e561bf879486db 0x200203fc37f00fd 0xdfc3de480186fe)) (q (w 0x197e1bf865e8f7b 0x20623fec37f0ff9 0xdfc406481986fe 0x1b961bf86e4901b) (w 0x234a257c37f095d 0xdfc40e487986fe 0x1e6e1bf879a903b 0x83a452c37f1195))) (q (q (w 0xdfc2ff420f86fe 0x4e1bf80128bff 0x22008c37f0021 0xdfc426400986fe) (w 0x22ae1bf89dc909b 0x2752454c37f1151 0xdfc50548cb86fe 0x4de1bf8136919f)) (q (w 0x2832469c37f13e9 0xdfc520490f86fe 0x271e1bf8a60937f 0x1dc2112c37f0449) (w 0x14fc273437f87be 0x27464e884088ee3 0x26ea4eac24f0029 0x11741fd49dd8b06)))) (q (q (q (w 0x1cb620e872c93cb 0x116a4f9c5650a01 0x6443b849f5821a 0x281e10189b48ee3) (w 0x3ba505c2b905f5 0x1cb43c14a0d8256 0x230a396c5850ef6 0x29063978a338176)) (q (w 0x1fa208c7950821 0x17e424c8a518ad2 0x103a52ac8a50bf6 0x1e0252bc03b007e) (w 0xf7c5214a5b842a 0x16aa52fc42b14bb 0x18c41b04a61848e 0x19ce00986728c63))) (q (q (w 0x2772530c5d314c1 0x22b2531c3df0856 0xac453148ad8a36 0x299606280ee94c7) (w 0x65e4db81971461 0x26de12b80b70162 0x16042bb803f0421 0x10a44ee4a3186d2)) (q (w 0x91c2964a6787be 0x29ae2b289da8a5b 0x4400980090d05 0x18142b2880294db) (w 0x44009831e9007 0xd141a1838f14df 0x16162c2897c94e3 0x4400480130029))))) (q (q (q (q (w 0x29ce21784bc92fb 0x1f1a53ac34507ed 0x26fc00480110642 0x24624dfc4730852) (w 0x175c53849198496 0x37437584e914ef 0x24642d585010a6a 0x71c4d0851910b2)) (q (w 0x16b43e684cb1102 0x282c1434a7987be 0x24644518a791417 0x268439b815110b2) (w 0x16b444081c70a32 0x296c2d787cd0996 0x21ea52dc5af0e6e 0x26da43dc3df0856))) (q (q (w 0x1d5435e85830b0e 0xacc52d878b0eee 0x16bc3c385af0e6e 0x16b41478746936f) (w 0x22044db87cd038e 0x296e53884e8936f 0x1fa461c2b31185 0x24644d04a798386)) (q (w 0x91c14349a1838e 0x101c47d4a7b85ca 0x14742b2850314f6 0x21644d085aa91f7) (w 0x224d0c5190996 0x169c269893d067a 0x14142b584970be6 0x147c2838a570812)))) (q (q (q (w 0xf7c215897f06a6 0x100c50545f3838e 0xacc2d6815113ba 0x144c4f8440387be) (w 0x100c3af878312ff 0x140428185a70996 0x14742d681c70be6 0x20ca201c9b70aca)) (q (w 0x27d24eec5cf049e 0xfd453883ff0ba2 0x1abc4ee8a590b1e 0x22fc46785010382) (w 0x159428e83df0996 0x65e15981968b1f 0x2c40cb858f0e3d 0x1c5c36f88c3016e))) (q (q (w 0x100c38e86910e22 0x16cc4db85830b5a 0x29c42e788328807 0x125c2ef845d07f2) (w 0x160c2d6824b146a 0x14ec538458f87be 0x63c27485ab12aa 0x6fc12484cf0342)) (q (w 0x148c467858f0d06 0x2dc05881970f12 0xf7c53183551186 0x1e143a887730de6) (w 0xacc20187210d72 0x16c44db85830b5a 0x132c4f944038b66 0x163e0e3853b8a32)))))) (q (q (q (q (q (w 0x1ca42c7897f0e65 0x100c39a870f0be6 0x26dc2d685b10b66 0x141450c89188807) (w 0x200a2c7c5a7038e 0xb6c147827f0b46 0x200e2d685f3838e 0x161c12a87710bb9)) (q (w 0x17436f47718b06 0x100c4db880300bb 0xf43a348038b66 0xc2a09bc28f026e) (w 0xb6c1478605045a 0x16c42d9872113bb 0x100e4db84031006 0x1612401c2b30e5d))) (q (q (w 0x161620188030176 0x16cc2018a330e35 0x14ec3be49f18b0a 0x230c05b80b1032e) (w 0x28cc3b387450d5a 0x160c2d681c71482 0x27c42c28403136e 0x65c519877e832f)) (q (w 0x65e2d884030b0a 0x14043af84cb0e59 0x71c28e85650a0e 0x16b40cb87850e3a) (w 0x16cc2d88403136e 0x65c2f9805c832f 0x100e2d985ad136e 0x100c39081370de5)))) (q (q (q (w 0x16b42d885b3032e 0x100e4778780832f 0x100c280ca67032d 0x100e15b85af0b0e) (w 0x140a283c8ed13b5 0x26fa29dc51d0aca 0x1474283458588da 0x17ce20f86648a0f)) (q (w 0x15942d68507032d 0x141a0cbc403038e 0xadc28044038aca 0x16cc477871a8a03) (w 0xadc2c381970a02 0x1404477877e832f 0x161c15b81970b62 0x14062958970832f))) (q (q (w 0x3e2283c04b01fd 0x9f4141858f041e 0x161e0258293038e 0x1fa2c7c1650205) (w 0x14c2c7466580a6 0x163e4198a7080a7 0x1cb650e88a51031 0x230e03f88a501bd)) (q (w 0x1e4a050c0a10af1 0x160c4bb4793909a 0x234e00488d291db 0x19fa4b8c47114e1) (w 0x26de00480110026 0x1fa4dfc16500fd 0x3f408180d700a2 0x27d600886ca93e3))))) (q (q (q (q (w 0x3fa505c1c500fd 0x125c2fb4a1981a6 0xffc27f4a338ba2 0x57c03f4a418bee) (w 0x174c4cb4a5982e2 0x174424b860094c7 0x22a448c828294cf 0xa0c124867894fb)) (q (w 0x161c53e48839106 0x161c4414a7d8a3a 0x1afc14981c70a3a 0x1b6c44085ad01b2) (w 0x27d22c3c5af032e 0x47a440c0090026 0x125c429405f80be 0x15ac1b7839f1256))) (q (q (w 0xd4c02b851f112e 0x210c02348538866 0x16b447d484386c2 0x1dc2441c1c70b0e) (w 0x220c46c84cb0a32 0x25fc38a45198b66 0x161c0cb86c510a6 0x1dc62d988830b5a)) (q (w 0x1c7a47dc10b015d 0x16cc44187710a32 0xb7452089f08a33 0x24ac18885cf09a2) (w 0x14741808a271466 0xa6c3028565045a 0x1b1434988530a32 0x16cc0cb85ad1106)))) (q (q (q (w 0x215c03f45198b0e 0x1e7c2fe85a10432 0x14743018a6b0806 0x1dc621884910aca) (w 0x146444186c50d26 0x16cc0cb85ad0b0e 0xd5402b80fe8a33 0xa4c06c842d13de)) (q (w 0x364149852c8b0f 0x1b642d987210f9a 0x14642d885ad032e 0x9840d28a1e832f) (w 0x2bc09d8a348a33 0x1ff22d6c3e701ba 0x3443f047cd82ca 0x3d43e640d1848e))) (q (q (w 0x29a42ad85e681eb 0x28b407b87928ab7 0x1f3615a896881ef 0x3da3f0c2c31331) (w 0x1704123873f143a 0x1bb207bc293038e 0xe4332485392d2 0x215e11182fc8ccb)) (q (w 0x1bb2441c2b10e15 0x127c17d492b885a 0xc8c515807e9333 0x86407c804b00a2) (w 0xa0c07a85ad037e 0x170c1498a1d0502 0x86612380f581b2 0x9f646f8a7904f9))))))) (q (q (q (q (q (q (w 0x1c620b2c16501f1 0x1de442942818742 0x104c2d480f50dba 0x170c06c82810906) (w 0x3d61f480f706aa 0x3d20acc159137d 0x1440b240f58866 0xa0619186fc82cb)) (q (w 0x9f210cc2191255 0x9f614981651016 0x3d407b83550431 0xb8c03f40f58866) (w 0xa4c0b281fd04fa 0x3d638180f481ef 0x8660cf81a50d15 0x694355428384ca))) (q (q (w 0x1acc07b43a1833e 0x88431f40f78dde 0x16b617d82f90116 0x3d607a80d901ed) (w 0x3de0cf81a50029 0x9f41718a1d00fd 0xa4c0b2824703fa 0x3d437a85c301b2)) (q (w 0x7f633b855c81eb 0x4ec24d844d0235 0x16a448c887c84fb 0x117e242845e8cef) (w 0x1bf62bd83c10951 0x1ff23bcc521106d 0x36407f80fd012e 0x13448c40978b86)))) (q (q (q (w 0x3f615886dc809b 0x202e19f852106d1 0x25c07f804d06a9 0x1362e180d91152) (w 0x230441bc45d1045 0x21f615b896890a7 0x1cfa454c3d306dd 0x13239fc03b007a)) (q (w 0x29f2026c29301ea 0x71c2e0829301b2 0x3d402685c10e7e 0xc7c1fb404d8526) (w 0x291401d819f1442 0x287a07ac0ff04c2 0x9840cf81a7075e 0x3fe02b804b0072))) (q (q (w 0x2fa1d7c3e711f5 0xeba001c0030c6e 0xac1a543af849e 0x237e53883f88e7f) (w 0x23ee019803504d9 0x28e23adc14b0eb5 0xafc45849198b3a 0x23044cc89849257)) (q (w 0x23024ccc5c7057e 0x26624dfc45d056a 0x171c49949f5856a 0xf7c15b89ba9267) (w 0x18ec06549bb8b8e 0x1ec40c982548197 0x18443a786288c77 0x67c0d286ae8e9f))))) (q (q (q (q (w 0x289e14c82fe943f 0x1043b44a2b8dee 0x17b20eac1d50a0a 0x1efa282c3b7076a) (w 0x69c32e45ed8532 0x1f4436886aa8cbb 0x1f9437c87698fea 0xa0e3e882828f7f)) (q (w 0x23c2544a358532 0x1f3443e87be9473 0x14c4f4807e8f7f 0x1c6c4fa872e80a7) (w 0x12023dfc04d0f7e 0x69c28c49e98336 0x3fc07a451984c2 0x236442940f58532))) (q (q (w 0x214c15b899890a7 0x214e3df804d085a 0x13442989f50ded 0x10b44dd4853944e) (w 0x214c3df88d98df2 0x214c14c87688f7f 0x48431f47698f7e 0xbe417d82010116)) (q (w 0x214e12282608f7f 0x1d044e582b10f7d 0xafc358876b01c6 0x1343b4871d0e62) (w 0x266615889e88f7f 0x26ee3e880f704c9 0x1efc4e5c7070532 0x8040bf47698ed2)))) (q (q (q (w 0xbe417d88bb0116 0x1d3e0c9874e82ff 0x2f405a817f0576 0x284c13247bf8902) (w 0x290614c89f58fa2 0x2702535c1ab04c9 0x5fa53cc1ed0a96 0x5fe00f8741014e)) (q (w 0x178c2e485cb14f1 0x1d5435e84810bbe 0xe1c4e04a798eee 0x237a53ec99b13ae) (w 0x237e2d085d70baa 0x12040bf82bb14f9 0x29e423384611336 0x1ddc3aa86bd04ae))) (q (q (w 0x1eca53cc2350f0e 0x228c53c4a7f846a 0x1da439b804d0e46 0x27041108a7c809b) (w 0x134520870c94f3 0x22f4369404d8ed2 0x21d43644769884a 0xc6e18d83170e8a)) (q (w 0x21c31c80cd01dd 0x8e405b892f0c22 0x95412d89b9046e 0x198a066c2bf02a2) (w 0x21d401187b113ae 0x164c231846904b6 0x22f431cc257111a 0x1dac3a486b10176)))))) (q (q (q (q (q (w 0x13415b891f0daa 0x25740f680cc90eb 0x109417e87e10f52 0x1d143b3880302a2) (w 0x21d4369877b0d5a 0x118c4a240cd809a 0x15ea43ac8b304ae 0x275c43a491f879a)) (q (w 0x21604280ee90eb 0x15ea1c3c9d7070d 0x81c27949458aa6 0x1cbc23288b89373) (w 0x13406687310d8e 0x106620c8030819b 0x1ea245cc241054d 0x151c2ed4a81856a))) (q (q (w 0x15062a085da8a8f 0x2a0e1f380dd0819 0x20d21a4c02b0691 0x28f438e48358346) (w 0xfa40668707057e 0x3363e685e505de 0xbec1108147070d 0x2a1623484631352)) (q (w 0x1ac43b582b51182 0xbbc02686d50e92 0x33606687cd0bca 0x1a023e6c5c11115) (w 0xc74278488b834a 0x6241924a878632 0x2a2602881028313 0x1fa545c1690205)))) (q (q (q (w 0x27f6293884d13fa 0x21344fe81c303a1 0x4840bf4a8d8a4e 0x46c1d48094951f) (w 0x51c4a94095823a 0x496092863e92a7 0x19ce00880090ce5 0x21ba548c46f1491)) (q (w 0x11a42a3486f8b86 0x2a2e02b8a8a8a8f 0xbe4244c2050911 0x171c2f480cd093a) (w 0x2a2e21d8a8a9527 0xbec3d18a8f0901 0x8e412b4995932a 0x73a05ac0b5151f))) (q (q (w 0xea439f41cf80a2 0x14b62de852c8e7f 0x28ca53dc5bd14f5 0x16ec5334a338b76) (w 0x1da624e876894cf 0x22ea541c5c31505 0x65c3a048bb832e 0x29862de8a608e83)) (q (w 0x22724e3c605138d 0x147c19e489d832e 0x225e2198896867b 0x1cb2201c5bb0805) (w 0xa6407f472d8526 0x1dc62dd877081ff 0x268252ac5bd14a9 0xc744b649a18b82))))) (q (q (q (q (w 0x25b615a8a7c863b 0x1d3a1c3c2b5070d 0x147c44b474f8562 0x1cb62de872c8a3f) (w 0x23c244bc2b713d9 0xadc43a48f18a26 0xe1e110838690eb 0x1d3a0bfc25302fd)) (q (w 0x22c09242538332 0x222a092c2fb05f2 0x20fc138474f8fea 0x24f2093c129024e) (w 0x2192094c0090026 0x1f3241fc28b0b82 0x71c14347cd8516 0xd427a48658b82))) (q (q (w 0x14343b04037806e 0xf8453844f58a22 0xfca445c3f507f6 0x16842ea85d714e2) (w 0x24f60c987a087e7 0xfea4f6c02d063d 0x169c1314a7d868a 0x2a5e2eb85aa952b)) (q (w 0x20ca54cc54f09c9 0x151433448338baa 0xe742354a9b8a96 0x2a7642288c113ae) (w 0x2ec420832d10e9 0x91c0d38a08865b 0x28262308a9a90eb 0x23041ce84410a01)))) (q (q (q (w 0x153c2764501908a 0x104c055845a89db 0x2a861278320953f 0x9c2299c5330559) (w 0x69c4c64aa39076 0xae438c4aa58a4a 0x283c38f86d7154f 0x3343694aa9857e)) (q (w 0x16bc2f282ef009a 0x2c00286ca819b 0x2ab650786d69557 0xacc549c5af1525) (w 0x1c0e3818aac955f 0x1c0434682b51525 0x203a381caa90e06 0x492556c7030566))) (q (q (w 0x2abc3814ab1840a 0x2aa455686b50ede 0x21fc0f689248e07 0x2ab6293857e924b) (w 0xbec12a858d126d 0xf6a557c19b0b5a 0x2ac417c43db88c6 0x23ec28288b10bd2)) (q (w 0xad424e85c70b5e 0x1c0c38f8aa9019a 0xa645454505941e 0x12742d78aae8e07) (w 0x1ab43b38aa9019a 0x1b4c51a87050efa 0x28d438282b10a0a 0x13b2282c5050da6)))))))) (q (q (q (q (q (q (q (w 0x64c43144ed8676 0x772545c6130f62 0x20c54580010332 0x2a6c3ec86630c9a) (w 0x2d442289d705fa 0x23042318469070e 0x1b1443a86c30003 0xb0c1608505057e)) (q (w 0x20e34286c90d9e 0x96a0eec9450bcd 0x2a2c05e85058332 0x1a140418a928c9b) (w 0x1c42041c2b50d9e 0xafc15c80010e32 0xa9a000c2c10586 0x404141e383c6))) (q (q (w 0x251638c86908003 0x20c15f80010572 0x2a4e38c87168003 0x2a4c0008aa71455) (w 0x615f82b90106 0x190434cc6990c55 0x88449b81570c7e 0xbe417d89d70446)) (q (w 0x16bc460846308d2 0x24d4066849d0b8e 0x600085c70b5e 0x2992066c3a90691) (w 0x175429941578082 0x14ce0cf82628693 0x63a320c28b1519 0x154051418f837a)))) (q (q (q (w 0x24bc4a988568147 0x24d62e38934837b 0xe1c4ab88750e21 0x275c17e80310446) (w 0x20c6418895694cb 0x118c2348a65029a 0xad446089d7141e 0x24d416082c3057e)) (q (w 0x299612085af083e 0x7b41c388670df5 0x211449a82fd0062 0x230423484630b5e) (w 0x26c2546c41f056a 0x24e405d868d0df6 0x11a44eb8a8d029a 0x24d415a88c108c6))) (q (q (w 0xb0416185af083e 0x283c41849b194ca 0x11a4102852b0482 0x230442285e908c6) (w 0x51c17c808b0b8e 0xad42d789b105f6 0x1a3437d83869063 0x81429589390176)) (q (w 0x21142f4846308d2 0x22c49a85c71182 0x26c417d814705f2 0x20c415a85af083e) (w 0x81630188268117 0xe6c30c452b8ba6 0x178c464895b0b92 0x1e82418c9810bbe))))) (q (q (q (q (w 0x60e4c0883b0306 0x259a49cc20305f9 0x119423489650a56 0xe1a4d8c2230116) (w 0x23244ad85e30736 0xc44c089d71362 0x26c620f82b9057a 0xb3443086990c9d)) (q (w 0x76c4d381fa8d33 0x188c02d8241054e 0x8143aa41fb8c1e 0x17640fd460f8e92) (w 0x188e43a878283f7 0x269e2a489db0e3a 0x1c8c532c8750f15 0x7ec2ee8549134e))) (q (q (w 0x198c309817d116e 0x275c12082a70c1e 0x11944c080b30172 0x5f620f80eb08d2) (w 0x1c8c0fdc54914c9 0x269e2e285d30bba 0x1a64034812b02f9 0x275c4c082b908d2)) (q (w 0xd74353417d934e 0x196419b81bb0aba 0x5c0c186490cf6 0x3ac229837d0cc6) (w 0x1a4095831701de 0x7b40f386991192 0x160c2c4854b0a92 0x275c0be85df0bc6)))) (q (q (q (w 0x88c4d8841f1302 0x5f649c82fd0116 0x62a0c1c54b0bc5 0x7402d41bb8a6e) (w 0x1fa00ec1f903ee 0x234c006847700be 0x180410b8537116e 0x60a02dc5bb0922)) (q (w 0x42402d405f88d2 0x259c52982a9054e 0x275c02f896512d6 0x22c13382bb1302) (w 0x51c0a282410572 0x16e0be8151029a 0x189400e85490c45 0x26044eb805f0cd2))) (q (q (w 0x76c10287490e3a 0x53412082b9054e 0x16c0be82f502a2 0x18940fd801c83cf) (w 0x26044eb805f0cd2 0x76c0f387550e46 0x90415c808b054e 0x16c0be82f5029a)) (q (w 0x26044eb862a803b 0xe444d382bb0c52 0x175c35e87550e76 0x22c00e85d30baa) (w 0x760be814d028e 0x7202dc483139d 0x115408a401d856a 0x22c2958776822b)))))) (q (q (q (q (q (w 0x76e0a8893a82fb 0x107c0be81e78ed6 0x28a00ec01d0572 0x258c3ec40a3909a) (w 0xe4a0fbc9d7070e 0x177c464808f0b92 0x107c25489491302 0x1802047c15108ca)) (q (w 0x125452841f98aca 0x7ee30185fb0bf2 0x22c16688310ca5 0x27321aec465083e) (w 0x2524101835d025a 0x11f429e435d82a2 0xdf624885970b42 0xe463ca84770f4d))) (q (q (w 0x17f425d85690f29 0xdf21c9c3cb08ee 0x17f41c985650076 0x1c721bec6030922) (w 0x14aa1c9c6f7042a 0x23c383447d8572 0x2354380868d0df6 0x11f41c982bb057a)) (q (w 0x1e82047c2b5003a 0xae4102447d9302 0x173c1be891c840b 0xae410286dd0ba2) (w 0x48c4a04205803a 0xcdc037832c86fb 0x18343278657059a 0x177401184d90c22)))) (q (q (q (w 0xdf4498831b0bde 0x8dc11c846910ce 0x107c12b88b30b1a 0x99c04583e901c6) (w 0x81415980bb011e 0x99c15a835c840b 0x8143838701011e 0x107c31c408f803a)) (q (w 0x1dac15980bb0473 0x85610a86b10e92 0x8e2047c205011e 0x228c3aa87770d7a) (w 0x1c3404580bb05de 0x76045808f003a 0x23e35881510831 0x8161c780110251))) (q (q (w 0x8e602f8981070d 0x275c4b2817d03ed 0x884307805f1302 0x5340a888fb0116) (w 0x7417d82f9028e 0x17ec02d871c82fb 0x1c7202dc5bb104e 0x1ea402d81f78c06)) (q (w 0x234a02dc01d02fa 0x11bc1c8817d8ac2 0x252a196c7950f4e 0x1584102833788ee) (w 0x12443b6835d8bee 0xbec0a282410b76 0x1d2411c4391803a 0x51c47d839103ce))))) (q (q (q (q (w 0x7417c82fb02a2 0x124419685f68723 0x1b8c37482388833 0xbec17c81470722) (w 0x10621c8c01d11f6 0x10662dd86df0d26 0x1e6c20c87a90e39 0xba400e83910d26)) (q (w 0x743d4439185ce 0xbe40a382388833 0x10643a4823985f6 0x180c00e808f03ce) (w 0x174c02d841f0722 0x23e00e82fa80b7 0x79e11f828b1439 0x1e9a02dca3d00b5))) (q (q (w 0x9fa1aec35d08de 0x1e541ae439185ca 0x17dc2fd85690f36 0x276c174817c86bb) (w 0x180c2e9876d104e 0x23c0a283370922 0x1b7a047c6030922 0x23e04786dd11aa)) (q (w 0x106438388d50725 0x174c1ae408f811e 0x23e02d808e82fb 0x1c0434686fb0471) (w 0x2a144464337803a 0x8cc0be435d803a 0x180c37386a311de 0xe4e2e98a5482fb)))) (q (q (q (w 0xe4a23bc603005e 0x1e9c23b835d0d52 0xbec446814508ba 0xd762488603003a) (w 0x5f41ae83171081 0x5f619b85bd0922 0x180c1e7849114e5 0x7417d8145066f)) (q (w 0xe4e30188e486bb 0x23c02d835d02f9 0x106410a8706811f 0xdaa02dc05b011e) (w 0x1e5425d408f80aa 0x2a7a0bec5690ae2 0x1e9a10ac3e5092e 0x22940fd435d82da))) (q (q (w 0xf4c43944198b7a 0x1fc3cd8a0488ef 0x1af400e823889b3 0x16c04587550eee) (w 0xf9424b840c803b 0x22e4d684dc80b7 0x2a4211cc2b50039 0x247c03f452b891e)) (q (w 0x104641e84108a6f 0x14f644881991369 0x19d22c1c4291315 0x1f8c393822f0a9e) (w 0x14f2306c5690ac2 0x228229ec8910326 0x133c45b460f834e 0x95c0588a8a8c47))))))) (q (q (q (q (q (q (w 0x163423386630c4b 0x172c4eb85dd0bc6 0x298431188128c73 0x1772311c3e1021e) (w 0x95c05b86398c72 0x177a324c2b513d6 0x29342c6866308c2 0x7b4329c2b510c6)) (q (w 0x189232bc54b0a8a 0x172c4e246258f62 0x15243be467b8cc6 0x192432b89488d33) (w 0x14ee0e3853a8c93 0x104232bca711531 0x149c1e7843508ea 0x1a9e21488fe8823))) (q (q (w 0xfd239dc24b11cd 0x2423b6c3f712e2 0xcb43764091808a 0xb9c17487e300e6) (w 0x8e4248882713b6 0xbc43d4432d8ba6 0xad40a882fd0446 0x8e4196877a8f2b)) (q (w 0x1ab43b3871b0f2a 0xa9a196c2390e8a 0x17e413f81bb8376 0x8fc2de85d305ca) (w 0x16023d3c32d0516 0x125430647b18a9e 0xb942fd85f913f2 0x1df429185bd0ba6)))) (q (q (q (w 0x1dea306c239112e 0x1e9c382860d0c92 0x1d143568767065a 0x1dea196c239056a) (w 0x1ab43b387950c06 0x136a306c2390e8a 0x3bc261892306b6 0x1444291877d0d32)) (q (w 0x1904024875d03b2 0x86434581af0b62 0x19b413f80c50efe 0xb9429687cd0e76) (w 0x230c11780750b7a 0x79c145823f1436 0x10940a885bd0472 0x2c4230893c8093))) (q (q (w 0xe542528653016e 0x21840a8812d06fa 0x88c11087a913ae 0x10940a882b505fa) (w 0x79c024870483cf 0x183438d86030ef6 0x1d9c3568745065a 0x100a024c5e50472)) (q (w 0x4c41aa83d51416 0x16143538393096a 0x16ec52b858312de 0x10a424883df0fd2) (w 0xaec11089a88433 0xbec15e853c865b 0xd6e17e82230442 0x100e31281991499))))) (q (q (q (q (w 0x22822c2c2190091 0x9042d5860f09aa 0x17e42b0856507be 0x1e5226ac5bb0ba6) (w 0x18363c287510ee6 0xad417d82b909a9 0x15243dc811a89ab 0x183c07b87830216)) (q (w 0x544496860f9142 0x12415a84d5028a 0x178c22e881e89ab 0x16ac55287830a92) (w 0xf7c2dd85d30482 0x13562c284d48c83 0x19264508a6301ed 0x1c1c3a4876b06b5))) (q (q (w 0x14441e3435b8062 0xbc43138a870cd6 0xd6c49d8395094e 0xc417e860d0446) (w 0xbc615e85b3065a 0x1d243b586b10a79 0x5341cac1510e0e 0x154c2b2848305e2)) (q (w 0xae415e85f90bf6 0x100c4a943c7865a 0xbec38387490ed6 0x14f619687a911f6) (w 0xf1e29e85d3078d 0x1541e6833906e1 0x125c24c807f12fa 0x17e42fd85610ad2)))) (q (q (q (w 0x16ec52b82b90ba6 0x1d021b8c52707be 0x1c1c1b882fb01ce 0xf1c20a8425120e) (w 0x135415a85bb01c6 0x215a073c5850092 0xaf44a74371829a 0x22845318a1e878f)) (q (w 0xf363d482b90dbe 0xad438e81e70dee 0x39c38886910e2e 0x2632073c5850bca) (w 0xe943f644d58322 0x13ec4ef881f040a 0x174c12085ab0a3a 0x16ec02d87d307be))) (q (q (w 0x24ec3a6879480b7 0x2a9401886410a1a 0xedc038855c89f7 0xd5427d84f080e3) (w 0x1f4c02d834f0c1a 0xf7c12085ab0982 0xc403885bb0ba6 0x16cc19683c713ae)) (q (w 0x81202dc5e506e2 0x1fb445b83a514ce 0xabc0c6853907ea 0x16ac071805b0156) (w 0x16ec2e983df0482 0x1d343b7879480b7 0x144c30684cb0f06 0x1d643ca434f8a22)))))) (q (q (q (q (q (w 0x15863af84fb8e72 0x244c05280f704c5 0x6cc07780eb002e 0x9ae12084f304d6) (w 0x8140e287570a6d 0x183428e856b0a06 0x13042d986b304d6 0x174c1ef82410b56)) (q (w 0xc52135c5bb0062 0x22841d7819f034a 0x24ec3ca43af8dc6 0x125c24c826b075e) (w 0xf7c2dd84130be2 0xd52135c031065a 0x7e62dd83ff03f2 0x63429c856903c9))) (q (q (w 0x2ac20082af0c02 0x15841a781f904d6 0x16ac038805b0856 0xc410f85d30482) (w 0x16ec2f280e305fa 0xcb41b8860307be 0x16e15c89d7078e 0x16c0a886491259)) (q (w 0x183a02dc6030572 0x1ea437782fb028a 0x81202dc60300b6 0x15ac40f8a670f96) (w 0xf7c2d5856512f2 0x14344d540ab8b76 0x1e0c2a480ab0c1a 0x9042d58aa50982)))) (q (q (q (w 0x16ec17d82b90ba6 0x2ae29386b107be 0x81408585390559 0x228423885ab01ee) (w 0x21ec1fa82410ba6 0x241c21380ab125a 0x38c02d8415084a 0x16e30183df0b76)) (q (w 0x132c22e87130b55 0xbc42528523119e 0x27a424586e30e9a 0x1a7437d85d30ce2) (w 0x1e54155807106f2 0x17941ad80311276 0xaec1b883df0b76 0xe544eb853d057a))) (q (q (w 0xdc429e82bb057a 0x120426a896080e3 0x241c383852713d2 0x16c0388415084a) (w 0x39c2f280e30c06 0x1c7202dc2b50092 0x1c615a8603079a 0x1c437b81e703ed)) (q (w 0x1c5c34887110bca 0x1f5a02dc0e700b6 0x2832038c3df0852 0x296402640ab8246) (w 0x148445440e782e6 0xbe43d4848881ef 0x171c15981970bd2 0x6362e789a28247))))) (q (q (q (q (w 0x8142d585390ea5 0x11e41ef84710ba6 0x29120fbc23f0b7a 0x622102c23f0516) (w 0x29844cb88e3005a 0x179417285d31142 0xf7c0fb83f9047e 0x6ac0d18322805b)) (q (w 0xaac338848a8313 0x1294096893b0062 0x1fda096c151084a 0x27120fbc5bd0a3a) (w 0x16e44f9426b93ae 0x1ca21a7c51d05e3 0xd7420c435b8a26 0xd762e8846f091e))) (q (q (w 0xf8c1fc810b0129 0x178c2338662812b 0x16f41c8437993ae 0xe5615f89948723) (w 0x26ca041c0830da5 0x127c17e43af8a26 0x16bc4eb83870ab6 0x118423385c70fc2)) (q (w 0x140417c43c79182 0x171c2d788b10bd2 0xffe2ea85aa879b 0x29da200c5c90a81) (w 0xae445d44278baa 0xfc605c83f08913 0x3be022814f01dd 0x1a5c245c2b30d1d)))) (q (q (q (w 0xd0419c8a6e893f 0xf9c069840e8673 0xac1d4834c81a7 0x2d411b89268057) (w 0x275c12d805f1302 0x2604331434d90c6 0x2a2c02fc9d700be 0x140605a80bd09ab)) (q (w 0x1a5439587250699 0x66426a434d856e 0x1cac39280b5069a 0x11f21a6c2b70d2a) (w 0x2c4547447d816a 0x6362dc818c8a6f 0x100a299c2430a65 0xbf229ec7510d72))) (q (q (w 0x1ae429e895303da 0x29340de453d8ee6 0xb043b987510d72 0xf34160895d0a7a) (w 0x28242ee453d8ea2 0x1de43b145418bbe 0x158620b84210efe 0x16162a6854f0011)) (q (w 0x29b22f8c2b70bb9 0x2306c5d70baa 0x644431401d803a 0x148c2cf86568c1f) (w 0x18362eb85d50c1a 0x5fa313c4750de5 0x73c39646419336 0x6fe1498249037e)))))))))) (q (q (q (q (w 0x1dfa0e7c0710de5 0x15244de42498002 0x25d42094649856a 0xc3416c865e8ca7) (w 0x1b943c6466b8626 0x8a6114830a8ce3 0x1e3234cc16f0de5 0xe4a353c5c705aa)) (q (w 0xbfa1c9c337095e 0x14fc47444af852a 0x904099472d88ba 0x15d43d784a68267) (w 0x15f42fe84830782 0xc3c45585690af2 0x172c23085da8aeb 0x289c3ca86d88e77))) (q (q (w 0x1c843b987510d72 0x1d4e2578735147a 0xa6407f8a1901e9 0x203c3c640f5886e) (w 0xad40d3805b0f12 0x1cd451e86d91142 0x90407a40ff895e 0x3d607f87530f0a)) (q (w 0x1e243b1854911e1 0x9040c885ed0e06 0x3fc37987530f0a 0x90413180f50efe) (w 0x3fe310867c81eb 0x1d4435c87bf04ad 0x266c11a81970ee6 0x1eb2310c0f50e16)))) (q (q (w 0x19f607a870b046a 0x1c0e07a84810e15 0x29c429f843f06f1 0x6e427484e70c8e) (w 0x29c3418273099e 0x233c12b8253014a 0x1c0c0c98523113e 0x65c3b987510d72)) (w 0x94e07a870b046a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7821991491139132686360),(1,163423802475811881415342080004),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(14,954832945695694908),(18,8560190076241860485272),(19,1026937276964839561),(21,125358554259597),(22,1148535015250239645),(24,48380659310599),(27,531481937547378695),(35,1188963496839159812),(36,140201960153113),(38,1144037463540572278),(41,534850852282905445654659661958),(44,900803498022609028),(45,140199946887193),(46,12953501750),(47,1783472186917929020),(48,106114617524378),(50,121501739647029),(56,15101239453),(63,95668115996806),(65,954846692409614360),(66,29319919509874975954878481),(68,1148553157863170223),(69,486445941139406884),(71,8560226109437932765329),(72,24181209833117721066348556),(74,990909026547163268),(75,972878686864162969),(76,1044936279761125521),(80,9445804952208547651729),(81,62871558931741159854276742),(84,382836206641291283),(85,396351403905458184),(90,46733271146515),(96,207993875130454222513822023684),(101,1787945546351304722),(102,116561655931021),(104,959367336481202323),(105,1108004268877750419),(111,855785096552530079),(112,819742003801809042),(115,76773209737630265895862390),(119,3579064707200713932817),(122,15436521574),(123,8449581673792694001800),(126,98966516015165),(127,3006729),(137,1794195),(138,122606016749714),(139,486444290798067732),(145,38386272757608039183491078),(146,1947346554134476421422183438548998),(147,4686004453566807531547),(148,619044377214654560520776073350),(150,2555823798236346395029036312240144),(153,140200686035114),(155,135252883726493),(157,139653010940059),(171,680118866185289753),(172,783714856385847430),(178,828748653367836817),(190,5192928280196925664567703113015430),(191,160626238498441842470970558828871288004614),(193,6174646332),(194,1044936280432205960),(195,9224425985282399314074),(196,8449559144797226287238),(197,15704875175),(198,1148547113099608242),(199,8338730058269066559651),(203,974901),(214,70126110081707402983440516),(219,1324087980348203042),(220,1324114368627269666),(221,1126031311234285735),(222,8032148663392491817447551995682822),(223,9408663733091710558361),(228,1071984270166646947),(229,1035927981531652258),(231,126458938433638),(234,334876401347877433566280443886610508488772),(237,436897547668693017),(238,584377823914875376269286883422),(240,15905841212),(241,1126029112211030179),(243,2555823794004220582657348809728006),(250,6778748993),(251,140203236540599),(252,9408965496809148965054),(253,77078245480478680806457478),(254,1765480330611736622),(258,12282404997),(263,105015240040582),(264,1076457628526428294),(266,631424986976058851114905682072),(268,140754602959061),(274,1040442027794686086),(276,1153027620231119023),(284,5704785945),(292,69521056619341662527127576),(297,2564897431873143332601527565479056028796829726),(300,30240126828564),(309,14610370798864053059644),(310,34088551759894),(314,59380138156092),(318,9371954918367268421789),(320,8117526748223073468548),(321,116560582058068),(322,128657491853468),(324,1148524020133961894),(335,8523710517),(337,6789217030038277103708),(338,12752076954),(341,14794640053176776130566),(357,311984466314865308045613858822),(368,135252279746735),(376,1148545463832297638),(383,1507509),(384,1153052362061488304),(386,77682560577619534917410966),(394,89070240825411),(397,954846689792385077),(398,250093812170447533423001124868),(399,887298196832829572),(400,109412279795844),(401,950348591616016516),(402,1022406185653944452),(406,4362526767),(410,11953868503918762827780),(411,140202833682592),(412,8634058128326315778182),(414,1040450274937348229),(419,1026937276964864197),(420,130307899932826),(421,1026932878649892996),(422,105558821044277),(423,140203236540582),(424,21878325319),(426,15436677319),(429,900825485637623872),(430,77380661308244184016330886),(438,1035933474257084469),(440,35738154639377),(444,119687641075466856672280636),(446,396351403905458196),(447,125908847075529),(448,923326993851793540),(451,222852783929053307267423911942),(452,986377388634980484),(453,1058434982672908420),(455,128657491853447),(456,1148519072331612326),(457,1148541613528064134),(458,2576158197089522239056140493561862),(464,864790645331607616),(465,140204242903215),(471,3984951623619828949028),(476,14497259716),(477,7121298996998213705881),(478,855785096552530086),(479,1157531219925573796),(481,2576128492272047016320048250077190),(483,314467601165906430227166756870),(486,4685932398172464201788),(491,1008921229187940496),(493,50033685340228),(494,4501537032622934736915),(504,3394597273063909433349),(505,1130529415317094613),(511,1108014716117729458),(512,7181475932),(513,119988322859736639935291398),(517,122060287819926),(520,77380661308240886689407110),(524,9408965501206054174854),(531,138004078960837),(549,572010485097603098),(551,1108007019066622150),(552,8523653173),(553,414379549934166035),(559,4685909893919766388768),(565,262472305979671137239970709570),(571,1153051260469248145),(574,17613995142108063862293942750299602948),(576,32989040255012),(580,105007051874342),(581,98965106729021),(589,1144037465621479582),(591,105565196967997),(597,67076988084309),(599,1581237),(600,633895425966095133300089233584),(601,207993875794582045163639586820),(618,210473383167237594847327076356),(620,77380661420849016429740166),(630,1044961021390299300),(634,125357748199527),(635,6161744005855139651654),(637,60449869973376669378093062),(640,25692551656156932964786182),(641,1071984270166769830),(642,32988905766917),(643,972878684850667653),(652,65289853518031260963217586),(655,127007083495577),(661,1148541614736162973),(662,140200082071702),(665,1482915),(667,32988905807891),(669,140203236311223),(670,69517920560238799918374937),(672,15053092656633082298428),(675,67076987985997),(680,4353679326865300561939),(685,2576168112700570624422408457125954),(686,1648386740300103726),(688,71335109890945461854675033),(689,3394597273064513642521),(693,1148547113166889158),(694,1144045712696983726),(698,42540468463932275332931295952818151512),(705,1148553160010932422),(706,130307497607301),(707,126458132881561),(711,619044377030187124733630783666),(716,1112518865903722660),(726,237708063994631483796039598086),(752,486439341317857316),(758,125906229543065),(759,3247009800328629886996),(760,8188166197),(761,116561655046169),(766,1153061708313116862),(767,869299743725060230),(774,1130529965676863590),(775,11073396786),(776,14499438098204019703812),(777,14647012050793696116740),(778,436895897126084633),(779,14610172612439680614406),(780,14794766178158820032578),(781,123615100264523036400721926),(782,15089787958356128956422),(784,69516998200528111755821111),(785,77077839575544568539963549),(786,119988322837214791628537860),(787,1035951624186142822),(788,14462598659850004201478),(789,14499618272979467206722),(790,1040453574210429078),(791,3252551),(792,2109623165146849504093262435188744),(793,1004400035360940166),(794,3252501),(796,2190740421138490492507748514709508),(797,119988322837214792299626500),(799,237708063293524588112805756934),(800,1315876009232983848362147609654514664524128262),(801,3350817),(803,3252519),(804,57181383196737),(805,3350823),(806,119989023840515040525565958),(809,74356686430605850371342398),(810,89070240825351),(811,70730720768154582065520845),(812,3252549),(813,89070240825423),(814,15369412761),(815,106114751643782),(816,990904078744895620),(817,14610298737421724516418),(818,905319193217540233),(819,119988322837214792366735364),(820,15053020595190753755202),(821,9445602261634724921478),(822,1107989974287311011),(823,3246897202089729138693),(824,69520355791715890468208742),(825,1053962173263970376),(826,9408902454662380519569),(827,972878136839708804),(828,1144003375592931454),(829,119687567288483964630089788),(830,1035918630850101303),(831,1026909785281298532),(832,89070912028804),(833,1035916984536039526),(837,954852191243370580),(844,1035951622306668646),(845,810737003167514676),(847,126456052408487),(851,1035934029986095206),(853,864780198695960640),(855,819744202422255670),(869,729666712316706840),(872,12349513861),(882,1148524018590261382),(885,9076838541684244783250),(894,589330793883280211041428635680),(905,990909028023451780),(908,12752183449),(915,1053962173800874068),(918,15906611327),(925,7248552027),(927,125357748953229),(928,34088551882774),(929,120960574849203),(931,1107991623554752678),(933,16577446042),(935,828761848312725650),(941,123616244075262640916799494),(948,116558433886297),(950,8634107669572289708189),(952,1148544913673232518),(954,1044950024864448657),(967,8449599696438547857609),(968,6420237143906712600708),(969,8523224525001167274118),(970,29319329115003569402224646),(971,77379960363496781145694330),(972,117112082825309),(973,140200551514246),(974,1153027619291373721),(975,1153052362061652113),(976,2150158270771006118228631549427716),(977,32989040254996),(978,9445795941157780619409),(980,436884902144081945),(981,9445732870418139185206),(984,9445777926760882086064),(985,6778429490),(986,140203236409507),(987,15906611322),(988,14831943740),(989,128106527227976),(990,1013405584475758726),(992,9445881510651823202480),(993,12349513892),(994,120960776315027),(995,1108007568621084870),(996,1108007568621084822),(998,1040435979809628338),(999,1108016365720871078),(1000,12349513875),(1001,1108004269884752022),(1002,571992890830938160),(1004,2150158270771006118235229424582662),(1005,1031434827734499481),(1006,1049449226176331828),(1007,1153052362330144961),(1008,572010483352567839),(1009,954858789118541908),(1010,101715093749812),(1011,8560194579841554874513),(1013,8707908161613006905520),(1015,8302007716801951219848),(1016,120960977666261),(1017,125906430894243),(1018,12349513891),(1020,1044941228704391304),(1021,106115154436246),(1022,74355727132375418508853392),(1023,855785096552407190),(1024,106115691053190),(1025,954868679756455989),(1026,56631627382820),(1027,8560320698775009566884),(1028,120408536825988),(1029,8449581680390435315910),(1030,9371815289185559822430),(1031,8523653180),(1032,1040450275272892566),(1034,1062977070912282820),(1035,8302007697010741919880),(1036,74355948493304302486552710),(1037,12953510041),(1038,1148524020670529670),(1039,124809335472341),(1040,1022374296796299300),(1041,14765719765),(1042,1153027619291398207),(1044,270245117116358661),(1045,106115624272032),(1046,140750441873568),(1047,9408708773487305965718),(1048,14794703126664994996284),(1049,1108014716319056050),(1050,1062977070777671843),(1051,14497259613),(1052,8560149538896942063752),(1053,6174507059),(1054,1153061707910348975),(1055,1040432131384688790),(1057,653663776060946523738429652996),(1058,8523710524),(1059,59380540940324),(1060,1040446976133882009),(1061,129208187396292),(1062,11879563398),(1063,8188166209),(1064,8302025743848535761049),(1065,101167217803411),(1066,1108014716520554694),(1068,1044961022799683717),(1069,1040457422299799716),(1070,8449599696438547857613),(1071,193137990638882247014325813254),(1072,311984466277931287501548421126),(1073,3557179428),(1074,1040435979809603734),(1076,486445941139144740),(1077,64874877435911),(1078,127008962584742),(1079,828762948696850585),(1080,905329640255783065),(1082,15369429173),(1083,129757876101284),(1084,1148524019731112070),(1086,69825498619957),(1087,486445391383535689),(1088,1053962173263577112),(1089,1035926877187350589),(1090,16845807780),(1091,125907034874034),(1092,1062975421309100233),(1093,1053968221651796181),(1095,35808206343969747867618013822442468038230304407556),(1096,3691421732),(1097,553993337607725076),(1098,436897548071485460),(1099,827445),(1100,7969952814327645249700),(1101,14765695177),(1102,30240126844950),(1103,129208187396260),(1104,1482916),(1106,1148522920622030982),(1107,14765695172),(1109,869290396399935622),(1110,1148544913740734662),(1111,8560194574893215695001),(1112,69826907979838),(1114,110513267982481),(1115,16040419490),(1116,137451705639082),(1117,34088551882790),(1118,123155503587413),(1119,140203236565190),(1120,8523579452),(1121,77075810226508335024308358),(1122,15772459172),(1123,553993337607725124),(1124,414379549934518332),(1125,633902376256382602410282164358),(1126,8191327261708696862854),(1127,1044961021926809733),(1128,118760544583775),(1130,382838957366747161),(1131,15905841205),(1132,7859177765495039320128),(1133,1153061708850094270),(1134,972888032779960473),(1135,138004079018197),(1136,999917877821104281),(1140,8523710556),(1141,59380608049205),(1142,65427452108860),(1143,382838957232504857),(1144,486444290798067748),(1145,31435797948646749693878342),(1146,67077457846357),(1147,69826236915797),(1148,130300315967573),(1150,1071984270166999241),(1152,414379549934452756),(1153,9408708773487305949344),(1154,2150185509078721673959301611405318),(1155,123158725328985),(1156,1144024266716463193),(1157,999920078253867162),(1158,8264871011734195830873),(1159,58337681387912967446831238),(1160,3286111874179291240596150509764612),(1162,70126147164364328548991108),(1163,1004356049392304160),(1164,122060287819955),(1165,1053962173263904832),(1166,1053962173263806516),(1168,2576128492272046993798200480104454),(1170,463926292661215281),(1172,12282405028),(1173,572022030170857527),(1175,119688341966159519812812806),(1177,69826907758642),(1178,8523792463),(1179,572024230804463647),(1181,53332220174368),(1183,12953510069),(1185,106115154485412),(1186,104463872737287),(1187,118479416146543790589607942),(1190,9224435015574619504751),(1192,531454995149824019),(1193,119686534126683053747281926),(1194,140202900938930),(1195,564532698138107373520033136656),(1196,100063477383175),(1197,50583441154115),(1198,69826236653621),(1199,53332488683599),(1200,1157550457016320096),(1204,69825498619964),(1205,47152018080079915230937104),(1206,1967616584338141084430151201439750),(1207,1153061708850094302),(1209,572022030103961662),(1211,67076719550524),(1213,1076430138118160478),(1214,1053965472738410592),(1215,6778593333),(1216,6107603004),(1217,32644834507276465109377092),(1218,572024229194113079),(1219,69825297129527),(1220,140203504967863),(1223,14499438109751106387972),(1224,9076622342513851834518),(1225,8560302678878136598664),(1228,55529699729461),(1229,436884902009823263),(1230,129205569732783),(1231,15369511093),(1232,9224412494277075681463),(1234,120960776315076),(1236,4362584112),(1239,1482789),(1242,106179065827373837923690248959914928029700),(1243,1053967671761666148),(1244,35667370430758769427734575),(1245,123157651824736),(1247,14832099393),(1248,144295842289536806560234485352461299482630),(1249,119687567288492211101597762),(1250,119688157624837165476757564),(1251,1148524020200898694),(1252,6510305340),(1253,123155570753588),(1254,436900846605959193),(1256,609131789071190608975794200722),(1257,12953493682),(1258,1008904733694394464),(1259,876604),(1260,1153061709118496927),(1262,17114341559),(1264,125907034874022),(1265,15772475593),(1266,118761551593565),(1267,980477830959744093445263982598),(1268,55529364185141),(1270,887299847174111366),(1271,117111277412505),(1272,7969822197842212757638),(1274,139650326241406),(1275,106115020038291),(1277,3246955748884884955141),(1278,7416419875631194685574),(1279,1144045712898310318),(1280,6913040420),(1281,7084364974254185283648),(1283,869818907756448972893133702926872613063016452),(1287,8523653185),(1288,77078245480477031539237026),(1289,1144013822228578430),(1290,8560320675682781823109),(1291,572024229798092847),(1293,1148519072331612335),(1296,950359038251647110),(1297,12349530293),(1298,1153061708850118839),(1299,1482905),(1300,69826908110942),(1301,100065826226228),(1302,9076626847213796245663),(1303,1062977070777917636),(1304,5192881236359037795967819941421214),(1305,140754603065563),(1306,116560380502100),(1307,1108016365787996323),(1308,3579082729847171317777),(1309,70125077064031577861980292),(1310,1499317),(1311,7268485587786690797638),(1312,139650124685438),(1313,1031443076219551945),(1315,125909249663177),(1316,999920078253867165),(1317,59380138090556),(1319,14832099436),(1320,1148549307223376006),(1323,135254427451527),(1325,70730720768154582065520804),(1326,125908578640073),(1327,15369674953),(1328,140202900865207),(1331,140203706245310),(1332,572024230804963375),(1333,125906430894213),(1334,1053968771273293926),(1336,1053968221517553861),(1338,1031443076219551877),(1340,17614238560734473457059873700251623430),(1341,140200014823574),(1342,1031445275444158597),(1343,6778445877),(1344,53330676531225),(1345,122060287697043),(1347,531485236149411907),(1348,972878685320454289),(1349,14647012061239056580612),(1354,15235195044),(1355,1108009767845642418),(1357,1837528577391312962),(1358,38386936952996779717574716),(1360,109413420777604),(1361,4353845966650059710486),(1365,89070643503128),(1366,1153052360450842800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f412989e90f11 0x3d4385899b065a 0x94e37986210efe 0x1dfc21285870db1) (w 0x10fe1298721082e 0x4ac0438019140d 0x3ac07882fb05fa 0x95c11b825b02a2)) (q (w 0x19b446786828033 0x225c3c482930a46 0x1c2c06882e50b7a 0x64c23e408781ea) (w 0x178c12a801f0736 0x16342e488931192 0x21c3bf897708ca 0x1dcc3a886b90de6))) (q (q (w 0x94c39080f50e16 0x1ae40f34087887e 0x3d438587730ea2 0x94c3c680870db2) (w 0x1d443b983c6810f 0x220a043c0870d72 0x15d2043c08701ea 0x14fc30280d190f2)) (q (w 0x177c2f1878d0d4e 0x21c39a86bb1182 0x1cd435d80d08257 0x21c39a82d5010e) (w 0x2dc28240d18de6 0x9ac11bc62503cf 0x9ae3c685c704a7 0x1dcc3a886b901a2)))) (q (q (q (w 0x1b6421280f50e16 0x344302826a81a3 0x1c2c3b987510d72 0x21c39a86d901ea) (w 0x14fc11b837881a3 0x1094095846101a2 0x1c2c3b987510d72 0x34636c86f301ea)) (q (w 0x15842a683df0ed9 0x9ac41b812a84d7 0x10b41fa412b885a 0x4ac068426b87be) (w 0x19c2068c6f30f12 0x1cd435d816712d2 0x185436c412b810e 0x1bcc068877f0256))) (q (q (w 0x1c2a068c0f50e16 0x2852095c0f5056e 0xb3c1dd43c78096 0x34609580d08777) (w 0x21c39a822d0775 0xa40d6443f8de6 0x34426b80f50146 0xf4c29387e7045a)) (q (w 0x1aec2ff805505b2 0x28e0438735051e 0xc142bf89ff08ed 0x9dc13c827b0146) (w 0x17fc16b88b507a6 0x1cd4147822d0d76 0x1cd2051c527010e 0x1fe20d6c0870612))))) (q (q (q (q (w 0x1bcc45587fb02ae 0x21c39a86bb084a 0x6b40a2843f0db2 0xa3c11685e50146) (w 0x28e29380870e6a 0x1bcc45580891195 0x1e3430289030b7a 0xa3c11686bb0146)) (q (w 0x1d8a043c0870e6a 0x1c2c068808712fe 0x1ecc068408781ea 0x1c2c0438721046a) (w 0x8c4400408781ea 0x8a2044c30d0626 0x2240b588ab1002 0x15c14d81d88113))) (q (q (w 0x17bc011825a8147 0x43c33040bd817a 0xb3c12382a681a3 0x3d42f8870a82af) (w 0x16343d941ad8a92 0x6b607a870b035a 0x1e1430486bb0111 0x1e12114c6f3010e)) (q (w 0x1cd20e7c087039e 0x73c3bf82390452 0xa3c39041cf8db2 0x3d438582b711aa) (w 0x1b6411c8735039e 0x96e10e856c8453 0x10a425f83d51001 0x8a43bf86090d76)))) (q (q (q (w 0xc3a13bc0870f0a 0x10a425c84930cbe 0x8a43bf86090d76 0x9de13b80870f0a) (w 0x1e1213cc22d061d 0x8a43bf80870c4e 0x9ec34c827684f7 0x1d8a13bc0870f0a)) (q (w 0x21a430184110a26 0x283c0cd85490f1a 0x1dfc04387850d76 0x9dc39a82b30452) (w 0x29b213dc0f50e16 0x8bc33a89890a9e 0x1e34301841906ba 0x1e2430685230a7a))) (q (q (w 0x21c3c286bb04f6 0xa74114877f0db2 0x9dc39a82b3039e 0x73e37980f50e16) (w 0x934114c1150551 0x93c08a400f801e 0x3c45b82a7054a 0x3e2e985f90bf6)) (q (w 0x213433a8a510af1 0x5f42fb42778c06 0x14ac237848f0b36 0x1aec2a6854f14da) (w 0x21c3c286030ba6 0xabc0d4879082fb 0x50c2ce8599019e 0xba424a810903f6)))))) (q (q (q (q (q (w 0x5f413b807d00ea 0x174c0d687890a46 0x73c37981690d76 0x92203ac0870f0a) (w 0x38c03a878d00e2 0xbbc07a870b06da 0x1bcc0438785039e 0x33e280825680eb)) (q (w 0x1ae40bec0b509a9 0x1dfc05e87730ea2 0x73c0438785086e 0x4ac07a870b082a) (w 0x1d41168734835b 0x7ec14d831083f7 0x214430483d51002 0x73c39a81750d76))) (q (q (w 0x1940d680870f0a 0x3d603a80f50e16 0x8b418886a70bbd 0x73c0ba845d0536) (w 0x21c3c286090256 0x1dfa03ac0750e6a 0x73c03a80f504d6 0x21e15b825280eb)) (q (w 0x2c34040f58b8e 0x1a4a095c00d000a 0xad435541ad8b86 0x27bc0918aaa839f) (w 0xfc354802f001a 0x48c00e868a8247 0x14355868f093e 0x194a091c00d0016)))) (q (q (q (w 0x2aac11c87e307be 0x1aac2d781231322 0x6b414382b9059e 0x2c1238a7b0d7e) (w 0xf400680050076 0x1ec03c8073007e 0x1fbc34b41238d26 0x124435f88b1057e)) (q (w 0x1acc343840b0906 0x2c3458417083e 0xe400680050076 0x105409185b3007e) (w 0xae40388228835b 0x16ec24186bf1162 0x1f4c205859d0b2e 0x16cc01f803b0016))) (q (q (w 0x7ee0d684150246 0x16ec24d844d04d5 0x2434114c7d30816 0x2c20a81ad03f6) (w 0xfc00680050076 0xec11441ad80f2 0x12920fdc079007e 0x6b401f803b11a2)) (q (w 0x1a2c23280148453 0x34005800503f6 0x1400a81450452 0xec07d800d0016) (w 0xae43a540fb8072 0x16ec35f813b1162 0xec20584830fa6 0x1194345413b807e))))) (q (q (q (q (w 0x1400580150276 0x4ee09185b3001a 0x103c0fdc5a913a5 0x51403c827d0b76) (w 0x129434081510d2e 0xfc01d840b0906 0x3ec55581ad0276 0x14005800d002a)) (q (w 0x1a2c1ec85628453 0xec00587d3081e 0x92601f800d000a 0x1a3c12485bb04f9) (w 0x12940a286810452 0xfc01d840b0906 0x14005801500f2 0x6b400680fb1556))) (q (q (w 0x8c26d40fb8276 0x53c0424023908e 0x23a42258a9a810b 0x54434e82cb020a) (w 0x81c155863d0c3a 0x524354814f005e 0x1a2c0d6846508a6 0x5455580fb0856)) (q (w 0x41600680050016 0x54409dc4af0d2d 0x34124c0150453 0xb2a129c0050016) (w 0x16fc209827d0bca 0x2c448881b30d76 0xbc01d80ed016e 0x51403c803f0d52)))) (q (q (q (w 0x1a040a88149029e 0x10f4129868f07be 0x9cc082820701f6 0x2aac09185b304e2) (w 0x34002800b002a 0xadc3d14105835a 0x1a3c08280e90367 0x34555812304a6)) (q (w 0x4160d9812281d3 0x4120d9c22d03a5 0x3455580e901ca 0xe429381b281cb) (w 0xea445340e9807a 0x922082c479023e 0x3455580050016 0xd2a072c0e50d1e))) (q (q (w 0x10ac00288a7133e 0x8520d9c38301f6 0xafc33c85d30b76 0xfc00680050016) (w 0x1ada103c12304ce 0x9262898215834e 0x1aac10382b505f5 0x34002800b0366)) (q (w 0x11c434041b381ca 0x34002800b0366 0x104c2ce89d28367 0x11742528483040f) (w 0x6b41ef803f0076 0x34002800b002a 0x69c50086b684a7 0x9ce0c885bf00ea))))))) (q (q (q (q (q (q (w 0x8560c888050429 0x22fc28488210d6d 0xc9c10a86bb0aca 0x9cc209849b114e) (w 0xf401d81910492 0x1a8c1ef8079007e 0xf612980fb0856 0x6ce0d980e51142)) (q (w 0x16ec35f82bf1501 0x117425284830826 0x2aac091803f0076 0x2c00286ab07be) (w 0xea40314253801a 0x1a0408f88a700c7 0x14005801504a6 0x1cc0bd81ad001a))) (q (q (w 0x3940d9817b80f2 0x94e15b868e8367 0x1a74354802f0c71 0x19e42dd841284e7) (w 0x2c25288c10906 0xfc00680050076 0x17640434277835a 0xbc129827304ee)) (q (w 0x2c00a869d0d52 0x1a3c4fd83df000a 0x10ac35181ad0366 0x3940068aab01f6) (w 0xdac29086b6810f 0x165405c8327063a 0x1aa401783ed07d6 0x6ce229803f0072)))) (q (q (q (w 0xe5c0d983d9040d 0xec2e388e9090a 0x6b411c8697007e 0x120c23281230b66) (w 0x7ec20941b38782 0x120c0d986790b76 0xec23289cd0952 0x3ec21e80e5007e)) (q (w 0x21c34582390d2e 0x2c00a8aab035a 0x3a2072c00d000a 0x96411c86970322) (w 0x39434781230176 0x2c043868b087a 0x3455580fb000a 0x8e44e98696810f))) (q (q (w 0x8d434782331556 0x3960068123010e 0x8d434e802f0965 0x3a6091823d0476) (w 0x6ce01082151141 0x21c11a868f01d2 0x104c2df80750246 0xfc241803b07be)) (q (w 0x1ec03c80e50fc6 0x156448840e980e6 0x9a402180450bd2 0x1400580eb01e2) (w 0x8f411d858d001a 0x1d407482290246 0x10ac20986a30b7e 0x121c07287e307be))))) (q (q (q (q (w 0x5401f803b0906 0x2aac07d80050016 0x1a3c2d981ad001a 0x1ec0918087046a) (w 0x1f8a022c07900e6 0x6c35183ef0856 0x1e403980ed0086 0x854318401b80f6)) (q (w 0x10ac45086a30492 0x2e400b80210fc6 0x9a404289110036 0x11453485eb058e) (w 0x3ec002800b002a 0x16cc0d6800d1556 0x8f411d85930b1a 0x48c04382350d1e))) (q (q (w 0x6e03c807300f6 0x132c12484df0d6d 0x840d986bb1142 0xf7c2d584b3003e) (w 0xbc351843d07d2 0x164411980fb0d3a 0x8d4347823d0476 0x6c33c85d30b76)) (q (w 0x21c00680050016 0x14e40f240458246 0x3403d85ab010b 0xff450840b98466) (w 0x1a5c09982d50172 0x114215868b0472 0x8d43478aab01f6 0x6c33c85d30b76)))) (q (q (q (w 0x21c00680050016 0x5440bd40458246 0x11444a87e30d56 0x2c00a8aab0b26) (w 0x21c0d6800d000a 0x2e603c807300f6 0x14e40a28105071d 0x228405c8133007a)) (q (w 0x104c2d584970d02 0x11444a87e307be 0x6c33c85bb0ba6 0x8cc2c982350d1e) (w 0x1cc01f803b010e 0x6b4091807b00f2 0x34002800b002a 0xf607d842d0037))) (q (q (w 0xec347829701f1 0x952022c1670072 0x8d415982570c82 0x1aac34e86a9005e) (w 0x16cc006800b000a 0x8400140878246 0x8ec11e83ed07d6 0x48c34e802f0b26)) (q (w 0x18dc15a88308007 0x38c35480a7017e 0x2e615a8900814f 0x2322053c465014e) (w 0x1aac0d68465056a 0x2c00a803d0d16 0x2e205fc00d000a 0x9c405f80a70042)))))) (q (q (q (q (q (w 0x6c07180870006 0x1aac01e868b08ca 0x140058015035a 0xe09185b3001a) (w 0xbcc2dd89170825 0xec1f588c907b2 0xf43458465007e 0x140058015035a)) (q (w 0x140e74021801a 0x28e2043c00d0016 0xe6c4e087d905ea 0x25dc4c085e30b92) (w 0xaec15e8021010e 0xbc355804d0006 0x48c2d9869d0d52 0x1a2c232801b035a))) (q (q (w 0x140058015007a 0x2f40be4003801a 0x11434e86a9005e 0x1a2c00d86810006) (w 0x340058005007a 0xc02282b7035a 0x34002801b0d02 0xad400040038016)) (q (w 0x1afa000c23907d2 0x102c24184911256 0x4ec11c86870862 0x48c2d9803f0076) (w 0x261c091401b8006 0xfc01d840b0906 0xf7c52b85bb0d7e 0x1e400d87e30852)))) (q (q (q (w 0x86001807300f6 0x8434b880d0e95 0x102c2dd8483022a 0x1c41ef842914ae) (w 0x16cc01f803b0016 0x6c3f180030246 0x6e039807b00f2 0x8601c803b102d)) (q (w 0x8201ec12105f5 0x18c1fd4021886e 0x5bc23a811f00e6 0x34002800b0d02) (w 0xfe34b80030852 0x2354343829b01f1 0x1a040b7803f0d16 0x34002803b0016))) (q (q (w 0x6c34780030072 0x1a3c15b86970246 0x843f140398036 0xbc02d817d0d0e) (w 0x1e4039869d0d52 0x19e4091826700f6 0x95c12a8395003e 0x8d401c812b0916)) (q (w 0x2c001801b0d1e 0x1aa4017800d000a 0xe09185b30d3a 0xd52002c51500e9) (w 0x132c03a400b89de 0x6e2688074801b 0x1d2010c56500e9 0x140c03a402f89fe))))) (q (q (q (q (w 0xee27781ca8073 0x1d201fc4ef0d3d 0x145c03a40458a36 0x1c62e0807480c7) (w 0x1d2039c51d00e9 0x16e403a40798b7e 0x21e0e3807480f7 0x1d2053c4d300e9)) (q (w 0x159c03a40b98abe 0x2fe1a98074817b 0x1d2072c1c100e9 0x71403a40e989fa) (w 0x3b6408807481d7 0x1d2078c86d00e9 0x1f0403a40fb90b6 0x4562b58074820b))) (q (q (w 0x1d2091c1c900e9 0x276403a412b917e 0x4ee43b80748267 0x1d20bdc9e300e9) (w 0x23f403a41ad902a 0x70637580748367 0x1d20e2c84900e9 0x1ed403a41c7844a)) (q (w 0x72e31680748393 0x1d20e7c33d00e9 0x1dc403a41fb8a3e 0x8564568074840f) (w 0x1d2112c9a100e9 0x1f3c03a42298f26 0x7560ea80748493 0x1d2129c7cd00e9)))) (q (q (q (w 0x28dc03a4259907e 0x9ce432807484d3 0x1d213bc85500e9 0xbc403a427b8a76) (w 0xa1e1a7807484fb 0x1d20fbc1f700e9 0x13bc12d4075831a 0x96e4e8840e831b)) (q (w 0x23e29383d3011d 0x8e434589bf0501 0x16ec09442ab8006 0xe041c485d30482) (w 0x19fa094c0030716 0x64429f84eb0a92 0x1a6c15984810bc6 0x298422e86af0252))) (q (q (w 0xc8c192831f0502 0xc33c82390d16 0x10ac20441298556 0x121c49b84a48503) (w 0x17602e870e8557 0x200203fc00300fd 0xc3de42af8006 0xb5e00186328597)) (q (w 0x842178c0030cbd 0xc40c42118006 0xc1600186e485e7 0x1e6a19ec0031039) (w 0xc452434f8006 0x83e001820e86a7 0x23321aac0030bfd 0xc191435d8006)))))))) (q (q (q (q (q (q (q (w 0xdae001838a8647 0xc921b6c0030711 0xc18f43258006 0xe060018712863f) (w 0x21321c4c0031011 0xc455438b8006 0xe560018a20871f 0x271a1cbc003121d)) (q (w 0xc0e343d98006 0x81e0018206838f 0x27c2114c0030451 0xc46143ed8006) (w 0x14e001805287df 0x13621fec00313f9 0xc4f6440f8006 0x56600181588823))) (q (q (w 0x62219cc0030671 0xc07341898006 0xe4e001839281cf 0x19aa044c0030111) (w 0x1e42d540038006 0x77c0c7441987be 0x27403f418f849a 0x276186820d0262)) (q (w 0xbc201ec03d02fd 0x5fe18482a90212 0xaa221ec24d13a9 0x16f4512443f855e) (w 0x1c1c14a89ba8897 0x11de21580ec889b 0x17da23ec0730071 0x57c178448b8042)))) (q (q (q (w 0x1ec01085f882bf 0x29c423c88a6893f 0x11c406844b392fa 0x227c46784b30706) (w 0x2ec3bd40d18a46 0x34636a86ef01a2 0x132e002800d04f9 0x22ba268c7b30f05)) (q (w 0x133c19244d38536 0x134611a84d089ab 0x10f426cc95514e1 0x1dec42c889f09d2) (w 0x22440c8819902fa 0xadc3b587490d62 0x4ea0bec00d0a46 0x22442ee81910a7e))) (q (q (w 0xadc0be87870b8e 0xadc067417d89a2 0x1d243b58235019f 0x113c538443d8d62) (w 0x23043c385bb07ee 0x9ac0c8845d113e 0x10b452e800b0902 0x1dec15b852307be)) (q (w 0x644448443d887a 0xadc12b80d109df 0x13440be843d046a 0x3444ee871c81a3) (w 0xb943118a6682fb 0xf8c0d08410887b 0x1334419889f09ca 0x12ca268c5230a9a))))) (q (q (q (q (w 0x91c37784d1087a 0x16f40be87310092 0x5f636a80d10e3a 0x2ac1cb80410ff1) (w 0x1cc4164828f045a 0x22c453482b9037a 0x152c33184410dde 0x171c460884513ae)) (q (w 0x8dc328817d0f0e 0x1dac3a486b10a46 0x34438e82b7032e 0x225c3c1417d8daa) (w 0xe3c182417d82fa 0x1e1c05f827a846f 0x4dc3988a0f108e 0x1e0c2a4819b0dde))) (q (q (w 0x22f43bd85c314ba 0x1c740be8415120e 0x364296417d81a2 0xa4c068871d02fa) (w 0x9ee0be80d10e3a 0x15240cd850d10d1 0xeec37742c9856e 0x35606a839785e2)) (q (w 0x65c02683970e39 0x8b41e38014872f 0x35414887ff0a46 0x65c026839705b2) (w 0xb6406f40158e3a 0xe5c38e824b0522 0x9ec0cb804d002a 0x1e0a00ac0d102fa)))) (q (q (q (w 0x9ec3c38015101e 0x5c419e4015856e 0x8b4026c3d90616 0x35600a89ca81a3) (w 0x8206fc1711511 0x5c620485fd0016 0x29e05380e5050d 0x229a0bec521100d)) (q (w 0xa1e193827b88ba 0x3a148c0150899 0x8de30283a3046e 0xf3216cc0710e8d) (w 0x283c3984397857e 0xad442243a38522 0x1e0c1d187868777 0x228451e81a700b6))) (q (q (w 0xa4439880150e0e 0x9c200ac0d50daa 0x65c2408257007a 0x1814026403d846a) (w 0x1d0c3db84ea809b 0xe1a06ac5a7068a 0x230423084670fc2 0x2dc31d89b484e3)) (q (w 0x88c49d80310032 0x54421282b105fa 0x1f8449d8031037a 0x109417e87a90406) (w 0xf1404841bd82a2 0x119c201867a8123 0x109401882b31276 0x100c4f3420382a2)))))) (q (q (q (q (q (w 0xacc17e87a90406 0x80e21281510062 0x24ec4f384671385 0xecc1db84f08523) (w 0xcfc21a83b88747 0xcda1e3c767078b 0xf3c301883d0596 0x1d9c159801c8597)) (q (w 0x1fac27180a2866f 0x1ddc19b872b045a 0x297402b89930596 0x134a051c5230876) (w 0x120438b42cb845a 0x75c0c882930562 0x50a19bc05703a6 0xae4084849901ae))) (q (q (w 0x1ba4158815905f2 0xcdc10f82270716 0x50e29182cb0e56 0x1ba20acc42503b5) (w 0xec42538145060a 0x1cac3bb8015076a 0x50c367842502b2 0x1caa0a1c777002a)) (q (w 0xf143b382390726 0x1ddc0a180a30d9e 0x14440d78759126a 0xecc0cb83a309f2) (w 0x14341d14143876e 0x50e0cb81430ede 0xed41db81970bcd 0x11a0edc1430b12)))) (q (q (q (w 0xd8c00f86110c3e 0x95412b88ef016a 0x16ec2c187670836 0xec400587590a22) (w 0x1cf403386a50766 0x1ddc15b84c90b22 0x1d9a023c14303b6 0x28c36741db8472)) (q (w 0x11c15b859111de 0xf1c0a184c30ede 0x50c261876f008e 0x1304307817c808f) (w 0x50c261876f0b22 0x105c23284a28147 0xec405187670287 0x28e0238015076a))) (q (q (w 0x117423288a70ecd 0x10841da83b10946 0x1444210835f064e 0x11c00a80a30eb2) (w 0x23ca023c3b30762 0x28e1d983b10a1e 0x24d20bec9350eed 0x279425142cb832e)) (q (w 0xcde1da83b1085a 0x10841b1c46512bd 0xf1628988f28727 0x1cac0ac83370d9d) (w 0xe4c3b386e9060a 0x108449d81450eee 0x29c42448a66860b 0x6bc38b83930ece))))) (q (q (q (q (w 0x34265854d03ee 0x1ddc0238021060a 0xecc1d8835e866f 0xc1618283270842) (w 0x1c5c11a860f0275 0x1dbc006833703ee 0x1ddc02383050a26 0x17f20fbc197126a)) (q (w 0xc1630180210922 0x81c10c81db0d9d 0xc1419e872b0c06 0x1ddc01086030f3e) (w 0x5402380730596 0x2432d41db83ee 0x1d9a0fbc0130022 0x105c4af4207803a))) (q (q (w 0xb2e21a80148433 0x520b7c16f0029 0x10dc00a43058c0e 0xe4e3048014866f) (w 0x520b6c16d0029 0x11d400a416982d2 0x10d63018014878f 0x521e4c3c90029)) (q (w 0xf2c00a443788e6 0x10f624880148797 0x52226c48f0029 0x124c00a4473892a) (w 0x1206256801488eb 0x521e7c3cf0029 0xf5400a43d187a2 0x10ee21d801487ab)))) (q (q (q (w 0x52217c42f0029 0x10a400a44318862 0x5d60ba80148853 0x52236c46d0029) (w 0x123400a446f88de 0x58e0b180148913 0x520b0c1610029 0x5dc00a415d82ba)) (q (w 0x5ce0b9801482ef 0x52246c4bf0029 0x12e400a448f896a 0x124e25d80148923) (w 0x5224ac4b70029 0x127424d4015897a 0xf5e24e83d68937 0x5e223dc49d08f5))) (q (q (w 0x12743054179893a 0x39e03b80e6893b 0x37a001c28f0005 0x108c07740df8536) (w 0x108e21c8a5c81df 0x49a11bc2d5046d 0xe0c32b41278b6e 0x10ec0ba848c8707)) (q (w 0xb2c0ac86ce895b 0xec41e241598872 0x12d620d84b38766 0xa3439582390d9d) (w 0x97611f825d1286 0x1602016c02d12d5 0x27c24744b7879e 0x2fc140409f8922))))))) (q (q (q (q (q (q (w 0xf2c21b848e8973 0x130c2d883a28977 0x16bc49a44bd8a1a 0xf8423683f4897f) (w 0x7dc2dd896e8993 0x12ec25f87770992 0x68c32d44bb8852 0x132e21e87768993)) (q (w 0x24d426544d38b5e 0x12ee25d84d30997 0xe8a269c2f10961 0xce41b443a38986) (w 0xb2c24480bf02f6 0x3426c4489879e 0x1dda03ac3df00ea 0x12ec25fc4bf086a))) (q (q (w 0x914121865a8977 0x1d64288807489b3 0x1ddc26c835f067e 0xd143ac8421126a) (w 0xecc1d88327067e 0x9ec25140758976 0x9ee25d83b50762 0xee613d84150771)) (q (w 0x257c25d407580ea 0x138c22e837e89c7 0x1d438081db0eb2 0x10940fd86ce89c7) (w 0xcfc02384bb09c6 0x1d438081db0eb2 0x7ee28683a280eb 0x841d1c0450365)))) (q (q (q (w 0x28a41af87770eb2 0xedc1d983b103f6 0xc9c03a876f076a 0x2e413444e38772) (w 0xf8c1f083230672 0x1caa05cc3410b36 0x11744e983f502b2 0xd0426c80b912be)) (q (w 0x142c289850d0eb2 0x1d43b784bb09c6 0x840d940b98772 0xed41db8a290eee) (w 0x11c0ed8759008a 0xce205cc0b90e02 0x1e405f817b089e 0x1dbc1fa81fb02b3))) (q (q (w 0x10843ac841500ea 0x12ec05c83df0772 0x10ac0ac881e8173 0x1d43b781fb02b3) (w 0x9ea05cc3b90172 0x1d642108513147e 0xec403a876f0172 0x1c5a03ac4bb0766)) (q (w 0x16cc3808777005a 0x19c03a81970b5e 0xdd41b9806f00da 0xd8c3b3402d86ee) (w 0x10d40be4075805a 0x25a13dc0750173 0x8e43678431051a 0x1c5c182823f0e56))))) (q (q (q (q (w 0x9ec2d785b30eee 0x1d9c0ed870100ea 0x16940e24097805a 0x1cac11c82150d9e) (w 0x16bc3bb802d0ece 0x16c405f85b30e2e 0x1d642d787770c0a 0x119410c4097812e)) (q (w 0x2e40e2c02d0ece 0x105c25f4097812e 0x25e0168767012e 0x19941b7814307a1) (w 0xec40e580d700fe 0x2fc0168767076a 0xf441b740b98866 0x10cc23a807f0cca))) (q (q (w 0x6cc10d80b9038a 0x18c05f80f1001a 0x50e0d388528173 0x7da0e5c5b31269) (w 0xf941f38323039e 0x1ddc08a843d0812 0x1c5c0e2842f0396 0x2fc07881c701ca)) (q (w 0x8e4395806300f2 0xb43b380b90d9e 0x84519858480c7 0x21d438b81cb0eee) (w 0x140d3891509ce 0x1c04016800d012e 0x18e031875903b6 0x1d9a05cc1ab0991)))) (q (q (q (w 0xda208ac02d096a 0x73e05f842f079e 0x11405f842f06d1 0x85603a81db879e) (w 0xb43b38417039d 0xb5c24741cf808a 0x12d43ac842f091a 0xe9c2bb8581017a)) (q (w 0x25c0168767074a 0xdba10cc0630ede 0xd1c013842f017e 0x866031802d0432) (w 0x86402281150eb1 0x1d6031876f00ea 0x1dbc01684b30ecd 0x8543ac411580c6))) (q (q (w 0xf3a03ac075022a 0x1d4016876706c6 0x1d41e2875880eb 0xb43b383b30762) (w 0x84203ac0630ede 0x12342bb858108ea 0x9c1d283a7091e 0x1141e781cf06de)) (q (w 0x105c20d8759017e 0xb43b38075082a 0x982031c063012e 0x9743b3407581e6) (w 0x18c0238701005a 0x4c403a80e081e7 0x1d41e7801480eb 0x11c380809707ce)))))) (q (q (q (q (q (w 0x10bc48c840b00c6 0x16ec0be407581e6 0x18c2d880750812 0xf9c1ca4075885e) (w 0x24d43bb85bb0812 0x18c02387010b62 0x2e40fd876e81e7 0x10bc07980748173)) (q (w 0x1c042d880b880eb 0x18a05cc063008e 0x2e412e40f3897a 0x11c380802d0ece) (w 0x2e62178a8300c6 0x4561e881770029 0x3841e481630029 0x173c2e8840d03ee))) (q (q (w 0x72c3bb85fb0b42 0x2e438b842f012e 0xc4406b82f0839f 0x10bc02b81750202) (w 0x36c2b4807e83ef 0x17f40e785a1081a 0x72c3bb85bb0bf6 0x11c380829503ee)) (q (w 0x45405c871700c6 0x5f206dc097085e 0x25c08a80db067a 0x36e21780630b62) (w 0x45601682b5040d 0xcec1b3847f091d 0x90c267895509d2 0x764106803b00a6)))) (q (q (q (w 0x25c0d385250fb6 0x15c05c8075085e 0x1d9c11c86cf0532 0x18c0238701005a) (w 0x36c39581150eee 0x1b403380f312ae 0xddc1ba837300de 0x10c448c85ec80a7)) (q (w 0x255c00582390d9e 0x14c3ac841b0146 0xdd4036802d0ece 0xddc033806f06e6) (w 0x1d603180470e02 0xedc1d984f713c1 0x255c28880470e02 0x18c2d8841b0146))) (q (q (w 0xdd4036802d0ece 0xddc033806f06e6 0x14c3ac80750e56 0x71403185b10996) (w 0x2643fa803a805b 0xcf416e82db052a 0x11642d54047834e 0x21c124405388ae)) (q (w 0x19e016886080c7 0x198a036c02d0c2d 0xb4314406f805a 0x25e016861c80eb) (w 0x18aa04cc02d0cd1 0xb430c40a3805a 0x36e016846a8173 0x251a079c02d0fb1))))) (q (q (q (q (w 0xb44974115805a 0x716016888e82fb 0x27120e5c02d1381 0xb448241cf805a) (w 0x7ee016863e83ef 0x1d6a103c02d10bd 0xb418e420d805a 0x85601685ac8423)) (q (w 0x29e210cc02d12d9 0xb41c34249805a 0x496016812484bb 0x2a7213dc02d12a5) (w 0xb43d0428d805a 0xc760168a9a85af 0x17a19cc02d0f29 0xb41bc405f805a))) (q (q (w 0x6601680188677 0x150207ac02d01e9 0xb40674347805a 0xf6016803c819f) (w 0x1b2016c02d04e1 0x196403742718c26 0xf7c25c4335866a 0x1ec245436380f2)) (q (w 0x5dc118830e86e7 0xa04022848886eb 0xa061ef8079017e 0x1e3a1bbc3c70de9) (w 0x296a1bcc3e108da 0xddc3c04387913e 0xece507877c8763 0x1c9a031c07100c5)))) (q (q (q (w 0x15fa1dac54d0a9e 0x11cc2fa83b78716 0xf1602a81d28773 0x1a2c1a9824b05e5) (w 0xa4c0ec804b00a2 0x17ea025c5bd037e 0x12da0dfc5bb087a 0xf5400a41d98a4e)) (q (w 0xd4e23786ec85e7 0xf260b1817700fd 0x10221e8c5af1161 0x11cc2fd444f887a) (w 0x58c178445785da 0xa540b1c30b061a 0xd540bb8002861b 0xbc40bb83128007))) (q (q (w 0x137a19ec2df067a 0xe421aac19d065e 0x1714172844b0376 0x152450785dd0f02) (w 0x1df449f872f056a 0x1e020ddc28b047e 0x28d43698a0f00b6 0xa0a0ddc1bb0efa)) (q (w 0x6ee0dd872f052a 0x1bb2141c2b50bc5 0x1ec11b40898112 0x22614a80888723) (w 0x1cba225c0490da5 0x4ec29f83bb0112 0x28ca22cc1bb034e 0xed422c87810042))))))))) (q (q (q (q (q (q (q (q (w 0x11660dd81a70276 0xeea235c44d06e5 0x139a1ddc72f0a7e 0xeec0d38523152a) (w 0xa9a1ddc0890376 0x11c188447f855e 0x292a023c523045a 0xd1c2e58099063a)) (q (w 0x266c4eb8081012e 0x1d142e9840f065a 0x1e042dd84898d5a 0x22439782b50776) (w 0x119c23082188917 0x122615a84888967 0xeec3c084990915 0x17ec17484888917))) (q (q (w 0x16ec044872f0ba6 0x122624583bb0f02 0x99c218805b0da5 0xed40c484e68917) (w 0xf9e2d283e507ce 0xed439383a51461 0x54247813106a6 0x1024206800b079e)) (q (w 0x16ec21e896f07ce 0x1cbc24481bb0916 0x11641dd87810112 0x6ea098c1bb0a46) (w 0x12c22543538a46 0xa2c50d83ef045e 0xeec3c081bb034e 0xd4c11f80890e5e)))) (q (q (q (w 0x15da025c1310e36 0x1a2a044c4e5073e 0x4c63f987d114d6 0x33a0ddc16d00fd) (w 0x2d4326422f9076 0x50e14c8142816b 0x8a20fec0a303f9 0x8a611f8087145a)) (q (w 0x1cdc1a9c29513e9 0xe7e52086db0472 0x1d5435e833906ed 0x1e043918a410db6) (w 0x284a1bbc737073e 0x1bd445081a5012a 0xd4c1bb839f0f02 0xb2c1a54095947a))) (q (q (w 0x1e00383f507f2 0x12321a5c2cf0779 0xd4e1e781690876 0xb66147808705b1) (w 0xeba1bbc3930fbd 0xa1cfc19b0a92 0xe4c18540038726 0xe147822d0006)) (q (w 0x128a1d2c2bf0079 0x10e408143af811a 0xe5413143b580ae 0xeee00684e6872b) (w 0x1294251808d040d 0xebe1d784a4811b 0xf9e3e8874f0f85 0x33a1f7c29b1055))))) (q (q (q (q (w 0x444152440d846a 0xa961c980148223 0x237206fc0df055d 0xe4c13c44398876) (w 0x11661ea82ae84f3 0xd061f183410645 0x1226111822100d9 0x10c40df809f069d)) (q (w 0x8be232822e813f 0xc8a02fc0b500bd 0x58403f40b587c6 0x16ec227416182e6) (w 0x4021a7c42907be 0x1c22227c0570876 0x39c07c448b8a46 0x5960b286dc81cf))) (q (q (w 0x14b40b2819701cd 0xb8c170807f00a2 0x170c14980d90e32 0x141a073c2931446) (w 0x59621880d90526 0x40602881730201 0x113c0a0800b11c1 0x21c08087fd00fe)) (q (w 0x59433b886f0386 0x170c06c82930862 0x8fc12c40d98e32 0x1c1400e870c8203) (w 0x966214882282cb 0x15fc2c085310319 0xe4c1e48310831b 0x6e00d83fe8527)))) (q (q (q (w 0x29a41d782ab040d 0x81e24285cd08be 0x6fa171c435093d 0xd041fd43af886a) (w 0x1344538434187ea 0x148c2cd83e1145e 0x41621a81048793 0x2692171c5d305c5)) (q (w 0xe4c0ec43ff8852 0xe3c109834a889f 0xc2a0abc157048e 0xe4c0b1409d813a) (w 0x276302809c82c7 0x84e1c981750625 0x2092185c23d07b9 0x1164249434b85e2))) (q (q (w 0xe3e15c88b10906 0x1ba1eec23d0aa1 0x180222cc5c90b96 0x9342d544998042) (w 0x191c03644a5899e 0x7dc0218360896b 0x9bc1a8823b0c26 0x8242ac862f12a2)) (q (w 0xb1424285e900de 0x108428985b31242 0x3e406287408087 0x3e6107801480df) (w 0x3240938487025d 0xbdc17a803c8193 0x4be1658378824f 0x4bc1bf85210961)))))) (q (q (q (q (q (w 0xb1c0644209879e 0xabc0b140c98292 0x175412681e28293 0x1d0c1f1839483c7) (w 0x91c0bf42c587f2 0x55e1478157059e 0x6ea050c0a107ad 0x66412a417f82ba)) (q (w 0xcec2ee8a8b0b1a 0x82e10589b88377 0x130c289854909b5 0x1cec4eb81fc858f) (w 0x7f62a48a0f056a 0x1d60a5815300e9 0x7f217bc441094d 0x7f616383170652))) (q (q (w 0xcee22484450945 0x6060c0898f036d 0xd4622384430945 0xcee19d85c90145) (w 0x14bc42381e913ad 0xd4405183798a86 0x13cc19781810b2a 0x7f427883590676)) (q (w 0xdc16383170652 0x10842d885130986 0xcbe26183788303 0x1b217bc2f70951) (w 0x26417b814b02a6 0x604323864b065e 0xca418b80370676 0x130c0fe84f106b2)))) (q (q (q (w 0x16c42898421058e 0x8640ca81b68297 0xbdc2a482b510d2 0xd640a5864500ea) (w 0xdc0fe84f109e6 0x130c28985b10842 0x52e1638329062e 0x884261820b1351)) (q (w 0x52e2d885130296 0x1b0a0a9ca2b0d89 0x144c1aa418181ce 0x1c4406c86c8836f) (w 0xb1e21486d283fb 0xbde145823f0a31 0x5f4197c19b0ccd 0x10f417b86db0d86))) (q (q (w 0xb1c2e183df0f8e 0x99c0fe80d90da6 0x10f421a817085ef 0xafc1ef86db0b76) (w 0xae436286d3058e 0xb1e04a870c82e3 0x54a19dc999057e 0x7f4391817d065e)) (q (w 0x16841d741538676 0x10c42dd843d0812 0xbdc0b882b902a6 0xe7c38641538016) (w 0x1f1a0b8c80f012a 0x10f402481fd8852 0xd5c00581710b76 0xbec11181530296))))) (q (q (q (q (w 0xd5c01b81b705fa 0x52c26185b10a26 0xdc49282fc806f 0x12614d80d0806f) (w 0x842068c2390d85 0x1a6a059c0b308d2 0x174c0e48419049e 0x119c0c1415387be)) (q (w 0x60e19681718432 0x9220dbc2b51392 0x9d42a585451392 0x144c37f41c9856a) (w 0x58400a42f78e12 0x8f4065848882c3 0x6bc136826f0242 0x26a417d848b04fa))) (q (q (w 0x135c15a85b30d1a 0x29d40a940cb801a 0x7e420281c90e0a 0x1a34095849905c6) (w 0x174c03c86f90df6 0x1c3406582b9001a 0x1bec37c82b5072e 0xffc38240cb81c6)) (q (w 0xc9c194832b0492 0x16242e5845d09b6 0x152428985dd0bc6 0xad44eb86fb0d1a) (w 0x16c36141218df2 0x1bec1cb870d0196 0x1c2437c82b504ce 0x972065c6ff0242)))) (q (q (q (w 0xbec49b854b0882 0x21141e887d51182 0xad42d982bf0b8e 0xae422e8aa28243) (w 0x102c2fd809f018a 0x8e43618431086a 0x16cc21e834f0e0a 0x1c342e985bb0016)) (q (w 0xad437d80cb0242 0x5c204fc68d0df2 0x1bec346809f1392 0x27e37c832d056a) (w 0x17ec00a820f0b01 0x10d41e7842f087a 0x172c2dd87dd0432 0x14fc2a4854b0b8a))) (q (q (w 0x23042f185df0e1a 0xcb415a86fb0d1a 0x32e21a848e818b 0xdfc1e78165087a) (w 0x10bc15a85490e12 0x10f41e780ca8257 0x10bc09588450e1a 0x12cc062845d056a)) (q (w 0x1a34196809f018a 0x85204fc6f90df6 0x61401d40c5856a 0x1dd403b809b0197) (w 0x8e436b407787ae 0x2400883208137 0x10441dd412b8026 0x54e41a89f7035a))))))) (q (q (q (q (q (q (w 0x15ea0b2c3cf0959 0xacc1d241718462 0x4461698110830b 0x24720b0c3cf02c1) (w 0x11c436041f988da 0x10a41fa420f9102 0x177c22e80830792 0x14fc40786d70b8e)) (q (w 0x20e12382b5108a 0xafc4c2832d0249 0x1a1415a80830d8a 0xb041e640838b8e) (w 0xbf2092c5c7142e 0x171c0168347041a 0x1a14364802d824a 0x151a041c2b50106))) (q (q (w 0x22210ac331118e 0x10bc07c40898a9e 0xc3207cc43d037e 0x20c3634219867a) (w 0x8661828218847b 0xa5c44c818907ed 0x92602587048313 0x19437083530e51)) (q (w 0x6241a2831e84bb 0xa5c09889f70fe6 0x11d41a585ea8263 0x1c3a0c4c3930906) (w 0xc740dd426d81ce 0x95c0c980b10c36 0xadc11a82551392 0x9f615b805e8163)))) (q (q (q (w 0x4de0ab8597026d 0x55e2a58a8b08b1 0x1b2a04dc09b0e65 0x2600880090252) (w 0x1b1204dc09b0ef9 0xa5e387871b0472 0xc42004c0130011 0x2514342418d831a)) (q (w 0x32e06581d68583 0xb8e36682390eb9 0x100a186c41109c9 0x5dc4164321856a) (w 0x8d402e4329855e 0xb243c5432f85de 0x109414084151486 0x1e041ef80e31212))) (q (q (w 0xc3914281883e 0x25fc3b242c98f46 0x1bd41e382588663 0xa3c01282928677) (w 0x1ec2012c22d0a46 0x2ec164433d8796 0xcec3c082390e6e 0x2a2c0ab81ce8593)) (q (w 0x2dc0abc1bb13ae 0x275c54582908377 0x1d5435e8156839f 0xb2429b866f1392) (w 0xa0616382b70502 0xb2617780650761 0xb1a19dc2390761 0xb1e19d87370592))))) (q (q (q (q (w 0x1e8c39182cf0049 0x25438680bb056e 0x8e439b80e306ae 0x71c147818c804b) (w 0xadc46a8723045a 0x2541e785210e1a 0xa040a280250eca 0x9611c87370726)) (q (w 0x943c082c704b1 0x25444b870c804b 0x96012878b028b 0x1c3405881370e45) (w 0x1cdc3aa86bd012a 0xa0401286f502a2 0x1b8c344827c804b 0x1b7414a8218826f))) (q (q (w 0xa5436e418d826e 0x1f401d41c7826e 0x27843d28179106a 0x181402381a70a46) (w 0x11e29f85490de2 0x267c378850d0545 0x4dc36e8267008e 0x71c37a818d08ca)) (q (w 0xb6c04e404781c6 0x1b7c11f882f0512 0x4dc36e8047038e 0x57c02640478dea) (w 0x1b040e386f507b2 0x15243784047808e 0x6ac1228680809b 0x1bc43f9826504be)))) (q (q (q (w 0x27609b86dd0a92 0x11c2e388f502c5 0xff43734047813a 0x21fc16882d30322) (w 0x221c3788047108e 0x27409b86dd0482 0x2761c98164808f 0x4dc36e8295008d)) (q (w 0x4de15c81be808f 0x1b8411c8a270d81 0x17a0afc6dd008e 0x1b8415986890dc6) (w 0x115a023c15f008e 0x72436f415f8b7a 0x5e602382d882cb 0xe4c2bf83d50291))) (q (q (w 0x17a415c82928293 0x16bc2e38553017a 0x8b402380730292 0x1b7415b88d48293) (w 0x5e436f8149052a 0x1b744cf804c8293 0x1a240a488f501ea 0x1320a4c5c70dc6)) (q (w 0xadc29f86dd02a6 0x171c039896911ea 0x84c0a486c1008e 0x8b40a486c10536) (w 0x5241c886f48293 0x39c0b24149808e 0x8e436086e30d12 0xee20a9c1490dc2)))))) (q (q (q (q (q (w 0x4cc24f840f07aa 0x54c21a85d306e6 0x1cc00086f500f6 0x60a486e1008e) (w 0x11e16a8305001d 0x1bd2099c3df08ed 0x69c378805b141e 0xa2c14c86c104c6)) (q (w 0x52637082ff0482 0x1bd437186890309 0x11042f34153814e 0xb414688c10b8e) (w 0x43718689056e 0x154c05386f5032e 0x1b740a986df0246 0x29e03986e10292))) (q (q (w 0x1409d83e30619 0x14fc00688df0b56 0x20ec2ee86f108ba 0x1e400086ed112e) (w 0x3f412a858d0466 0x44c1c340fd8dba 0x1442c86810322 0x1bc400680010dda)) (q (w 0x1b8405380fd0336 0x3ca053c1490dba 0x16242e5854b0416 0x3f64eb85df0bc6) (w 0x31624483210189 0x3140a380d90d81 0x1a2409382f50dbe 0x3a062c6e10dc6)))) (q (q (q (w 0x1b7c37a84350b7a 0xae415e82c3001f 0xe0c3f8801281b3 0x1f1434084cf03c6) (w 0x1174360833714fa 0x148c24480fd0642 0xbf415c80d90446 0x16c4371868905f6)) (q (w 0x1b8415886ed014e 0xc8403640d98002 0x1fc41c3406d83f6 0x1f1434084cf0342) (w 0x148c00086ed14fa 0x218c0c888c481fb 0x10dc236883b050a 0x1b0419b80fd08ba))) (q (q (w 0x437082b10dda 0x5f4196800e8247 0x48c190814d04f6 0x36406282f90572) (w 0x1b8415886e30d12 0xa1421b837e801f 0x1b9c19f812f1096 0x29c007850b0a22)) (q (w 0x73a007c0010dda 0xbec17e8019016e 0x2de29b8151084a 0x144437384230d82) (w 0x1bb405386e30d12 0x3c37082b10002 0x1bb421680fc818b 0x275c10186c10002))))) (q (q (q (q (w 0x1b8c370800f0562 0xbf4105807481b3 0x152c0f680a305f2 0x20ec2f1858910c6) (w 0x1a244eb89c90bbe 0xac405385b10dc6 0x31406c845d0dc2 0x117412c400f801e)) (q (w 0x437680c59182 0x1e6206cc6e1056a 0x17442e785df14e2 0x437685a10b8a) (w 0xf3c07c820881fb 0x10d41a784290016 0x437686f501fa 0xad405380d901f3))) (q (q (w 0x21d436e40d98dc2 0x1a2419c40fd801e 0x1b7c37080d90dc6 0x197436040d981fa) (w 0x3e00786dd01b2 0x1b84427804d809a 0xad44eb40d9888a 0x136c0ce8399066a)) (q (w 0x4371814b09ba 0x29c261850d0dc2 0xffa07ec00f0de2 0x437684db064e) (w 0x1bc405384c30a1a 0x13407e845d001e 0x1bc437081f501b2 0x79c0ab400f801e)))) (q (q (q (w 0x8dc007404d8a6e 0x9ac36040a78b76 0x1bb4371868901ea 0x267c00740d98002) (w 0x230422e80d90dba 0xa12053c0a70dea 0x34002801b0706 0x36600086ed00f2)) (q (w 0x3c15b899f0db9 0xfda053c0a701fb 0x24fc36f4123884e 0x3c0cb85b30dba) (w 0x29c023800e824f 0x175c06c404780f2 0xdda06cc5a30b42 0x11042f380050aa6))) (q (q (w 0x2304422828d0a7e 0x3c37186dd056e 0x171c09380a70002 0x352093c0470dea) (w 0x90c12286810356 0x49c20c80010dda 0x3400086ed01b2 0x11e02386f50b8e)) (q (w 0x437680c501f1 0x607e8047014e 0xf9a023c32902c5 0x225c36e800f052a) (w 0x1b6a000c0010de2 0x5bc000400f804a 0x3160b48000814f 0xfd406ac3c70001)))))))) (q (q (q (q (q (q (q (w 0x3e61ef822481b3 0x1c8c01280e70db5 0x6bc1ee8156804b 0x272414d822d03a2) (w 0x6442918257003e 0x9411a819704aa 0x1af404a870d056e 0x1cda00fc78b0eaa)) (q (w 0x1af44e4801f0306 0x1c3415b80250eaa 0x1af40db401f812a 0xcc207ec0250eaa) (w 0x1cdc14d8167076a 0x4117878101fa 0x1d5435e82b7003e 0x1ba00fc0950e1a))) (q (q (w 0xae4157805180a2 0x2314445406f8612 0x1e0207ec337078e 0x1d5435e80fd04fa) (w 0x64400f81450f16 0x9415b823504aa 0x3c00080950e1a 0x41200fc46b001f)) (q (w 0xad40164025879e 0x25604f86f6805b 0x1c6c3568745036d 0x416067872e81fb) (w 0x1c9434a827d0e5d 0x1b2402f41278df2 0x20a2c2b70d0a 0x150c26e414982fe)))) (q (q (q (w 0x1e4134414b898a 0x5760ae800082a7 0x58e1ea816d0919 0x5961ea82310af9) (w 0x21720b4c0d504b1 0x10940b4416d886e 0x206c366416f8be6 0x1eec273417982de)) (q (w 0x64422e853f103e 0x2304422875d0ec2 0xadc02f88971122 0x5e438a87390d42) (w 0x59c000405f882a 0x17e02f86fe82cf 0x2a5a0bcc4710001 0x1ad4016417f848e))) (q (q (w 0x3d436b41838e9a 0x636237800081eb 0x2ba0b8c3d302e1 0x14e06e83df00a6) (w 0x15da057c11f0001 0x9f438440a18142 0x1ad43a68313052a 0x23a429f8164823f)) (q (w 0x124c2f4845d0aa6 0x5dc1ba81890572 0x171c2d7839307aa 0x11a42a585da82cb) (w 0x3c302804882ef 0x230422e826a8093 0xe4c4b4877d0313 0x4024822d0f3a))))) (q (q (q (q (w 0x6fe21e800e8093 0x942bd897b001d 0x2a1c0104025879e 0x153c00441c78aa6) (w 0x71c533857b0a9a 0x38c1af83c10a46 0x16a0e3c3170632 0x71c288802100c6)) (q (w 0x1ea415c88970e9a 0xacc0a882fd043e 0x6b20e3c197084a 0x120c2888a4914e2) (w 0x16041e084a706be 0x11742e188330a46 0x2304119853f0e22 0x1274499895d057e))) (q (q (w 0x297c39c81c7001e 0xc5c18c82ef07be 0x225c3a682390e8a 0xbf410f87a90002) (w 0x65c21282b302a2 0x212c0b6812a835b 0xf3c29083df1016 0x5bc097816d867e)) (q (w 0xb2c0b641c7882a 0x6b40b4412f825e 0x3a0b6c2390e8a 0xf940bf41ad886a) (w 0x726073808282ff 0x1ab40e481210e35 0x21d438d41c98e8a 0x1c143a286ad0242)))) (q (q (q (w 0xbec0a3806c8243 0x51e190817c80db 0xdc40e441cf80da 0x1b409041e7856a) (w 0x1ab43a282b50392 0x1d140e48121028e 0x492036c1e70d5a 0x1b2092c745056a)) (q (w 0xad40e48121037a 0x1b61d981250e8a 0x1b400780e70895 0x1c6c53f877c8243) (w 0x3f421a41258242 0x1b400781250492 0x174c00741258242 0x86010800e828f))) (q (q (w 0x1b400784350491 0x174c09b803c837b 0x6f43a284351006 0x1b400782ef0d5a) (w 0x113419e8726807b 0x236c0af85fb0716 0x16f41728523086a 0x3c2e9803d0e36)) (q (w 0x3f201ec12500da 0x1d201ec03d0242 0x1b6435826f0402 0x8e411781810ded) (w 0x256417282c080eb 0xbe4051806d00ea 0x172418b839b05f6 0x272413a88c90b1a)))))) (q (q (q (q (q (w 0x119420b82390bbe 0xf411c818080db 0x83451c809680eb 0x1bdc4cd82bb0396) (w 0x3c036868d00ea 0x23241cd8099003a 0x17244ad89c904ea 0xf420b84650bbe)) (q (w 0x11944ad822e80eb 0x21ac1664097882e 0x1d404b806900d6 0xe6c03680a30c9e) (w 0x232441d800f0b92 0x742ef89c904ea 0xf420b846512b6 0xad44764069856a))) (q (q (w 0x1a42034c03d00d2 0xce0198035113a 0x103a01ac3850705 0x1ae0af81630b7a) (w 0x3c4b0871f0ba6 0x53413d817d065a 0xf41e386b505fa 0x415883210472)) (q (w 0x1b64d4874d0d6a 0x1d3435a82b1039d 0x1b603682210446 0x25842e9806b00b5) (w 0xf41e3806d001e 0xf202dc0010472 0x2dc02d82390852 0x225c15886b50e9a)))) (q (q (q (w 0xf421281c680b7 0x3a02dc05b0472 0x5a401e406b889a 0x6ec00c406d8472) (w 0x54401889c902da 0xac4036805b0a6e 0x167414c82608033 0x16e01e872e8063)) (q (w 0x94a00ec01d0079 0x1484276406d847e 0x25e20e83f080eb 0x8a204cc22d089d) (w 0x171c2f440b78516 0x1e1f1800681fb 0xcd2090c43b02c1 0x11a410a4125862e))) (q (q (w 0x14e1258052826f 0x92011c4c30045 0xadc0ab4025808a 0x55e21587c8829b) (w 0x3a0afc5bd001d 0x173c00741618b76 0x5b62e8800e82c7 0x3a03dc07b001d)) (q (w 0xb94007417d8c0a 0x6ee2b4800e8303 0x3a0dec2db001d 0x125c00741c785aa) (w 0x72e176800e8393 0x3a0e7c2eb001d 0xb7c00741e785ba 0x7ee174800e83db))))) (q (q (q (q (w 0x3a100c2e7001d 0x11cc0074203860a 0x82e2fe800e8413 0x3a106c5f9001d) (w 0x17dc00742138bf6 0x3e300800e842b 0x210cc5e50935 0x434000410b8216)) (q (w 0x4260848000821b 0x2087c10f0001 0x5ac000421f88f2 0x56e0ad800082d7) (w 0x208dc11b0001 0x464000411d823a 0x4660dd820c8003 0x862112c38b1559))) (q (q (w 0x604007413f827e 0x3541fd400f828e 0x8a60bc87f08433 0x3661ef833701b1) (w 0xd72117c73f015d 0x10a40b081bf02ae 0x8423e415787be 0x4cc09f83628463)) (q (w 0xda4013836e8267 0x4fe0b5807e804f 0x7940884135826a 0x832088c38d00fa) (w 0x840be807b038e 0x4ac01741e5828e 0x167c0b68163046f 0x58c4db424b80f6)))) (q (q (q (w 0x2448d425382da 0x7c03d823684b3 0xeda00fc1ad0496 0x85410684810282) (w 0x1fa0a0c07300f6 0x9620f3c1ed03ce 0xa6429883ab031a 0x7b617f829505fe)) (q (w 0x11e1c98295008d 0x7f60df816103f9 0x8560df81610429 0x260c270819b0491) (w 0x92211bc53f08ba 0x14fc11b832b11d6 0x79c1054237835a 0x6fc00a857107aa))) (q (q (w 0x106c369805b02ea 0x6b411b841502de 0x58c339416f81aa 0x634339423782da) (w 0x8540b783ab0a62 0xeac0b781ad046e 0x8de13e86fe82df 0x13d4010824b0281)) (q (w 0x6b41d5816f0a16 0x5be0d682148283 0x94e1d5814104a6 0x94c298818d136d) (w 0x9f20a0c3ab0282 0x4c008891d0caa 0x1444543818d0b0a 0x94e2d8854d0756))))))) (q (q (q (w 0x94c39c86a1046d 0x840f685530282 0xe1c0c885e0846f 0x1c9c0098011064a) (w 0x117415b818d0b0a 0x94e2a683ab0a7e 0x8dc12981f90491 0x6b41d5856f03da)) (q (w 0x3820fcc1410a9a 0x82c09e8259037a 0x58420484130862 0xc8c008812b037e) (w 0x6342c280130022 0xeac0a0854d03f2 0x7ec1054013835a 0xf3c0d682250412))) (q (q (w 0x2403240e18026 0x2474165843b0e4e 0xf3c0d683ab0962 0x15cc298856f0026) (w 0x260c680e103da 0x20c009c2390079 0x263968008807b 0x862032c10b0235)) (w 0x5ac1844083845e 0x70c1de40e18456 0x12b848e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10738679948),(1,12953509984),(2,15638241382),(3,8412706206641256816736),(4,15906611296),(5,13423403111),(6,15369789542),(7,1108016365116514430),(8,128657491853459),(9,14227611673),(10,9445732883617782431840),(12,4362510361),(13,1108014715043725414),(14,116556755902524),(15,589330189420595642534363709536),(16,16040050790),(17,486445941273698309),(18,584368453558938542846748917854),(19,574473094970082798742581878982),(21,125358554259597),(22,572010483419717638),(23,9076870068534930620518),(24,135801834078361),(25,12214247431),(26,1044961022799683789),(27,3800484182883069034528),(28,1071984267951915110),(29,819750800901554279),(30,116558434132033),(31,100067035111527),(33,11602029736067659326807038243826720089420366741510),(34,15638012006),(35,12953493600),(36,1026926828181028924),(37,140751716917332),(38,29319771836858589518176262),(40,55616491349506990834901045),(41,9076816018191704055955),(44,900803498022609028),(45,14228652116),(46,12214337590),(47,7379566923176473206856),(48,106114617524378),(49,130857253134438),(50,14765260947),(51,38083487850833777065590790),(52,116560312934465),(53,122610244370528),(54,104465887043686),(55,58337459990946488410103861),(56,16577388646),(57,1908838),(58,125907840344228),(59,4706036548646205154048640669245537),(60,2023526),(61,16576921702),(63,11678236816),(65,68916889258320926084431968),(66,124806248095906),(67,12282290278),(68,9445804950009323208909),(69,486445941139406884),(70,1967626492090138448963675242037254),(71,110514207752337),(72,29319144566479895058849804),(74,105565331554356),(75,414377899861417989),(76,129755862540384),(77,1026937276159164516),(78,990902431893364832),(79,105565196312628),(80,77380034168492422027870305),(81,1769972933713297474),(83,12953329760),(84,382836206641291283),(85,396351403905458184),(87,14765260940),(88,3578965618115186204678),(89,2048768510207443320906212068868100),(90,117112149655684),(91,1107986125794902118),(92,1806001730732261442),(94,16040452198),(95,13490511974),(96,207993875130454222513822023684),(98,10805780576),(100,572010482681241625),(101,70124486759219518130684007),(102,116561655931021),(103,382842255767388166),(104,810731501515186228),(105,1108004268877750419),(106,14832803936),(108,14295441504),(109,32040076413534074370097218),(111,118760209375385),(112,106115624272017),(114,11208515686),(115,1499289),(116,131404995551334),(117,11745419366),(118,972892981723054182),(119,436889297707253777),(120,125907571621990),(121,262470491963644309505084358662),(122,564546601781202169278346207238),(123,8449581673792694001800),(124,1126025815219691622),(125,1031441426146426982),(126,69826908110910),(127,3006729),(128,100617461874790),(130,64080152286572414062968838),(132,1302683),(133,1269907),(134,14698111123),(135,1794203),(136,120409476579487),(137,1794195),(138,14462819345579271913478),(139,486444290798067732),(140,9445859000898815385726),(141,14765260954),(142,14765211788),(143,77379665039925374580719701),(144,9445732875369163464800),(145,1130529415048634578),(146,32039855012065095822385156),(147,116561118920768),(148,729663412841750553),(149,104465954169007),(150,2555823798236346395029036312240144),(151,125908377215072),(152,8449581669393506705492),(153,8043739793367436673121),(154,122608499933345),(155,55531243479117),(157,129757741351014),(159,106114550341790),(161,125906229338259),(162,83568588398616),(163,2056318),(164,11678261344),(165,58830852235300),(166,29319771836854738878513156),(169,130857454297190),(171,117108055720032),(172,1022434226891956326),(173,12953329823),(174,10805829728),(175,16577388670),(176,2023550),(177,16846250110),(178,106112603906144),(179,12953329817),(180,1744992),(181,12953329809),(182,16846119038),(183,137454926413920),(184,8781713156154645291153),(185,88520954880096),(186,106113677860960),(187,8187977805),(188,14832853205),(189,15772229734),(190,17248559230),(191,135255098613943),(192,12819292286),(193,1026890540740517953),(194,4685770268035451887622),(195,9224425985282399314074),(196,117108257054780),(197,15704875175),(198,14832853088),(199,124256559333539),(203,974901),(214,17248010336),(217,1071984269831250022),(219,436885452101181446),(220,1324114368627269666),(221,16040452222),(222,106115691372670),(223,14966308960),(224,9076829499850306502758),(226,4371118938472626196593694367759398139850702852),(227,12953575550),(228,14967070846),(229,105015642677374),(231,105015642808446),(234,334876401246361393144481874364579447382084),(236,1153051260469248096),(237,110514072764512),(238,584377823914875376269286883422),(240,15905841212),(241,15772139683),(242,12953043046),(243,106115691053182),(250,6778748993),(251,262473817026188621641226010630),(253,12819095678),(254,117111276945504),(256,12819226750),(257,141300197212256),(258,12282404997),(259,21103887997606946652376657574936903686),(260,122606217838688),(261,1153052361390276734),(262,9445859000902036734078),(263,8634071639125398847512),(264,30529029805961730265759748),(265,9445859000900962992254),(266,1153058959533260896),(268,118761551593568),(271,14832804045),(276,14698610901),(280,108862792253542),(284,5704785945),(286,105563317854232),(293,9261337509270549151846),(301,74356907845604322384740498),(302,633883334198592281802164404277),(308,1108016365787439206),(309,14765695129),(310,105563384447030),(312,163421989087109479419942584324),(313,855784546460942438),(314,59380138156092),(315,1108014716520284262),(316,106115624075360),(318,46733673799686),(321,7248511041),(323,14294949957),(328,8032096675654088038385333802631174),(331,954868686333870134),(335,8523710517),(337,6789217030038277103708),(338,8191327260608715554912),(341,38387896309796549945917471),(343,12953575568),(354,120960574849205),(357,119311307448416),(363,262470491963644302907209203716),(364,12953509990),(368,135252279746735),(369,954873082366459969),(376,12953460894),(377,9445732883614561083488),(379,1026930678283706420),(383,1507509),(384,1153052362061488304),(389,4501537032622934777875),(394,89070240825411),(397,954846689792385077),(398,224307687669826),(399,108312768168068),(406,4362526767),(407,106115086327859),(411,119311307055200),(412,3578965623612878561286),(416,990910679573143714),(420,130307899932826),(422,105558821044277),(429,900825485637623872),(437,129203489095812),(438,120407396073604),(446,396351403905458196),(448,120960574709892),(451,8560320698775345209508),(452,14698307716),(453,1450142),(455,633891798155496993303129145440),(457,17248559200),(464,864790645331607616),(465,130857051955302),(479,1157531219925573796),(481,2576128492272047016320048250077190),(482,8560194570494498078865),(487,14027399264),(490,14026940512),(491,941364485729419361),(493,50033685340228),(494,531454995149791251),(502,972878686260035737),(503,106115624075417),(505,1130529415317094613),(512,7181475932),(518,382842255901630470),(520,108312969625746),(524,1126024165952208998),(529,125908377215129),(531,138004078960837),(532,14564368480),(535,14564270176),(536,14563876960),(540,905324690909896800),(541,119310501748832),(543,1126006021661343888),(552,8523653173),(553,414379549934166035),(559,4685909893919766388768),(573,995415378645057633),(575,1126006021661474960),(581,128105185050676),(583,9445732885817342951520),(584,9445732885817342558304),(585,9445732885816805687392),(586,8191345279406278180960),(594,1126035162142490787),(597,67076988084309),(599,1581237),(600,633895425966095133300089233584),(602,1328587180855132166),(616,1108014716319080626),(617,5192871329514251331994331001659550),(618,125909316288644),(631,11073413173),(637,60449869973376669378093062),(665,1482915),(685,2576168112700570624422408457125954),(686,1648386740300103726),(711,619044377030187124733630783666),(775,11073396786),(794,3252501),(801,3350817),(804,57181383196737),(818,905319193217540233),(831,1026909785281298532),(837,954852191243370580),(845,810737003167514676),(869,729666712316706840),(872,12349513861),(894,589330793883280211041428635680),(915,1053962173800874068),(933,16577446042),(948,116558433886297),(971,77379960363496781145694330),(977,32989040254996),(980,436884902144081945),(981,9445732870418139185206),(988,14831943740),(1000,12349513875),(1010,101715093749812),(1018,12349513891),(1031,8523653180),(1037,12953510041),(1044,270245117116358661),(1045,106115624272032),(1049,1108014716319056050),(1052,8560149538896942063752),(1053,6174507059),(1057,653663776060946523738429652996),(1058,8523710524),(1059,59380540940324),(1061,129208187396292),(1068,1044961022799683717),(1073,3557179428),(1076,486445941139144740),(1080,905329640255783065),(1086,69825498619957),(1087,486445391383535689),(1090,16845807780),(1092,1062975421309100233),(1096,3691421732),(1099,827445),(1101,14765695177),(1103,129208187396260),(1104,1482916),(1107,14765695172),(1115,16040419490),(1116,137451705639082),(1117,34088551882790),(1120,8523579452),(1122,15772459172),(1123,553993337607725124),(1131,15905841205),(1132,7859177765495039320128),(1135,138004079018197),(1136,999917877821104281),(1140,8523710556),(1143,382838957232504857),(1144,486444290798067748),(1146,67077457846357),(1147,69826236915797),(1148,130300315967573),(1157,999920078253867162),(1166,1053962173263806516),(1172,12282405028),(1177,69826907758642),(1183,12953510069),(1190,9224435015574619504751),(1192,531454995149824019),(1197,50583441154115),(1200,1157550457016320096),(1204,69825498619964),(1209,572022030103961662),(1215,6778593333),(1217,32644834507276465109377092),(1230,129205569732783),(1231,15369511093),(1239,1482789),(1252,6510305340),(1257,12953493682),(1259,876604),(1280,6913040420),(1281,7084364974254185283648),(1287,8523653185),(1299,1482905),(1309,70125077064031577861980292),(1310,1499317),(1315,125909249663177),(1319,14832099436),(1327,15369674953),(1336,1053968221517553861),(1338,1031443076219551877),(1343,6778445877),(1347,531485236149411907),(1360,109413420777604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4f6010817d0419 0x6417782470129 0x93c126869a8283 0x506120814083db) (w 0x840f3824b0279 0x12840ee41f980f6 0x5d415241dd8782 0x8962d7838e82eb)) (q (w 0x90c12286d10cfd 0x8be0a086d70532 0x97a11bc1cf04fd 0x19fa122c299045e) (w 0x472124c1a5033e 0xfe4003810b0752 0x1d3435a833901aa 0x1b5c38f82ef0136))) (q (q (w 0x67c12480b5048a 0xbbc122809b034a 0x1e51e822f04c6 0x15fc18083d503f1) (w 0x42403f409b8042 0x42c000411d887e 0x51c0b0820c834b 0x836053830e83f3)) (q (w 0x1cca0b2c165055d 0x1ba003c007095e 0x59c08d810905e2 0xcdc041406f8536) (w 0x1ad413e408381aa 0x1df400387090e9a 0xae402881e6845f 0x5f414d822d0622)))) (q (q (q (w 0x146003870902ce 0x12420f3c3670929 0xcdc06a8961037e 0x6da117c22f018a) (w 0x8bc38f874d0d6a 0x14638f80510e66 0x9e204dc2030135 0x26a0dbc0a7038e)) (q (w 0x1cca04dc22d00e6 0x1c2436b8019036e 0x14436b80b1000e 0x1c384874d0d6a) (w 0x61439940518e3e 0x1c384874d0d6a 0x1c38482b70092 0x47a024c0510e3e))) (q (q (w 0x29c3be822d0726 0x12436b80190e66 0x36a08fc0070e12 0xe742a282b912e6) (w 0xfa4460829f04f2 0x6439980a7023e 0x65c3a680490dae 0x1440038709056e)) (q (w 0x12405886d680a3 0x1c384874d0d6a 0x2382024c0510e3e 0x39c36b4051837e) (w 0x1c38487330032 0x38408e40db8092 0xa3c0a3824705c2 0x1240af80db037a))))) (q (q (q (q (w 0x12400180da81c3 0x36c0c180e081b7 0x1ccc40d80f4823f 0x1ad407080db023e) (w 0x12400387090e9a 0x1261048120800f 0x36e0a382010231 0x38610e81fb00fd)) (q (w 0x82a07ac32b0c91 0x1f40244119839e 0x4840dd81188093 0x4660e5807e80fb) (w 0x47e06282990871 0x8da090c5b304d9 0x6bc1ee41838386 0x1cc260821103aa))) (q (q (w 0x21fc26d84690062 0x1f944c1811707b6 0x6440cd819d0df2 0x144c195841b11e2) (w 0x1c2a481210d2a 0x47c12e86f88063 0x1c3c02d80310e52 0x84a018c1ad01ce)) (q (w 0x5840a3821501c2 0x31404140e1837e 0x79c10c40838062 0x7f419b80d5018a) (w 0xc60418031037e 0x260c26d819d0165 0x15241ed88f1022e 0x20e1958513083e)))) (q (q (q (w 0xe2c25840b38d2a 0x54247815d031a 0x6fc2178527079e 0x1b1c02d80b30e52) (w 0xb5a00ac0070062 0x176c19981950b96 0x114c4c1808b0802 0xc620f81370a92)) (q (w 0x560b481ad0029 0xbca045c15f0305 0x6fc21880e102e6 0x144c07a40b3835a) (w 0xf3c3dc848e818b 0x10bc15a8549035a 0x2cc06282e3037e 0x5600a805b000e))) (q (q (w 0x2ce28989af10d1 0x22e200ac1690029 0x71c00a40e1828e 0x8b4101820c81eb) (w 0x98a00ac0f5002a 0x136a07ac5331406 0x101c1394117824a 0x5040af8181001e)) (q (w 0x1cc01080870072 0xab41008084801f 0x51c08585ab0552 0x21607380948073) (w 0x1c37c8a7f04d9 0x4e4156411f944e 0x3ac0c5807f01c2 0x2fc1188277011e)))))) (q (q (q (q (q (w 0xfac286832700f6 0x162c39480310a4e 0x1c9434a88f50106 0x51c23284250a92) (w 0x1b1c44b86f90482 0x1ec01c403180b6 0x6441d0884707c6 0x1524120853304c6)) (q (w 0x47c44b86f90062 0x212018c015000e 0xe60038a27112e 0x1b32042ca7f013d) (w 0x3a047c6c312fe 0x54404a86ff006e 0xde15a808f0032 0x3e00788970d85))) (q (q (w 0x23e36280190ded 0x172c2e48467022d 0x28042ee85e3033a 0x23c00784c30a1a) (w 0xfa4042803706ae 0x3e15a854900d2 0xde15a85490165 0x21636686a109f5)) (q (w 0x10ac1d1815907ed 0x117414140b387be 0x16c01b80851136 0xde15a854904ea) (w 0x21602d80c505c5 0x144c0fa82870c91 0x3740804085810a 0x6440cf8a010252)))) (q (q (q (w 0x1b3438a82051252 0x15408c4085810a 0x22c28680b700da 0x57c11f828b0546) (w 0x15602d829708ca 0x1922036c0210165 0x172c2e48467024a 0x28042ee8283033a)) (q (w 0x1b428682b50a92 0x2141ab805507d2 0xe42a4800f006e 0x3e00a80070062) (w 0xc7a00ac8390195 0x4d410940318486 0x51c0e380db061e 0x77c45b403782fa))) (q (q (w 0x5ac15381f9023a 0x51c01b830f0b3a 0xde116817d038e 0xcbc12a400f801e) (w 0x1b60e3813c80ab 0x46a042c15b027d 0xbc2045c17908aa 0x2ce18782a90212)) (q (w 0xb3c09580851055 0x44c12d40b7851e 0x1e405f842b0266 0x114400340c587be) (w 0xb437c40cb801e 0x36e00786fb0d1a 0x59c21680df07dd 0x15242e388f50e0a))))) (q (q (q (q (w 0x32c06d800f000e 0x143406282f681bb 0x14ba06fc00f000e 0x3bc0e240e18aaa) (w 0x25440638107036a 0x28c09282d70c7a 0x6540f480e10172 0x130c500802309b6)) (q (w 0x11842d785c711ea 0x3c42288e908ce 0x3ba011c0070a92 0x7dc021c043018e) (w 0x52c27084c70ab6 0x3c2d7800709ba 0x156c02182d68203 0x10e00785af000e))) (q (q (w 0x31c0dc80ef0969 0x53c04840c792a2 0x155c06382708123 0x10c04884c50a5e) (w 0x6740f581f103d2 0x31437f8101032a 0x1bdc06480df0046 0x23d438286fb0d1a)) (q (w 0x23a423384610b8e 0x37436188450b5e 0x1c2a4800f0196 0x8e06580db016e) (w 0x9e41c9845d0449 0x23a450786f9014e 0x3c00385490196 0x41c05440238046)))) (q (q (q (w 0x10e05c82d70c7a 0x1a054c1911251 0x2e600785c70956 0x64444d835b09c1) (w 0x283c193824104c6 0x1524474845d058a 0x16c0078023000e 0x8c25780b9018b)) (q (w 0x31e02380228173 0x31c00780390479 0x2a438740398172 0x11a407082d70616) (w 0x7a40ca819d08c6 0x130c407884711d2 0x16bc2e385490046 0x1c11c86950e4a))) (q (q (w 0x1252054c039001e 0x9405e84830292 0xdbc1d381cd0af6 0x117405f802706d2) (w 0xfa41e785af11d2 0x2ba012c527001e 0x2a41f481db0056 0x1f441d040278172)) (q (w 0x52411380eb03a2 0x8e405480250a4e 0x152400785c70072 0x9c01180b9000e) (w 0x3c0038549149e 0xd02007c0b9085e 0xb2c01180d50a66 0x3e05c800f00b6))))))) (q (q (q (q (q (q (w 0x8e434a80830e51 0x3140078039000e 0x1e05c8023008e 0xc52007c21f041d) (w 0x135c00340118022 0x16ac2eb891c8047 0x21644cf81ed1066 0xf7c03c8025800e)) (q (w 0x1c0068005006a 0x10a41f98418804f 0x98a015c007001a 0x21640d380f50282) (w 0xe6003800d000a 0xd40108277003d 0x1c03d800d000a 0x9c01c8094803f))) (q (q (w 0x1c002889e8073 0xd412584188107 0x1c00680050042 0x7b409184188153) (w 0x341ef842d14ea 0x58c48e40b9800e 0x2e436140bd82da 0x3c46f40b98072)) (q (w 0x1e412085ab0036 0x6e003800d07be 0x1c1f4842d0261 0x6e05c80390036) (w 0x2a611e82410151 0x50c274803104c1 0x1442c8299034e 0xb2018c007001a)))) (q (q (q (w 0x2a2062c70f0d22 0x2e401c801b0062 0xb406a802a8037 0x1be436181410d1a) (w 0xd405e84188057 0xac003800d000a 0x1637c86c30282 0x12015c68d0059)) (q (w 0x1600d802701ce 0x1a013c1a7000d 0x148c003402d8a4a 0xd626680068063) (w 0x1a01cc4cf000d 0x139c00340a989d6 0x2f627280068173 0x1a063c345000d))) (q (q (w 0x153c00340cb8686 0x36e0d1800681ab 0x1a06ec1ab000d 0x68400340df8352) (w 0x3ae274800681c3 0x1a077c54d000d 0x291c00340f590b2 0x41e0e080068203)) (q (w 0x1a084ca71000d 0x20cc003411794ea 0x47e2c780068233 0x1a090c427000d) (w 0x237c00340f781ee 0x49609d80068247 0x1a078c0f1000d 0x3400340fb81f6))))) (q (q (q (q (w 0x4a64448006801b 0x1a095c4d1000d 0x108c00341319096 0x8e011848a8267) (w 0x1a09ac387000d 0x224003406380c6 0x4de25280068113 0x1a09cca5f000d)) (q (w 0x231400340f981f2 0x4be09780068277 0x1a03ac075000d 0x28f4002400789aa) (w 0x78405440058036 0xa7c29f81248037 0x15209ec0050153 0x1409e8191056e))) (q (q (w 0x43c045890a80ab 0x774251408b87c2 0x17e210805e827b 0x2a209fc10b0e95) (w 0x8f400c870f09de 0x9aa0a1c00500aa 0x20c084414982f2 0x13bc006801b0292)) (q (w 0x3140a18005056e 0x6e0a180d900aa 0x294365802102a5 0x27240a6807301ea) (w 0x224415b80b10332 0x1400d800d0066 0x4340e4845a80ab 0x2d40b6817906da)))) (q (q (q (w 0xadc4e4804c8107 0x15434886c5009b 0x6c04d4055800a 0x2b42d540c580aa) (w 0x7c07481570496 0x39406580b5063e 0x1cc07a8a3b01d6 0xa7407d807b001a)) (q (w 0x6c0028251018a 0x26c387401f80aa 0x15400f84ef011e 0x7e00282510036) (w 0x221410f80dd0021 0x175c09083f90a66 0x8d408c85ab0df6 0x16cc00689330466))) (q (q (w 0x1c92008c3df00f2 0x51c2d5814100da 0x3403c83df0022 0x7e00f87110d92) (w 0x229a029c0530211 0x14c05e4055818e 0x14d446b8071001a 0x1cc05480f9020e)) (q (w 0x7c038808700c6 0x24fc37d4005800a 0x492029c01f000a 0x1c629f806d804e) (w 0x14c39282b5108a 0x1c92029c0050df6 0x7c029801905b2 0x18a002c0050d92)))))) (q (q (q (q (q (w 0x1400f80538042 0x6c0088710800b 0x4407380048023 0x9a45508418800b) (w 0x1cc006802f01ea 0x140a3807b0042 0x49406f8388800b 0x1e400683e50b56)) (q (w 0x13436940118bae 0xcc18d801b84fa 0x23dc382401f8ed2 0x4429f801f005f) (w 0x3dc03f4011800a 0x3b410d80d70cca 0x1140d980bf01e2 0xdb200fc00d0866))) (q (q (w 0x175c09b80eb0052 0x44c0878001019a 0x1cc002800d02ce 0x441f2801f00f2) (w 0x1ab400d87048003 0x40448e40118e8a 0x9ba00fc00d02f6 0x10c08a823b0362)) (q (w 0x117a014c0a301e6 0xa60148485027a 0x1bfc0488097045a 0x1bdc3468073003e) (w 0x7bc2a281f30d86 0x23d44ad82ab056e 0x44232817712d2 0x16bc00287690b8e)))) (q (q (q (w 0x55437e40018002 0xabc07e80810aa6 0xbbc1f7822d0572 0x171c155816701c6) (w 0x7e18e86430b5e 0x119447a820700e6 0x1c1437d868d082e 0x38c17785af000a)) (q (w 0x117403740438b8e 0x144b4871b1182 0x60008043056e 0x16bc47a8207003d) (w 0x105c2e380e305de 0x235c017401f88ca 0x6000853f000a 0x9042d5404380da))) (q (q (w 0x3bc39383e50bae 0x342e388f501aa 0x14fc03c8001000a 0x9f437c40018086) (w 0x16c03487250d2a 0x1c447a4043800a 0x10c002805b0b8e 0x23d2000c1e50002)) (q (w 0x14fc20b8465118e 0x10e07580b9064e 0x8d434a87250209 0x14034870f0df2) (w 0x3402140458002 0x1cc013800500b6 0x1032000c0450002 0x72022c7250d2a))))) (q (q (q (q (w 0x25409380638562 0x1b2434280ce80db 0x59413c406f91de 0x1b40008071814e) (w 0x34437c406d800a 0x1ee010816e80f3 0x92a022c0450e1d 0x3401081ad0112)) (q (w 0x4039806d00f6 0x36197806e8003 0x4010c0271141 0x1ac0c684908003) (w 0x49c16c800080db 0x2002c005007a 0x4073800500a6 0x1451e8000800b))) (q (q (w 0x1609c80108003 0x43c0c383bf0551 0x14e120838d0bae 0x37418380650d15) (w 0x904025826305fe 0x78c03a872680cb 0x12c06d87f50606 0xc1c0d2868a80df)) (q (w 0xbfc23d83ad01ba 0x14c120806504c6 0x12c029806f0096 0xab2002c139000a) (w 0x47411583c50316 0xb401c818f049a 0xe608785d7071a 0x74c01d818b00c1)))) (q (q (q (w 0x4441b682f1009e 0x44c1c6802d0072 0xdb201cc001021e 0x44c01c80e101be) (w 0x247401a80428073 0xee01c8075005a 0xec00dc0330035 0x105c1f4846512b6)) (q (w 0xab445b81708077 0x17544ce8349023a 0x171447c81288097 0x12c48e81870b3e) (w 0x6c34d81ed0216 0x105c1f4846512b6 0x37c0708039005a 0x6e05b80050076))) (q (q (w 0x9c4e985a70085 0x16002801b005a 0x15c1f7822d0029 0x59c000802d0536) (w 0x16002816710e2 0x3bc06a80391239 0x1400180050132 0x1c9c14f806a8037)) (q (w 0x2407780d50926 0x2641e783930a7e 0x32013c0a7025e 0x6c0018027056e) (w 0xe0028047000a 0xb40ba80090f2d 0x10ec04e83cf0726 0x124269400d8b8e)))))))) (q (q (q (q (q (q (w 0x10ec04e83cf005a 0x34101806d0406 0x14001843b014e 0x42c0f1836a8007) (w 0x22c08d80cb123a 0x1042002c8a700aa 0x4ec0f18025027e 0x5e448e8131006a)) (q (w 0xc0c1838005043e 0x24c15740058046 0x8b441580af002a 0xfc0eb400d8002) (w 0x340b5805908fe 0xc02a83810246 0xab2006c001045a 0x104445b81ed0216))) (q (q (w 0x15ec00ac0f501c2 0xd409d81310baa 0x23a403b891d0a7e 0x3422e821f02f2) (w 0x8c11683df000a 0x2532002c0010006 0xa8407e803501de 0x22c08d82b9123a)) (q (w 0x409185b50166 0x11fc10b857e801b 0x340b5808507ae 0x1541c081230196) (w 0x282006c003114e 0x4ec09885d5002a 0x23a448e853f006a 0x8c22e821f02f2)))) (q (q (q (w 0x8c0018005001a 0xf0c0464005845a 0x7fc155852906ca 0x87c48e83270082) (w 0xfdc08183ed08ba 0xbbc0b3826b0452 0x144434686fb0b6a 0x38c1ef80030dfe)) (q (w 0x14000842d0536 0x16001805f0b8e 0xcc19789330161 0x4177805d0b6a) (w 0x29402a8006801b 0x14fc060845d0172 0x6640c988c104ae 0x218c15b829f0322))) (q (q (w 0x42da80331266 0x14018832f001a 0x6bc27781d0800b 0x1741f782b91176) (w 0xc40b3829b05de 0x143828011045a 0x2440144005816e 0x5dc0f7854503e6)) (q (w 0x25c29f8031045a 0x171c23289690192 0x1bdc37f86c3005e 0xfa400186fb0d1a) (w 0x42da8005082e 0xc6c019827c8007 0x1420b83e90006 0xc400f4003816e))))) (q (q (q (q (w 0x1a3423288e90a7e 0xc002887d0df6 0x38409a4003806e 0x6dc0018070800b) (w 0x1be2001c4af0006 0xc3928695009a 0x6437d802a801b 0x5a4001823d001a)) (q (w 0xf41a680788023 0x84001801100b6 0x1b1c010800c8023 0x2c0fe400d8006) (w 0x440068015825e 0x1e8c3d5401b8002 0x1be415b80bb037e 0x440d6805b0d8e))) (q (q (w 0x3400d80210006 0x424003817e801b 0x30c4538055014a 0x117414880170c6a) (w 0x4b44eb80ab06fa 0x884111812b00ce 0x27c4e482fd02be 0x1ea437d868d012a)) (q (w 0x640a0842502a2 0x3415a83e90022 0x20c08f40178006 0x4dc1fc80550702) (w 0xf7c0088161028e 0x20ec307813a8033 0x3415a845d001e 0x3e00b86c30032)))) (q (q (q (w 0x400780110029 0x16c0a28078801f 0xc006800f0026 0x3e071800d8042) (w 0x4600188d90019 0x3400882b50311 0x1c002831e8023 0x45c069822907ee)) (q (w 0x2c0b083df085a 0x16000800d0266 0xd8442181991051 0xc40024007801e) (w 0x16a002c0210022 0x142007c0050006 0x123a008c00d0862 0x6b41e7843b037e))) (q (q (w 0xc0224013801a 0x560018095001e 0x157200bc27d001d 0x2a1c196800701fe) (w 0x1ce438885110836 0x5c18c831706f6 0x401980630b62 0x762003c005001e)) (q (w 0x124009838b0012 0xadc003800d035a 0x54034800500c6 0x1e0028003012a) (w 0x1be4001834d001d 0x6fc03e40038006 0x42004c00d035a 0x7403480090016)))))) (q (w 0x1c0028001056a 0x210006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h84 h93 h94 h107 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1135 7),(R u107 Z2203 107),Z3263⟩,⟨Z334,Z1390,(R Z2381 u126 126),Z3866⟩,⟨Z597,Z1638,Z2642,Z4023⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),(R u120 Z2911 120),Z4139⟩⟩,⟨⟨(R u1 Z44 1),(R u22 Z1184 22),(R u60 Z2240 60),Z3359⟩,⟨(R u71 Z370 71),(R u93 Z1487 93),Z2444,Z3915⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R u120 Z2685 120),Z4045⟩,⟨(R u84 Z894 84),(R u101 Z1933 101),(R u121 Z2940 121),(R u84 Z894 84)⟩⟩,⟨⟨Z141,(R u121 (R u93 Z1268 93) 121),(R u37 Z2278 37),Z3470⟩,⟨(R Z462 u14 14),Z1562,Z2488,(R Z3939 u14 14)⟩,⟨(R u71 Z751 71),Z1753,(R u62 Z2758 62),Z4083⟩,⟨(R u84 Z947 84),Z2011,(R u121 Z3040 121),(R u84 Z947 84)⟩⟩,⟨⟨Z291,(R (R Z1338 u74 74) u122 122),(R u62 Z2332 62),Z3663⟩,⟨Z540,(R u93 Z1590 93),(R (R Z2567 u58 58) u178 178),(R Z3965 u14 14)⟩,⟨Z791,(R Z1842 u164 164),(R u120 Z2834 120),Z4108⟩,⟨(R u93 Z1064 93),(R u121 Z2096 121),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1148 7),(R u107 Z2217 107),(R u120 Z3310 120)⟩,⟨(R u7 Z341 7),Z1421,(R Z2404 u43 43),(R Z3897 u14 14)⟩,⟨(R u93 Z628 93),(R Z1653 u94 94),Z2646,Z4028⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),(R u57 Z2923 57),Z4153⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1217 120),(R u107 Z2250 107),Z3384⟩,⟨(R Z410 u137 137),(R (R u93 Z1496 93) u94 94),(R (R Z2461 u64 64) u176 176),Z3919⟩,⟨(R u7 Z720 7),Z1724,Z2700,Z4067⟩,⟨(R u84 Z906 84),(R u101 Z1938 101),(R u121 Z2944 121),(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1276 121),(R u37 Z2290 37),Z3505⟩,⟨Z499,(R Z1574 u29 29),(R u57 Z2503 57),Z3946⟩,⟨Z765,Z1760,(R u62 (R u22 Z2771 22) 62),Z4089⟩,⟨Z958,Z2048,(R u62 (R u57 Z3110 57) 62),Z958⟩⟩,⟨⟨(R u7 Z311 7),Z1353,(R u62 Z2346 62),Z3670⟩,⟨Z557,(R u93 Z1595 93),(R Z2591 u122 122),(R Z3969 u14 14)⟩,⟨Z797,Z1865,(R u120 Z2841 120),Z4115⟩,⟨(R u22 Z1081 22),Z2117,(R (R Z3233 u64 64) u191 191),(R u22 Z1081 22)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1165 71),(R u107 Z2221 107),Z3319⟩,⟨(R Z360 u136 136),Z1426,(R u107 Z2414 107),Z3905⟩,⟨(R u93 Z641 93),Z1657,(R u60 Z2655 60),Z4036⟩,⟨Z864,Z1905,(R u57 Z2927 57),Z864⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1228 120),(R u107 Z2256 107),Z3390⟩,⟨Z443,(R u22 Z1511 22),Z2472,Z3925⟩,⟨(R u71 Z736 71),Z1729,(R u101 Z2729 101),Z4072⟩,⟨Z928,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3001 57) 60),Z928⟩⟩,⟨⟨(R u84 Z184 84),Z1288,(R u101 Z2310 101),Z3609⟩,⟨Z522,(R u93 Z1581 93),(R u121 Z2525 121),Z3950⟩,⟨Z777,(R Z1791 u43 43),(R (R Z2804 u86 86) u126 126),Z4093⟩,⟨(R u84 Z1018 84),Z2055,(R u121 Z3143 121),(R u84 Z1018 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1364 u28 28) u155 155),Z2362,Z3754⟩,⟨(R (R Z572 u28 28) u140 140),Z1608,(R Z2615 u179 179),(R Z3974 u14 14)⟩,⟨Z801,Z1870,(R u120 Z2888 120),Z4121⟩,⟨(R u22 Z1093 22),(R (R Z2143 u58 58) u170 170),Z3245,(R u22 Z1093 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2236,Z3324⟩,⟨(R u71 Z366 71),(R u84 Z1434 84),(R u107 Z2427 107),Z3911⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 (R u1 Z1672 1) 37),(R u84 Z2677 84),Z4040⟩,⟨(R u22 Z881 22),(R u37 Z1910 37),(R u121 Z2936 121),(R u22 Z881 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1245 57),Z2264,Z3424⟩,⟨Z455,Z1553,Z2484,Z3929⟩,⟨(R u71 Z745 71),Z1749,(R u101 Z2745 101),Z4079⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1988 71) 101),(R u121 Z3036 121),(R Z940 u20 20)⟩⟩,⟨⟨Z189,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3635⟩,⟨(R u107 Z529 107),Z1585,Z2560,Z3955⟩,⟨Z785,Z1819,Z2824,Z4103⟩,⟨(R u84 Z1022 84),Z2064,(R u62 Z3166 62),(R u84 Z1022 84)⟩⟩,⟨⟨(R u71 Z327 71),Z1384,Z2373,Z3823⟩,⟨(R Z593 u74 74),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2620 u179 179),Z4019⟩,⟨Z806,(R u37 Z1882 37),(R u120 Z2907 120),Z4131⟩,⟨(R (R u22 Z1100 22) u150 150),(R (R Z2168 u74 74) u122 122),Z3259,(R (R u22 Z1100 22) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1137 7),(R u107 Z2205 107),(R u120 Z3298 120)⟩,⟨(R u7 Z336 7),Z1391,Z2382,Z3868⟩,⟨(R Z598 u74 74),Z1639,Z2643,Z4024⟩,⟨(R Z833 u145 145),(R u101 Z1891 101),(R u57 Z2919 57),Z4147⟩⟩,⟨⟨(R u1 Z45 1),(R u22 Z1196 22),Z2241,Z3372⟩,⟨Z386,(R u93 Z1489 93),(R (R Z2456 u64 64) u176 176),Z3916⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R u120 (R u84 Z2686 84) 120),Z4049⟩,⟨Z899,(R u101 Z1934 101),(R u121 Z2941 121),Z899⟩⟩,⟨⟨Z156,(R u121 Z1270 121),(R u37 Z2281 37),Z3475⟩,⟨(R Z465 u14 14),Z1563,(R u57 Z2490 57),Z3942⟩,⟨Z754,Z1755,(R u22 Z2760 22),Z4084⟩,⟨(R u84 Z948 84),Z2022,(R u121 (R u107 Z3041 107) 121),(R u84 Z948 84)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u62 Z2335 62),Z3665⟩,⟨Z546,(R u93 Z1591 93),Z2586,(R Z3966 u14 14)⟩,⟨Z794,(R Z1843 u164 164),(R u120 Z2836 120),Z4109⟩,⟨(R u93 Z1067 93),(R u121 Z2100 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1149 7),(R u107 Z2218 107),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z342 7),(R u84 Z1422 84),(R Z2408 u43 43),(R Z3898 u14 14)⟩,⟨(R u93 Z631 93),(R Z1654 u94 94),Z2647,Z4029⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u57 Z2924 57),Z4157⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1225 84),(R u107 Z2251 107),Z3385⟩,⟨(R u65 Z424 65),(R (R u93 Z1497 93) u94 94),Z2462,Z3920⟩,⟨(R u7 Z722 7),Z1726,(R u37 Z2703 37),Z4068⟩,⟨Z910,(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122),Z910⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1277 121),(R Z2299 u173 173),Z3506⟩,⟨(R Z515 u43 43),(R Z1577 u29 29),(R u121 Z2516 121),Z3947⟩,⟨Z768,Z1761,(R u62 (R u22 Z2773 22) 62),Z4090⟩,⟨Z969,(R u120 Z2051 120),(R u62 (R u57 Z3111 57) 62),Z969⟩⟩,⟨⟨(R u7 Z312 7),Z1358,(R Z2351 u14 14),Z3689⟩,⟨(R (R Z569 u28 28) u140 140),Z1597,(R Z2592 u122 122),(R Z3970 u14 14)⟩,⟨Z798,Z1867,Z2843,Z4118⟩,⟨(R u22 Z1087 22),(R (R Z2138 u58 58) u170 170),(R (R Z3234 u64 64) u191 191),(R u22 Z1087 22)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1167 71),(R u107 Z2222 107),Z3321⟩,⟨(R u71 Z361 71),(R u84 Z1428 84),(R u107 Z2415 107),Z3906⟩,⟨(R u93 Z644 93),(R Z1658 u94 94),(R u60 Z2661 60),Z4037⟩,⟨(R u22 Z869 22),(R u37 Z1906 37),(R u57 Z2928 57),(R u22 Z869 22)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1235,(R u107 Z2258 107),Z3412⟩,⟨Z444,(R u62 Z1513 62),Z2476,Z3926⟩,⟨(R u71 Z739 71),Z1732,(R u101 Z2736 101),Z4073⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3003 57) 60),Z932⟩⟩,⟨⟨Z185,Z1305,(R u101 Z2311 101),Z3610⟩,⟨(R u107 Z523 107),(R u93 Z1582 93),(R u121 Z2529 121),Z3951⟩,⟨Z778,(R u107 Z1799 107),Z2806,Z4094⟩,⟨(R u84 Z1019 84),(R u120 Z2056 120),(R u121 (R u93 Z3144 93) 121),(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1365 u28 28) u155 155),Z2366,Z3756⟩,⟨Z578,Z1609,(R Z2616 u179 179),(R Z3975 u14 14)⟩,⟨Z802,(R u37 Z1873 37),(R u120 Z2889 120),Z4122⟩,⟨(R u22 Z1096 22),(R Z2164 u122 122),Z3251,(R u22 Z1096 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1174 71),(R u60 Z2237 60),Z3327⟩,⟨(R u71 Z367 71),(R u84 Z1437 84),Z2432,Z3912⟩,⟨(R (R Z701 u74 74) u94 94),(R u37 (R u1 Z1677 1) 37),(R u120 Z2679 120),Z4041⟩,⟨(R u22 Z882 22),(R u37 Z1911 37),(R u121 Z2937 121),(R u22 Z882 22)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1250 57),Z2267,Z3425⟩,⟨Z456,Z1558,Z2485,Z3930⟩,⟨(R u71 Z746 71),Z1750,(R u101 Z2746 101),Z4080⟩,⟨(R Z942 u20 20),(R u101 (R u71 Z1997 71) 101),(R u121 (R u107 Z3037 107) 121),(R Z942 u20 20)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,Z3645⟩,⟨(R u107 Z532 107),Z1586,(R (R Z2562 u58 58) u178 178),Z3959⟩,⟨Z787,Z1822,(R Z2829 u56 56),Z4104⟩,⟨Z1023,(R u57 Z2070 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u71 Z328 71),Z1385,(R Z2376 u126 126),Z3824⟩,⟨(R Z594 u74 74),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2636,Z4020⟩,⟨Z809,(R u37 Z1883 37),(R u120 Z2908 120),Z4133⟩,⟨(R (R u22 Z1101 22) u150 150),(R (R Z2169 u74 74) u122 122),Z3260,(R (R u22 Z1101 22) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1139 7),(R u107 Z2207 107),(R u120 Z3299 120)⟩,⟨(R u7 Z339 7),Z1392,Z2385,Z3895⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1642,Z2644,Z4025⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u57 Z2921 57),Z4148⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1213 84),(R u60 Z2242 60),Z3380⟩,⟨Z387,(R (R u93 Z1494 93) u94 94),(R (R Z2458 u64 64) u176 176),Z3917⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R u84 Z2689 84),Z4065⟩,⟨(R u84 Z904 84),(R u101 Z1936 101),(R u121 Z2942 121),(R u84 Z904 84)⟩⟩,⟨⟨Z159,(R u121 Z1271 121),(R u37 Z2284 37),Z3500⟩,⟨Z493,Z1571,(R u57 Z2493 57),Z3943⟩,⟨Z758,Z1758,(R u62 (R u22 Z2762 22) 62),Z4085⟩,⟨(R u84 Z950 84),Z2029,Z3105,(R u84 Z950 84)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u62 Z2341 62),Z3666⟩,⟨Z547,(R u93 Z1592 93),(R Z2588 u122 122),(R Z3967 u14 14)⟩,⟨Z795,(R Z1844 u164 164),(R u120 Z2837 120),Z4113⟩,⟨(R (R Z1072 u69 69) u86 86),(R u121 (R u107 Z2102 107) 121),Z3211,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1161 71),(R u107 Z2219 107),Z3317⟩,⟨(R u7 Z343 7),Z1423,(R u107 Z2409 107),Z3903⟩,⟨Z632,(R Z1655 u94 94),(R u60 Z2649 60),Z4033⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),(R u57 Z2925 57),Z4161⟩⟩,⟨⟨(R u65 Z71 65),(R u120 (R u84 Z1226 84) 120),(R u107 Z2253 107),Z3386⟩,⟨(R u65 Z427 65),(R (R u93 Z1498 93) u94 94),Z2463,Z3921⟩,⟨(R u7 Z725 7),Z1727,(R u37 Z2710 37),Z4069⟩,⟨(R Z915 u86 86),(R u101 Z1940 101),Z2999,(R Z915 u86 86)⟩⟩,⟨⟨Z182,(R u121 (R u93 Z1279 93) 121),(R u101 Z2304 101),Z3525⟩,⟨(R Z519 u43 43),(R Z1579 u29 29),(R u121 Z2519 121),Z3948⟩,⟨Z775,Z1763,(R u120 Z2780 120),Z4091⟩,⟨(R u84 Z1013 84),(R u120 Z2053 120),(R u57 Z3117 57),(R u84 Z1013 84)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1362 u28 28) u155 155),Z2356,Z3746⟩,⟨(R (R Z570 u28 28) u140 140),Z1598,(R Z2593 u122 122),(R Z3971 u14 14)⟩,⟨Z799,Z1868,Z2858,Z4119⟩,⟨(R u22 Z1089 22),(R (R Z2140 u58 58) u170 170),(R (R Z3235 u64 64) u191 191),(R u22 Z1089 22)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1169 71),Z2223,Z3322⟩,⟨(R u71 Z362 71),(R u84 Z1431 84),Z2418,Z3909⟩,⟨(R Z647 u69 69),Z1659,(R u120 Z2674 120),Z4038⟩,⟨(R u22 Z871 22),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u22 Z871 22)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1239 57),Z2260,Z3415⟩,⟨Z450,(R u62 (R u22 Z1515 22) 62),Z2482,Z3927⟩,⟨(R u71 Z740 71),Z1734,(R u101 Z2740 101),Z4074⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),(R u57 Z3010 57),Z935⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3613⟩,⟨Z525,(R u93 Z1583 93),Z2537,Z3953⟩,⟨(R Z779 u14 14),Z1814,Z2817,Z4101⟩,⟨(R u84 Z1020 84),(R u120 Z2057 120),(R u121 (R u93 Z3149 93) 121),(R u84 Z1020 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1366 u28 28) u155 155),Z2368,Z3757⟩,⟨Z579,Z1614,(R Z2618 u179 179),(R Z3979 u14 14)⟩,⟨Z803,(R u37 Z1879 37),(R u120 Z2904 120),Z4123⟩,⟨(R (R u22 Z1097 22) u150 150),(R (R Z2166 u74 74) u122 122),Z3257,(R (R u22 Z1097 22) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u71 Z1175 71),Z2238,Z3328⟩,⟨(R u71 Z368 71),(R Z1443 u124 124),Z2435,Z3913⟩,⟨(R (R Z703 u74 74) u94 94),(R u37 (R u1 Z1678 1) 37),(R u120 (R u84 Z2680 84) 120),Z4043⟩,⟨(R u22 Z883 22),(R u37 Z1913 37),(R u121 Z2938 121),(R u22 Z883 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1251 57),(R Z2275 u124 124),Z3446⟩,⟨Z460,Z1559,Z2486,Z3937⟩,⟨(R u71 Z748 71),Z1751,Z2748,Z4081⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z3038 121),(R u84 Z944 84)⟩⟩,⟨⟨Z284,(R (R Z1336 u94 94) u122 122),Z2329,Z3651⟩,⟨(R u107 Z535 107),Z1588,(R (R Z2563 u58 58) u178 178),(R Z3962 u14 14)⟩,⟨Z788,Z1834,(R Z2830 u56 56),Z4105⟩,⟨(R (R Z1049 u5 5) u29 29),(R u57 Z2074 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u71 Z330 71),Z1388,(R Z2378 u126 126),Z3825⟩,⟨(R Z595 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z4021⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z4134⟩,⟨(R (R u22 Z1102 22) u150 150),(R u107 Z2197 107),Z3261,(R (R u22 Z1102 22) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1146 7),(R u107 Z2214 107),Z3300⟩,⟨(R u7 Z340 7),Z1393,Z2392,Z3896⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1651,Z2645,Z4027⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),(R u57 Z2922 57),Z4152⟩⟩,⟨⟨(R u65 Z65 65),(R u120 (R u84 Z1215 84) 120),(R u60 Z2243 60),Z3382⟩,⟨(R u1 Z389 1),(R (R u93 Z1495 93) u94 94),(R (R Z2460 u64 64) u176 176),Z3918⟩,⟨(R u7 Z716 7),Z1712,(R u120 (R u84 Z2692 84) 120),Z4066⟩,⟨(R u84 Z905 84),(R u101 Z1937 101),(R u121 Z2943 121),(R u84 Z905 84)⟩⟩,⟨⟨(R Z162 u20 20),(R u121 (R u93 Z1274 93) 121),(R u37 Z2287 37),Z3501⟩,⟨Z496,Z1572,(R u57 Z2497 57),Z3945⟩,⟨Z764,Z1759,(R u62 Z2770 62),Z4086⟩,⟨(R u84 Z952 84),(R Z2034 u56 56),(R u62 (R u57 Z3106 57) 62),(R u84 Z952 84)⟩⟩,⟨⟨(R u7 Z306 7),Z1341,(R u62 Z2343 62),Z3668⟩,⟨Z553,(R u93 Z1594 93),(R Z2589 u122 122),(R Z3968 u14 14)⟩,⟨Z796,Z1845,(R u120 Z2839 120),Z4114⟩,⟨(R u22 Z1080 22),(R u121 (R u107 Z2106 107) 121),(R (R Z3232 u64 64) u191 191),(R u22 Z1080 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),(R u107 Z2220 107),Z3318⟩,⟨(R u7 Z344 7),(R u84 Z1425 84),Z2411,Z3904⟩,⟨(R u93 Z635 93),(R Z1656 u94 94),Z2650,Z4035⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z859⟩⟩,⟨⟨Z88,(R u120 (R u84 Z1227 84) 120),(R u107 Z2254 107),Z3388⟩,⟨(R Z436 u74 74),(R u93 Z1499 93),Z2465,Z3922⟩,⟨(R Z728 u143 143),Z1728,(R Z2722 u181 181),Z4070⟩,⟨Z917,Z1958,(R u60 (R u57 Z3000 57) 60),Z917⟩⟩,⟨⟨(R u84 Z183 84),(R u121 (R u93 Z1280 93) 121),(R u101 Z2307 101),Z3608⟩,⟨Z520,(R u93 Z1580 93),(R u121 Z2523 121),Z3949⟩,⟨Z776,Z1765,(R u120 Z2791 120),Z4092⟩,⟨(R u84 Z1017 84),(R u120 Z2054 120),(R u121 Z3142 121),(R u84 Z1017 84)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1363 u28 28) u155 155),Z2359,Z3752⟩,⟨(R (R Z571 u28 28) u140 140),Z1606,Z2594,(R Z3973 u14 14)⟩,⟨Z800,Z1869,(R u120 Z2886 120),Z4120⟩,⟨(R u22 Z1091 22),(R (R Z2141 u58 58) u170 170),(R (R Z3236 u64 64) u191 191),(R u22 Z1091 22)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),(R u60 Z2235 60),Z3323⟩,⟨(R u71 Z365 71),Z1432,(R u107 Z2420 107),Z3910⟩,⟨Z682,(R u37 (R u1 Z1666 1) 37),Z2676,Z4039⟩,⟨Z873,(R u37 Z1908 37),(R u121 Z2935 121),Z873⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1244 57),Z2262,Z3417⟩,⟨Z454,(R u62 (R u22 Z1518 22) 62),Z2483,Z3928⟩,⟨(R u71 Z742 71),Z1735,(R u101 Z2742 101),Z4078⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57),(R Z938 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3632⟩,⟨(R u107 Z526 107),Z1584,Z2541,Z3954⟩,⟨(R Z780 u14 14),Z1818,Z2821,Z4102⟩,⟨(R u84 Z1021 84),Z2059,(R u121 (R u93 Z3150 93) 121),(R u84 Z1021 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1378,Z2370,Z3820⟩,⟨Z581,Z1620,(R Z2619 u179 179),Z4017⟩,⟨Z804,(R u37 Z1880 37),(R u120 Z2906 120),Z4130⟩,⟨(R (R u22 Z1098 22) u150 150),(R (R Z2167 u74 74) u122 122),Z3258,(R (R u22 Z1098 22) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,(R u60 Z2239 60),Z3352⟩,⟨(R u71 Z369 71),(R u93 Z1485 93),Z2439,Z3914⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 (R u65 Z1692 65) 101),(R u84 Z2683 84),Z4044⟩,⟨(R u84 Z892 84),(R u101 Z1932 101),(R u121 Z2939 121),(R u84 Z892 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1265 121),Z2276,Z3469⟩,⟨(R Z461 u14 14),Z1560,Z2487,Z3938⟩,⟨(R u71 Z749 71),Z1752,Z2753,Z4082⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z2000 71) 101),(R u121 (R u107 Z3039 107) 121),(R u84 Z945 84)⟩⟩,⟨⟨Z288,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2330,Z3661⟩,⟨(R u107 Z538 107),Z1589,(R (R Z2565 u58 58) u178 178),(R Z3963 u14 14)⟩,⟨Z790,(R Z1839 u164 164),(R u120 Z2833 120),Z4107⟩,⟨(R u93 Z1060 93),(R u121 (R u107 Z2093 107) 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1389,(R Z2380 u126 126),Z3854⟩,⟨(R Z596 u74 74),Z1637,Z2641,Z4022⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u120 Z2910 120),Z4135⟩,⟨Z1129,(R u107 Z2201 107),Z3262,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
